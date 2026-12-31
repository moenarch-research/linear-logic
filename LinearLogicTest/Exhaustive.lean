/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearLogic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Powerset

/-! Exhaustive checks on small formulas.

`evalF` computes the value of a formula in the phase space of all subsets of a finite commutative
monoid, and `mem_evalF` proves it correct. The proof search and the evaluator are then run on all
sequents `A ⊢ B` with `A` and `B` from a list of 43 formulas. The number of derivable sequents is
compared with that of a separate implementation of the calculus without cut. -/

namespace LinearLogicTest

open LinearLogic Formula PhaseSpace Quantale

section Evaluator

variable {α M : Type} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- The value of a formula as a finite set, where every set is a fact and only `1` is reusable. -/
def evalF (v : α → Finset M) : Formula α → Finset M
  | atom p => v p
  | one => {1}
  | top => .univ
  | zero => ∅
  | tensor A B => (evalF v A ×ˢ evalF v B).image fun x => x.1 * x.2
  | lolli A B => {x | ∀ y ∈ evalF v A, x * y ∈ evalF v B}
  | amp A B => evalF v A ∩ evalF v B
  | plus A B => evalF v A ∪ evalF v B
  | bang A => if 1 ∈ evalF v A then {1} else ∅

/-- The evaluator agrees with the semantics of the library. -/
theorem mem_evalF (v : α → Finset M) (A : Formula α) (x : M) :
    x ∈ evalF v A ↔ x ∈ A.eval (.least (discrete M).Fact) fun p => Fact.span _ (v p) := by
  induction A generalizing x with
  | atom p => exact Iff.rfl
  | one => simp only [evalF, Finset.mem_singleton]; exact Iff.rfl
  | top => exact iff_of_true (Finset.mem_univ x) (Fact.mem_top x)
  | zero =>
    refine iff_of_false (Finset.notMem_empty x) fun h => ?_
    exact (show (⊥ : (discrete M).Fact) ≤ Fact.span _ ∅ from bot_le) h
  | tensor A B ihA ihB =>
    simp only [evalF, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact Fact.mul_mem ((ihA a).mp ha) ((ihB b).mp hb)
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, ⟨(ihA a).mpr ha, (ihB b).mpr hb⟩, rfl⟩
  | lolli A B ihA ihB => simp [evalF, eval, Fact.mem_residual, ihA, ihB]
  | amp A B ihA ihB => simp [evalF, eval, Fact.mem_inf, ihA, ihB]
  | plus A B ihA ihB =>
    simp only [evalF, Finset.mem_union, ihA, ihB, eval]
    have key {X Z : (discrete M).Fact} (h : X ≤ Z) (hx : x ∈ X) : x ∈ Z := h hx
    refine ⟨fun h => h.elim (key le_sup_left) (key le_sup_right), fun h => ?_⟩
    exact (show _ ≤ Fact.span (discrete M) {x | _ ∨ _} from
      sup_le (fun _ h => .inl h) fun _ h => .inr h) h
  | bang A ih =>
    have key : ∀ X : (discrete M).Fact, x ∈ (Exponential.least _).bang X ↔ 1 ∈ X ∧ x = 1 := by
      intro X
      constructor
      · intro h
        have hx : x = 1 := Exponential.bang_le_one _ X h
        exact ⟨hx ▸ Exponential.bang_le _ X h, hx⟩
      · rintro ⟨h, rfl⟩
        exact Fact.principal_le.mp
          (Exponential.le_bang _ (Submonoid.one_mem _) (Fact.principal_le.mpr h))
    rw [eval, key, ← ih, evalF]
    split_ifs with h <;> simp [h]

/-- A derivable sequent is true in the finite model. -/
theorem evalF_subset {A B : Formula α} (h : Derivable {A} B) (v : α → Finset M) :
    evalF v A ⊆ evalF v B := fun x hx => by
  rw [mem_evalF] at hx ⊢
  exact Fact.le_def.mp (holds_singleton.mp (h.sound _ _)) x hx

end Evaluator

/-- The atom, the three constants, and the formulas with one binary connective over them, where `⊤`
occurs only on the right and `A ⊗ B`, `A & B` and `A ⊕ B` are listed in one order only. -/
def forms : List (Formula Unit) :=
  let p : Formula Unit := atom ()
  let pairs : List (Formula Unit × Formula Unit) :=
    [(p, p), (p, one), (p, zero), (p, top), (one, one),
    (one, zero), (one, top), (zero, zero), (zero, top)]
  [p, one, zero, top] ++
    pairs.flatMap (fun x => [x.1 ⊗ x.2, amp x.1 x.2, plus x.1 x.2, x.1 ⊸ x.2]) ++
    [one ⊸ p, zero ⊸ p, zero ⊸ one]

example : forms.length = 43 ∧ forms.Nodup := by decide +kernel

theorem bangFree_forms : ∀ A ∈ forms, A.BangFree := by decide +kernel

/-- The search for `A ⊢ B`. -/
def found (A B : Formula Unit) : Bool := decide (Search (weight {A} B) {A} B)

theorem found_iff {A B : Formula Unit} (hA : A ∈ forms) (hB : B ∈ forms) :
    found A B = true ↔ Derivable {A} B := by
  rw [derivable_iff_search (by simpa using bangFree_forms A hA) (bangFree_forms B hB)]
  exact decide_eq_true_iff

/-- The value of `A` is contained in that of `B` for every value of the atom, in the integers
modulo 2. -/
def trueMod2 (A B : Formula Unit) : Bool :=
  decide (∀ s : Finset (Multiplicative (ZMod 2)),
    evalF (fun _ => s) A ⊆ evalF (fun _ => s) B)

/-- For each formula `A` of the list, the number of formulas `B` of the list with `A ⊢ B`. The
numbers were computed outside Lean, by a separate implementation of backward search. -/
def counts : List ℕ :=
  [20, 20, 43, 11, 13, 20, 20, 12, 20, 29, 12, 12, 43, 43, 20, 14, 12, 20, 11, 11, 20, 20, 20, 20,
    43, 43, 20, 43, 11, 20, 11, 11, 43, 43, 43, 11, 43, 43, 11, 11, 20, 11, 11]

/-- Everything that the search finds with the formula number `i` on the left is true in the finite
model, and it finds as many sequents as expected. -/
def rowSound (i : ℕ) : Prop :=
  ∀ A ∈ forms[i]?, (∀ B ∈ forms, found A B = true → trueMod2 A B = true) ∧
    counts[i]? = some (forms.countP (found A))

instance (i : ℕ) : Decidable (rowSound i) := by unfold rowSound; infer_instance

/-! The rows are checked in four parts, which run in parallel. -/

theorem rows₁ : ∀ i < 11, rowSound i := by decide +kernel
theorem rows₂ : ∀ i < 11, rowSound (11 + i) := by decide +kernel
theorem rows₃ : ∀ i < 11, rowSound (22 + i) := by decide +kernel
theorem rows₄ : ∀ i < 10, rowSound (33 + i) := by decide +kernel

/-- Everything the search finds is true in the finite model. This does not use the soundness
theorem. -/
theorem search_sound_mod2 :
    ∀ A ∈ forms, ∀ B ∈ forms, found A B = true → trueMod2 A B = true := by
  intro A hA
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
  have hi' : i < 43 := hi
  have row : rowSound i := by
    rcases Nat.lt_or_ge i 11 with h | h
    · exact rows₁ i h
    rcases Nat.lt_or_ge i 22 with h' | h'
    · simpa [Nat.add_sub_of_le h] using rows₂ (i - 11) (by omega)
    rcases Nat.lt_or_ge i 33 with h'' | h''
    · simpa [Nat.add_sub_of_le h'] using rows₃ (i - 22) (by omega)
    · simpa [Nat.add_sub_of_le h''] using rows₄ (i - 33) (by omega)
  exact (row _ (by simp [List.getElem?_eq_getElem hi])).1

end LinearLogicTest
