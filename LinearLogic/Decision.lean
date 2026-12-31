/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearLogic.CutElimination
public import Mathlib.Data.Multiset.Antidiagonal

/-!
# A decision procedure for the fragment without `!`

Without `!`, every rule except cut has premises that are smaller than its conclusion. So a sequent
can be decided by trying all rules backwards. `Search n Γ A` is this search with depth at most `n`.

* `Search.derivable`: what the search finds is derivable, for all formulas.
* `derivable_iff_search`: for formulas without `!`, the search with depth `weight Γ A` finds every
  derivable sequent.
* `decidableDerivable`: derivability is decidable for formulas without `!`.

Contexts are split in all possible ways, so the search takes exponential time.
-/

@[expose] public section

namespace LinearLogic

open Formula

universe u

variable {α : Type u} {Γ Δ : Multiset (Formula α)} {A B C : Formula α}

/-- One step backwards from `Γ ⊢ C` with the right rule for `C`. The predicate `S` says which
premises are accepted. -/
def RightStep (S : Multiset (Formula α) → Formula α → Prop) (Γ : Multiset (Formula α)) :
    Formula α → Prop
  | one => Γ = 0
  | top => True
  | tensor A B => ∃ p ∈ Γ.antidiagonal, S p.1 A ∧ S p.2 B
  | lolli A B => S (A ::ₘ Γ) B
  | amp A B => S Γ A ∧ S Γ B
  | plus A B => S Γ A ∨ S Γ B
  | atom _ | zero | bang _ => False

/-- One step backwards from `D, Γ ⊢ C` with a left rule for `D`, for `D` without `!`. The predicate
`S` says which premises are accepted. -/
def LeftStep (S : Multiset (Formula α) → Formula α → Prop) (Γ : Multiset (Formula α))
    (C : Formula α) : Formula α → Prop
  | one => S Γ C
  | zero => True
  | tensor A B => S (A ::ₘ B ::ₘ Γ) C
  | lolli A B => ∃ p ∈ Γ.antidiagonal, S p.1 A ∧ S (B ::ₘ p.2) C
  | amp A B => S (A ::ₘ Γ) C ∨ S (B ::ₘ Γ) C
  | plus A B => S (A ::ₘ Γ) C ∧ S (B ::ₘ Γ) C
  | atom _ | top | bang _ => False

section Decidable

variable (S : Multiset (Formula α) → Formula α → Prop) [∀ Γ C, Decidable (S Γ C)]

instance RightStep.decidable [DecidableEq α] (Γ : Multiset (Formula α)) :
    (C : Formula α) → Decidable (RightStep S Γ C)
  | one => inferInstanceAs (Decidable (Γ = 0))
  | top => .isTrue trivial
  | tensor A B =>
    have : DecidablePred fun p : Multiset (Formula α) × Multiset (Formula α) =>
      S p.1 A ∧ S p.2 B := fun _ => inferInstance
    Multiset.decidableExistsMultiset (m := Γ.antidiagonal)
  | lolli A B => inferInstanceAs (Decidable (S (A ::ₘ Γ) B))
  | amp A B => inferInstanceAs (Decidable (S Γ A ∧ S Γ B))
  | plus A B => inferInstanceAs (Decidable (S Γ A ∨ S Γ B))
  | atom _ | zero | bang _ => .isFalse id

instance LeftStep.decidable (Γ : Multiset (Formula α)) (C : Formula α) :
    (D : Formula α) → Decidable (LeftStep S Γ C D)
  | one => inferInstanceAs (Decidable (S Γ C))
  | zero => .isTrue trivial
  | tensor A B => inferInstanceAs (Decidable (S (A ::ₘ B ::ₘ Γ) C))
  | lolli A B =>
    have : DecidablePred fun p : Multiset (Formula α) × Multiset (Formula α) =>
      S p.1 A ∧ S (B ::ₘ p.2) C := fun _ => inferInstance
    Multiset.decidableExistsMultiset (m := Γ.antidiagonal)
  | amp A B => inferInstanceAs (Decidable (S (A ::ₘ Γ) C ∨ S (B ::ₘ Γ) C))
  | plus A B => inferInstanceAs (Decidable (S (A ::ₘ Γ) C ∧ S (B ::ₘ Γ) C))
  | atom _ | top | bang _ => .isFalse id

end Decidable

variable [DecidableEq α]

/-- Backward search for a cut-free proof of `Γ ⊢ C` of depth at most the given number. -/
def Search : ℕ → Multiset (Formula α) → Formula α → Prop
  | 0, _, _ => False
  | n + 1, Γ, C =>
    Γ = {C} ∨ RightStep (Search n) Γ C ∨ ∃ D ∈ Γ, LeftStep (Search n) (Γ.erase D) C D

instance Search.decidable : (n : ℕ) → (Γ : Multiset (Formula α)) → (C : Formula α) →
    Decidable (Search n Γ C)
  | 0, _, _ => .isFalse id
  | n + 1, Γ, C =>
    have := Search.decidable n
    have : Decidable (∃ D ∈ Γ, LeftStep (Search n) (Γ.erase D) C D) :=
      Multiset.decidableExistsMultiset
    inferInstanceAs (Decidable (Γ = {C} ∨ RightStep (Search n) Γ C ∨
      ∃ D ∈ Γ, LeftStep (Search n) (Γ.erase D) C D))

/-- What the search finds is derivable. -/
theorem Search.derivable {n : ℕ} (h : Search n Γ C) : Derivable Γ C := by
  induction n generalizing Γ C with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with rfl | h | ⟨D, hD, h⟩
    · exact .ax C
    · cases C with
      | atom | zero | bang => exact h.elim
      | one => cases h; exact ⟨.oneR⟩
      | top => exact ⟨.topR Γ⟩
      | tensor A B =>
        obtain ⟨⟨Γ₁, Γ₂⟩, hp, h₁, h₂⟩ := h
        obtain rfl := Multiset.mem_antidiagonal.mp hp
        exact let ⟨p⟩ := ih h₁; let ⟨q⟩ := ih h₂; ⟨.tensorR p q⟩
      | lolli A B => exact let ⟨p⟩ := ih h; ⟨.lolliR p⟩
      | amp A B => exact let ⟨p⟩ := ih h.1; let ⟨q⟩ := ih h.2; ⟨.ampR p q⟩
      | plus A B =>
        rcases h with h | h
        · exact let ⟨p⟩ := ih h; ⟨.plusR₁ B p⟩
        · exact let ⟨p⟩ := ih h; ⟨.plusR₂ A p⟩
    · rw [← Multiset.cons_erase hD]
      generalize Γ.erase D = Γ' at h
      cases D with
      | atom | top | bang => exact h.elim
      | one => exact let ⟨p⟩ := ih h; ⟨.oneL p⟩
      | zero => exact ⟨.zeroL Γ' C⟩
      | tensor A B => exact let ⟨p⟩ := ih h; ⟨.tensorL p⟩
      | lolli A B =>
        obtain ⟨⟨Γ₁, Γ₂⟩, hp, h₁, h₂⟩ := h
        obtain rfl := Multiset.mem_antidiagonal.mp hp
        exact let ⟨p⟩ := ih h₁; let ⟨q⟩ := ih h₂; ⟨.lolliL p q⟩
      | amp A B =>
        rcases h with h | h
        · exact let ⟨p⟩ := ih h; ⟨.ampL₁ B p⟩
        · exact let ⟨p⟩ := ih h; ⟨.ampL₂ A p⟩
      | plus A B => exact let ⟨p⟩ := ih h.1; let ⟨q⟩ := ih h.2; ⟨.plusL p q⟩

/-- The total size of the formulas of a sequent. -/
def weight (Γ : Multiset (Formula α)) (A : Formula α) : ℕ :=
  (Γ.map size).sum + A.size

omit [DecidableEq α] in
theorem weight_pos (Γ : Multiset (Formula α)) (A : Formula α) : 0 < weight Γ A :=
  Nat.add_pos_right _ A.size_pos

/-- A cut-free proof without `!` is found by the search. -/
theorem Proof.search (p : Proof Γ A) (hp : p.CutFree) (hΓ : ∀ B ∈ Γ, B.BangFree)
    (hA : A.BangFree) {n : ℕ} (hn : weight Γ A ≤ n) : Search n Γ A := by
  have left {D C : Formula α} {Γ : Multiset (Formula α)} {n : ℕ}
      (h : LeftStep (Search n) Γ C D) : Search (n + 1) (D ::ₘ Γ) C :=
    .inr (.inr ⟨D, Multiset.mem_cons_self D Γ, by rwa [Multiset.erase_cons_head]⟩)
  have pos {Γ : Multiset (Formula α)} {A : Formula α} {n : ℕ} (h : weight Γ A ≤ n) :
      ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero ((weight_pos Γ A).trans_le h).ne'
  induction p generalizing n with
  | cut => exact hp.elim
  | bangR => exact hA.elim
  | derelict | weaken | contract => exact (hΓ _ (Multiset.mem_cons_self _ _)).elim
  | ax A => obtain ⟨n, rfl⟩ := pos hn; exact .inl rfl
  | oneR => obtain ⟨n, rfl⟩ := pos hn; exact .inr (.inl rfl)
  | topR => obtain ⟨n, rfl⟩ := pos hn; exact .inr (.inl trivial)
  | zeroL => obtain ⟨n, rfl⟩ := pos hn; exact left trivial
  | oneL _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, size] at hn
    simp only [Multiset.mem_cons, forall_eq_or_imp, BangFree] at hΓ
    refine left (ih hp (by
      simpa only [Multiset.mem_cons, forall_eq_or_imp, and_assoc] using hΓ.2) hA ?_)
    simp only [weight]; omega
  | tensorL _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, size] at hn
    simp only [Multiset.mem_cons, forall_eq_or_imp, BangFree] at hΓ
    refine left (ih hp (by
      simpa only [Multiset.mem_cons, forall_eq_or_imp, and_assoc] using hΓ) hA ?_)
    simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega
  | ampL₁ _ _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, size] at hn
    simp only [Multiset.mem_cons, forall_eq_or_imp, BangFree] at hΓ
    refine left (.inl <| ih hp (by
      simpa only [Multiset.mem_cons, forall_eq_or_imp, and_assoc] using ⟨hΓ.1.1, hΓ.2⟩) hA ?_)
    simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega
  | ampL₂ _ _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, size] at hn
    simp only [Multiset.mem_cons, forall_eq_or_imp, BangFree] at hΓ
    refine left (.inr <| ih hp (by
      simpa only [Multiset.mem_cons, forall_eq_or_imp, and_assoc] using ⟨hΓ.1.2, hΓ.2⟩) hA ?_)
    simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega
  | lolliR _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, size] at hn
    exact .inr (.inl (ih hp (by simpa only [Multiset.mem_cons, forall_eq_or_imp] using ⟨hA.1, hΓ⟩)
      hA.2 (by simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega)))
  | plusR₁ _ _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, size] at hn
    exact .inr (.inl (.inl (ih hp hΓ hA.1 (by simp only [weight]; omega))))
  | plusR₂ _ _ ih =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, size] at hn
    exact .inr (.inl (.inr (ih hp hΓ hA.2 (by simp only [weight]; omega))))
  | ampR _ _ ih₁ ih₂ =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, size] at hn
    exact .inr (.inl ⟨ih₁ hp.1 hΓ hA.1 (by simp only [weight]; omega),
      ih₂ hp.2 hΓ hA.2 (by simp only [weight]; omega)⟩)
  | plusL _ _ ih₁ ih₂ =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, size] at hn
    simp only [Multiset.mem_cons, forall_eq_or_imp, BangFree] at hΓ
    refine left ⟨ih₁ hp.1 ?_ hA ?_, ih₂ hp.2 ?_ hA ?_⟩
    · simpa only [Multiset.mem_cons, forall_eq_or_imp] using ⟨hΓ.1.1, hΓ.2⟩
    · simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega
    · simpa only [Multiset.mem_cons, forall_eq_or_imp] using ⟨hΓ.1.2, hΓ.2⟩
    · simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega
  | @tensorR Γ Δ A B _ _ ih₁ ih₂ =>
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_add, Multiset.sum_add, size] at hn
    refine .inr (.inl ⟨(Γ, Δ), Multiset.mem_antidiagonal.mpr rfl,
      ih₁ hp.1 (fun D hD => hΓ D (Multiset.mem_add.mpr (.inl hD))) hA.1 ?_,
      ih₂ hp.2 (fun D hD => hΓ D (Multiset.mem_add.mpr (.inr hD))) hA.2 ?_⟩) <;>
      simp only [weight] <;> omega
  | @lolliL Γ Δ A B C _ _ ih₁ ih₂ =>
    have := C.size_pos
    obtain ⟨n, rfl⟩ := pos hn
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
      size] at hn
    simp only [Multiset.mem_cons, forall_eq_or_imp, BangFree, Multiset.mem_add] at hΓ
    refine left ⟨(Γ, Δ), Multiset.mem_antidiagonal.mpr rfl,
      ih₁ hp.1 (fun D hD => hΓ.2 D (.inl hD)) hΓ.1.1 ?_, ih₂ hp.2 ?_ hA ?_⟩
    · simp only [weight]; omega
    · simpa only [Multiset.mem_cons, forall_eq_or_imp] using
        ⟨hΓ.1.2, fun D hD => hΓ.2 D (.inr hD)⟩
    · simp only [weight, Multiset.map_cons, Multiset.sum_cons]; omega

/-- For formulas without `!`, a sequent is derivable iff the search finds it. -/
theorem derivable_iff_search (hΓ : ∀ B ∈ Γ, B.BangFree) (hA : A.BangFree) :
    Derivable Γ A ↔ Search (weight Γ A) Γ A :=
  ⟨fun h => let ⟨p, hp, _⟩ := derivable_iff_cutFreeDerivable.mp h
    p.search hp hΓ hA le_rfl, Search.derivable⟩

/-- Derivability of sequents without `!` is decidable. -/
@[implicit_reducible]
def decidableDerivable (hΓ : ∀ B ∈ Γ, B.BangFree) (hA : A.BangFree) :
    Decidable (Derivable Γ A) :=
  decidable_of_iff _ (derivable_iff_search hΓ hA).symm

end LinearLogic
