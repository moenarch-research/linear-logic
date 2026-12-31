/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearLogic

/-! Sanity checks: every central definition has an instance and a non-instance, and the
hypotheses of the main theorems can be met. -/

namespace LinearLogicTest

open LinearLogic Formula PhaseSpace Quantale
open scoped Pointwise

/-- Shorthand for atoms. -/
local notation "p" => (atom 0 : Formula (Fin 3))
/-- Shorthand for atoms. -/
local notation "q" => (atom 1 : Formula (Fin 3))
/-- Shorthand for atoms. -/
local notation "r" => (atom 2 : Formula (Fin 3))

/-! ### Formulas and proof trees -/

example : Subformula p (bang (q ⊸ p ⊗ r)) := by simp [Subformula]
example : ¬ Subformula (p ⊗ q) (bang (q ⊸ p ⊗ r)) := by simp [Subformula]
example : BangFree (p ⊸ amp q one) := by decide
example : ¬ BangFree (p ⊸ amp q (bang one)) := by decide
example : tensorList [p, q] = p ⊗ q ⊗ one := rfl

/-- The identity axiom for `p` has no cut and is atomic. -/
example : (Proof.ax p).CutFree ∧ (Proof.ax p).AtomicAxioms := ⟨trivial, 0, rfl⟩

/-- A tree with a cut, and a tree with an axiom that is not atomic. -/
example : ¬ (Proof.cut (Δ := 0) (.ax p) (.ax p)).CutFree ∧ ¬ (Proof.ax (p ⊗ q)).AtomicAxioms :=
  ⟨id, fun ⟨_, h⟩ => by cases h⟩

/-- The subformula property needs cut-free proofs: here `1 ⊗ p` is cut out of a proof of `p ⊢ p`. -/
example : ∃ d : Proof (0 + {p} + 0) p, ∃ s ∈ d.sequents,
    ∃ B, (B = s.2 ∨ B ∈ s.1) ∧ ¬ OccursIn B (0 + {p} + 0) p := by
  let left : Proof (0 + {p}) (one ⊗ p) := .tensorR .oneR (.ax p)
  let right : Proof ((one ⊗ p) ::ₘ 0) p := .tensorL (.oneL (.ax p))
  exact ⟨.cut left right, (0 + {p}, one ⊗ p), .inr (.inl left.mem_sequents), one ⊗ p, .inl rfl, by
    simp [OccursIn, Subformula]⟩

/-! ### Derivability -/

example : Derivable {p} p := .ax p

/-- Different atoms are not interderivable. -/
example : ¬ Derivable {p} q := by
  rw [derivable_iff_search (by decide) (by decide)]; decide +kernel

/-- Each of the two conjunctions fails to give the other. -/
example : ¬ Derivable {p ⊗ q} (amp p q) ∧ ¬ Derivable {amp p q} (p ⊗ q) := by
  constructor <;> rw [derivable_iff_search (by decide) (by decide)] <;> decide +kernel

/-- `⊗` distributes over `⊕`, but `&` does not. -/
example : Derivable {p ⊗ plus q r} (plus (p ⊗ q) (p ⊗ r)) ∧
    ¬ Derivable {amp p (plus q r)} (plus (amp p q) (amp p r)) := by
  constructor <;> rw [derivable_iff_search (by decide) (by decide)] <;> decide +kernel

/-- The units are different: `1 ⊢ ⊤`, but not conversely, and `0 ⊢ 1`, but not conversely. -/
example : Derivable {one} (top : Formula (Fin 3)) ∧ ¬ Derivable {top} (one : Formula (Fin 3)) ∧
    Derivable {zero} (one : Formula (Fin 3)) ∧ ¬ Derivable {one} (zero : Formula (Fin 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [derivable_iff_search (by decide) (by decide)] <;> decide +kernel

/-- The logic is intuitionistic: `(p ⊸ 0) ⊸ 0 ⊢ p` fails. -/
example : ¬ Derivable {(p ⊸ zero) ⊸ zero} p := by
  rw [derivable_iff_search (by decide) (by decide)]; decide +kernel

/-- The disjunction property needs the empty context: `p ⊕ q ⊢ p ⊕ q`, but neither disjunct. -/
example : Derivable {plus p q} (plus p q) ∧ ¬ Derivable {plus p q} p ∧
    ¬ Derivable {plus p q} q := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [derivable_iff_search (by decide) (by decide)] <;> decide +kernel

/-- The search is only complete without `!`: it does not find `!p ⊢ p`, which is derivable. -/
example : ¬ Search (weight {bang p} p) {bang p} p ∧ Derivable {bang p} p :=
  ⟨by decide +kernel, ⟨.derelict (Γ := 0) (.ax p)⟩⟩

/-! ### Resources -/

example : Derivable (Multiset.map atom {(0 : Fin 3), 1}) (tensorList ([1, 0].map atom)) :=
  derivable_atoms_iff.mpr (by decide)

example : ¬ Derivable (Multiset.map atom {(0 : Fin 3), 1}) (tensorList ([0].map atom)) := fun h =>
  absurd (derivable_atoms_iff.mp h) (by decide)

/-! ### Quantales and the exponential -/

/-- In the phase space of all sets of natural numbers under addition, `!X` is `{0}` if `0 ∈ X` and
empty otherwise. So `!` is neither constant nor the identity. -/
example : let P := discrete (Multiplicative ℕ); let E := Exponential.least P.Fact
    E.bang ⊤ = 1 ∧ E.bang ⊤ ≠ ⊤ ∧ E.bang ⊥ ≠ E.bang ⊤ := by
  intro P E
  have h1 : E.bang ⊤ = 1 :=
    le_antisymm (E.bang_le_one _) (E.le_bang E.toSubmonoid.one_mem le_top)
  refine ⟨h1, fun h => ?_, fun h => ?_⟩
  · have : Multiplicative.ofAdd 1 ∈ (1 : P.Fact) := by
      rw [← h1, h]
      exact Fact.mem_top _
    exact absurd (show Multiplicative.ofAdd 1 = 1 from this) (by decide)
  · have : (1 : Multiplicative ℕ) ∈ E.bang ⊥ := by
      rw [h, h1]
      exact Fact.mem_principal 1
    have hbot : (1 : Multiplicative ℕ) ∈ (⊥ : P.Fact) := E.bang_le _ this
    exact (show (⊥ : P.Fact) ≤ Fact.span P ∅ from bot_le) hbot

/-- Completeness needs the freedom in the choice of the reusable elements. If only `1` is reusable,
then `p ⊕ (!p ⊸ 0)` holds in every commutative quantale, but it is not derivable. -/
example : (∀ (Q : Type) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] (v : Fin 3 → Q),
      Holds (.least Q) v 0 (plus p (bang p ⊸ zero))) ∧
    ¬ Derivable 0 (plus p (bang p ⊸ zero)) := by
  constructor
  · intro Q _ _ _ v
    simp only [Holds, Multiset.map_zero, Multiset.prod_zero, eval]
    by_cases h : 1 ≤ v 0
    · exact h.trans le_sup_left
    · refine le_trans ?_ le_sup_right
      rw [leftMulResiduation_le_iff_mul_le, one_mul]
      refine sSup_le fun x hx => (h ?_).elim
      exact (Submonoid.mem_bot.mp hx.1) ▸ hx.2
  · rw [derivable_plus_iff]
    -- `p` fails where `p` is `0`, and `!p ⊸ 0` fails where `p` is `1`
    let P := discrete (Multiplicative ℕ)
    have hbot : ¬ (1 : P.Fact) ≤ ⊥ := fun h =>
      (h.trans (show (⊥ : P.Fact) ≤ Fact.span P ∅ from bot_le)) (Fact.mem_principal 1)
    rintro (h | h)
    · exact hbot (by simpa [Holds, eval] using h.sound (.least P.Fact) fun _ => ⊥)
    · have h' := (Derivable.lolli_iff.mp h).sound (.least P.Fact) fun _ => 1
      refine hbot (le_trans ?_ (holds_singleton.mp h'))
      exact Exponential.le_bang _ (Submonoid.one_mem _) le_rfl

/-- A sequent that fails in a phase space: `p ⊢ p ⊗ p` with `p` worth one unit. -/
example : ¬ Holds (.least (discrete (Multiplicative ℕ)).Fact)
    (fun _ => Fact.principal _ (Multiplicative.ofAdd 1)) {p} (p ⊗ p) := by
  rw [holds_singleton]
  intro h
  have := h.trans ((Fact.principalHom _).map_mul _ _).ge (Fact.mem_principal _)
  exact absurd (show Multiplicative.ofAdd 1 = Multiplicative.ofAdd (1 + 1) from this) (by decide)

/-- Girard's phase spaces are classical: every fact equals its double negation, for the pole as
falsum. The phase spaces of this library need not be of this form. -/
example {M : Type} [CommMonoid M] (pole : Set M) (X : (ofPole pole).Fact) :
    let bottom : (ofPole pole).Fact := Fact.span _ pole
    (X ⇨ₗ bottom) ⇨ₗ bottom = X := by
  intro bottom
  have hbottom : ∀ x, x ∈ bottom ↔ x ∈ pole := fun x => by
    refine ⟨fun h => ?_, fun h => Fact.subset_span h⟩
    have := h 1 fun y hy => by simpa using hy
    simpa using this
  refine le_antisymm (fun x hx => ?_) ?_
  · refine (ofPole pole).closure.isClosed_iff_closure_le.mp X.2 fun y hy => ?_
    have := Fact.mem_residual.mp hx y (Fact.mem_residual.mpr fun z hz =>
      (hbottom _).mpr (mul_comm z y ▸ hy z hz))
    exact mul_comm x y ▸ (hbottom _).mp this
  · rw [leftMulResiduation_le_iff_mul_le, mul_comm]
    exact leftMulResiduation_le_iff_mul_le.mp le_rfl

/-! ### Petri nets -/

/-- A net with one transition from `0` to `1`. -/
def oneWay : PetriNet (Fin 3) := {⟨[0], [1]⟩}

example : oneWay.Reaches {0} ([1] : List (Fin 3)) :=
  .single ⟨_, Multiset.mem_singleton_self _, 0, rfl, rfl⟩

/-- Without a token on `0` nothing happens. -/
example : ¬ oneWay.Reaches {1} ([0] : List (Fin 3)) := by
  intro h
  rcases h.cases_head with h | ⟨m, ⟨t, ht, s, h, -⟩, -⟩
  · exact absurd h (by decide)
  · obtain rfl := Multiset.mem_singleton.mp ht
    have : (0 : Fin 3) ∈ ({1} : Multiset (Fin 3)) := h ▸ by simp
    exact absurd this (by decide)

end LinearLogicTest
