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

/-- Atoms, constants and connectives are counted, and for a sequent the sizes are added. -/
example : (p ⊸ bang (q ⊗ one)).size = 6 ∧ weight {p, p ⊗ q} r = 5 ∧ weight 0 p = 1 := by decide

/-- The identity axiom for `p` has no cut and is atomic. -/
example : (Proof.ax p).CutFree ∧ (Proof.ax p).AtomicAxioms := ⟨trivial, 0, rfl⟩

/-- A tree with a cut, and a tree with an axiom that is not atomic. -/
example : ¬ (Proof.cut (Δ := 0) (.ax p) (.ax p)).CutFree ∧ ¬ (Proof.ax (p ⊗ q)).AtomicAxioms :=
  ⟨id, fun ⟨_, h⟩ => by cases h⟩

/-- `p ⊗ q ⊢ p ⊗ q` is an axiom that is not atomic, but the sequent has a cut-free proof from atomic
axioms. `p ⊢ q` has no proof at all, and `p ⊢ p ⊗ p` neither. -/
example : CutFreeDerivable {p ⊗ q} (p ⊗ q) ∧ ¬ CutFreeDerivable {p} q ∧
    ¬ CutFreeDerivable {p} (p ⊗ p) := by
  refine ⟨?_, ?_, fun h => not_derivable_contraction _ h.derivable⟩ <;>
    rw [← derivable_iff_cutFreeDerivable, derivable_iff_search (by decide) (by decide)] <;>
    decide +kernel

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

/-- One step of the search on the right, where what remains must be an axiom. The tensor divides the
context, `&` gives the whole context to both sides, `⊕` needs one side. -/
example : let S := fun (Γ : Multiset (Formula (Fin 3))) C => Γ = {C}
    RightStep S {p, q} (q ⊗ p) ∧ ¬ RightStep S {p} (p ⊗ p) ∧ RightStep S {p} (amp p p) ∧
    ¬ RightStep S {p} (amp p q) ∧ RightStep S {p} (plus q p) ∧ RightStep S 0 (p ⊸ p) ∧
    RightStep S 0 one ∧ ¬ RightStep S {p} one ∧ RightStep S {p} top ∧ ¬ RightStep S 0 zero := by
  decide +kernel

/-- One step on the left. Of `A & B` one side is used, and `A ⊕ B` needs both cases. An implication
divides the rest of the context between its two premises. -/
example : let S := fun (Γ : Multiset (Formula (Fin 3))) C => Γ = {C}
    LeftStep S {p} q (p ⊸ q) ∧ ¬ LeftStep S 0 q (p ⊸ q) ∧ ¬ LeftStep S {p, r} q (p ⊸ q) ∧
    LeftStep S 0 q (amp p q) ∧ ¬ LeftStep S 0 q (plus p q) ∧ LeftStep S 0 q (plus q q) ∧
    ¬ LeftStep S 0 q (p ⊗ q) ∧ LeftStep S {q} q one ∧ LeftStep S {p} q zero ∧
    ¬ LeftStep S {q} q top := by
  decide +kernel

/-- Derivability is decided by computation: the tensor is commutative, and `(p ⊸ q) ⊢ (q ⊸ p)`
fails. -/
example :
    (decidableDerivable (Γ := {p ⊗ q}) (A := q ⊗ p) (by decide) (by decide)).decide = true ∧
    (decidableDerivable (Γ := {p ⊸ q}) (A := q ⊸ p) (by decide) (by decide)).decide = false := by
  decide +kernel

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

/-- `greatest` is the greatest and `least` the least interpretation of `!`, in the reusable elements
and in the values. -/
example {Q : Type} [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] (E : Exponential Q) (a : Q) :
    (Exponential.least Q).toSubmonoid ≤ E.toSubmonoid ∧
    E.toSubmonoid ≤ (Exponential.greatest Q).toSubmonoid ∧
    (Exponential.least Q).bang a ≤ E.bang a ∧ E.bang a ≤ (Exponential.greatest Q).bang a := by
  have h₁ : (Exponential.least Q).toSubmonoid ≤ E.toSubmonoid := fun x hx =>
    Submonoid.mem_bot.mp hx ▸ E.toSubmonoid.one_mem
  have h₂ : E.toSubmonoid ≤ (Exponential.greatest Q).toSubmonoid := fun x hx =>
    ⟨E.le_one' x hx, E.le_mul_self' x hx⟩
  exact ⟨h₁, h₂, sSup_le_sSup fun _ hx => ⟨h₁ hx.1, hx.2⟩, sSup_le_sSup fun _ hx => ⟨h₂ hx.1, hx.2⟩⟩

/-- A net in which a token on `0` can be thrown away and copied. -/
def dropCopy : PetriNet (Fin 3) := {⟨[0], []⟩, ⟨[0], [0, 0]⟩}

/-- The two interpretations differ in the phase space of this net. There the token is reusable for
the greatest interpretation, so `!` leaves it as it is, and for the least it is not. -/
example : let P := dropCopy.space
    let token : P.Fact := Fact.principal P (.ofAdd {0})
    (Exponential.greatest P.Fact).bang token = token ∧
    (Exponential.least P.Fact).bang token ≠ token := by
  intro P token
  have step (t : Transition (Fin 3)) (ht : t ∈ dropCopy) : dropCopy.Reaches t.pre t.post :=
    .single ⟨t, ht, 0, by simp, by simp⟩
  constructor
  · refine le_antisymm (Exponential.bang_le _ _) (Exponential.le_bang _ ⟨?_, ?_⟩ le_rfl)
    · exact Fact.principal_le.mpr (PetriNet.mem_principal_iff (m' := 0).mpr
        (step ⟨[0], []⟩ (by simp [dropCopy])))
    · refine Fact.principal_le.mpr ?_
      rw [show token * token = Fact.principal P (.ofAdd ({0} + {0})) from
        ((Fact.principalHom P).map_mul _ _).symm]
      exact PetriNet.mem_principal_iff.mpr (step ⟨[0], [0, 0]⟩ (by simp [dropCopy]))
  · -- otherwise `1` would lie below the token, but from the empty marking nothing is reached
    intro h
    have h0 : (Exponential.least P.Fact).bang token ≤ ⊥ := by
      refine sSup_le fun x ⟨hx, hle⟩ => ?_
      rw [Submonoid.mem_bot.mp hx] at hle
      have h1 : dropCopy.Reaches 0 {0} := PetriNet.mem_principal_iff.mp
        (Fact.principal_le.mp hle)
      rcases h1.cases_head with h1 | ⟨m, ⟨t, ht, s, h1, -⟩, -⟩
      · exact absurd h1 (by decide)
      · have : t.pre = [] := by
          have := congrArg Multiset.card h1
          simp only [Multiset.card_zero, Multiset.card_add, Multiset.coe_card] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        simp only [dropCopy, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp at this
    rw [h] at h0
    obtain ⟨_, hm, -⟩ := (h0.trans (show (⊥ : P.Fact) ≤ Fact.span P ∅ from bot_le))
      (Fact.mem_principal _)
    exact hm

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

/-- Orthogonal sets in the natural numbers under addition, with the pole `{3}`. Orthogonal to `1` is
`2`, and nothing is orthogonal to both `1` and `2`. So `{1}` is closed, and `{1, 2}` generates
everything. The orthogonal of the empty set is everything. -/
example : let n := fun k : ℕ => Multiplicative.ofAdd k
    orthogonal {n 3} {n 1} = {n 2} ∧ orthogonal {n 3} {n 1, n 2} = ∅ ∧
    orthogonal {n 3} ∅ = Set.univ ∧
    (ofPole {n 3}).closure {n 1} = {n 1} ∧ (ofPole {n 3}).closure {n 1, n 2} = Set.univ := by
  intro n
  have mem (X : Set (Multiplicative ℕ)) (y : ℕ) :
      n y ∈ orthogonal {n 3} X ↔ ∀ x, n x ∈ X → x + y = 3 := Iff.rfl
  have one (k : ℕ) (hk : k ≤ 3) : orthogonal {n 3} {n k} = {n (3 - k)} := by
    have key (y : ℕ) : (∀ x, x = k → x + y = 3) ↔ y = 3 - k := by simp only [forall_eq]; omega
    exact Set.ext fun y => key y
  have two : orthogonal {n 3} {n 1, n 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun y h => ?_
    have key : ∀ k : ℕ, ¬ (1 + k = 3 ∧ 2 + k = 3) := by omega
    exact key y ⟨(mem _ y).mp h 1 (.inl rfl), (mem _ y).mp h 2 (.inr rfl)⟩
  have all : orthogonal {n 3} (∅ : Set (Multiplicative ℕ)) = Set.univ :=
    Set.eq_univ_of_forall fun _ _ hx => hx.elim
  refine ⟨one 1 (by decide), two, all, ?_, ?_⟩
  · change orthogonal {n 3} (orthogonal {n 3} {n 1}) = _
    rw [one 1 (by decide), one 2 (by decide)]
  · change orthogonal {n 3} (orthogonal {n 3} {n 1, n 2}) = _
    rw [two, all]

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

/-- In the phase space of the net a set is closed under going back: the closure of the marking `1`
contains `0`, from which it is reached, and that of `0` does not contain `1`. -/
example : let m := fun i : Fin 3 => Multiplicative.ofAdd ({i} : Multiset (Fin 3))
    m 0 ∈ oneWay.space.closure {m 1} ∧ m 1 ∉ oneWay.space.closure {m 0} := by
  refine ⟨⟨_, rfl, .single ⟨_, Multiset.mem_singleton_self _, 0, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨_, rfl, h⟩
  have h : oneWay.Reaches {1} {0} := h
  rcases h.cases_head with h | ⟨m, ⟨t, ht, s, h, -⟩, -⟩
  · exact absurd h (by decide)
  · obtain rfl := Multiset.mem_singleton.mp ht
    have : (0 : Fin 3) ∈ ({1} : Multiset (Fin 3)) := h ▸ by simp
    exact absurd this (by decide)

/-! ### The syntactic phase space -/

section Syntactic

open Syntactic Multiplicative

variable {α : Type}

/-- In the syntactic phase space the value of `A` consists of the contexts from which `A` is
derivable. -/
theorem mem_value_iff {Γ : Multiset (Formula α)} {A : Formula α} :
    ofAdd Γ ∈ value A ↔ Derivable Γ A := by
  refine ⟨fun h => ((mem_value_and_value_le A).2 h).derivable, fun h => mem_of_forall ?_⟩
  exact fun Δ C hC =>
    derivable_iff_cutFreeDerivable.mp (h.cut (hC {A} (mem_value_and_value_le A).1).derivable)

example (A : Formula α) : value A = provable A :=
  le_antisymm (mem_value_and_value_le A).2 fun _ h =>
    mem_value_iff.mpr (mem_provable.mp h).derivable

/-- The closure of a single context `A` consists of the contexts from which `A` is derivable. -/
example (Γ : Multiset (Formula α)) (A : Formula α) :
    ofAdd Γ ∈ (space α).closure {ofAdd {A}} ↔ Derivable Γ A := by
  constructor
  · intro h
    have := h 0 A fun Θ hΘ => by
      obtain rfl := Set.mem_singleton_iff.mp hΘ
      exact derivable_iff_cutFreeDerivable.mp (.ax A)
    simpa using this.derivable
  · intro h Δ C hC
    exact derivable_iff_cutFreeDerivable.mp (h.cut (hC _ rfl).derivable)

/-- The formula `!p` is reusable in this space, and `p` is not: it cannot be thrown away. -/
example : Fact.principal _ (ofAdd {bang p}) ∈ (exponential (Fin 3)).toSubmonoid ∧
    Fact.principal _ (ofAdd {p}) ∉ (exponential (Fin 3)).toSubmonoid := by
  refine ⟨⟨{p}, rfl⟩, fun h => ?_⟩
  have h1 : ofAdd {p} ∈ value (one : Formula (Fin 3)) :=
    (exponential (Fin 3)).le_one' _ h (Fact.mem_principal _)
  have : ¬ Derivable {p} one := by
    rw [derivable_iff_search (by decide) (by decide)]; decide +kernel
  exact this (mem_value_iff.mp h1)

end Syntactic

end LinearLogicTest
