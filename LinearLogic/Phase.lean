/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearLogic.Quantale
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Order.Closure

/-!
# Phase spaces

An intuitionistic phase space is a commutative monoid `M` of resources with a closure operator on
sets of resources that is compatible with the product. The closed sets are called facts. They form
a commutative quantale, so the semantics of `LinearLogic.Quantale` applies to them.

* `PhaseSpace.ofPole`: Girard's phase spaces, where the closure of `X` is `X⊥⊥` with respect to a
  set `⊥` of resources.
* `PhaseSpace.discrete`: every set of resources is a fact.
* `derivable_atoms_iff`: atoms `s` give the tensor of the atoms `l` iff `s` and `l` are the same
  multiset. In particular `p ⊢ p ⊗ p` and `p ⊗ q ⊢ p` are not derivable.

## References

* J.-Y. Girard, *Linear logic*, Theoretical Computer Science 50 (1987)
* V. M. Abrusci, *Sequent calculus for intuitionistic linear propositional logic*, in: Mathematical
  Logic (1990)
-/

@[expose] public section

namespace LinearLogic

open Formula Quantale
open scoped Pointwise

universe u

/-- An intuitionistic phase space on a commutative monoid `M`: a closure operator on the sets of
elements of `M` with `cl X * cl Y ⊆ cl (X * Y)`. -/
structure PhaseSpace (M : Type*) [CommMonoid M] where
  /-- the closure operator -/
  closure : ClosureOperator (Set M)
  /-- the closure is compatible with the product -/
  mul_subset : ∀ X Y : Set M, closure X * closure Y ⊆ closure (X * Y)

namespace PhaseSpace

variable {M : Type*} [CommMonoid M] {P : PhaseSpace M}

/-- Every set is closed. -/
def discrete (M : Type*) [CommMonoid M] : PhaseSpace M where
  closure := .id _
  mul_subset _ _ := subset_rfl

instance : Inhabited (PhaseSpace M) := ⟨discrete M⟩

/-- The set of all `y` with `x * y ∈ pole` for every `x ∈ X`. -/
def orthogonal (pole X : Set M) : Set M :=
  {y | ∀ x ∈ X, x * y ∈ pole}

/-- Girard's phase spaces: the closure of a set is its double orthogonal with respect to a fixed
set of elements. -/
def ofPole (pole : Set M) : PhaseSpace M where
  closure := .mk' (fun X => orthogonal pole (orthogonal pole X))
    (fun _ _ hXY _ hz y hy => hz y fun x hx => hy x (hXY hx))
    (fun _ x hx y hy => mul_comm x y ▸ hy x hx)
    (fun _ _ hz y hy => hz y fun x hx => mul_comm y x ▸ hx y hy)
  mul_subset X Y := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ u hu
    have hub (x : M) (hx : x ∈ X) : x * (u * b) ∈ pole := by
      have := hb (x * u) fun y hy => by
        rw [← mul_assoc, mul_comm y x]
        exact hu _ (Set.mul_mem_mul hx hy)
      rwa [mul_assoc] at this
    have := ha (u * b) hub
    rwa [mul_assoc, mul_comm b a] at this

/-- The facts of a phase space: its closed sets. -/
def Fact (P : PhaseSpace M) : Type _ :=
  P.closure.Closeds

namespace Fact

instance : CompleteLattice P.Fact :=
  P.closure.gi.liftCompleteLattice

instance : Membership M P.Fact := ⟨fun X x => x ∈ X.1⟩

theorem le_def {X Y : P.Fact} : X ≤ Y ↔ ∀ x ∈ X, x ∈ Y :=
  Iff.rfl

/-- The least fact that contains a given set. -/
def span (P : PhaseSpace M) (X : Set M) : P.Fact :=
  P.closure.toCloseds X

theorem subset_span {X : Set M} {x : M} (hx : x ∈ X) : x ∈ span P X :=
  P.closure.le_closure X hx

theorem span_le {X : Set M} {Y : P.Fact} : span P X ≤ Y ↔ ∀ x ∈ X, x ∈ Y :=
  P.closure.gi.gc X Y

/-- The least fact that contains a given element. -/
def principal (P : PhaseSpace M) (x : M) : P.Fact :=
  span P {x}

theorem principal_le {x : M} {X : P.Fact} : principal P x ≤ X ↔ x ∈ X := by
  simp [principal, span_le]

theorem mem_principal (x : M) : x ∈ principal P x :=
  principal_le.mp le_rfl

/-- The product of two facts is the closure of their elementwise product. -/
instance : Mul P.Fact := ⟨fun X Y => span P (X.1 * Y.1)⟩

instance : One P.Fact := ⟨principal P 1⟩

theorem mul_le {X Y Z : P.Fact} : X * Y ≤ Z ↔ ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ Z :=
  span_le.trans ⟨fun h x hx y hy => h _ (Set.mul_mem_mul hx hy),
    fun h => by rintro _ ⟨_, hx, _, hy, rfl⟩; exact h _ hx _ hy⟩

theorem mul_mem {X Y : P.Fact} {x y : M} (hx : x ∈ X) (hy : y ∈ Y) : x * y ∈ X * Y :=
  mul_le.mp le_rfl x hx y hy

theorem span_mul_span (X Y : Set M) : span P X * span P Y = span P (X * Y) := by
  refine le_antisymm (mul_le.mpr fun x hx y hy => P.mul_subset X Y (Set.mul_mem_mul hx hy))
    (span_le.mpr ?_)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem (subset_span hx) (subset_span hy)

theorem span_coe (X : P.Fact) : span P X.1 = X :=
  le_antisymm (span_le.mpr fun _ h => h) fun _ hx => subset_span hx

instance : CommMonoid P.Fact where
  mul_comm X Y := congrArg (span P) (mul_comm X.1 Y.1)
  mul_assoc X Y Z := by
    rw [← span_coe X, ← span_coe Y, ← span_coe Z]
    simp only [span_mul_span, mul_assoc]
  one_mul X := by
    change span P {1} * X = X
    rw [← span_coe X, span_mul_span, Set.singleton_one, one_mul]
  mul_one X := by
    change X * span P {1} = X
    rw [← span_coe X, span_mul_span, Set.singleton_one, mul_one]

theorem mul_mono {X X' Y Y' : P.Fact} (hX : X ≤ X') (hY : Y ≤ Y') : X * Y ≤ X' * Y' :=
  mul_le.mpr fun _ hx _ hy => mul_mem (hX hx) (hY hy)

instance : IsQuantale P.Fact := by
  have key (X : P.Fact) (S : Set P.Fact) : X * sSup S = ⨆ Y ∈ S, X * Y := by
    refine le_antisymm ?_ (iSup₂_le fun Y hY => mul_mono le_rfl (le_sSup hY))
    -- the elements that send `X` into the right-hand side form a fact
    have hle : sSup S ≤ span P {y | ∀ x ∈ X, x * y ∈ ⨆ Y ∈ S, X * Y} :=
      sSup_le fun Y hY y hy => subset_span fun x hx =>
        le_iSup₂ (f := fun Y (_ : Y ∈ S) => X * Y) Y hY (mul_mem hx hy)
    refine (mul_mono (span_coe X).ge hle).trans ?_
    rw [span_mul_span, span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hy x hx
  refine ⟨key, fun S X => ?_⟩
  rw [mul_comm, key]
  simp only [mul_comm]

theorem mem_residual {X Y : P.Fact} {x : M} : x ∈ X ⇨ₗ Y ↔ ∀ y ∈ X, x * y ∈ Y := by
  rw [← principal_le, leftMulResiduation_le_iff_mul_le]
  refine ⟨fun h y hy => h (mul_mem (mem_principal x) hy), fun h => ?_⟩
  rw [principal, ← span_coe X, span_mul_span, span_le]
  rintro _ ⟨_, rfl, y, hy, rfl⟩
  exact h y hy

theorem mem_inf {X Y : P.Fact} {x : M} : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := by
  simp only [← principal_le, le_inf_iff]

theorem mem_top (x : M) : x ∈ (⊤ : P.Fact) :=
  principal_le.mp le_top

/-- The facts generated by one element multiply like the elements. -/
def principalHom (P : PhaseSpace M) : M →* P.Fact where
  toFun := principal P
  map_one' := rfl
  map_mul' x y := by simp [principal, span_mul_span]

end Fact

end PhaseSpace

open PhaseSpace Multiplicative

variable {α : Type u}

/-- If every atom `p` has the value generated by the resource `{p}`, then the product of the values
of the atoms in `s` is the fact generated by `s`. -/
theorem prod_map_eval_atom (P : PhaseSpace (Multiplicative (Multiset α))) (E : Exponential P.Fact)
    (s : Multiset α) :
    ((s.map atom).map (eval E fun p => Fact.principal P (ofAdd {p}))).prod =
      Fact.principal P (ofAdd s) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons p s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, ih]
    exact ((Fact.principalHom P).map_mul (ofAdd {p}) (ofAdd s)).symm

/-- **Resource accounting.** From the atoms in `s` one can derive the tensor of the atoms in `l`
iff `s` and `l` are the same multiset. The proof uses the phase space of all multisets of
atoms. -/
theorem derivable_atoms_iff {s : Multiset α} {l : List α} :
    Derivable (s.map atom) (tensorList (l.map atom)) ↔ s = l := by
  constructor
  · intro h
    have := h.sound (.least _) fun p => Fact.principal (discrete _) (ofAdd ({p} : Multiset α))
    rw [Holds, eval_tensorList, ← Multiset.map_coe, ← Multiset.map_coe, prod_map_eval_atom,
      prod_map_eval_atom, Fact.principal_le] at this
    exact this
  · rintro rfl
    exact .tensorList _

/-- **Contraction fails**: an atom does not give two copies of itself. -/
theorem not_derivable_contraction (p : α) : ¬ Derivable {atom p} (atom p ⊗ atom p) := by
  intro h
  have pair : Derivable {atom p ⊗ atom p} (tensorList [atom p, atom p]) :=
    Derivable.tensor_left_iff.mpr (.tensorList [atom p, atom p])
  have := derivable_atoms_iff (s := {p}) (l := [p, p]).mp (h.trans pair)
  simpa using congrArg Multiset.card this

/-- **Weakening fails**: a second atom cannot be thrown away. -/
theorem not_derivable_weakening (p q : α) : ¬ Derivable {atom p ⊗ atom q} (atom p) := by
  intro h
  have unit : Derivable {atom p} (tensorList [atom p]) := .tensorList [atom p]
  have := derivable_atoms_iff (s := {p, q}) (l := [p]).mp
    (Derivable.tensor_left_iff.mp (h.trans unit))
  simpa using congrArg Multiset.card this

end LinearLogic
