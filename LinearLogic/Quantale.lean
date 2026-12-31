/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearLogic.Sequent
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.Quantale

/-!
# Semantics in commutative quantales

A commutative quantale is a complete lattice with a commutative monoid structure that distributes
over suprema (Mathlib's `IsQuantale`). The tensor is read as the product, the linear implication as
the residual, and the additives as the lattice operations. The exponential needs an extra choice,
an `Exponential`: a submonoid of elements that can be thrown away and copied.

* `Formula.eval`: the value of a formula.
* `Derivable.sound`: if `Γ ⊢ A` is derivable, then the product of the values of `Γ` is at most the
  value of `A`, in every commutative quantale.

The converse is proved in `LinearLogic.CutElimination`.

## References

* D. N. Yetter, *Quantales and (noncommutative) linear logic*, Journal of Symbolic Logic 55 (1990)
* A. S. Troelstra, *Lectures on Linear Logic*, CSLI Lecture Notes 29 (1992)
* Y. Lafont, *Linear Logic Pages*, lecture notes (1999), on exponential structures
-/

@[expose] public section

namespace LinearLogic

open Quantale Formula

universe u

variable {α : Type u} {Q : Type*} [CommMonoid Q] [CompleteLattice Q]

/-- An interpretation of `!` in a commutative quantale: a submonoid of elements `x` that can be
thrown away (`x ≤ 1`) and copied (`x ≤ x * x`). It need not contain all such elements. This is
Lafont's notion of an exponential structure on a phase space, stated for quantales. -/
structure Exponential (Q : Type*) [CommMonoid Q] [CompleteLattice Q] extends Submonoid Q where
  /-- reusable elements can be thrown away -/
  le_one' : ∀ x ∈ carrier, x ≤ 1
  /-- reusable elements can be copied -/
  le_mul_self' : ∀ x ∈ carrier, x ≤ x * x

namespace Exponential

/-- The value of `!a`: the supremum of the reusable elements below `a`. -/
def bang (E : Exponential Q) (a : Q) : Q :=
  sSup {x | x ∈ E.toSubmonoid ∧ x ≤ a}

variable (E : Exponential Q) {a b : Q}

/-- `!a` can be used once: it lies below `a`. -/
theorem bang_le (a : Q) : E.bang a ≤ a :=
  sSup_le fun _ hx => hx.2

/-- `!a` can be thrown away: it lies below the unit. -/
theorem bang_le_one (a : Q) : E.bang a ≤ 1 :=
  sSup_le fun x hx => E.le_one' x hx.1

/-- A reusable element below `a` lies below `!a`. -/
theorem le_bang {x : Q} (hx : x ∈ E.toSubmonoid) (hxa : x ≤ a) : x ≤ E.bang a :=
  le_sSup ⟨hx, hxa⟩

variable [IsQuantale Q]

/-- `!a` can be copied. -/
theorem bang_le_mul_self (a : Q) : E.bang a ≤ E.bang a * E.bang a :=
  sSup_le fun x hx => (E.le_mul_self' x hx.1).trans
    (mul_le_mul' (E.le_bang hx.1 hx.2) (E.le_bang hx.1 hx.2))

/-- What lies above a product of values of `!`-formulas is itself reusable. -/
theorem prod_bang_le (s : Multiset Q) (h : (s.map E.bang).prod ≤ a) :
    (s.map E.bang).prod ≤ E.bang a := by
  -- a product of suprema of reusable elements is a supremum of reusable elements
  have key : ∀ (s : Multiset Q) (c : Q),
      (∀ x ∈ E.toSubmonoid, x ≤ (s.map E.bang).prod → x ≤ c) → (s.map E.bang).prod ≤ c := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact fun c hc => hc 1 E.toSubmonoid.one_mem (by simp)
    | cons b s ih =>
      intro c hc
      rw [Multiset.map_cons, Multiset.prod_cons] at hc ⊢
      rw [← leftMulResiduation_le_iff_mul_le]
      refine sSup_le fun x hx => ?_
      rw [leftMulResiduation_le_iff_mul_le, mul_comm, ← leftMulResiduation_le_iff_mul_le]
      refine ih _ fun y hy hys => ?_
      rw [leftMulResiduation_le_iff_mul_le, mul_comm]
      exact hc _ (E.toSubmonoid.mul_mem hx.1 hy) (mul_le_mul' (E.le_bang hx.1 hx.2) hys)
  exact key s _ fun x hx hxs => E.le_bang hx (hxs.trans h)

/-- The least interpretation of `!`: only `1` is reusable. With this interpretation alone the
semantics is not complete: `p ⊕ (!p ⊸ 0)` always holds, but it is not derivable. -/
def least (Q : Type*) [CommMonoid Q] [CompleteLattice Q] : Exponential Q where
  toSubmonoid := ⊥
  le_one' x hx := (Submonoid.mem_bot.mp hx).le
  le_mul_self' x hx := by simp [Submonoid.mem_bot.mp hx]

/-- The greatest interpretation of `!`: everything that can be thrown away and copied is
reusable. Whether the semantics with this interpretation alone is complete is not settled here. -/
def greatest (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] : Exponential Q where
  carrier := {x | x ≤ 1 ∧ x ≤ x * x}
  one_mem' := by simp
  mul_mem' {x y} hx hy :=
    ⟨mul_le_one hx.1 hy.1, (mul_le_mul' hx.2 hy.2).trans (mul_mul_mul_comm x x y y).le⟩
  le_one' _ hx := hx.1
  le_mul_self' _ hx := hx.2

instance : Inhabited (Exponential Q) := ⟨least Q⟩

end Exponential

/-- The value of a formula in a commutative quantale, for given values of the atoms. -/
def Formula.eval (E : Exponential Q) (v : α → Q) : Formula α → Q
  | atom p => v p
  | one => 1
  | top => ⊤
  | zero => ⊥
  | tensor A B => A.eval E v * B.eval E v
  | lolli A B => A.eval E v ⇨ₗ B.eval E v
  | amp A B => A.eval E v ⊓ B.eval E v
  | plus A B => A.eval E v ⊔ B.eval E v
  | bang A => E.bang (A.eval E v)

/-- The value of the tensor of a list is the product of the values. -/
theorem Formula.eval_tensorList (E : Exponential Q) (v : α → Q) (l : List (Formula α)) :
    (tensorList l).eval E v = ((l.map (eval E v) : List Q) : Multiset Q).prod := by
  induction l with
  | nil => simp [tensorList, eval]
  | cons A l ih => simp_all [tensorList, eval]

/-- The sequent `Γ ⊢ A` holds under a valuation: the product of the values of `Γ` is at most the
value of `A`. -/
def Holds (E : Exponential Q) (v : α → Q) (Γ : Multiset (Formula α)) (A : Formula α) : Prop :=
  (Γ.map (Formula.eval E v)).prod ≤ A.eval E v

/-- A sequent with one formula on the left holds iff the value on the left is at most that on the
right. -/
theorem holds_singleton {E : Exponential Q} {v : α → Q} {A B : Formula α} :
    Holds E v {A} B ↔ A.eval E v ≤ B.eval E v := by
  simp [Holds]

/-- **Soundness.** A derivable sequent holds in every commutative quantale, under every valuation
and every interpretation of `!`. -/
theorem Derivable.sound [IsQuantale Q] {Γ : Multiset (Formula α)} {A : Formula α}
    (h : Derivable Γ A) (E : Exponential Q) (v : α → Q) : Holds E v Γ A := by
  obtain ⟨p⟩ := h
  unfold Holds
  induction p with
  | ax => simp
  | cut _ _ ihp ihq =>
    rw [Multiset.map_add, Multiset.prod_add]
    rw [Multiset.map_cons, Multiset.prod_cons] at ihq
    exact (mul_le_mul_left ihp _).trans ihq
  | oneR => simp [eval]
  | oneL _ ih => simpa [eval] using ih
  | tensorR _ _ ihp ihq =>
    rw [Multiset.map_add, Multiset.prod_add]
    exact mul_le_mul' ihp ihq
  | tensorL _ ih => simpa [eval, mul_assoc] using ih
  | lolliR _ ih =>
    rw [eval, leftMulResiduation_le_iff_mul_le, mul_comm]
    simpa using ih
  | @lolliL Γ Δ A B C _ _ ihp ihq =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add, eval,
      ← mul_assoc] at ihq ⊢
    refine (mul_le_mul_left ?_ _).trans ihq
    exact (mul_le_mul_right ihp _).trans (leftMulResiduation_le_iff_mul_le.mp le_rfl)
  | topR => exact le_top
  | ampR _ _ ihp ihq => exact le_inf ihp ihq
  | ampL₁ _ _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    exact (mul_le_mul_left inf_le_left _).trans ih
  | ampL₂ _ _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    exact (mul_le_mul_left inf_le_right _).trans ih
  | zeroL => simp [eval]
  | plusR₁ _ _ ih => exact ih.trans le_sup_left
  | plusR₂ _ _ ih => exact ih.trans le_sup_right
  | plusL _ _ ihp ihq =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ihp ihq ⊢
    rw [eval, sup_mul_distrib]
    exact sup_le ihp ihq
  | @bangR Γ A _ ih =>
    have hmap : (Γ.map bang).map (eval E v) = (Γ.map (eval E v)).map E.bang := by
      simp [Multiset.map_map, Function.comp_def, eval]
    rw [hmap] at ih ⊢
    exact E.prod_bang_le _ ih
  | derelict _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    exact (mul_le_mul_left (E.bang_le _) _).trans ih
  | weaken _ _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (mul_le_mul_left (E.bang_le_one _) _).trans (by simpa using ih)
  | contract _ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at ih ⊢
    exact (mul_le_mul_left (E.bang_le_mul_self _) _).trans ih

end LinearLogic
