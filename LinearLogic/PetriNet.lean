/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import LinearLogic.Phase
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Logic.Relation

/-!
# Petri nets

A Petri net has places and transitions. A marking is a multiset of tokens on places. A transition
removes some tokens and adds others. Read a token as an atom and a transition as a reusable linear
implication `!(pre ⊸ post)`. Then reachability of markings is derivability in linear logic:
`PetriNet.derivable_iff_reaches`.

The direction from derivations to runs is proved with a phase space: the facts are the sets of
markings that are closed under stepping backwards.

## References

* C. A. Gunter and V. Gehlot, *Nets as tensor theories*, in: Proceedings of the Tenth International
  Conference on Application and Theory of Petri Nets (1989)
* U. Engberg and G. Winskel, *Completeness results for linear logic on Petri nets*, Annals of Pure
  and Applied Logic 86 (1997)
-/

@[expose] public section

namespace LinearLogic

open Formula Quantale PhaseSpace Multiplicative
open scoped Pointwise

universe u

/-- A transition of a Petri net: the tokens it removes and the tokens it adds. -/
structure Transition (α : Type u) where
  /-- the tokens that are removed -/
  pre : List α
  /-- the tokens that are added -/
  post : List α

/-- A Petri net with places `α`: a finite multiset of transitions. -/
abbrev PetriNet (α : Type u) := Multiset (Transition α)

variable {α : Type u}

instance : Inhabited (Transition α) := ⟨⟨[], []⟩⟩

/-- The transition as a formula: `!(pre ⊸ post)`. -/
def Transition.toFormula (t : Transition α) : Formula α :=
  bang (tensorList (t.pre.map atom) ⊸ tensorList (t.post.map atom))

namespace PetriNet

variable (N : PetriNet α) {m m' : Multiset α}

/-- One transition of the net leads from the marking `m` to the marking `m'`. -/
def Step (m m' : Multiset α) : Prop :=
  ∃ t ∈ N, ∃ r : Multiset α, m = t.pre + r ∧ m' = t.post + r

/-- A finite run of the net leads from `m` to `m'`. -/
def Reaches : Multiset α → Multiset α → Prop :=
  Relation.ReflTransGen N.Step

variable {N}

theorem Step.add_right (h : N.Step m m') (r : Multiset α) : N.Step (m + r) (m' + r) := by
  obtain ⟨t, ht, s, rfl, rfl⟩ := h
  exact ⟨t, ht, s + r, add_assoc _ _ _, add_assoc _ _ _⟩

theorem Reaches.add_right (h : N.Reaches m m') (r : Multiset α) :
    N.Reaches (m + r) (m' + r) :=
  Relation.ReflTransGen.lift (· + r) (fun _ _ (h : N.Step _ _) => h.add_right r) _ _ h

theorem Reaches.add {l l' : Multiset α} (h : N.Reaches m m') (h' : N.Reaches l l') :
    N.Reaches (m + l) (m' + l') := by
  refine (h.add_right l).trans ?_
  rw [add_comm m' l, add_comm m' l']
  exact h'.add_right m'

variable (N)

/-- The phase space of a net. The closure of a set `X` of markings consists of the markings from
which a marking in `X` can be reached. -/
def space : PhaseSpace (Multiplicative (Multiset α)) where
  closure := .mk' (fun X => {m | ∃ m' ∈ X, N.Reaches (toAdd m) (toAdd m')})
    (fun _ _ hXY _ ⟨m', hm', h⟩ => ⟨m', hXY hm', h⟩)
    (fun _ m hm => ⟨m, hm, .refl⟩)
    (fun _ _ ⟨_, ⟨m'', hm'', h'⟩, h⟩ => ⟨m'', hm'', h.trans h'⟩)
  mul_subset X Y := by
    rintro _ ⟨m, ⟨m', hm', h⟩, l, ⟨l', hl', h'⟩, rfl⟩
    exact ⟨m' * l', Set.mul_mem_mul hm' hl', h.add h'⟩

variable {N}

theorem mem_principal_iff {m m' : Multiset α} :
    ofAdd m ∈ Fact.principal N.space (ofAdd m') ↔ N.Reaches m m' := by
  refine ⟨fun ⟨_, h, h'⟩ => ?_, fun h => ⟨_, rfl, h⟩⟩
  obtain rfl := Set.mem_singleton_iff.mp h
  exact h'

/-- If the markings `l` can be made from `m` with the help of the transitions, then `l` is
reachable from `m`. -/
theorem reaches_of_derivable {l : List α}
    (h : Derivable (N.map Transition.toFormula + m.map atom) (tensorList (l.map atom))) :
    N.Reaches m l := by
  let v : α → N.space.Fact := fun p => Fact.principal N.space (ofAdd {p})
  let E : Exponential N.space.Fact := .least _
  have hprod (s : Multiset α) :
      ((s.map atom).map (eval E v)).prod = Fact.principal N.space (ofAdd s) :=
    prod_map_eval_atom N.space E s
  have hlist (l : List α) :
      (tensorList (l.map atom)).eval E v = Fact.principal N.space (ofAdd (l : Multiset α)) := by
    rw [eval_tensorList, ← Multiset.map_coe, ← Multiset.map_coe, hprod]
  -- every transition is worth at least `1`
  have hnet : 1 ≤ ((N.map Transition.toFormula).map (eval E v)).prod := by
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine E.le_bang E.toSubmonoid.one_mem ?_
    rw [eval, leftMulResiduation_le_iff_mul_le, one_mul, hlist, hlist, Fact.principal_le,
      mem_principal_iff]
    exact .single ⟨t, ht, 0, by simp, by simp⟩
  have := h.sound E v
  rw [Holds, Multiset.map_add, Multiset.prod_add, hprod, hlist] at this
  exact mem_principal_iff.mp (Fact.principal_le.mp
    ((le_mul_of_one_le_left' hnet).trans this))

/-- Linear logic can follow a run of the net. -/
theorem Reaches.derivable {l : List α} (h : N.Reaches m l) :
    Derivable (N.map Transition.toFormula + m.map atom) (tensorList (l.map atom)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have : ∀ s : Multiset (Transition α), Derivable (s.map Transition.toFormula +
        (l : Multiset α).map atom) (tensorList (l.map atom)) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simpa using Derivable.tensorList (l.map atom)
      | cons t s ih =>
        obtain ⟨p⟩ := ih
        rw [Multiset.map_cons, Multiset.cons_add]
        exact ⟨.weaken _ p⟩
    exact this N
  | head h _ ih =>
    obtain ⟨t, ht, r, rfl, rfl⟩ := h
    obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem ht
    obtain ⟨q⟩ : Derivable (tensorList (t.post.map atom) ::ₘ
        ((t ::ₘ N).map Transition.toFormula + r.map atom)) (tensorList (l.map atom)) := by
      rw [Derivable.tensorList_left_iff]
      convert ih using 1
      rw [Multiset.map_add, Multiset.map_coe]
      exact add_left_comm _ _ _
    obtain ⟨p⟩ := Derivable.tensorList (t.pre.map atom)
    rw [Multiset.map_cons, Multiset.cons_add]
    refine ⟨.contract (.derelict ?_)⟩
    convert Proof.lolliL p q using 1
    rw [Multiset.map_add, Multiset.map_coe, Multiset.map_cons, Multiset.cons_add,
      Multiset.add_cons]
    exact congrArg (_ ::ₘ _ ::ₘ ·) (add_left_comm _ _ _)

/-- **Petri nets in linear logic.** The marking `l` can be reached from the marking `m` iff the
tensor of `l` is derivable from the tokens in `m` and the transitions as formulas
`!(pre ⊸ post)`. -/
theorem derivable_iff_reaches {l : List α} :
    Derivable (N.map Transition.toFormula + m.map atom) (tensorList (l.map atom)) ↔
      N.Reaches m l :=
  ⟨reaches_of_derivable, Reaches.derivable⟩

end PetriNet

end LinearLogic
