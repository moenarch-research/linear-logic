/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Multiset.ZeroCons
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.AddSub

/-!
# Formulas and sequent calculus of intuitionistic linear logic

The sequents are `Γ ⊢ A` with a multiset `Γ` of formulas on the left and one formula on the right.
There is no weakening and no contraction, except for formulas of the form `!A`.

* `Formula α`: propositional formulas over a type `α` of atoms.
* `Proof Γ A`: proof trees with the end sequent `Γ ⊢ A`. The calculus has the cut rule.
* `Derivable Γ A`: there is a proof tree.
* `Proof.CutFree`, `Proof.AtomicAxioms`: the tree does not use cut; every identity axiom `A ⊢ A`
  in it is one for an atom.
* `Proof.sequents_subformula`: the subformula property of cut-free proofs.

That cut can always be removed is proved in `LinearLogic.CutElimination`.

## References

* J.-Y. Girard, *Linear logic*, Theoretical Computer Science 50 (1987)
* J.-Y. Girard and Y. Lafont, *Linear logic and lazy computation*, TAPSOFT '87
* A. S. Troelstra, *Lectures on Linear Logic*, CSLI Lecture Notes 29 (1992)
-/

@[expose] public section

namespace LinearLogic

universe u

/-- Formulas of intuitionistic linear logic over a type `α` of atoms. -/
inductive Formula (α : Type u) : Type u
  /-- a propositional atom -/
  | atom (p : α)
  /-- the unit `1` of the tensor: no resource -/
  | one
  /-- the additive truth `⊤`, which consumes everything -/
  | top
  /-- the additive falsity `0` -/
  | zero
  /-- the multiplicative conjunction `A ⊗ B`: both at once -/
  | tensor (A B : Formula α)
  /-- the linear implication `A ⊸ B`: using up `A` gives `B` -/
  | lolli (A B : Formula α)
  /-- the additive conjunction `A & B` ("with"): one of the two, as the user chooses -/
  | amp (A B : Formula α)
  /-- the additive disjunction `A ⊕ B`: one of the two, not as the user chooses -/
  | plus (A B : Formula α)
  /-- the exponential `!A` ("of course"): as many copies of `A` as wanted -/
  | bang (A : Formula α)
  deriving DecidableEq

@[inherit_doc] scoped infixr:70 " ⊗ " => Formula.tensor

@[inherit_doc] scoped infixr:60 " ⊸ " => Formula.lolli

namespace Formula

variable {α : Type u}

instance : Inhabited (Formula α) := ⟨.one⟩

/-- The number of atoms, constants and connectives in a formula. -/
def size : Formula α → ℕ
  | atom _ | one | top | zero => 1
  | tensor A B | lolli A B | amp A B | plus A B => A.size + B.size + 1
  | bang A => A.size + 1

theorem size_pos (A : Formula α) : 0 < A.size := by
  cases A <;> simp [size]

/-- `A.Subformula B`: the formula `A` occurs in `B`, possibly as `B` itself. -/
def Subformula (A : Formula α) : Formula α → Prop
  | atom p => A = atom p
  | one => A = one
  | top => A = top
  | zero => A = zero
  | tensor B C => A = tensor B C ∨ A.Subformula B ∨ A.Subformula C
  | lolli B C => A = lolli B C ∨ A.Subformula B ∨ A.Subformula C
  | amp B C => A = amp B C ∨ A.Subformula B ∨ A.Subformula C
  | plus B C => A = plus B C ∨ A.Subformula B ∨ A.Subformula C
  | bang B => A = bang B ∨ A.Subformula B

/-- Every formula is a subformula of itself. -/
@[refl]
theorem Subformula.refl (A : Formula α) : A.Subformula A := by
  cases A <;> simp [Subformula]

/-- A subformula of a subformula is a subformula. -/
theorem Subformula.trans {A B C : Formula α} (hAB : A.Subformula B) (hBC : B.Subformula C) :
    A.Subformula C := by
  induction C with
  | atom | one | top | zero => cases hBC; exact hAB
  | tensor _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | plus _ _ ih₁ ih₂ =>
    rcases hBC with rfl | h | h
    · exact hAB
    · exact .inr (.inl (ih₁ h))
    · exact .inr (.inr (ih₂ h))
  | bang _ ih =>
    rcases hBC with rfl | h
    · exact hAB
    · exact .inr (ih h)

/-- The formula does not contain `!`. These are the formulas of multiplicative-additive
linear logic. -/
def BangFree : Formula α → Prop
  | atom _ | one | top | zero => True
  | tensor A B | lolli A B | amp A B | plus A B => A.BangFree ∧ B.BangFree
  | bang _ => False

instance decidableBangFree : (A : Formula α) → Decidable A.BangFree
  | atom _ | one | top | zero => .isTrue trivial
  | tensor A B | lolli A B | amp A B | plus A B =>
    have := decidableBangFree A
    have := decidableBangFree B
    inferInstanceAs (Decidable (A.BangFree ∧ B.BangFree))
  | bang _ => .isFalse id

/-- The tensor product `A₁ ⊗ (A₂ ⊗ (… ⊗ 1))` of a list of formulas. -/
def tensorList : List (Formula α) → Formula α
  | [] => one
  | A :: l => A ⊗ tensorList l

end Formula

open Formula

variable {α : Type u} {Γ Δ : Multiset (Formula α)} {A B C : Formula α}

/-- Proof trees of intuitionistic linear logic. `Proof Γ A` is the type of the trees with the end
sequent `Γ ⊢ A`. -/
inductive Proof : Multiset (Formula α) → Formula α → Type u
  /-- the identity axiom -/
  | ax (A : Formula α) : Proof {A} A
  /-- a formula that has been proved may be used once -/
  | cut {Γ Δ : Multiset (Formula α)} {A C : Formula α} :
      Proof Γ A → Proof (A ::ₘ Δ) C → Proof (Γ + Δ) C
  /-- `1` can be made from nothing -/
  | oneR : Proof 0 one
  /-- `1` can be thrown away -/
  | oneL {Γ : Multiset (Formula α)} {C : Formula α} : Proof Γ C → Proof (one ::ₘ Γ) C
  /-- to make `A ⊗ B`, split the resources -/
  | tensorR {Γ Δ : Multiset (Formula α)} {A B : Formula α} :
      Proof Γ A → Proof Δ B → Proof (Γ + Δ) (A ⊗ B)
  /-- from `A ⊗ B` one gets both -/
  | tensorL {Γ : Multiset (Formula α)} {A B C : Formula α} :
      Proof (A ::ₘ B ::ₘ Γ) C → Proof ((A ⊗ B) ::ₘ Γ) C
  /-- to make `A ⊸ B`, make `B` with an extra `A` -/
  | lolliR {Γ : Multiset (Formula α)} {A B : Formula α} : Proof (A ::ₘ Γ) B → Proof Γ (A ⊸ B)
  /-- to use `A ⊸ B`, pay `A` with a part of the resources and go on with `B` -/
  | lolliL {Γ Δ : Multiset (Formula α)} {A B C : Formula α} :
      Proof Γ A → Proof (B ::ₘ Δ) C → Proof ((A ⊸ B) ::ₘ (Γ + Δ)) C
  /-- `⊤` can be made from anything -/
  | topR (Γ : Multiset (Formula α)) : Proof Γ top
  /-- to make `A & B`, make each of them from the same resources -/
  | ampR {Γ : Multiset (Formula α)} {A B : Formula α} : Proof Γ A → Proof Γ B → Proof Γ (amp A B)
  /-- from `A & B` one can take `A` -/
  | ampL₁ {Γ : Multiset (Formula α)} {A C : Formula α} (B : Formula α) :
      Proof (A ::ₘ Γ) C → Proof (amp A B ::ₘ Γ) C
  /-- from `A & B` one can take `B` -/
  | ampL₂ {Γ : Multiset (Formula α)} {B C : Formula α} (A : Formula α) :
      Proof (B ::ₘ Γ) C → Proof (amp A B ::ₘ Γ) C
  /-- from `0` anything follows -/
  | zeroL (Γ : Multiset (Formula α)) (C : Formula α) : Proof (zero ::ₘ Γ) C
  /-- `A ⊕ B` can be made from `A` -/
  | plusR₁ {Γ : Multiset (Formula α)} {A : Formula α} (B : Formula α) :
      Proof Γ A → Proof Γ (plus A B)
  /-- `A ⊕ B` can be made from `B` -/
  | plusR₂ {Γ : Multiset (Formula α)} {B : Formula α} (A : Formula α) :
      Proof Γ B → Proof Γ (plus A B)
  /-- to use `A ⊕ B`, be prepared for both -/
  | plusL {Γ : Multiset (Formula α)} {A B C : Formula α} :
      Proof (A ::ₘ Γ) C → Proof (B ::ₘ Γ) C → Proof (plus A B ::ₘ Γ) C
  /-- promotion: what is made from reusable resources only is reusable -/
  | bangR {Γ : Multiset (Formula α)} {A : Formula α} :
      Proof (Γ.map bang) A → Proof (Γ.map bang) (bang A)
  /-- dereliction: `!A` can be used as one `A` -/
  | derelict {Γ : Multiset (Formula α)} {A C : Formula α} :
      Proof (A ::ₘ Γ) C → Proof (bang A ::ₘ Γ) C
  /-- `!A` can be thrown away -/
  | weaken {Γ : Multiset (Formula α)} {C : Formula α} (A : Formula α) :
      Proof Γ C → Proof (bang A ::ₘ Γ) C
  /-- `!A` can be copied -/
  | contract {Γ : Multiset (Formula α)} {A C : Formula α} :
      Proof (bang A ::ₘ bang A ::ₘ Γ) C → Proof (bang A ::ₘ Γ) C

namespace Proof

/-- The proof tree does not use the cut rule. -/
def CutFree : {Γ : Multiset (Formula α)} → {A : Formula α} → Proof Γ A → Prop
  | _, _, cut _ _ => False
  | _, _, ax _ | _, _, oneR | _, _, topR _ | _, _, zeroL _ _ => True
  | _, _, oneL p | _, _, tensorL p | _, _, lolliR p | _, _, ampL₁ _ p | _, _, ampL₂ _ p
  | _, _, plusR₁ _ p | _, _, plusR₂ _ p | _, _, bangR p | _, _, derelict p | _, _, weaken _ p
  | _, _, contract p => p.CutFree
  | _, _, tensorR p q | _, _, lolliL p q | _, _, ampR p q | _, _, plusL p q =>
    p.CutFree ∧ q.CutFree

/-- Every identity axiom in the proof tree is `p ⊢ p` for an atom `p`. -/
def AtomicAxioms : {Γ : Multiset (Formula α)} → {A : Formula α} → Proof Γ A → Prop
  | _, _, ax A => ∃ p, A = atom p
  | _, _, oneR | _, _, topR _ | _, _, zeroL _ _ => True
  | _, _, oneL p | _, _, tensorL p | _, _, lolliR p | _, _, ampL₁ _ p | _, _, ampL₂ _ p
  | _, _, plusR₁ _ p | _, _, plusR₂ _ p | _, _, bangR p | _, _, derelict p | _, _, weaken _ p
  | _, _, contract p => p.AtomicAxioms
  | _, _, cut p q | _, _, tensorR p q | _, _, lolliL p q | _, _, ampR p q | _, _, plusL p q =>
    p.AtomicAxioms ∧ q.AtomicAxioms

/-- The sequents that occur in a proof tree, the end sequent included. -/
def sequents : {Γ : Multiset (Formula α)} → {A : Formula α} → Proof Γ A →
    Set (Multiset (Formula α) × Formula α)
  | _, _, ax A => {({A}, A)}
  | _, _, cut (Γ := Γ) (Δ := Δ) (C := C) p q => insert (Γ + Δ, C) (p.sequents ∪ q.sequents)
  | _, _, oneR => {(0, one)}
  | _, _, oneL (Γ := Γ) (C := C) p => insert (one ::ₘ Γ, C) p.sequents
  | _, _, tensorR (Γ := Γ) (Δ := Δ) (A := A) (B := B) p q =>
    insert (Γ + Δ, A ⊗ B) (p.sequents ∪ q.sequents)
  | _, _, tensorL (Γ := Γ) (A := A) (B := B) (C := C) p => insert ((A ⊗ B) ::ₘ Γ, C) p.sequents
  | _, _, lolliR (Γ := Γ) (A := A) (B := B) p => insert (Γ, A ⊸ B) p.sequents
  | _, _, lolliL (Γ := Γ) (Δ := Δ) (A := A) (B := B) (C := C) p q =>
    insert ((A ⊸ B) ::ₘ (Γ + Δ), C) (p.sequents ∪ q.sequents)
  | _, _, topR Γ => {(Γ, top)}
  | _, _, ampR (Γ := Γ) (A := A) (B := B) p q => insert (Γ, amp A B) (p.sequents ∪ q.sequents)
  | _, _, ampL₁ (Γ := Γ) (A := A) (C := C) B p => insert (amp A B ::ₘ Γ, C) p.sequents
  | _, _, ampL₂ (Γ := Γ) (B := B) (C := C) A p => insert (amp A B ::ₘ Γ, C) p.sequents
  | _, _, zeroL Γ C => {(zero ::ₘ Γ, C)}
  | _, _, plusR₁ (Γ := Γ) (A := A) B p => insert (Γ, plus A B) p.sequents
  | _, _, plusR₂ (Γ := Γ) (B := B) A p => insert (Γ, plus A B) p.sequents
  | _, _, plusL (Γ := Γ) (A := A) (B := B) (C := C) p q =>
    insert (plus A B ::ₘ Γ, C) (p.sequents ∪ q.sequents)
  | _, _, bangR (Γ := Γ) (A := A) p => insert (Γ.map bang, bang A) p.sequents
  | _, _, derelict (Γ := Γ) (A := A) (C := C) p => insert (bang A ::ₘ Γ, C) p.sequents
  | _, _, weaken (Γ := Γ) (C := C) A p => insert (bang A ::ₘ Γ, C) p.sequents
  | _, _, contract (Γ := Γ) (A := A) (C := C) p => insert (bang A ::ₘ Γ, C) p.sequents

/-- The end sequent occurs in the proof tree. -/
theorem mem_sequents (p : Proof Γ A) : (Γ, A) ∈ p.sequents := by
  cases p <;> simp [sequents]

end Proof

/-- `B` is a subformula of a formula of the sequent `Γ ⊢ A`. -/
def OccursIn (B : Formula α) (Γ : Multiset (Formula α)) (A : Formula α) : Prop :=
  B.Subformula A ∨ ∃ C ∈ Γ, B.Subformula C

/-- If the formulas of a sequent occur in a second sequent, then so do their subformulas. -/
theorem OccursIn.trans (h : OccursIn B Γ A) (hA : OccursIn A Δ C)
    (hΓ : ∀ D ∈ Γ, OccursIn D Δ C) : OccursIn B Δ C := by
  have key : ∀ D, B.Subformula D → OccursIn D Δ C → OccursIn B Δ C := fun D hBD hD =>
    hD.imp hBD.trans fun ⟨E, hE, hDE⟩ => ⟨E, hE, hBD.trans hDE⟩
  rcases h with h | ⟨D, hD, h⟩
  · exact key A h hA
  · exact key D h (hΓ D hD)

/-- **Subformula property.** Every formula of every sequent in a cut-free proof of `Γ ⊢ A` is a
subformula of a formula of `Γ ⊢ A`. -/
theorem Proof.sequents_subformula (p : Proof Γ A) (hp : p.CutFree)
    {s : Multiset (Formula α) × Formula α} (hs : s ∈ p.sequents) {B : Formula α}
    (hB : B = s.2 ∨ B ∈ s.1) : OccursIn B Γ A := by
  have here {Γ : Multiset (Formula α)} {A : Formula α} (h : B = A ∨ B ∈ Γ) : OccursIn B Γ A := by
    rcases h with rfl | h
    exacts [.inl (.refl B), .inr ⟨B, h, .refl B⟩]
  have side {D C : Formula α} {Δ : Multiset (Formula α)} (h : D ∈ Δ) : OccursIn D Δ C :=
    .inr ⟨D, h, .refl D⟩
  have left {D E C : Formula α} {Δ : Multiset (Formula α)} (h : D.Subformula E) :
      OccursIn D (E ::ₘ Δ) C := .inr ⟨E, Multiset.mem_cons_self E Δ, h⟩
  have goal {C : Formula α} {Δ : Multiset (Formula α)} : OccursIn C Δ C := .inl (.refl C)
  induction p with
  | cut => exact hp.elim
  | ax | oneR | topR | zeroL => cases hs; exact here hB
  | oneL p ih | weaken _ p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · exact (ih hp hs).trans goal fun D hD => side (Multiset.mem_cons_of_mem hD)
  | tensorR p q ihp ihq =>
    rcases hs with rfl | hs | hs
    · exact here hB
    · exact (ihp hp.1 hs).trans (.inl (.inr (.inl (.refl _))))
        fun D hD => side (Multiset.mem_add.mpr (.inl hD))
    · exact (ihq hp.2 hs).trans (.inl (.inr (.inr (.refl _))))
        fun D hD => side (Multiset.mem_add.mpr (.inr hD))
  | tensorL p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · refine (ih hp hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inl (.refl _)))
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inr (.refl _)))
      · exact side (Multiset.mem_cons_of_mem hD)
  | lolliR p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · refine (ih hp hs).trans (.inl (.inr (.inr (.refl _)))) fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact .inl (.inr (.inl (.refl _)))
      · exact side hD
  | lolliL p q ihp ihq =>
    rcases hs with rfl | hs | hs
    · exact here hB
    · exact (ihp hp.1 hs).trans (left (.inr (.inl (.refl _))))
        fun D hD => side (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inl hD)))
    · refine (ihq hp.2 hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inr (.refl _)))
      · exact side (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inr hD)))
  | ampR p q ihp ihq =>
    rcases hs with rfl | hs | hs
    · exact here hB
    · exact (ihp hp.1 hs).trans (.inl (.inr (.inl (.refl _)))) fun D hD => side hD
    · exact (ihq hp.2 hs).trans (.inl (.inr (.inr (.refl _)))) fun D hD => side hD
  | plusR₁ _ p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · exact (ih hp hs).trans (.inl (.inr (.inl (.refl _)))) fun D hD => side hD
  | plusR₂ _ p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · exact (ih hp hs).trans (.inl (.inr (.inr (.refl _)))) fun D hD => side hD
  | ampL₁ _ p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · refine (ih hp hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inl (.refl _)))
      · exact side (Multiset.mem_cons_of_mem hD)
  | ampL₂ _ p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · refine (ih hp hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inr (.refl _)))
      · exact side (Multiset.mem_cons_of_mem hD)
  | plusL p q ihp ihq =>
    rcases hs with rfl | hs | hs
    · exact here hB
    · refine (ihp hp.1 hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inl (.refl _)))
      · exact side (Multiset.mem_cons_of_mem hD)
    · refine (ihq hp.2 hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.inr (.refl _)))
      · exact side (Multiset.mem_cons_of_mem hD)
  | bangR p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · exact (ih hp hs).trans (.inl (.inr (.refl _))) fun D hD => side hD
  | derelict p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · refine (ih hp hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.inr (.refl _))
      · exact side (Multiset.mem_cons_of_mem hD)
  | contract p ih =>
    rcases hs with rfl | hs
    · exact here hB
    · refine (ih hp hs).trans goal fun D hD => ?_
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · exact left (.refl _)
      · exact side hD

/-- `Γ ⊢ A` has a proof tree. Cuts are allowed. -/
def Derivable (Γ : Multiset (Formula α)) (A : Formula α) : Prop :=
  Nonempty (Proof Γ A)

namespace Derivable

/-- The identity axiom. -/
theorem ax (A : Formula α) : Derivable {A} A := ⟨.ax A⟩

/-- The cut rule: a derivable formula can be used in place of an assumption. -/
theorem cut (h : Derivable Γ A) (h' : Derivable (A ::ₘ Δ) C) : Derivable (Γ + Δ) C :=
  let ⟨p⟩ := h; let ⟨q⟩ := h'; ⟨.cut p q⟩

/-- Cut for two sequents with one formula on the left. -/
theorem trans (h : Derivable {A} B) (h' : Derivable {B} C) : Derivable {A} C := by
  simpa using h.cut (Δ := 0) h'

/-- `A ⊸ B` is derivable from `Γ` iff `B` is derivable from `Γ` and `A`. -/
theorem lolli_iff : Derivable Γ (A ⊸ B) ↔ Derivable (A ::ₘ Γ) B := by
  refine ⟨fun h => ?_, fun ⟨p⟩ => ⟨.lolliR p⟩⟩
  have use : Derivable ((A ⊸ B) ::ₘ ({A} + 0)) B := ⟨.lolliL (.ax A) (.ax B)⟩
  have hcut := h.cut use
  rwa [Multiset.add_zero, Multiset.add_comm, Multiset.singleton_add] at hcut

/-- `A ⊗ B` on the left says the same as `A` and `B`. -/
theorem tensor_left_iff : Derivable ((A ⊗ B) ::ₘ Γ) C ↔ Derivable (A ::ₘ B ::ₘ Γ) C := by
  refine ⟨fun h => ?_, fun ⟨p⟩ => ⟨.tensorL p⟩⟩
  have pair : Derivable ({A} + {B}) (A ⊗ B) := ⟨.tensorR (.ax A) (.ax B)⟩
  simpa using pair.cut h

/-- `A & B` is derivable iff both parts are, each from all of `Γ`. -/
theorem amp_iff : Derivable Γ (amp A B) ↔ Derivable Γ A ∧ Derivable Γ B := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨⟨p⟩, ⟨q⟩⟩ => ⟨.ampR p q⟩⟩
  · simpa using h.cut (Δ := 0) ⟨.ampL₁ B (.ax A)⟩
  · simpa using h.cut (Δ := 0) ⟨.ampL₂ A (.ax B)⟩

/-- `A ⊕ B` on the left says that both cases are dealt with. -/
theorem plus_left_iff :
    Derivable (plus A B ::ₘ Γ) C ↔ Derivable (A ::ₘ Γ) C ∧ Derivable (B ::ₘ Γ) C := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨⟨p⟩, ⟨q⟩⟩ => ⟨.plusL p q⟩⟩
  · exact cut ⟨.plusR₁ B (.ax A)⟩ h
  · exact cut ⟨.plusR₂ A (.ax B)⟩ h

/-- The tensor of a list of formulas is derivable from the formulas. -/
theorem tensorList (l : List (Formula α)) :
    Derivable (l : Multiset (Formula α)) (.tensorList l) := by
  induction l with
  | nil => exact ⟨.oneR⟩
  | cons A l ih =>
    obtain ⟨p⟩ := ih
    exact ⟨.tensorR (.ax A) p⟩

/-- The tensor of a list on the left says the same as its members. -/
theorem tensorList_left_iff {l : List (Formula α)} :
    Derivable (.tensorList l ::ₘ Γ) C ↔ Derivable ((l : Multiset (Formula α)) + Γ) C := by
  refine ⟨(tensorList l).cut, fun h => ?_⟩
  induction l generalizing Γ with
  | nil => exact let ⟨p⟩ := h; ⟨.oneL (by simpa using p)⟩
  | cons A l ih =>
    refine tensor_left_iff.mpr ?_
    rw [Multiset.cons_swap]
    refine ih ?_
    rwa [Multiset.add_cons, ← Multiset.cons_add]

end Derivable

end LinearLogic
