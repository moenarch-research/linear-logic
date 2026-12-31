/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearLogic

/-! Worked examples: Girard's cigarettes, a vending machine, chemistry as a Petri net, and the usual
equivalences of linear logic. -/

namespace LinearLogicTest

open LinearLogic Formula

/-! ### Girard's cigarettes: a dollar buys Camels or Marlboros -/

/-- What is on the table. -/
inductive Item
  | dollar | camel | marlboro
  deriving DecidableEq

/-- A dollar. -/
abbrev dollar : Formula Item := atom .dollar

/-- A pack of Camels. -/
abbrev camel : Formula Item := atom .camel

/-- A pack of Marlboros. -/
abbrev marlboro : Formula Item := atom .marlboro

/-- One dollar buys a pack of Camels; one dollar buys a pack of Marlboros. -/
def offers : Multiset (Formula Item) :=
  {dollar ⊸ camel, dollar ⊸ marlboro}

/-- With one dollar one has the choice between the two, if both offers may be left unused. -/
example : Derivable {dollar, bang (dollar ⊸ camel),
      bang (dollar ⊸ marlboro)}
    (amp camel marlboro) := by
  have buy (B : Formula Item) : Derivable ((dollar ⊸ B) ::ₘ ({dollar} + 0)) B :=
    ⟨.lolliL (.ax _) (.ax _)⟩
  obtain ⟨p⟩ := buy camel
  obtain ⟨q⟩ := buy marlboro
  refine Derivable.amp_iff.mpr ⟨?_, ?_⟩
  · have := (Proof.weaken (dollar ⊸ marlboro) (.derelict p))
    refine ⟨?_⟩
    convert this using 1
    decide
  · have := (Proof.weaken (dollar ⊸ camel) (.derelict q))
    refine ⟨?_⟩
    convert this using 1
    decide

/-- One dollar does not buy both packs. -/
example : ¬ Derivable (dollar ::ₘ offers) (camel ⊗ marlboro) := by
  rw [derivable_iff_search (by decide) (by decide)]
  decide +kernel

/-- Two dollars buy both packs. -/
example : Derivable (dollar ::ₘ dollar ::ₘ offers) (camel ⊗ marlboro) := by
  rw [derivable_iff_search (by decide) (by decide)]
  decide +kernel

/-! ### A vending machine as a Petri net -/

/-- The places of the vending machine. -/
inductive Place
  | euro | halfEuro | coffee
  deriving DecidableEq

/-- Changing a euro into two halves, and coffee for three halves. -/
def machine : PetriNet Place :=
  {⟨[.euro], [.halfEuro, .halfEuro]⟩, ⟨[.halfEuro, .halfEuro, .halfEuro], [.coffee]⟩}

theorem change (m : Multiset Place) :
    machine.Step (.euro ::ₘ m) (.halfEuro ::ₘ .halfEuro ::ₘ m) :=
  ⟨⟨[.euro], [.halfEuro, .halfEuro]⟩, by simp [machine], m, rfl, by
    simp [← Multiset.cons_coe]⟩

theorem brew (m : Multiset Place) :
    machine.Step (.halfEuro ::ₘ .halfEuro ::ₘ .halfEuro ::ₘ m) (.coffee ::ₘ m) :=
  ⟨⟨[.halfEuro, .halfEuro, .halfEuro], [.coffee]⟩, by simp [machine], m,
    by simp [← Multiset.cons_coe], rfl⟩

/-- Two euros make a coffee, with one half euro left. -/
theorem machine_reaches :
    machine.Reaches {.euro, .euro} ([.coffee, .halfEuro] : List Place) := by
  refine .head (change {.euro}) (.head ?_ (.single (brew {.halfEuro})))
  have := change {.halfEuro, .halfEuro}
  convert this using 1
  decide

/-- The same as a derivation in linear logic. -/
example : Derivable
    (machine.map Transition.toFormula + Multiset.map atom {Place.euro, Place.euro})
    (tensorList [atom .coffee, atom .halfEuro]) :=
  PetriNet.derivable_iff_reaches.mpr machine_reaches

/-- The value of a marking in half euros. -/
def worth (m : Multiset Place) : ℕ :=
  (m.map fun | .euro => 2 | .halfEuro => 1 | .coffee => 3).sum

theorem worth_eq {m m' : Multiset Place} (h : machine.Reaches m m') : worth m = worth m' := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨t, ht, r, rfl, rfl⟩ := h
    rw [ih]
    simp only [machine, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [worth]

/-- One euro does not make a coffee. The proof goes through runs of the net. -/
example : ¬ Derivable
    (machine.map Transition.toFormula + Multiset.map atom {Place.euro})
    (tensorList [atom .coffee]) := fun h =>
  absurd (worth_eq (PetriNet.derivable_iff_reaches (l := [Place.coffee]).mp h)) (by decide)

/-! ### Laws -/

variable {α : Type} (A B C : Formula α)

/-- The exponential turns the additive into the multiplicative
conjunction, `!(A & B) ⊢ !A ⊗ !B`. -/
example : Derivable {bang (amp A B)} (bang A ⊗ bang B) := by
  have hA : Proof ((({amp A B} : Multiset (Formula α))).map bang) (bang A) :=
    .bangR (.derelict (Γ := 0) (.ampL₁ B (.ax A)))
  have hB : Proof ((({amp A B} : Multiset (Formula α))).map bang) (bang B) :=
    .bangR (.derelict (Γ := 0) (.ampL₂ A (.ax B)))
  exact ⟨.contract (Γ := 0) (.tensorR hA hB)⟩

/-- `!A ⊗ !B ⊢ !(A & B)`. -/
example : Derivable {bang A ⊗ bang B} (bang (amp A B)) := by
  refine Derivable.tensor_left_iff.mpr ⟨.bangR (Γ := {A, B}) (.ampR ?_ ?_)⟩
  · have := Proof.weaken B (.derelict (Γ := 0) (.ax A))
    convert this using 1
    exact Multiset.cons_swap (bang A) (bang B) 0
  · exact .weaken A (.derelict (Γ := 0) (.ax B))

/-- Currying. -/
example (Γ : Multiset (Formula α)) :
    Derivable Γ (A ⊗ B ⊸ C) ↔ Derivable Γ (A ⊸ B ⊸ C) := by
  simp only [Derivable.lolli_iff, Derivable.tensor_left_iff]
  rw [Multiset.cons_swap]

/-- Contraction and weakening do hold for `!A`. -/
example : Derivable {bang A} (bang A ⊗ bang A) ∧ Derivable {bang A ⊗ B} B :=
  ⟨⟨.contract (Γ := 0) (.tensorR (.ax _) (.ax _))⟩, ⟨.tensorL (.weaken A (.ax B))⟩⟩

/-- Modus ponens uses up both premises. -/
example : Derivable {A, A ⊸ B} B := by
  have : Proof ((A ⊸ B) ::ₘ ({A} + 0)) B := .lolliL (.ax A) (.ax B)
  exact ⟨by convert this using 1; exact Multiset.cons_swap _ _ _⟩

/-- A cut, and the cut-free proof that the theorem gives for its end sequent. -/
example : ∃ q : Proof ({A} + 0 : Multiset (Formula α)) (plus A B), q.CutFree ∧ q.AtomicAxioms :=
  (Proof.cut (.ax A) (.plusR₁ B (.ax A))).cut_elimination

end LinearLogicTest
