/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import LinearLogic

/-!
# Two drinks for one euro?

A sign on a vending machine says: “If you put in one euro, you get a coffee.” A second sign says:
“If you put in one euro, you get a tea.” I put in one euro. Do I get a coffee and a tea?

According to the usual logic, yes. A premise may be used as often as one likes, and Lean accepts the
proof. It uses the euro `e` twice:
-/

namespace LinearLogicTest.Tour

open LinearLogic Formula

example (euro coffee tea : Prop) (one : euro → coffee) (two : euro → tea) (e : euro) :
    coffee ∧ tea :=
  ⟨one e, two e⟩

/-!
For sentences this is right: what is true stays true when it is used. For coins it is wrong. In
**linear logic**, which Jean-Yves Girard published in 1987, a premise is used exactly once, like a
coin.

# Every coin is spent once

`Derivable Γ A` says that `A` can be made from the things in `Γ`, and nothing is left over. `A ⊸ B`
is an offer: give `A` and you get `B`. `A ⊗ B` means both together. An offer is a thing, too, and it
can be used once.
-/

inductive Item
  | euro | coffee | tea
  deriving DecidableEq

abbrev euro : Formula Item := atom .euro
abbrev coffee : Formula Item := atom .coffee
abbrev tea : Formula Item := atom .tea

/-- One euro is not enough for both drinks. -/
example : ¬ Derivable {euro, euro ⊸ coffee, euro ⊸ tea} (coffee ⊗ tea) := by
  rw [derivable_iff_search (by decide) (by decide)]
  decide +kernel

/-- Two euros are enough. -/
example : Derivable {euro, euro, euro ⊸ coffee, euro ⊸ tea} (coffee ⊗ tea) := by
  rw [derivable_iff_search (by decide) (by decide)]
  decide +kernel

/-!
In general, simple things without offers can only be turned into exactly the same things. The
formula `tensorList` puts all things in a list together with `⊗`.
-/

example {α : Type} {s : Multiset α} {l : List α} :
    Derivable (s.map atom) (tensorList (l.map atom)) ↔ s = l :=
  derivable_atoms_iff

/-!
# “And” and “or” depend on who chooses

If things can be used only once, “coffee and tea” can mean two things: both on the table, or a
machine with two buttons where I press one. “Coffee or tea” is a third thing: a machine that decides
for itself what comes out.

| Formula | What it means |
| --- | --- |
| `A ⊗ B` | both together |
| `amp A B`, written `A & B` on paper | one of the two, and I choose |
| `plus A B`, written `A ⊕ B` on paper | one of the two, and I do not choose |

For a machine with buttons I can be sure to get a coffee. I can also be sure to get a tea. But I
cannot get both.
-/

/-- One euro for the choice between coffee and tea. -/
abbrev buttons : Formula Item := euro ⊸ amp coffee tea

example : Derivable {euro, buttons} coffee ∧ Derivable {euro, buttons} tea ∧
    ¬ Derivable {euro, buttons} (coffee ⊗ tea) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [derivable_iff_search (by decide) (by decide)]
  all_goals decide +kernel

/-- If the machine decides, I cannot be sure to get a coffee. -/
example : ¬ Derivable {euro, euro ⊸ plus coffee tea} coffee := by
  rw [derivable_iff_search (by decide) (by decide)]
  decide +kernel

/-!
# A machine that does not wear out

A real machine makes its offer again and again. For this there is the sign `!`, called `bang` in the
library. `!A` can be used as often as one likes, or not at all. So the usual “if … then” has not
disappeared. It is written `!A ⊸ B`.

Our next machine gives change: one euro becomes two halves. A coffee costs three halves.

```figure
e (0,0) "euro" "coin"
change (1.2,0) "change" .plain
h (2.4,-0.6) "half" "coin"
brew (1.2,-1.2) "brew" .plain
c (0,-1.2) "coffee" "drink" .accent
e -> change
change -> h "2"
h -> brew "3"
brew -> c
caption: “Change” takes one euro and gives two halves. “Brew” takes three halves and gives a coffee.
```

Such a system is called a **Petri net**. It consists of steps, and each step takes away some things
and adds others. `Reaches` says that some sequence of steps leads from the first stock to the
second.
-/

inductive Place
  | euro | half | coffee
  deriving DecidableEq

def change : Transition Place := ⟨[.euro], [.half, .half]⟩
def brew : Transition Place := ⟨[.half, .half, .half], [.coffee]⟩
def machine : PetriNet Place := {change, brew}

/-- Two euros become a coffee, and one half is left. -/
theorem two_euros : machine.Reaches {.euro, .euro} ([.coffee, .half] : List Place) :=
  .head (b := {.euro, .half, .half})
    ⟨change, by simp [machine], {.euro}, by decide, by decide⟩
    (.head (b := {.half, .half, .half, .half})
      ⟨change, by simp [machine], {.half, .half}, by decide, by decide⟩
      (.single ⟨brew, by simp [machine], {.half}, by decide, by decide⟩))

/-!
In linear logic each step becomes a formula of the form `!(… ⊸ …)`. The next theorem says that this
is an exact translation: a stock can be reached if and only if it can be derived. A run of the
machine is a proof, and from a proof one gets a run.
-/

example {α : Type} (N : PetriNet α) (m : Multiset α) (l : List α) :
    Derivable (N.map Transition.toFormula + m.map atom) (tensorList (l.map atom)) ↔
      N.Reaches m l :=
  PetriNet.derivable_iff_reaches

/-!
This helps in both directions. The run above gives a proof. And that there is *no* proof of a coffee
from one euro can be seen without logic: no step changes the total value. One euro is worth two
halves, and a coffee is worth three.
-/

/-- The value of a stock in halves. -/
def worth (m : Multiset Place) : ℕ :=
  (m.map fun | .euro => 2 | .half => 1 | .coffee => 3).sum

theorem worth_eq {m m' : Multiset Place} (h : machine.Reaches m m') :
    worth m = worth m' := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨t, ht, r, rfl, rfl⟩ := h
    obtain rfl | rfl : t = change ∨ t = brew := by simpa [machine] using ht
    all_goals simpa [worth, change, brew] using ih

example :
    ¬ Derivable (machine.map Transition.toFormula + ({.euro} : Multiset _).map atom)
      (tensorList [atom .coffee]) := by
  intro h
  have run : machine.Reaches {.euro} ([.coffee] : List Place) :=
    PetriNet.derivable_iff_reaches.mp h
  exact absurd (worth_eq run) (by decide)

/-!
# Proofs do not need detours

How did Lean find out above that one euro does not buy two drinks? It would have to look through all
proofs, and there are infinitely many. A proof may take detours: first make some thing `A` that
nobody has asked for, then use it up again. This step is called a **cut**, and `A` can be any
formula.

The main theorem of the library says that cuts are never necessary. If there is a proof, then there
is also one without cuts.
-/

example {α : Type} {Γ : Multiset (Formula α)} {A : Formula α} (p : Proof Γ A) :
    ∃ q : Proof Γ A, q.CutFree ∧ q.AtomicAxioms :=
  p.cut_elimination

/-!
In a proof without cuts only parts of the given formulas occur. If there is no `!` in them, then the
formulas get used up from step to step, and only finitely many attempts are left. The library tries
them all. This is what `derivable_iff_search` does in the examples, and Lean's kernel checks the
calculation.

With `!` this does not work, because things can be copied. Patrick Lincoln, John Mitchell, Andre
Scedrov and Natarajan Shankar showed in 1992 that no computer program can decide for all formulas of
linear logic whether they are provable. This is not proved in the library.

The proof of the theorem does not remove the cuts one after the other. It goes through a meaning for
the formulas, in which each formula stands for a set of stocks. So the theorem says that a proof
without cuts exists, but not how to get it from the given one.
-/

end LinearLogicTest.Tour
