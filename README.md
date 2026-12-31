# linear-logic

[![CI](https://github.com/moenarch-research/linear-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/linear-logic/actions/workflows/ci.yml)

Intuitionistic linear logic with tensor, linear implication, the additives and `!`, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/linear-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/linear-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`LinearLogic.Sequent`](LinearLogic/Sequent.lean) | formulas; proof trees for sequents with multisets on the left and one formula on the right; the subformula property of cut-free proofs |
| [`LinearLogic.Quantale`](LinearLogic/Quantale.lean) | values of formulas in a commutative quantale (Mathlib’s `IsQuantale`), interpretations of `!`, soundness |
| [`LinearLogic.Phase`](LinearLogic/Phase.lean) | phase spaces and the quantale of their facts; which atoms give which; contraction and weakening fail |
| [`LinearLogic.CutElimination`](LinearLogic/CutElimination.lean) | cut elimination for the whole calculus, including `!`; completeness; consistency; the disjunction property |
| [`LinearLogic.Decision`](LinearLogic/Decision.lean) | a proof search that decides sequents without `!`, usable with `decide` |
| [`LinearLogic.PetriNet`](LinearLogic/PetriNet.lean) | reachability in a Petri net is derivability in linear logic |

For example:

```lean
theorem Proof.cut_elimination (p : Proof Γ A) : ∃ q : Proof Γ A, q.CutFree ∧ q.AtomicAxioms

theorem derivable_atoms_iff {s : Multiset α} {l : List α} :
    Derivable (s.map atom) (tensorList (l.map atom)) ↔ s = l

theorem PetriNet.derivable_iff_reaches {l : List α} :
    Derivable (N.map Transition.toFormula + m.map atom) (tensorList (l.map atom)) ↔ N.Reaches m l
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "LinearLogic"
git = "https://github.com/moenarch-research/linear-logic"
rev = "v0.1.0"
```

Then `import LinearLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The logic is propositional and intuitionistic: one formula on the right, no `⅋`, no `?` and no linear negation. Classical linear logic is not covered, apart from Girard’s phase spaces as one way to get a phase space.

Cut elimination is proved with Okada’s phase-space argument. It shows that a cut-free proof exists. The step-by-step rewriting of proofs, and its termination, are not formalised.

In the semantics `!` is read through a chosen submonoid of elements that can be thrown away and copied. Soundness holds for every choice. Completeness is proved for all choices together. It fails if only the unit is reusable, and nothing is proved about the choice of all such elements.

The decision procedure covers formulas without `!`. It is an exhaustive search that takes exponential time. Nothing is proved here about decidability with `!`.

## Related work

* [CSLib](https://github.com/leanprover/cslib) has classical linear logic with proof trees, logical equivalences, the expansion of identity axioms and phase semantics. When we looked, cut elimination and completeness were on its list of open tasks. It also has a library of Petri nets, without a connection to linear logic.
* [LinearLogic](https://github.com/FormalizedFormalLogic/LinearLogic) of the project Formalized Formal Logic has calculi for classical linear logic, also with quantifiers, and for several fragments, and it has phase spaces, coherence spaces and Girard’s geometry of interaction. We found no cut-elimination theorem in it.
* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, has phase spaces after Okada and a completeness theorem for intuitionistic linear logic without `!`, with respect to a semantics of atomic rules.
* [MeTTapedia](https://github.com/zariuq/MeTTapedia) proves for a calculus with tensor and declared rules that proofs correspond to runs of multiset rewriting. This is close to the theorem on Petri nets here, which uses the full calculus and expresses the transitions by formulas with `!`.
* [petri-nets-lean4](https://github.com/franck44/petri-nets-lean4) treats Petri nets themselves, with covering graphs.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests run the proof search on all 1849 sequents between 43 small formulas. They check that everything it finds is true in a finite model, and compare the number of derivable sequents with that of a separate implementation.

## References

* J.-Y. Girard, *Linear logic*, Theoretical Computer Science 50 (1987)
* J.-Y. Girard and Y. Lafont, *Linear logic and lazy computation*, TAPSOFT ’87
* V. M. Abrusci, *Sequent calculus for intuitionistic linear propositional logic*, in: Mathematical Logic (1990)
* D. N. Yetter, *Quantales and (noncommutative) linear logic*, Journal of Symbolic Logic 55 (1990)
* A. S. Troelstra, *Lectures on Linear Logic*, CSLI Lecture Notes 29 (1992)
* C. A. Gunter and V. Gehlot, *Nets as tensor theories*, in: Proceedings of the Tenth International Conference on Application and Theory of Petri Nets (1989)
* U. Engberg and G. Winskel, *Completeness results for linear logic on Petri nets*, Annals of Pure and Applied Logic 86 (1997)
* Y. Lafont, *Linear Logic Pages*, lecture notes (1999)
* M. Okada, *Phase semantic cut-elimination and normalization proofs of first- and higher-order linear logic*, Theoretical Computer Science 227 (1999)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
