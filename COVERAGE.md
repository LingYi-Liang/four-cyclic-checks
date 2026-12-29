# Proof coverage

The identifiers below use the numbering in [the archived preprint](https://doi.org/10.5281/zenodo.25732070). The proof establishes the full finite theorem and the stated real-line consequence under their original hypotheses. Several intermediate arguments take a different route. The [technical guide](PROOF.md) explains these choices.

## Endpoints

| Statement | Lean declaration |
|---|---|
| Theorem 1.1, precise finite type | [`Paper.full`](OrderFour/MainTheorem.lean) |
| One choice before all partners | [`Paper.fixed_spectrum`](OrderFour/MainTheorem.lean) |
| Finite theorem with explicit exponentials and remainder tests | [`Statement.theorem_one`](OrderFour/TheoremOne.lean) |
| Periodic spectrum of a bounded measure-one set | [`Paper.periodic`](OrderFour/MainTheorem.lean), [`Statement.periodic_grid`](OrderFour/PeriodicGrid.lean) |
| Existence of labelled records for each sign | [`Process.diagrams`](OrderFour/CompleteDiagram.lean) |
| Examples realizing every possible size | [`Statement.realised`](OrderFour/Examples.lean) |

## Separately stated targets

The [independent specification](repro/Independent.lean) uses only Mathlib and [two short definition files](repro/Fuglede). [Four.lean](repro/Four.lean) connects the proof to the five targets below. The [reproduction guide](repro/README.md) describes how to compare them with the exported proofs.

| Target in `CheckPaper` | Source of its proof |
|---|---|
| `allConclusions` | `Statement.theorem_one` |
| `shared` | `Paper.fixed_spectrum` and `Statement.specified_digits` |
| `attained` | `Statement.realised` |
| `periodic` | `Statement.periodic_grid` |
| `limitedLine` | `Paper.periodic` applied to the orthogonality part of the specified spectrum |

[Proof-term tracing](repro/paths.py) follows references in types and bodies within `OrderFour`. The [recorded graph](repro/results/reachability.json) for `Paper.full` reaches 1,500 public theorems across 364 modules, including `Process.diagrams`. It has no path to `Paper.conditional`, `Paper.Remaining` or `Paper.outer`. The union for six library entry points contains 1,556 public theorems across 375 modules. These counts describe dependencies. The full library audit separately checks all 1,790 public theorem declarations.

## Proof map

| Preprint | Source | What the proof depends on |
|---|---|---|
| Theorem 1.1 | [Endpoint](OrderFour/Endpoint.lean), [Paper](OrderFour/Paper.lean) | Exact reflected zeros, their counts, size, separation in both orientations and tiling are derived from the first-difference property. The unrestricted property is equivalent to the finite claim. |
| Section 2 | [Spectral](OrderFour/Spectral.lean), [Shears](OrderFour/Shears.lean), [Deformation](OrderFour/Deformation.lean), [Saturation](OrderFour/Saturation.lean), [Partitions](OrderFour/Partitions.lean) | Actual characters, two sign matrices, the area bound and wave identities. |
| Proposition 2.1 | [Program](OrderFour/Program.lean), [Diagram](OrderFour/Diagram.lean) | [PartitionProcess](OrderFour/PartitionProcess.lean) proves existence of the unlabelled sequence. [Tape](OrderFour/Tape.lean) and [CompleteDiagram](OrderFour/CompleteDiagram.lean) derive the marks, paths, cuts and both entrances from that sequence. |
| Lemmas 3.1–3.3, Corollaries 3.4–3.5 | [CompletePaths](OrderFour/CompletePaths.lean), [Grid](OrderFour/Grid.lean), [Intersection](OrderFour/Intersection.lean), [Uniqueness](OrderFour/Uniqueness.lean), [Targets](OrderFour/Targets.lean) | The two-tree proofs use valid selections on the labelled populations. |
| Lemmas 4.1–4.2 | [Maximal](OrderFour/Maximal.lean), [Past](OrderFour/Past.lean), [Track](OrderFour/Track.lean) | A phase-ratio invariant replaces the last-meeting argument and suffices to propagate masks through a restoration. |
| Proposition 4.3, Corollary 4.4 | [Completion](OrderFour/Completion.lean), [Arrival](OrderFour/Arrival.lean), [Cut](OrderFour/Cut.lean), [BlockAtCut](OrderFour/BlockAtCut.lean), [Entrance](OrderFour/Entrance.lean) | An unfiltered program produces the filtered runs. Fragments read up to the same cut prove the product description of passing entries. Initial trees supply the first visits. |
| Lemmas 5.1–5.2 | [Polarity](OrderFour/Polarity.lean), [Nested](OrderFour/Nested.lean), [Successive](OrderFour/Successive.lean), [Passage](OrderFour/Passage.lean) | Local changes, their incidence on cells, and intervening odd operations imply a common type along each path. |
| Proposition 5.3 and Lemma 6.1 | [DirectMask](OrderFour/DirectMask.lean), [OddRing](OrderFour/OddRing.lean), [direction argument](DIRECTION.md) | A direct signed-cover proof supplies the needed type identity. The construction of the global projections in the text is bypassed. |
| Lemma 6.2, Proposition 6.3 | [Single](OrderFour/Single.lean), [Join](OrderFour/Join.lean), [Physical](OrderFour/Physical.lean), [TwoSigns](OrderFour/TwoSigns.lean) | Comparing two systems of a single sign each yields matching physical masks and the binary test. |
| Lemmas 7.1–7.2, Proposition 7.3 | [Reverse](OrderFour/Reverse.lean), [Extension](OrderFour/Extension.lean), [FirstCuts](OrderFour/FirstCuts.lean), [Assembly](OrderFour/Assembly.lean) | Simultaneous skips, extension to stopping populations and the common-type proof use two oriented sheets and overlap information derived from the records. |
| Periodic consequence | [Fibre](OrderFour/Fibre.lean), [Lift](OrderFour/Lift.lean) | The real-line implication from a finite common complement is proved, including the null set and lift. It concerns the stated class of frequencies. |
| Appendix A | [WaveTable](OrderFour/WaveTable.lean), [Support](OrderFour/Support.lean), [Geometry](OrderFour/Geometry.lean), [InteriorWeights](OrderFour/InteriorWeights.lean) | The weighted comparisons, support restrictions, preliminary switches and two-neighbour recovery are available. |
| Appendix B | [SolidMove](OrderFour/SolidMove.lean), [ConstantLine](OrderFour/ConstantLine.lean), [Majority](OrderFour/Majority.lean), [RestorePlan](OrderFour/RestorePlan.lean), [AtMostTwo](OrderFour/AtMostTwo.lean) | In a nonempty group with at most two colours, one obtains a preliminary split or a skip or line, possibly after restorations. This includes both cases of the two-colour separation test. [RestoreLine](OrderFour/RestoreLine.lean) yields a move also when every state of a group is proper. The execution proof is in [RealizeStrip](OrderFour/RealizeStrip.lean) and [ReachDepth](OrderFour/ReachDepth.lean). |
| Appendices C–D | [WholePattern](OrderFour/WholePattern.lean), [InteriorSplit](OrderFour/InteriorSplit.lean), [Restore](OrderFour/Restore.lean) | The parity pattern, several local comparisons and sign inversion are available. [WholeCases](OrderFour/WholeCases.lean) isolates the remaining alternatives with three or four colours. A repeated colour gives the detection lemma. [ParallelChange](OrderFour/ParallelChange.lean) proves the detected half-size test and [WidePosition](OrderFour/WidePosition.lean) proves the restoration step in D.1. [Matching](OrderFour/Matching.lean) and [DoubleLines](OrderFour/DoubleLines.lean) close the local diagonal alternative. [FullSheet](OrderFour/FullSheet.lean), [ParallelMove](OrderFour/ParallelMove.lean) and [ThreeFork](OrderFour/ThreeFork.lean) close the full table and every parallel case with a separated row pair of different colours. [LocalReduction](OrderFour/LocalReduction.lean) isolates the ternary line with no such pair, excluded below. |
| Appendix E | [BoundaryMove](OrderFour/BoundaryMove.lean), [LastGrid](OrderFour/LastGrid.lean) | The one-axis alternatives and terminal switches are proved under the stage hypotheses. [BothTrees](OrderFour/BothTrees.lean) proves both arithmetic inductions for Lemma E.1 at the level of counts. [ResidueTrees](OrderFour/ResidueTrees.lean) derives the count laws from labelled residue data and the spectral equations. The assignments are constructed in [QPrefixes](OrderFour/QPrefixes.lean) and [ReturnParity](OrderFour/ReturnParity.lean). [HiddenRows](OrderFour/HiddenRows.lean) derives the pattern. [RebasedColumns](OrderFour/RebasedColumns.lean) changes origins. [InteriorProgress](OrderFour/InteriorProgress.lean) excludes the ternary case and gives a candidate at any reached two-axis group. See [LeastStage](OrderFour/LeastStage.lean) for the termination argument and [FinalDepth](OrderFour/FinalDepth.lean) for the last cut. |

The illustrative examples and literature discussion in the PDF are outside the proof target. This formalization concerns the stated family of cyclic groups and its periodic application. It does not settle the one-dimensional Fuglede conjecture.

## How to read a successful run

[Statements.lean](Statements.lean) assigns `@OrderFour.Paper.full` to the original `OrderFour.Contract.Full` type. It checks the fixed-spectrum quantifier order, the conclusion for the first differences in each set’s own zero positions, both intermediate construction inputs and the periodic statement. The [alternative formulation](OrderFour/Literal.lean) uses no internal process records.

[verify.py](verify.py) checks the import list, the public theorem inventory, the output of the transitive axiom audit and the general target type. The extra `--replay` flag replays the library and its dependencies in a fresh Lean kernel environment. No additional model or external proof oracle is required.

As a negative control, the older reduction `Paper.conditional` still fails the same direct assignment, since it expects a construction argument and returns a conjunction. [Paper.construction](OrderFour/MainTheorem.lean) now derives its input from the spectral data. The proof of `Paper.full` uses the general construction directly.
