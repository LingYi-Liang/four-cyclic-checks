# Proof coverage

The identifiers below use the numbering in [the archived preprint](https://doi.org/10.5281/zenodo.25732070). Some arguments have been replaced by shorter implications. A reduction with an unproved input is different from a proof from the original hypotheses.

## What can be checked now

- [Paper.outer](OrderFour/Paper.lean) proves the entire conjunction in Theorem 1.1 from the original spectral and congruence hypotheses with $m<2q$ or $mp\ge N$. The exponents are arbitrary positive integers. The lower range includes an independent ternary argument described in [RANGE.md](RANGE.md).
- [Paper.outer_common](OrderFour/Paper.lean) fixes the spectrum and its explicit complement before quantifying over the partner. [Paper.outer_periodic](OrderFour/Paper.lean) proves the fibre application in these ranges.
- [Paper.conditional](OrderFour/Paper.lean) covers all sizes **if supplied with** `Paper.Remaining`. The construction of its diagrams for every required pair is open in Lean.

## Proof map

| Preprint | Source | What the proof depends on |
|---|---|---|
| Theorem 1.1 | [Endpoint](OrderFour/Endpoint.lean), [Paper](OrderFour/Paper.lean) | Exact reflected zeros, their counts, size, separation in both orientations and tiling are derived from the first-difference property. The unrestricted property is equivalent to the finite claim. |
| Section 2 | [Spectral](OrderFour/Spectral.lean), [Shears](OrderFour/Shears.lean), [Deformation](OrderFour/Deformation.lean), [Saturation](OrderFour/Saturation.lean), [Partitions](OrderFour/Partitions.lean) | Actual characters, two sign matrices, the area bound and wave identities. |
| Proposition 2.1 | [Program](OrderFour/Program.lean), [Diagram](OrderFour/Diagram.lean) | Unfiltered changes are defined and many individual changes are constructed. **The existence of a full process with the required records is missing.** |
| Lemmas 3.1–3.3, Corollaries 3.4–3.5 | [CompletePaths](OrderFour/CompletePaths.lean), [Grid](OrderFour/Grid.lean), [Intersection](OrderFour/Intersection.lean), [Uniqueness](OrderFour/Uniqueness.lean), [Targets](OrderFour/Targets.lean) | The two-tree proofs use valid selections on the labelled populations. |
| Lemmas 4.1–4.2 | [Maximal](OrderFour/Maximal.lean), [Past](OrderFour/Past.lean), [Track](OrderFour/Track.lean) | A phase-ratio invariant replaces the last-meeting argument and suffices to propagate masks through a restoration. |
| Proposition 4.3, Corollary 4.4 | [Completion](OrderFour/Completion.lean), [Arrival](OrderFour/Arrival.lean), [Cut](OrderFour/Cut.lean), [BlockAtCut](OrderFour/BlockAtCut.lean), [Entrance](OrderFour/Entrance.lean) | An unfiltered program produces the filtered runs. Fragments read up to the same cut prove the product description of passing entries. Initial trees supply the first visits. |
| Lemmas 5.1–5.2 | [Polarity](OrderFour/Polarity.lean), [Nested](OrderFour/Nested.lean), [Successive](OrderFour/Successive.lean), [Passage](OrderFour/Passage.lean) | Local changes, their incidence on cells, and intervening odd operations imply a common type along each path. |
| Proposition 5.3 and Lemma 6.1 | [DirectMask](OrderFour/DirectMask.lean), [OddRing](OrderFour/OddRing.lean), [direction argument](DIRECTION.md) | A direct signed-cover proof supplies the needed type identity. The construction of the global projections in the text is bypassed. |
| Lemma 6.2, Proposition 6.3 | [Single](OrderFour/Single.lean), [Join](OrderFour/Join.lean), [Physical](OrderFour/Physical.lean), [TwoSigns](OrderFour/TwoSigns.lean) | Comparing two systems of a single sign each yields matching physical masks and the binary test. |
| Lemmas 7.1–7.2, Proposition 7.3 | [Reverse](OrderFour/Reverse.lean), [Extension](OrderFour/Extension.lean), [FirstCuts](OrderFour/FirstCuts.lean), [Assembly](OrderFour/Assembly.lean) | Simultaneous skips, extension to stopping populations and the common-type proof use two oriented sheets and overlap information derived from the records. |
| Periodic consequence | [Fibre](OrderFour/Fibre.lean), [Lift](OrderFour/Lift.lean) | The real-line implication from a finite common complement is proved, including the null set and lift. It concerns the stated class of frequencies. |
| Appendix A | [WaveTable](OrderFour/WaveTable.lean), [Support](OrderFour/Support.lean), [Geometry](OrderFour/Geometry.lean), [InteriorWeights](OrderFour/InteriorWeights.lean) | The weighted comparisons, support restrictions, preliminary switches and two-neighbour recovery are available. |
| Appendix B | [SolidMove](OrderFour/SolidMove.lean), [ConstantLine](OrderFour/ConstantLine.lean), [Majority](OrderFour/Majority.lean), [RestorePlan](OrderFour/RestorePlan.lean), [AtMostTwo](OrderFour/AtMostTwo.lean) | In a nonempty group with at most two colours, one obtains a preliminary split or a skip or line, possibly after restorations. This includes both cases of the two-colour separation test. [RestoreLine](OrderFour/RestoreLine.lean) yields a move also when every state of a group is proper. Executing the operations as a full process remains open. |
| Appendices C–D | [WholePattern](OrderFour/WholePattern.lean), [InteriorSplit](OrderFour/InteriorSplit.lean), [Restore](OrderFour/Restore.lean) | The parity pattern, several local comparisons and sign inversion are available. [WholeCases](OrderFour/WholeCases.lean) isolates the remaining alternatives with three or four colours. A repeated colour gives the detection lemma. [ParallelChange](OrderFour/ParallelChange.lean) proves the detected half-size test and [WidePosition](OrderFour/WidePosition.lean) proves the restoration step in D.1. The ternary distinct-colour case and the remaining parallel and diagonal analysis are incomplete. |
| Appendix E | [BoundaryMove](OrderFour/BoundaryMove.lean), [LastGrid](OrderFour/LastGrid.lean) | The one-axis alternatives and terminal switches are proved under the stage hypotheses. [BothTrees](OrderFour/BothTrees.lean) proves both arithmetic inductions for Lemma E.1 at the level of counts. [ResidueTrees](OrderFour/ResidueTrees.lean) derives the count laws from labelled residue data and the spectral equations. Constructing those residue data uniformly from the exceptional configuration is outstanding. |

The examples and literature discussion are outside the proof target. This formalization concerns the stated family of cyclic groups and its periodic application. It does not settle the one-dimensional Fuglede conjecture.

## How to read a successful run

[Statements.lean](Statements.lean) type-checks the restricted statements and the general implication separately. It prints the extra construction input. [verify.py](verify.py) checks the import list, the public theorem inventory, and the output of the transitive axiom audit. It optionally replays the library with its dependencies in Lean's own kernel. This kernel replay is an additional check within Lean.

For a full proof the audited library must also supply a theorem of the exact type `OrderFour.Contract.Full`. With the current library, passing `--full OrderFour.Paper.conditional` is a negative control. Lean rejects the assignment because the general implication still needs a construction and returns a conjunction. A future proof can expose the stated finite claim in a wrapper of the required type. The periodic consequence then follows from `Paper.FiniteClaim.periodic`.
