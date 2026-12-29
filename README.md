# Common tiling complements in cyclic groups of order $4p^a q^b$

Supplementary Lean 4 proofs for Jiahui Liang, *Common tiling complements for spectra of size 2 modulo 4 in cyclic groups of order $4p^a q^b$* ([Zenodo preprint](https://doi.org/10.5281/zenodo.25732070), 2026).

The paper considers distinct odd primes $p,q$, positive exponents $a,b$, and a fixed spectrum $Y$ with $|Y| \equiv 2 \pmod 4$. It constructs one tiling complement for **every** spectral partner of $Y$. The Lean development proves the reduction from the first-difference property to every conclusion of Theorem 1.1 and the periodic-spectrum consequence. **The general first-difference property remains open in this formalization.** The original supplementary files cited in the paper remain available at [v1.0.0](https://github.com/LingYi-Liang/four-cyclic-checks/tree/v1.0.0).

### Correction to the original checks

In the archived version `v1.0.0`, `Atoms.Model` counted finite words by the suffix relation at every depth. That made its hypotheses impossible on a nonempty finite population. A longest word contributed to its own count but to none of its children. This affected the applicability of the atom and one-type lemmas. The abstract crossing theorem takes counts as input and did not have this defect.

The current [Atoms](OrderFour/Atoms.lean) uses coordinate streams. Finite digits can be extended with zeros. [StreamCounts](OrderFour/StreamCounts.lean) proves the all-depth child-count identity and constructs an inhabited model. [ProductPaths](OrderFour/ProductPaths.lean) constructs readings for products of conditional trees. [CrossingExample](OrderFour/CrossingExample.lean) exhibits two crossing partitions on $2pq$ labelled objects and proves each common atom has two elements. Use the current branch for verification. This change is specific to the formal encoding of the finite proof.

## Status of the main argument

1. [Spectral](OrderFour/Spectral.lean) defines the spectral pair by column orthogonality of actual complex characters in `ZMod N` and proves row orthogonality. [Pure](OrderFour/Pure.lean) defines the zero positions by actual character sums and proves their prime-power divisibility bound by cyclotomic factorization.
2. [Capacity](OrderFour/Capacity.lean) defines `canonical h B` directly from the zeros of `B`. The hypothesis `Hits h A B` means each nonzero difference in `A` first differs on some axis at the reflection of a zero of `B`. It implies the exact size and the unique tiling, without an input divisibility condition.
3. [Reflection](OrderFour/Reflection.lean) uses an alternative argument for the mirror conclusion. A zero digit in the complement makes its reduced polynomial too short to vanish at that order. The tiling identity forces the partner to vanish there. [Endpoint](OrderFour/Endpoint.lean) assembles the conclusions in `FirstDifference.result` and gives the uniform quantifier order in `FirstDifference.common`. Both take `FirstDifference h a b` as an explicit hypothesis.
4. [Harmonic](OrderFour/Harmonic.lean), [Window](OrderFour/Window.lean), [Periodic](OrderFour/Periodic.lean) and [Fibre](OrderFour/Fibre.lean) derive the finite spectral pairs on almost all fibres by Parseval, interval integration and the square Gram identity. [Lift](OrderFour/Lift.lean) proves `OrderFour.Line.of_common` for any finite common complement, then specializes to `OrderFour.Line.periodic` under the same finite hypothesis. Orthogonality of the prescribed frequencies suffices, so the argument applies in particular to a spectrum. The base interval is open on the left and shifted below the bounded set to use nonnegative fibre indices.

## The open finite implication

[Character](OrderFour/Character.lean) and [Components](OrderFour/Components.lean) pass from a pure-component character zero to the corresponding first differing digit. They also prove **all finite conclusions unconditionally for cardinality two** (`size_two`, with arbitrary exponents). [AxisOnly](OrderFour/AxisOnly.lean) and [Mixed](OrderFour/Mixed.lean) remove components constant up to a phase and eliminate every single-axis difference. There are two ways into the remaining proof.

* [Contrast](OrderFour/Contrast.lean) and [Arithmetic](OrderFour/Arithmetic.lean) prove a signed integral table test by finite Fourier inversion, including the two-prime rectangle identity and the three-prime alternating difference. The test `Contrast.Pair` is equivalent to actual spectral orthogonality. The remaining integer statement `Contrast.IntegerCase` asks for a zero after stripping two factors for mixed differences in sets with at least six elements. It is a proposition to be proved, not an axiom. The checked reduction is `Contrast.IntegerCase.first`.
* [Shears](OrderFour/Shears.lean) and [Deformation](OrderFour/Deformation.lean) derive separate cancellation on both low bits and both deformed matrix Gram identities from actual orthogonality. [Marking](OrderFour/Marking.lean) and [Synchronized](OrderFour/Synchronized.lean) use the previously checked local results to pass from stopping and path data to constant choices, then actual character zeros. The reduction `of_markings` needs the construction of `Marked` for the spectral pair. Its fields include the individual separation tests, sizes, stopping populations, and availability of complete comparisons after fixing the binary test.

[Saturation](OrderFour/Saturation.lean) and [Partitions](OrderFour/Partitions.lean) derive the rank-one area bound, outside cancellation, orthogonality for disjoint rectangles, the initial partition, the weighted partition identity and the saturation test for advancing a family. [Horizontal](OrderFour/Horizontal.lean), [Weights](OrderFour/Weights.lean) and [WaveTable](OrderFour/WaveTable.lean) combine those identities with the exact sign decomposition and finite Fourier inversion. In particular `Rect.local_rectangle` gives the alternating-sum law for a pair of rows of two-prime horizontal order in any saturated partition of a deformed matrix.

[LocalTables](OrderFour/LocalTables.lean), [Orbit](OrderFour/Orbit.lean) and [Restore](OrderFour/Restore.lean) classify additive signed tables and prove the half-size and restored-line calculation. [Neighbours](OrderFour/Neighbours.lean), [PrefixPhase](OrderFour/PrefixPhase.lean), [Geometry](OrderFour/Geometry.lean), [Halving](OrderFour/Halving.lean), [Colours](OrderFour/Colours.lean) and [Recovery](OrderFour/Recovery.lean) derive the two-colour recovery theorem `Rect.restore_state` from the prefix and neighbour hypotheses. The proof uses one fixed column to find an odd overlap, so it avoids the squared-overlap argument of Appendix A.

[FilterKernel](OrderFour/FilterKernel.lean), [Circuit](OrderFour/Circuit.lean) and [Blocks](OrderFour/Blocks.lean) give a Gram kernel invariant under local filtered switches, including restorations, and prove the resulting support is a union of two-by-two blocks. [Physical](OrderFour/Physical.lean) and [Edge](OrderFour/Edge.lean) compare actual cyclic characters in two runs ending with the same live columns and deduce the physical digit test. [Population](OrderFour/Population.lean) recovers the population size from a reached node by looking back to the root.

### Realizing the two-tree comparison

The comparison of two complete readings is derived from the hypotheses of Section 3. [Cylinder](OrderFour/Cylinder.lean) and [Cover](OrderFour/Cover.lean) count passing target assignments and prove exact coverage. [OneAxis](OrderFour/OneAxis.lean), [Condition](OrderFour/Condition.lean) and [Samples](OrderFour/Samples.lean) construct the conditional trees, including multiplicity and coprimality. [Choice](OrderFour/Choice.lean) and [Children](OrderFour/Children.lean) produce a next digit and pass validity to its children. [Reach](OrderFour/Reach.lean), [Realize](OrderFour/Realize.lean) and [CompletePaths](OrderFour/CompletePaths.lean) construct complete histories. [Uniqueness](OrderFour/Uniqueness.lean) proves `Selections.unique` from valid selections on the same population. [SliceCompare](OrderFour/SliceCompare.lean) applies this argument to the physical digits of the two binary slices.

The inputs `Process.row` and `Process.col` use intersections of the two objects' selected positions. The two comparisons needed by `Marked` now follow inside the proof. They are no longer fields in `Process`.

### Current boundary of the formal proof

[Assembly](OrderFour/Assembly.lean) packages the remaining input as `Construction`. Given this input, `Construction.finite` proves the full finite conclusion and `Construction.real` proves the stated real-line tiling. These are **conditional theorems**. The open task is to produce a `Process` from every allowed spectral pair of size at least six. It includes the following obligations.

- Reach the required partitions for both sign matrices. Local table identities and a recovery rule have been proved, but an exhaustive choice of the next operations in all cases of Appendices B–E is still required.
- Prove the compatibility of the past filters at every restoration, derive the projection and reduction data of Sections 5–6, and show that the two runs retain the same supports.
- Construct the stopping models, conditional histories and their local data from those operations. Neither the root-count theorem nor the product examples instantiate these data for a general spectral pair.

The open integer target and this structured construction are **alternative** routes. Neither has been assumed as a Lean axiom.

## Reproduce the checks

Use Lean 4.33.1 through [elan](https://github.com/leanprover/elan) and Git. The toolchain and Mathlib commit are pinned in this repository. From a fresh checkout run the following commands.

```sh
git clone https://github.com/LingYi-Liang/four-cyclic-checks.git
cd four-cyclic-checks
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

The cache download is optional if you build Mathlib locally. [Audit.lean](Audit.lean) lists the transitive axiom dependencies of all 399 public theorem declarations across 71 modules. The only axioms expected anywhere in that output are `propext`, `Classical.choice` and `Quot.sound`. Some results use fewer or none.

## Guide to the original local proofs

All links below point to source files. The declarations are in the `OrderFour` namespace.

| Paper | Files | Conclusion and inputs |
|---|---|---|
| Lemma 3.1 | [Roots](OrderFour/Roots.lean) | The two-root decision when both digits vary, assuming the conditional one-tree rules and separation at a double skip. |
| Lemmas 3.2–3.3 | [Grid](OrderFour/Grid.lean), [Histories](OrderFour/Histories.lean), [Intersection](OrderFour/Intersection.lean) | The integer table, conditional congruences and induction for exact prefix intersections. The input describes individual readings and conditional populations. |
| Corollary 3.5 | [Targets](OrderFour/Targets.lean) | Under common targets two paths reach a positive joint population. A disagreement on one axis would require an earlier disagreement on the other. |
| Lemma 5.2 | [Quarter](OrderFour/Quarter.lean) | The sum identities for a possible high-to-low change and integrality of the entries imply divisibility by four. |
| Lemma 6.1 and Proposition 6.3 | [Readout](OrderFour/Readout.lean), [Bridge](OrderFour/Bridge.lean) | Reduced operator relations imply the same Boolean mask under the two shears. The two cross identities rule out simultaneous changes of the low bits on a flat block. |
| Lemma 7.2 | [Halves](OrderFour/Halves.lean), [Readout](OrderFour/Readout.lean) | Independence on disjoint subtrees, agreement at the root under a varying common label, and the half-mass obstruction. |
| Proposition 7.3 | [Stops](OrderFour/Stops.lean), [Atoms](OrderFour/Atoms.lean), [Uniform](OrderFour/Uniform.lean) | A nonuniform, nonfixed stop cannot be refined. The longest two words determine an atom. Given the local stopping alternatives and target multiplicities in both orientations, the type is constant. |
| Proof of Theorem 1.1 | [Balance](OrderFour/Balance.lean) | A full set of selected digits with first-difference separation has equal child counts under each parent and a vanishing sum at the corresponding character. |
| Final tiling argument | [Digits](OrderFour/Digits.lean), [Tiling](OrderFour/Tiling.lean) | A CRT chart and fixed masks determine a common complement. Its size and unique representation follow in `ZMod (4*p^a*q^b)` from the partner size and first-difference tests. |

### The interfaces to the paper

- `Histories.Axis` records a local selection budget, the child-count identity, parent steps and the existence of one-axis conditional counts. `Histories.Samples` requires that the sum of those counts reproduce the actual population with a multiplicity coprime to the axis prime. Words are stored in reverse order, so a shorter physical prefix appears as a list suffix. To interpret the all-depth count identities, extend finite words with a fixed zero tail and put zero on empty branches.
- `Histories.Readings.intersection` computes the count at the longer word on each axis for crossing or equal-depth paths. `leftConsistent` and `rightConsistent` in [Stops](OrderFour/Stops.lean) handle nested prefixes as well. `Histories.Readings.meet` gives the common-target conclusion.
- `Bridge.Reduced` lists the relations after reduction at a prime over two. `Bridge.sameMask` uses the fact that the corresponding entry of the reduced odd matrix is nonzero.
- `Atoms.Model.present` describes a single orientation. Each low stop has an odd number of rows of low bit zero. In each high stop the low bit is fixed or the two marginals prevent further reading and every remaining target produces two outputs with equal low bit. `Uniform.Paired` records the common multiplicity and the two disjoint output sets. `Atoms.oneType` combines the model and its transpose.
- Positions in `Digits` start at zero. `Tiling.crt` takes coprimality proofs for the three factors. In `Tiling.common` the sets `S`, `T` and `U` are already the reflected positions inferred from the spectrum. The complement is defined before the partner `X` is quantified.

The derivation of these inputs from spectral orthogonality remains in the paper. In particular, the construction in Appendices A–E, the filtering of the matrices, and the construction of the projections remain outside the formalization. The Lean statements make no claim about the unrestricted one-dimensional Fuglede conjecture.

OpenAI Codex assisted with the mathematical arguments, implementation and checks. The code is released under the [MIT license](LICENSE).
