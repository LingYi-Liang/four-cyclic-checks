# Common tiling complements in cyclic groups of order $4p^a q^b$

Supplementary Lean 4 proofs for Jiahui Liang, *Common tiling complements for spectra of size 2 modulo 4 in cyclic groups of order $4p^a q^b$* ([Zenodo preprint](https://doi.org/10.5281/zenodo.25732070), 2026).

The paper considers distinct odd primes $p,q$, positive exponents $a,b$, and a fixed spectrum $Y$ with $|Y| \equiv 2 \pmod 4$. It constructs one tiling complement for **every** spectral partner of $Y$. **Lean proves $m=2p^u q^v$ and $m\mid N$ at every allowed size.** It also proves the existence of the unlabelled partition process for both signs. **Lean verifies all conclusions for $m<2q$ or $mp\ge N$.** The proof for arbitrary $m$ in the stated congruence class still has an explicit construction hypothesis. The original supplementary files cited in the paper remain available at [v1.0.0](https://github.com/LingYi-Liang/four-cyclic-checks/tree/v1.0.0).

[Proof map by section and lemma](COVERAGE.md) · [Explicit target types](Statements.lean) · [Reproducible checks](#reproduce-the-checks)

### Correction to the original checks

In the archived version `v1.0.0`, `Atoms.Model` counted finite words by the suffix relation at every depth. That made its hypotheses impossible on a nonempty finite population. A longest word contributed to its own count but to none of its children. This affected the applicability of the atom and one-type lemmas. The abstract crossing theorem takes counts as input and did not have this defect.

The current [Atoms](OrderFour/Atoms.lean) uses coordinate streams. Finite digits can be extended with zeros. [StreamCounts](OrderFour/StreamCounts.lean) proves the all-depth child-count identity and constructs an inhabited model. [ProductPaths](OrderFour/ProductPaths.lean) constructs readings for products of conditional trees. [CrossingExample](OrderFour/CrossingExample.lean) exhibits two crossing partitions on $2pq$ labelled objects and proves each common atom has two elements. Use the current branch for verification. This change is specific to the formal encoding of the finite proof.

## Status of the main argument

1. [Spectral](OrderFour/Spectral.lean) defines the spectral pair by column orthogonality of actual complex characters in `ZMod N` and proves row orthogonality. [Pure](OrderFour/Pure.lean) defines the zero positions by actual character sums and proves their prime-power divisibility bound by cyclotomic factorization.
2. [Capacity](OrderFour/Capacity.lean) defines `canonical h B` directly from the zeros of `B`. The hypothesis `Hits h A B` means each nonzero difference in `A` first differs on some axis at the reflection of a zero of `B`. It implies the exact size and the unique tiling, without an input divisibility condition.
3. [Reflection](OrderFour/Reflection.lean) uses an alternative argument for the mirror conclusion. A zero digit in the complement makes its reduced polynomial too short to vanish at that order. The tiling identity forces the partner to vanish there. [Endpoint](OrderFour/Endpoint.lean) assembles the conclusions in `FirstDifference.result` and gives the uniform quantifier order in `FirstDifference.common`. Both take `FirstDifference h a b` as an explicit hypothesis.
4. [Harmonic](OrderFour/Harmonic.lean), [Window](OrderFour/Window.lean), [Periodic](OrderFour/Periodic.lean) and [Fibre](OrderFour/Fibre.lean) derive the finite spectral pairs on almost all fibres by Parseval, interval integration and the square Gram identity. [Lift](OrderFour/Lift.lean) proves `OrderFour.Line.of_common` for any finite common complement, then specializes to `OrderFour.Line.periodic` under the same finite hypothesis. Orthogonality of the prescribed frequencies suffices, so the argument applies in particular to a spectrum. The base interval is open on the left and shifted below the bounded set to use nonnegative fibre indices.

## Verified ranges

Start at [Paper](OrderFour/Paper.lean). The propositions `Paper.FiniteClaim` and `Paper.PeriodicClaim` express the target for a fixed pair of primes and exponents. The finite statement uses the full conjunction [Conclusion](OrderFour/Endpoint.lean), including the first-difference property in both orientations, exact counts, reflection and unique tiling.

The theorems `Paper.outer`, `Paper.outer_common` and `Paper.outer_periodic` verify the claims in the ranges below with just the indicated size condition and the ordinary hypotheses.

* For $mp\ge N$, [Dense](OrderFour/Dense.lean) proves the conclusion by packing translates of the partner. If a nonzero primary character does not vanish, the first prime number of translates by this frequency are disjoint. The large size precludes this on either odd axis. Equality in the bound is excluded by the residue of $m$.
* For $m<2q$, the proof uses finite differences and overlaps of character cycles. The details follow below.

### The lower range

For $m=|Y|<2q$, start at [BelowTwice](OrderFour/BelowTwice.lean). The endpoints are `OrderFour.Small.below_twice`, `OrderFour.Small.below_twice_common` and `OrderFour.Small.below_twice_periodic`. The [proof guide](RANGE.md) explains the character cycles, the cardinality obstruction, the two order comparisons and the ternary case. This proof does not use the rectangle construction. The comparison of overlapping cycles needs the strict upper bound.

[BelowSum](OrderFour/BelowSum.lean) gives **all finite conclusions, the common complement and the periodic-spectrum consequence** for $m<p+q$ with arbitrary positive exponents. The declarations `OrderFour.Small.below_sum`, `OrderFour.Small.below_sum_common` and `OrderFour.Small.below_sum_periodic` do not depend on the construction hypothesis.

[Cycles](OrderFour/Cycles.lean) removes a complete $q$-cycle of actual character values. Below this threshold it would leave an odd vanishing sum with fewer than $p$ terms. [ShortSums](OrderFour/ShortSums.lean) uses the absence of a cycle in the signed additive table. This argument works for the one-sided first-difference condition at any size where no row difference sees such a cycle. [Small](OrderFour/Small.lean) gives a shorter argument when $m<q$.

[SignedProjection](OrderFour/SignedProjection.lean) and [OmitAxis](OrderFour/OmitAxis.lean) prove that a character zero either gives the binary zero or forces all branches at a relevant odd digit to occur under one parent. [Residues](OrderFour/Residues.lean), [Branches](OrderFour/Branches.lean) and [FullDigit](OrderFour/FullDigit.lean) show when a full digit must give a pure zero. [Thin](OrderFour/Thin.lean) bounds the cardinality by encoding a point by its four-valued coordinate and the appropriate reflected digits. These arguments also give a structural criterion independent of the size bound.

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

### From common filters to both conclusions

Start at [FromFilters](OrderFour/FromFilters.lean). The implications `Selections.FilterConstruction.finite` and `Selections.FilterConstruction.real` run through [Assembly](OrderFour/Assembly.lean). The intermediate assertion `Construction` asks for a process with initial counts and local stopping models. The newer reduction **derives** those data from two families of filters.

- [Trials](OrderFour/Trials.lean) and [ForcedHalves](OrderFour/ForcedHalves.lean) use the two filtered Gram equations to get one passing object per physical half, valid two-tree selections in each half, and the population size.
- [Sheets](OrderFour/Sheets.lean), [Lookback](OrderFour/Lookback.lean) and [Reverse](OrderFour/Reverse.lean) use the initial paths in reverse to deduce simultaneous skipping. The reverse path calculation uses only the two valid halves. It does not require the simultaneous-skip conclusion.
- [Pool](OrderFour/Pool.lean), [Pairing](OrderFour/Pairing.lean) and [Double](OrderFour/Double.lean) combine the conditional counts from the two halves and establish the target multiplicities.
- [Mutual](OrderFour/Mutual.lean), [SeparateRoots](OrderFour/SeparateRoots.lean), [NoSplit](OrderFour/NoSplit.lean) and [Obstruction](OrderFour/Obstruction.lean) prove the common-step and nonuniformity arguments for a high stop. [Continue](OrderFour/Continue.lean) and [Extension](OrderFour/Extension.lean) prove termination, including the case when one axis is exhausted.
- [Opening](OrderFour/Opening.lean), [StopsFromPaths](OrderFour/StopsFromPaths.lean) and [FirstCuts](OrderFour/FirstCuts.lean) turn the first-split paths into the extended stopping partitions and force a constant binary type. The atom sizes and parity follow within the proof.

[SameType](OrderFour/SameType.lean) and [Hybrid](OrderFour/Hybrid.lean) prove the comparison for one side of Lemma 6.2. When types coincide, any two passing paths under common targets meet, so the valid selections can be spliced along the type. Two-tree uniqueness then gives equality of the selected positions on the low part.

### Comparing independent sign systems

[TwoSigns](OrderFour/TwoSigns.lean) reduces the construction to one sign at a time. The two runs may choose different operations, type masks, numbers of odd tests and physical positions. [Permutations](OrderFour/Permutations.lean) realizes an arbitrary target in a fixed column. [Single](OrderFour/Single.lean) derives validity on each half for one sign. [Join](OrderFour/Join.lean) and [LastGate](OrderFour/LastGate.lean) put the two systems together after the type masks have been identified.

The [direct direction proof](DIRECTION.md) replaces the paper's global projection construction. [DirectMask](OrderFour/DirectMask.lean) derives the common type from signed covers of individual binary panels in the two orientations. It uses actual matrix entries and a nonzero quotient ring constructed in [OddRing](OrderFour/OddRing.lean). The alternative route in [Direction](OrderFour/Direction.lean) uses the unreduced projection relations explicitly.

### From binary changes to signed covers

[Switch](OrderFour/Switch.lean), [Polarity](OrderFour/Polarity.lean) and [BinaryPanel](OrderFour/BinaryPanel.lean) use the four actual saturated rectangles and the odd-prefix annihilator. At least one shore splits according to its low bit. This gives the halves needed by the local calculation. [Sector](OrderFour/Sector.lean) and [Twice](OrderFour/Twice.lean) derive both doubling identities on the original character labels. [Nested](OrderFour/Nested.lean) derives divisibility by four for a high change followed by a low one. Equal rectangles exclude both types at the same change.

[Successive](OrderFour/Successive.lean) excludes a change in the other direction when the smaller support meets both earlier halves on the relevant shore. [Ledger](OrderFour/Ledger.lean) propagates the type along a path and sums the alternating signs. [CoverFromChanges](OrderFour/CoverFromChanges.lean) obtains both signed covers from these geometric data.

### Filtering an ordinary sequence of operations

[Maximal](OrderFour/Maximal.lean) uses a local invariant for two columns with no previously selected separating digit. Their packet has even width and its row set is maximal for their phase ratio inside the parent. [Past](OrderFour/Past.lean) and [Track](OrderFour/Track.lean) then apply the two-tree theorem on each odd half. This proves equality of past masks across a restoration, including the entries that cancel. [TrackLine](OrderFour/TrackLine.lean) treats full odd lines.

[Program](OrderFour/Program.lean) contains **no test permutations**. [FilterLine](OrderFour/FilterLine.lean), [RawBinary](OrderFour/RawBinary.lean) and [TransportPath](OrderFour/TransportPath.lean) prove that one program works for all choices of permutations. [Completion](OrderFour/Completion.lean) connects the source and sink to the physical labels. [Width](OrderFour/Width.lean) and [Arrival](OrderFour/Arrival.lean) give the selected counts, the total size and the two-element fibres.

[Cut](OrderFour/Cut.lean) describes two fragments of a process read from opposite ends to the same binary change. [Matcher](OrderFour/Matcher.lean) turns each system of permutations into parent targets. The two fragments have one passing point in each half, and the passing cells at the change are exactly their Cartesian product. [BlockAtCut](OrderFour/BlockAtCut.lean) proves that any other passing point in the same row or column belongs to that change and uses the other half.

### Finding legal moves

[FlatPrefix](OrderFour/FlatPrefix.lean), [Band](OrderFour/Band.lean), [AdvanceLine](OrderFour/AdvanceLine.lean), [AdvanceRight](OrderFour/AdvanceRight.lean) and [ReverseLine](OrderFour/ReverseLine.lean) derive a line operation, its equal widths, all its output saturations and its reverse from the incoming saturated states, complementary prefixes and proportional binary signs. [RankSplit](OrderFour/RankSplit.lean) and [Preliminary](OrderFour/Preliminary.lean) construct a legal binary switch when two whole states occupy the same label.

[BoundaryMove](OrderFour/BoundaryMove.lean) proves the local alternatives when just one odd coordinate remains. Under the stage hypotheses of [EdgeDepth](OrderFour/EdgeDepth.lean), a repeated whole label admits the preliminary split. In its absence, every state either skips a digit or occurs in a complete line of actual states. [LocalPeriod](OrderFour/LocalPeriod.lean), [LastTable](OrderFour/LastTable.lean), [LineSigns](OrderFour/LineSigns.lean), [ColumnDigit](OrderFour/ColumnDigit.lean), [RelativeSigns](OrderFour/RelativeSigns.lean), [DigitOrder](OrderFour/DigitOrder.lean) and [FinalAxis](OrderFour/FinalAxis.lean) derive this from a single differing row pair on the support. The argument propagates from that pair to every row of the support.

When two coordinates remain, [ParityWeights](OrderFour/ParityWeights.lean) and [WholePattern](OrderFour/WholePattern.lean) give the Boolean pattern of whole waves under the group and uniqueness hypotheses. This is the classification preceding the case analysis. It does not yet establish legal advancement of every two-coordinate table.

[Support](OrderFour/Support.lean) proves that a proper row support has odd size, is a union of colour classes and uses at most two colours. The one-axis and two-axis group statements use this lemma. [TwoOrders](OrderFour/TwoOrders.lean), [Interior](OrderFour/Interior.lean), [InteriorSplit](OrderFour/InteriorSplit.lean) and [InteriorWeights](OrderFour/InteriorWeights.lean) connect the two-digit orders, saturation, uniqueness of a wave on each row of a reduced label, and the coefficients of the local signed comparison. [Palette](OrderFour/Palette.lean) proves that a whole wave on at least three colours is also saturated in the original fourth-root matrix.

[OrbitLetters](OrderFour/OrbitLetters.lean), [RealLine](OrderFour/RealLine.lean) and [LineThrough](OrderFour/LineThrough.lean) turn compatible lines in the coefficient table into actual physical lines and identify the members of the partition. [SolidMove](OrderFour/SolidMove.lean) proves the two-axis choice of a legal skip or line for a one-colour parent. Both projections and arbitrary positive lengths are supported.

[TwoRows](OrderFour/TwoRows.lean) and [ConstantLine](OrderFour/ConstantLine.lean) recover a physical line from the coefficient equality for two representative rows. [EqualSupports](OrderFour/EqualSupports.lean) classifies the signed table under support uniformity. [StrictHalf](OrderFour/StrictHalf.lean) rules out equality in the half-area bound by an odd-root obstruction. [NeighbourDigits](OrderFour/NeighbourDigits.lean) and [Majority](OrderFour/Majority.lean) use this to produce the needed pair inside the larger colour in a diagonal table.

[CornerCount](OrderFour/CornerCount.lean), [CornerNeighbours](OrderFour/CornerNeighbours.lean), [RestorePair](OrderFour/RestorePair.lean) and [RestorePlan](OrderFour/RestorePlan.lean) prove the two-colour alternative for a whole wave with a separated pair of different colours. In the diagonal case the colour classes are equal halves. The plan locates actual complementary states, supplies the switches and separates the two signed line systems.

[Aligned](OrderFour/Aligned.lean), [BalanceClass](OrderFour/BalanceClass.lean) and [CompareBands](OrderFour/CompareBands.lean) derive the signed digit counts and their restrictions to colours. [QuietMove](OrderFour/QuietMove.lean) treats the branch with no separated pair across the two colours. [ChooseHalf](OrderFour/ChooseHalf.lean), [Offered](OrderFour/Offered.lean) and [PreparedLine](OrderFour/PreparedLine.lean) select the matching output of each required restoration. [AtMostTwo](OrderFour/AtMostTwo.lean) puts these results together. It produces a local move from the actual partition when the row parent uses at most two colours. A prepared line lists the input rectangles and the necessary restorations. The theorem does not yet construct a global sequence from the local moves.

[Overlapping](OrderFour/Overlapping.lean) and [ProperOverlap](OrderFour/ProperOverlap.lean) compare intersecting proper supports. [ProperCase](OrderFour/ProperCase.lean) leaves just an opposite-block alternative when a group has no whole states. [CornerSupport](OrderFour/CornerSupport.lean), [OffDiagonal](OrderFour/OffDiagonal.lean), [CrossedSupports](OrderFour/CrossedSupports.lean) and [TwoExchanges](OrderFour/TwoExchanges.lean) prove that the two other corners have complementary pairs and admit restorations. [AvailableNeighbour](OrderFour/AvailableNeighbour.lean) and [FourthCorner](OrderFour/FourthCorner.lean) allow an available whole direction to be used without first executing the restoration. [Rebase](OrderFour/Rebase.lean) through [RestoreLine](OrderFour/RestoreLine.lean) construct a physical complete line, with all required changes acting on actual pairs. This proves the existence of a local move in a group with no whole waves.

[EvenParent](OrderFour/EvenParent.lean), [Frontier](OrderFour/Frontier.lean), [WholeLines](OrderFour/WholeLines.lean), [VisibleChange](OrderFour/VisibleChange.lean) and [WholeCases](OrderFour/WholeCases.lean) give the first case split. The stronger result is [Interior.local_reduction](OrderFour/LocalReduction.lean). It gives a candidate local move in any reached two-axis group, except possibly when $p=3$, a complete ternary line has three distinct column colours, and **every** pair of rows differing in both next digits has equal row colours. This is the record `HiddenRun`. [Interior.progress](OrderFour/InteriorProgress.lean) now excludes this case as well. The earlier proof of `Interior.local_above_three` has no exceptional alternative. This is a local assertion. The global construction is still required.

[VisibleHalf](OrderFour/VisibleHalf.lean) and [ParallelChange](OrderFour/ParallelChange.lean) force one half at exactly one of the two positions across a detected change on a parallel line. [ConstantMinority](OrderFour/ConstantMinority.lean) gives a short alternative proof for diagonal tables. In an odd population with equal signed counts, no set of one sign and one digit can take up half the population. Applying this to the larger colour in a proper support gives an internal separated pair. [OpenHalf](OrderFour/OpenHalf.lean) recovers the half size. [OutsideRows](OrderFour/OutsideRows.lean) isolates a balanced colour outside a singleton support, allowing [WidePosition](OrderFour/WidePosition.lean) to prove that every proper wave between two whole neighbours in opposite blocks has its mate and admits a switch. The agreement of these switches across the table is treated below.

### Parallel lines of whole waves

[CrossedClasses](OrderFour/CrossedClasses.lean) proves a common counting lemma. Suppose the two classes of one binary partition are uniform in the first digit and the two classes of another are uniform in the second digit. Both partitions have nonempty classes. Some two points differ in both digits and in both partitions. To see why, suppose there is no such pair. A cell taking more than a third of its first class has two different first digits. The opposite cell can then use only two second digits, occupying at most two fifths of its second class. The four resulting inequalities contradict the row and column totals.

[FullSheet](OrderFour/FullSheet.lean) uses this lemma to get a constant line through the origin of a filled table. If the vertical comparison changes, its sign is fixed along the horizontal line, ruling out three distinct horizontal labels. A change in both directions gives two binary partitions. A pair from the counting lemma would see a nonparallel sign, which is impossible.

For a missing parallel line, [EmptyComparison](OrderFour/EmptyComparison.lean) locates a state containing two colours with exactly half the rows. Its column colours include the label of the occupied neighbour and exclude the other one. [HalfUniform](OrderFour/HalfUniform.lean) proves the perpendicular uniformity on both halves. [ParallelWitness](OrderFour/ParallelWitness.lean) applies the counting lemma to obtain two comparisons sharing a colour.

[CrossFork](OrderFour/CrossFork.lean) places the two forced states at different positions. [OtherWave](OrderFour/OtherWave.lean) proves that a complementary state occurs in the current partition. It uses the uniformity of one difference of the two supports and the uniformity of the opposite half. [OccupiedComparison](OrderFour/OccupiedComparison.lean) fixes the column colour on the other occupied lines. [ParallelMove](OrderFour/ParallelMove.lean) prepares a whole line.

In [ThreeFork](OrderFour/ThreeFork.lean), a single separated pair of different colours suffices for a ternary line of three distinct labels. The first comparison produces the two halves. Their perpendicular uniformity gives a second comparison across the halves. Two nonconstant functions on the same set differ simultaneously on some pair, so one can change the choice of base column. This avoids the full sign inversion at the end of Appendix C.

### Opposite blocks of whole waves

[Invisible](OrderFour/Invisible.lean) and [BothMarginals](OrderFour/BothMarginals.lean) rule out a colour change invisible on all separated pairs if the other marginal is uniform. [NonemptyBlock](OrderFour/NonemptyBlock.lean) rules out two empty off-diagonal blocks and [DiagonalCounts](OrderFour/DiagonalCounts.lean) locates exactly one double position in every crossed subtable.

[SignedPeak](OrderFour/SignedPeak.lean) and [PeakUnion](OrderFour/PeakUnion.lean) give a direct test for a wrong match. In a half with a varying sign, the ordinary counts have one strict excess over a constant background. Two nonnegative excesses on alphabets of size at least three cannot cancel to a uniform marginal. [WindowRelation](OrderFour/WindowRelation.lean) through [Matching](OrderFour/Matching.lean) prove that the two neighbouring single colours are precisely the two colours at a double position. [MatchedGrid](OrderFour/MatchedGrid.lean) obtains additivity of each colour indicator. [DoubleLines](OrderFour/DoubleLines.lean) constructs a prepared physical line. This resolves the local opposite-block alternative of Appendix D.

### The ternary exception

[Anchor](OrderFour/Anchor.lean) expresses the three comparisons as integer equations on differences of child counts. [Slopes](OrderFour/Slopes.lean), [Release](OrderFour/Release.lean), [UniformRelease](OrderFour/UniformRelease.lean), [Pooled](OrderFour/Pooled.lean) and [Concentration](OrderFour/Concentration.lean) handle the different ways the next column groups may occur. [TransferTernary](OrderFour/TransferTernary.lean) proves the step preserving the row and column conditions. [TernaryTree](OrderFour/TernaryTree.lean) and [BothTrees](OrderFour/BothTrees.lean) prove the two inductions **given their local count comparisons**. The following files instantiate their hypotheses.

[FourthWeights](OrderFour/FourthWeights.lean) and [FourthTables](OrderFour/FourthTables.lean) separate a zero on the actual fourth-root matrix into two signed comparisons over the odd character. [Face](OrderFour/Face.lean), [CellCounts](OrderFour/CellCounts.lean), [AnchorSupport](OrderFour/AnchorSupport.lean), [GridCounts](OrderFour/GridCounts.lean) and [TerminalCounts](OrderFour/TerminalCounts.lean) obtain the equations from cardinalities of residue classes. [PhysicalRelease](OrderFour/PhysicalRelease.lean) and [ResidueTrees](OrderFour/ResidueTrees.lean) apply the inductions to those data.
[HiddenCorner](OrderFour/HiddenCorner.lean) and [WalshMarginal](OrderFour/WalshMarginal.lean) show that all noncentral colours are confined to one cell and that the three sign comparisons recover the differences of colour counts. [HiddenRows](OrderFour/HiddenRows.lean) derives the six-cell distribution. [Recenter](OrderFour/Recenter.lean), [RebasedRows](OrderFour/RebasedRows.lean) and [RebasedColumns](OrderFour/RebasedColumns.lean) give the translated layout by actual translations of both sets and the saturated packets. The proofs permute the labels of the ternary digits.

[ResidueDigits](OrderFour/ResidueDigits.lean), [ResidueFace](OrderFour/ResidueFace.lean), [SlotOrder](OrderFour/SlotOrder.lean) and [BoxTotals](OrderFour/BoxTotals.lean) implement the CRT cells. [CollapsedFace](OrderFour/CollapsedFace.lean) and [PhysicalAnchor](OrderFour/PhysicalAnchor.lean) include the drop in ternary order at the matching anchor. [QPrefixes](OrderFour/QPrefixes.lean) builds the forward tree. [HigherParity](OrderFour/HigherParity.lean), [ReturnMass](OrderFour/ReturnMass.lean) and [ReturnParity](OrderFour/ReturnParity.lean) construct the return tree when both column parities occur. [DenseOrigin](OrderFour/DenseOrigin.lean), [EmptyFirst](OrderFour/EmptyFirst.lean) and [OriginColumns](OrderFour/OriginColumns.lean) compute the starting packets. [TernaryObstruction](OrderFour/TernaryObstruction.lean) applies both inductions.

[InteriorProgress](OrderFour/InteriorProgress.lean) rules out the exceptional run directly. Its local progress theorem takes a reached partition and a group at minimum depth. It returns a candidate for an operation, possibly involving prior restorations. The global argument is given below.

### At full odd depth

[Terminal](OrderFour/Terminal.lean) uses the binary cyclotomic bound to prove that a complete odd label supports at most two rows. [FinalPair](OrderFour/FinalPair.lean) finds the unique mate of every two-row rectangle in an actual saturated partition. [FinishSwitch](OrderFour/FinishSwitch.lean) proves that these pairs admit a binary change and [Close](OrderFour/Close.lean) applies the changes on disjoint supports. [LastGrid](OrderFour/LastGrid.lean) converts arrival at full odd depth into a completed program and recovers the common counts on both axes. The argument is valid at arbitrary allowed cardinalities.

### Existence of a partition process and the unrestricted size formula

[PartitionProcess](OrderFour/PartitionProcess.lean) constructs a finite sequence from single columns to single rows on the original spectral pair. The ordering of the two odd primes is used only in the case analysis. [Actions](OrderFour/Actions.lean) gives the six legal steps. Each step changes an actual subfamily of the stage. [Sections](OrderFour/Sections.lean) proves that the replacement preserves the partition. [ActionSymmetry](OrderFour/ActionSymmetry.lean) and [ReverseJourney](OrderFour/ReverseJourney.lean) reverse the same changes. [StageColours](OrderFour/StageColours.lean) propagates the evenness condition on supports with more than two colours.

The proof takes a reachable stage minimizing the sum of the two unread depths over all states, breaking ties by minimizing the number of even row supports. [LeastStage](OrderFour/LeastStage.lean) excludes skips, complete lines, and preliminary splits at such a stage. A restoration preserves the first minimum, so after any number of restorations a complete line is still impossible. [MateDepth](OrderFour/MateDepth.lean) and [FourthCorner](OrderFour/FourthCorner.lean) check the depths of both halves. [ForcedPrefix](OrderFour/ForcedPrefix.lean) proves the complementary prefix constraints using primary orders. [PrepareStages](OrderFour/PrepareStages.lean) and [RealizeStrip](OrderFour/RealizeStrip.lean) show that all the indicated preparatory restorations can actually be made. Preparing one digit does not destroy the choices for another digit.

[BoundaryStage](OrderFour/BoundaryStage.lean), [UseCandidate](OrderFour/UseCandidate.lean) and [ReachDepth](OrderFour/ReachDepth.lean) show that any unread digit contradicts minimality. [FinalDepth](OrderFour/FinalDepth.lean) excludes a two-row state at a minimum by producing one more binary split. Thus the last partition is exactly the transpose of the initial partition for the other orientation.

The column size of a state at depths $r,s$ is $p^i q^j$ or twice this number, with $i\le r$ and $j\le s$. [ColumnSizes](OrderFour/ColumnSizes.lean) and [SizeInduction](OrderFour/SizeInduction.lean) prove this invariant. The last state gives the unrestricted size formula and divisibility in [GeneralSize](OrderFour/GeneralSize.lean). The result uses no labelled history, full-process assumption or bound on $m$.

### Current boundary of the formal proof

[FirstChange](OrderFour/FirstChange.lean) derives a single system of filters from the first binary changes, the odd paths leading to them and the unfiltered operations. [Schedule](OrderFour/Schedule.lean) proves the last-gate prefixes by applying the cut calculation to the reverse permutations. It constructs the input of [Certification](OrderFour/Certification.lean) for each sign.

[Transit](OrderFour/Transit.lean) and [Passage](OrderFour/Passage.lean) derive alternation, nesting and the two-half intersection from the local effects of odd steps. [OpeningTree](OrderFour/OpeningTree.lean) and [Entrance](OrderFour/Entrance.lean) derive the initial readings and constancy at the first visit. [Diagram](OrderFour/Diagram.lean) obtains both sweeps from the terminal argument, constructs the ledger and proves that the reverse readings have the opposite polarities.

The general endpoint `Paper.conditional` still takes the **unproved hypothesis** `Paper.Remaining`. In one orientation it requires diagrams only if $2q\le m$, $mp<N$ and at least one row difference produces a full $q$-cycle of actual character values on the columns. The cycle-free case in that orientation is already handled by `Small.Free.hits`. Applying the reduction to both orientations gives the entire claim.

The outstanding task is to construct a `History.Diagram` for each sign from an arbitrary spectral pair in the remaining range. The relevant inputs are the following.

1. Decorate the unlabelled sequence with selected physical digits and counts. Verify the two resulting annotated programs.
2. Supply the actual cuts, their two fragments, their positions in the initial reading trees, and the matching of the physical labels between the two orientations.
3. Record the intervening changes in the supports of a cell along its route. This includes the restriction and enlargement laws for the odd steps, their odd multipliers and the incidence list of changes.

There are no input test permutations, Gram identities, postulated first-difference tests, passing point counts, precomputed global directions, half-separation tests or last-gate conclusions in `History.Diagram`. The comparison of two independent signs is also derived.

The integer target and this construction are alternative routes to the same conclusions. Neither is asserted as an axiom. A successful build of the implications does not certify their antecedents.

## Reproduce the checks

Use Lean 4.33.1 through [elan](https://github.com/leanprover/elan) and Git. The toolchain and Mathlib commit are pinned in this repository. From a fresh checkout run the following commands.

```sh
git clone https://github.com/LingYi-Liang/four-cyclic-checks.git
cd four-cyclic-checks
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Statements.lean
```

Alternatively, after preparing the dependencies, run `python verify.py` with Python 3. For an additional kernel replay use `python verify.py --replay`. The verifier displays the restricted and conditional types, checks every entry of the axiom report and reports the scope separately. [COVERAGE.md](COVERAGE.md) explains the negative control for the unrestricted theorem.

The cache download is optional if you build Mathlib locally. [Audit.lean](Audit.lean) lists the transitive axiom dependencies of all 1661 public theorem declarations across 372 modules. The only axioms expected anywhere in that output are `propext`, `Classical.choice` and `Quot.sound`. Some results use fewer or none.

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

The construction for the remaining range is open in this formalization. The Lean statements make no claim about the unrestricted one-dimensional Fuglede conjecture.

OpenAI Codex assisted with the mathematical arguments, implementation and checks. The code is released under the [MIT license](LICENSE).
