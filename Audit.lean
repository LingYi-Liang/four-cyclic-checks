import OrderFour

/- Inspect the transitive axiom dependencies of every public theorem. -/

-- AcrossBlocks
#print axioms OrderFour.Advance.matching_corner
#print axioms OrderFour.Advance.matching_edge
#print axioms OrderFour.Advance.OppositeBlocks.off_exists
#print axioms OrderFour.Advance.OppositeBlocks.off
#print axioms OrderFour.Advance.OppositeBlocks.middle
#print axioms OrderFour.Advance.projected_binary

-- Actions
#print axioms OrderFour.Process.Action.sections
#print axioms OrderFour.Process.Action.apply_to
#print axioms OrderFour.Process.Journey.trans
#print axioms OrderFour.Process.Journey.valid

-- ActionSymmetry
#print axioms OrderFour.Process.exchange_twice
#print axioms OrderFour.Process.mirror_twice
#print axioms OrderFour.Process.exchange_mirror
#print axioms OrderFour.Process.Action.swap
#print axioms OrderFour.Process.reverse_strip
#print axioms OrderFour.Process.Action.reverse
#print axioms OrderFour.Process.Journey.swap

-- Adjacent
#print axioms OrderFour.Advance.near
#print axioms OrderFour.Advance.Interior.near_p
#print axioms OrderFour.Advance.Interior.near_q

-- AdjacentProper
#print axioms OrderFour.Advance.Unseparated.covers
#print axioms OrderFour.Advance.Unseparated.constancy
#print axioms OrderFour.Advance.Unseparated.nearby

-- AdvanceLine
#print axioms OrderFour.Advance.Band.equal
#print axioms OrderFour.Advance.Band.program

-- AdvanceRight
#print axioms OrderFour.Advance.Band.program_right
#print axioms OrderFour.Advance.before_frozen

-- Aligned
#print axioms OrderFour.Advance.horiz_mul
#print axioms OrderFour.Advance.Aligned.dv
#print axioms OrderFour.Advance.Aligned.killed
#print axioms OrderFour.Advance.Aligned.kernel
#print axioms OrderFour.Advance.Aligned.uniform

-- Anchor
#print axioms OrderFour.Ternary.Anchor.even
#print axioms OrderFour.Ternary.Anchor.odd
#print axioms OrderFour.Ternary.initial
#print axioms OrderFour.Ternary.Invariant.no_even

-- AnchorEquations
#print axioms OrderFour.Ternary.real_center
#print axioms OrderFour.Ternary.imag_center
#print axioms OrderFour.Ternary.Equations.anchor

-- AnchorSupport
#print axioms OrderFour.Ternary.AtAnchor.calculate
#print axioms OrderFour.Ternary.anchor_zero
#print axioms OrderFour.Ternary.anchor_from_spectrum

-- Arithmetic
#print axioms OrderFour.Contrast.tally_char
#print axioms OrderFour.Contrast.mask_iff
#print axioms OrderFour.Contrast.pair_iff
#print axioms OrderFour.Contrast.canonical_step
#print axioms OrderFour.Contrast.rectangle
#print axioms OrderFour.Contrast.three_steps
#print axioms OrderFour.Contrast.integer_iff
#print axioms OrderFour.Contrast.IntegerCase.first

-- Arrival
#print axioms OrderFour.History.Sweep.total
#print axioms OrderFour.History.Sweep.blocks
#print axioms OrderFour.History.Arrives.data

-- Assembly
#print axioms OrderFour.flip_binary
#print axioms OrderFour.Process.card
#print axioms OrderFour.Process.hits
#print axioms OrderFour.Construction.first
#print axioms OrderFour.Construction.finite
#print axioms OrderFour.Construction.real

-- AtCell
#print axioms OrderFour.Process.select_vertical
#print axioms OrderFour.Process.select_horizontal
#print axioms OrderFour.Process.Signed.cell
#print axioms OrderFour.Process.Signed.within
#print axioms OrderFour.Process.Signed.missed

-- AtMostTwo
#print axioms OrderFour.Advance.Interior.at_whole
#print axioms OrderFour.Advance.Interior.at_most_two

-- Atoms
#print axioms OrderFour.Atoms.prefix_length
#print axioms OrderFour.Atoms.prefix_suffix
#print axioms OrderFour.Atoms.Fits.before
#print axioms OrderFour.Atoms.Fits.common
#print axioms OrderFour.Atoms.Fits.shorten
#print axioms OrderFour.Atoms.fits_cons
#print axioms OrderFour.Atoms.memBucket
#print axioms OrderFour.Atoms.Model.words
#print axioms OrderFour.Atoms.Model.ownWords
#print axioms OrderFour.Atoms.Model.memPart
#print axioms OrderFour.Atoms.Model.atom
#print axioms OrderFour.Atoms.Model.wholeAtom
#print axioms OrderFour.Atoms.Model.stops
#print axioms OrderFour.Atoms.oneType

-- AtStage
#print axioms OrderFour.Process.AtLevel.one
#print axioms OrderFour.Process.AtLevel.swap
#print axioms OrderFour.Process.AtLevel.many
#print axioms OrderFour.Process.Agree.restrict
#print axioms OrderFour.Process.Agree.both
#print axioms OrderFour.Process.Agree.swap
#print axioms OrderFour.Process.SectionAt.read
#print axioms OrderFour.Process.SectionAt.write

-- AvailableNeighbour
#print axioms OrderFour.Rect.Partition.available
#print axioms OrderFour.Rect.available_neighbours

-- AxisOnly
#print axioms OrderFour.remove_constant
#print axioms OrderFour.remove_phase
#print axioms OrderFour.strip_constant

-- BackTape
#print axioms OrderFour.Process.Bypass.reverse_signal
#print axioms OrderFour.Process.Signed.turn
#print axioms OrderFour.Process.Tape.turn

-- Balance
#print axioms OrderFour.Balance.Complete.bijective
#print axioms OrderFour.Balance.Complete.parent
#print axioms OrderFour.Balance.Complete.equalChildren
#print axioms OrderFour.Balance.Complete.zero

-- BalanceClass
#print axioms OrderFour.Advance.constant_sum
#print axioms OrderFour.Advance.equal_plain
#print axioms OrderFour.Advance.classes
#print axioms OrderFour.Advance.Balanced.copies
#print axioms OrderFour.Advance.Balanced.has
#print axioms OrderFour.Advance.Balanced.avoids
#print axioms OrderFour.Advance.forced_fixed

-- Band
#print axioms OrderFour.Advance.Band.subset
#print axioms OrderFour.Advance.Band.width
#print axioms OrderFour.Advance.Band.rows
#print axioms OrderFour.Advance.Band.ann
#print axioms OrderFour.Advance.Band.next

-- BelowSum
#print axioms OrderFour.Small.Free.bound
#print axioms OrderFour.Small.Free.hits
#print axioms OrderFour.Small.sum_hits
#print axioms OrderFour.Small.below_sum
#print axioms OrderFour.Small.below_sum_common
#print axioms OrderFour.Small.below_sum_periodic

-- BelowTwice
#print axioms OrderFour.Small.below_twice
#print axioms OrderFour.Small.below_twice_common
#print axioms OrderFour.Small.below_twice_periodic

-- BinaryPanel
#print axioms OrderFour.Changes.binary_fibre
#print axioms OrderFour.Changes.Switch.split_eq
#print axioms OrderFour.Changes.Switch.classify
#print axioms OrderFour.Changes.same_high
#print axioms OrderFour.Changes.Switch.half_rule
#print axioms OrderFour.Changes.Switch.panel

-- BlockAtCut
#print axioms OrderFour.History.third
#print axioms OrderFour.History.Cut.row_pass
#print axioms OrderFour.History.Cut.col_pass
#print axioms OrderFour.History.Cut.rows_together
#print axioms OrderFour.History.Cut.cols_together

-- BlockCommute
#print axioms OrderFour.Direct.commute_transfer
#print axioms OrderFour.Direct.remove_low
#print axioms OrderFour.Direct.high_read

-- Blocks
#print axioms OrderFour.Filtering.Orth.reverse
#print axioms OrderFour.Filtering.Run.sparse
#print axioms OrderFour.Filtering.Sparse.column
#print axioms OrderFour.Filtering.Sparse.row
#print axioms OrderFour.Filtering.Sparse.follow

-- BlockSections
#print axioms OrderFour.Process.distinct_classes
#print axioms OrderFour.Process.vertical_inj
#print axioms OrderFour.Process.horizontal_inj
#print axioms OrderFour.Process.column_section
#print axioms OrderFour.Process.row_section

-- BothMarginals
#print axioms OrderFour.Advance.Opposite.uniform_p
#print axioms OrderFour.Advance.moves_in_large
#print axioms OrderFour.Advance.same_weight_pair

-- BothOpenings
#print axioms OrderFour.Process.start_visit
#print axioms OrderFour.Process.entry_spec
#print axioms OrderFour.Process.in_log

-- BothTrees
#print axioms OrderFour.Ternary.no_extra
#print axioms OrderFour.Ternary.ForwardTree.locate
#print axioms OrderFour.Ternary.ForwardTree.witness
#print axioms OrderFour.Ternary.obstruction

-- BoundaryMove
#print axioms OrderFour.Advance.Boundary.ann
#print axioms OrderFour.Advance.Boundary.split
#print axioms OrderFour.Advance.Boundary.move

-- BoundaryStage
#print axioms OrderFour.Process.exchange_member
#print axioms OrderFour.Process.shallow.swap
#print axioms OrderFour.Process.Dynamic.not_fixed
#print axioms OrderFour.Process.Least.boundary

-- BoxTotals
#print axioms OrderFour.Ternary.in_box
#print axioms OrderFour.Ternary.total_member
#print axioms OrderFour.Ternary.box_population
#print axioms OrderFour.Ternary.box_raw
#print axioms OrderFour.Ternary.tally_kids
#print axioms OrderFour.Ternary.byColour_right
#print axioms OrderFour.Ternary.byColour_left
#print axioms OrderFour.Ternary.total_left

-- Branches
#print axioms OrderFour.Small.deeper
#print axioms OrderFour.Small.sum_children
#print axioms OrderFour.Small.grow

-- BranchRead
#print axioms OrderFour.Process.Bypass.read
#print axioms OrderFour.Process.read_line
#print axioms OrderFour.Process.over_swap

-- Bridge
#print axioms OrderFour.Bridge.Reduced.exchange
#print axioms OrderFour.Bridge.Reduced.read
#print axioms OrderFour.Bridge.agree
#print axioms OrderFour.Bridge.sameMask
#print axioms OrderFour.Bridge.crossOfOrthogonal
#print axioms OrderFour.Bridge.lowOrColumn
#print axioms OrderFour.Bridge.restore
#print axioms OrderFour.Bridge.orthogonalOfCross

-- Capacity
#print axioms OrderFour.Primes.cp
#print axioms OrderFour.Primes.cq
#print axioms OrderFour.Primes.pq
#print axioms OrderFour.mass_dvd
#print axioms OrderFour.mass_coverage
#print axioms OrderFour.Hits.lower
#print axioms OrderFour.Hits.exact
#print axioms OrderFour.Hits.bijective
#print axioms OrderFour.Hits.tiles

-- CellCounts
#print axioms OrderFour.Ternary.tally_signed
#print axioms OrderFour.Ternary.combine_entry
#print axioms OrderFour.Ternary.combine_total
#print axioms OrderFour.Ternary.component_vectors

-- Certification
#print axioms OrderFour.Changes.Exhaustion.systems
#print axioms OrderFour.Changes.Exhaustion.pair
#print axioms OrderFour.Changes.Exhaustion.common
#print axioms OrderFour.Changes.Exhaustion.periodic

-- Character
#print axioms OrderFour.primitiveChar
#print axioms OrderFour.char_eval
#print axioms OrderFour.at_order
#print axioms OrderFour.unit_invariance
#print axioms OrderFour.order_mod
#print axioms OrderFour.order_difference
#print axioms OrderFour.component_hit

-- Children
#print axioms OrderFour.Selections.Exact.size
#print axioms OrderFour.Selections.Plan.clash_later
#print axioms OrderFour.Selections.Valid.branch
#print axioms OrderFour.Selections.Valid.skip
#print axioms OrderFour.Selections.Valid.move

-- Choice
#print axioms OrderFour.Selections.clash_if_skip
#print axioms OrderFour.Selections.Valid.fixed
#print axioms OrderFour.Selections.Valid.ready

-- ChooseHalf
#print axioms OrderFour.Advance.pair_values
#print axioms OrderFour.Advance.equal_tone
#print axioms OrderFour.Advance.Witness.opposite
#print axioms OrderFour.Advance.Witness.pick

-- Circuit
#print axioms OrderFour.Filtering.packets_sum
#print axioms OrderFour.Filtering.Run.invariant
#print axioms OrderFour.Filtering.initial
#print axioms OrderFour.Filtering.final_kernel
#print axioms OrderFour.Filtering.Run.orthogonal

-- Close
#print axioms OrderFour.Terminal.Closed.rest
#print axioms OrderFour.Terminal.LastStage.remove
#print axioms OrderFour.Terminal.LastStage.close
#print axioms OrderFour.Terminal.LastStage.finish

-- CollapsedFace
#print axioms OrderFour.Ternary.collapsed_face

-- ColourCapacity
#print axioms OrderFour.Small.Gap.same_p
#print axioms OrderFour.Small.Gap.p_nonzero
#print axioms OrderFour.Small.Gap.physical_digit
#print axioms OrderFour.Small.Gap.colour_bound

-- ColourIndicators
#print axioms OrderFour.Advance.extend_rule
#print axioms OrderFour.Advance.StateAt.colour_only
#print axioms OrderFour.Advance.OpenCorner.palette
#print axioms OrderFour.Advance.Window.at_most
#print axioms OrderFour.Advance.Window.indicators

-- Colours
#print axioms OrderFour.Rect.colour_val
#print axioms OrderFour.Rect.colour_low
#print axioms OrderFour.Rect.cross_eq
#print axioms OrderFour.Rect.RankOne.compatible
#print axioms OrderFour.Rect.two_colours
#print axioms OrderFour.Rect.constant_colour

-- ColumnCentre
#print axioms OrderFour.Ternary.order_triple
#print axioms OrderFour.Ternary.build_base
#print axioms OrderFour.Ternary.ColumnBase.prefixes
#print axioms OrderFour.Ternary.ColumnBase.one

-- ColumnDigit
#print axioms OrderFour.Advance.accessible
#print axioms OrderFour.Advance.from_mod
#print axioms OrderFour.Advance.cast_residue
#print axioms OrderFour.Advance.address

-- ColumnSizes
#print axioms OrderFour.Process.Sized.swap
#print axioms OrderFour.Process.sizes_swap
#print axioms OrderFour.Process.Sized.pure
#print axioms OrderFour.Process.Sized.even
#print axioms OrderFour.Process.Sized.grow
#print axioms OrderFour.Process.Bypass.sizes
#print axioms OrderFour.Process.StripMove.sizes
#print axioms OrderFour.Process.Gate.double_size
#print axioms OrderFour.Process.Gate.halve_size

-- CommonOrder
#print axioms OrderFour.Small.Gap.no_drop
#print axioms OrderFour.Small.Gap.p_height

-- CompareBands
#print axioms OrderFour.Advance.relative_counts
#print axioms OrderFour.Advance.relative_counts_q
#print axioms OrderFour.Advance.sign_nonzero
#print axioms OrderFour.Advance.plain_counts
#print axioms OrderFour.Advance.Quiet.low
#print axioms OrderFour.Advance.Quiet.high
#print axioms OrderFour.Advance.Quiet.mixP
#print axioms OrderFour.Advance.Quiet.mixQ

-- CompleteAxis
#print axioms OrderFour.Small.Full.bound
#print axioms OrderFour.Small.Complete.zero
#print axioms OrderFour.Small.from_orbit
#print axioms OrderFour.Small.step_order
#print axioms OrderFour.Small.projected

-- CompleteDiagram
#print axioms OrderFour.Process.opposite_order
#print axioms OrderFour.Process.diagrams

-- CompletePaths
#print axioms OrderFour.Selections.trace_length
#print axioms OrderFour.Selections.trace_digits
#print axioms OrderFour.Selections.trace_mem
#print axioms OrderFour.Selections.Valid.exhausted
#print axioms OrderFour.Selections.in_trace
#print axioms OrderFour.Selections.reach_full
#print axioms OrderFour.Selections.Valid.finish

-- Completion
#print axioms OrderFour.History.sink_filter
#print axioms OrderFour.History.Sweep.apply
#print axioms OrderFour.History.Sweep.counts
#print axioms OrderFour.History.raw_size
#print axioms OrderFour.History.two_fibres

-- Components
#print axioms OrderFour.cofactor_kernel
#print axioms OrderFour.cofactor_order
#print axioms OrderFour.cofactor_hit
#print axioms OrderFour.Strip.hits
#print axioms OrderFour.two_terms
#print axioms OrderFour.size_two_hit
#print axioms OrderFour.size_two

-- Concentration
#print axioms OrderFour.Ternary.Release.part
#print axioms OrderFour.Ternary.Focus.keep
#print axioms OrderFour.Ternary.Focus.odd_column
#print axioms OrderFour.Ternary.Focus.unique_colour
#print axioms OrderFour.Ternary.Focus.off_counts

-- Condition
#print axioms OrderFour.Selections.tail_next
#print axioms OrderFour.Selections.tail_number
#print axioms OrderFour.Selections.node_cons
#print axioms OrderFour.Selections.ExactOne.branch
#print axioms OrderFour.Selections.ExactOne.skip
#print axioms OrderFour.Selections.fixedChild
#print axioms OrderFour.Selections.GoodOne.next
#print axioms OrderFour.Selections.GoodOne.step
#print axioms OrderFour.Selections.GoodOne.deep

-- ConstantLine
#print axioms OrderFour.Advance.Witness.positive
#print axioms OrderFour.Advance.Witness.marks
#print axioms OrderFour.Advance.Witness.additive
#print axioms OrderFour.Advance.Witness.line

-- ConstantMinority
#print axioms OrderFour.Advance.sign_sum_bound
#print axioms OrderFour.Advance.minority
#print axioms OrderFour.Advance.majority_moves

-- Continue
#print axioms OrderFour.Selections.swap_current
#print axioms OrderFour.Selections.Seed.swap
#print axioms OrderFour.Selections.Seed.lift
#print axioms OrderFour.Selections.Seed.move
#print axioms OrderFour.Selections.bounded_mono
#print axioms OrderFour.Selections.Seed.options

-- Contrast
#print axioms OrderFour.Contrast.ext_zero
#print axioms OrderFour.Contrast.coeff_diff
#print axioms OrderFour.Contrast.zero_differences
#print axioms OrderFour.Contrast.galois
#print axioms OrderFour.Contrast.compare
#print axioms OrderFour.Contrast.table

-- ContrastClasses
#print axioms OrderFour.Advance.polarity_eq
#print axioms OrderFour.Advance.polarity_sides
#print axioms OrderFour.Advance.parallel_signs

-- CornerCount
#print axioms OrderFour.Advance.same_weight
#print axioms OrderFour.Advance.Witness.on_diag
#print axioms OrderFour.Advance.Witness.off_diag
#print axioms OrderFour.Advance.Witness.counted

-- CornerNeighbours
#print axioms OrderFour.Advance.opposite_lines
#print axioms OrderFour.Advance.Witness.at_full
#print axioms OrderFour.Advance.Witness.adjacent

-- Corners
#print axioms OrderFour.Advance.OppositeBlocks.corners
#print axioms OrderFour.Advance.Corners.sum
#print axioms OrderFour.Advance.proper_entry

-- CornerSupport
#print axioms OrderFour.Advance.Corners.supplied
#print axioms OrderFour.Advance.Corners.uniform
#print axioms OrderFour.Advance.outside

-- Cover
#print axioms OrderFour.Selections.room
#print axioms OrderFour.Selections.Valid.unique
#print axioms OrderFour.Selections.Valid.exact
#print axioms OrderFour.Selections.Exact.symm
#print axioms OrderFour.Selections.Exact.fixRight
#print axioms OrderFour.Selections.ExactOne.size

-- CoverFromChanges
#print axioms OrderFour.Changes.Ledger.agree

-- CrossedClasses
#print axioms OrderFour.Advance.side_comm
#print axioms OrderFour.Advance.cross_bound
#print axioms OrderFour.Advance.crossed_classes

-- CrossedSupports
#print axioms OrderFour.Advance.OppositeBlocks.rich
#print axioms OrderFour.Advance.four_all
#print axioms OrderFour.Advance.two_exhaust
#print axioms OrderFour.Advance.Interior.same_columns

-- CrossFork
#print axioms OrderFour.Advance.Fork.invert
#print axioms OrderFour.Advance.Fork.decoder
#print axioms OrderFour.Advance.Fork.shares
#print axioms OrderFour.Advance.EmptyComparison.opposite_halves

-- CrossingExample
#print axioms OrderFour.Example.empty_match
#print axioms OrderFour.Example.next_match
#print axioms OrderFour.Example.atRoot
#print axioms OrderFour.Example.atDigit
#print axioms OrderFour.Example.formula
#print axioms OrderFour.Example.cut_mem
#print axioms OrderFour.Example.two_per_atom

-- Cut
#print axioms OrderFour.History.Cut.test
#print axioms OrderFour.History.Cut.pre
#print axioms OrderFour.History.Cut.post
#print axioms OrderFour.History.Cut.product

-- Cycles
#print axioms OrderFour.Small.Cycle.remove
#print axioms OrderFour.Small.bin_even
#print axioms OrderFour.Small.no_cycle

-- CycleSet
#print axioms OrderFour.Small.Cycle.extract
#print axioms OrderFour.Small.through

-- Cylinder
#print axioms OrderFour.Selections.conflict
#print axioms OrderFour.Selections.parents_card
#print axioms OrderFour.Selections.Plan.subkeys
#print axioms OrderFour.Selections.event_full
#print axioms OrderFour.Selections.event_count

-- Deformation
#print axioms OrderFour.weighted_zero
#print axioms OrderFour.star_char
#print axioms OrderFour.Spectral.twistRows
#print axioms OrderFour.Spectral.twistBoth
#print axioms OrderFour.phase_unit
#print axioms OrderFour.Spectral.shears

-- Dense
#print axioms OrderFour.Dense.primary
#print axioms OrderFour.Dense.hits
#print axioms OrderFour.Dense.pair

-- DenseOrigin
#print axioms OrderFour.Ternary.Layout.odd_zero
#print axioms OrderFour.Ternary.Layout.tally
#print axioms OrderFour.Ternary.Layout.collapse
#print axioms OrderFour.Ternary.impossible_binary
#print axioms OrderFour.Ternary.Layout.initial_packet

-- DetectSign
#print axioms OrderFour.Advance.test_variation
#print axioms OrderFour.Advance.weighted_split
#print axioms OrderFour.Advance.detect

-- DiagonalCounts
#print axioms OrderFour.Advance.OpenCorner.within
#print axioms OrderFour.Advance.OpenCorner.blank_across
#print axioms OrderFour.Advance.DoublePattern.separated
#print axioms OrderFour.Advance.DoublePattern.exact

-- Diagram
#print axioms OrderFour.History.Reached.sweep
#print axioms OrderFour.History.Diagram.reverse_read
#print axioms OrderFour.History.Diagram.schedule

-- DigitOrder
#print axioms OrderFour.Advance.residue
#print axioms OrderFour.Advance.common_prefix
#print axioms OrderFour.Advance.detects
#print axioms OrderFour.Advance.single_order

-- Digits
#print axioms OrderFour.Digits.split_letter
#print axioms OrderFour.Digits.hit_ne
#print axioms OrderFour.Digits.noCollision
#print axioms OrderFour.Digits.memZero
#print axioms OrderFour.Digits.size

-- Direction
#print axioms OrderFour.Reduction.Planes.reduced
#print axioms OrderFour.Reduction.Planes.mask
#print axioms OrderFour.Reduction.same_direction

-- DirectMask
#print axioms OrderFour.Direct.Cover.readout
#print axioms OrderFour.Direct.same_type

-- Divisible
#print axioms OrderFour.Small.colour_bound
#print axioms OrderFour.Small.divisible_hits
#print axioms OrderFour.Small.divisible

-- Double
#print axioms OrderFour.Selections.Two.swap
#print axioms OrderFour.Selections.Two.count
#print axioms OrderFour.Selections.Two.local_data
#print axioms OrderFour.Selections.Two.zero_odd
#print axioms OrderFour.Selections.side_child
#print axioms OrderFour.Selections.Two.split
#print axioms OrderFour.Selections.Two.skip

-- DoubleLines
#print axioms OrderFour.Advance.prepare_colour
#print axioms OrderFour.Advance.DoublePattern.prepare
#print axioms OrderFour.Advance.DoublePattern.progress

-- DoubleWindow
#print axioms OrderFour.Advance.OpenCorner.window
#print axioms OrderFour.Advance.three_tones
#print axioms OrderFour.Advance.Window.parts
#print axioms OrderFour.Advance.Window.column_pair
#print axioms OrderFour.Advance.Window.tone
#print axioms OrderFour.Advance.Window.separates

-- DualMask
#print axioms OrderFour.Direct.turn_entry
#print axioms OrderFour.Direct.turn_mul
#print axioms OrderFour.Direct.entry_swap
#print axioms OrderFour.Direct.adj_swap
#print axioms OrderFour.Direct.turn_cut
#print axioms OrderFour.Direct.turn_raw
#print axioms OrderFour.Direct.turn_back
#print axioms OrderFour.Direct.turn_indicator
#print axioms OrderFour.Direct.Cover.dual

-- Edge
#print axioms OrderFour.Filtering.binary_test
#print axioms OrderFour.Filtering.binary_colour
#print axioms OrderFour.Filtering.Gate.test
#print axioms OrderFour.Filtering.Passes.separates

-- EdgeDepth
#print axioms OrderFour.Advance.Boundary.div
#print axioms OrderFour.Advance.Boundary.parent
#print axioms OrderFour.Advance.Boundary.divisor
#print axioms OrderFour.Advance.Boundary.shape
#print axioms OrderFour.Advance.Boundary.rel
#print axioms OrderFour.Advance.Boundary.same_col
#print axioms OrderFour.Advance.Boundary.address
#print axioms OrderFour.Advance.Boundary.signs
#print axioms OrderFour.Advance.Boundary.odd_label

-- EmptyComparison
#print axioms OrderFour.Advance.EmptyComparison.swap
#print axioms OrderFour.Advance.EmptyComparison.identify
#print axioms OrderFour.Advance.EmptyComparison.obtain_wave

-- EmptyFirst
#print axioms OrderFour.Ternary.Layout.first_slices
#print axioms OrderFour.Ternary.Layout.row_seed
#print axioms OrderFour.Ternary.Layout.no_near

-- EndBatches
#print axioms OrderFour.Terminal.split_inputs
#print axioms OrderFour.Terminal.as_batch
#print axioms OrderFour.Terminal.sum_program
#print axioms OrderFour.Terminal.Closes.union
#print axioms OrderFour.Terminal.LastStage.one

-- Endpoint
#print axioms OrderFour.Hits.dvd
#print axioms OrderFour.Hits.inclusions
#print axioms OrderFour.Hits.valuations
#print axioms OrderFour.Hits.mirror
#print axioms OrderFour.Hits.exponents
#print axioms OrderFour.FirstDifference.result
#print axioms OrderFour.FirstDifference.common

-- Entrance

-- EqualSupports
#print axioms OrderFour.Advance.full_support
#print axioms OrderFour.Advance.Witness.proper_support
#print axioms OrderFour.Advance.Witness.entry
#print axioms OrderFour.Advance.normalize
#print axioms OrderFour.Advance.Witness.alternative

-- EvenParent
#print axioms OrderFour.Advance.swap_law
#print axioms OrderFour.Advance.line_law
#print axioms OrderFour.Advance.split_law
#print axioms OrderFour.Advance.preserve_colours
#print axioms OrderFour.Advance.reached_colours

-- Examples
#print axioms OrderFour.Statement.interval_pair
#print axioms OrderFour.Statement.realised

-- Extension
#print axioms OrderFour.Selections.combineCuts
#print axioms OrderFour.Selections.emptyCut
#print axioms OrderFour.Selections.extend_both
#print axioms OrderFour.Selections.finish_high

-- Face
#print axioms OrderFour.Ternary.Face.law
#print axioms OrderFour.Ternary.entry_sub
#print axioms OrderFour.Ternary.constant_on_line
#print axioms OrderFour.Ternary.two_columns
#print axioms OrderFour.Ternary.empty_neighbour

-- Families
#print axioms OrderFour.Process.mem_family
#print axioms OrderFour.Process.in_family
#print axioms OrderFour.Process.family_size
#print axioms OrderFour.Process.family_sum
#print axioms OrderFour.Process.family_map
#print axioms OrderFour.Process.family_exchange
#print axioms OrderFour.Process.section_family
#print axioms OrderFour.Process.place_single
#print axioms OrderFour.Process.SectionAt.exchange

-- Fibre
#print axioms OrderFour.Line.gram.card
#print axioms OrderFour.Line.gram.injective
#print axioms OrderFour.Line.gram.spectral

-- FibreCounts
#print axioms OrderFour.Advance.killed_multiple
#print axioms OrderFour.Advance.prime_equal
#print axioms OrderFour.Advance.count_transport

-- FilterBinary
#print axioms OrderFour.History.Box.mem
#print axioms OrderFour.History.restrict_cols
#print axioms OrderFour.History.restrict_rows
#print axioms OrderFour.History.binary_run

-- FilterKernel
#print axioms OrderFour.Filtering.matched
#print axioms OrderFour.Filtering.rows
#print axioms OrderFour.Filtering.columns
#print axioms OrderFour.Filtering.switch

-- FilterLine
#print axioms OrderFour.History.Line.cover
#print axioms OrderFour.History.Line.tracked
#print axioms OrderFour.History.Line.match
#print axioms OrderFour.History.Line.run

-- FinalAxis
#print axioms OrderFour.Advance.equal_address
#print axioms OrderFour.Advance.Boundary.unique
#print axioms OrderFour.Advance.Boundary.choose

-- FinalDepth
#print axioms OrderFour.Process.cyclic_setting
#print axioms OrderFour.Process.Least.final_level
#print axioms OrderFour.Process.Least.terminal
#print axioms OrderFour.Process.Least.single
#print axioms OrderFour.Process.Least.terminal_cell

-- FinalPair
#print axioms OrderFour.Terminal.LastStage.cap
#print axioms OrderFour.Terminal.LastStage.whole
#print axioms OrderFour.Terminal.LastStage.matching
#print axioms OrderFour.Terminal.LastStage.mate
#print axioms OrderFour.Terminal.LastStage.unique
#print axioms OrderFour.Terminal.LastStage.no_third

-- FinishSwitch
#print axioms OrderFour.Terminal.halves
#print axioms OrderFour.Terminal.single_row
#print axioms OrderFour.Terminal.LastStage.pair

-- FirstChange
#print axioms OrderFour.History.Stops.together
#print axioms OrderFour.History.Stops.split

-- FirstCuts
#print axioms OrderFour.Selections.Primes_bounds
#print axioms OrderFour.Selections.from_openings
#print axioms OrderFour.Selections.openings_agree

-- FlatPrefix
#print axioms OrderFour.Advance.same_from_digits
#print axioms OrderFour.Advance.horiz_cancel
#print axioms OrderFour.Advance.on_label
#print axioms OrderFour.Advance.rank_iff

-- ForcedHalves
#print axioms OrderFour.Selections.Trials.half_exact
#print axioms OrderFour.Selections.Trials.valid
#print axioms OrderFour.Selections.Trials.opening_data
#print axioms OrderFour.Selections.Trials.population

-- ForcedPrefix
#print axioms OrderFour.Process.pin
#print axioms OrderFour.Process.Dynamic.pin
#print axioms OrderFour.Process.Dynamic.mono
#print axioms OrderFour.Process.Lowest.active
#print axioms OrderFour.Process.Setting.gate

-- FourthCorner
#print axioms OrderFour.Advance.Exchange.supply
#print axioms OrderFour.Advance.Corners.available_p
#print axioms OrderFour.Advance.Corners.available_q
#print axioms OrderFour.Advance.OppositeBlocks.partner

-- FourthTables
#print axioms OrderFour.Ternary.fourth_zero
#print axioms OrderFour.Ternary.fourth_coeff
#print axioms OrderFour.Ternary.fourth_comparison
#print axioms OrderFour.Ternary.single_comparison

-- FourthWeights
#print axioms OrderFour.Ternary.fourth_square
#print axioms OrderFour.Ternary.real_imag
#print axioms OrderFour.Ternary.fourth_split
#print axioms OrderFour.Ternary.fourth_twist

-- FromFilters
#print axioms OrderFour.Selections.Sheet.makeStops
#print axioms OrderFour.Selections.Filters.process
#print axioms OrderFour.Selections.FilterConstruction.produce
#print axioms OrderFour.Selections.FilterConstruction.finite
#print axioms OrderFour.Selections.FilterConstruction.real

-- Frontier
#print axioms OrderFour.Advance.Interior.frontier
#print axioms OrderFour.Advance.Interior.reached_frontier

-- FullDigit
#print axioms OrderFour.Small.earlier
#print axioms OrderFour.Small.later
#print axioms OrderFour.Small.Full.forced

-- FullSheet
#print axioms OrderFour.Advance.ManyColours.one_axis
#print axioms OrderFour.Advance.ManyColours.horizontal_balance
#print axioms OrderFour.Advance.ManyColours.filled
#print axioms OrderFour.Advance.ManyColours.complete_table

-- Gap
#print axioms OrderFour.Small.colour_collision
#print axioms OrderFour.Small.Plain.odd
#print axioms OrderFour.Small.Gap.swap
#print axioms OrderFour.Small.Gap.letters
#print axioms OrderFour.Small.Gap.has
#print axioms OrderFour.Small.Gap.dp
#print axioms OrderFour.Small.Gap.dq
#print axioms OrderFour.Small.Gap.long
#print axioms OrderFour.Small.Gap.both

-- GateActions
#print axioms OrderFour.Process.Gate.flip
#print axioms OrderFour.Process.Gate.col_inj
#print axioms OrderFour.Process.Gate.row_inj
#print axioms OrderFour.Process.Gate.cols
#print axioms OrderFour.Process.Gate.rows
#print axioms OrderFour.Process.Gate.exchange
#print axioms OrderFour.Process.Gate.from_both

-- GateLabels
#print axioms OrderFour.Process.batch_bool
#print axioms OrderFour.Process.odd_position
#print axioms OrderFour.Process.Gate.paint_rows
#print axioms OrderFour.Process.Gate.paint_cols
#print axioms OrderFour.Process.Gate.recorded_width

-- GeneralSize
#print axioms OrderFour.Process.general_size
#print axioms OrderFour.Process.general_divisibility
#print axioms OrderFour.Process.fixed_size

-- Geometry
#print axioms OrderFour.Rect.two_neighbours

-- Grid
#print axioms OrderFour.Grid.uniform
#print axioms OrderFour.Grid.crossing
#print axioms OrderFour.Grid.recover

-- GridCounts
#print axioms OrderFour.Ternary.parity_cell
#print axioms OrderFour.Ternary.Face.parity
#print axioms OrderFour.Ternary.Face.values
#print axioms OrderFour.Ternary.Face.real_odd
#print axioms OrderFour.Ternary.Face.imag_odd
#print axioms OrderFour.Ternary.Face.two

-- HalfPeaks
#print axioms OrderFour.Advance.Window.odd
#print axioms OrderFour.Advance.Window.moves
#print axioms OrderFour.Advance.Window.fully
#print axioms OrderFour.Advance.Window.crossing
#print axioms OrderFour.Advance.Window.peak
#print axioms OrderFour.Advance.Window.wrong

-- HalfUniform
#print axioms OrderFour.Advance.measure_halves
#print axioms OrderFour.Advance.measure_along
#print axioms OrderFour.Advance.perpendicular_p
#print axioms OrderFour.Advance.perpendicular_q
#print axioms OrderFour.Advance.along_p
#print axioms OrderFour.Advance.along_q

-- HalfWave
#print axioms OrderFour.Advance.HalfWave.proper
#print axioms OrderFour.Advance.HalfWave.split
#print axioms OrderFour.Advance.HalfWave.two_labels
#print axioms OrderFour.Advance.HalfWave.tone
#print axioms OrderFour.Advance.HalfWave.label
#print axioms OrderFour.Advance.HalfWave.exterior

-- Halves
#print axioms OrderFour.Halves.independent
#print axioms OrderFour.Halves.align
#print axioms OrderFour.Halves.uniqueRoot
#print axioms OrderFour.Halves.noBranch
#print axioms OrderFour.Halves.commonRoot

-- Halving
#print axioms OrderFour.Rect.Flat.ne
#print axioms OrderFour.Rect.complete_two
#print axioms OrderFour.Rect.half_opposite
#print axioms OrderFour.Rect.remaining_half
#print axioms OrderFour.Rect.recover

-- Harmonic
#print axioms OrderFour.Line.wave_ne
#print axioms OrderFour.Line.norm_wave
#print axioms OrderFour.Line.wave_zero
#print axioms OrderFour.Line.continuous_wave
#print axioms OrderFour.Line.add_freq
#print axioms OrderFour.Line.add_space
#print axioms OrderFour.Line.inner_wave
#print axioms OrderFour.Line.to_fourier
#print axioms OrderFour.Line.coeff_shift
#print axioms OrderFour.Line.coeff_integral
#print axioms OrderFour.Line.uniqueness
#print axioms OrderFour.Line.recover_constant

-- Heights
#print axioms OrderFour.Small.depth
#print axioms OrderFour.Small.acts
#print axioms OrderFour.Small.transfer_zero
#print axioms OrderFour.Small.drop_step
#print axioms OrderFour.Small.not_killed
#print axioms OrderFour.Small.killed
#print axioms OrderFour.Small.same_height
#print axioms OrderFour.Small.intersect_cycle

-- HiddenCorner
#print axioms OrderFour.Advance.HiddenRun.corner

-- HiddenRows
#print axioms OrderFour.Advance.HiddenRun.law
#print axioms OrderFour.Advance.HiddenRun.distribution

-- HigherParity
#print axioms OrderFour.Ternary.opposite_residue
#print axioms OrderFour.Ternary.Layout.dual_column
#print axioms OrderFour.Ternary.Layout.higher

-- Histories
#print axioms OrderFour.Histories.digits_cons
#print axioms OrderFour.Histories.digits_length
#print axioms OrderFour.Histories.before_le
#print axioms OrderFour.Histories.before_tag
#print axioms OrderFour.Histories.before_tail
#print axioms OrderFour.Histories.weight_le
#print axioms OrderFour.Histories.suffix_order
#print axioms OrderFour.Histories.Samples.empty
#print axioms OrderFour.Histories.Samples.power
#print axioms OrderFour.Histories.Samples.congruence
#print axioms OrderFour.Histories.Axis.force
#print axioms OrderFour.Histories.noConflict
#print axioms OrderFour.Histories.findLetter
#print axioms OrderFour.Histories.Axis.consistentAt
#print axioms OrderFour.Histories.Axis.consistent

-- Horizontal
#print axioms OrderFour.Rect.odd_kills
#print axioms OrderFour.Rect.four_horiz
#print axioms OrderFour.Rect.horiz_order
#print axioms OrderFour.Rect.vertical_sign
#print axioms OrderFour.Rect.cast_sign
#print axioms OrderFour.Rect.decompose
#print axioms OrderFour.Rect.ratio

-- Hybrid
#print axioms OrderFour.Selections.pass_of_marks
#print axioms OrderFour.Selections.separate_of_targets
#print axioms OrderFour.Selections.mixed_valid
#print axioms OrderFour.Selections.on_subset
#print axioms OrderFour.Selections.same_on_low

-- Incidence
#print axioms OrderFour.Process.visits_cons
#print axioms OrderFour.Process.visits_skip
#print axioms OrderFour.Process.exposure
#print axioms OrderFour.Process.zero_ids
#print axioms OrderFour.Process.one_id
#print axioms OrderFour.Process.Remainder.extend
#print axioms OrderFour.Process.Remainder.add

-- Interior
#print axioms OrderFour.Advance.Interior.first
#print axioms OrderFour.Advance.Interior.second
#print axioms OrderFour.Advance.Interior.parent
#print axioms OrderFour.Advance.Interior.order
#print axioms OrderFour.Advance.Interior.divisor
#print axioms OrderFour.Advance.Interior.shape
#print axioms OrderFour.Advance.Interior.rel
#print axioms OrderFour.Advance.Interior.address

-- InteriorEntries
#print axioms OrderFour.Advance.ManyColours.present
#print axioms OrderFour.Advance.ManyColours.width
#print axioms OrderFour.Advance.ManyColours.half
#print axioms OrderFour.Advance.ManyColours.full_value
#print axioms OrderFour.Advance.ManyColours.off_value
#print axioms OrderFour.Advance.paired_eq

-- InteriorProgress
#print axioms OrderFour.Advance.HiddenRun.impossible
#print axioms OrderFour.Advance.Interior.progress

-- InteriorSplit
#print axioms OrderFour.Advance.Interior.ann
#print axioms OrderFour.Advance.Interior.relative
#print axioms OrderFour.Advance.Interior.split
#print axioms OrderFour.Advance.Interior.odd_full
#print axioms OrderFour.Advance.Interior.separate

-- InteriorWeights
#print axioms OrderFour.Advance.Interior.additive
#print axioms OrderFour.Advance.Interior.single
#print axioms OrderFour.Advance.Interior.absent
#print axioms OrderFour.Advance.Interior.shape_at

-- Intersection
#print axioms OrderFour.Histories.Readings.pos
#print axioms OrderFour.Histories.Readings.good
#print axioms OrderFour.Histories.Readings.intersection

-- Invisible
#print axioms OrderFour.Advance.invisible
#print axioms OrderFour.Advance.detect_uniform

-- Isolate
#print axioms OrderFour.Advance.score_values
#print axioms OrderFour.Advance.flat_score
#print axioms OrderFour.Advance.split_score
#print axioms OrderFour.Advance.few_outside
#print axioms OrderFour.Advance.isolate

-- IsolatedBalance
#print axioms OrderFour.Advance.score_balance
#print axioms OrderFour.Advance.rich_pair

-- Join
#print axioms OrderFour.Selections.Oriented.same

-- LastGate
#print axioms OrderFour.Selections.depth_test
#print axioms OrderFour.Selections.Last.overlap
#print axioms OrderFour.Selections.Oriented.combine
#print axioms OrderFour.Selections.Twin.filters

-- LastGrid
#print axioms OrderFour.Terminal.LastStage.total
#print axioms OrderFour.Terminal.replace_all
#print axioms OrderFour.Terminal.LastStage.complete

-- LastTable
#print axioms OrderFour.Advance.LastTable.only
#print axioms OrderFour.Advance.LastTable.forced
#print axioms OrderFour.Advance.LastTable.propagate

-- LayoutSize
#print axioms OrderFour.Ternary.population_one
#print axioms OrderFour.Ternary.parity_product
#print axioms OrderFour.Ternary.Layout.size_ternary
#print axioms OrderFour.Ternary.Layout.impossible

-- LeastStage
#print axioms OrderFour.Process.least_value
#print axioms OrderFour.Process.reachable_least
#print axioms OrderFour.Process.Lowest.swap
#print axioms OrderFour.Process.Least.swap
#print axioms OrderFour.Process.Lowest.bound
#print axioms OrderFour.Process.Lowest.keep
#print axioms OrderFour.Process.Lowest.no_skip
#print axioms OrderFour.Process.Lowest.changes
#print axioms OrderFour.Process.Lowest.no_line
#print axioms OrderFour.Process.Least.no_cut

-- Ledger
#print axioms OrderFour.Changes.Alternates.sum
#print axioms OrderFour.Changes.along
#print axioms OrderFour.Changes.Next.same
#print axioms OrderFour.Changes.Ledger.account

-- Lift
#print axioms OrderFour.Line.integers
#print axioms OrderFour.Line.lift_at
#print axioms OrderFour.Line.of_common
#print axioms OrderFour.Line.periodic

-- LineSigns
#print axioms OrderFour.Advance.via_third
#print axioms OrderFour.Advance.LastTable.same_support
#print axioms OrderFour.Advance.LastTable.same_sign

-- LineThrough
#print axioms OrderFour.Advance.take_line

-- Listed
#print axioms OrderFour.Process.Listed.swap
#print axioms OrderFour.Process.Listed.find
#print axioms OrderFour.Process.Gate.find_rows
#print axioms OrderFour.Process.Gate.find_cols
#print axioms OrderFour.Process.StripMove.find
#print axioms OrderFour.Process.Lowest.refuse

-- Literal
#print axioms OrderFour.Statement.characters
#print axioms OrderFour.Statement.spectral_iff
#print axioms OrderFour.Statement.character_zeros

-- LiteralDigits
#print axioms OrderFour.Statement.lower_digits
#print axioms OrderFour.Statement.actual_digit
#print axioms OrderFour.Statement.difference_iff
#print axioms OrderFour.Statement.fixed_iff
#print axioms OrderFour.Statement.specified_digits
#print axioms OrderFour.Statement.own

-- LocalLine
#print axioms OrderFour.Advance.local_line
#print axioms OrderFour.Advance.pair_profile
#print axioms OrderFour.Advance.selected_profile

-- LocalPeriod
#print axioms OrderFour.Advance.prime_periodic
#print axioms OrderFour.Advance.local_step
#print axioms OrderFour.Advance.sign_square
#print axioms OrderFour.Advance.weight_abs

-- LocalProjection
#print axioms OrderFour.Direct.transpose_act
#print axioms OrderFour.Direct.localize
#print axioms OrderFour.Direct.act_formula
#print axioms OrderFour.Direct.act_value

-- LocalReduction
#print axioms OrderFour.Advance.Interior.local_reduction
#print axioms OrderFour.Advance.Interior.local_above_three

-- LocalTables
#print axioms OrderFour.Tables.Additive.positive
#print axioms OrderFour.Tables.Additive.decompose
#print axioms OrderFour.Tables.Additive.binary
#print axioms OrderFour.Tables.Additive.sign
#print axioms OrderFour.Tables.parity

-- LocateVisit
#print axioms OrderFour.Process.Tape.locate
#print axioms OrderFour.Process.Tape.at_visit

-- Lookback
#print axioms OrderFour.Selections.Walk.reachable
#print axioms OrderFour.Selections.chosen_mono
#print axioms OrderFour.Selections.carry_decision
#print axioms OrderFour.Selections.common_flag
#print axioms OrderFour.Selections.common_flag_right

-- MainTheorem
#print axioms OrderFour.Paper.construction
#print axioms OrderFour.Paper.structured
#print axioms OrderFour.Paper.first_difference
#print axioms OrderFour.Paper.finite
#print axioms OrderFour.Paper.full
#print axioms OrderFour.Paper.fixed_spectrum
#print axioms OrderFour.Paper.own_digits
#print axioms OrderFour.Paper.periodic
#print axioms OrderFour.Paper.complete

-- Majority
#print axioms OrderFour.Advance.repeat_bool
#print axioms OrderFour.Advance.onto_bool
#print axioms OrderFour.Advance.Witness.major

-- Marking
#print axioms OrderFour.marked_zero
#print axioms OrderFour.Digits.Hit.weaken
#print axioms OrderFour.reflected_subset
#print axioms OrderFour.hit_from_uniform

-- Marks
#print axioms OrderFour.Process.Signal.transfer
#print axioms OrderFour.Process.Signal.reverse
#print axioms OrderFour.Process.same_below_refl
#print axioms OrderFour.Process.agree_refl
#print axioms OrderFour.Process.set_signal
#print axioms OrderFour.Process.set_below

-- MaskMatrix
#print axioms OrderFour.Direct.cut_sum
#print axioms OrderFour.Direct.red_cut
#print axioms OrderFour.Direct.red_indicator
#print axioms OrderFour.Direct.coeff_eq
#print axioms OrderFour.Direct.low_commute
#print axioms OrderFour.Direct.Cover.forward

-- MatchedGrid
#print axioms OrderFour.Advance.DoublePattern.crossed
#print axioms OrderFour.Advance.DoublePattern.additive
#print axioms OrderFour.Advance.DoublePattern.ray
#print axioms OrderFour.Advance.DoublePattern.select

-- Matcher
#print axioms OrderFour.History.inv_inv
#print axioms OrderFour.History.line_reverse
#print axioms OrderFour.History.test_both
#print axioms OrderFour.History.asTarget_iff
#print axioms OrderFour.History.move_row
#print axioms OrderFour.History.unique_match

-- Matching
#print axioms OrderFour.Advance.Window.wrong_left
#print axioms OrderFour.Advance.Window.wrong_right
#print axioms OrderFour.Advance.Window.if_wrong
#print axioms OrderFour.Advance.DoublePattern.if_wrong
#print axioms OrderFour.Advance.Window.matches

-- MateDepth
#print axioms OrderFour.Advance.Interior.depth_test
#print axioms OrderFour.Advance.Interior.neighbour_mate

-- Maximal
#print axioms OrderFour.History.initial
#print axioms OrderFour.History.Maximal.full
#print axioms OrderFour.History.Maximal.restrict
#print axioms OrderFour.History.advance
#print axioms OrderFour.History.split
#print axioms OrderFour.History.restore
#print axioms OrderFour.History.at_restoration

-- Mixed
#print axioms OrderFour.single_axis
#print axioms OrderFour.mixed_order
#print axioms OrderFour.MixedCase.first

-- Mutual
#print axioms OrderFour.Selections.Plan.flip
#print axioms OrderFour.Selections.Mutual.swap
#print axioms OrderFour.Selections.Mutual.occupied
#print axioms OrderFour.Selections.alternative
#print axioms OrderFour.Selections.away
#print axioms OrderFour.Selections.Mutual.align
#print axioms OrderFour.Selections.Mutual.later

-- NativeMatrix
#print axioms OrderFour.Reduction.adj_mem
#print axioms OrderFour.Reduction.adj_same
#print axioms OrderFour.Reduction.red_raw
#print axioms OrderFour.Reduction.red_back
#print axioms OrderFour.Reduction.red_add
#print axioms OrderFour.Reduction.eval_inj
#print axioms OrderFour.Reduction.orthogonal
#print axioms OrderFour.Reduction.reduced_orthogonal
#print axioms OrderFour.Reduction.red_shear

-- NeighbourDigits
#print axioms OrderFour.Advance.common_base
#print axioms OrderFour.Advance.horizontal_div
#print axioms OrderFour.Advance.one_deeper
#print axioms OrderFour.Advance.Witness.below_p
#print axioms OrderFour.Advance.Witness.below_q

-- Neighbours
#print axioms OrderFour.Rect.sign_even
#print axioms OrderFour.Rect.Partition.disjoint_on_column
#print axioms OrderFour.Rect.Partition.disjoint_on_row
#print axioms OrderFour.Rect.Partition.odd_overlap
#print axioms OrderFour.Rect.same_area
#print axioms OrderFour.Rect.Partition.neighbour

-- NeighbourSign
#print axioms OrderFour.Advance.Witness.locate
#print axioms OrderFour.Advance.Witness.at_same
#print axioms OrderFour.Advance.Witness.twins
#print axioms OrderFour.Advance.Witness.limited

-- Nested
#print axioms OrderFour.Changes.sum_full
#print axioms OrderFour.Changes.integral_term
#print axioms OrderFour.Changes.nested
#print axioms OrderFour.Changes.Switch.unique

-- NoGap
#print axioms OrderFour.Small.Gap.impossible

-- NonemptyBlock
#print axioms OrderFour.Advance.Hollow.signs
#print axioms OrderFour.Advance.DoublePattern.not_hollow
#print axioms OrderFour.Advance.DoublePattern.corner

-- NoSplit
#print axioms OrderFour.Selections.Mutual.label_constant
#print axioms OrderFour.Selections.Mutual.common_or_fixed
#print axioms OrderFour.Selections.Mutual.fixed_side
#print axioms OrderFour.Selections.Mutual.half

-- Obstruction
#print axioms OrderFour.Selections.blocked
#print axioms OrderFour.Selections.Mutual.paired
#print axioms OrderFour.Selections.stop

-- OccupiedComparison
#print axioms OrderFour.Advance.Twin.distinct
#print axioms OrderFour.Advance.ManyColours.stable_tone
#print axioms OrderFour.Advance.ManyColours.supply
#print axioms OrderFour.Advance.delta_p
#print axioms OrderFour.Advance.delta_q

-- OddRing
#print axioms OrderFour.Reduction.proper
#print axioms OrderFour.Reduction.two_zero
#print axioms OrderFour.Reduction.char_two
#print axioms OrderFour.Reduction.neg
#print axioms OrderFour.Reduction.root_mem
#print axioms OrderFour.Reduction.inverse_mem
#print axioms OrderFour.Reduction.phase_mem
#print axioms OrderFour.Reduction.entry_same
#print axioms OrderFour.Reduction.entry_ne

-- OffDiagonal
#print axioms OrderFour.Advance.Corners.colour_sub
#print axioms OrderFour.Advance.Corners.same_off
#print axioms OrderFour.Advance.Corners.equal_size

-- Offered
#print axioms OrderFour.Advance.Witness.direct
#print axioms OrderFour.Advance.Witness.offer
#print axioms OrderFour.Advance.Witness.offered_line

-- OmitAxis
#print axioms OrderFour.Small.per_p
#print axioms OrderFour.Small.axis_alternative
#print axioms OrderFour.Small.unsigned
#print axioms OrderFour.Small.from_period

-- OneAxis
#print axioms OrderFour.Selections.Plan.selfPass
#print axioms OrderFour.Selections.pass_set
#print axioms OrderFour.Selections.pass_skip
#print axioms OrderFour.Selections.Plan.common
#print axioms OrderFour.Selections.prefix_agree
#print axioms OrderFour.Selections.ExactOne.clash
#print axioms OrderFour.Selections.ExactOne.if_skip
#print axioms OrderFour.Selections.ExactOne.fixed
#print axioms OrderFour.Selections.ExactOne.dichotomy

-- OneColour
#print axioms OrderFour.Advance.same_sign
#print axioms OrderFour.Advance.one_rank
#print axioms OrderFour.Advance.Interior.solid
#print axioms OrderFour.Advance.Interior.find_line

-- OpenCorner
#print axioms OrderFour.Advance.large_class
#print axioms OrderFour.Advance.OpenCorner.ne_p
#print axioms OrderFour.Advance.OpenCorner.ne_q
#print axioms OrderFour.Advance.OpenCorner.near_empty
#print axioms OrderFour.Advance.OpenCorner.far_empty
#print axioms OrderFour.Advance.OpenCorner.sm
#print axioms OrderFour.Advance.OpenCorner.witness

-- OpenHalf
#print axioms OrderFour.Advance.OpenCorner.total
#print axioms OrderFour.Advance.OpenCorner.half
#print axioms OrderFour.Advance.OpenCorner.neighbours
#print axioms OrderFour.Advance.OpenCorner.recover
#print axioms OrderFour.Advance.OpenCorner.mixed

-- Opening
#print axioms OrderFour.Selections.Walk.seed
#print axioms OrderFour.Selections.Seed.relabel
#print axioms OrderFour.Selections.Opening.settle

-- OpeningTree
#print axioms OrderFour.History.Reading.flag
#print axioms OrderFour.History.Reading.on
#print axioms OrderFour.History.OpeningTree.follow
#print axioms OrderFour.History.OpeningTree.from_root

-- OpeningVisits
#print axioms OrderFour.Process.Tape.opening
#print axioms OrderFour.Process.Tape.initial

-- OppositePosition
#print axioms OrderFour.Advance.OpenCorner.twice
#print axioms OrderFour.Advance.OpenCorner.none_across
#print axioms OrderFour.Advance.OpenCorner.other

-- OppositeSigns
#print axioms OrderFour.Advance.StateAt.cell
#print axioms OrderFour.Advance.Opposite.same
#print axioms OrderFour.Advance.repeat_four
#print axioms OrderFour.Advance.same_label_score
#print axioms OrderFour.Advance.Opposite.uniform_q

-- Orbit
#print axioms OrderFour.Tables.Square.symm
#print axioms OrderFour.Tables.Square.scaled
#print axioms OrderFour.Tables.Square.all
#print axioms OrderFour.Tables.signed_additive
#print axioms OrderFour.Tables.signed_classification

-- OrbitLetters
#print axioms OrderFour.Advance.orbit_ne
#print axioms OrderFour.Advance.orbit_low
#print axioms OrderFour.Advance.assign

-- OriginColumns
#print axioms OrderFour.Ternary.Layout.width_at
#print axioms OrderFour.Ternary.Layout.zero_cell
#print axioms OrderFour.Ternary.Layout.list_seed
#print axioms OrderFour.Ternary.Layout.start_gap

-- OtherWave
#print axioms OrderFour.Advance.HalfWave.mate
#print axioms OrderFour.Advance.EmptyComparison.mate
#print axioms OrderFour.Advance.EmptyComparison.restore

-- OutsideCross
#print axioms OrderFour.Advance.outside_cross
#print axioms OrderFour.Advance.inter_leftover

-- OutsideRows
#print axioms OrderFour.Advance.OpenCorner.external_counts
#print axioms OrderFour.Advance.OpenCorner.another
#print axioms OrderFour.Advance.OpenCorner.outside_pair

-- OverlapCycles
#print axioms OrderFour.Small.phase_iff
#print axioms OrderFour.Small.RingSet.constant
#print axioms OrderFour.Small.RingSet.separate
#print axioms OrderFour.Small.Gap.cq
#print axioms OrderFour.Small.Gap.cp
#print axioms OrderFour.Small.Gap.pdvd
#print axioms OrderFour.Small.Gap.qdvd
#print axioms OrderFour.Small.Gap.q_height
#print axioms OrderFour.Small.Gap.apart
#print axioms OrderFour.Small.Gap.max_four
#print axioms OrderFour.Small.Gap.three

-- Overlapping
#print axioms OrderFour.Advance.corr_parts
#print axioms OrderFour.Advance.balance_piece
#print axioms OrderFour.Advance.both_pieces

-- Packets
#print axioms OrderFour.History.read_flip
#print axioms OrderFour.History.Frozen.move
#print axioms OrderFour.History.Box.live
#print axioms OrderFour.History.Box.sub

-- Paint
#print axioms OrderFour.Process.before_full
#print axioms OrderFour.Process.before_none
#print axioms OrderFour.Process.Signal.stay
#print axioms OrderFour.Process.Signal.mark
#print axioms OrderFour.Process.split_positions
#print axioms OrderFour.Process.paint_start
#print axioms OrderFour.Process.paint_join
#print axioms OrderFour.Process.paint_split
#print axioms OrderFour.Process.paint_one

-- PaintChange
#print axioms OrderFour.Process.Root.frozen
#print axioms OrderFour.Process.program_batch
#print axioms OrderFour.Process.paint_family
#print axioms OrderFour.Process.paint_exchange
#print axioms OrderFour.Process.Bypass.encode
#print axioms OrderFour.Process.Bypass.encode_right

-- PaintRight
#print axioms OrderFour.Process.StripMove.encode_right

-- PaintStrip
#print axioms OrderFour.Process.StripMove.factors
#print axioms OrderFour.Process.StripMove.encode

-- PaintTape
#print axioms OrderFour.Process.Gate.frozen
#print axioms OrderFour.Process.Signed.program
#print axioms OrderFour.Process.Tape.program
#print axioms OrderFour.Process.Tape.arrival

-- Pairing
#print axioms OrderFour.Selections.split_card
#print axioms OrderFour.Selections.pair_targets

-- Palette
#print axioms OrderFour.Advance.small_palette
#print axioms OrderFour.Advance.many
#print axioms OrderFour.Advance.Interior.saturated_colour
#print axioms OrderFour.Advance.Interior.proper
#print axioms OrderFour.Advance.Interior.original

-- Panel
#print axioms OrderFour.Direct.part_sum
#print axioms OrderFour.Direct.Panel.colOff
#print axioms OrderFour.Direct.Panel.rowOff
#print axioms OrderFour.Direct.Panel.read

-- Paper
#print axioms OrderFour.Paper.FiniteClaim.common
#print axioms OrderFour.Paper.FiniteClaim.periodic
#print axioms OrderFour.Paper.finite_iff
#print axioms OrderFour.Paper.strict
#print axioms OrderFour.Paper.outer
#print axioms OrderFour.Paper.outer_common
#print axioms OrderFour.Paper.outer_periodic
#print axioms OrderFour.Paper.assemble
#print axioms OrderFour.Paper.recorded
#print axioms OrderFour.Paper.conditional

-- ParallelChange
#print axioms OrderFour.Advance.observed
#print axioms OrderFour.Advance.ManyColours.p_halves
#print axioms OrderFour.Advance.ManyColours.q_halves

-- ParallelMove
#print axioms OrderFour.Advance.ManyColours.vacant_p
#print axioms OrderFour.Advance.ManyColours.provide_p
#print axioms OrderFour.Advance.ManyColours.prepare_p
#print axioms OrderFour.Advance.ManyColours.vacant_q
#print axioms OrderFour.Advance.ManyColours.provide_q
#print axioms OrderFour.Advance.ManyColours.prepare_q

-- ParallelWitness
#print axioms OrderFour.Advance.EmptyComparison.two_tests
#print axioms OrderFour.Advance.EmptyComparison.twin_p
#print axioms OrderFour.Advance.EmptyComparison.twin_q

-- ParityWeights
#print axioms OrderFour.Advance.colour_mod_two
#print axioms OrderFour.Advance.weight_mod_two
#print axioms OrderFour.Advance.width_even
#print axioms OrderFour.Advance.width_odd
#print axioms OrderFour.Advance.compression

-- PartitionProcess
#print axioms OrderFour.Process.Least.endpoints
#print axioms OrderFour.Process.partition_process
#print axioms OrderFour.Process.both_directions

-- Partitions
#print axioms OrderFour.Rect.Pairing.reverse
#print axioms OrderFour.Rect.Pairing.character
#print axioms OrderFour.Rect.Pairing.signed
#print axioms OrderFour.Rect.RankOne.reverse
#print axioms OrderFour.Rect.Saturated.reverse
#print axioms OrderFour.Rect.Saturated.restrict_sum
#print axioms OrderFour.Rect.start
#print axioms OrderFour.Rect.Partition.identity
#print axioms OrderFour.Rect.advance

-- Passage
#print axioms OrderFour.Changes.Passage.finish
#print axioms OrderFour.Changes.Passage.alternating
#print axioms OrderFour.Changes.Passage.nesting
#print axioms OrderFour.Changes.Routes.constant

-- Past
#print axioms OrderFour.History.Past.valid
#print axioms OrderFour.History.Past.on_half
#print axioms OrderFour.History.restoration_history
#print axioms OrderFour.History.restore_invariant
#print axioms OrderFour.History.split_invariant

-- Peaks
#print axioms OrderFour.Advance.signed_total
#print axioms OrderFour.Advance.sign_total
#print axioms OrderFour.Advance.majority_full
#print axioms OrderFour.Advance.outside_letter
#print axioms OrderFour.Advance.minority_place

-- PeakUnion
#print axioms OrderFour.Advance.peak_union
#print axioms OrderFour.Advance.all_letters
#print axioms OrderFour.Advance.across_full

-- Periodic
#print axioms OrderFour.Line.freq_inj
#print axioms OrderFour.Line.char_wave
#print axioms OrderFour.Line.offset
#print axioms OrderFour.Line.moments
#print axioms OrderFour.Line.fibres

-- PeriodicGrid
#print axioms OrderFour.Statement.real_orth
#print axioms OrderFour.Statement.all_representatives
#print axioms OrderFour.Statement.periodic_grid

-- Permutations
#print axioms OrderFour.Selections.chosen_target
#print axioms OrderFour.Selections.Live.sub
#print axioms OrderFour.Selections.Live.test
#print axioms OrderFour.Selections.Live.pass

-- Physical
#print axioms OrderFour.Filtering.sign_step
#print axioms OrderFour.Filtering.restore_step
#print axioms OrderFour.Filtering.Sparse.cross
#print axioms OrderFour.Filtering.physical
#print axioms OrderFour.Filtering.cross_product
#print axioms OrderFour.Filtering.retained

-- PhysicalAnchor
#print axioms OrderFour.Ternary.Layout.at_one
#print axioms OrderFour.Ternary.Layout.at_anchor
#print axioms OrderFour.Ternary.Layout.released

-- PhysicalGroups
#print axioms OrderFour.Ternary.large_letter
#print axioms OrderFour.Ternary.Layout.rows_at
#print axioms OrderFour.Ternary.Layout.finish_forward
#print axioms OrderFour.Ternary.Layout.data

-- PhysicalRelease
#print axioms OrderFour.Ternary.Data.convert

-- PickOutputs
#print axioms OrderFour.Advance.Extra.at_first
#print axioms OrderFour.Advance.Extra.at_second
#print axioms OrderFour.Advance.Extra.offer_all

-- Polarity
#print axioms OrderFour.Changes.halves_union
#print axioms OrderFour.Changes.halves_disjoint
#print axioms OrderFour.Changes.Switch.distinct
#print axioms OrderFour.Changes.bits_equal
#print axioms OrderFour.Changes.Switch.directions

-- Pool

-- Pooled
#print axioms OrderFour.Ternary.vanish_pool
#print axioms OrderFour.Ternary.parity_sum
#print axioms OrderFour.Ternary.preserve_vectors

-- Population
#print axioms OrderFour.Histories.Axis.root
#print axioms OrderFour.Histories.Readings.root
#print axioms OrderFour.Atoms.Model.population

-- Positions
#print axioms OrderFour.Process.Root.common
#print axioms OrderFour.Process.Root.exchange
#print axioms OrderFour.Process.Root.unique
#print axioms OrderFour.Process.ValidWing.exchange
#print axioms OrderFour.Process.ValidWing.common
#print axioms OrderFour.Process.Valid.exchange
#print axioms OrderFour.Process.Valid.mirror
#print axioms OrderFour.Process.Valid.row_eq
#print axioms OrderFour.Process.root_around

-- PrefixPhase
#print axioms OrderFour.Rect.Same.before
#print axioms OrderFour.Rect.Same.symm
#print axioms OrderFour.Rect.Same.product
#print axioms OrderFour.Rect.sign_on_prefix
#print axioms OrderFour.Rect.sign_on_grid
#print axioms OrderFour.Rect.Saturated.odd_full

-- Preliminary
#print axioms OrderFour.Advance.preliminary
#print axioms OrderFour.Advance.complete_label
#print axioms OrderFour.Advance.preliminary_program

-- PreparedLine
#print axioms OrderFour.Advance.ready
#print axioms OrderFour.Advance.Witness.prepare

-- PrepareStages
#print axioms OrderFour.Process.Listed.keep
#print axioms OrderFour.Process.ReadyAt.keep
#print axioms OrderFour.Process.Lowest.restore_at

-- PrimeSamples
#print axioms OrderFour.Advance.prime_samples
#print axioms OrderFour.Advance.signed_samples

-- ProductPaths
#print axioms OrderFour.Histories.Path.number
#print axioms OrderFour.Histories.Path.lookback
#print axioms OrderFour.Histories.Conditional.sum_children
#print axioms OrderFour.Histories.productAxis
#print axioms OrderFour.Histories.productReadings

-- Program
#print axioms OrderFour.History.Program.filter
#print axioms OrderFour.History.source_tracked
#print axioms OrderFour.History.source_filter

-- ProperCase
#print axioms OrderFour.Advance.Interior.active
#print axioms OrderFour.Advance.Interior.only_proper

-- ProperOverlap
#print axioms OrderFour.Advance.contained_pair
#print axioms OrderFour.Advance.proper_parts
#print axioms OrderFour.Advance.proper_uniform

-- ProperQuiet
#print axioms OrderFour.Advance.Unseparated.support
#print axioms OrderFour.Advance.Unseparated.move

-- Pure
#print axioms OrderFour.Pure.primitive
#print axioms OrderFour.Pure.mem_flip
#print axioms OrderFour.Pure.flip_flip
#print axioms OrderFour.Pure.card_flip
#print axioms OrderFour.Pure.mem_iff
#print axioms OrderFour.Pure.value
#print axioms OrderFour.Pure.factor
#print axioms OrderFour.Pure.at_root
#print axioms OrderFour.Pure.transfer
#print axioms OrderFour.Pure.budget
#print axioms OrderFour.Pure.divides

-- QPrefixes
#print axioms OrderFour.Ternary.Stem.more
#print axioms OrderFour.Ternary.Stem.under

-- Quarter
#print axioms OrderFour.Quarter.integralQuarter
#print axioms OrderFour.Quarter.balance

-- Quiet
#print axioms OrderFour.Advance.Quiet.left_mem
#print axioms OrderFour.Advance.Quiet.other_mem
#print axioms OrderFour.Advance.Quiet.class_of
#print axioms OrderFour.Advance.Quiet.partition
#print axioms OrderFour.Advance.Quiet.no_pair
#print axioms OrderFour.Advance.Quiet.no_two_uniform

-- QuietLine
#print axioms OrderFour.Advance.Quiet.occupation
#print axioms OrderFour.Advance.compare_sign
#print axioms OrderFour.Advance.rigid_on
#print axioms OrderFour.Advance.Quiet.rigid

-- QuietMove
#print axioms OrderFour.Advance.ConstantSupport.selected
#print axioms OrderFour.Advance.ConstantSupport.compatible
#print axioms OrderFour.Advance.ConstantSupport.move
#print axioms OrderFour.Advance.Quiet.move

-- RankSplit
#print axioms OrderFour.Advance.cross
#print axioms OrderFour.Advance.join_rank
#print axioms OrderFour.Advance.divide_rows

-- RawBinary
#print axioms OrderFour.History.Preserves.split
#print axioms OrderFour.History.Preserves.restore
#print axioms OrderFour.History.transport_clash
#print axioms OrderFour.History.Preserves.relabel

-- Reach
#print axioms OrderFour.Selections.Local.swap
#print axioms OrderFour.Selections.Fixed.all
#print axioms OrderFour.Selections.Reach.swap
#print axioms OrderFour.Selections.Reach.ok
#print axioms OrderFour.Selections.axis
#print axioms OrderFour.Selections.readings

-- ReachDepth
#print axioms OrderFour.Process.Least.interior
#print axioms OrderFour.Process.Least.final_depth

-- ReachedMarks
#print axioms OrderFour.Process.read_backward
#print axioms OrderFour.Process.at_end
#print axioms OrderFour.Process.batch_reindex
#print axioms OrderFour.Process.marked_process
#print axioms OrderFour.Process.CompleteTape.mirror
#print axioms OrderFour.Process.CompleteTape.reached

-- Readout
#print axioms OrderFour.Readout.eraseLow
#print axioms OrderFour.Readout.detect
#print axioms OrderFour.Readout.shear
#print axioms OrderFour.Readout.oddClass
#print axioms OrderFour.Readout.halfObstruction

-- Realize
#print axioms OrderFour.Selections.At.swap
#print axioms OrderFour.Selections.current_fits
#print axioms OrderFour.Selections.current_next
#print axioms OrderFour.Selections.At.produce
#print axioms OrderFour.Selections.At.nonempty
#print axioms OrderFour.Selections.At.split
#print axioms OrderFour.Selections.At.skip
#print axioms OrderFour.Selections.At.read

-- RealizeStrip
#print axioms OrderFour.Process.realize_choices
#print axioms OrderFour.Process.Lowest.no_prepared

-- RealLine
#print axioms OrderFour.Advance.shared
#print axioms OrderFour.Advance.realize

-- Rebase
#print axioms OrderFour.Advance.step_sum
#print axioms OrderFour.Advance.translate_key
#print axioms OrderFour.Advance.diagonal_shift
#print axioms OrderFour.Advance.OppositeBlocks.base
#print axioms OrderFour.Advance.OppositeBlocks.at_label
#print axioms OrderFour.Advance.OppositeBlocks.shift

-- RebasedColumns
#print axioms OrderFour.Ternary.ColumnBase.anchor
#print axioms OrderFour.Ternary.Centre.six

-- RebasedRows
#print axioms OrderFour.Ternary.Centre.parents
#print axioms OrderFour.Ternary.Centre.parent_set
#print axioms OrderFour.Ternary.Centre.left
#print axioms OrderFour.Ternary.Centre.right
#print axioms OrderFour.Ternary.Centre.translate_letter
#print axioms OrderFour.Ternary.Centre.choose_letter
#print axioms OrderFour.Ternary.Centre.distribution

-- Recenter
#print axioms OrderFour.Ternary.in_slide
#print axioms OrderFour.Ternary.unpack
#print axioms OrderFour.Ternary.relocate_card
#print axioms OrderFour.Ternary.relocate_nonempty
#print axioms OrderFour.Ternary.shifted_spectrum
#print axioms OrderFour.Ternary.shifted_saturation
#print axioms OrderFour.Ternary.same_slides
#print axioms OrderFour.Ternary.slide_node
#print axioms OrderFour.Ternary.slide_letter
#print axioms OrderFour.Ternary.set_colour

-- Recovery
#print axioms OrderFour.Rect.two_direction_recovery
#print axioms OrderFour.Rect.restore_state

-- ReducedKernel
#print axioms OrderFour.Direct.red_inner
#print axioms OrderFour.Direct.red_act
#print axioms OrderFour.Direct.cast_inner
#print axioms OrderFour.Direct.cast_act
#print axioms OrderFour.Direct.low_support
#print axioms OrderFour.Direct.local_sum
#print axioms OrderFour.Direct.odd_one
#print axioms OrderFour.Direct.local_mask

-- Reflection
#print axioms OrderFour.Pure.period
#print axioms OrderFour.Pure.fixed_nonzero
#print axioms OrderFour.Pure.total_zero
#print axioms OrderFour.Pure.tile_zero
#print axioms OrderFour.Pure.vanish

-- RelativeSigns
#print axioms OrderFour.Advance.vertical_cross
#print axioms OrderFour.Advance.LastTable.relative
#print axioms OrderFour.Advance.LastTable.group_line

-- Release
#print axioms OrderFour.Ternary.positive_cell
#print axioms OrderFour.Ternary.collected
#print axioms OrderFour.Ternary.Release.first
#print axioms OrderFour.Ternary.Release.other
#print axioms OrderFour.Ternary.Release.concentrated
#print axioms OrderFour.Ternary.Release.both
#print axioms OrderFour.Ternary.Release.winner

-- Repeated
#print axioms OrderFour.Advance.repeated

-- RepeatedMove
#print axioms OrderFour.Advance.ManyColours.repeated_p
#print axioms OrderFour.Advance.ManyColours.repeated_q

-- ResidualCycle
#print axioms OrderFour.Small.Complete.mono
#print axioms OrderFour.Small.under_twice
#print axioms OrderFour.Small.odd_period
#print axioms OrderFour.Small.pure_divides
#print axioms OrderFour.Small.no_residual

-- ResidueDigits
#print axioms OrderFour.Ternary.atNode.before
#print axioms OrderFour.Ternary.atNode.same
#print axioms OrderFour.Ternary.atNode.weaken
#print axioms OrderFour.Ternary.child_before
#print axioms OrderFour.Ternary.child_zero
#print axioms OrderFour.Ternary.at_child
#print axioms OrderFour.Ternary.same_letter
#print axioms OrderFour.Ternary.node_iff
#print axioms OrderFour.Ternary.digit_eq

-- ResidueFace
#print axioms OrderFour.Ternary.siblings.lower
#print axioms OrderFour.Ternary.siblings.kids
#print axioms OrderFour.Ternary.crt_face
#print axioms OrderFour.Ternary.simple_line

-- Residues
#print axioms OrderFour.Small.at_nat
#print axioms OrderFour.Small.count_zero
#print axioms OrderFour.Small.periodic_count
#print axioms OrderFour.Small.uniform

-- ResidueTrees
#print axioms OrderFour.Ternary.from_residues

-- Restore
#print axioms OrderFour.Tables.Diagonal.corners
#print axioms OrderFour.Tables.Diagonal.halves
#print axioms OrderFour.Tables.recover_signs
#print axioms OrderFour.Tables.diagonal_restore
#print axioms OrderFour.Tables.invert_four

-- RestoreLine
#print axioms OrderFour.Advance.OppositeBlocks.prepared
#print axioms OrderFour.Advance.Interior.no_whole

-- RestorePair
#print axioms OrderFour.Advance.reverse_split
#print axioms OrderFour.Advance.Witness.other_colour
#print axioms OrderFour.Advance.Witness.complement
#print axioms OrderFour.Advance.Witness.restore

-- RestorePlan
#print axioms OrderFour.Advance.Witness.plan
#print axioms OrderFour.Advance.Witness.two_colour

-- ReturnMass
#print axioms OrderFour.Ternary.drift_split
#print axioms OrderFour.Ternary.drift_row
#print axioms OrderFour.Ternary.marked_descend
#print axioms OrderFour.Ternary.Layout.region
#print axioms OrderFour.Ternary.Layout.child_mass

-- ReturnParity
#print axioms OrderFour.Ternary.Layout.branch
#print axioms OrderFour.Ternary.Layout.last_return
#print axioms OrderFour.Ternary.Layout.total_gap
#print axioms OrderFour.Ternary.Layout.initial_gap

-- Reverse
#print axioms OrderFour.Selections.Sheet.flagL
#print axioms OrderFour.Selections.Sheet.flagR
#print axioms OrderFour.Selections.skip_back
#print axioms OrderFour.Selections.Sheet.open_all

-- ReverseJourney
#print axioms OrderFour.Process.inverse_update
#print axioms OrderFour.Process.Journey.reverse
#print axioms OrderFour.Process.SectionAt.mirror_stage

-- ReverseLine
#print axioms OrderFour.Advance.Band.transit
#print axioms OrderFour.Advance.skipped
#print axioms OrderFour.Advance.unique_child

-- RootDigit
#print axioms OrderFour.Process.one_more
#print axioms OrderFour.Process.Root.child
#print axioms OrderFour.Process.part_of_root
#print axioms OrderFour.Process.Root.unique_containing
#print axioms OrderFour.Process.around_contains
#print axioms OrderFour.Process.Root.whole_of_fixed
#print axioms OrderFour.Process.Root.parent
#print axioms OrderFour.Process.Root.shrink

-- Roots
#print axioms OrderFour.Roots.Rules.center
#print axioms OrderFour.Roots.Rules.choose

-- RowCentre
#print axioms OrderFour.Ternary.same_join
#print axioms OrderFour.Ternary.centred_digit
#print axioms OrderFour.Ternary.Pattern.representative
#print axioms OrderFour.Ternary.Pattern.centre

-- SameType
#print axioms OrderFour.Selections.pass_trace
#print axioms OrderFour.Selections.meet_signs

-- Samples
#print axioms OrderFour.Selections.Valid.swap
#print axioms OrderFour.Selections.Valid.conditional
#print axioms OrderFour.Selections.sum_counts

-- Saturation
#print axioms OrderFour.Rect.character_unit
#print axioms OrderFour.Rect.actual
#print axioms OrderFour.Rect.deformed
#print axioms OrderFour.Rect.Flat.normSq
#print axioms OrderFour.Rect.Flat.pairing
#print axioms OrderFour.Rect.Flat.energy
#print axioms OrderFour.Rect.proportional
#print axioms OrderFour.Rect.inside
#print axioms OrderFour.Rect.bound
#print axioms OrderFour.Rect.Saturated.outside
#print axioms OrderFour.Rect.Saturated.disjoint

-- Schedule
#print axioms OrderFour.History.transpose_live
#print axioms OrderFour.History.Stops.last
#print axioms OrderFour.History.Schedulable.exhaust
#print axioms OrderFour.History.Schedulable.pair
#print axioms OrderFour.History.Schedulable.common
#print axioms OrderFour.History.Schedulable.periodic

-- SecondDirection
#print axioms OrderFour.Advance.Joint.flip_pair
#print axioms OrderFour.Advance.Detected.flip_pair
#print axioms OrderFour.Advance.Twin.turn
#print axioms OrderFour.Advance.HalfWave.outside
#print axioms OrderFour.Advance.HalfWave.cross_fork
#print axioms OrderFour.Advance.Identified.halves
#print axioms OrderFour.Advance.Identified.second
#print axioms OrderFour.Advance.visible_polarity

-- Sections
#print axioms OrderFour.Process.SectionAt.same
#print axioms OrderFour.Process.SectionAt.partition
#print axioms OrderFour.Process.SectionAt.outside
#print axioms OrderFour.Process.SectionAt.clear
#print axioms OrderFour.Process.SectionAt.replace

-- Sector
#print axioms OrderFour.Changes.Switch.actual_column
#print axioms OrderFour.Changes.Switch.restricted
#print axioms OrderFour.Changes.block_swap
#print axioms OrderFour.Changes.block_shift
#print axioms OrderFour.Changes.block_unit

-- SeparateRoots
#print axioms OrderFour.Selections.Free.exhausted
#print axioms OrderFour.Selections.free_from_distinct
#print axioms OrderFour.Selections.Mutual.oppose
#print axioms OrderFour.Selections.Mutual.allSkip

-- Shears
#print axioms OrderFour.half_phase
#print axioms OrderFour.odd_zero
#print axioms OrderFour.low_map
#print axioms OrderFour.low_sub
#print axioms OrderFour.low_mul
#print axioms OrderFour.separate

-- Sheets
#print axioms OrderFour.Selections.seq_mod
#print axioms OrderFour.Selections.digit_clash
#print axioms OrderFour.Selections.Sheet.path
#print axioms OrderFour.Selections.Sheet.pass
#print axioms OrderFour.Selections.Sheet.opening

-- ShoreCounts
#print axioms OrderFour.Advance.Aligned.swapped
#print axioms OrderFour.Advance.Measured.equal
#print axioms OrderFour.Advance.OpenCorner.test_p
#print axioms OrderFour.Advance.OpenCorner.test_q
#print axioms OrderFour.Advance.OpenCorner.whole_p
#print axioms OrderFour.Advance.OpenCorner.whole_q

-- ShortSums
#print axioms OrderFour.Small.per_q
#print axioms OrderFour.Small.bin_or_full
#print axioms OrderFour.Small.off
#print axioms OrderFour.Small.mono_p

-- SignalTransfer
#print axioms OrderFour.Process.SameBelow.le
#print axioms OrderFour.Process.copy_agree
#print axioms OrderFour.Process.copy_first
#print axioms OrderFour.Process.copy_second
#print axioms OrderFour.Process.Signed.transfer

-- SignedCover
#print axioms OrderFour.Direct.Cover.expand
#print axioms OrderFour.Direct.Cover.rowsZero
#print axioms OrderFour.Direct.Cover.colsZero
#print axioms OrderFour.Direct.Cover.direction

-- SignedPeak
#print axioms OrderFour.Advance.sign_peak

-- SignedProjection
#print axioms OrderFour.Small.tally_local
#print axioms OrderFour.Small.unless_binary
#print axioms OrderFour.Small.witness
#print axioms OrderFour.Small.see
#print axioms OrderFour.Small.vanishing_step
#print axioms OrderFour.Small.omit_axis

-- SignStep
#print axioms OrderFour.Process.set_outside
#print axioms OrderFour.Process.set_left
#print axioms OrderFour.Process.set_right
#print axioms OrderFour.Process.Action.sign

-- Single
#print axioms OrderFour.Selections.Single.two
#print axioms OrderFour.Selections.Single.half
#print axioms OrderFour.Selections.Single.on_low

-- SingleMove
#print axioms OrderFour.Advance.Interior.one_if_proper
#print axioms OrderFour.Advance.Interior.only
#print axioms OrderFour.Advance.Interior.monochrome
#print axioms OrderFour.Advance.Interior.singleton_move

-- SizeInduction
#print axioms OrderFour.Process.Action.sizes
#print axioms OrderFour.Process.Journey.sizes
#print axioms OrderFour.Process.origin_sizes
#print axioms OrderFour.Process.Journey.final_size

-- SkipActions
#print axioms OrderFour.Process.Bypass.reverse
#print axioms OrderFour.Process.Bypass.transit
#print axioms OrderFour.Process.Bypass.before
#print axioms OrderFour.Process.Bypass.after
#print axioms OrderFour.Process.Valid.skip

-- SliceCompare
#print axioms OrderFour.Selections.seq_prefix
#print axioms OrderFour.Selections.clash_digit
#print axioms OrderFour.Selections.AxisTests.within
#print axioms OrderFour.Selections.AxisTests.card
#print axioms OrderFour.Selections.AxisTests.valid
#print axioms OrderFour.Selections.AxisTests.compare

-- Slopes
#print axioms OrderFour.Ternary.labels_live
#print axioms OrderFour.Ternary.linear_E
#print axioms OrderFour.Ternary.linear_O
#print axioms OrderFour.Ternary.linear_T
#print axioms OrderFour.Ternary.slopes
#print axioms OrderFour.Ternary.persist
#print axioms OrderFour.Ternary.persist_T
#print axioms OrderFour.Ternary.both_parities

-- SlotOrder
#print axioms OrderFour.Ternary.child_differ
#print axioms OrderFour.Ternary.Differ.ne
#print axioms OrderFour.Ternary.deep_or_split
#print axioms OrderFour.Ternary.diff_order
#print axioms OrderFour.Ternary.last_order
#print axioms OrderFour.Ternary.vague_order

-- Small
#print axioms OrderFour.Small.Thin.hits
#print axioms OrderFour.Small.results
#print axioms OrderFour.Small.pair
#print axioms OrderFour.Small.common
#print axioms OrderFour.Small.periodic

-- SolidMove
#print axioms OrderFour.Advance.Interior.marked
#print axioms OrderFour.Advance.Interior.solid_move

-- Spectral
#print axioms OrderFour.Spectral.symm

-- SpectralGrid
#print axioms OrderFour.Statement.tiling_ae
#print axioms OrderFour.Statement.almost_periodic
#print axioms OrderFour.Statement.grid_image
#print axioms OrderFour.Statement.grid_card
#print axioms OrderFour.Statement.grid_spectrum

-- StageColours
#print axioms OrderFour.Process.admissible_swap
#print axioms OrderFour.Process.StripMove.colours
#print axioms OrderFour.Process.Action.colours
#print axioms OrderFour.Process.Journey.colours

-- StageOffers
#print axioms OrderFour.Process.Level.listed
#print axioms OrderFour.Process.Level.exchanged
#print axioms OrderFour.Process.Least.dynamic
#print axioms OrderFour.Process.Least.forbid_gate
#print axioms OrderFour.Process.Least.ready
#print axioms OrderFour.Process.ReadyAt.swapped

-- StartingStage
#print axioms OrderFour.Process.begin_inj
#print axioms OrderFour.Process.top_root
#print axioms OrderFour.Process.around_self
#print axioms OrderFour.Process.Setting.start
#print axioms OrderFour.Process.Setting.standard
#print axioms OrderFour.Process.Setting.finish

-- Stops
#print axioms OrderFour.Histories.Readings.leftConsistent
#print axioms OrderFour.Histories.Readings.rightConsistent
#print axioms OrderFour.Histories.Readings.leftSame
#print axioms OrderFour.Histories.Readings.rightSame
#print axioms OrderFour.Histories.Readings.terminal

-- StopsFromPaths
#print axioms OrderFour.Selections.Opening.refine
#print axioms OrderFour.Selections.build_stops

-- StreamCounts
#print axioms OrderFour.Atoms.bucket_sum
#print axioms OrderFour.Atoms.bucket_swap
#print axioms OrderFour.Atoms.root_bucket
#print axioms OrderFour.Atoms.singletonReadings
#print axioms OrderFour.Atoms.inhabited_model

-- StrictHalf
#print axioms OrderFour.Advance.not_opposite
#print axioms OrderFour.Advance.strict_half

-- StripActions
#print axioms OrderFour.Process.Setting.swap
#print axioms OrderFour.Process.Setting.turn
#print axioms OrderFour.Process.Setting.divleft
#print axioms OrderFour.Process.Setting.odd
#print axioms OrderFour.Process.StripMove.before_inj
#print axioms OrderFour.Process.StripMove.after_inj
#print axioms OrderFour.Process.StripMove.before
#print axioms OrderFour.Process.StripMove.after

-- Successive
#print axioms OrderFour.Changes.low_high
#print axioms OrderFour.Changes.same_direction

-- Support
#print axioms OrderFour.Advance.transpose_shear
#print axioms OrderFour.Advance.shape
#print axioms OrderFour.Advance.same_class
#print axioms OrderFour.Advance.proper_colours
#print axioms OrderFour.Advance.rectangle_divisor

-- Switch
#print axioms OrderFour.Changes.Switch.reverse
#print axioms OrderFour.Changes.Switch.equal_card
#print axioms OrderFour.Changes.Switch.odd
#print axioms OrderFour.Changes.Switch.same_colour

-- Synchronized
#print axioms OrderFour.same_history
#print axioms OrderFour.Compared.same
#print axioms OrderFour.Marked.synchronize
#print axioms OrderFour.Marked.hits
#print axioms OrderFour.of_markings

-- Tape
#print axioms OrderFour.Process.Tape.bare
#print axioms OrderFour.Process.Tape.append
#print axioms OrderFour.Process.Tape.transfer
#print axioms OrderFour.Process.Signed.tape
#print axioms OrderFour.Process.Journey.annotate

-- Targets
#print axioms OrderFour.Histories.Pass.shorten
#print axioms OrderFour.Histories.Support.retreat
#print axioms OrderFour.Histories.Support.compatible
#print axioms OrderFour.Histories.Readings.common
#print axioms OrderFour.Histories.Readings.meet

-- Terminal
#print axioms OrderFour.Terminal.together
#print axioms OrderFour.Terminal.binary_order
#print axioms OrderFour.Terminal.Together.cap
#print axioms OrderFour.Terminal.Together.join
#print axioms OrderFour.Terminal.Together.fixed

-- TerminalCounts
#print axioms OrderFour.Ternary.LastForward.constant
#print axioms OrderFour.Ternary.LastReturn.even
#print axioms OrderFour.Ternary.BranchCounts.parity
#print axioms OrderFour.Ternary.ChildMass.equal

-- TernaryLayout
#print axioms OrderFour.Ternary.Layout.row
#print axioms OrderFour.Ternary.Layout.inside
#print axioms OrderFour.Ternary.Layout.cards
#print axioms OrderFour.Ternary.Layout.pooling
#print axioms OrderFour.Ternary.Layout.old
#print axioms OrderFour.Ternary.Layout.found

-- TernaryObstruction
#print axioms OrderFour.Ternary.Layout.turn_mass
#print axioms OrderFour.Ternary.Layout.exclude

-- TernaryTree
#print axioms OrderFour.Ternary.ReturnTree.advance
#print axioms OrderFour.Ternary.ReturnTree.impossible

-- TheoremOne
#print axioms OrderFour.Statement.reflect
#print axioms OrderFour.Statement.theorem_one

-- Thin
#print axioms OrderFour.Small.of_card
#print axioms OrderFour.Small.erase_binary
#print axioms OrderFour.Small.Thin.bound
#print axioms OrderFour.Small.squeeze

-- ThirdRow
#print axioms OrderFour.Advance.OppositeBlocks.extra
#print axioms OrderFour.Advance.Extra.first
#print axioms OrderFour.Advance.Extra.second
#print axioms OrderFour.Advance.Extra.colours
#print axioms OrderFour.Advance.Extra.absent
#print axioms OrderFour.Advance.Extra.opposite
#print axioms OrderFour.Advance.Extra.same_set

-- ThreeFork
#print axioms OrderFour.Advance.shared_change
#print axioms OrderFour.Advance.ThreeDistinct.varies
#print axioms OrderFour.Advance.Identified.fork_p
#print axioms OrderFour.Advance.ManyColours.three_seen

-- ThreeLabels
#print axioms OrderFour.Advance.project_colour
#print axioms OrderFour.Advance.projection
#print axioms OrderFour.Advance.vertical_compat
#print axioms OrderFour.Advance.three_labels
#print axioms OrderFour.Advance.vertical_one_column

-- Tiling
#print axioms OrderFour.Tiling.coverage
#print axioms OrderFour.Tiling.collision
#print axioms OrderFour.Tiling.common

-- Track
#print axioms OrderFour.History.Track.start
#print axioms OrderFour.History.Track.skip
#print axioms OrderFour.History.Track.split
#print axioms OrderFour.History.Track.before_restore
#print axioms OrderFour.History.Track.restore

-- TrackLine
#print axioms OrderFour.History.Track.symm
#print axioms OrderFour.History.clash_insert
#print axioms OrderFour.History.Track.line

-- TransferTernary
#print axioms OrderFour.Ternary.empty_release
#print axioms OrderFour.Ternary.concentrated_release
#print axioms OrderFour.Ternary.Release.move
#print axioms OrderFour.Ternary.Release.persist

-- Transit
#print axioms OrderFour.Changes.Transit.id
#print axioms OrderFour.Changes.Transit.trans
#print axioms OrderFour.Changes.Change.half_odd
#print axioms OrderFour.Changes.Change.full_even
#print axioms OrderFour.Changes.Change.before_odd
#print axioms OrderFour.Changes.Change.after_odd
#print axioms OrderFour.Changes.Between.flip
#print axioms OrderFour.Changes.sees
#print axioms OrderFour.Changes.Between.next

-- Transport
#print axioms OrderFour.Reduction.reduce_transport
#print axioms OrderFour.Reduction.on_different
#print axioms OrderFour.Reduction.commute_low
#print axioms OrderFour.Reduction.zero_gram

-- TransportPath
#print axioms OrderFour.History.Tracked.batch_iff
#print axioms OrderFour.History.Tracked.two
#print axioms OrderFour.History.Preserves.id
#print axioms OrderFour.History.Preserves.trans
#print axioms OrderFour.History.Preserves.add
#print axioms OrderFour.History.Preserves.skip
#print axioms OrderFour.History.Preserves.line
#print axioms OrderFour.History.Box.filter_swap
#print axioms OrderFour.History.Preserves.swap

-- TreeStep
#print axioms OrderFour.Process.Signed.classify
#print axioms OrderFour.Process.Initial.smaller
#print axioms OrderFour.Process.Initial.same

-- Trials
#print axioms OrderFour.Selections.Trials.gate
#print axioms OrderFour.Selections.Trials.outputs
#print axioms OrderFour.Selections.binary_labels
#print axioms OrderFour.Selections.Trials.different

-- Twice
#print axioms OrderFour.Changes.opposite_bit
#print axioms OrderFour.Changes.Switch.four_corner
#print axioms OrderFour.Changes.Switch.column_sum
#print axioms OrderFour.Changes.Switch.double

-- TwoColours
#print axioms OrderFour.Advance.Witness.bigger
#print axioms OrderFour.Advance.Witness.component
#print axioms OrderFour.Advance.Witness.not_whole

-- TwoContrasts
#print axioms OrderFour.Advance.Interior.represent
#print axioms OrderFour.Advance.OppositeBlocks.on_sign
#print axioms OrderFour.Advance.Extra.off_sign
#print axioms OrderFour.Advance.select_side

-- TwoExchanges
#print axioms OrderFour.Advance.join_across
#print axioms OrderFour.Advance.Corners.exchange

-- TwoLevels
#print axioms OrderFour.Advance.crossing
#print axioms OrderFour.Advance.Quiet.size
#print axioms OrderFour.Advance.Quiet.additive
#print axioms OrderFour.Advance.Quiet.data
#print axioms OrderFour.Advance.Quiet.base

-- TwoOrders
#print axioms OrderFour.Advance.digit_order
#print axioms OrderFour.Advance.two_orders
#print axioms OrderFour.Advance.cross_pair

-- TwoRows
#print axioms OrderFour.Advance.Witness.contained
#print axioms OrderFour.Advance.Witness.pos
#print axioms OrderFour.Advance.Witness.find
#print axioms OrderFour.Advance.Witness.compatible
#print axioms OrderFour.Advance.Witness.copy

-- TwoSigns
#print axioms OrderFour.Selections.Oriented.population
#print axioms OrderFour.Selections.same_counts
#print axioms OrderFour.Selections.OneSign.combine
#print axioms OrderFour.Selections.OneSignConstruction.filters

-- Uniform
#print axioms OrderFour.Uniform.paired_even
#print axioms OrderFour.Uniform.Stops.sub
#print axioms OrderFour.Uniform.Stops.highEven
#print axioms OrderFour.Uniform.Stops.allLow
#print axioms OrderFour.Uniform.homogeneous

-- UniformRelease
#print axioms OrderFour.Ternary.scale_count
#print axioms OrderFour.Ternary.other_digit
#print axioms OrderFour.Ternary.divide_mod
#print axioms OrderFour.Ternary.divide_parity
#print axioms OrderFour.Ternary.Release.uniform

-- Uniqueness
#print axioms OrderFour.Selections.packing
#print axioms OrderFour.Selections.finite_bound
#print axioms OrderFour.Selections.finite_count
#print axioms OrderFour.Selections.finite_chosen
#print axioms OrderFour.Selections.compare
#print axioms OrderFour.Selections.unique

-- UseCandidate
#print axioms OrderFour.Process.Least.same_rows
#print axioms OrderFour.Process.Least.no_candidate

-- VisibleChange
#print axioms OrderFour.Advance.ManyColours.horizontal
#print axioms OrderFour.Advance.ManyColours.vertical
#print axioms OrderFour.Advance.ManyColours.constant_p
#print axioms OrderFour.Advance.ManyColours.constant_q

-- VisibleHalf
#print axioms OrderFour.Advance.ManyColours.exactly_half
#print axioms OrderFour.Advance.ManyColours.jump
#print axioms OrderFour.Advance.ManyColours.across

-- Visit
#print axioms OrderFour.Process.Signed.action

-- VisitCuts
#print axioms OrderFour.Process.CompleteTape.visit
#print axioms OrderFour.Process.recovered_change

-- VisitPath
#print axioms OrderFour.Process.visits_add
#print axioms OrderFour.Process.end_width
#print axioms OrderFour.Process.Tape.follow
#print axioms OrderFour.Process.Tape.first

-- WalshMarginal
#print axioms OrderFour.Advance.four_indicator
#print axioms OrderFour.Advance.three_counts

-- WaveTable
#print axioms OrderFour.Rect.wave_zero
#print axioms OrderFour.Rect.local_coeff
#print axioms OrderFour.Rect.local_contrast
#print axioms OrderFour.Rect.local_rectangle

-- Weights
#print axioms OrderFour.Contrast.weighted

-- WholeCases
#print axioms OrderFour.Advance.ManyColours.cases
#print axioms OrderFour.Advance.Interior.reached_cases

-- WholeLines
#print axioms OrderFour.Advance.ManyColours.home
#print axioms OrderFour.Advance.ManyColours.point
#print axioms OrderFour.Advance.ManyColours.same_column
#print axioms OrderFour.Advance.ManyColours.take
#print axioms OrderFour.Advance.ManyColours.line

-- WholeMove
#print axioms OrderFour.Advance.cover_two
#print axioms OrderFour.Advance.Interior.whole_move

-- WholePattern
#print axioms OrderFour.Advance.pattern

-- WidePosition
#print axioms OrderFour.Advance.OpenCorner.no_wide
#print axioms OrderFour.Advance.OpenCorner.small_columns
#print axioms OrderFour.Advance.OpenCorner.restorable

-- Width
#print axioms OrderFour.History.width_swap
#print axioms OrderFour.History.Line.width_step
#print axioms OrderFour.History.width_half
#print axioms OrderFour.History.width_both
#print axioms OrderFour.History.odd_half
#print axioms OrderFour.History.width_one
#print axioms OrderFour.History.Program.width
#print axioms OrderFour.History.source_width

-- Window
#print axioms OrderFour.Line.window
#print axioms OrderFour.Line.slice_iff
#print axioms OrderFour.Line.int_slice
#print axioms OrderFour.Line.shifted_L2
#print axioms OrderFour.Line.periodize_L2
#print axioms OrderFour.Line.unfold_integral
#print axioms OrderFour.Line.periodize_coeff

-- WindowRelation
#print axioms OrderFour.Advance.Window.equation
#print axioms OrderFour.Advance.Window.same_half
#print axioms OrderFour.Advance.Window.across
#print axioms OrderFour.Advance.Window.invisible

-- WorkMeasure
#print axioms OrderFour.Process.work_swap
#print axioms OrderFour.Process.double_swap
#print axioms OrderFour.Process.replaced_sum
#print axioms OrderFour.Process.Action.balance
#print axioms OrderFour.Process.StripMove.less
#print axioms OrderFour.Process.Bypass.less
#print axioms OrderFour.Process.Gate.level
#print axioms OrderFour.Process.Gate.fewer

-- ZeroBlocks
#print axioms OrderFour.Direct.forward_gram
#print axioms OrderFour.Direct.masked_rows
#print axioms OrderFour.Direct.masked_cols
#print axioms OrderFour.Direct.row_zeros
#print axioms OrderFour.Direct.col_zeros
#print axioms OrderFour.Direct.comm
#print axioms OrderFour.Direct.cancel_count
