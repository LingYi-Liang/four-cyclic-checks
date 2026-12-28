import OrderFour

/- Inspect the transitive axiom dependencies of every public theorem. -/

-- Arithmetic
#print axioms OrderFour.Contrast.tally_char
#print axioms OrderFour.Contrast.mask_iff
#print axioms OrderFour.Contrast.pair_iff
#print axioms OrderFour.Contrast.canonical_step
#print axioms OrderFour.Contrast.rectangle
#print axioms OrderFour.Contrast.three_steps
#print axioms OrderFour.Contrast.integer_iff
#print axioms OrderFour.Contrast.IntegerCase.first

-- Atoms
#print axioms OrderFour.Atoms.memBucket
#print axioms OrderFour.Atoms.Model.words
#print axioms OrderFour.Atoms.Model.ownWords
#print axioms OrderFour.Atoms.Model.memPart
#print axioms OrderFour.Atoms.Model.atom
#print axioms OrderFour.Atoms.Model.wholeAtom
#print axioms OrderFour.Atoms.Model.stops
#print axioms OrderFour.Atoms.oneType

-- AxisOnly
#print axioms OrderFour.remove_constant
#print axioms OrderFour.remove_phase
#print axioms OrderFour.strip_constant

-- Balance
#print axioms OrderFour.Balance.Complete.bijective
#print axioms OrderFour.Balance.Complete.parent
#print axioms OrderFour.Balance.Complete.equalChildren
#print axioms OrderFour.Balance.Complete.zero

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

-- Character
#print axioms OrderFour.primitiveChar
#print axioms OrderFour.char_eval
#print axioms OrderFour.at_order
#print axioms OrderFour.unit_invariance
#print axioms OrderFour.order_mod
#print axioms OrderFour.order_difference
#print axioms OrderFour.component_hit

-- Components
#print axioms OrderFour.cofactor_kernel
#print axioms OrderFour.cofactor_order
#print axioms OrderFour.cofactor_hit
#print axioms OrderFour.Strip.hits
#print axioms OrderFour.two_terms
#print axioms OrderFour.size_two_hit
#print axioms OrderFour.size_two

-- Contrast
#print axioms OrderFour.Contrast.ext_zero
#print axioms OrderFour.Contrast.coeff_diff
#print axioms OrderFour.Contrast.zero_differences
#print axioms OrderFour.Contrast.galois
#print axioms OrderFour.Contrast.compare
#print axioms OrderFour.Contrast.table

-- Deformation
#print axioms OrderFour.weighted_zero
#print axioms OrderFour.star_char
#print axioms OrderFour.Spectral.twistRows
#print axioms OrderFour.Spectral.twistBoth
#print axioms OrderFour.phase_unit
#print axioms OrderFour.Spectral.shears

-- Digits
#print axioms OrderFour.Digits.split_letter
#print axioms OrderFour.Digits.hit_ne
#print axioms OrderFour.Digits.noCollision
#print axioms OrderFour.Digits.memZero
#print axioms OrderFour.Digits.size

-- Endpoint
#print axioms OrderFour.Hits.dvd
#print axioms OrderFour.Hits.inclusions
#print axioms OrderFour.Hits.valuations
#print axioms OrderFour.Hits.mirror
#print axioms OrderFour.Hits.exponents
#print axioms OrderFour.FirstDifference.result
#print axioms OrderFour.FirstDifference.common

-- Fibre
#print axioms OrderFour.Line.gram.card
#print axioms OrderFour.Line.gram.injective
#print axioms OrderFour.Line.gram.spectral

-- Grid
#print axioms OrderFour.Grid.uniform
#print axioms OrderFour.Grid.crossing
#print axioms OrderFour.Grid.recover

-- Halves
#print axioms OrderFour.Halves.independent
#print axioms OrderFour.Halves.align
#print axioms OrderFour.Halves.uniqueRoot
#print axioms OrderFour.Halves.noBranch
#print axioms OrderFour.Halves.commonRoot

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

-- Intersection
#print axioms OrderFour.Histories.Readings.pos
#print axioms OrderFour.Histories.Readings.good
#print axioms OrderFour.Histories.Readings.intersection

-- Lift
#print axioms OrderFour.Line.integers
#print axioms OrderFour.Line.lift_at
#print axioms OrderFour.Line.of_common
#print axioms OrderFour.Line.periodic

-- Marking
#print axioms OrderFour.marked_zero
#print axioms OrderFour.Digits.Hit.weaken
#print axioms OrderFour.reflected_subset
#print axioms OrderFour.hit_from_uniform

-- Mixed
#print axioms OrderFour.single_axis
#print axioms OrderFour.mixed_order
#print axioms OrderFour.MixedCase.first

-- Periodic
#print axioms OrderFour.Line.freq_inj
#print axioms OrderFour.Line.char_wave
#print axioms OrderFour.Line.offset
#print axioms OrderFour.Line.moments
#print axioms OrderFour.Line.fibres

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

-- Quarter
#print axioms OrderFour.Quarter.integralQuarter
#print axioms OrderFour.Quarter.balance

-- Readout
#print axioms OrderFour.Readout.eraseLow
#print axioms OrderFour.Readout.detect
#print axioms OrderFour.Readout.shear
#print axioms OrderFour.Readout.oddClass
#print axioms OrderFour.Readout.halfObstruction

-- Reflection
#print axioms OrderFour.Pure.period
#print axioms OrderFour.Pure.fixed_nonzero
#print axioms OrderFour.Pure.total_zero
#print axioms OrderFour.Pure.tile_zero
#print axioms OrderFour.Pure.vanish

-- Roots
#print axioms OrderFour.Roots.Rules.center
#print axioms OrderFour.Roots.Rules.choose

-- Shears
#print axioms OrderFour.half_phase
#print axioms OrderFour.odd_zero
#print axioms OrderFour.low_map
#print axioms OrderFour.low_sub
#print axioms OrderFour.low_mul
#print axioms OrderFour.separate

-- Spectral
#print axioms OrderFour.Spectral.symm

-- Stops
#print axioms OrderFour.Histories.Readings.leftConsistent
#print axioms OrderFour.Histories.Readings.rightConsistent
#print axioms OrderFour.Histories.Readings.leftSame
#print axioms OrderFour.Histories.Readings.rightSame
#print axioms OrderFour.Histories.Readings.terminal

-- Synchronized
#print axioms OrderFour.same_history
#print axioms OrderFour.Compared.same
#print axioms OrderFour.Marked.synchronize
#print axioms OrderFour.Marked.hits
#print axioms OrderFour.of_markings

-- Targets
#print axioms OrderFour.Histories.Pass.shorten
#print axioms OrderFour.Histories.Support.retreat
#print axioms OrderFour.Histories.Support.compatible
#print axioms OrderFour.Histories.Readings.common
#print axioms OrderFour.Histories.Readings.meet

-- Tiling
#print axioms OrderFour.Tiling.coverage
#print axioms OrderFour.Tiling.collision
#print axioms OrderFour.Tiling.common

-- Uniform
#print axioms OrderFour.Uniform.paired_even
#print axioms OrderFour.Uniform.Stops.sub
#print axioms OrderFour.Uniform.Stops.highEven
#print axioms OrderFour.Uniform.Stops.allLow
#print axioms OrderFour.Uniform.homogeneous

-- Window
#print axioms OrderFour.Line.window
#print axioms OrderFour.Line.slice_iff
#print axioms OrderFour.Line.int_slice
#print axioms OrderFour.Line.shifted_L2
#print axioms OrderFour.Line.periodize_L2
#print axioms OrderFour.Line.unfold_integral
#print axioms OrderFour.Line.periodize_coeff
