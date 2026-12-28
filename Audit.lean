import OrderFour

/- Inspect the transitive axiom dependencies of every public theorem. -/

-- Atoms
#print axioms OrderFour.Atoms.memBucket
#print axioms OrderFour.Atoms.Model.words
#print axioms OrderFour.Atoms.Model.ownWords
#print axioms OrderFour.Atoms.Model.memPart
#print axioms OrderFour.Atoms.Model.atom
#print axioms OrderFour.Atoms.Model.wholeAtom
#print axioms OrderFour.Atoms.Model.stops
#print axioms OrderFour.Atoms.oneType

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

-- Digits
#print axioms OrderFour.Digits.split_letter
#print axioms OrderFour.Digits.hit_ne
#print axioms OrderFour.Digits.noCollision
#print axioms OrderFour.Digits.memZero
#print axioms OrderFour.Digits.size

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

-- Quarter
#print axioms OrderFour.Quarter.integralQuarter
#print axioms OrderFour.Quarter.balance

-- Readout
#print axioms OrderFour.Readout.eraseLow
#print axioms OrderFour.Readout.detect
#print axioms OrderFour.Readout.shear
#print axioms OrderFour.Readout.oddClass
#print axioms OrderFour.Readout.halfObstruction

-- Roots
#print axioms OrderFour.Roots.Rules.center
#print axioms OrderFour.Roots.Rules.choose

-- Stops
#print axioms OrderFour.Histories.Readings.leftConsistent
#print axioms OrderFour.Histories.Readings.rightConsistent
#print axioms OrderFour.Histories.Readings.leftSame
#print axioms OrderFour.Histories.Readings.rightSame
#print axioms OrderFour.Histories.Readings.terminal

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
