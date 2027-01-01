import Ball16
import Contact16
import Boundary16
import Ties15
import Anchor15
import Flow15
import Dual15
import Moments15
import Faces14
import Rows14
import Rigid14
import Threshold14
import Directed14
import Deficits14
import Variation14
import Shape13
import Hull13
import Prefix13
import JointX
import RouteX
import CompleteX
import GainsX
import UniformX
import DiscrepancyX
import PairsX
import LocalEdge
import EdgeSums
import GainMoment
import PathCount
import Signs
import Branches
import Correction
import IntegerTest
import Experiment
import Tails
import IntervalCost
import Combined
import ClassRound
import Cyclic
import Blowup
import Projection
import Gate
import Rows
import Scaling
import Remainders
import Bounds
import Change
import Certificate
import Refinement
import Exceptional
import Compression
import Directions
import Entering
import PoolLaw
import PairLoss
import Rounding
import Analytic
import Uniform
import Approx
import Duo
import Fields
import Attach
import Close
import Bridge
import Alternative
import Routing
import InsertionSecond
import ExcessMiddle
set_option pp.fullNames true
set_option pp.proofs false
#print AstraA.Graph
#print axioms AstraA.Graph
#print AstraA.M
#print axioms AstraA.M
#print AstraA.cut
#print axioms AstraA.cut
#print AstraA.D
#print axioms AstraA.D
#print AstraA.E
#print axioms AstraA.E
#print AstraA.Q
#print axioms AstraA.Q
#print AstraA.Ind
#print axioms AstraA.Ind
#print AstraA.MaxI
#print axioms AstraA.MaxI
#print AstraA.Has
#print axioms AstraA.Has
#print AstraA.Hered
#print axioms AstraA.Hered
#print AstraA.Fail
#print axioms AstraA.Fail
#check @AstraA.cut0
#print axioms AstraA.cut0
#check @AstraA.cutle
#print axioms AstraA.cutle
#check @AstraA.Mmono
#print axioms AstraA.Mmono
#check @AstraA.M0
#print axioms AstraA.M0
#check @AstraA.Madd
#print axioms AstraA.Madd
#check @AstraA.Msub
#print axioms AstraA.Msub
#check @AstraA.Mscale
#print axioms AstraA.Mscale
#check @AstraA.D0
#print axioms AstraA.D0
#check @AstraA.Dle
#print axioms AstraA.Dle
#check @AstraA.Dmono
#print axioms AstraA.Dmono
#check @AstraA.Esymm
#print axioms AstraA.Esymm
#check @AstraA.Eadd
#print axioms AstraA.Eadd
#check @AstraA.Esub
#print axioms AstraA.Esub
#check @AstraA.Escale
#print axioms AstraA.Escale
#check @AstraA.Qadd
#print axioms AstraA.Qadd
#check @AstraA.Qsub
#print axioms AstraA.Qsub
#check @AstraA.Qscale
#print axioms AstraA.Qscale
#check @AstraA.Ebound
#print axioms AstraA.Ebound
#check @AstraA.Qind
#print axioms AstraA.Qind
#check @AstraA.Nind
#print axioms AstraA.Nind
#check @AstraA.degree
#print axioms AstraA.degree
#check @AstraA.scale01
#print axioms AstraA.scale01
#check @AstraA.thin
#print axioms AstraA.thin
#check @AstraA.Has.weaken
#print axioms AstraA.Has.weaken
#check @AstraA.quota
#print axioms AstraA.quota
#check @AstraA.middle
#print axioms AstraA.middle
#check @AstraA.upper
#print axioms AstraA.upper
#check @AstraA.Ind.sub
#print axioms AstraA.Ind.sub
#check @AstraA.Dpair
#print axioms AstraA.Dpair
#check @AstraA.pairSelect
#print axioms AstraA.pairSelect
#check @AstraA.nonempty
#print axioms AstraA.nonempty
#check @AstraA.good
#print axioms AstraA.good
#check @AstraA.extend
#print axioms AstraA.extend
#check @AstraA.greedy
#print axioms AstraA.greedy
#check @AstraA.large
#print axioms AstraA.large
#check @AstraA.razborov
#print axioms AstraA.razborov
#check @AstraA.bounds
#print axioms AstraA.bounds
#print AstraA.Near
#print axioms AstraA.Near
#check @AstraA.disjoint_cost
#print axioms AstraA.disjoint_cost
#check @AstraA.expansion
#print axioms AstraA.expansion
#check @AstraA.mantel
#print axioms AstraA.mantel
#check @AstraA.quota4
#print axioms AstraA.quota4
#check @AstraA.existsMaxI
#print axioms AstraA.existsMaxI
#check @AstraA.cutSum
#print axioms AstraA.cutSum
#check @AstraA.residualHall
#print axioms AstraA.residualHall
#check @AstraA.route
#print axioms AstraA.route
#print AstraA.floorEntry
#print axioms AstraA.floorEntry
#print AstraA.reserve
#print axioms AstraA.reserve
#check @AstraA.symmetricReserve
#print axioms AstraA.symmetricReserve
#check @Slots.uniform_pos
#print axioms Slots.uniform_pos
#check @Slots.alternative
#print axioms Slots.alternative
#check @Slots.game_dual
#print axioms Slots.game_dual
#print Slots.DualFailure
#print axioms Slots.DualFailure
#check @Slots.failure_iff
#print axioms Slots.failure_iff
#check @Slots.exact_obstruction
#print axioms Slots.exact_obstruction
#print Joint.mask
#print axioms Joint.mask
#check @Joint.strip
#print axioms Joint.strip
#check @Joint.twoMask
#print axioms Joint.twoMask
#check @Joint.contradiction
#print axioms Joint.contradiction
#check @Joint.walsh
#print axioms Joint.walsh
#check @Joint.clebsch
#print axioms Joint.clebsch
#check @AuditXIV.smallIndependent
#print axioms AuditXIV.smallIndependent
#check @AuditXIV.betaCap
#print axioms AuditXIV.betaCap
#check @AuditXV.endpointCubic
#print axioms AuditXV.endpointCubic
#check @AuditXV.imbalance
#print axioms AuditXV.imbalance
#check @AuditXV.endpointG3
#print axioms AuditXV.endpointG3
#check @AuditXV.pairBound
#print axioms AuditXV.pairBound
#check @AuditXV.badEdge112
#print axioms AuditXV.badEdge112
#check @AuditXV.sameSide112
#print axioms AuditXV.sameSide112
#check @Joint.unionList
#print axioms Joint.unionList
#check @Joint.retain
#print axioms Joint.retain
#check @Joint.approx
#print axioms Joint.approx
#print AuditXII.corr
#print axioms AuditXII.corr
#check @AuditXII.full48
#print axioms AuditXII.full48
#check @Pressure.sequence
#print axioms Pressure.sequence
#print PivotIX.avg
#print axioms PivotIX.avg
#print PivotIX.proj
#print axioms PivotIX.proj
#print PivotIX.err
#print axioms PivotIX.err
#check @PivotIX.orth
#print axioms PivotIX.orth
#check @PivotIX.quota
#print axioms PivotIX.quota
#check @PivotIX.best
#print axioms PivotIX.best
#check @PivotIX.boxAvg
#print axioms PivotIX.boxAvg
#print PivotIX.bits
#print axioms PivotIX.bits
#print PivotIX.energy
#print axioms PivotIX.energy
#print PivotIX.corr
#print axioms PivotIX.corr
#check @PivotIX.gain
#print axioms PivotIX.gain
#check @PivotIX.refineBound
#print axioms PivotIX.refineBound
#check @PivotIX.independentBits
#print axioms PivotIX.independentBits
#print CenterXI.μ
#print axioms CenterXI.μ
#check @CenterXI.addμ
#print axioms CenterXI.addμ
#check @CenterXI.subμ
#print axioms CenterXI.subμ
#check @CenterXI.swapμ
#print axioms CenterXI.swapμ
#print CenterXI.sample
#print axioms CenterXI.sample
#check @CenterXI.sampleAdd
#print axioms CenterXI.sampleAdd
#check @CenterXI.sample0
#print axioms CenterXI.sample0
#check @CenterXI.sample1
#print axioms CenterXI.sample1
#check @CenterXI.sample2
#print axioms CenterXI.sample2
#check @CenterXI.sample3
#print axioms CenterXI.sample3
#check @CenterXI.nonnegμ
#print axioms CenterXI.nonnegμ
#check @CenterXI.weighted
#print axioms CenterXI.weighted
#print Astra.mass
#print axioms Astra.mass
#print Astra.budget
#print axioms Astra.budget
#print Astra.cuts
#print axioms Astra.cuts
#check @Astra.mass_split
#print axioms Astra.mass_split
#check @Astra.partition_mass
#print axioms Astra.partition_mass
#check @Astra.profileTransport
#print axioms Astra.profileTransport
#print Astra.rect
#print axioms Astra.rect
#check @Astra.transport
#print axioms Astra.transport
#print Astra.edge
#print axioms Astra.edge
#print Astra.piece
#print axioms Astra.piece
#print Astra.del
#print axioms Astra.del
#check @Astra.edge_nonneg
#print axioms Astra.edge_nonneg
#check @Astra.edge_symm
#print axioms Astra.edge_symm
#check @Astra.edge_row
#print axioms Astra.edge_row
#check @Astra.cost_eq
#print axioms Astra.cost_eq
#check @Astra.strict_half
#print axioms Astra.strict_half
#check @Astra.piece_mass
#print axioms Astra.piece_mass
#check @Astra.as_fraction
#print axioms Astra.as_fraction
#check @Astra.proper_half
#print axioms Astra.proper_half
#check @Astra.priceWitness
#print axioms Astra.priceWitness
#check @Astra.deletion_bound
#print axioms Astra.deletion_bound
#check @Astra.rectangle
#print axioms Astra.rectangle
#check @Astra.boundedTransport
#print axioms Astra.boundedTransport
#print Astra.box
#print axioms Astra.box
#print Astra.wt
#print axioms Astra.wt
#print Astra.cost
#print axioms Astra.cost
#print Astra.deleted
#print axioms Astra.deleted
#print Astra.noHalf
#print axioms Astra.noHalf
#check @Astra.rect_swap
#print axioms Astra.rect_swap
#check @Astra.rect_mask
#print axioms Astra.rect_mask
#check @Astra.restore
#print axioms Astra.restore
#check @Astra.fill
#print axioms Astra.fill
#check @Astra.portion
#print axioms Astra.portion
#check @Astra.combine
#print axioms Astra.combine
#print Astra.Price
#print axioms Astra.Price
#check @Astra.fiveCases
#print axioms Astra.fiveCases
#check @Astra.scalarCut
#print axioms Astra.scalarCut
#check @AuditXVI.directedW11
#print axioms AuditXVI.directedW11
#print BlockGate.pull
#print axioms BlockGate.pull
#check @BlockGate.replicateFailure
#print axioms BlockGate.replicateFailure
#print BlockGate.joined
#print axioms BlockGate.joined
#check @BlockGate.rationalBlock
#print axioms BlockGate.rationalBlock
#check @AuditXVI.cornerW1
#print axioms AuditXVI.cornerW1
#check @AuditXVI.reducibleImpossible
#print axioms AuditXVI.reducibleImpossible
#check @AuditXVI.mixedMinor
#print axioms AuditXVI.mixedMinor
#print AuditXVI.diag16
#print axioms AuditXVI.diag16
#check @AuditXVI.sameDiagonal
#print axioms AuditXVI.sameDiagonal
#check @AuditXVI.strictTransfer
#print axioms AuditXVI.strictTransfer
#check @AuditXVI.cornerVariation
#print axioms AuditXVI.cornerVariation
#check @AuditXVI.rightExit
#print axioms AuditXVI.rightExit
#check @AuditXVI.leftExit
#print axioms AuditXVI.leftExit
#check @Pooling.concentrate
#print axioms Pooling.concentrate
#check @Pooling.integrated
#print axioms Pooling.integrated
#check @Pooling.theoremA
#print axioms Pooling.theoremA
#print AuditXIII.den
#print axioms AuditXIII.den
#check @AuditXIII.last81
#print axioms AuditXIII.last81
#check @AuditXIII.lines81
#print axioms AuditXIII.lines81
#check @AuditXII.ends
#print axioms AuditXII.ends
#check @AuditXII.bisect
#print axioms AuditXII.bisect
#print CenterXI.goal
#print axioms CenterXI.goal
#check @CenterXI.low
#print axioms CenterXI.low
#print CenterXI.supply
#print axioms CenterXI.supply
#check @CenterXI.high
#print axioms CenterXI.high
#check @CenterXI.stationary
#print axioms CenterXI.stationary
#print Checkpoint.matrix
#print axioms Checkpoint.matrix
#check @Checkpoint.ms
#print axioms Checkpoint.ms
#check @Checkpoint.md
#print axioms Checkpoint.md
#check @Checkpoint.mn
#print axioms Checkpoint.mn
#check @Checkpoint.eqCost
#print axioms Checkpoint.eqCost
#print Checkpoint.Saturated
#print axioms Checkpoint.Saturated
#print Checkpoint.Proper
#print axioms Checkpoint.Proper
#check @Checkpoint.subweights
#print axioms Checkpoint.subweights
#print Checkpoint.Profiles
#print axioms Checkpoint.Profiles
#print Checkpoint.Expands
#print axioms Checkpoint.Expands
#print Checkpoint.Gate
#print axioms Checkpoint.Gate
#check @Checkpoint.sound
#print axioms Checkpoint.sound
#print Checkpoint.ConjecturedStep
#print axioms Checkpoint.ConjecturedStep
#check @Checkpoint.obstruction
#print axioms Checkpoint.obstruction
#check @Checkpoint.conditional
#print axioms Checkpoint.conditional
#print CenterXI.innerP
#print axioms CenterXI.innerP
#print CenterXI.center
#print axioms CenterXI.center
#print CenterXI.action
#print axioms CenterXI.action
#check @CenterXI.centered
#print axioms CenterXI.centered
#check @CenterXI.degreeCenter
#print axioms CenterXI.degreeCenter
#check @CenterXI.correctionCenter
#print axioms CenterXI.correctionCenter
#check @CenterXI.edgeCenter
#print axioms CenterXI.edgeCenter
#check @CenterXI.varianceEdge
#print axioms CenterXI.varianceEdge
#check @CenterXI.list49
#print axioms CenterXI.list49
#check @Pooling.allLaw
#print axioms Pooling.allLaw
#check @Pooling.weightedRoot
#print axioms Pooling.weightedRoot
#check @Pooling.combine
#print axioms Pooling.combine
#check @Pooling.selector
#print axioms Pooling.selector
#check @Pooling.strictLoss
#print axioms Pooling.strictLoss
#check @Pooling.clebsch
#print axioms Pooling.clebsch
#print AuditXV.charge
#print axioms AuditXV.charge
#check @AuditXV.allocation
#print axioms AuditXV.allocation
#check @AuditXV.threshold114
#print axioms AuditXV.threshold114
#check @AuditXV.ball117a
#print axioms AuditXV.ball117a
#check @AuditXV.two119
#print axioms AuditXV.two119
#print AuditXIII.Q
#print axioms AuditXIII.Q
#print AuditXIII.mass
#print axioms AuditXIII.mass
#print AuditXIII.ok
#print axioms AuditXIII.ok
#print AuditXIII.step
#print axioms AuditXIII.step
#check @AuditXIII.stepMass
#print axioms AuditXIII.stepMass
#check @AuditXIII.stepB
#print axioms AuditXIII.stepB
#check @AuditXIII.stepQ
#print axioms AuditXIII.stepQ
#check @AuditXIII.badd
#print axioms AuditXIII.badd
#check @AuditXIII.qadd
#print axioms AuditXIII.qadd
#check @AuditXIII.bn
#print axioms AuditXIII.bn
#check @AuditXIII.qn
#print axioms AuditXIII.qn
#check @AuditXIII.trials78
#print axioms AuditXIII.trials78
#check @AuditXIII.cheaper79
#print axioms AuditXIII.cheaper79
#check @AuditXIII.third80
#print axioms AuditXIII.third80
#check @PivotIX.classRound
#print axioms PivotIX.classRound
#check @PivotIX.twoEndpoints
#print axioms PivotIX.twoEndpoints
#check @PivotIX.integralQuota
#print axioms PivotIX.integralQuota
#print Hist.keep
#print axioms Hist.keep
#print Hist.cap
#print axioms Hist.cap
#check @Hist.trim
#print axioms Hist.trim
#check @Hist.lost
#print axioms Hist.lost
#check @Hist.clipped
#print axioms Hist.clipped
#check @Hist.capLevels
#print axioms Hist.capLevels
#check @Hist.boundedAlternative
#print axioms Hist.boundedAlternative
#print Hist.Exclusion
#print axioms Hist.Exclusion
#check @Hist.weighted
#print axioms Hist.weighted
#check @Hist.rounded
#print axioms Hist.rounded
#check @Hist.conditional
#print axioms Hist.conditional
#print Pressure.bit
#print axioms Pressure.bit
#print Pressure.coin
#print axioms Pressure.coin
#print Pressure.dice
#print axioms Pressure.dice
#check @Pressure.coins
#print axioms Pressure.coins
#check @Pressure.swap
#print axioms Pressure.swap
#check @Pressure.spread
#print axioms Pressure.spread
#check @Pressure.coinCost
#print axioms Pressure.coinCost
#print Exchange.free
#print axioms Exchange.free
#print Exchange.move
#print axioms Exchange.move
#print Exchange.dist
#print axioms Exchange.dist
#print Exchange.face
#print axioms Exchange.face
#check @Exchange.endpoint
#print axioms Exchange.endpoint
#print Exchange.L
#print axioms Exchange.L
#print Exchange.R
#print axioms Exchange.R
#print Exchange.score
#print axioms Exchange.score
#check @Exchange.bend
#print axioms Exchange.bend
#print Exchange.vertices
#print axioms Exchange.vertices
#check @Exchange.finite_vertices
#print axioms Exchange.finite_vertices
#print Exchange.encode
#print axioms Exchange.encode
#check @Exchange.inside
#print axioms Exchange.inside
#check @Exchange.face_legal
#print axioms Exchange.face_legal
#print Exchange.Mix
#print axioms Exchange.Mix
#check @Exchange.split_all
#print axioms Exchange.split_all
#check @Exchange.reduce_column
#print axioms Exchange.reduce_column
#print Exchange.Column
#print axioms Exchange.Column
#check @Exchange.finite_columns
#print axioms Exchange.finite_columns
#check @Exchange.lift_dual
#print axioms Exchange.lift_dual
#check @PivotIX.pivots
#print axioms PivotIX.pivots
#check @PivotIX.dualGap
#print axioms PivotIX.dualGap
#check @PivotIX.defect
#print axioms PivotIX.defect
#print Slots.trunc
#print axioms Slots.trunc
#print Slots.refill
#print axioms Slots.refill
#check @Slots.feasible
#print axioms Slots.feasible
#check @Slots.fixed
#print axioms Slots.fixed
#check @Slots.continuousQ
#print axioms Slots.continuousQ
#check @Slots.cont
#print axioms Slots.cont
#print Slots.Pt
#print axioms Slots.Pt
#print Slots.Domain
#print axioms Slots.Domain
#check @Slots.attained
#print axioms Slots.attained
#check @Slots.compact
#print axioms Slots.compact
#print Slots.Host
#print axioms Slots.Host
#print Slots.independent
#print axioms Slots.independent
#print Slots.Assigned
#print axioms Slots.Assigned
#check @Slots.closedAssigned
#print axioms Slots.closedAssigned
#print Slots.region
#print axioms Slots.region
#check @Slots.compact_region
#print axioms Slots.compact_region
#print Slots.newSlots
#print axioms Slots.newSlots
#print Slots.marked
#print axioms Slots.marked
#print Slots.objective
#print axioms Slots.objective
#print Slots.normSq
#print axioms Slots.normSq
#print Slots.Best
#print axioms Slots.Best
#check @Slots.best
#print axioms Slots.best
#print Slots.seedAdj
#print axioms Slots.seedAdj
#print Slots.seed
#print axioms Slots.seed
#print Slots.initial
#print axioms Slots.initial
#check @Slots.initial_cost
#print axioms Slots.initial_cost
#check @Slots.initial_mass
#print axioms Slots.initial_mass
#check @Slots.initial_ok
#print axioms Slots.initial_ok
#check @AuditXII.complete
#print axioms AuditXII.complete
#check @AuditXII.margins
#print axioms AuditXII.margins
#check @AuditXII.bestHalf
#print axioms AuditXII.bestHalf
#print AuditXII.credit
#print axioms AuditXII.credit
#print AuditXII.mid
#print axioms AuditXII.mid
#check @AuditXII.full75
#print axioms AuditXII.full75
#check @AuditXII.force76
#print axioms AuditXII.force76
#check @ExactLaw.averageBox
#print axioms ExactLaw.averageBox
#check @ExactLaw.compression
#print axioms ExactLaw.compression
#print ExactLaw.Law
#print axioms ExactLaw.Law
#print ExactLaw.mean
#print axioms ExactLaw.mean
#check @ExactLaw.separate
#print axioms ExactLaw.separate
#check @ExactLaw.slope
#print axioms ExactLaw.slope
#check @ExactLaw.entering
#print axioms ExactLaw.entering
#check @ExactLaw.velocity
#print axioms ExactLaw.velocity
#check @AuditXVI.componentW7
#print axioms AuditXVI.componentW7
#print AuditXVI.profit16
#print axioms AuditXVI.profit16
#check @AuditXVI.signedCut
#print axioms AuditXVI.signedCut
#check @AuditXVI.repairR2
#print axioms AuditXVI.repairR2
#check @AuditXVI.subreserveC3
#print axioms AuditXVI.subreserveC3
#check @AuditXVI.repairReverse
#print axioms AuditXVI.repairReverse
#check @AuditXVI.receiverC3
#print axioms AuditXVI.receiverC3
#check @ExactLaw.diff
#print axioms ExactLaw.diff
#check @ExactLaw.constMean
#print axioms ExactLaw.constMean
#check @ExactLaw.scaled
#print axioms ExactLaw.scaled
#check @ExactLaw.exchangeSum
#print axioms ExactLaw.exchangeSum
#check @ExactLaw.common
#print axioms ExactLaw.common
#check @ExactLaw.contact
#print axioms ExactLaw.contact
#check @ExactLaw.marginal
#print axioms ExactLaw.marginal
#print AuditXIII.ev
#print axioms AuditXIII.ev
#check @AuditXIII.callOrder
#print axioms AuditXIII.callOrder
#print Pressure.blow
#print axioms Pressure.blow
#print Pressure.agg
#print axioms Pressure.agg
#check @Pressure.field
#print axioms Pressure.field
#check @Pressure.cost
#print axioms Pressure.cost
#check @Pressure.law
#print axioms Pressure.law
#check @Exchange.transfer
#print axioms Exchange.transfer
#check @Exchange.cheaper
#print axioms Exchange.cheaper
#check @Exchange.attained
#print axioms Exchange.attained
#print CenterXI.rowOK
#print axioms CenterXI.rowOK
#check @CenterXI.coefficients
#print axioms CenterXI.coefficients
#check @CenterXI.edgeExpansion
#print axioms CenterXI.edgeExpansion
#check @CenterXI.young
#print axioms CenterXI.young
#check @CenterXI.correction
#print axioms CenterXI.correction
#check @CenterXI.clebsch
#print axioms CenterXI.clebsch
#check @AuditXIII.tangent
#print axioms AuditXIII.tangent
#check @AuditXIII.inner82
#print axioms AuditXIII.inner82
#check @AuditXIII.cube82
#print axioms AuditXIII.cube82
#print Pooling.charge
#print axioms Pooling.charge
#print Pooling.slope
#print axioms Pooling.slope
#check @Pooling.cubic
#print axioms Pooling.cubic
#check @Pooling.zeroEdge
#print axioms Pooling.zeroEdge
#check @Pooling.bridge
#print axioms Pooling.bridge
#check @Pooling.upper
#print axioms Pooling.upper
#print ExactLaw.g
#print axioms ExactLaw.g
#print ExactLaw.slopeG
#print axioms ExactLaw.slopeG
#check @ExactLaw.curvature
#print axioms ExactLaw.curvature
#check @ExactLaw.unitDrop
#print axioms ExactLaw.unitDrop
#check @ExactLaw.inverse
#print axioms ExactLaw.inverse
#check @ExactLaw.response
#print axioms ExactLaw.response
#check @ExactLaw.pooling
#print axioms ExactLaw.pooling
#check @Pressure.cutBound
#print axioms Pressure.cutBound
#check @Pressure.pressure
#print axioms Pressure.pressure
#print PivotIX.slice
#print axioms PivotIX.slice
#check @PivotIX.sliceMass
#print axioms PivotIX.sliceMass
#check @PivotIX.cyclic
#print axioms PivotIX.cyclic
#check @PivotIX.sliceBox
#print axioms PivotIX.sliceBox
#print AuditXIV.rate
#print axioms AuditXIV.rate
#check @AuditXIV.balance92
#print axioms AuditXIV.balance92
#check @AuditXIV.selectors92
#print axioms AuditXIV.selectors92
#check @AuditXIV.neighborhood94
#print axioms AuditXIV.neighborhood94
#check @AuditXIV.split92
#print axioms AuditXIV.split92
#check @AuditXII.unitD
#print axioms AuditXII.unitD
#check @AuditXII.rowsX
#print axioms AuditXII.rowsX
#check @AuditXIV.directed110
#print axioms AuditXIV.directed110
#check @AuditXIV.reopen107
#print axioms AuditXIV.reopen107
#check @AuditXIV.partial111
#print axioms AuditXIV.partial111
#check @AuditXIV.ball110
#print axioms AuditXIV.ball110
#check @AuditXIV.ballMantel
#print axioms AuditXIV.ballMantel
#print ExactLaw.score
#print axioms ExactLaw.score
#check @ExactLaw.concat
#print axioms ExactLaw.concat
#print ExactLaw.Allowed
#print axioms ExactLaw.Allowed
#check @ExactLaw.rates
#print axioms ExactLaw.rates
#check @ExactLaw.simultaneous
#print axioms ExactLaw.simultaneous
#check @ExactLaw.stationarity
#print axioms ExactLaw.stationarity
#print AuditXII.zMass
#print axioms AuditXII.zMass
#print AuditXII.discrepancy
#print axioms AuditXII.discrepancy
#check @AuditXII.level70
#print axioms AuditXII.level70
#check @AuditXII.field70
#print axioms AuditXII.field70
#print AuditXV.pairCost
#print axioms AuditXV.pairCost
#check @AuditXV.maxCharge
#print axioms AuditXV.maxCharge
#check @AuditXV.variation115
#print axioms AuditXV.variation115
#check @AuditXV.dual115
#print axioms AuditXV.dual115
#check @Joint.two
#print axioms Joint.two
#print CenterXI.edge
#print axioms CenterXI.edge
#print CenterXI.lap
#print axioms CenterXI.lap
#check @CenterXI.dirichlet
#print axioms CenterXI.dirichlet
#check @CenterXI.ordered
#print axioms CenterXI.ordered
#check @CenterXI.edgeNorm
#print axioms CenterXI.edgeNorm
#check @CenterXI.edgeEnergy
#print axioms CenterXI.edgeEnergy
#check @CenterXI.correctionIdentity
#print axioms CenterXI.correctionIdentity
#check @CenterXI.centeredList
#print axioms CenterXI.centeredList
#print AuditXIV.weight
#print axioms AuditXIV.weight
#check @AuditXIV.edgeDeg
#print axioms AuditXIV.edgeDeg
#check @AuditXIV.charge
#print axioms AuditXIV.charge
#check @AuditXIV.weightedMantel
#print axioms AuditXIV.weightedMantel
#check @AuditXIV.missing97
#print axioms AuditXIV.missing97
#check @AuditXII.ws
#print axioms AuditXII.ws
#check @AuditXII.rowW
#print axioms AuditXII.rowW
#check @AuditXII.sumsX
#print axioms AuditXII.sumsX
#check @AuditXII.normsX
#print axioms AuditXII.normsX
#print Pressure.old
#print axioms Pressure.old
#print Pressure.link
#print axioms Pressure.link
#print Pressure.edited
#print axioms Pressure.edited
#check @Pressure.conflict
#print axioms Pressure.conflict
#check @Pressure.energy
#print axioms Pressure.energy
#print BlockGate.region
#print axioms BlockGate.region
#print BlockGate.pay
#print axioms BlockGate.pay
#check @BlockGate.bary
#print axioms BlockGate.bary
#check @BlockGate.minimax
#print axioms BlockGate.minimax
#check @ExactLaw.split
#print axioms ExactLaw.split
#check @ExactLaw.mixed
#print axioms ExactLaw.mixed
#check @ExactLaw.fixedSelector
#print axioms ExactLaw.fixedSelector
#print Pooling.touch
#print axioms Pooling.touch
#check @Pooling.area
#print axioms Pooling.area
#check @Pooling.compatibility
#print axioms Pooling.compatibility
#check @Pooling.hitFloor
#print axioms Pooling.hitFloor
#check @Excess.quotaRate
#print axioms Excess.quotaRate
#check @Excess.strongerMiddle
#print axioms Excess.strongerMiddle
#print Excess.Lower
#print axioms Excess.Lower
#print Excess.Pieces
#print axioms Excess.Pieces
#check @Excess.failure
#print axioms Excess.failure
#check @Excess.errorPiece
#print axioms Excess.errorPiece
#check @Excess.sumError
#print axioms Excess.sumError
#check @Excess.quotaE
#print axioms Excess.quotaE
#check @Excess.smallE
#print axioms Excess.smallE
#check @Excess.quota5E
#print axioms Excess.quota5E
#check @Excess.priceE
#print axioms Excess.priceE
#check @Excess.expansionE
#print axioms Excess.expansionE
#check @Excess.residualHallE
#print axioms Excess.residualHallE
#check @Excess.symmetricReserveE
#print axioms Excess.symmetricReserveE
#check @Excess.fromH
#print axioms Excess.fromH
#check @Excess.combineE
#print axioms Excess.combineE
#check @Excess.pieceE
#print axioms Excess.pieceE
#check @Excess.witnessE
#print axioms Excess.witnessE
#check @Excess.rectangleE
#print axioms Excess.rectangleE
#check @Excess.boundedTransportE
#print axioms Excess.boundedTransportE
#print Exchange.Vec
#print axioms Exchange.Vec
#print Exchange.dot
#print axioms Exchange.dot
#print Exchange.deg
#print axioms Exchange.deg
#print Exchange.B
#print axioms Exchange.B
#print Exchange.Q
#print axioms Exchange.Q
#print Exchange.Half
#print axioms Exchange.Half
#print Exchange.Box
#print axioms Exchange.Box
#print Exchange.Ind
#print axioms Exchange.Ind
#print Exchange.Legal
#print axioms Exchange.Legal
#print Exchange.OrderedAt
#print axioms Exchange.OrderedAt
#print Exchange.p
#print axioms Exchange.p
#print Exchange.r
#print axioms Exchange.r
#check @Exchange.symm
#print axioms Exchange.symm
#check @Exchange.zero
#print axioms Exchange.zero
#check @Exchange.subadd
#print axioms Exchange.subadd
#check @Exchange.raw
#print axioms Exchange.raw
#check @Exchange.prices
#print axioms Exchange.prices
#check @Exchange.identity
#print axioms Exchange.identity
#check @Exchange.feasible
#print axioms Exchange.feasible
#print Exchange.Fits
#print axioms Exchange.Fits
#check @Exchange.budget
#print axioms Exchange.budget
#print Exchange.Pack
#print axioms Exchange.Pack
#print Exchange.gain
#print axioms Exchange.gain
#check @Exchange.dual
#print axioms Exchange.dual
#check @Exchange.total
#print axioms Exchange.total
#check @Exchange.packing
#print axioms Exchange.packing
#print Exchange.spike
#print axioms Exchange.spike
#check @Exchange.spike_ind
#print axioms Exchange.spike_ind
#check @Exchange.spike_box
#print axioms Exchange.spike_box
#check @Exchange.order
#print axioms Exchange.order
#check @Exchange.optimum_bound
#print axioms Exchange.optimum_bound
#check @Exchange.gate_min
#print axioms Exchange.gate_min
#check @Exchange.gate_four
#print axioms Exchange.gate_four
#print MomentX.iid
#print axioms MomentX.iid
#check @MomentX.prefixSum
#print axioms MomentX.prefixSum
#check @MomentX.counts
#print axioms MomentX.counts
#check @MomentX.centered
#print axioms MomentX.centered
#check @MomentX.quotaUnique
#print axioms MomentX.quotaUnique
#print AuditXV.psi
#print axioms AuditXV.psi
#check @AuditXV.drop
#print axioms AuditXV.drop
#check @AuditXV.lower
#print axioms AuditXV.lower
#check @AuditXV.greedy15
#print axioms AuditXV.greedy15
#check @AuditXV.terminal
#print axioms AuditXV.terminal
#check @AuditXV.maxPos
#print axioms AuditXV.maxPos
#check @AuditXV.psiFormula
#print axioms AuditXV.psiFormula
#check @AuditXV.extensionD1
#print axioms AuditXV.extensionD1
#check @AuditXV.cap15
#print axioms AuditXV.cap15
#check @AuditXIII.fillGroup
#print axioms AuditXIII.fillGroup
#check @AuditXIII.avoid
#print axioms AuditXIII.avoid
#check @AuditXIII.face84
#print axioms AuditXIII.face84
#check @AuditXIII.outside85
#print axioms AuditXIII.outside85
#check @AuditXIV.bilBound
#print axioms AuditXIV.bilBound
#check @AuditXIV.degreeCap
#print axioms AuditXIV.degreeCap
#check @AuditXIV.exterior100
#print axioms AuditXIV.exterior100
#print AuditXIII.unit
#print axioms AuditXIII.unit
#check @AuditXIII.Tunit
#print axioms AuditXIII.Tunit
#check @AuditXIII.Tadd
#print axioms AuditXIII.Tadd
#check @AuditXIII.Tstep
#print axioms AuditXIII.Tstep
#check @AuditXIII.Tn
#print axioms AuditXIII.Tn
#check @AuditXIII.zeroT
#print axioms AuditXIII.zeroT
#check @AuditXIII.emptyEdge
#print axioms AuditXIII.emptyEdge
#check @AuditXIII.donor
#print axioms AuditXIII.donor
#check @AuditXIII.flat
#print axioms AuditXIII.flat
#check @AuditXIV.variance95
#print axioms AuditXIV.variance95
#check @AuditXIV.split95
#print axioms AuditXIV.split95
#check @AuditXIV.faces96
#print axioms AuditXIV.faces96
#check @Joint.pick
#print axioms Joint.pick
#print Joint.both
#print axioms Joint.both
#check @Joint.jointGain
#print axioms Joint.jointGain
#print Joint.total
#print axioms Joint.total
#check @Joint.first
#print axioms Joint.first
#print Joint.Family
#print axioms Joint.Family
#check @Joint.one
#print axioms Joint.one
#check @Pressure.identities
#print axioms Pressure.identities
#check @Pressure.expectedGap
#print axioms Pressure.expectedGap
#check @Pressure.signed
#print axioms Pressure.signed
#check @Pressure.supplement
#print axioms Pressure.supplement
#print Exchange.colType
#print axioms Exchange.colType
#print Exchange.ca
#print axioms Exchange.ca
#print Exchange.cb
#print axioms Exchange.cb
#print Exchange.val
#print axioms Exchange.val
#check @Exchange.combine_val
#print axioms Exchange.combine_val
#check @Exchange.decompose
#print axioms Exchange.decompose
#check @Exchange.finite_reduction
#print axioms Exchange.finite_reduction
#check @AuditXV.slackFlow
#print axioms AuditXV.slackFlow
#check @AuditXV.onSet
#print axioms AuditXV.onSet
#check @AuditXV.orientedFlow
#print axioms AuditXV.orientedFlow
#print BlockGate.mark
#print axioms BlockGate.mark
#print BlockGate.price
#print axioms BlockGate.price
#print BlockGate.loadRow
#print axioms BlockGate.loadRow
#check @BlockGate.massMark
#print axioms BlockGate.massMark
#check @BlockGate.vertexCost
#print axioms BlockGate.vertexCost
#check @BlockGate.affineCost
#print axioms BlockGate.affineCost
#check @BlockGate.shape
#print axioms BlockGate.shape
#print BlockGate.quota
#print axioms BlockGate.quota
#print BlockGate.allowed
#print axioms BlockGate.allowed
#check @BlockGate.unrestricted
#print axioms BlockGate.unrestricted
#check @CenterXI.trial52
#print axioms CenterXI.trial52
#check @CenterXI.gain52
#print axioms CenterXI.gain52
#check @CenterXI.obstruction57
#print axioms CenterXI.obstruction57
#check @AuditXII.existsR
#print axioms AuditXII.existsR
#check @AuditXII.gain71
#print axioms AuditXII.gain71
#check @AuditXII.gain72
#print axioms AuditXII.gain72
#check @AuditXII.net72
#print axioms AuditXII.net72
#check @AuditXII.gain73
#print axioms AuditXII.gain73
#print BlockGate.poly
#print axioms BlockGate.poly
#check @BlockGate.linearPoly
#print axioms BlockGate.linearPoly
#print BlockGate.Test
#print axioms BlockGate.Test
#print BlockGate.score
#print axioms BlockGate.score
#check @BlockGate.gate
#print axioms BlockGate.gate
#check @BlockGate.strictWitness
#print axioms BlockGate.strictWitness
#check @BlockGate.endWitness
#print axioms BlockGate.endWitness
#check @PivotIX.greedy
#print axioms PivotIX.greedy
#print PivotIX.missed
#print axioms PivotIX.missed
#check @PivotIX.cover
#print axioms PivotIX.cover
#check @PivotIX.edgesBound
#print axioms PivotIX.edgesBound
#print Hist.mesh
#print axioms Hist.mesh
#print Hist.level
#print axioms Hist.level
#check @Hist.increasing
#print axioms Hist.increasing
#check @Hist.staircase
#print axioms Hist.staircase
#print Hist.tailMass
#print axioms Hist.tailMass
#check @Hist.bottom
#print axioms Hist.bottom
#check @Hist.bill
#print axioms Hist.bill
#print Hist.Pool
#print axioms Hist.Pool
#print Hist.Covers
#print axioms Hist.Covers
#print Hist.Strict
#print axioms Hist.Strict
#check @Hist.weak
#print axioms Hist.weak
#check @Hist.sound
#print axioms Hist.sound
#print Joint.edge
#print axioms Joint.edge
#check @Joint.energy
#print axioms Joint.energy
#check @Joint.actual
#print axioms Joint.actual
#print Joint.prune
#print axioms Joint.prune
#check @Joint.loss
#print axioms Joint.loss
#check @Joint.host
#print axioms Joint.host
#print AuditXIII.box
#print axioms AuditXIII.box
#print AuditXIII.supports
#print axioms AuditXIII.supports
#check @AuditXIII.separate
#print axioms AuditXIII.separate
#check @AuditXIII.hull83
#print axioms AuditXIII.hull83
#check @AuditXIII.law83
#print axioms AuditXIII.law83
#check @AuditXIII.external
#print axioms AuditXIII.external
#check @AuditXIII.regularFace
#print axioms AuditXIII.regularFace
#print Insertion.Optimal
#print axioms Insertion.Optimal
#check @Insertion.subweight
#print axioms Insertion.subweight
#check @Insertion.strict_subweight
#print axioms Insertion.strict_subweight
#print Insertion.Indep
#print axioms Insertion.Indep
#print Insertion.Assigned
#print axioms Insertion.Assigned
#print Insertion.avg
#print axioms Insertion.avg
#print Insertion.κ
#print axioms Insertion.κ
#check @Insertion.identity
#print axioms Insertion.identity
#check @Insertion.slot_assignment
#print axioms Insertion.slot_assignment
#check @Insertion.insertion
#print axioms Insertion.insertion
#check @Insertion.minimax
#print axioms Insertion.minimax
#print Insertion.nbr
#print axioms Insertion.nbr
#print Insertion.meet
#print axioms Insertion.meet
#print Insertion.enlarged
#print axioms Insertion.enlarged
#check @Insertion.degreeSum
#print axioms Insertion.degreeSum
#check @Insertion.overlap
#print axioms Insertion.overlap
#print Insertion.form
#print axioms Insertion.form
#check @Insertion.pattern
#print axioms Insertion.pattern
#check @Insertion.affine
#print axioms Insertion.affine
#check @Insertion.form_free
#print axioms Insertion.form_free
#check @Insertion.cost_line
#print axioms Insertion.cost_line
#check @Insertion.lim_line
#print axioms Insertion.lim_line
#check @Insertion.active
#print axioms Insertion.active
#print Insertion.Corner
#print axioms Insertion.Corner
#print Insertion.instCornerFinite
#print axioms Insertion.instCornerFinite
#print Insertion.instCornerFintype
#print axioms Insertion.instCornerFintype
#print Insertion.valid
#print axioms Insertion.valid
#print Insertion.price
#print axioms Insertion.price
#print Insertion.adjP
#print axioms Insertion.adjP
#check @Insertion.lower_linear
#print axioms Insertion.lower_linear
#check @Insertion.weighted_price
#print axioms Insertion.weighted_price
#check @Insertion.adjust
#print axioms Insertion.adjust
#check @Insertion.directional
#print axioms Insertion.directional
#check @Insertion.common
#print axioms Insertion.common
#check @Insertion.strictActive
#print axioms Insertion.strictActive
#print Insertion.full
#print axioms Insertion.full
#check @Insertion.shift
#print axioms Insertion.shift
#check @Insertion.slope_eq
#print axioms Insertion.slope_eq
#check @Insertion.curvature
#print axioms Insertion.curvature
#print Insertion.compatible
#print axioms Insertion.compatible
#check @Insertion.nonnegative
#print axioms Insertion.nonnegative
#check @Insertion.bigger
#print axioms Insertion.bigger
#check @Insertion.tie
#print axioms Insertion.tie
#check @Insertion.separation
#print axioms Insertion.separation
#print MomentX.uniform
#print axioms MomentX.uniform
#check @MomentX.probability
#print axioms MomentX.probability
#print MomentX.Sharp
#print axioms MomentX.Sharp
#print MomentX.IntegerClaim
#print axioms MomentX.IntegerClaim
#check @MomentX.binary
#print axioms MomentX.binary
#check @MomentX.necessary
#print axioms MomentX.necessary
#check @MomentX.sufficient
#print axioms MomentX.sufficient
#check @MomentX.equivalence
#print axioms MomentX.equivalence
#check @PivotIX.locate
#print axioms PivotIX.locate
#check @PivotIX.intervalEnergy
#print axioms PivotIX.intervalEnergy
#print CenterXI.δ
#print axioms CenterXI.δ
#print CenterXI.c
#print axioms CenterXI.c
#print CenterXI.b
#print axioms CenterXI.b
#print CenterXI.norm
#print axioms CenterXI.norm
#check @CenterXI.inverse
#print axioms CenterXI.inverse
#check @CenterXI.inverseExpansion
#print axioms CenterXI.inverseExpansion
#check @CenterXI.scales
#print axioms CenterXI.scales
#print AuditXIII.blend
#print axioms AuditXIII.blend
#check @AuditXIII.lin
#print axioms AuditXIII.lin
#check @AuditXIII.bil
#print axioms AuditXIII.bil
#check @AuditXIII.joint91
#print axioms AuditXIII.joint91
#check @AuditXIII.diffQ
#print axioms AuditXIII.diffQ
#check @AuditXIII.mixture
#print axioms AuditXIII.mixture
#check @AuditXIII.move86
#print axioms AuditXIII.move86
#check @AuditXIII.joint90
#print axioms AuditXIII.joint90
#check @AuditXII.bracketLaw
#print axioms AuditXII.bracketLaw
#print AuditXII.disc
#print axioms AuditXII.disc
#check @AuditXII.joint70
#print axioms AuditXII.joint70
#print AuditXII.wt
#print axioms AuditXII.wt
#print AuditXII.num
#print axioms AuditXII.num
#check @AuditXII.lapCalc
#print axioms AuditXII.lapCalc
#check @AuditXII.actionSub
#print axioms AuditXII.actionSub
#check @AuditXII.assemble50
#print axioms AuditXII.assemble50
#check @AuditXII.psdX
#print axioms AuditXII.psdX
#check @Pressure.rangeLow
#print axioms Pressure.rangeLow
#check @Pressure.minimix
#print axioms Pressure.minimix
#check @Pressure.indicator
#print axioms Pressure.indicator
#check @AuditXII.cdf
#print axioms AuditXII.cdf
#print AuditXII.pick
#print axioms AuditXII.pick
#print AuditXII.joint
#print axioms AuditXII.joint
#check @AuditXII.layers
#print axioms AuditXII.layers
#print AuditXII.push
#print axioms AuditXII.push
#print AuditXII.up
#print axioms AuditXII.up
#check @AuditXII.dotPush
#print axioms AuditXII.dotPush
#check @AuditXII.pushMass
#print axioms AuditXII.pushMass
#check @AuditXII.pushB
#print axioms AuditXII.pushB
#check @AuditXII.project
#print axioms AuditXII.project
#print AuditXII.cap
#print axioms AuditXII.cap
#check @AuditXII.splitX
#print axioms AuditXII.splitX
#check @AuditXII.lift67
#print axioms AuditXII.lift67
#print AuditXIII.links
#print axioms AuditXIII.links
#check @AuditXIII.expansion88
#print axioms AuditXIII.expansion88
#check @AuditXIII.cut88
#print axioms AuditXIII.cut88
#print AuditXIII.blocks
#print axioms AuditXIII.blocks
#check @AuditXIII.legal87
#print axioms AuditXIII.legal87
#check @AuditXIII.moment88
#print axioms AuditXIII.moment88
#print CenterXI.diff
#print axioms CenterXI.diff
#check @CenterXI.edgeVar
#print axioms CenterXI.edgeVar
#check @CenterXI.diagonal
#print axioms CenterXI.diagonal
#check @CenterXI.localEnergy
#print axioms CenterXI.localEnergy
#print Pressure.price
#print axioms Pressure.price
#print Pressure.gap
#print axioms Pressure.gap
#check @Pressure.linear
#print axioms Pressure.linear
#check @Pressure.eighth
#print axioms Pressure.eighth
#check @Pressure.descent
#print axioms Pressure.descent
#print Joint.corr
#print axioms Joint.corr
#print Joint.row
#print axioms Joint.row
#print Joint.short
#print axioms Joint.short
#print Joint.degree
#print axioms Joint.degree
#print Joint.hinge
#print axioms Joint.hinge
#print Joint.slack
#print axioms Joint.slack
#print Joint.gap
#print axioms Joint.gap
#print Joint.mark
#print axioms Joint.mark
#check @Joint.signedRow
#print axioms Joint.signedRow
#check @Joint.identity
#print axioms Joint.identity
#check @Joint.correlated
#print axioms Joint.correlated
#print Joint.Pool
#print axioms Joint.Pool
#print Joint.Covers
#print axioms Joint.Covers
#print Joint.Strict
#print axioms Joint.Strict
#check @Joint.weak
#print axioms Joint.weak
#print Joint.Saves
#print axioms Joint.Saves
#check @Joint.exclude
#print axioms Joint.exclude
#print Joint.radius
#print axioms Joint.radius
#print Joint.linearGap
#print axioms Joint.linearGap
#check @Joint.cost
#print axioms Joint.cost
#check @Joint.chargeBound
#print axioms Joint.chargeBound
#print CenterXI.flag0
#print axioms CenterXI.flag0
#print CenterXI.flag1
#print axioms CenterXI.flag1
#print CenterXI.flag2
#print axioms CenterXI.flag2
#print CenterXI.flag3
#print axioms CenterXI.flag3
#print CenterXI.flag4
#print axioms CenterXI.flag4
#print CenterXI.flag5
#print axioms CenterXI.flag5
#print CenterXI.flag6
#print axioms CenterXI.flag6
#print CenterXI.flag7
#print axioms CenterXI.flag7
#print CenterXI.flag8
#print axioms CenterXI.flag8
#print CenterXI.flag9
#print axioms CenterXI.flag9
#print CenterXI.residual
#print axioms CenterXI.residual
#print CenterXI.Mask
#print axioms CenterXI.Mask
#print CenterXI.addM
#print axioms CenterXI.addM
#print CenterXI.flip0
#print axioms CenterXI.flip0
#print CenterXI.flip1
#print axioms CenterXI.flip1
#print CenterXI.flip2
#print axioms CenterXI.flip2
#print CenterXI.flip3
#print axioms CenterXI.flip3
#print CenterXI.symOp2
#print axioms CenterXI.symOp2
#print CenterXI.symOp3
#print axioms CenterXI.symOp3
#print CenterXI.symOp4
#print axioms CenterXI.symOp4
#print CenterXI.symOp5
#print axioms CenterXI.symOp5
#print CenterXI.sym5
#print axioms CenterXI.sym5
#print CenterXI.triangle
#print axioms CenterXI.triangle
#print CenterXI.safe
#print axioms CenterXI.safe
#check @CenterXI.maskCheck
#print axioms CenterXI.maskCheck
#print Joint.score
#print axioms Joint.score
#print Joint.joint
#print axioms Joint.joint
#print Joint.positive
#print axioms Joint.positive
#check @Joint.average
#print axioms Joint.average
#check @Joint.game
#print axioms Joint.game
#print Pressure.Good
#print axioms Pressure.Good
#print Pressure.err
#print axioms Pressure.err
#check @Pressure.avAdd
#print axioms Pressure.avAdd
#check @Pressure.avSub
#print axioms Pressure.avSub
#check @Pressure.avMul
#print axioms Pressure.avMul
#check @Pressure.avDiv
#print axioms Pressure.avDiv
#check @Pressure.setTest
#print axioms Pressure.setTest
#check @Pressure.nbr
#print axioms Pressure.nbr
#check @Pressure.means
#print axioms Pressure.means
#print Pressure.Low
#print axioms Pressure.Low
#check @Pressure.monoCut
#print axioms Pressure.monoCut
#check @Pressure.quantile
#print axioms Pressure.quantile
#check @Pressure.above
#print axioms Pressure.above
#check @Pressure.takePart
#print axioms Pressure.takePart
#print ExactLaw.energy
#print axioms ExactLaw.energy
#print ExactLaw.lift
#print axioms ExactLaw.lift
#check @ExactLaw.quota
#print axioms ExactLaw.quota
#check @ExactLaw.project
#print axioms ExactLaw.project
#check @ExactLaw.supports
#print axioms ExactLaw.supports
#check @ExactLaw.compatible
#print axioms ExactLaw.compatible
#check @ExactLaw.sharp
#print axioms ExactLaw.sharp
#check @Hist.separate
#print axioms Hist.separate
#print AuditXII.mix
#print axioms AuditXII.mix
#check @AuditXII.mixB
#print axioms AuditXII.mixB
#check @AuditXII.mixSq
#print axioms AuditXII.mixSq
#check @AuditXII.mixValue
#print axioms AuditXII.mixValue
#check @AuditXII.shift
#print axioms AuditXII.shift
#check @AuditXII.rootMix
#print axioms AuditXII.rootMix
#print MomentX.moment
#print axioms MomentX.moment
#check @MomentX.sandwich
#print axioms MomentX.sandwich
#check @AuditXV.joint116
#print axioms AuditXV.joint116
#check @AuditXV.sixPower
#print axioms AuditXV.sixPower
#check @AuditXV.edgeLoss
#print axioms AuditXV.edgeLoss
#check @AuditXV.factor52
#print axioms AuditXV.factor52
#check @AuditXV.combine125
#print axioms AuditXV.combine125
#check @AuditXV.petersen
#print axioms AuditXV.petersen
#print Pooling.avg
#print axioms Pooling.avg
#check @Pooling.holder
#print axioms Pooling.holder
#check @Pooling.floorBound
#print axioms Pooling.floorBound
#check @Pooling.cutoff
#print axioms Pooling.cutoff
#check @Pooling.exceptional
#print axioms Pooling.exceptional
#check @Pooling.robust
#print axioms Pooling.robust
#print PackingGap.Corner
#print axioms PackingGap.Corner
#print PackingGap.Upper
#print axioms PackingGap.Upper
#print PackingGap.Independent
#print axioms PackingGap.Independent
#print PackingGap.price
#print axioms PackingGap.price
#print PackingGap.hinge
#print axioms PackingGap.hinge
#print PackingGap.bracket
#print axioms PackingGap.bracket
#print PackingGap.Prob
#print axioms PackingGap.Prob
#print PackingGap.guarantees
#print axioms PackingGap.guarantees
#print PackingGap.d
#print axioms PackingGap.d
#check @PackingGap.zero_guaranteed
#print axioms PackingGap.zero_guaranteed
#check @PackingGap.upper_law
#print axioms PackingGap.upper_law
#print PackingGap.Insertion
#print axioms PackingGap.Insertion
#check @PackingGap.game_estimate
#print axioms PackingGap.game_estimate
#print PackingGap.Base
#print axioms PackingGap.Base
#print PackingGap.Meets
#print axioms PackingGap.Meets
#check @PackingGap.cost_bound
#print axioms PackingGap.cost_bound
#print PackingGap.R
#print axioms PackingGap.R
#print PackingGap.Vanishes
#print axioms PackingGap.Vanishes
#check @PackingGap.linear_vanishes
#print axioms PackingGap.linear_vanishes
#print PackingGap.Sequence
#print axioms PackingGap.Sequence
#check @PackingGap.limit_bound
#print axioms PackingGap.limit_bound
#print PackingGap.Reduction
#print axioms PackingGap.Reduction
#check @PackingGap.conditional
#print axioms PackingGap.conditional
#check @PackingGap.linear
#print axioms PackingGap.linear
#check @PackingGap.upper_exists
#print axioms PackingGap.upper_exists
#check @PackingGap.game_bounded
#print axioms PackingGap.game_bounded
#check @PackingGap.finite_half
#print axioms PackingGap.finite_half
#print PackingGap.edges
#print axioms PackingGap.edges
#check @PackingGap.edge_identity
#print axioms PackingGap.edge_identity
#check @PackingGap.finite_conjecture
#print axioms PackingGap.finite_conjecture
#check @PackingGap.upper_valid
#print axioms PackingGap.upper_valid
#check @PackingGap.price_formula
#print axioms PackingGap.price_formula
#print Joint.bill
#print axioms Joint.bill
#check @Joint.expected
#print axioms Joint.expected
#check @Joint.roundingCost
#print axioms Joint.roundingCost
#print AuditXII.half
#print axioms AuditXII.half
#print AuditXII.debt
#print axioms AuditXII.debt
#print AuditXII.raw
#print axioms AuditXII.raw
#check @AuditXII.rawX
#print axioms AuditXII.rawX
#check @AuditXII.pairX
#print axioms AuditXII.pairX
#check @AuditXII.repairX
#print axioms AuditXII.repairX
#print CenterXI.bit
#print axioms CenterXI.bit
#print CenterXI.walk2
#print axioms CenterXI.walk2
#print CenterXI.walk3
#print axioms CenterXI.walk3
#print CenterXI.cycle4
#print axioms CenterXI.cycle4
#check @CenterXI.baseReal
#print axioms CenterXI.baseReal
#check @CenterXI.factorμ
#print axioms CenterXI.factorμ
#check @CenterXI.constantμ
#print axioms CenterXI.constantμ
#check @CenterXI.path47
#print axioms CenterXI.path47
#check @AuditXII.slackX
#print axioms AuditXII.slackX
#check @PivotIX.halfChange
#print axioms PivotIX.halfChange
#check @PivotIX.edgeCharge
#print axioms PivotIX.edgeCharge
#check @PivotIX.linearCost
#print axioms PivotIX.linearCost
#check @PivotIX.surcharge
#print axioms PivotIX.surcharge
#check @PivotIX.budget
#print axioms PivotIX.budget
#print AuditXVI.restrict16
#print axioms AuditXVI.restrict16
#check @AuditXVI.denseCore
#print axioms AuditXVI.denseCore
#print AuditXVI.hood16
#print axioms AuditXVI.hood16
#check @AuditXVI.moment16
#print axioms AuditXVI.moment16
#check @AuditXVI.goodPivot
#print axioms AuditXVI.goodPivot
#check @ExactLaw.variance
#print axioms ExactLaw.variance
#check @ExactLaw.targetLaw
#print axioms ExactLaw.targetLaw
#check @ExactLaw.poolBound
#print axioms ExactLaw.poolBound
#check @ExactLaw.varianceEnd
#print axioms ExactLaw.varianceEnd
#check @ExactLaw.residual
#print axioms ExactLaw.residual
#print BlockGate.PrefixOK
#print axioms BlockGate.PrefixOK
#print BlockGate.dual
#print axioms BlockGate.dual
#print BlockGate.feasible
#print axioms BlockGate.feasible
#check @BlockGate.quantile
#print axioms BlockGate.quantile
#check @BlockGate.support
#print axioms BlockGate.support
#check @BlockGate.fill
#print axioms BlockGate.fill
#check @AuditXIII.second87
#print axioms AuditXIII.second87
#check @AuditXIII.prefix87
#print axioms AuditXIII.prefix87
#print MomentX.Law
#print axioms MomentX.Law
#print MomentX.total
#print axioms MomentX.total
#check @MomentX.upper
#print axioms MomentX.upper
#check @MomentX.dominate
#print axioms MomentX.dominate
#check @MomentX.telescope
#print axioms MomentX.telescope
#check @MomentX.tangent
#print axioms MomentX.tangent
#check @AuditXIV.donorCap
#print axioms AuditXIV.donorCap
#check @AuditXIV.pressureScalar
#print axioms AuditXIV.pressureScalar
#check @AuditXIV.restorationP5
#print axioms AuditXIV.restorationP5
#check @AuditXV.scalar113
#print axioms AuditXV.scalar113
#check @AuditXV.en
#print axioms AuditXV.en
#check @AuditXV.qnon
#print axioms AuditXV.qnon
#check @AuditXV.touched
#print axioms AuditXV.touched
#check @AuditXV.pressure113
#print axioms AuditXV.pressure113
#print AuditXII.trial
#print axioms AuditXII.trial
#check @AuditXII.low12
#print axioms AuditXII.low12
#check @AuditXII.high12
#print axioms AuditXII.high12
#print Hist.rad
#print axioms Hist.rad
#check @Hist.ordered
#print axioms Hist.ordered
#check @Hist.bounds
#print axioms Hist.bounds
#check @Hist.charge
#print axioms Hist.charge
#check @Hist.supply
#print axioms Hist.supply
#check @Hist.payment
#print axioms Hist.payment
#print Pressure.test
#print axioms Pressure.test
#check @Pressure.flip
#print axioms Pressure.flip
#check @Pressure.extend
#print axioms Pressure.extend
#print MomentX.clip
#print axioms MomentX.clip
#print MomentX.half
#print axioms MomentX.half
#check @MomentX.clipBox
#print axioms MomentX.clipBox
#check @MomentX.bias
#print axioms MomentX.bias
#check @MomentX.vi
#print axioms MomentX.vi
#print MomentX.term
#print axioms MomentX.term
#print MomentX.val
#print axioms MomentX.val
#check @MomentX.change
#print axioms MomentX.change
#check @MomentX.optimal
#print axioms MomentX.optimal
#check @MomentX.start
#print axioms MomentX.start
#check @MomentX.uniqueMass
#print axioms MomentX.uniqueMass
#print BlockGate.countVia
#print axioms BlockGate.countVia
#check @BlockGate.pushSum
#print axioms BlockGate.pushSum
#check @BlockGate.pushMass
#print axioms BlockGate.pushMass
#check @BlockGate.pushBox
#print axioms BlockGate.pushBox
#check @BlockGate.pushEnergy
#print axioms BlockGate.pushEnergy
#check @BlockGate.dilation
#print axioms BlockGate.dilation
#print BlockGate.extend
#print axioms BlockGate.extend
#check @BlockGate.extendCost
#print axioms BlockGate.extendCost
#print Joint.deficit
#print axioms Joint.deficit
#check @Joint.balance
#print axioms Joint.balance
#check @Joint.condition
#print axioms Joint.condition
#print Joint.keep
#print axioms Joint.keep
#print Joint.deleted
#print axioms Joint.deleted
#check @Joint.common
#print axioms Joint.common
#print CenterXI.T
#print axioms CenterXI.T
#print CenterXI.B
#print axioms CenterXI.B
#print CenterXI.H
#print axioms CenterXI.H
#print CenterXI.legal
#print axioms CenterXI.legal
#print CenterXI.price
#print axioms CenterXI.price
#print CenterXI.gap
#print axioms CenterXI.gap
#check @CenterXI.symmetry
#print axioms CenterXI.symmetry
#check @CenterXI.plus
#print axioms CenterXI.plus
#check @CenterXI.stat
#print axioms CenterXI.stat
#check @CenterXI.expand
#print axioms CenterXI.expand
#check @AstraA.edge_bound
#print axioms AstraA.edge_bound
#check @AstraA.negQ
#print axioms AstraA.negQ
#check @AstraA.forced_cost
#print axioms AstraA.forced_cost
#check @AstraA.small
#print axioms AstraA.small
#check @AstraA.raiseQuota
#print axioms AstraA.raiseQuota
#check @AstraA.quota5
#print axioms AstraA.quota5
#check @Slots.sequence
#print axioms Slots.sequence
#check @Slots.reduction
#print axioms Slots.reduction
#check @Slots.conditional
#print axioms Slots.conditional
#print Pooling.aggregate
#print axioms Pooling.aggregate
#check @Pooling.refineBox
#print axioms Pooling.refineBox
#check @Pooling.refineEnergy
#print axioms Pooling.refineEnergy
#check @Pooling.orthogonal
#print axioms Pooling.orthogonal
#check @Pooling.restore
#print axioms Pooling.restore
#check @Pooling.chargeSum
#print axioms Pooling.chargeSum
#print Pooling.loss
#print axioms Pooling.loss
#check @Pooling.identity
#print axioms Pooling.identity
#check @Pooling.lower
#print axioms Pooling.lower
#check @Pressure.shift
#print axioms Pressure.shift
#check @Pressure.repair
#print axioms Pressure.repair
#check @AuditXVI.hoodFacts
#print axioms AuditXVI.hoodFacts
#check @AuditXVI.reserveDirection
#print axioms AuditXVI.reserveDirection
#check @AuditXVI.scaledReserve
#print axioms AuditXVI.scaledReserve
#check @AuditXVI.scalePositive
#print axioms AuditXVI.scalePositive
#check @AuditXVI.reserveExcess
#print axioms AuditXVI.reserveExcess
#check @AuditXVI.twoSelectors
#print axioms AuditXVI.twoSelectors
#print AuditXII.diag
#print axioms AuditXII.diag
#print AuditXII.excess
#print axioms AuditXII.excess
#print AuditXII.slope
#print axioms AuditXII.slope
#print AuditXII.value
#print axioms AuditXII.value
#print AuditXII.box
#print axioms AuditXII.box
#check @AuditXII.cellX
#print axioms AuditXII.cellX
#check @AuditXII.smallX
#print axioms AuditXII.smallX
#check @Joint.mono
#print axioms Joint.mono
#check @Joint.massBound
#print axioms Joint.massBound
#print Joint.Sub
#print axioms Joint.Sub
#check @Joint.legal
#print axioms Joint.legal
#check @Joint.tails
#print axioms Joint.tails
#check @Joint.orient
#print axioms Joint.orient
#check @AuditXIII.reach
#print axioms AuditXIII.reach
#check @AuditXIII.uniformB
#print axioms AuditXIII.uniformB
#check @AuditXIII.saturate
#print axioms AuditXIII.saturate
#check @AuditXIII.rigid84
#print axioms AuditXIII.rigid84
#check @AuditXIV.forced
#print axioms AuditXIV.forced
#check @AuditXIV.incidenceA
#print axioms AuditXIV.incidenceA
#check @AuditXIV.largeDegree
#print axioms AuditXIV.largeDegree
#check @AuditXIV.uniformRows
#print axioms AuditXIV.uniformRows
#check @AuditXIV.mixTriple
#print axioms AuditXIV.mixTriple
#check @AuditXIV.mixedRange
#print axioms AuditXIV.mixedRange
#check @AuditXIV.noInducedMatching
#print axioms AuditXIV.noInducedMatching
#check @Joint.roundLaw
#print axioms Joint.roundLaw
#check @Joint.integral
#print axioms Joint.integral
#check @AuditXII.partitionX
#print axioms AuditXII.partitionX
#check @AuditXII.dispatch
#print axioms AuditXII.dispatch
#check @AuditXII.route75
#print axioms AuditXII.route75
#check @Slots.routeCap
#print axioms Slots.routeCap
#print Slots.addDummy
#print axioms Slots.addDummy
#check @Slots.dummy
#print axioms Slots.dummy
#check @Slots.shared
#print axioms Slots.shared
#print BlockGate.stable
#print axioms BlockGate.stable
#print BlockGate.row
#print axioms BlockGate.row
#check @BlockGate.structureRows
#print axioms BlockGate.structureRows
#check @BlockGate.priceDrop
#print axioms BlockGate.priceDrop
#check @BlockGate.hall
#print axioms BlockGate.hall
#check @AuditXIV.incidence99
#print axioms AuditXIV.incidence99
#check @AuditXIV.product99
#print axioms AuditXIV.product99
#check @AuditXIV.average101
#print axioms AuditXIV.average101
#check @AuditXIV.missingCore97
#print axioms AuditXIV.missingCore97
#print Pressure.av
#print axioms Pressure.av
#check @Pressure.avg_le
#print axioms Pressure.avg_le
#check @Pressure.ac
#print axioms Pressure.ac
#print Pressure.top
#print axioms Pressure.top
#check @Pressure.upper
#print axioms Pressure.upper
#print Pressure.noise
#print axioms Pressure.noise
#print Pressure.U
#print axioms Pressure.U
#check @Pressure.oneStep
#print axioms Pressure.oneStep
#check @Pressure.realize
#print axioms Pressure.realize
#check @Pressure.sample
#print axioms Pressure.sample
#print MomentX.sel
#print axioms MomentX.sel
#check @MomentX.valid
#print axioms MomentX.valid
#print MomentX.Next
#print axioms MomentX.Next
#print MomentX.Z
#print axioms MomentX.Z
#check @MomentX.bound
#print axioms MomentX.bound
#check @MomentX.toMass
#print axioms MomentX.toMass
#check @MomentX.toSelector
#print axioms MomentX.toSelector
#check @MomentX.unconditional
#print axioms MomentX.unconditional
#print Slots.On
#print axioms Slots.On
#print Slots.Full
#print axioms Slots.Full
#print Slots.visible
#print axioms Slots.visible
#check @Slots.loop
#print axioms Slots.loop
#print Slots.extra
#print axioms Slots.extra
#check @Slots.completion
#print axioms Slots.completion
#print Slots.link
#print axioms Slots.link
#check @Slots.leaf
#print axioms Slots.leaf
#check @Slots.live
#print axioms Slots.live
#print Slots.fixGraph
#print axioms Slots.fixGraph
#check @Slots.active
#print axioms Slots.active
#check @Slots.saturate
#print axioms Slots.saturate
#check @Slots.mono
#print axioms Slots.mono
#check @Slots.optimal
#print axioms Slots.optimal
#print Slots.Values
#print axioms Slots.Values
#print Slots.B
#print axioms Slots.B
#check @Slots.bounded
#print axioms Slots.bounded
#check @Slots.near
#print axioms Slots.near
#check @Joint.pay
#print axioms Joint.pay
#check @Joint.schedule
#print axioms Joint.schedule
#check @Joint.cornerMark
#print axioms Joint.cornerMark
#check @Joint.noPool
#print axioms Joint.noPool
#check @BlockGate.rounded
#print axioms BlockGate.rounded
#check @BlockGate.integerGap
#print axioms BlockGate.integerGap
#check @BlockGate.amplify
#print axioms BlockGate.amplify
#check @BlockGate.sizeLower
#print axioms BlockGate.sizeLower
#check @Hist.posMass
#print axioms Hist.posMass
#check @Hist.alternative
#print axioms Hist.alternative
#check @CenterXI.balance
#print axioms CenterXI.balance
#check @CenterXI.rowBound
#print axioms CenterXI.rowBound
#check @CenterXI.schur
#print axioms CenterXI.schur
#print BlockGate.cost
#print axioms BlockGate.cost
#check @BlockGate.moveCost
#print axioms BlockGate.moveCost
#check @BlockGate.reduce
#print axioms BlockGate.reduce
#check @BlockGate.interpolate
#print axioms BlockGate.interpolate
#check @BlockGate.loss
#print axioms BlockGate.loss
#check @BlockGate.segment
#print axioms BlockGate.segment
#print MomentX.test
#print axioms MomentX.test
#check @MomentX.separate
#print axioms MomentX.separate
#check @MomentX.criterion
#print axioms MomentX.criterion
#check @AuditXIII.shape84
#print axioms AuditXIII.shape84
#check @AuditXIII.sharp81
#print axioms AuditXIII.sharp81
#check @CenterXI.guards
#print axioms CenterXI.guards
#check @CenterXI.signs
#print axioms CenterXI.signs
#check @CenterXI.sq1
#print axioms CenterXI.sq1
#check @CenterXI.sq2
#print axioms CenterXI.sq2
#check @CenterXI.dropFlag
#print axioms CenterXI.dropFlag
#print CenterXI.base
#print axioms CenterXI.base
#check @CenterXI.pathBase
#print axioms CenterXI.pathBase
#check @AuditXII.boxCorr
#print axioms AuditXII.boxCorr
#check @AuditXII.normP
#print axioms AuditXII.normP
#check @AuditXII.haveSupply
#print axioms AuditXII.haveSupply
#check @AuditXII.full49
#print axioms AuditXII.full49
#check @AuditXII.full54
#print axioms AuditXII.full54
#print Slots.Pos
#print axioms Slots.Pos
#print Slots.induced
#print axioms Slots.induced
#print Slots.res
#print axioms Slots.res
#print Slots.up
#print axioms Slots.up
#check @Slots.back
#print axioms Slots.back
#check @Slots.back'
#print axioms Slots.back'
#check @Slots.sum_pos
#print axioms Slots.sum_pos
#check @Slots.mass_up
#print axioms Slots.mass_up
#check @Slots.mass_res
#print axioms Slots.mass_res
#check @Slots.degree_res
#print axioms Slots.degree_res
#check @Slots.cost_res
#print axioms Slots.cost_res
#check @Slots.up_box
#print axioms Slots.up_box
#check @Slots.lower_res
#print axioms Slots.lower_res
#check @Slots.sat_res
#print axioms Slots.sat_res
#check @Slots.pieces
#print axioms Slots.pieces
#check @Slots.base
#print axioms Slots.base
#check @Slots.cost_corner
#print axioms Slots.cost_corner
#check @Slots.restrict_corner
#print axioms Slots.restrict_corner
#check @Slots.lift_price
#print axioms Slots.lift_price
#print Slots.mark
#print axioms Slots.mark
#print Slots.imagePos
#print axioms Slots.imagePos
#check @Slots.mark_mass
#print axioms Slots.mark_mass
#check @Slots.image_sum
#print axioms Slots.image_sum
#check @Slots.image_inter
#print axioms Slots.image_inter
#check @Slots.game_law
#print axioms Slots.game_law
#print Joint.sym
#print axioms Joint.sym
#check @Joint.symmetric
#print axioms Joint.symmetric
#check @Joint.binaryResponse
#print axioms Joint.binaryResponse
#check @AuditXIII.feasible87
#print axioms AuditXIII.feasible87
#print AuditXIII.call
#print axioms AuditXIII.call
#check @AuditXIII.calls
#print axioms AuditXIII.calls
#check @AuditXIII.variance87
#print axioms AuditXIII.variance87
#check @AuditXIII.charge89
#print axioms AuditXIII.charge89
#print Joint.Y
#print axioms Joint.Y
#check @Joint.side
#print axioms Joint.side
#check @Joint.tags
#print axioms Joint.tags
#check @Joint.solo
#print axioms Joint.solo
#check @PivotIX.lowerSteps
#print axioms PivotIX.lowerSteps
#check @PivotIX.upperSteps
#print axioms PivotIX.upperSteps
#check @PivotIX.clippedEvent
#print axioms PivotIX.clippedEvent
#check @PivotIX.twoActive
#print axioms PivotIX.twoActive
#check @PivotIX.oneActive
#print axioms PivotIX.oneActive
#check @AuditXIV.pressureP1
#print axioms AuditXIV.pressureP1
#print AuditXIV.threshold
#print axioms AuditXIV.threshold
#check @AuditXIV.threshold106
#print axioms AuditXIV.threshold106
#check @AuditXIV.independentCuts
#print axioms AuditXIV.independentCuts
#check @AuditXII.full70
#print axioms AuditXII.full70
#check @AuditXII.nontrivial67
#print axioms AuditXII.nontrivial67
#check @AuditXV.ties114
#print axioms AuditXV.ties114
#print MomentX.tilt
#print axioms MomentX.tilt
#print MomentX.score
#print axioms MomentX.score
#print MomentX.jump
#print axioms MomentX.jump
#check @MomentX.normalized
#print axioms MomentX.normalized
#check @MomentX.scorePos
#print axioms MomentX.scorePos
#check @MomentX.linear
#print axioms MomentX.linear
#check @MomentX.pivot
#print axioms MomentX.pivot
#print Pressure.payoff
#print axioms Pressure.payoff
#check @Pressure.tuple
#print axioms Pressure.tuple
#print AuditXII.twins
#print axioms AuditXII.twins
#check @AuditXII.anti
#print axioms AuditXII.anti
#check @AuditXII.atPrice
#print axioms AuditXII.atPrice
#print Joint.ListData
#print axioms Joint.ListData
#print Joint.Target
#print axioms Joint.Target
#check @Joint.impossible
#print axioms Joint.impossible
#print Joint.IntegerBound
#print axioms Joint.IntegerBound
#print Joint.Production
#print axioms Joint.Production
#print Joint.Construction
#print axioms Joint.Construction
#check @Joint.closure
#print axioms Joint.closure
#check @AuditXII.full67
#print axioms AuditXII.full67
#check @AuditXII.rationalPair
#print axioms AuditXII.rationalPair
#check @AuditXIII.scaled
#print axioms AuditXIII.scaled
#check @AuditXIII.compare81
#print axioms AuditXIII.compare81
#check @AuditXIII.individual81
#print axioms AuditXIII.individual81
#print Pooling.price
#print axioms Pooling.price
#check @Pooling.endpoints
#print axioms Pooling.endpoints
#print Pooling.tangent
#print axioms Pooling.tangent
#check @Pooling.linearMin
#print axioms Pooling.linearMin
#check @AuditXIV.center
#print axioms AuditXIV.center
#check @AuditXIV.domination
#print axioms AuditXIV.domination
#check @AuditXIV.variation98
#print axioms AuditXIV.variation98
#check @AuditXVI.bsub16
#print axioms AuditXVI.bsub16
#check @AuditXVI.massAdd16
#print axioms AuditXVI.massAdd16
#check @AuditXVI.massSub16
#print axioms AuditXVI.massSub16
#print AuditXVI.face16
#print axioms AuditXVI.face16
#check @AuditXVI.escape16
#print axioms AuditXVI.escape16
#check @AuditXVI.quotaW3
#print axioms AuditXVI.quotaW3
#check @AuditXVI.strictW3
#print axioms AuditXVI.strictW3
#check @AuditXVI.directedW10
#print axioms AuditXVI.directedW10
#check @AuditXVI.bottomW13
#print axioms AuditXVI.bottomW13
#check @AuditXVI.hinge16
#print axioms AuditXVI.hinge16
#check @AuditXVI.supportedW8
#print axioms AuditXVI.supportedW8
#check @AuditXVI.supportedW9
#print axioms AuditXVI.supportedW9
#check @AuditXVI.fullSwitch16
#print axioms AuditXVI.fullSwitch16
#check @AuditXIII.neighborhood
#print axioms AuditXIII.neighborhood
#check @AuditXIII.proportional
#print axioms AuditXIII.proportional
#check @AuditXIII.thirdLegal
#print axioms AuditXIII.thirdLegal
