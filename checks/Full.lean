import SpikeBase
import SpikeGauss
import SpikeSphere
import SpikeTensor
import SpikeFresh
import SpikeFrame
import SpikeModel
import SpikeExpose
import SpikeReduce
import SpikeHidden
import SpikeTrack
import SpikeActive
import SpikeTilt
import SpikeCore
import SpikeErrors
import SpikeMoments
import SpikeQuantile
import SpikeChi
import SpikeLength
import SpikePad
import SpikeCompare
import SpikeWhite
import SpikeFlow
import SpikeBad
import SpikeSingle
import SpikeAny
import SpikeSmall
import SpikeRates
import SpikeNeyman
import SpikeUpper
import SpikeKrylov
import SpikeKscore
import SpikeLanczos
import SpikeRotate
import SpikeAttain
import SpikeRegime
import SpikeTesting
import SpikeSimulate
import SpikeTheoremOne
import SpikeCorr
import SpikeEarly
import SpikeMonitor
import SpikeClock
import SpikeUnknown
import SpikeMills
import SpikeScan
import SpikeNearby
import SpikeTheoremThree
import SpikeGirsanov
import SpikeBlind
import SpikeOdds
import SpikeLogistic
import SpikeQuiet
import SpikeTransit
import SpikeStart
import SpikeSeed
import SpikeSeat
import SpikeHead
import SpikeClimb
import SpikeCapture
import SpikeCeiling
import SpikeCutoff
import SpikeEstimate
import SpikeTail
import SpikeWave
import SpikeTri
import SpikeNorm
import SpikeEntries
import SpikeFilter
import SpikeLinear
import SpikeOverlap
import SpikeSpread
import SpikeGood
import SpikeAim
import SpikeReach
import SpikeLower
import SpikeLaw
import SpikePlane
import SpikeBingham
import SpikeOutlier
import SpikeHigh
import SpikeEigen
import SpikeTransfer
import SpikeFull
import SpikeMean
import SpikeMeanLaw
import SpikeEigenLaw
import SpikeTheoremTwo
import SpikeSame
import SpikePoly
import SpikePolyLaw
import Lean.Util.CollectAxioms
open Lean

/-! Every constant of the modules above depends only on the three standard axioms, and the main
results have the types displayed below. -/

run_cmd do
  let env ← getEnv
  let wanted := env.header.moduleNames.filter fun n => (`Spike).toString.isPrefixOf n.toString
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut proofs := 0
  for i in [:env.header.moduleNames.size] do
    if wanted.contains env.header.moduleNames[i]! then
      for ci in env.header.moduleData[i]!.constants do
        if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
        for dep in ← collectAxioms ci.name do
          unless allowed.contains dep do throwError "Unexpected axiom {dep} in {ci.name}"
        count := count + 1
        if ci.isTheorem then proofs := proofs + 1
  IO.println s!"FULL {wanted.size} modules, {count} constants, {proofs} theorems"

#print AdaptiveSpike.goeFlat
#print AdaptiveSpike.logLR
#check @AdaptiveSpike.sphereLaw_projective
#check @AdaptiveSpike.goe_split
#check @AdaptiveSpike.goe_shift
#check @AdaptiveSpike.goe_expose
#check @AdaptiveSpike.run_eq_build
#check @AdaptiveSpike.axis_ortho
#check @AdaptiveSpike.spiked_reduction
#print AdaptiveSpike.signal
#print AdaptiveSpike.tailProb
#print AdaptiveSpike.limitPower
#print AdaptiveSpike.Algorithm
#print AdaptiveSpike.Decision
#print AdaptiveSpike.Decision.level
#print AdaptiveSpike.Decision.power
#print AdaptiveSpike.optimalPower
#print AdaptiveSpike.optimalAveragePower
#print AdaptiveSpike.mixLaw
#print AdaptiveSpike.CloseLaws
#check @AdaptiveSpike.exists_threshold
#check @AdaptiveSpike.testing_upper
#check @AdaptiveSpike.testing_attained
#check @AdaptiveSpike.testing_power
#check @AdaptiveSpike.testing_simulation
#print AdaptiveSpike.lanczosCoin
#print AdaptiveSpike.Monitor
#print AdaptiveSpike.Monitor.falseAlarm
#print AdaptiveSpike.Monitor.detect
#print AdaptiveSpike.bar
#print AdaptiveSpike.dueDate
#print AdaptiveSpike.sequentialPower
#print AdaptiveSpike.optimalSequential
#print AdaptiveSpike.optimalSequentialAverage
#check @AdaptiveSpike.sequential_upper
#check @AdaptiveSpike.sequential_attained
#check @AdaptiveSpike.sequential_power
#check @AdaptiveSpike.sequential_one_test
#check @AdaptiveSpike.dueDate_expansion
#check @AdaptiveSpike.sequential_early
#check @AdaptiveSpike.sequential_late
#print AdaptiveSpike.top
#print AdaptiveSpike.wval
#print AdaptiveSpike.capProb
#print AdaptiveSpike.Estimate
#print AdaptiveSpike.Estimate.exceed
#check @AdaptiveSpike.exceed_upper
#print AdaptiveSpike.chebQ
#print AdaptiveSpike.linear
#print AdaptiveSpike.chebEst
#check @AdaptiveSpike.exceed_lower
#check @AdaptiveSpike.goe_norm
#check @AdaptiveSpike.tail_law
#print AdaptiveSpike.Leading
#print AdaptiveSpike.leadOv
#check @AdaptiveSpike.leadOv_spec
#check @AdaptiveSpike.slip_prob
#print AdaptiveSpike.meanVal
#print AdaptiveSpike.Estimate.overlap
#check @AdaptiveSpike.mean_law
#print AdaptiveSpike.eigProb
#print AdaptiveSpike.eigMean
#print AdaptiveSpike.Estimate.leadExceed
#print AdaptiveSpike.Estimate.leadOverlap
#check @AdaptiveSpike.eigen_tail_law
#check @AdaptiveSpike.eigen_mean_law
#print AdaptiveSpike.lanczos
#check @AdaptiveSpike.lanczos_estimation
#print AdaptiveSpike.cheb
#print AdaptiveSpike.poly
#print AdaptiveSpike.polyEst
#check @AdaptiveSpike.polynomial_readout
