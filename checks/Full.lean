import SpikeBase
import SpikeGauss
import SpikeSphere
import SpikeTensor
import SpikeFresh
import SpikeFrame
import SpikeModel
import SpikeExpose
import SpikeReduce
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
