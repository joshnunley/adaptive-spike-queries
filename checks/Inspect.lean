import SpikeEnergy
import SpikeExposure
import SpikePrefix
import SpikeIterate
import SpikeStability
import SpikeSequential
import SpikeTest
import SpikeScore
import SpikeReadout
import SpikePosterior
import SpikeControl
import SpikeWindow
import SpikeGrid
import SpikeAlignment
import SpikeRotation
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let wanted : Std.HashSet Name := Std.HashSet.ofList [
    `SpikeEnergy,
    `SpikeExposure,
    `SpikePrefix,
    `SpikeIterate,
    `SpikeStability,
    `SpikeSequential,
    `SpikeTest,
    `SpikeScore,
    `SpikeReadout,
    `SpikePosterior,
    `SpikeControl,
    `SpikeWindow,
    `SpikeGrid,
    `SpikeAlignment,
    `SpikeRotation]
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut files := 0
  let mut count := 0
  let mut proofs := 0
  let mut found : Std.HashSet Name := {}
  for i in [:mods.size] do
    let modName := mods[i]!
    if wanted.contains modName then
      files := files + 1
      let entries := env.header.moduleData[i]!.constants
      IO.println s!"MODULE {modName} {entries.size}"
      for ci in entries do
        let n := ci.name
        if let .axiomInfo _ := ci then throwError "Project axiom {n}"
        let deps ← collectAxioms n
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unexpected axiom {dep} in {modName}.{n}"
        count := count + 1
        if ci.isTheorem then proofs := proofs + 1
        if found.contains n then
          let some resolved := env.find? n | throwError "Missing constant {n}"
          if resolved.type != ci.type then throwError "Unequal types for {n}"
          -- Generated equations can be recorded by more than one file.
          -- Check references of each additional body as well as the resolved name.
          for ref in ci.getUsedConstantsAsSet do
            for dep in (← collectAxioms ref) do
              unless allowed.contains dep do
                throwError "Unexpected axiom {dep} via {ref} in {modName}.{n}"
          IO.println s!"SHARED {modName} {n}"
        found := found.insert n
        let kind := if ci.isTheorem then "proof" else "other"
        let names := String.intercalate " " (deps.toList.map toString)
        IO.println (s!"CHECK {modName} {kind} {n} |" ++ (if names.isEmpty then "" else " " ++ names))
  unless files == wanted.size && files == 15 do
    throwError "Visited {files} project modules, expected 15"
  IO.println s!"PASS {files} modules, {count} entries, {found.size} distinct names, {proofs} theorem entries"
