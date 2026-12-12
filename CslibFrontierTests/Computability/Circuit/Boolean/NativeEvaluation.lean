/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of candidate modules)

public import CslibFrontier.Computability.Circuit.Boolean.NativeEvaluation
public import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.BitString

/-! Checked non-Keccak clients for retained Boolean-circuit evaluation and external `module`
regression checks for `NativeCompiler.BitString`. -/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.NativeEvaluation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.Internal.NativeCompiler

/-- The fixed evaluator really runs the nonconstant 13-input population-count circuit. -/
example (input : BitString 13) :
    (evalCircuitCompiler (populationCountCircuit 13)).table.toTM.ComputesTidilyInTimeAndSpace
      (encBitString 13 input)
      (encBitString (Nat.clog 2 (13 + 1) + 1)
        ((populationCountCircuit 13).eval interpretation input))
      ((evalCircuitCompiler (populationCountCircuit 13)).time input)
      ((evalCircuitCompiler (populationCountCircuit 13)).workspace input) :=
  (evalCircuitCompiler (populationCountCircuit 13)).computes input

/-- The retained client emits exactly the population-count circuit's declared output width. -/
example (input : BitString 13) :
    (evalCircuitCompiler (populationCountCircuit 13)).outputBits input =
      Nat.clog 2 (13 + 1) + 1 :=
  outputBits_evalCircuitCompiler (populationCountCircuit 13) input

/-- The semantic output of the checked retained client is the exact Hamming weight. -/
example (input : BitString 13) :
    (BitString.equivFin (Nat.clog 2 (13 + 1) + 1)
      ((populationCountCircuit 13).eval interpretation input) : ℕ) =
        BitString.weight input :=
  val_eval_populationCountCircuit 13 input

/-- The same fixed circuit remains available through the ordinary PPT interface when concrete
program and resource coordinates are intentionally forgotten. -/
example : ComputableInPolyTime
    ((populationCountCircuit 13).eval interpretation)
    (encBitString 13) (encBitString (Nat.clog 2 (13 + 1) + 1)) :=
  computableInPolyTime_evalFixedCircuit (populationCountCircuit 13)

/-- External `module` `@[expose]` reducibility check for `frameBits` and `bitsGetDNatCompiler`
without invoking the exported resource lemmas. -/
example (fallback : Bool) :
    frameBits.tapeCount = 2 ∧
    bitsGetDNatCompiler fallback =
      (listGetDNatCompiler fallback encBool).comp
        ((frameBits.comp (first encBits encNat)).pair (second encBits encNat)) := by
  unfold frameBits
  exact ⟨rfl, rfl⟩

/-- External `module` verification of all `frameBits` resource constants and `bitsGetDNatCompiler`
output-bit, tape-count, clock, and workspace characterization lemmas. -/
example (fallback : Bool) :
    frameBits.tapeCount = 2 ∧
    frameBits.time [] = 33 ∧
    frameBits.time [true, false, true] = 93 ∧
    frameBits.workspace [] = 25 ∧
    frameBits.workspace [true, false, true] = 55 ∧
    (bitsGetDNatCompiler fallback).outputBits ([false, true], 1) = 1 ∧
    (bitsGetDNatCompiler fallback).outputBits ([false, true], 5) = 1 ∧
    (bitsGetDNatCompiler fallback).tapeCount =
      max 6 (listGetDNatCompiler fallback encBool).tapeCount + 2 ∧
    (bitsGetDNatCompiler fallback).time ([false, true], 1) =
      8 * (encProd encBits encNat ([false, true], 1)).length + 16 +
        73 +
        4 * 2 + 9 +
        8 * (encList encBool [false, true]).length + 17 +
        (listGetDNatCompiler fallback encBool).time ([false, true], 1) +
        4 * (encProd (encList encBool) encNat ([false, true], 1)).length + 9 ∧
    (bitsGetDNatCompiler fallback).workspace ([false, true], 1) =
      45 +
        5 * 2 + 32 +
        5 * (encList encBool [false, true]).length + 56 +
        (listGetDNatCompiler fallback encBool).workspace ([false, true], 1) +
        5 * (encProd (encList encBool) encNat ([false, true], 1)).length +
        (6 * max 6 (listGetDNatCompiler fallback encBool).tapeCount + 20) := by
  refine ⟨tapeCount_frameBits, time_frameBits [], time_frameBits [true, false, true],
    workspace_frameBits [], workspace_frameBits [true, false, true],
    outputBits_bitsGetDNatCompiler fallback ([false, true], 1),
    outputBits_bitsGetDNatCompiler fallback ([false, true], 5),
    tapeCount_bitsGetDNatCompiler fallback, ?_, ?_⟩
  · rw [time_bitsGetDNatCompiler, time_frameBits]
    rfl
  · rw [workspace_bitsGetDNatCompiler, workspace_frameBits]
    rfl

/-- Concrete in-range (`index = 1`, bit `true`) and out-of-range (`index = 5`, distinguishing
`fallback := false` vs `fallback := true`) semantic execution and clock lower-bound checks for
`bitsGetDNatCompiler`. -/
example :
    (bitsGetDNatCompiler false).table.toTM.ComputesTidilyInTimeAndSpace
      (encProd encBits encNat ([false, true], 1)) (encBool true)
      ((bitsGetDNatCompiler false).time ([false, true], 1))
      ((bitsGetDNatCompiler false).workspace ([false, true], 1)) ∧
    (bitsGetDNatCompiler false).table.toTM.ComputesTidilyInTimeAndSpace
      (encProd encBits encNat ([false, true], 5)) (encBool false)
      ((bitsGetDNatCompiler false).time ([false, true], 5))
      ((bitsGetDNatCompiler false).workspace ([false, true], 5)) ∧
    (bitsGetDNatCompiler true).table.toTM.ComputesTidilyInTimeAndSpace
      (encProd encBits encNat ([false, true], 5)) (encBool true)
      ((bitsGetDNatCompiler true).time ([false, true], 5))
      ((bitsGetDNatCompiler true).workspace ([false, true], 5)) ∧
    (encProd encBits encNat ([false, true], 1)).length ≤
      (bitsGetDNatCompiler false).time ([false, true], 1) ∧
    (encList encBool [false, true]).length ≤
      (bitsGetDNatCompiler true).time ([false, true], 5) :=
  ⟨(bitsGetDNatCompiler false).computes ([false, true], 1),
    (bitsGetDNatCompiler false).computes ([false, true], 5),
    (bitsGetDNatCompiler true).computes ([false, true], 5),
    encProd_le_time_bitsGetDNatCompiler false ([false, true], 1),
    listBits_le_time_bitsGetDNatCompiler true ([false, true], 5)⟩

end CslibFrontierTests.Computability.Circuit.Boolean.NativeEvaluation
