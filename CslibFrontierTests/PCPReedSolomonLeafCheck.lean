/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import all CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier -- Unfold the assembled check.
-- Evaluate the bodies of reedSolomonLeafCheck and reedSolomonLeafOracleCheck.
import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
-- Reduce ofPathFrames, ofSourceRows and sourceRequests to the compiled plan.
import all CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
import all
    CslibFrontier.Computability.PCP.ReedSolomonFunctionOracle -- Reduce reedSolomonPathRequest.
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPReedSolomonLeafCheck

open Cslib Cslib.PCP

-- Over X² + X + 1, the extra high bit cannot change the decoded element.
example :
    BinaryField.fieldOfBits (BinaryField.modulusBasis [true, true]) [false, true, true] =
      AdjoinRoot.root (polyOfBits ([true, true] ++ [true])) := by
  rw [BinaryField.fieldOfBits_modulusBasis]
  change AdjoinRoot.mk _ (polyOfBits [false, true]) = _
  rw [show polyOfBits [false, true] = Polynomial.X from
    (polyOfBits_bits 2).trans polyOfCode_two, AdjoinRoot.mk_X]

-- Eight points give one interpolation sample. Corrupting the last value must still be detected.
example :
    let points := BitString.enumList 3
    let word := points.map fun point => (point, [true, false, false])
    let corrupted := word.set 7 (points.getD 7 [], [false, false, false])
    points.length = 8 ∧ points.Nodup ∧
      reedSolomonLeafCheck (BinaryField.fieldTable 3) 3 word = true ∧
      reedSolomonLeafCheck (BinaryField.fieldTable 3) 3 corrupted = false := by
  decide +kernel

-- The assembled verifier reads these eight points from the input channel. The fourth reply bit
-- is outside the read cap. Changing the in-cap value at the last point must cause rejection.
example :
    let basis := [[true, false, false], [false, true, false], [false, false, true]]
    let check := reedSolomonEncodedOracleCheck 3 (BinaryField.fieldTable 3) basis
    let answer := [true, false, false, true]
    let corrupt := fun q : Bool × List Bool =>
      if q = (false, [true, true, true]) then [false, false, false, true] else answer
    check.run (fun _ => pure answer) = pure true ∧
      check.run (fun q => pure (corrupt q)) = pure false := by
  dsimp only
  simp (disch := decide) only [reedSolomonEncodedOracleCheck, checkEncodedPath,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, sampleReedSolomonEncodedPath_of_small,
    pure_bind, reedSolomonLeafOracleCheck, ProbOracleComp.run_map,
    ReedSolomonLeafRequestPlan.run_read, map_pure]
  constructor <;> apply congrArg (pure : Bool → ProbComp Bool) <;> decide +kernel

end CslibFrontierTests.PCPReedSolomonLeafCheck
