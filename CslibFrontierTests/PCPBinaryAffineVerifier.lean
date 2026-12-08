/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

-- The regression reduces the combined program and its three concrete checking phases.
import all CslibFrontier.Computability.PCP.AffineLabelReads
import all CslibFrontier.Computability.PCP.AffineWordComparison
import all CslibFrontier.Computability.PCP.BinaryAffineVerifier
import all CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import all CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.RunState

/-! A checked shared-tape execution through the three binary affine verifier phases. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPBinaryAffineVerifier

open Cslib PCP

private def input : BinaryAffineVerifierInput where
  modulusTail := [true, true]
  roots := []
  slots := [⟨[true], [true]⟩]
  terms := [⟨[true], [0]⟩, ⟨[true], [1]⟩]
  labelingWidth := 1
  quotientWidth := 2
  pointWidth := 2

private def reply (corrupt : Bool) (request : Fin 3 × List Bool) : List Bool :=
  if request.1 = 0 then [!corrupt, true, true] else [true]

-- The labeling and quotient callbacks inspect different prefixes of one tape.
-- Both comparisons read at X, and the label at X + 1 is read with an extra bit.
example (corrupt : Bool) :
    (binaryAffineCheckOnTape (0 : Fin 3) 1 2 (fun _ : Unit => input)
      (fun p => pure (p.2 == [false])) (fun p => pure (p.2 == [false, true]))
      () [false, true, true]).runLog (fun q => pure (reply corrupt q)) =
      pure (!corrupt, [((1, [false, true]), [true]), ((2, [false, true]), [true]),
        ((0, [true, true]), [!corrupt, true, true]), ((1, [false, true]), [true])]) := by
  cases corrupt <;> rfl

end CslibFrontierTests.PCPBinaryAffineVerifier
