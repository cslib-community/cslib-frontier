/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import CslibFrontier.Computability.PCP.BinaryEvaluationDomain
-- The executable examples unfold `BinaryEvaluationInput.productCheck` and its private helpers.
import all CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.PCP.VanishingReedSolomonCheck
import Mathlib.Algebra.Field.Rat

namespace CslibFrontierTests.PCPVanishingReedSolomonCheck

open Cslib Cslib.PCP OracleComp

-- The two subchecks fail on the same seed, so there is just one rejecting seed.
example :
    {seed : Bool | vanishingReedSolomonCheck (fun _ : Bool => (0 : ℚ)) ∅ id
      (fun _ (_ : Unit) seed => !seed) (fun i => if i then 1 else 0) (fun _ => 0) () seed =
        false} = {true} := by
  ext seed
  cases seed <;> simp [vanishingReedSolomonCheck, Lagrange.nodal_empty]

-- A Boolean auxiliary reply controls the quotient check, while the two word replies are rationals.
example (reply : Bool) :
    evalPure (sumPure (fun _ : Bool => (1 : ℚ)) (sumPure (fun _ : Bool => (1 : ℚ))
        (fun _ : Unit => reply)))
      (vanishingReedSolomonOracleCheck (proofSpec := fun _ : Unit => Bool)
        (fun _ : Bool => (0 : ℚ)) ∅ (fun _ => true) (fun _ => query (Sum.inr ())) ()) = reply := by
  rw [evalPure_vanishingReedSolomonOracleCheck]
  simp [vanishingReedSolomonCheck, Lagrange.nodal_empty]

open scoped Polynomial

-- Modulo zero the surplus bit survives reduction, so truncating the tape changes the result.
example :
    (decodeBinaryEvaluationPoint (0 : (ZMod 2)[X]) 1 [true, true] : AdjoinRoot 0) ≠
      AdjoinRoot.mk 0 (polyOfBits [true, true]) := by
  change AdjoinRoot.mk 0 (polyOfBits [true]) ≠ AdjoinRoot.mk 0 (polyOfBits [true, true])
  rw [ne_eq, AdjoinRoot.mk_eq_mk, zero_dvd_iff]
  intro h
  have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) (sub_eq_zero.mp h)
  simp [BitString.bitEquiv_symm_true] at hcoeff

-- At X the quotient is X, and X² equals X+1 modulo X²+X+1.
-- The tape prefix X²+1 reduces to X. The final tape and reply bits are ignored.
example (correct : Bool) :
    (BinaryEvaluationInput.productCheck false true
      { modulusTail := [true, true], width := 3, roots := [[false, false]],
        tape := [true, false, true, true] }).run
      (fun call => pure (if call.2 = [false, true] then
        if call.1 then [false, true, true] else [correct, true, true]
        else if call.1 then [] else [true])) = pure correct := by
  cases correct <;> rfl

-- At X the root X+1 contributes a factor of one. A short word and a
-- zero-extended quotient both represent one.
example :
    (BinaryEvaluationInput.productCheck false true
      { modulusTail := [true, true], width := 2, roots := [[true, true]],
        tape := [false, true] }).run
      (fun call => pure (if call.1 then [true, false] else [true])) = pure true := by
  rfl

-- A rejecting quotient verifier leaves both product channels untouched.
example :
    (binaryVanishingRandomCheck false true (fun _ : Unit => [true]) (fun _ => [])
      (fun _ => 0) (fun _ => 0) (fun _ => pure false) ()).runLog
      (fun _ => pure [true]) = pure (false, []) := by
  rfl

end CslibFrontierTests.PCPVanishingReedSolomonCheck
