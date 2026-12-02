/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import CslibFrontier.Computability.PCP.BinaryEvaluationDomain
import CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import CslibFrontier.Languages.Probabilistic.Oracle.Run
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

-- Both channels get the reduced address and both replies are clipped to two bits.
example :
    (BinaryEvaluationInput.readSymbols false true
      { modulusTail := [true, false], width := 3, tape := [false, false, true, true] }).run
      (fun call => pure (if call.2 = [true, false] then [call.1, true, false] else [])) =
        pure ([false, true], [true, true]) := by
  have haddress : modBits [true, false, true] [false, false, true] = [true, false] := by decide
  simp [BinaryEvaluationInput.readSymbols, haddress]

end CslibFrontierTests.PCPVanishingReedSolomonCheck
