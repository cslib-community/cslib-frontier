/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import CslibFrontier.Computability.PCP.BinaryEvaluationDomain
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

-- At the modulus degree, the decoder keeps the constant coefficient and ignores a surplus bit.
example :
    (decodeBinaryEvaluationPoint (Polynomial.X : (ZMod 2)[X]) 1 [true, true] :
      AdjoinRoot (Polynomial.X : (ZMod 2)[X])) = 1 := by
  simp [decodeBinaryEvaluationPoint, Cslib.polyOfBits_cons, BitString.bitEquiv_symm_true]

end CslibFrontierTests.PCPVanishingReedSolomonCheck
