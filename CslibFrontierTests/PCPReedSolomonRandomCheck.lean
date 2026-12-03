/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck
import Mathlib.Data.Finset.Sort

namespace CslibFrontierTests.PCPReedSolomonRandomCheck

open Cslib Cslib.PCP

-- At the first recursive dimension, the first row-label bit selects parent index 3.
example {F : Type} [Field F] [Algebra (ZMod 2) F] (v : Fin 7 → F)
    (hv : LinearIndependent (ZMod 2) v) :
    (BinaryField.fieldOfBits (AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (3 : Fin 7))) [true, false, false, false]).val = v 3 := by
  let indices := Finset.Ici (3 : Fin 7)
  let first : Fin indices.card := ⟨0, by decide⟩
  have hbits (i : Fin indices.card) :
      [true, false, false, false].getD i false = decide (i = first) := by
    revert i
    decide
  rw [BinaryField.fieldOfBits, BinaryField.ofBits]
  rw [Finset.sum_eq_single first]
  · rw [hbits, decide_eq_true rfl, BitString.bitEquiv_symm_true, one_smul,
      AdditiveReedSolomonPath.coe_basisSpanIndices_apply]
    change v (indices.orderEmbOfFin rfl ⟨0, by decide⟩) = v 3
    rw [Finset.orderEmbOfFin_zero]
    congr 1
  · intro i _ hi
    rw [hbits, decide_eq_false hi, BitString.bitEquiv_symm_false, zero_smul]
  · simp

end CslibFrontierTests.PCPReedSolomonRandomCheck
