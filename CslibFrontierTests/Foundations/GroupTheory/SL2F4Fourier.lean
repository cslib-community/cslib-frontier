/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.GroupTheory.SL2F4Fourier

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.SL2F4Fourier`

Concrete checks for the Wedderburn-Artin Fourier basis and representations of `SL₂(𝔽₄)`.
-/

public section

namespace CslibFrontierTests.SL2F4Fourier

open Cslib
open Cslib.GF4

-- Test that stdPermRep4 on identity has value 1
example : (stdPermRep4 (1 : alternatingGroup (Fin 5))).val = 1 := by
  ext i j
  rw [stdPermRep4_val_apply]
  simp only [Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

-- Test regular character identity at identity element
example : 1 + 3 * (icosahedralRep (1 : alternatingGroup (Fin 5))).val.trace +
    3 * (icosahedralConjRep (1 : alternatingGroup (Fin 5))).val.trace +
    4 * (stdPermRep4 (1 : alternatingGroup (Fin 5))).val.trace +
    5 * (symTracelessRep5 (1 : alternatingGroup (Fin 5))).val.trace = 60 := by
  have := regularChar_a5 (1 : alternatingGroup (Fin 5))
  simp only [ite_true] at this
  exact this

end CslibFrontierTests.SL2F4Fourier
