/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.AntiHadamard

/-!
# Tests for Anti-Hadamard and PTF Integer Weight Bound modules
-/

namespace CslibFrontierTests

open Cslib.BitString

example :
    antiHadamardMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) false 0 0 = 0 ∨
      antiHadamardMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) false 0 0 = 1 :=
  antiHadamardMatrix_mem_zero_one 1 false 0 0

example :
    antiHadamardMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) true 0 0 = 0 ∨
      antiHadamardMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ) true 0 0 = 1 :=
  antiHadamardMatrix_mem_zero_one 1 true 0 0

end CslibFrontierTests
