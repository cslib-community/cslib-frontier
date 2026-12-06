/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

import CslibFrontier.Crypto.Computational.Paillier.ModulusGeneration

/-!
# Tests for native Paillier balanced-modulus generation

Concrete evaluation checks for `isBalancedModulusPair` and `balancedFallback`, and small-`n`
fallback behavior for `genBalancedModulus`.
-/

namespace CslibFrontierTests.Crypto.PaillierModulusGeneration

open Cslib Cslib.Crypto.Paillier

example : isBalancedModulusPair 5 7 = true := by decide
example : isBalancedModulusPair 5 5 = false := by decide
example : isBalancedModulusPair 2 3 = false := by decide
example : isBalancedModulusPair 5 11 = false := by decide

example : balancedFallback.fst * balancedFallback.snd = 35 := by decide

example : ProbComp.eval (genBalancedModulus 0) = PMF.pure balancedFallback :=
  eval_genBalancedModulus_lt_three (by decide)

example : ProbComp.eval (genBalancedModulus 2) = PMF.pure balancedFallback :=
  eval_genBalancedModulus_lt_three (by decide)

end CslibFrontierTests.Crypto.PaillierModulusGeneration
