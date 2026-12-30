/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
import CslibFrontier.GameTheory.Debate.SAT.KernelEntropy
import CslibFrontier.GameTheory.Debate.SAT.KernelTail

/-!
# Tests for the SAT debate configuration counts

These examples exercise the endpoints of the counting estimates and the change of method
in the graph existence proof.
-/

namespace Cslib.GameTheory.Debate.SAT

open Finset

example : kernelTerm 3 1 = 27 / 28 ∧ kernelTerm 3 2 = 0 ∧
    kernelNum 3 1 = 0 ∧ kernelDen 3 0 = 1120 ∧ singletonMajorant 3 0 = 81 / 28 := by
  decide +kernel

example : kernelTerm 1 1 * kernelDen 1 0 = kernelTerm 1 0 * kernelNum 1 0 :=
  kernelTerm_succ 1 0

example : ∀ k : ℕ, ((0 : ℕ).choose k : ℝ) ≤ 4 * (0 : ℕ).choose (3 * k) := by
  intro k
  simpa using choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple 0 k

example : 0 < kernelDen 2 0 ∧ singletonMajorant 0 0 = 0 ∧ singletonMajorant 3 1 = 0 := by
  decide +kernel

end Cslib.GameTheory.Debate.SAT
