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
import CslibFrontier.GameTheory.Debate.SAT.StubBoundary
import CslibFrontier.GameTheory.Debate.SAT.StubWeights
import CslibFrontier.GameTheory.Debate.SAT.StubCoefficients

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

example : (∑ σ : Equiv.Perm (Fin 1 × Fin 3),
    #{C ∈ powersetCard 2 univ | (fun _ : Finset (Fin 1) => True) (stubBoundary σ C)}) = 0 := by
  rw [stubBoundary_firstMoment 1 2 (fun _ => True)]
  decide

example : (∑ σ : Equiv.Perm (Fin 3 × Fin 3),
    #{C ∈ powersetCard 2 univ | stubBoundary σ C = ∅}) = 349920 := by
  rw [show 2 = 2 * 1 by rfl, mean_empty_stubBoundary]
  decide

example : (∑ σ : Equiv.Perm (Fin 1 × Fin 3),
    #{C ∈ powersetCard 2 univ | stubBoundary σ C = ∅}) = 0 := by
  rw [show 2 = 2 * 1 by rfl, mean_empty_stubBoundary]
  decide

example : oddStubs ({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 3)) = ∅ ∧
    stubBoundary (1 : Equiv.Perm (Fin 1 × Fin 3)) {0} = {0} ∧
    stubMatrix (1 : Equiv.Perm (Fin 1 × Fin 3)) 0 0 = 1 := by
  decide

end Cslib.GameTheory.Debate.SAT
