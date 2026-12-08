/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification
import CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
import Mathlib.Tactic.NormNum

/-!
# Non-degenerate tests for `QIP.Amplification`

Exercises 3-message QIP parallel repetition and arbitrary error reduction on non-degenerate
2-qubit (`VReg = Bool`, `MReg = Bool`) verifiers:

* `hadamardCoinVerifier 3` (intermediate value `1 / 2`): 3-fold parallel repetition achieves the
  exact product value `(1 / 2) ^ 3 = 1 / 8`, exercising both `acceptProb_parallelRepeatProver` /
  `qip3_parallel_completeness` (lower bound) and `qip3_parallel_soundness` (upper bound).
* `swapVerifier 3` (interactive value `1`) and `hadamardCoinVerifier 3` (value `1 / 2`):
  `qip3_parallel_amplification_arbitrary` produces a uniform repetition count `k` preserving
  perfect completeness `1` on `swapVerifier 3` while driving soundness of `hadamardCoinVerifier 3`
  down to `≤ 1 / 100`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Amplification

open Cslib Cslib.Quantum
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

/-- Exact parallel-repetition value on the non-degenerate 2-qubit `hadamardCoinVerifier 3`:
3-fold parallel repetition drops the optimal value from `1 / 2` to `(1 / 2) ^ 3 = 1 / 8`. -/
example :
    (parallelRepeatProver (trivialUnitaryProver (hadamardCoinVerifier 3)) 3).acceptProb = 1 / 8 ∧
    qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) 3) = 1 / 8 := by
  have htriv : (trivialUnitaryProver (hadamardCoinVerifier 3)).acceptProb = 1 / 2 :=
    acceptProb_hadamardCoinVerifier _
  have hrep : (parallelRepeatProver (trivialUnitaryProver (hadamardCoinVerifier 3)) 3).acceptProb =
      1 / 8 := by
    rw [acceptProb_parallelRepeatProver, htriv]
    norm_num
  have hle : qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) 3) ≤ 1 / 8 := by
    have h := qip3_parallel_soundness (hadamardCoinVerifier 3) (s := 1 / 2) (by norm_num)
      (qipUnitaryValue_hadamardCoinVerifier 3).le 3
    exact h.trans (by norm_num)
  have hge : (1 / 8 : ℝ) ≤ qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) 3) := by
    have h := qip3_parallel_completeness (P := trivialUnitaryProver (hadamardCoinVerifier 3))
      (c := 1 / 2) (by norm_num) htriv.ge 3
    exact (by norm_num : (1 / 8 : ℝ) ≤ (1 / 2) ^ 3).trans h
  exact ⟨hrep, le_antisymm hle hge⟩

/-- On the interactive 2-qubit `swapVerifier 3` (value `1`) and `hadamardCoinVerifier 3`
(value `1 / 2`), parallel repetition preserves perfect completeness and amplifies soundness from
`1 / 2` to `≤ 1 / 100`. -/
example :
    qipUnitaryValue (parallelRepeatVerifier (swapVerifier 3) 3) = 1 ∧
    ∃ k : ℕ,
      qipUnitaryValue (parallelRepeatVerifier (swapVerifier 3) k) = 1 ∧
      qipUnitaryValue (parallelRepeatVerifier (hadamardCoinVerifier 3) k) ≤ 1 / 100 := by
  have hperf : ∀ k : ℕ, qipUnitaryValue (parallelRepeatVerifier (swapVerifier 3) k) = 1 := fun k =>
    (qip3_parallel_perfect_completeness (P := honestSwapProver 3)
      (acceptProb_honestSwapProver (by decide)) k).2
  obtain ⟨k, hk⟩ := qip3_parallel_amplification_arbitrary (s := 1 / 2) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hperf 3, k,
    (hk (swapVerifier 3)).1 ⟨0, honestSwapProver 3, acceptProb_honestSwapProver (by decide)⟩,
    (hk (hadamardCoinVerifier 3)).2 (qipUnitaryValue_hadamardCoinVerifier 3).le⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Amplification
