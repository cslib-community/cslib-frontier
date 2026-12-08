/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization
import CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic
import Mathlib.Tactic.NormNum

/-!
# Non-degenerate tests for `QIP.Parallelization`

Exercises Kitaev–Watrous round halving (`halveVerifier`) and `m`-to-`3` parallelization
(`compressToThreeVerifier`, `kitaevWatrous_m_to_three`) on non-degenerate 4-message 2-qubit
verifiers:

* `swapVerifier 4` (interactive `Bool × Bool` verifier with trivial prover `0` and Pauli-`X`
  prover `1`): both `halveVerifier` and `compressToThreeVerifier` preserve completeness `1`.
* `hadamardCoinVerifier 4` (2-qubit `Bool × Bool` verifier with intermediate value `1 / 2`):
  `halveVerifier` satisfies the strict soundness bound `≤ (1 + √(1 / 2)) / 2 < 1`, and
  `compressToThreeVerifier` satisfies `≤ 1 - (1 - 1 / 2) / 16 = 31 / 32`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.QIP.Parallelization

open Cslib Cslib.Quantum
open CslibFrontierTests.Computability.Complexity.Classes.QIP.Basic

/-- Concrete round-count arithmetic for `halveMessages`. -/
example : halveMessages 4 = 3 ∧ halveMessages 5 = 3 ∧ halveMessages 8 = 5 := by
  decide

/-- On the 4-message interactive 2-qubit `swapVerifier 4` (`qipUnitaryValue = 1`), both
one-step halving and full 3-message compression preserve perfect completeness `1`. -/
example :
    qipUnitaryValue (halveVerifier (swapVerifier 4) (by decide)) = 1 ∧
    qipUnitaryValue (compressToThreeVerifier (swapVerifier 4) (by decide)) = 1 := by
  have hu : qipUnitaryValue (swapVerifier 4) = 1 := qipUnitaryValue_swapVerifier (by decide)
  have hhalf : qipUnitaryValue (halveVerifier (swapVerifier 4) (by decide)) = 1 := by
    refine le_antisymm (qipUnitaryValue_le_one _) ?_
    obtain ⟨Q, hQ⟩ := halveVerifier_completeness (swapVerifier 4) (by decide)
      (honestSwapProver 4) (c := 1) (acceptProb_honestSwapProver (by decide)).ge
    have h1 : 1 ≤ Q.acceptProb := by linarith
    exact h1.trans (acceptProb_le_qipUnitaryValue _ Q)
  exact ⟨hhalf, (kitaevWatrous_m_to_three (swapVerifier 4) (by decide)).2.1 hu⟩

/-- On the 4-message 2-qubit `hadamardCoinVerifier 4` (intermediate value `1 / 2`), one-step
halving bounds soundness strictly below `1` via `(1 + √(1 / 2)) / 2`, and `compressToThreeVerifier`
achieves the explicit Kitaev–Watrous bound `31 / 32`. -/
example :
    qipUnitaryValue (halveVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      (1 + Real.sqrt (1 / 2)) / 2 ∧
    qipUnitaryValue (halveVerifier (hadamardCoinVerifier 4) (by decide)) < 1 ∧
    qipUnitaryValue (compressToThreeVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      31 / 32 := by
  have hle : qipUnitaryValue (hadamardCoinVerifier 4) ≤ 1 / 2 :=
    (qipUnitaryValue_hadamardCoinVerifier 4).le
  have hhalf : qipUnitaryValue (halveVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      (1 + Real.sqrt (1 / 2)) / 2 :=
    halveVerifier_soundness (hadamardCoinVerifier 4) (by decide) (by norm_num) hle
  have hsqrt : Real.sqrt (1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have hcomp : qipUnitaryValue (compressToThreeVerifier (hadamardCoinVerifier 4) (by decide)) ≤
      1 - (1 - 1 / 2) / (4 : ℝ) ^ 2 :=
    (kitaevWatrous_m_to_three (hadamardCoinVerifier 4) (by decide)).2.2
      (by norm_num) (by norm_num) hle
  refine ⟨hhalf, hhalf.trans_lt (by linarith), hcomp.trans (by norm_num)⟩

end CslibFrontierTests.Computability.Complexity.Classes.QIP.Parallelization
