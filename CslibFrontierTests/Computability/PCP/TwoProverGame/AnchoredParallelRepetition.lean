/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredParallelRepetition
import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson

/-!
# Concrete tests for `AnchoredParallelRepetition`

Exercises `Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le`,
`Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_of_quantumValue_le`,
`Cslib.PCP.TwoProverGame.quantumValue_anchored_pow_le_base`, and
`Cslib.PCP.TwoProverGame.quantumWinProb_anchored_pow_le` on concrete games and boundary regimes:

* Non-vacuity of the universal constant `anchoredDecayConst > 0`.
* Strict decay `< 1` at `n = 1` and arbitrary vanishing `≤ δ` for anchored CHSH at `α = 1 / 2`.
* Boundary cases: `n = 0`, `α = 0`, `α = 1`, negative gap `ε = -1` (upper bound `v > 1`),
  singleton answer alphabets (`log (|A| * |B|) = 0`), and empty answer alphabets.

## References

* Built on `AnchoredParallelRepetition` and `Tsirelson` in
  `https://github.com/cslib-community/cslib-frontier`
  (commit `88d233f47466a9fc4f5436babe087c5de44444d5`, Apache-2.0), crediting
  Christian Reitwiessner (`@chris-ai1`).
* Broader `MIP* = RE` project architecture reference: Thomas Vidick et al.,
  `https://github.com/vidick/MIPRE-formalization`
  (commit `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0); no code was copied from it.
-/

namespace CslibFrontierTests.AnchoredParallelRepetition

open Cslib.PCP
open Cslib.PCP.TwoProverGame
open scoped unitInterval Real

/-- The universal decay constant is strictly positive. -/
example : 0 < anchoredDecayConst :=
  anchoredDecayConst_pos

/-- Anchored CHSH at `α = 1 / 2` has strictly positive decay rate, so even a single repetition
has entangled value strictly below `1`, and `((chsh.anchored α).pow n).quantumValue` vanishes
as `n → ∞` (in particular, drops below any positive `δ` at some repetition count `n`). -/
example :
    let α : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((chsh.anchored α).pow 1).quantumValue < 1 ∧
      ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ((chsh.anchored α).pow n).quantumValue ≤ δ := by
  intro α
  set c : ℝ := anchoredDecayConst * (α : ℝ) ^ 16 * (1 - (α : ℝ)) ^ 18 *
    (1 - chsh.quantumValue) ^ 9 /
    max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1
  have hq_lt : chsh.quantumValue < 1 := by
    rw [quantumValue_chsh]
    have hsin : 0 < Real.sin (π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hpyth := Real.sin_sq_add_cos_sq (π / 8)
    nlinarith
  have hq : 0 < 1 - chsh.quantumValue := sub_pos.mpr hq_lt
  have hα0 : 0 < (α : ℝ) := by norm_num [α]
  have hα1 : 0 < 1 - (α : ℝ) := by norm_num [α]
  have hL : 0 < max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < c := by
    dsimp only [c]
    have hconst := anchoredDecayConst_pos
    positivity
  have hbase (n : ℕ) : ((chsh.anchored α).pow n).quantumValue ≤ Real.exp (-(c * (n : ℝ))) := by
    have h := quantumValue_anchored_pow_le_base chsh α n
    refine h.trans_eq (congrArg Real.exp ?_)
    dsimp only [c]
    ring
  refine ⟨?_, fun δ hδ => ?_⟩
  · have h1 := hbase 1
    rw [Nat.cast_one, mul_one] at h1
    exact h1.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  · obtain ⟨n, hn⟩ := exists_nat_gt (max (-Real.log δ) 0 / c)
    refine ⟨n, (hbase n).trans ?_⟩
    have hcn : max (-Real.log δ) 0 < c * (n : ℝ) := by
      have h1 := (div_lt_iff₀ hc).mp hn
      linarith
    have hle : -(c * (n : ℝ)) ≤ Real.log δ := by linarith [le_max_left (-Real.log δ) 0]
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hδ)

/-- Boundary cases: `n = 0`, `α = 0`, and `α = 1` all reduce cleanly to `≤ 1`. -/
example (α : I) (n : ℕ) :
    ((chsh.anchored α).pow 0).quantumValue ≤ 1 ∧
      ((chsh.anchored (0 : I)).pow n).quantumValue ≤ 1 ∧
      ((chsh.anchored (1 : I)).pow n).quantumValue ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using quantumValue_anchored_pow_le chsh α 0
  · simpa using quantumValue_anchored_pow_le chsh (0 : I) n
  · have h1 : (chsh.anchored (1 : I)).quantumValue = 1 := by
      rw [quantumValue_anchored]
      norm_num
    simpa [h1] using quantumValue_anchored_pow_le chsh (1 : I) n

/-- Singleton answer alphabets (`|A| = |B| = 1`, so `log (|A| * |B|) = 0`) are handled cleanly
by the `max (log (|A| * |B|)) 1` denominator with no division by zero. -/
example (n : ℕ) :
    let G : TwoProverGame PUnit PUnit PUnit PUnit :=
      { questions := PMF.pure (PUnit.unit, PUnit.unit)
        accepts := fun _ _ _ _ => False }
    let α : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (1 / 2 : ℝ) ^ 16 * (1 / 2 : ℝ) ^ 18 * (n : ℝ))) := by
  intro G α
  have hG0 : G.quantumValue = 0 := by
    refine le_antisymm (G.quantumValue_le le_rfl fun S => ?_) G.quantumValue_nonneg
    rw [TwoProverGame.quantumWinProb_eq_sum]
    simp [G]
  have h := quantumValue_anchored_pow_le_base G α n
  refine h.trans_eq (congrArg Real.exp ?_)
  have hL : max (Real.log ((Fintype.card PUnit : ℝ) * (Fintype.card PUnit : ℝ))) 1 = 1 := by
    simp
  rw [hG0, hL]
  norm_num [α]

/-- Empty answer alphabets and negative value gaps (`ε < 0`, equivalently `v > 1`) are both handled
without extra hypotheses. -/
example (α : I) (n : ℕ) :
    let G : TwoProverGame PUnit PUnit PEmpty PUnit :=
      { questions := PMF.pure (PUnit.unit, PUnit.unit)
        accepts := fun _ _ a _ => a.elim }
    ((G.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (1 - (α : ℝ)) ^ 18 *
        (1 - G.quantumValue) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card PEmpty : ℝ) * (Fintype.card PUnit : ℝ))) 1)) ∧
    ((chsh.anchored α).pow n).quantumValue ≤
      Real.exp (-(anchoredDecayConst * (α : ℝ) ^ 16 * (-1 : ℝ) ^ 9 * (n : ℝ) /
        max (Real.log ((Fintype.card Bool : ℝ) * (Fintype.card Bool : ℝ))) 1)) := by
  intro G
  refine ⟨quantumValue_anchored_pow_le_base G α n,
    quantumValue_anchored_pow_le_of_quantumValue_le chsh α n (ε := -1) ?_⟩
  linarith [(chsh.anchored α).quantumValue_le_one]

end CslibFrontierTests.AnchoredParallelRepetition
