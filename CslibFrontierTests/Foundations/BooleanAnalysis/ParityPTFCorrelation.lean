/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.ParityPTFCorrelation
import CslibFrontier.Foundations.Data.BitString.Threshold

/-! # Non-vacuity and sharpness checks for ABFR parity–PTF correlation bounds -/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.ParityPTFCorrelation

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### `n = 2` tightness checks (`NAND₂` attains exact ABFR agreement bound `3 = 2² - 1`) -/

/-- `NAND₂` agrees with `parity 2` on exactly `3` of `4` inputs, attaining equality in
`card_agree_parity_le_sub_of_mem_lowDegree` at `n = 2, d = 1, m = 0`. -/
example : #{x : BitString 2 | (!threshold 2 2 x) = parity 2 x} = 3 := by
  decide

/-- Direct application of `card_agree_parity_le_sub_of_mem_lowDegree` on a concrete degree-1
polynomial witnessing `NAND₂`: `x ↦ weight x - 3 / 2` strictly agrees in sign with `parity 2` on
at most `2 ^ 2 - #{S : Finset (Fin 2) | #S ≤ 0} = 3` inputs. -/
example :
    #{x : BitString 2 |
      0 < signVal (parity 2 x) * ((BitString.weight x : ℝ) - 3 / 2)} ≤
      2 ^ 2 - #{S : Finset (Fin 2) | #S ≤ 0} := by
  have hP : (fun x : BitString 2 => (BitString.weight x : ℝ) - 3 / 2) ∈
      lowDegree ℝ (Fin 2) 1 := by
    have hw : (fun x : BitString 2 => (BitString.weight x : ℝ)) =
        ∑ i : Fin 2, fun x : BitString 2 => bitVal ℝ (x i) := by
      funext x
      simp only [Finset.sum_apply, BitString.weight, bitVal, Finset.sum_boole]
    rw [show (fun x : BitString 2 => (BitString.weight x : ℝ) - 3 / 2) =
        (fun x : BitString 2 => (BitString.weight x : ℝ)) - fun _ => (3 / 2 : ℝ) from rfl, hw]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun i _ => bitVal_mem_lowDegree i)
      (const_mem_lowDegree 1 (3 / 2 : ℝ))
  exact card_agree_parity_le_sub_of_mem_lowDegree hP (by omega)

/-! ### Non-trivial quantitative regime (`n = 8, d = 1`: `(d + 1) / √(n + 1) = 2 / 3 < 1`) -/

/-- On `n = 8`, every degree-`1` PTF (`threshold 8 4`) obeys the non-trivial correlation ceiling
`2 / 3 < 1` and agreement density ceiling `5 / 6 < 1`, plus the combinatorial count ceiling
`2 * #{agree} ≤ 2 ^ 8 + 2 * C(8, 4) = 396 < 512`. -/
example :
    2 * #{x : BitString 8 | threshold 8 4 x = parity 8 x} ≤ 396 ∧
    |𝔼 x : BitString 8, signVal (threshold 8 4 x) * signVal (parity 8 x)| ≤ (2 / 3 : ℝ) ∧
    (#{x : BitString 8 | threshold 8 4 x = parity 8 x} : ℝ) / 2 ^ 8 ≤ (5 / 6 : ℝ) := by
  have hptf : IsPTF 1 (threshold 8 4) := isPTF_one_threshold 8 4
  have hsqrt : Real.sqrt (((8 : ℕ) : ℝ) + 1) = 3 := by
    rw [show (((8 : ℕ) : ℝ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · have h := abfr_card_agree_parity_le_of_isPTF hptf
    have hrhs : 2 ^ 8 + (1 + 1) * Nat.choose 8 (8 / 2) = 396 := by decide
    exact h.trans_eq hrhs
  · have h := abfr_parity_correlation_le_of_isPTF hptf
    rw [hsqrt] at h
    exact h.trans_eq (by norm_num)
  · have h := abfr_dens_agree_parity_le_of_isPTF hptf
    rw [hsqrt] at h
    exact h.trans_eq (by norm_num)

end CslibFrontierTests.Foundations.BooleanAnalysis.ParityPTFCorrelation
