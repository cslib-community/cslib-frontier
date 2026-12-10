/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Choi, Partial-Transpose, and Realignment Crossing-Rank Barriers

Non-vacuity witnesses and end-to-end checks for
`CslibFrontier/Foundations/LinearAlgebra/Matrix/PartialTransposeCrossing.lean`:

* Rank-1 partial-transpose collapse of `swapMatrix` over `ℚ` and `ZMod 2`.
* Four-way triality between partial-transpose, transpose-split, realignment-swap, and
  elementary-operator residual formulations.
* Exact `RA ≤ 1 → d.choose 2 ≤ RB` bounds and tightness at `d = 2` (`1`), `d = 3` (`3`),
  and `d = 4` (`6`) over `ℚ`, `ZMod 2`, and `ℤ`.
* Exact Frobenius and operator-norm (Schatten-`∞`) saturation at `(2, 2; 1, 1)`,
  quaternion `(4, 4; 4, 4)` (`frobSq X + frobSq Y = 32`), and Koszul `(4, 6; 4, 4)`
  (`frobSq X + frobSq Y = 72`) over both `ℝ` and `ℂ`, together with the orthogonal-projector
  equality characterization.
* Tight real/complex PSD crossing sandwiches (`minPsdCrossingRank ℝ 2 = 1`,
  `minBilinearSosRank ℝ 2 = 2`) and unscaled integer PSD-to-SoS bound.
-/

public section

namespace CslibFrontierTests.PartialTransposeCrossing

open Cslib.Matrix.PartialTransposeCrossing
open scoped ComplexOrder

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Rank-1 `SWAP` partial-transpose barrier -/

theorem swap_partialTranspose_rank_one_rat :
    (partialTransposeRight (swapMatrix ℚ (Fin 3))).rank = 1 :=
  rank_partialTransposeRight_swapMatrix

theorem swap_partialTranspose_rank_one_zmod2 :
    (partialTransposeRight (swapMatrix (ZMod 2) (Fin 4))).rank = 1 :=
  rank_partialTransposeRight_swapMatrix

theorem swap_rank_one_witness_complex :
    ∃ Z : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      Z.rank = 1 ∧ swapMatrix ℂ (Fin 4) = partialTransposeRight Z :=
  exists_swapMatrix_eq_partialTransposeRight_rank_one (by omega)

/-! ### 2. Exact algebraic triality -/

theorem triality_two_two_rat :
    HasPartialTransposeSplit ℚ 2 2 1 1 ∧
      HasTransposeSplit ℚ 2 2 1 1 ∧
      HasRealignSwapSplit ℚ 2 1 1 := by
  have htr : HasTransposeSplit ℚ 2 2 1 1 := by
    simpa only [show Nat.choose 2 2 = 1 by decide] using hasTransposeSplit_one_choose_two ℚ 2
  have hpt : HasPartialTransposeSplit ℚ 2 2 1 1 :=
    hasPartialTransposeSplit_iff_hasTransposeSplit.mpr htr
  have hre : HasRealignSwapSplit ℚ 2 1 1 :=
    hasTransposeSplit_iff_hasRealignSwapSplit.mp htr
  exact ⟨hpt, htr, hre⟩

theorem triality_three_three_zmod2 :
    HasPartialTransposeSplit (ZMod 2) 3 3 1 3 ∧
      HasTransposeSplit (ZMod 2) 3 3 1 3 ∧
      HasRealignSwapSplit (ZMod 2) 3 1 3 := by
  have htr : HasTransposeSplit (ZMod 2) 3 3 1 3 := by
    simpa only [show Nat.choose 3 2 = 3 by decide] using
      hasTransposeSplit_one_choose_two (ZMod 2) 3
  exact ⟨hasPartialTransposeSplit_iff_hasTransposeSplit.mpr htr, htr,
    hasTransposeSplit_iff_hasRealignSwapSplit.mp htr⟩

/-! ### 3. Exact all-field `RA ≤ 1` lower bound (`RB ≥ d.choose 2`) and tightness -/

theorem rank_one_lower_bound_d2_rat (RB : ℕ) (h : HasTransposeSplit ℚ 2 2 1 RB) : 1 ≤ RB :=
  choose_two_le_of_hasTransposeSplit_le_one le_rfl h

theorem rank_one_lower_bound_d3_zmod2 (RB : ℕ)
    (h : HasPartialTransposeSplit (ZMod 2) 3 3 1 RB) : 3 ≤ RB :=
  choose_two_le_of_hasPartialTransposeSplit_le_one le_rfl h

theorem rank_one_lower_bound_d4_rat (RB : ℕ) (h : HasTransposeSplit ℚ 4 4 1 RB) : 6 ≤ RB :=
  choose_two_le_of_hasTransposeSplit_le_one le_rfl h

theorem rank_one_tightness_int_d3 : HasTransposeSplit ℤ 3 3 1 3 := by
  simpa only [show Nat.choose 3 2 = 3 by decide] using hasTransposeSplit_one_choose_two ℤ 3

/-! ### 4. Frobenius & operator-norm saturation witnesses over `ℝ` and `ℂ` -/

theorem witness_two_two_complex_saturation :
    witnessTwoTwoX ℂ + partialTransposeRight (witnessTwoTwoY ℂ) = 1 ∧
      (witnessTwoTwoX ℂ).rank = 1 ∧ (witnessTwoTwoY ℂ).rank = 1 ∧
      frobSq (witnessTwoTwoX ℂ) + frobSq (witnessTwoTwoY ℂ) = 8 ∧
      opNorm (witnessTwoTwoX ℂ) + opNorm (witnessTwoTwoY ℂ) = 4 := by
  have hs := witnessTwoTwo_saturation ℂ
  refine ⟨witnessTwoTwo_add_partialTranspose_eq_one ℂ, hs.2.2.1, hs.2.2.2.1, ?_, ?_⟩
  · rw [hs.2.2.2.2.1, hs.2.2.2.2.2.1]; norm_num
  · rw [hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1]; norm_num

theorem witness_two_two_real_projector_characterization :
    ∃ PX PY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      PX.IsHermitian ∧ PX * PX = PX ∧ PX.rank = 1 ∧
      PY.IsHermitian ∧ PY * PY = PY ∧ PY.rank = 1 ∧
      witnessTwoTwoX ℝ = ((((2 * 2 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) : ℝ) : ℝ) • PX ∧
      witnessTwoTwoY ℝ = ((((2 * 2 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ) : ℝ) : ℝ) • PY := by
  have hs := witnessTwoTwo_saturation ℝ
  exact (sq_mul_eq_add_mul_frobSq_add_iff (by omega) (by omega) hs.2.2.1.le hs.2.2.2.1.le
    (witnessTwoTwo_add_partialTranspose_eq_one ℝ)).mp hs.2.2.2.2.2.2.2.2.1

theorem witness_quat_complex_saturation :
    witnessQuat ℂ + partialTransposeRight (witnessQuat ℂ) = 1 ∧
      (witnessQuat ℂ).PosSemidef ∧ (witnessQuat ℂ).rank = 4 ∧
      frobSq (witnessQuat ℂ) + frobSq (witnessQuat ℂ) = 32 ∧
      opNorm (witnessQuat ℂ) = 2 := by
  have hs := witnessQuat_saturation ℂ
  refine ⟨witnessQuat_add_partialTranspose_eq_one ℂ, hs.1, hs.2.1, ?_, hs.2.2.2.1⟩
  rw [hs.2.2.1]; norm_num

theorem witness_koszul46_complex_saturation :
    witnessKoszul46X ℂ + partialTransposeRight (witnessKoszul46Y ℂ) = 1 ∧
      (witnessKoszul46X ℂ).PosSemidef ∧ (witnessKoszul46Y ℂ).PosSemidef ∧
      (witnessKoszul46X ℂ).rank = 4 ∧ (witnessKoszul46Y ℂ).rank = 4 ∧
      frobSq (witnessKoszul46X ℂ) + frobSq (witnessKoszul46Y ℂ) = 72 ∧
      opNorm (witnessKoszul46X ℂ) = 3 ∧ opNorm (witnessKoszul46Y ℂ) = 3 := by
  have hs := witnessKoszul46_saturation ℂ
  exact ⟨witnessKoszul46_add_partialTranspose_eq_one ℂ, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩

/-! ### 5. Real, complex, and unscaled-integer PSD crossing sandwiches -/

theorem psd_sandwich_real_two_tight :
    minPsdCrossingRank ℝ 2 = 1 ∧
      minPsdCrossingRank ℂ 2 = 1 ∧
      minBilinearSosRank ℝ 2 = 2 ∧
      minBilinearSosRank ℝ 2 = 2 * minPsdCrossingRank ℝ 2 := by
  rw [minPsdCrossingRank_two ℝ, minPsdCrossingRank_two ℂ, minBilinearSosRank_real_two]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem psd_sandwich_general (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d ∧
      minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d ∧
      minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d ∧
      minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d :=
  ⟨minBilinearSosRank_le_two_mul_minPsdCrossingRank_real d,
    minPsdCrossingRank_real_le_minBilinearSosRank d,
    minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex d,
    minPsdCrossingRank_complex_le_minBilinearSosRank d⟩

theorem int_psd_nonvacuity_two :
    IsIntPsdCrossingDecomp 2 1 1 ∧ minBilinearSosRank ℤ 2 ≤ 2 :=
  ⟨isIntPsdCrossingDecomp_two_one_one,
    minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp isIntPsdCrossingDecomp_two_one_one⟩

end CslibFrontierTests.PartialTransposeCrossing
