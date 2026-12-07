/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.WelchBound
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Client tests for Welch bounds and Gerzon's equiangular lines bounds

Exercises `CslibFrontier.Foundations.LinearAlgebra.Matrix.WelchBound` as a strict `module` client:
* Real `d = 2, N = 3` Mercedes-Benz simplex ETF saturating `welchBound_sq` (`9 / 2 = 9 / 2`),
  `welchBound_coherence_eq_iff_etf` (`|⟨v_i, v_j⟩| = 1 / 2`), and `gerzon_card_le_real`
  (`3 ≤ 2 * 3 / 2 = 3`).
* Complex `d = 2, N = 4` tetrahedral SIC-POVM saturating both the `k = 1` (`8 = 8`) and `k = 2`
  (`16 / 3 = 16 / 3`) Welch bounds (`welchBound_pow`), `welchBound_coherence_eq_iff_etf`
  (`‖⟨v_i, v_j⟩‖ = 1 / √3`), and `gerzon_card_le_complex` (`4 ≤ 2 ^ 2 = 4`).
* Boundary checks for `k = 0` (`welchBound_pow`, `welchBound_coherence_pow`), `N = 1` Gerzon with
  `α = -1`, and `d = 0, N = 0`.
-/

open Matrix Finset

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.WelchBound

/-! ### 1. Real `d = 2, N = 3` Mercedes-Benz ETF & real Gerzon saturation (`3 ≤ 3`) -/

/-- The 3-vector Mercedes-Benz frame in `ℝ²` saturates `welchBound_sq` (`9 / 2`),
`welchBound_coherence_eq_iff_etf` (`|⟨v_i, v_j⟩| = 1 / 2`), and `gerzon_card_le_real` (`3 ≤ 3`). -/
example :
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖v i‖ = 1) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ‖inner ℝ (v i) (v j)‖ ^ 2 = 9 / 2) ∧
      (∑ i : Fin 3, vecMulVec (v i).ofLp (star (v i).ofLp) =
        ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ i j : Fin 3, i ≠ j → |inner ℝ (v i) (v j)| = 1 / 2) := by
  let s : ℝ := Real.sqrt 3 / 2
  have hs2 : s ^ 2 = 3 / 4 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i =>
    WithLp.toLp 2 <| match i with
      | 0 => ![1, 0]
      | 1 => ![-(1 / 2), s]
      | 2 => ![-(1 / 2), -s]
  have hv : ∀ i, ‖v i‖ = 1 := fun i => by
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [v, Fin.sum_univ_two] <;> linarith [hs2]
    nlinarith [norm_nonneg (v i)]
  have hoff : ∀ i j : Fin 3, i ≠ j → |inner ℝ (v i) (v j)| = 1 / 2 := fun i j hij => by
    have hval : inner ℝ (v i) (v j) = -(1 / 2 : ℝ) := by
      rw [PiLp.inner_apply]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (simp [v, Fin.sum_univ_two, RCLike.inner_apply]
           done)
        | (simp [v, Fin.sum_univ_two, RCLike.inner_apply]
           linarith [hs2])
    rw [hval]
    norm_num
  have _hgerz : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) * (Fintype.card (Fin 2) + 1) / 2 :=
    gerzon_card_le_real v hv (by norm_num : (1 / 2 : ℝ) < 1) hoff
  have hetf := (welchBound_coherence_eq_iff_etf v hv (by decide)).mp (fun i j hij => by
    have h := hoff i j hij
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsqrt : Real.sqrt (((3 : ℝ) - 2) / (2 * (3 - 1))) = 1 / 2 := by
      rw [show ((3 : ℝ) - 2) / (2 * (3 - 1)) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    exact h.le)
  have htight :
      ∑ i : Fin 3, vecMulVec (v i).ofLp (star (v i).ofLp) =
        ((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simpa [Fintype.card_fin] using hetf.1
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖inner ℝ (v i) (v j)‖ ^ 2 = 9 / 2 := by
    have h := (welchBound_sq_eq_iff_tightFrame v hv).mpr hetf.1
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    linarith
  exact ⟨v, hv, hsum, htight, hoff⟩

/-! ### 2. Complex `d = 2, N = 4` tetrahedral SIC-POVM (`k = 1, 2` Welch & Gerzon `4 ≤ 4`) -/

/-- Primitive cube root of unity `ω = -1/2 + (√3 / 2) i` used in the tetrahedral SIC-POVM. -/
private noncomputable def sicOmega : ℂ :=
  Complex.mk (-(1 / 2)) (Real.sqrt 3 / 2)

/-- The 4-vector tetrahedral SIC-POVM in `ℂ²`. -/
private noncomputable def sicVec : Fin 4 → EuclideanSpace ℂ (Fin 2) := fun i =>
  let a : ℝ := Real.sqrt (1 / 3)
  let b : ℝ := Real.sqrt (2 / 3)
  WithLp.toLp 2 <| match i with
    | 0 => ![1, 0]
    | 1 => ![(a : ℂ), (b : ℂ)]
    | 2 => ![(a : ℂ), (b : ℂ) * sicOmega]
    | 3 => ![(a : ℂ), (b : ℂ) * sicOmega ^ 2]

private theorem sicOmega_props :
    ‖sicOmega‖ = 1 ∧ star sicOmega = sicOmega ^ 2 ∧ sicOmega ^ 3 = 1 := by
  have hω_norm : ‖sicOmega‖ = 1 := by
    have hsq : ‖sicOmega‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sicOmega]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg sicOmega]
  have hω_conj : star sicOmega = sicOmega ^ 2 := by
    apply Complex.ext <;>
    · simp only [sicOmega, Complex.star_def, Complex.conj_re, Complex.conj_im, sq, Complex.mul_re,
        Complex.mul_im]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hω3 : sicOmega ^ 3 = 1 := by
    have hmc : sicOmega * star sicOmega = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
      norm_num
    calc sicOmega ^ 3 = sicOmega * sicOmega ^ 2 := by ring
      _ = sicOmega * star sicOmega := by rw [← hω_conj]
      _ = 1 := hmc
  exact ⟨hω_norm, hω_conj, hω3⟩

private theorem sicVec_unit_and_equiangular :
    (∀ i, ‖sicVec i‖ = 1) ∧
      ∀ i j : Fin 4, i ≠ j → ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 2 = 1 / 3 := by
  have ha2 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hb2 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hω_norm, hω_conj, hω3⟩ := sicOmega_props
  have hv : ∀ i, ‖sicVec i‖ = 1 := fun i => by
    have hsq : ‖sicVec i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i
      · simp [sicVec, Fin.sum_univ_two]
      · simp only [sicVec, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, ha2, hb2]
        norm_num
      · simp only [sicVec, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
          hω_norm, mul_one, sq_abs, ha2, hb2]
        norm_num
      · simp only [sicVec, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.norm_mul, Complex.norm_pow, Complex.norm_real,
          Real.norm_eq_abs, hω_norm, one_pow, mul_one, sq_abs, ha2, hb2]
        norm_num
    nlinarith [norm_nonneg (sicVec i)]
  have hpair_sq (z : ℂ) (hz : z = (Real.sqrt (1 / 3) : ℂ) ^ 2 +
      (Real.sqrt (2 / 3) : ℂ) ^ 2 * sicOmega ∨
      z = (Real.sqrt (1 / 3) : ℂ) ^ 2 + (Real.sqrt (2 / 3) : ℂ) ^ 2 * sicOmega ^ 2) :
      ‖z‖ ^ 2 = 1 / 3 := by
    rcases hz with rfl | rfl
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sicOmega, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, ha2, hb2]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [← hω_conj, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sicOmega, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_im, ha2, hb2]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨hv, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (rw [PiLp.inner_apply]
       simp [sicVec, Fin.sum_univ_two, RCLike.inner_apply, Complex.norm_real]
       done)
    | (apply hpair_sq
       rw [PiLp.inner_apply]
       simp only [sicVec, Fin.sum_univ_two, RCLike.inner_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, ← Complex.star_def, star_mul', star_pow, hω_conj]
       simp only [Complex.star_def, Complex.conj_ofReal]
       first
       | (left
          linear_combination (Real.sqrt (2 / 3) : ℂ) ^ 2 * sicOmega * hω3)
       | (left
          linear_combination (Real.sqrt (2 / 3) : ℂ) ^ 2 * hω3)
       | (left
          ring
          done)
       | (right
          linear_combination (Real.sqrt (2 / 3) : ℂ) ^ 2 * sicOmega ^ 2 * hω3)
       | (right
          ring))

/-- The 4-vector tetrahedral SIC-POVM in `ℂ²` saturates `welchBound_pow` at both `k = 1` (`8`)
and `k = 2` (`16 / 3`), `welchBound_coherence_eq_iff_etf`, and `gerzon_card_le_complex` (`4 ≤ 4`).
-/
example :
    (∀ i, ‖sicVec i‖ = 1) ∧
    (∀ i j : Fin 4, i ≠ j → ‖inner ℂ (sicVec i) (sicVec j)‖ = (Real.sqrt 3)⁻¹) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 2 = 8) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 4 = 16 / 3) := by
  obtain ⟨hv, hoff_sq⟩ := sicVec_unit_and_equiangular
  have hoff : ∀ i j : Fin 4, i ≠ j → ‖inner ℂ (sicVec i) (sicVec j)‖ = (Real.sqrt 3)⁻¹ :=
    fun i j hij => by
      have hsq : ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 2 = ((Real.sqrt 3)⁻¹) ^ 2 := by
        rw [hoff_sq i j hij, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [norm_nonneg (inner ℂ (sicVec i) (sicVec j)), inv_nonneg.mpr (Real.sqrt_nonneg 3)]
  have _hgerz : Fintype.card (Fin 4) ≤ Fintype.card (Fin 2) ^ 2 :=
    gerzon_card_le_complex sicVec hv
      (inv_lt_one_of_one_lt₀ (by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
      hoff
  have _hw0 := welchBound_pow sicVec hv 0
  have _hc0 := welchBound_coherence_pow sicVec hv 0 (by decide)
  have _hw1 := welchBound_pow sicVec hv 1
  have _hw2 := welchBound_pow sicVec hv 2
  have _hc1 := welchBound_coherence sicVec hv (by decide)
  have _hc2 := welchBound_coherence_pow sicVec hv 2 (by decide)
  have _hetf := (welchBound_coherence_eq_iff_etf sicVec hv (by decide)).mp (fun i j hij => by
    rw [hoff i j hij]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsqrt : Real.sqrt (((4 : ℝ) - 2) / (2 * (4 - 1))) = (Real.sqrt 3)⁻¹ := by
      rw [show ((4 : ℝ) - 2) / (2 * (4 - 1)) = 3⁻¹ by norm_num, Real.sqrt_inv]
    rw [hsqrt])
  have hterm (i j : Fin 4) : ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 2 = if i = j then 1 else 1 / 3 := by
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hv i]
      norm_num
    · simp only [h, ↓reduceIte]
      exact hoff_sq i j h
  have hsum1 : ∑ i : Fin 4, ∑ j : Fin 4, ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 2 = 8 := by
    simp [Fin.sum_univ_four, hterm]
    norm_num
  have hsum2 : ∑ i : Fin 4, ∑ j : Fin 4, ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 4 = 16 / 3 := by
    have h4 (i j : Fin 4) :
        ‖inner ℂ (sicVec i) (sicVec j)‖ ^ 4 = (‖inner ℂ (sicVec i) (sicVec j)‖ ^ 2) ^ 2 := by ring
    simp_rw [h4]
    simp [Fin.sum_univ_four, hterm]
    norm_num
  exact ⟨hv, hoff, hsum1, hsum2⟩

/-- Boundary witnesses: `N = 1` real and complex Gerzon even at `α = -1 < 1` (vacuous
off-diagonal condition), and `welchBound_pow` / `welchBound_sq` at `d = 0, N = 0`. -/
example :
    (Fintype.card (Fin 1) ≤ Fintype.card (Fin 1) * (Fintype.card (Fin 1) + 1) / 2) ∧
      (Fintype.card (Fin 1) ≤ Fintype.card (Fin 1) ^ 2) ∧
      ((Fintype.card (Fin 0) : ℝ) ^ 2 / (Fintype.card (Fin 0) : ℝ) ≤
        ∑ i : Fin 0, ∑ j : Fin 0,
          ‖inner ℝ ((Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 0)) i) (Fin.elim0 j)‖ ^ 2) := by
  let uR : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => WithLp.toLp 2 ![1]
  have huR : ∀ i, ‖uR i‖ = 1 := fun _ => by simp [uR, EuclideanSpace.norm_eq]
  let uC : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ => WithLp.toLp 2 ![1]
  have huC : ∀ i, ‖uC i‖ = 1 := fun _ => by simp [uC, EuclideanSpace.norm_eq]
  refine ⟨gerzon_card_le_real uR huR (α := -1) (by norm_num)
      (fun i j hij => absurd (Subsingleton.elim i j) hij),
    gerzon_card_le_complex uC huC (α := -1) (by norm_num)
      (fun i j hij => absurd (Subsingleton.elim i j) hij), ?_⟩
  have _hw0_pow := welchBound_pow (𝕜 := ℝ) (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 0))
    (fun i => Fin.elim0 i) 2
  exact welchBound_sq (𝕜 := ℝ) (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin 0)) (fun i => Fin.elim0 i)

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.WelchBound
