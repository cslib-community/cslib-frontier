/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.FactorizationNorm
public import CslibFrontier.Computability.Communication.GapHamming.LowerBound
import CslibFrontier.Computability.Communication.GapHammingCompletions.BernsteinFourier
import CslibFrontier.Computability.Communication.GapHammingCompletions.JensenTaylor
import CslibFrontier.Computability.Communication.GapHammingCompletions.Symmetrization
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Normalized Trace-Norm and `γ₂` Lower Bounds for Gap Hamming Completions

This module combines the complex-analytic Jensen–Taylor polynomial lower bound
(`GapHammingCompletions.JensenTaylor`), hypercube symmetrization and Walsh–Hadamard trace-norm
duality (`GapHammingCompletions.Symmetrization`), and the radial Bernstein–Fourier polynomial
identities (`GapHammingCompletions.BernsteinFourier`) to prove exponential normalized trace-norm
and `γ₂` factorization-norm lower bounds for arbitrary real completions of Gap Hamming:

* `IsGapHammingCompletion t₁ t₂ a b M`: `M x y = a` on `hammingDist x y ≤ t₁` and `M x y = b` on
  `t₂ ≤ hammingDist x y`, with completely unrestricted real entries on the gap;
* `traceNorm_div_two_pow_ge_of_isGapHammingCompletion` and
  `gamma2Norm_ge_of_isGapHammingCompletion`: parametric exponential lower bounds for any `a ≠ b`;
* `two_rpow_le_traceNorm_div_of_gapHamming_pmOne`, `two_rpow_le_gamma2Norm_of_gapHamming_pmOne`,
  `two_rpow_le_traceNorm_div_of_gapHamming_zeroOne`, and
  `two_rpow_le_gamma2Norm_of_gapHamming_zeroOne`: explicit `2 ^ (n / 400)` (`±1`) and
  `2 ^ (n / 500)` (`{0, 1}`) exponential lower bounds for real completions of `GapHammingRel n g`
  at any linear gap `0 ≤ g ≤ n / 4`.

## Main definitions

* `Cslib.Communication.IsGapHammingCompletion`: general `(t₁, t₂, a, b)` real completion of Gap
  Hamming with unrestricted real values on the gap `t₁ < hammingDist x y < t₂`.

## Main results

* `Cslib.Communication.traceNorm_div_two_pow_ge_of_isGapHammingCompletion`: parametric normalized
  trace-norm lower bound for arbitrary `(t₁, t₂, a, b)` real completions.
* `Cslib.Communication.gamma2Norm_ge_of_isGapHammingCompletion`: parametric `γ₂` factorization-norm
  lower bound for arbitrary `(t₁, t₂, a, b)` real completions.
* `Cslib.Communication.two_rpow_le_traceNorm_div_of_gapHamming_pmOne`,
  `Cslib.Communication.two_rpow_le_gamma2Norm_of_gapHamming_pmOne`: explicit `2 ^ (n / 400)` bounds
  for real `±1` completions of `GapHammingRel n g`.
* `Cslib.Communication.two_rpow_le_traceNorm_div_of_gapHamming_zeroOne`,
  `Cslib.Communication.two_rpow_le_gamma2Norm_of_gapHamming_zeroOne`: explicit `2 ^ (n / 500)`
  bounds for real `{0, 1}` completions of `GapHammingRel n g`.

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString
open scoped BigOperators MatrixOrder ComplexOrder

/-- A real matrix `M : Matrix (BitString n) (BitString n) ℝ` is a `(t₁, t₂, a, b)`-completion of
Gap Hamming if `M x y = a` whenever `hammingDist x y ≤ t₁` and `M x y = b` whenever
`t₂ ≤ hammingDist x y`, with completely unrestricted real entries on the gap
`t₁ < hammingDist x y < t₂`. -/
@[expose] def IsGapHammingCompletion {n : ℕ} (t₁ t₂ : ℕ) (a b : ℝ)
    (M : Matrix (BitString n) (BitString n) ℝ) : Prop :=
  (∀ x y : BitString n, hammingDist x y ≤ t₁ → M x y = a) ∧
  (∀ x y : BitString n, t₂ ≤ hammingDist x y → M x y = b)

private theorem exp_sub_one_le_sum_abs_fourierCoeff_of_radial_nonneg {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n)
    (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y)
    (h1 : ∀ x : BitString n, hammingDist x 0 ≤ t₁ → f x = 1)
    (h2 : ∀ x : BitString n, t₂ ≤ hammingDist x 0 → f x = -1)
    (hsign : 0 ≤ fourierCoeff f ∅) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      ∑ S : Finset (Fin n), |fourierCoeff f S| := by
  intro m
  set L : ℝ := ∑ S : Finset (Fin n), |fourierCoeff f S|
  let F : Polynomial ℂ :=
    ∑ j ∈ range (n + 1), Polynomial.C (radialFourierCoeff f j : ℂ) * Polynomial.X ^ j
  let P : Polynomial ℂ := F + 1
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    omega
  have hmn : m ≤ n := by
    by_cases ht₁n : t₁ < n
    · dsimp only [m]
      omega
    · have h1' := h1 (prefixBitString n t₂) (by
        rw [hammingDist_prefixBitString_zero ht₂]
        omega)
      have h2' := h2 (prefixBitString n t₂) (by rw [hammingDist_prefixBitString_zero ht₂])
      linarith
  have hPdeg : P.natDegree ≤ n :=
    (Polynomial.natDegree_add_le F 1).trans
      (max_le (natDegree_sum_C_mul_X_pow_le _) (by simp))
  have hP0 : 1 ≤ ‖P.eval 0‖ := by
    have hF0 : F.eval 0 = (fourierCoeff f ∅ : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero,
        coeff_sum_C_mul_X_pow _ (mem_range.mpr (Nat.succ_pos n)), radialFourierCoeff_zero]
    rw [Polynomial.eval_add, Polynomial.eval_one, hF0,
      show (fourierCoeff f ∅ : ℂ) + 1 = ((fourierCoeff f ∅ + 1 : ℝ) : ℂ) by
        push_cast
        rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hPB : ∑ j ∈ range (n + 1), ‖P.coeff j‖ ≤ L + 1 := by
    calc ∑ j ∈ range (n + 1), ‖P.coeff j‖
        ≤ ∑ j ∈ range (n + 1), (|radialFourierCoeff f j| + if j = 0 then (1 : ℝ) else 0) := by
          refine sum_le_sum fun j hj => ?_
          rw [Polynomial.coeff_add, coeff_sum_C_mul_X_pow _ hj, Polynomial.coeff_one]
          split_ifs with h0
          · simpa only [Complex.norm_real, Real.norm_eq_abs, norm_one] using
              norm_add_le (radialFourierCoeff f j : ℂ) 1
          · simp [Complex.norm_real]
      _ = (∑ j ∈ range (n + 1), |radialFourierCoeff f j|) + 1 := by
          rw [sum_add_distrib, Finset.sum_ite_eq']
          simp [Nat.succ_pos n]
      _ ≤ L + 1 := by linarith [sum_abs_radialFourierCoeff_le f]
  have hP_bern : P = ∑ k ∈ range (n + 1),
      Polynomial.C ((n.choose k : ℂ) * ((f (prefixBitString n k) + 1 : ℝ) : ℂ)) *
        (Polynomial.C (2⁻¹ : ℂ) * (1 - Polynomial.X)) ^ k *
        (Polynomial.C (2⁻¹ : ℂ) * (1 + Polynomial.X)) ^ (n - k) := by
    apply Polynomial.funext
    intro w
    have h1w : (1 : ℂ) = ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * ((1 - w) / 2) ^ k * ((1 + w) / 2) ^ (n - k) := by
      have h := add_pow ((1 - w) / 2) ((1 + w) / 2) n
      rw [show (1 - w) / 2 + (1 + w) / 2 = (1 : ℂ) by ring, one_pow] at h
      conv_lhs => rw [h]
      exact sum_congr rfl fun k _ => by ring
    rw [Polynomial.eval_add, Polynomial.eval_one, eval_radialFourierPoly f hf_sym w]
    conv_lhs =>
      arg 2
      rw [h1w]
    rw [← sum_add_distrib]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hPdvd : (Polynomial.X + 1) ^ m ∣ P :=
    hP_bern ▸ dvd_bernstein_add_one ht₂ (min_le_right _ _) h2
  linarith [exp_le_l1Coeff_of_X_add_one_pow_dvd_of_natDegree_le hn hm1 hmn P hPdeg hP0 hPB hPdvd]

/-- Core exponential Fourier-`ℓ₁` lower bound for any symmetric function `f : BitString n → ℝ`
taking value `1` on weights `≤ t₁` and `-1` on weights `≥ t₂` (`1 ≤ n`, `t₂ ≤ n`). -/
private theorem exp_sub_one_le_sum_abs_fourierCoeff_of_radial {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n)
    (f : BitString n → ℝ)
    (hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y)
    (h1 : ∀ x : BitString n, hammingDist x 0 ≤ t₁ → f x = 1)
    (h2 : ∀ x : BitString n, t₂ ≤ hammingDist x 0 → f x = -1) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      ∑ S : Finset (Fin n), |fourierCoeff f S| := by
  by_cases hsign : 0 ≤ fourierCoeff f ∅
  · exact exp_sub_one_le_sum_abs_fourierCoeff_of_radial_nonneg hn ht₂ f hf_sym h1 h2 hsign
  · -- Flip all input bits and negate `f` to flip the sign of `fourierCoeff f ∅`.
    have ht₁n : t₁ ≤ n := by
      by_contra hlt
      have ha : f (prefixBitString n t₂) = 1 :=
        h1 (prefixBitString n t₂) (by
          rw [hammingDist_prefixBitString_zero ht₂]
          omega)
      have hb : f (prefixBitString n t₂) = -1 :=
        h2 (prefixBitString n t₂) (by rw [hammingDist_prefixBitString_zero ht₂])
      linarith
    let flip : BitString n ≃ BitString n :=
      { toFun := fun x i => !x i
        invFun := fun x i => !x i
        left_inv := fun x => funext fun i => Bool.not_not (x i)
        right_inv := fun x => funext fun i => Bool.not_not (x i) }
    have hhd_flip : ∀ x : BitString n, hammingDist (flip x) 0 = n - hammingDist x 0 := fun x => by
      rw [hammingDist_zero_right, hammingDist_zero_right, ← weight_eq_hammingNorm,
        ← weight_eq_hammingNorm]
      simpa only [flip, Equiv.coe_fn_mk, Fintype.card_fin] using weight_not x
    let f' : BitString n → ℝ := fun x => -f (flip x)
    have hf'_coeff : ∀ S : Finset (Fin n),
        fourierCoeff f' S = -((-1 : ℝ) ^ S.card * fourierCoeff f S) := fun S => by
      rw [fourierCoeff_eq_sum, fourierCoeff_eq_sum]
      have hsum : ∑ x : BitString n, f' x * chi ℝ S x =
          -((-1 : ℝ) ^ S.card * ∑ y : BitString n, f y * chi ℝ S y) := by
        have heq : ∑ x : BitString n, f' x * chi ℝ S x =
            ∑ y : BitString n, -((-1 : ℝ) ^ S.card * (f y * chi ℝ S y)) :=
          Fintype.sum_equiv flip _ _ fun x => by
            have hchi : chi ℝ S (flip x) = (-1 : ℝ) ^ S.card * chi ℝ S x := by
              have hflip_add : flip x = x + fun _ => true := by
                funext i
                cases x i <;> rfl
              rw [hflip_add, chi_add, chi_const_true, mul_comm]
            have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
              rw [← mul_pow]
              norm_num
            dsimp only [f']
            rw [hchi]
            calc -f (flip x) * chi ℝ S x = -(((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) *
                  (f (flip x) * chi ℝ S x)) := by rw [hsq, one_mul, neg_mul]
              _ = -((-1 : ℝ) ^ S.card * (f (flip x) * ((-1 : ℝ) ^ S.card * chi ℝ S x))) := by ring
        rw [heq, sum_neg_distrib, ← mul_sum]
      rw [hsum]
      ring
    have hm_eq : min (n - t₂ + 1) (n - (n - t₁) + 1) = min (t₁ + 1) (n - t₂ + 1) := by omega
    have hbound := exp_sub_one_le_sum_abs_fourierCoeff_of_radial_nonneg (t₁ := n - t₂)
      (t₂ := n - t₁) hn (Nat.sub_le n t₁) f'
      (fun x y hxy => by
        dsimp only [f']
        congr 1
        exact hf_sym _ _ (by rw [hhd_flip, hhd_flip, hxy]))
      (fun x hx => by
        dsimp only [f']
        have hfx : f (flip x) = -1 := h2 (flip x) (by
          rw [hhd_flip]
          omega)
        linarith)
      (fun x hx => by
        dsimp only [f']
        have hfx : f (flip x) = 1 := h1 (flip x) (by
          rw [hhd_flip]
          omega)
        linarith)
      (by
        rw [hf'_coeff ∅, card_empty, pow_zero, one_mul]
        linarith)
    dsimp only at hbound ⊢
    rw [hm_eq] at hbound
    have hsum_eq : ∑ S : Finset (Fin n), |fourierCoeff f' S| =
        ∑ S : Finset (Fin n), |fourierCoeff f S| :=
      sum_congr rfl fun S _ => by
        rw [hf'_coeff S, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rwa [hsum_eq] at hbound

private theorem traceNorm_allOnes_eq (n : ℕ) :
    ((Matrix.of fun _ _ : BitString n => (1 : ℝ)).map Complex.ofReal).traceNorm = (2 : ℝ) ^ n := by
  let J : Matrix (BitString n) (BitString n) ℂ := Matrix.of fun _ _ => (1 : ℂ)
  have hJ_eq : (Matrix.of fun _ _ : BitString n => (1 : ℝ)).map Complex.ofReal = J := by
    ext x y
    simp [J]
  rw [hJ_eq]
  have hJ_herm : J.IsHermitian := by
    ext x y
    simp [J]
  have hJ_psd : J.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hJ_herm, fun v => ?_⟩
    have hmul : star v ⬝ᵥ (J *ᵥ v) =
        starRingEnd ℂ (∑ y : BitString n, v y) * (∑ y : BitString n, v y) := by
      sum_ring [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, map_sum,
        Pi.star_apply, Complex.star_def]
    rw [hmul]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (∑ y : BitString n, v y).re, sq_nonneg (∑ y : BitString n, v y).im]
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hsqrt : CFC.sqrt (Jᴴ * J) = J := by
    apply CFC.sqrt_unique _ hJ_psd.nonneg
    rw [hJ_herm.eq]
  unfold Matrix.traceNorm
  rw [hsqrt, Matrix.trace]
  simp only [Matrix.diag_apply, J, Matrix.of_apply, sum_const, card_univ, BitString.card,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  norm_cast

/-- **Normalized trace-norm lower bound for arbitrary `±1` real completions of Gap Hamming**
(clean-room formalization inspired by [Hosseini2026GapHamming]): for every `n ≥ 1`, `t₂ ≤ n`,
and every real matrix `M` equal to `1` on `hammingDist x y ≤ t₁` and `-1` on
`t₂ ≤ hammingDist x y` (with completely arbitrary real values on the gap), setting
`m := min (t₁ + 1) (n - t₂ + 1)`:
`exp (m ^ 2 / (π * e ^ 2 * n)) - 1 ≤ ‖M‖_tr / 2 ^ n`. -/
private theorem traceNorm_div_two_pow_ge_of_isGapHammingCompletion_pmOne {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM : IsGapHammingCompletion t₁ t₂ 1 (-1) M) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  intro m
  let Msym := symmetrizeMatrix M
  let f : BitString n → ℝ := fun w => Msym w 0
  have hf_sym : ∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → f x = f y :=
    fun x y h => symmetrizeMatrix_eq_of_hammingDist_eq M h
  have hMsym_eq : Msym = Matrix.of fun x y : BitString n => f (x + y) := by
    ext x y
    exact symmetrizeMatrix_eq_of_hammingDist_eq M (hammingDist_eq_hammingDist_add_zero x y)
  have hf1 : ∀ w : BitString n, hammingDist w 0 ≤ t₁ → f w = 1 := fun w hw =>
    symmetrizeMatrix_eq_of_forall_eq fun x' y' hd => hM.1 x' y' (hd ▸ hw)
  have hf2 : ∀ w : BitString n, t₂ ≤ hammingDist w 0 → f w = -1 := fun w hw =>
    symmetrizeMatrix_eq_of_forall_eq fun x' y' hd => hM.2 x' y' (hd ▸ hw)
  have hfourier := exp_sub_one_le_sum_abs_fourierCoeff_of_radial hn ht₂ f hf_sym hf1 hf2
  have htr_sym := two_pow_mul_sum_abs_fourierCoeff_le_traceNorm f
  rw [← hMsym_eq] at htr_sym
  have htr_le := htr_sym.trans (traceNorm_symmetrizeMatrix_le M)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ h2n_pos]
  calc (Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) * (2 : ℝ) ^ n
      ≤ (∑ S : Finset (Fin n), |fourierCoeff f S|) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hfourier h2n_pos.le
    _ = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), |fourierCoeff f S| := mul_comm _ _
    _ ≤ (M.map Complex.ofReal).traceNorm := htr_le

/-- **Parametric normalized trace-norm lower bound for arbitrary `(t₁, t₂, a, b)` real completions
of Gap Hamming** (`a ≠ b`): for every `n ≥ 1`, `t₂ ≤ n`, and every real matrix `M` satisfying
`IsGapHammingCompletion t₁ t₂ a b M`, with `m := min (t₁ + 1) (n - t₂ + 1)`:
`(|a - b| / 2) * (exp (m ^ 2 / (π * e ^ 2 * n)) - 1) - |a + b| / 2 ≤ ‖M‖_tr / 2 ^ n`. -/
theorem traceNorm_div_two_pow_ge_of_isGapHammingCompletion {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n) {a b : ℝ} (hab : a ≠ b)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM : IsGapHammingCompletion t₁ t₂ a b M) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    (|a - b| / 2) * (Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) -
        |a + b| / 2 ≤
      (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  intro m
  set μ : ℝ := (a + b) / 2
  set Δ : ℝ := (a - b) / 2
  have hΔ_ne : Δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
  let J : Matrix (BitString n) (BitString n) ℝ := Matrix.of fun _ _ => 1
  let M' : Matrix (BitString n) (BitString n) ℝ := Δ⁻¹ • (M - μ • J)
  have hM' : IsGapHammingCompletion t₁ t₂ 1 (-1) M' := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
    · simp only [M', J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
        hM.1 x y hxy, mul_one, μ, Δ]
      have h1 : a - (a + b) / 2 = (a - b) / 2 := by ring
      rw [h1, inv_mul_cancel₀ hΔ_ne]
    · simp only [M', J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
        hM.2 x y hxy, mul_one, μ, Δ]
      have h1 : b - (a + b) / 2 = -((a - b) / 2) := by ring
      rw [h1, mul_neg, inv_mul_cancel₀ hΔ_ne]
  have hbound := traceNorm_div_two_pow_ge_of_isGapHammingCompletion_pmOne hn ht₂ hM'
  have hM'_tr : (M'.map Complex.ofReal).traceNorm ≤
      |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm + |μ| * (2 : ℝ) ^ n) := by
    have hmap : M'.map Complex.ofReal =
        ((Δ⁻¹ : ℝ) : ℂ) • (M.map Complex.ofReal + ((-μ : ℝ) : ℂ) • (J.map Complex.ofReal)) := by
      ext x y
      simp only [M', J, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.of_apply, smul_eq_mul]
      push_cast
      ring
    rw [hmap, Matrix.traceNorm_smul]
    have h1 : ‖((Δ⁻¹ : ℝ) : ℂ)‖ = |Δ|⁻¹ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg Δ))
    calc (M.map Complex.ofReal + ((-μ : ℝ) : ℂ) • (J.map Complex.ofReal)).traceNorm
        ≤ (M.map Complex.ofReal).traceNorm +
            (((-μ : ℝ) : ℂ) • (J.map Complex.ofReal)).traceNorm := Matrix.traceNorm_add_le _ _
      _ = (M.map Complex.ofReal).traceNorm + |μ| * (2 : ℝ) ^ n := by
          rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            traceNorm_allOnes_eq]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv_le : (M'.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n ≤
      |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n + |μ|) := by
    rw [div_le_iff₀ h2n_pos]
    calc (M'.map Complex.ofReal).traceNorm
        ≤ |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm + |μ| * (2 : ℝ) ^ n) := hM'_tr
      _ = |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n + |μ|) * (2 : ℝ) ^ n := by
          field_simp [h2n_pos.ne']
  have hcomb : Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1 ≤
      |Δ|⁻¹ * ((M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n + |μ|) :=
    hbound.trans hdiv_le
  have hmul := mul_le_mul_of_nonneg_left hcomb hΔ_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul] at hmul
  have hΔ_eq : |Δ| = |a - b| / 2 := by
    dsimp only [Δ]
    rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
  have hμ_eq : |μ| = |a + b| / 2 := by
    dsimp only [μ]
    rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
  rw [hΔ_eq, hμ_eq] at hmul
  linarith

private theorem div_375_le_sq_div_pi_exp_sq {n : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (hx : (n : ℝ) / 4 ≤ x) :
    (n : ℝ) / 375 ≤ x ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he_tight : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_tight : Real.exp 1 ^ 2 < 7.4 := by nlinarith [Real.exp_pos 1]
  have hden_tight : 16 * Real.pi * Real.exp 1 ^ 2 < 375 := by nlinarith [Real.pi_pos]
  have hsq : ((n : ℝ) / 4) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have hrewrite : (n : ℝ) / (16 * Real.pi * Real.exp 1 ^ 2) =
      ((n : ℝ) / 4) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hn_pos.ne']
    ring
  calc (n : ℝ) / 375
      ≤ (n : ℝ) / (16 * Real.pi * Real.exp 1 ^ 2) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_tight.le
    _ = ((n : ℝ) / 4) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := hrewrite
    _ ≤ x ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right hsq (by positivity)

/-- **Factorization norm `γ₂` lower bound for arbitrary `(t₁, t₂, a, b)` real completions of Gap
Hamming**: immediate from `traceNorm_div_two_pow_ge_of_isGapHammingCompletion` and
`traceNorm_le_gamma2Norm_mul_sqrt_card`. -/
theorem gamma2Norm_ge_of_isGapHammingCompletion {n t₁ t₂ : ℕ}
    (hn : 1 ≤ n) (ht₂ : t₂ ≤ n) {a b : ℝ} (hab : a ≠ b)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM : IsGapHammingCompletion t₁ t₂ a b M) :
    let m := min (t₁ + 1) (n - t₂ + 1)
    (|a - b| / 2) * (Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) -
        |a + b| / 2 ≤
      gamma2Norm M :=
  (traceNorm_div_two_pow_ge_of_isGapHammingCompletion hn ht₂ hab hM).trans
    (traceNorm_div_two_pow_le_gamma2Norm M)

/-- Unified normalized trace-norm lower bound for any `(a, b)` real completion (`a ≠ b`) of
`GapHammingRel n g` (`1 ≤ n`, `0 ≤ g < n / 2`). -/
private theorem traceNorm_div_two_pow_ge_of_gapHammingRel {n : ℕ} {g a b : ℝ}
    (hn : 1 ≤ n) (hg0 : 0 ≤ g) (hgn : g < (n : ℝ) / 2) (hab : a ≠ b)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = a)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = b) :
    (|a - b| / 2) *
        (Real.exp (((n : ℝ) / 2 - g) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) -
        |a + b| / 2 ≤
      (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  let t₁ : ℕ := ⌊(n : ℝ) / 2 - g⌋₊
  let t₂ : ℕ := ⌈(n : ℝ) / 2 + g⌉₊
  have ht₂_le : t₂ ≤ n := Nat.ceil_le.mpr (by linarith)
  have hcomp : IsGapHammingCompletion t₁ t₂ a b M :=
    ⟨fun x y h => hM1 x y ((Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))),
     fun x y h => hM2 x y ((Nat.le_ceil _).trans (Nat.cast_le.mpr h))⟩
  have h := traceNorm_div_two_pow_ge_of_isGapHammingCompletion hn ht₂_le hab hcomp
  have hm_ge : (n : ℝ) / 2 - g ≤ (min (t₁ + 1) (n - t₂ + 1) : ℕ) := by
    rw [Nat.cast_min, le_min_iff]
    constructor
    · push_cast
      exact (Nat.lt_floor_add_one _).le
    · have hceil_lt : (t₂ : ℝ) < (n : ℝ) / 2 + g + 1 := Nat.ceil_lt_add_one (by linarith)
      rw [Nat.cast_add, Nat.cast_sub ht₂_le, Nat.cast_one]
      linarith
  have hpow_le : ((n : ℝ) / 2 - g) ^ 2 ≤ ((min (t₁ + 1) (n - t₂ + 1) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hm_ge 2
  have hexp_le :
      Real.exp (((n : ℝ) / 2 - g) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) ≤
      Real.exp (((min (t₁ + 1) (n - t₂ + 1) : ℕ) : ℝ) ^ 2 /
        (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hpow_le (by positivity))
  have hmul : (|a - b| / 2) *
        (Real.exp (((n : ℝ) / 2 - g) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) ≤
      (|a - b| / 2) *
        (Real.exp (((min (t₁ + 1) (n - t₂ + 1) : ℕ) : ℝ) ^ 2 /
          (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) - 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_le 1) (by positivity)
  dsimp only at h
  linarith

private theorem two_pow_mul_rpow_le_exp_gap {n k : ℕ} {D t : ℝ} (hn1 : 1 ≤ n) (hD : 0 < D)
    (ht : (n : ℝ) / 4 ≤ t) (hgap : (n : ℝ) / D * 0.7 + (k : ℝ) * 0.7 ≤ (n : ℝ) / 375) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ ((n : ℝ) / D) ≤
      Real.exp (t ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) := by
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h375 := div_375_le_sq_div_pi_exp_sq hn1 ht
  have hnn1 : (0 : ℝ) ≤ (n : ℝ) / D := by positivity
  have hnn2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  real_log

/-- Explicit `2 ^ (n / 400)` exponential normalized trace-norm lower bound for every real `±1`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1000`). -/
theorem two_rpow_le_traceNorm_div_of_gapHamming_pmOne {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤ (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (1000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hbase := traceNorm_div_two_pow_ge_of_gapHammingRel hn1 hg0 (by linarith)
    (by norm_num : (-1 : ℝ) ≠ 1) hM1 hM2
  rw [show |(-1 : ℝ) - 1| / 2 = 1 by norm_num, show |(-1 : ℝ) + 1| / 2 = 0 by norm_num,
    one_mul, sub_zero] at hbase
  have h2pow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) / 400) := Real.one_le_rpow one_le_two (by positivity)
  have hdouble := two_pow_mul_rpow_le_exp_gap (k := 1) (D := 400) (t := (n : ℝ) / 2 - g) hn1
    (by norm_num) (by linarith) (by cast_linarith)
  rw [pow_one] at hdouble
  linarith

/-- Explicit `2 ^ (n / 400)` exponential `γ₂` factorization-norm lower bound for every real `±1`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1000`). -/
theorem two_rpow_le_gamma2Norm_of_gapHamming_pmOne {n : ℕ} {g : ℝ}
    (hn : 1000 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = -1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 1) :
    (2 : ℝ) ^ ((n : ℝ) / 400) ≤ gamma2Norm M :=
  (two_rpow_le_traceNorm_div_of_gapHamming_pmOne hn hg0 hg hM1 hM2).trans
    (traceNorm_div_two_pow_le_gamma2Norm M)

/-- Explicit `2 ^ (n / 500)` exponential normalized trace-norm lower bound for every real `{0, 1}`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1500`). -/
theorem two_rpow_le_traceNorm_div_of_gapHamming_zeroOne {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = 1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 0) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤ (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (1500 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hbase := traceNorm_div_two_pow_ge_of_gapHammingRel hn1 hg0 (by linarith)
    (by norm_num : (1 : ℝ) ≠ 0) hM1 hM2
  rw [show |(1 : ℝ) - 0| / 2 = 1 / 2 by norm_num, show |(1 : ℝ) + 0| / 2 = 1 / 2 by norm_num]
    at hbase
  have h2pow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) / 500) := Real.one_le_rpow one_le_two (by positivity)
  have hquad := two_pow_mul_rpow_le_exp_gap (k := 2) (D := 500) (t := (n : ℝ) / 2 - g) hn1
    (by norm_num) (by linarith) (by cast_linarith)
  have h2sq : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
  rw [h2sq] at hquad
  linarith

/-- Explicit `2 ^ (n / 500)` exponential `γ₂` factorization-norm lower bound for every real `{0, 1}`
completion of `GapHammingRel n g` at any linear gap `0 ≤ g ≤ n / 4` (`n ≥ 1500`). -/
theorem two_rpow_le_gamma2Norm_of_gapHamming_zeroOne {n : ℕ} {g : ℝ}
    (hn : 1500 ≤ n) (hg0 : 0 ≤ g) (hg : g ≤ (n : ℝ) / 4)
    {M : Matrix (BitString n) (BitString n) ℝ}
    (hM1 : ∀ x y, (hammingDist x y : ℝ) ≤ (n : ℝ) / 2 - g → M x y = 1)
    (hM2 : ∀ x y, (n : ℝ) / 2 + g ≤ (hammingDist x y : ℝ) → M x y = 0) :
    (2 : ℝ) ^ ((n : ℝ) / 500) ≤ gamma2Norm M :=
  (two_rpow_le_traceNorm_div_of_gapHamming_zeroOne hn hg0 hg hM1 hM2).trans
    (traceNorm_div_two_pow_le_gamma2Norm M)

end Cslib.Communication
