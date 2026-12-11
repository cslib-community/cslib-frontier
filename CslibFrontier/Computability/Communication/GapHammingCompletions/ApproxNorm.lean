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
import CslibFrontier.Computability.Communication.GapHammingCompletions.Symmetrization
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Factorization-Norm (`γ₂^α`) Lower Bounds for Gap Hamming Completions

This module isolates the real-analytic / Hoeffding-tail branch of `GapHammingCompletions`
(`BinomialTail` and `MeanValue`), proving approximate factorization-norm `γ₂^α` lower bounds for
total Boolean completions `f` of `GapHammingRel n g`:

* Applying hypercube symmetrization (`GapHammingCompletions.Symmetrization`), the real
  Bernstein–Fourier identity (`GapHammingCompletions.BernsteinFourier`), Hoeffding's binomial tail
  inequality (`Cslib.sum_filter_le_sub_choose_mul_pow_le` /
  `Cslib.sum_filter_le_mul_sub_choose_mul_pow_le`), and the mean value theorem on `[-w₀, w₀]`
  yields `1 / (4 g / n + 2 √(2 log (4 α) / n)) ≤ γ₂^α(signMatrix ℝ f)` whenever
  `2 g / n + √(2 log (4 α) / n) ≤ 1 / 2` (`gamma2Approx_ge_of_gapHammingRel`);
* Specializing to `α = 3`, `g = √n` (`n ≥ 100`) gives `√n / 10 ≤ γ₂^3(signMatrix ℝ f)`
  (`sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel`).

## Main results

* `Cslib.Communication.gamma2Approx_ge_of_gapHammingRel`: general `γ₂^α` lower bound for total
  Boolean completions of `GapHammingRel n g`.
* `Cslib.Communication.sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel`: explicit `Ω(√n)` lower
  bound on `γ₂^3` at gap `g = √n` (`n ≥ 100`).

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString
open scoped BigOperators

private theorem binom_expect_le_neg_half {n : ℕ} {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα : 1 ≤ α) {g : ℕ → ℝ} {bad : Finset ℕ} (hbad_sub : bad ⊆ range (n + 1))
    (hbad_le : ∑ k ∈ bad, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ (4 * α)⁻¹)
    (hg_all : ∀ k ∈ range (n + 1), g k ≤ α)
    (hg_good : ∀ k ∈ range (n + 1), k ∉ bad → g k ≤ -1) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * g k ≤ -(1 / 2) := by
  let wK : ℕ → ℝ := fun k => (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have hwK_nonneg : ∀ k, 0 ≤ wK k := fun k => by
    dsimp only [wK]
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hwK_sum : ∑ k ∈ range (n + 1), wK k = 1 := by
    have hb := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at hb
    rw [hb]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [wK]
    ring
  have hpt : ∀ k ∈ range (n + 1),
      wK k * g k ≤ -wK k + if k ∈ bad then (α + 1) * wK k else 0 := fun k hk => by
    by_cases hkb : k ∈ bad
    · simp only [hkb, ↓reduceIte]
      have h1 := hg_all k hk
      nlinarith [hwK_nonneg k]
    · simp only [hkb, ↓reduceIte, add_zero]
      have h1 := hg_good k hk hkb
      nlinarith [hwK_nonneg k]
  have hfilt : (range (n + 1)).filter (fun k => k ∈ bad) = bad := by
    ext k
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hk => hbad_sub hk
  calc ∑ k ∈ range (n + 1), wK k * g k
      ≤ ∑ k ∈ range (n + 1), (-wK k + if k ∈ bad then (α + 1) * wK k else 0) := sum_le_sum hpt
    _ = -(∑ k ∈ range (n + 1), wK k) + (α + 1) * ∑ k ∈ bad, wK k := by
        rw [sum_add_distrib, sum_neg_distrib, ← sum_filter, hfilt, ← mul_sum]
    _ ≤ -1 + (α + 1) * (4 * α)⁻¹ := by
        rw [hwK_sum]
        linarith [mul_le_mul_of_nonneg_left hbad_le (by linarith : 0 ≤ α + 1)]
    _ ≤ -(1 / 2) := by
        have hαpos : 0 < 4 * α := by linarith
        have h1 : (α + 1) * (4 * α)⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hαpos (by norm_num)]
          linarith
        linarith

/-- Mean-value derivative lower bound: a degree-`≤ n` real polynomial `F(w) = ∑_{j ≤ n} c_j w^j`
jumping from `≥ 1 / 2` at `-w₀` to `≤ -1 / 2` at `w₀` (`0 < w₀ ≤ 1 / 2`) satisfies
`1 / (2 * w₀) ≤ ∑_{j ≤ n} |c_j|`. -/
private theorem inv_two_mul_le_sum_abs_of_jump {n : ℕ} {c : ℕ → ℝ} {w₀ : ℝ}
    (hw₀ : 0 < w₀) (hw_half : w₀ ≤ 1 / 2)
    (hpos : 1 / 2 ≤ ∑ j ∈ range (n + 1), c j * (-w₀) ^ j)
    (hneg : ∑ j ∈ range (n + 1), c j * w₀ ^ j ≤ -(1 / 2)) :
    1 / (2 * w₀) ≤ ∑ j ∈ range (n + 1), |c j| := by
  let F : ℝ → ℝ := fun w => ∑ j ∈ range (n + 1), c j * w ^ j
  have hF_deriv : ∀ w : ℝ, HasDerivAt F
      (∑ j ∈ range (n + 1), c j * ((j : ℝ) * w ^ (j - 1))) w := fun w =>
    HasDerivAt.fun_sum fun j _ => by
      simpa only [mul_one] using ((hasDerivAt_id' w).fun_pow j).const_mul (c j)
  have hF_diff : Differentiable ℝ F := fun w => (hF_deriv w).differentiableAt
  obtain ⟨w₁, hw₁, hslope⟩ := exists_deriv_eq_slope F (by linarith : -w₀ < w₀)
    hF_diff.continuous.continuousOn hF_diff.differentiableOn
  have hw₁_abs : |w₁| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩
  have hderiv_lb : 1 / (2 * w₀) ≤ |deriv F w₁| := by
    rw [hslope, show w₀ - -w₀ = 2 * w₀ by ring, abs_div, abs_of_pos (by linarith : 0 < 2 * w₀)]
    have hnum : 1 ≤ |F w₀ - F (-w₀)| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact div_le_div_of_nonneg_right hnum (by linarith)
  have hderiv_ub : |deriv F w₁| ≤ ∑ j ∈ range (n + 1), |c j| := by
    rw [(hF_deriv w₁).deriv]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)), abs_pow]
      have hfac : ((k + 1 : ℕ) : ℝ) * |w₁| ^ k ≤ 1 :=
        calc ((k + 1 : ℕ) : ℝ) * |w₁| ^ k
            ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k :=
              mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self)
                (pow_le_pow_left₀ (abs_nonneg _) hw₁_abs k) (by positivity) (by positivity)
          _ = (2 * (1 / 2 : ℝ)) ^ k := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      exact mul_le_of_le_one_right (abs_nonneg _) hfac
  exact hderiv_lb.trans hderiv_ub

/-- Symmetrizing an `α`-approximating matrix of a `GapHammingRel n g` completion yields a radial
function `h : BitString n → ℝ` bounded in `[-α, α]`, `≤ -1` on weights `≤ n / 2 - g`, `≥ 1` on
weights `≥ n / 2 + g`, and with Fourier `ℓ₁` norm at most `B`. -/
private theorem exists_radial_of_gamma2Approx_gapHamming {n : ℕ} {g α B : ℝ}
    {f : BitString n → BitString n → Bool} (hf : ∀ x y, GapHammingRel n g x y (f x y))
    {M : Matrix (BitString n) (BitString n) ℝ} (hM : HasFactorNorm B M)
    (hbd : ∀ x y, 1 ≤ signMatrix ℝ f x y * M x y ∧ signMatrix ℝ f x y * M x y ≤ α) :
    ∃ h : BitString n → ℝ,
      (∀ x y : BitString n, hammingDist x 0 = hammingDist y 0 → h x = h y) ∧
      (∀ w, (hammingDist w 0 : ℝ) ≤ (n : ℝ) / 2 - g → h w ≤ -1) ∧
      (∀ w, (n : ℝ) / 2 + g ≤ (hammingDist w 0 : ℝ) → 1 ≤ h w) ∧
      (∀ w, -α ≤ h w ∧ h w ≤ α) ∧
      ∑ S : Finset (Fin n), |fourierCoeff h S| ≤ B := by
  let Msym := symmetrizeMatrix M
  let h : BitString n → ℝ := fun w => Msym w 0
  have hMsym_eq : Msym = Matrix.of fun x y : BitString n => h (x + y) :=
    Matrix.ext fun x y => symmetrizeMatrix_eq_of_hammingDist_eq M
      (hammingDist_eq_hammingDist_add_zero x y)
  have hM_abs : ∀ x y, |M x y| ≤ α := fun x y => by
    have h1 := hbd x y
    rw [signMatrix_apply] at h1
    cases hfxy : f x y <;> rw [hfxy] at h1
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1
      exact abs_le.mpr ⟨by linarith, h1.2⟩
    · simp only [↓reduceIte, neg_one_mul] at h1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨h, fun x y hxy => symmetrizeMatrix_eq_of_hammingDist_eq M hxy, fun w hw => ?_,
    fun w hw => ?_, fun w => ⟨?_, ?_⟩, ?_⟩
  · refine symmetrizeMatrix_le_of_forall_le fun x' y' hd => ?_
    have h1 := (hbd x' y').1
    rw [signMatrix_apply, (hf x' y').1 (hd ▸ hw)] at h1
    simp only [↓reduceIte, neg_one_mul] at h1
    linarith
  · refine le_symmetrizeMatrix_of_forall_le fun x' y' hd => ?_
    have h1 := (hbd x' y').1
    rw [signMatrix_apply, (hf x' y').2 (hd ▸ hw)] at h1
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using h1
  · exact le_symmetrizeMatrix_of_forall_le fun x' y' _ => (abs_le.mp (hM_abs x' y')).1
  · exact symmetrizeMatrix_le_of_forall_le fun x' y' _ => (abs_le.mp (hM_abs x' y')).2
  · have htr1 := two_pow_mul_sum_abs_fourierCoeff_le_traceNorm h
    rw [← hMsym_eq] at htr1
    have hdiv : ∑ S : Finset (Fin n), |fourierCoeff h S| ≤
        (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [htr1.trans (traceNorm_symmetrizeMatrix_le M)])
    exact hdiv.trans ((traceNorm_div_two_pow_le_gamma2Norm M).trans (gamma2Norm_le hM))

/-- **Approximate factorization norm `γ₂^α` lower bound for total Boolean completions of
`GapHammingRel n g`**: for every `n ≥ 1`, `g ≥ 0`, `α ≥ 1`, and every total Boolean function
`f : BitString n → BitString n → Bool` completing `GapHammingRel n g`, whenever
`2 * g / n + √(2 * log (4 * α) / n) ≤ 1 / 2`:
`1 / (4 * g / n + 2 * √(2 * log (4 * α) / n)) ≤ γ₂^α(signMatrix ℝ f)`. -/
theorem gamma2Approx_ge_of_gapHammingRel {n : ℕ} {g α : ℝ}
    (hn : 1 ≤ n) (hg0 : 0 ≤ g) (hα : 1 ≤ α)
    (hw_half : 2 * g / (n : ℝ) + Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) ≤ 1 / 2)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n g x y (f x y)) :
    ENNReal.ofReal (1 / (4 * g / (n : ℝ) + 2 * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)))) ≤
      gamma2Approx α (signMatrix ℝ f) := by
  refine le_gamma2Approx fun B ⟨M, hM, hbd⟩ => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨h, hh_sym, hh_le_neg1, hh_ge_one, hh_bd, hL_le_B⟩ :=
    exists_radial_of_gamma2Approx_gapHamming hf hM hbd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (4 * α) := Real.log_pos (by linarith)
  set w₀ : ℝ := 2 * g / (n : ℝ) + Real.sqrt (2 * Real.log (4 * α) / (n : ℝ))
  have hw₀_pos : 0 < w₀ :=
    add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set t : ℝ := Real.sqrt ((n : ℝ) * Real.log (4 * α) / 2)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_eq : (n : ℝ) * w₀ / 2 - g = t := by
    have h1 : (n : ℝ) * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) / 2 = t := by
      rw [show (n : ℝ) * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) / 2 =
          ((n : ℝ) / 2) * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) by ring,
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hn_pos.ne']
    dsimp only [w₀]
    rw [mul_add, add_div, show (n : ℝ) * (2 * g / (n : ℝ)) / 2 = g by field_simp [hn_pos.ne']]
    linarith
  have hexp_t : Real.exp (-2 * t ^ 2 / (n : ℝ)) = (4 * α)⁻¹ := by
    rw [Real.sq_sqrt (by positivity)]
    real_log
  have hFw₀ : ∑ j ∈ range (n + 1), radialFourierCoeff h j * w₀ ^ j ≤ -(1 / 2) := by
    set p : ℝ := (1 - w₀) / 2 with hp
    have hp0 : 0 ≤ p := by linarith
    have hp1 : p ≤ 1 := by linarith
    have h1mp : 1 - p = (1 + w₀) / 2 := by linarith
    rw [sum_radialFourierCoeff_mul_pow_eq_bernstein h hh_sym w₀]
    simp_rw [← h1mp]
    refine binom_expect_le_neg_half hp0 hp1 hα (filter_subset _ _)
      (by
        rw [← hexp_t]
        exact Cslib.sum_filter_le_sub_choose_mul_pow_le n hn hp0 hp1 ht_nonneg)
      (fun k _ => (hh_bd _).2) fun k hk hkb => ?_
    have hnot : ¬ t ≤ (k : ℝ) - (n : ℝ) * p := fun hc => hkb (mem_filter.mpr ⟨hk, hc⟩)
    have hnp : (n : ℝ) * p = (n : ℝ) / 2 - (n : ℝ) * w₀ / 2 := by ring
    exact hh_le_neg1 _ (by
      rw [hammingDist_prefixBitString_zero (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      linarith)
  have hFnegw₀ : 1 / 2 ≤ ∑ j ∈ range (n + 1), radialFourierCoeff h j * (-w₀) ^ j := by
    set p : ℝ := (1 + w₀) / 2 with hp
    have hp0 : 0 ≤ p := by linarith
    have hp1 : p ≤ 1 := by linarith
    have hp_eq : (1 - -w₀) / 2 = p := by linarith
    have h1mp_eq : (1 + -w₀) / 2 = 1 - p := by linarith
    have hneg : -(∑ j ∈ range (n + 1), radialFourierCoeff h j * (-w₀) ^ j) ≤ -(1 / 2) := by
      have hrew : -(∑ j ∈ range (n + 1), radialFourierCoeff h j * (-w₀) ^ j) =
          ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
            (-h (prefixBitString n k)) := by
        rw [sum_radialFourierCoeff_mul_pow_eq_bernstein h hh_sym (-w₀), ← sum_neg_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [hp_eq, h1mp_eq]
        ring
      rw [hrew]
      refine binom_expect_le_neg_half hp0 hp1 hα (filter_subset _ _)
        (by
          rw [← hexp_t]
          exact Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n hn hp0 hp1 ht_nonneg)
        (fun k _ => by linarith [(hh_bd (prefixBitString n k)).1]) fun k hk hkb => ?_
      have hnot : ¬ t ≤ (n : ℝ) * p - (k : ℝ) := fun hc => hkb (mem_filter.mpr ⟨hk, hc⟩)
      have hnp : (n : ℝ) * p = (n : ℝ) / 2 + (n : ℝ) * w₀ / 2 := by ring
      linarith [hh_ge_one _ (by
        rw [hammingDist_prefixBitString_zero (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        linarith)]
    linarith
  have hjump := inv_two_mul_le_sum_abs_of_jump hw₀_pos hw_half hFnegw₀ hFw₀
  have h2w₀ : 2 * w₀ = 4 * g / (n : ℝ) + 2 * Real.sqrt (2 * Real.log (4 * α) / (n : ℝ)) := by
    dsimp only [w₀]
    ring
  rw [← h2w₀]
  exact hjump.trans ((sum_abs_radialFourierCoeff_le h).trans hL_le_B)

/-- **Concrete `Ω(√n)` lower bound on `γ₂^3` for Gap Hamming at gap `g = √n`**: for every
`n ≥ 100` and every total Boolean completion `f` of `GapHammingRel n (Real.sqrt n)`,
`√n / 10 ≤ γ₂^3(signMatrix ℝ f)`. -/
theorem sqrt_div_ten_le_gamma2Approx_three_of_gapHammingRel {n : ℕ} (hn : 100 ≤ n)
    {f : BitString n → BitString n → Bool}
    (hf : ∀ x y, GapHammingRel n (Real.sqrt n) x y (f x y)) :
    ENNReal.ofReal (Real.sqrt (n : ℝ) / 10) ≤ gamma2Approx 3 (signMatrix ℝ f) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (100 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hsqn_ge : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hlog12 : Real.log (4 * (3 : ℝ)) < 2.8 := by
    have := Real.log_two_lt_d9
    real_log [show (4 * 3 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
  have hterm1 : 2 * Real.sqrt (n : ℝ) / (n : ℝ) = 2 / Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    field_simp [hsqn_pos.ne', (by linarith : (n : ℝ) ≠ 0)]
    linarith [hsq]
  have hterm2 : Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 2.5 / Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
    refine div_le_div_of_nonneg_right ?_ hsqn_pos.le
    rw [show (2.5 : ℝ) = Real.sqrt (2.5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hw_le : 2 * Real.sqrt (n : ℝ) / (n : ℝ) +
      Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 4.5 / Real.sqrt (n : ℝ) := by
    rw [hterm1]
    have : 2 / Real.sqrt (n : ℝ) + 2.5 / Real.sqrt (n : ℝ) = 4.5 / Real.sqrt (n : ℝ) := by ring
    linarith
  have hw_half : 2 * Real.sqrt (n : ℝ) / (n : ℝ) +
      Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 1 / 2 := by
    have h1 : 4.5 / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hsqn_pos (by norm_num)]
      linarith
    exact hw_le.trans h1
  have hmain := gamma2Approx_ge_of_gapHammingRel hn1 (Real.sqrt_nonneg _)
    (by norm_num : (1 : ℝ) ≤ 3) hw_half hf
  have hden_le : 4 * Real.sqrt (n : ℝ) / (n : ℝ) +
      2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) ≤ 10 / Real.sqrt (n : ℝ) := by
    have h1 : 4 * Real.sqrt (n : ℝ) / (n : ℝ) +
        2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) =
        2 * (2 * Real.sqrt (n : ℝ) / (n : ℝ) +
          Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ))) := by ring
    rw [h1]
    have h2 : 2 * (4.5 / Real.sqrt (n : ℝ)) ≤ 10 / Real.sqrt (n : ℝ) := by
      rw [show 2 * (4.5 / Real.sqrt (n : ℝ)) = 9 / Real.sqrt (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hsqn_pos.le
    linarith
  have hden_pos : 0 < 4 * Real.sqrt (n : ℝ) / (n : ℝ) +
      2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) := by
    have hlog_pos : 0 < Real.log (4 * (3 : ℝ)) := Real.log_pos (by norm_num)
    have h1 : 0 ≤ 4 * Real.sqrt (n : ℝ) / (n : ℝ) := by positivity
    have h2 : 0 < 2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ)) := by positivity
    linarith
  have hle : Real.sqrt (n : ℝ) / 10 ≤
      1 / (4 * Real.sqrt (n : ℝ) / (n : ℝ) +
        2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ))) :=
    calc Real.sqrt (n : ℝ) / 10
        = 1 / (10 / Real.sqrt (n : ℝ)) := by field_simp [hsqn_pos.ne']
      _ ≤ 1 / (4 * Real.sqrt (n : ℝ) / (n : ℝ) +
            2 * Real.sqrt (2 * Real.log (4 * (3 : ℝ)) / (n : ℝ))) :=
          one_div_le_one_div_of_le hden_pos hden_le
  exact (ENNReal.ofReal_le_ofReal hle).trans hmain

end Cslib.Communication
