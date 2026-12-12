/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic

import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LT Codes: Robust Soliton Release-Rate and Coverage Bounds

This module proves the three non-asymptotic analytic estimates on the Robust Soliton distribution
(`robustSoliton`) powering LT peeling recovery [Luby2002].

## Main results

* `robustSoliton_release_ge_phase1A`: for `R ≤ L ≤ K - 1`, `K * β * q(L) ≥ 1 + R / (L + 1)`.
* `robustSoliton_release_ge_phase1B`: for `R / (8 * log (R / δ)) ≤ L ≤ R`,
  `K * β * q(L) ≥ 1 + 1 / 18`.
* `robustSoliton_cov_sum_ge`: for `1 ≤ L ≤ R / (4 * log (R / δ))`,
  `K * β * ltCoverageProb K (robustSoliton K R δ) L ≥ log (K / L) + log (R / δ) - 3 / 4`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators

/-! ### Analytic and Binomial Helpers -/

/-- Reciprocal lower bound `log ((m + 1) / m) ≤ 1 / m` for `1 ≤ m`. -/
private theorem log_succ_sub_log_le_inv {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdiv : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + (1 : ℝ) / (m : ℝ) := by
    push_cast
    field_simp
  have h := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
  rw [Real.log_div hm1.ne' hm0.ne', hdiv] at h
  linarith

/-- Lower bound on a tail harmonic sum: `log (K / L) ≤ ∑_{m = L}^K 1 / m` for `1 ≤ L ≤ K`. -/
private theorem log_div_le_sum_inv {L K : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    Real.log ((K : ℝ) / (L : ℝ)) ≤ ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
  have htele : Real.log ((K + 1 : ℕ) : ℝ) - Real.log (L : ℝ) ≤
      ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
    induction K, hLK using Nat.le_induction with
    | base => simpa using log_succ_sub_log_le_inv hL
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : L ≤ m + 1)]
      linarith [log_succ_sub_log_le_inv (m := m + 1) (by omega)]
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : Real.log (K : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_le_log hK0 (by exact_mod_cast Nat.le_succ K)
  rw [Real.log_div hK0.ne' hL0.ne']
  linarith

/-- `exp (-x / (1 - x)) ≤ 1 - x` for `x < 1`. -/
private theorem exp_neg_div_le_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp [h1x.ne']
    ring
  have hexp : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
    rw [hinv]
    linarith [Real.add_one_le_exp (x / (1 - x))]
  rw [Real.exp_neg]
  exact (inv_anti₀ (inv_pos.mpr h1x) hexp).trans_eq (inv_inv (1 - x))

/-- Double Hockey-Stick identity: `∑_{j=k}^m (m - j) * C(j, k) = C(m + 1, k + 2)`. -/
private theorem sum_Icc_sub_mul_choose (m k : ℕ) :
    ∑ j ∈ Finset.Icc k m, (m - j) * j.choose k = (m + 1).choose (k + 2) := by
  induction m with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    rcases lt_or_ge (m + 1) k with hlt | hge
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [Finset.sum_Icc_succ_top (by omega : k ≤ m + 1), Nat.sub_self, zero_mul, add_zero]
      have hterm : ∑ j ∈ Finset.Icc k m, (m + 1 - j) * j.choose k =
          ∑ j ∈ Finset.Icc k m, (m - j) * j.choose k + ∑ j ∈ Finset.Icc k m, j.choose k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        rw [show m + 1 - j = (m - j) + 1 by omega, add_mul, one_mul]
      rw [hterm, ih, Nat.sum_Icc_choose m k, add_comm ((m + 1).choose (k + 2)),
        ← Nat.choose_succ_succ (m + 1) (k + 1)]

/-! ### Phase 1A Release-Rate Lower Bound -/

/-- Normalization splitting for linear functionals of `robustSoliton`. -/
private theorem robustSolitonNorm_mul_sum {K : ℕ} {R δ : ℝ} (hβ0 : robustSolitonNorm K R δ ≠ 0)
    (s : Finset ℕ) (f : ℕ → ℝ) :
    (K : ℝ) * robustSolitonNorm K R δ * (∑ d ∈ s, robustSoliton K R δ d * f d) =
      (K : ℝ) * (∑ d ∈ s, idealSoliton K d * f d) +
        (K : ℝ) * (∑ d ∈ s, robustSolitonTau K R δ d * f d) := by
  have hlin : robustSolitonNorm K R δ * (∑ d ∈ s, robustSoliton K R δ d * f d) =
      ∑ d ∈ s, idealSoliton K d * f d + ∑ d ∈ s, robustSolitonTau K R δ d * f d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by
      unfold robustSoliton
      field_simp [hβ0]
  rw [mul_assoc, hlin, mul_add]

/-- Bernoulli lower bound `1 - n * x ≤ (1 - x) ^ n` for `0 ≤ x ≤ 1`. -/
private theorem one_sub_mul_le_pow_one_sub {x : ℝ} (n : ℕ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  have hb := (Finset.range n).one_sub_prod_le_sum_one_sub (b := fun _ => 1 - x)
    (fun _ _ => by linarith) (fun _ _ => sub_le_self _ hx0)
  simp only [Finset.prod_const, Finset.card_range, sub_sub_cancel, Finset.sum_const,
    nsmul_eq_mul] at hb
  linarith

/-- Lower bound comparing `(1 - v / d) ^ n` to a falling-denominator product. -/
private theorem pow_one_sub_le_falling_prod {K off n : ℕ} {u v d : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hd0 : 0 < d) (hvd : v ≤ d)
    (hden : ∀ a ∈ Finset.range n, d ≤ ((K - off - a : ℕ) : ℝ)) :
    (1 - v / d) ^ n ≤
      ∏ a ∈ Finset.range n, (1 - u / ((K - off - a : ℕ) : ℝ)) := by
  have h1x0 : 0 ≤ 1 - v / d := by linarith [(div_le_one hd0).mpr hvd]
  conv_lhs => rw [← Finset.card_range n, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => h1x0) fun a ha => ?_
  have hdiv := (div_le_div_of_nonneg_right huv (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_left (hu0.trans huv) hd0 (hden a ha))
  linarith

/-- Exact evaluation of `robustSolitonTau` at the spike `M = ⌊K / R⌋₊` when `1 ≤ M ≤ K`. -/
private theorem tau_spike_apply {K M : ℕ} {R δ : ℝ} (hMK : M ≤ K) (hM1 : 1 ≤ M)
    (hM_eq : M = ⌊(K : ℝ) / R⌋₊) :
    robustSolitonTau K R δ M = R * Real.log (R / δ) / (K : ℝ) := by
  have hKne : K ≠ 0 := by omega
  simp [robustSolitonTau, hKne, show ¬ K < M by omega, ← hM_eq, hM1]

/-- Decomposition of `K * β * ltReleaseProb K (robustSoliton K R δ) L` into `1` plus the `τ`
release boost. -/
private theorem robustSoliton_release_decomp {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hLK : L ≤ K - 1) (hδ : 0 < δ) (hδR : δ < R) :
    (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L =
      1 + (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := by
  have hβ0 : robustSolitonNorm K R δ ≠ 0 := by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ltReleaseProb, robustSolitonNorm_mul_sum hβ0, ← ltReleaseProb, ← ltReleaseProb,
    idealSoliton_release_prob_eq hL hLK]
  field_simp [hK0]

/-- Tail identity for the weighted hockey-stick sum
`∑_{d=M}^{K-L+1} (d - 1) * C(K - d, L - 1)`. -/
private theorem sum_Icc_tail_mul_choose {K L M : ℕ} (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hML : M ≤ K - L + 1) :
    ∑ d ∈ Finset.Icc M (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      (M - 1) * (K - M + 1).choose L + (K - M + 1).choose (L + 1) := by
  have hbij : ∑ d ∈ Finset.Icc M (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      ∑ j ∈ Finset.Icc (L - 1) (K - M), (K - 1 - j) * j.choose (L - 1) := by
    refine Finset.sum_bij (fun d _ => K - d) ?_ ?_ ?_ ?_
    · intro d hd
      have := Finset.mem_Icc.mp hd
      simp only [Finset.mem_Icc]
      omega
    · intro a ha b hb hab
      have := Finset.mem_Icc.mp ha
      have := Finset.mem_Icc.mp hb
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨K - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      have := Finset.mem_Icc.mp hd
      congr 1
      omega
  rw [hbij]
  have hsplit : ∑ j ∈ Finset.Icc (L - 1) (K - M), (K - 1 - j) * j.choose (L - 1) =
      (M - 1) * ∑ j ∈ Finset.Icc (L - 1) (K - M), j.choose (L - 1) +
      ∑ j ∈ Finset.Icc (L - 1) (K - M), (K - M - j) * j.choose (L - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [← add_mul]
    congr 1
    omega
  rw [hsplit, Nat.sum_Icc_choose (K - M) (L - 1), sum_Icc_sub_mul_choose (K - M) (L - 1),
    show L - 1 + 1 = L by omega, show L - 1 + 2 = L + 1 by omega]

/-- Full weighted hockey-stick identity over `d ∈ Icc 2 (K - L + 1)`. -/
private theorem sum_Icc_full_mul_choose {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    ∑ d ∈ Finset.Icc 2 (K - L + 1),
      ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) =
        ((K.choose (L + 1) : ℕ) : ℝ) := by
  have h := sum_Icc_tail_mul_choose (K := K) (L := L) (M := 2) hL le_rfl (by omega)
  have hsimp : (K - 2 + 1).choose L + (K - 2 + 1).choose (L + 1) = K.choose (L + 1) := by
    rw [show K - 2 + 1 = K - 1 by omega]
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    exact (Nat.choose_succ_succ K' L).symm
  have hnat : ∑ d ∈ Finset.Icc 2 (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      K.choose (L + 1) := by simpa [one_mul, hsimp] using h
  exact_mod_cast hnat

/-- Elementary identity `k * C(n, k) = n * C(n - 1, k - 1)` in `ℝ` for `1 ≤ n, k`. -/
private theorem mul_choose_eq_choose_pred {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n' k').symm :
    (k' + 1) * (n' + 1).choose (k' + 1) = (n' + 1) * n'.choose k')

/-- Normalization ratio `(R / (K * C(K - 1, L))) * C(K, L + 1) = R / (L + 1)`. -/
private theorem full_choose_ratio_eq {K L : ℕ} {R : ℝ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) * ((K.choose (L + 1) : ℕ) : ℝ) =
      R / ((L : ℝ) + 1) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcL : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
  have hchR : ((L : ℝ) + 1) * (K.choose (L + 1) : ℝ) = (K : ℝ) * ((K - 1).choose L : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using mul_choose_eq_choose_pred (n := K) (k := L + 1)
      (by omega) (Nat.succ_pos L)
  field_simp [hK0, hcL, hL1]
  linear_combination R * hchR

/-- Spike-dominates-tail inequality for Phase 1A (`L ≥ R`, `M = ⌊K / R⌋₊ ≥ 2`,
`log (R / δ) ≥ 8`). -/
private theorem phase1A_spike_dominates_tail {K L M : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hM2 : 2 ≤ M) (hML : M ≤ K - L + 1) (hR0 : 0 < R)
    (hRL : R ≤ (L : ℝ)) (hKR_lt : (K : ℝ) / R ≤ (M : ℝ) + 1) (hlog : 8 ≤ Real.log (R / δ)) :
    ((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
      (((K - M + 1).choose (L + 1) : ℕ) : ℝ) ≤
      (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
        (((K - M).choose (L - 1) : ℕ) : ℝ) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch1 : (((K - M + 1).choose L : ℕ) : ℝ) =
      (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
    have hn : (L : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) =
        ((K - M + 1 : ℕ) : ℝ) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
      simpa using mul_choose_eq_choose_pred (n := K - M + 1) (k := L) (by omega) hL
    field_simp [hL0.ne']
    linarith
  have hch2 : (((K - M + 1).choose (L + 1) : ℕ) : ℝ) =
      (((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1)) * (((K - M + 1).choose L : ℕ) : ℝ) := by
    have hn : ((L : ℝ) + 1) * (((K - M + 1).choose (L + 1) : ℕ) : ℝ) =
        ((K - M + 1 - L : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.choose_succ_right_eq (K - M + 1) L :
        (L + 1) * (K - M + 1).choose (L + 1) = (K - M + 1 - L) * (K - M + 1).choose L)
    field_simp [(by positivity : (0 : ℝ) < (L : ℝ) + 1).ne']
    linarith
  have hKM_le : ((K - M + 1 : ℕ) : ℝ) / (L : ℝ) ≤ (M : ℝ) + 1 :=
    ((div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K - M + 1 ≤ K)) hL0.le).trans
      (div_le_div_of_nonneg_left hK0.le hR0 hRL)).trans hKR_lt
  have hKML_le : ((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1) ≤ (M : ℝ) + 1 :=
    ((div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K - M + 1 - L ≤ K))
      (by positivity)).trans (div_le_div_of_nonneg_left hK0.le hR0 (by linarith))).trans hKR_lt
  have hprod : (((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1)) *
      (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ((M : ℝ) + 1) ^ 2 :=
    mul_le_mul hKML_le hKM_le (by positivity) (by positivity) |>.trans_eq (sq _).symm
  have hcoef : ((M - 1 : ℕ) : ℝ) * (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) +
      (((K - M + 1 - L : ℕ) : ℝ) / ((L : ℝ) + 1)) * (((K - M + 1 : ℕ) : ℝ) / (L : ℝ)) ≤
      (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hMprod : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
    nlinarith [hKM_le, hprod, hM2R, hlog]
  rw [hch2, hch1]
  nlinarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg ((K - M).choose (L - 1)))]

/-- Sum rewrite for `∑_{d=2}^b K * τ(d) * releaseKernel` when `b ≤ K - L + 1` and `b < M`. -/
private theorem tau_body_sum_eq {K L b : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hbL : b + L ≤ K + 1)
    (hbM : b < ⌊(K : ℝ) / R⌋₊) :
    ∑ d ∈ Finset.Icc 2 b, (K : ℝ) * (robustSolitonTau K R δ d *
      (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) =
      (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
        ∑ d ∈ Finset.Icc 2 b, ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h2 := Finset.mem_Icc.mp hd
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcL : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [release_kernel_eq hL h2.1 (by omega)]
  simp only [robustSolitonTau, show K ≠ 0 by omega, show ¬ K < d by omega, or_self, ↓reduceIte,
    show 1 ≤ d by omega, show d < ⌊(K : ℝ) / R⌋₊ by omega, and_self]
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  field_simp [hK0, hd0, hcL]

/-- Exact evaluation of the spike term `K * τ(M) * releaseKernel` in Phase 1A/1B. -/
private theorem tau_spike_term_eq {K L M : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hM2 : 2 ≤ M)
    (hML : M + L ≤ K + 1) (hM_eq : M = ⌊(K : ℝ) / R⌋₊) :
    (K : ℝ) * (robustSolitonTau K R δ M *
      (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) =
      (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
        ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
          (((K - M).choose (L - 1) : ℕ) : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [release_kernel_eq hL hM2 hML, tau_spike_apply (by omega) (by omega) hM_eq,
    Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  field_simp [hK0]

/-- Tail-sum identity splitting `∑_{d=2}^{K-L+1} (d-1) C(K-d, L-1)` at `M`. -/
private theorem sum_Icc_body_plus_tail {K L M : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1)
    (hM2 : 2 ≤ M) (hML : M ≤ K - L + 1) :
    ∑ d ∈ Finset.Icc 2 (M - 1), ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) +
      (((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
        (((K - M + 1).choose (L + 1) : ℕ) : ℝ)) = ((K.choose (L + 1) : ℕ) : ℝ) := by
  have hunion : Finset.Icc 2 (K - L + 1) = Finset.Icc 2 (M - 1) ∪ Finset.Icc M (K - L + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (M - 1)) (Finset.Icc M (K - L + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have htail : ∑ d ∈ Finset.Icc M (K - L + 1),
      ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) =
      ((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
        (((K - M + 1).choose (L + 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_Icc_tail_mul_choose hL hM2 hML
  rw [← sum_Icc_full_mul_choose hL hLK, hunion, Finset.sum_union hdisj, htail]

/-- **Phase 1A release lower bound**: when `L ≥ R`, `2 * R ≤ K`, and `8 ≤ log (R / δ)`, the
Robust Soliton release rate satisfies `K * β * q(L) ≥ 1 + R / (L + 1)`. -/
theorem robustSoliton_release_ge_phase1A {K L : ℕ} {R δ : ℝ}
    (hLK : L ≤ K - 1) (hδ : 0 < δ) (hδR : δ < R)
    (hRL : R ≤ (L : ℝ)) (h2RK : 2 * R ≤ (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ)) :
    1 + R / ((L : ℝ) + 1) ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L := by
  have hR0 : 0 < R := hδ.trans hδR
  have hL : 1 ≤ L := Nat.cast_pos.mp (hR0.trans_le hRL)
  rw [robustSoliton_release_decomp hL hLK hδ hδR]
  suffices R / ((L : ℝ) + 1) ≤ (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L by linarith
  set M := ⌊(K : ℝ) / R⌋₊
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h2RK))
  by_cases hML : M ≤ K - L + 1
  · have hstep : (∑ d ∈ Finset.Icc 2 (M - 1),
        (K : ℝ) * (robustSolitonTau K R δ d *
          (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ)))) +
        (K : ℝ) * (robustSolitonTau K R δ M *
          (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) =
        ∑ d ∈ Finset.Icc 2 M, (K : ℝ) * (robustSolitonTau K R δ d *
          (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) := by
      have h := (Finset.sum_Icc_succ_top (a := 2) (b := M - 1) (by omega : 2 ≤ M - 1 + 1)
        (fun d => (K : ℝ) * (robustSolitonTau K R δ d *
          (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))))).symm
      rwa [show M - 1 + 1 = M by omega] at h
    rw [← full_choose_ratio_eq hL hLK (R := R)]
    have hdiff := sum_Icc_body_plus_tail hL hLK hM2 hML
    have hdom := phase1A_spike_dominates_tail hL hM2 hML hR0 hRL
      (Nat.lt_floor_add_one ((K : ℝ) / R)).le hlog
    calc (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) * ((K.choose (L + 1) : ℕ) : ℝ)
        ≤ (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
            (∑ d ∈ Finset.Icc 2 (M - 1), ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) +
              (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
                (((K - M).choose (L - 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ∑ d ∈ Finset.Icc 2 M, (K : ℝ) * (robustSolitonTau K R δ d *
            (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) := by
          rw [mul_add, ← tau_body_sum_eq (R := R) (δ := δ) hL (by omega : M - 1 + L ≤ K + 1)
            (by omega), ← tau_spike_term_eq (R := R) (δ := δ) hL hM2 (by omega) rfl, hstep]
      _ ≤ _ := by
          rw [ltReleaseProb, Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hML) fun d _ _ =>
            mul_nonneg hK0.le (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity))
  · rw [ltReleaseProb, Finset.mul_sum,
      tau_body_sum_eq (R := R) (δ := δ) hL (by omega) (by omega),
      sum_Icc_full_mul_choose hL hLK, full_choose_ratio_eq hL hLK]

/-! ### Phase 1B Release-Rate Lower Bound -/

/-- Falling-factorial product formula for `C(n - t, k) / C(n, k)`. -/
private theorem choose_sub_div_choose_eq_prod {n k t : ℕ} (ht : t + k ≤ n) :
    ((n - t).choose k : ℝ) / (n.choose k : ℝ) =
      ∏ a ∈ Finset.range t, (1 - (k : ℝ) / ((n - a : ℕ) : ℝ)) := by
  induction t with
  | zero =>
    have hc : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp [div_self hc]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep : (n - t - 1).choose k * (n - t) = (n - t).choose k * (n - t - k) := by
      have h := Nat.choose_mul_succ_eq (n - t - 1) k
      rwa [show n - t - 1 + 1 = n - t by omega] at h
    have hstepR : (((n - t - 1).choose k : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) =
        (((n - t).choose k : ℕ) : ℝ) * (((n - t : ℕ) : ℝ) - (k : ℝ)) := by
      have h : (((n - t - 1).choose k * (n - t) : ℕ) : ℝ) =
          (((n - t).choose k * (n - t - k) : ℕ) : ℝ) := by exact_mod_cast hstep
      push_cast [Nat.cast_sub (by omega : k ≤ n - t)] at h
      exact h
    have hnt0 : ((n - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcn0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [show n - (t + 1) = n - t - 1 by omega]
    field_simp [hnt0, hcn0]
    linarith

/-- Exact falling-factorial product formula for `C(n - t, k - 1) / C(n, k)` when `1 ≤ k, t` and
`k + t ≤ n + 1`. -/
private theorem choose_spike_ratio_eq {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hkt : k + t ≤ n + 1) :
    (((n - t).choose (k - 1) : ℕ) : ℝ) / (n.choose k : ℝ) =
      ((k : ℝ) / (n : ℝ)) *
        ∏ a ∈ Finset.range (t - 1), (1 - ((k - 1 : ℕ) : ℝ) / ((n - 1 - a : ℕ) : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) :=
    mul_choose_eq_choose_pred (by omega) hk
  have h2 := choose_sub_div_choose_eq_prod (n := n - 1) (k := k - 1) (t := t - 1) (by omega)
  rw [show n - 1 - (t - 1) = n - t by omega] at h2
  have hc1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (((n - 1).choose (k - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [← h2]
  field_simp [hn0.ne', hc1, hc2]
  linear_combination -((((n - t).choose (k - 1) : ℕ) : ℝ) * h1)

/-- Elementary bound `(16 / 81) ≤ exp (-4 / 3)`. -/
private theorem sixteen_div_81_le_exp_neg_four_thirds :
    (16 / 81 : ℝ) ≤ Real.exp (-(4 / 3 : ℝ)) := by
  have h3 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hpow : (2 / 3 : ℝ) ^ 4 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h3 4
  rw [← Real.exp_natCast_mul] at hpow
  norm_num at hpow
  exact hpow

private theorem phase1B_falling_prod_bound {K L M : ℕ} {R δ : ℝ}
    (hR0 : 0 < R) (h8RK : 8 * R ≤ (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ))
    (hM_le : (M : ℝ) ≤ (K : ℝ) / R) (hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ R) :
    (1 / 18 : ℝ) ≤ (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) *
      (1 - (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))) ^ (M - 2) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
  have hM2_le : ((M - 2 : ℕ) : ℝ) ≤ (K : ℝ) / R :=
    (by exact_mod_cast Nat.sub_le M 2 : ((M - 2 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le
  set x := (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))
  have hx_le : x ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases hL4 : (L : ℝ) ≤ R / 4
  · have hmul : ((M - 2 : ℕ) : ℝ) * x ≤ 2 / 7 :=
      (mul_le_mul hM2_le (div_le_div_of_nonneg_right hL4 (by positivity)) (by positivity)
        (by positivity)).trans_eq (by
          field_simp [hR0.ne', hK0.ne']
          ring)
    have hbern : (2 / 3 : ℝ) ≤ (1 - x) ^ (M - 2) := by
      linarith [one_sub_mul_le_pow_one_sub (M - 2) (x := x) (by positivity) (by linarith)]
    have hLR : (1 / 8 : ℝ) ≤ ((L : ℝ) / R) * Real.log (R / δ) := by
      have h := (div_le_iff₀ (by positivity : 0 < 8 * Real.log (R / δ))).mp hL_lo
      rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
      linarith
    nlinarith
  · push Not at hL4
    have hdiv : x / (1 - x) ≤ (R / ((7 / 8 : ℝ) * (K : ℝ))) / (6 / 7 : ℝ) :=
      div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hL_hi (by positivity))
        (by norm_num) (by linarith)
    have harg : ((M - 2 : ℕ) : ℝ) * (x / (1 - x)) ≤ 4 / 3 :=
      (mul_le_mul hM2_le hdiv (div_nonneg (by positivity) (by linarith)) (by positivity)).trans_eq
        (by
          field_simp [hR0.ne', hK0.ne']
          ring)
    have hpow_lb : (16 / 81 : ℝ) ≤ (1 - x) ^ (M - 2) := calc
      (16 / 81 : ℝ) ≤ Real.exp (-(4 / 3 : ℝ)) := sixteen_div_81_le_exp_neg_four_thirds
      _ ≤ Real.exp (-(((M - 2 : ℕ) : ℝ) * (x / (1 - x)))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-(x / (1 - x)))) ^ (M - 2) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      _ ≤ (1 - x) ^ (M - 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub (by linarith)) _
    have hLR : (1 / 4 : ℝ) < (L : ℝ) / R := (lt_div_iff₀ hR0).mpr (by linarith)
    have hLRlog : (2 : ℝ) ≤ ((L : ℝ) / R) * Real.log (R / δ) := by nlinarith
    nlinarith

/-- Coefficient lower bound `(2 / 3) * (L / R) * log (R / δ) ≤ spike prefix`. -/
private theorem phase1B_coef_le {K L M : ℕ} {R δ : ℝ} (hR0 : 0 < R) (hK2 : 2 ≤ K)
    (hM8 : 8 ≤ M) (hKR_lt : (K : ℝ) / R ≤ (M : ℝ) + 1) (hlog : 0 ≤ Real.log (R / δ)) :
    (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) ≤
      (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
        ((L : ℝ) / ((K - 1 : ℕ) : ℝ)) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMM : (2 / 3 : ℝ) * ((K : ℝ) / R) ^ 2 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
    have h2 : (8 / 9 : ℝ) * ((K : ℝ) / R) ≤ (M : ℝ) := by cast_linarith [hM8]
    have h0 : 0 ≤ (K : ℝ) / R := by positivity
    cast_nlinarith [hM8]
  have hdivK : (L : ℝ) / (K : ℝ) ≤ (L : ℝ) / ((K - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg L) (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast Nat.sub_le K 1)
  rw [show (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) =
    (R * Real.log (R / δ) / (K : ℝ)) * ((2 / 3 : ℝ) * ((K : ℝ) / R) ^ 2) *
      ((L : ℝ) / (K : ℝ)) by field_simp [hR0.ne', hK0.ne']]
  have hpre : 0 ≤ R * Real.log (R / δ) / (K : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM hpre) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hdivK (mul_nonneg hpre (by nlinarith)))

/-- From `0 < R`, `0 < δ`, and `8 ≤ log (R / δ)`, deduce `δ < R`. -/
private theorem lt_of_log_ge_eight {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hlog : 8 ≤ Real.log (R / δ)) : δ < R := by
  by_contra hle
  linarith [Real.log_nonpos (div_pos hR hδ).le ((div_le_one hδ).mpr (not_lt.mp hle))]

/-- **Phase 1B release lower bound**: for `L ∈ [R / (8 * log (R / δ)), R]` under `8 ≤ R`,
`8 * R ≤ K`, `8 ≤ log (R / δ)`, the spike guarantees `K * β * q(L) ≥ 1 + 1 / 18`. -/
theorem robustSoliton_release_ge_phase1B {K L : ℕ} {R δ : ℝ}
    (hδ : 0 < δ) (hR8 : 8 ≤ R) (h8RK : 8 * R ≤ (K : ℝ))
    (hlog : 8 ≤ Real.log (R / δ))
    (hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ)) (hL_hi : (L : ℝ) ≤ R) :
    1 + (1 : ℝ) / 18 ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L := by
  have hR0 : 0 < R := by linarith only [hR8]
  have hδR : δ < R := lt_of_log_ge_eight hR0 hδ hlog
  have hL : 1 ≤ L := Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hR0 (by linarith only [hlog])) hL_lo)
  have hLK : L ≤ K - 1 := Nat.le_sub_one_of_lt (by cast_linarith [hL_hi, hR8, h8RK])
  rw [robustSoliton_release_decomp hL hLK hδ hδR]
  set M := ⌊(K : ℝ) / R⌋₊
  have hK0 : (0 : ℝ) < (K : ℝ) := by linarith only [hR8, h8RK]
  have hM8 : 8 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h8RK))
  have hM_le : (M : ℝ) ≤ (K : ℝ) / R := Nat.floor_le (by positivity)
  have h8MK : 8 * (M : ℝ) ≤ (K : ℝ) := by nlinarith [div_mul_cancel₀ (K : ℝ) hR0.ne']
  have hML : M + L ≤ K + 1 := Nat.le_succ_of_le (by cast_linarith [h8MK, hL_hi, h8RK, hR8])
  have hKM78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : M ≤ K)]
    linarith only [h8MK]
  have h4 := choose_spike_ratio_eq (n := K - 1) (k := L) (t := M - 1) hL (by omega) (by omega)
  simp only [show K - 1 - (M - 1) = K - M by omega, show M - 1 - 1 = M - 2 by omega,
    show ∀ a, K - 1 - 1 - a = K - 2 - a from fun a => by omega] at h4
  have hlog0 : 0 ≤ Real.log (R / δ) := (by norm_num : (0 : ℝ) ≤ 8).trans hlog
  have hM1_0 : 0 ≤ (M : ℝ) - 1 := by cast_linarith [hM8]
  have hpre0 : 0 ≤ (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
      ((L : ℝ) / ((K - 1 : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hR0.le hlog0) hK0.le)
      (mul_nonneg (Nat.cast_nonneg M) hM1_0)) (div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg _))
  refine add_le_add le_rfl (calc (1 / 18 : ℝ)
      ≤ _ := phase1B_falling_prod_bound hR0 h8RK hlog hM_le hL_lo hL_hi
    _ ≤ _ := mul_le_mul_of_nonneg_right (phase1B_coef_le (L := L) hR0 (by omega) hM8
        (Nat.lt_floor_add_one _).le hlog0)
      (pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by linarith only [hL_hi, h8RK, hR8]))) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_one_sub_le_falling_prod (K := K) (off := 2) (n := M - 2)
        (Nat.cast_nonneg (L - 1)) (by exact_mod_cast Nat.sub_le L 1)
        (by positivity : (0 : ℝ) < (7 / 8 : ℝ) * (K : ℝ)) (by linarith only [hL_hi, h8RK, hR8])
        fun a ha => hKM78.trans (by
          have := Finset.mem_range.mp ha
          exact_mod_cast (by omega : K - M ≤ K - 2 - a)))
        hpre0
    _ = (K : ℝ) * (robustSolitonTau K R δ M *
          (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) := by
      have hcL : (((K - 1).choose L : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [tau_spike_term_eq (R := R) (δ := δ) hL (by omega) hML rfl,
        Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [show (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
          ((M : ℝ) * ((M : ℝ) - 1) * Real.log (R / δ) * (((K - M).choose (L - 1) : ℕ) : ℝ)) =
          (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
            ((((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 1).choose L : ℕ) : ℝ)) by
        field_simp [hK0.ne', hcL], h4]
      ring
    _ ≤ _ := by
      rw [ltReleaseProb, Finset.mul_sum]
      exact Finset.single_le_sum (f := fun d => (K : ℝ) * (robustSolitonTau K R δ d *
          (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))))
        (fun d _ =>
          mul_nonneg hK0.le (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity)))
        (show M ∈ Finset.Icc 2 (K - L + 1) from Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-! ### Phase 2 Cumulative Coverage Lower Bound -/

/-- Spike coverage contribution is at least `log (R / δ) - 3 / 4`. -/
private theorem cov_spike_term_ge {K L M : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hML : M + L ≤ K + 1) (hR8 : 8 ≤ R) (hK0 : (0 : ℝ) < (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ))
    (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4) (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ)))
    (hKL78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - L : ℕ) : ℝ))
    (hM_ge : (K : ℝ) / R - 1 ≤ (M : ℝ)) (hM_le : (M : ℝ) ≤ (K : ℝ) / R) :
    Real.log (R / δ) - 3 / 4 ≤
      (R * Real.log (R / δ)) * ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have hlog0 : 0 ≤ Real.log (R / δ) := by linarith
  rw [choose_spike_ratio_eq (n := K) (k := M) (t := L) hM1 hL hML]
  have hRM : 1 - R / (K : ℝ) ≤ R * (M : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK0]
    nlinarith [mul_le_mul_of_nonneg_left hM_ge hR0.le, mul_div_cancel₀ (K : ℝ) hR0.ne',
      div_mul_cancel₀ R hK0.ne']
  have hprod_ge : 1 - (8 / 7 : ℝ) * ((L : ℝ) / R) ≤
      ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ)) := by
    have hpow := pow_one_sub_le_falling_prod (K := K) (off := 1) (n := L - 1)
      (Nat.cast_nonneg (M - 1)) ((by exact_mod_cast Nat.sub_le M 1 :
        ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans hM_le) (by positivity : (0 : ℝ) < (7 / 8 : ℝ) * (K : ℝ))
      ((div_le_div_of_nonneg_left hK0.le (by norm_num : (0 : ℝ) < 8) hR8).trans (by nlinarith))
      fun a ha => hKL78.trans (by
        have := Finset.mem_range.mp ha
        exact_mod_cast (by omega : K - L ≤ K - 1 - a))
    rw [show ((K : ℝ) / R) / ((7 / 8 : ℝ) * (K : ℝ)) = (8 / 7 : ℝ) / R by
      field_simp [hR0.ne', hK0.ne']] at hpow
    have hLsub : 0 ≤ (8 / 7 : ℝ) * ((L : ℝ) / R) - ((L - 1 : ℕ) : ℝ) * ((8 / 7 : ℝ) / R) := by
      rw [show (8 / 7 : ℝ) * ((L : ℝ) / R) = (L : ℝ) * ((8 / 7 : ℝ) / R) by ring, sub_nonneg]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) (by positivity)
    linarith [one_sub_mul_le_pow_one_sub (L - 1) (x := (8 / 7 : ℝ) / R) (by positivity)
      ((div_le_one hR0).mpr (by linarith))]
  have hLR_log : (L : ℝ) / R * Real.log (R / δ) ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * Real.log (R / δ))).mp hL_hi
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    linarith
  have hRK_err : (R / (K : ℝ)) * Real.log (R / δ) ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    linarith
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hRM hlog0) hprod_ge
    (by nlinarith [div_nonneg (Nat.cast_nonneg L) hR0.le]) (mul_nonneg (by positivity) hlog0)
  have hnonneg : 0 ≤ (8 / 7 : ℝ) * (R / (K : ℝ)) * ((L : ℝ) / R) * Real.log (R / δ) := by
    positivity
  linarith [show R * Real.log (R / δ) * ((M : ℝ) / (K : ℝ) *
    ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ))) =
    (R * (M : ℝ) / (K : ℝ)) * Real.log (R / δ) *
      ∏ a ∈ Finset.range (L - 1), (1 - ((M - 1 : ℕ) : ℝ) / ((K - 1 - a : ℕ) : ℝ)) by ring]

/-- **Phase 2 cumulative coverage lower bound**: at `L ≤ R / (4 * log (R / δ))`, combining the
ideal-Soliton tail `log (K / L)` and the Robust Soliton spike `τ(⌊K / R⌋₊)` yields
`K * β * ltCoverageProb K (robustSoliton K R δ) L ≥ log (K / L) + log (R / δ) - 3 / 4`. -/
theorem robustSoliton_cov_sum_ge {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hδ : 0 < δ) (hlog : 8 ≤ Real.log (R / δ))
    (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ))) :
    Real.log ((K : ℝ) / (L : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) L := by
  have hR8 : 8 ≤ R := by
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * Real.log (R / δ))).mp
      ((by exact_mod_cast hL : (1 : ℝ) ≤ (L : ℝ)).trans hL_hi)]
  have hR0 : 0 < R := by linarith
  have hδR : δ < R := lt_of_log_ge_eight hR0 hδ hlog
  have hK0 : (0 : ℝ) < (K : ℝ) := by nlinarith
  have h32RK : 32 * R ≤ (K : ℝ) := by nlinarith
  have hLR : (L : ℝ) ≤ R := hL_hi.trans (div_le_self hR0.le (by linarith))
  have hLK : L ≤ K := by cast_linarith [hLR, h32RK]
  have hKL78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - L : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLK]
    linarith
  have hβ0 : robustSolitonNorm K R δ ≠ 0 := by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  rw [ltCoverageProb, robustSolitonNorm_mul_sum hβ0, ← ltCoverageProb, ← ltCoverageProb,
    idealSoliton_cov_sum_eq hL hLK]
  set M := ⌊(K : ℝ) / R⌋₊
  have hM32 : 32 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h32RK))
  have hM_le : (M : ℝ) ≤ (K : ℝ) / R := Nat.floor_le (by positivity)
  have hML : M + L ≤ K + 1 := Nat.le_succ_of_le (by
    cast_linarith [hM_le.trans (div_le_div_of_nonneg_left hK0.le (by norm_num) hR8), hLR])
  have hsp_ge := cov_spike_term_ge hL (by omega) hML hR8 hK0 hlog hRK_log hL_hi hKL78
    (by linarith [Nat.lt_floor_add_one ((K : ℝ) / R)]) hM_le
  have hsp_le : (K : ℝ) * (robustSolitonTau K R δ M *
      ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ))) ≤
      (K : ℝ) * ltCoverageProb K (robustSolitonTau K R δ) L := by
    rw [ltCoverageProb, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun d => (K : ℝ) * (robustSolitonTau K R δ d *
        ((((K - L).choose (d - 1) : ℕ) : ℝ) / (K.choose d : ℝ))))
      (fun d _ => mul_nonneg hK0.le (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity)))
      (show M ∈ Finset.Icc 1 (K - L + 1) from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [tau_spike_apply (by omega) (by omega) rfl] at hsp_le
  have heq : (R * Real.log (R / δ)) * ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) =
      (K : ℝ) * (R * Real.log (R / δ) / (K : ℝ) *
        ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ))) := by field_simp [hK0.ne']
  linarith [log_div_le_sum_inv hL hLK]

end Cslib.Code.LTCodes
