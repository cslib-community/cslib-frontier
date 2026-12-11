/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments
public import CslibFrontier.Foundations.BooleanAnalysis.PeresSharpGlobal
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Defs.Filter
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact asymptotic constant `2 / π` in Peres's theorem for linear threshold functions

This module combines the block-partition moment estimates (`PeresBlockMoments`), the 1D
Berry–Esseen theorem for finite Rademacher sums (`RademacherBerryEsseen`), and the sharp global
Peres bound (`PeresSharpGlobal`) to establish the exact asymptotic constant `2 / π` for the noise
sensitivity of linear threshold functions [Peres2004], [ODonnell2014], [Servedio2007],
[Hoeffding1963], [Erdos1945].

## Main results

* `Cslib.BitString.noiseSensitivity_inv_le_of_regular`: multiplicative-error regularity bound for
  tie-free `η`-regular linear threshold functions at `δ = 1 / m`.
* `Cslib.BitString.noiseSensitivity_le_criticalIndex_dichotomy`: Servedio critical-index dichotomy
  splitting a general linear threshold function into an `η`-regular tail and a head analyzed by
  Hoeffding's inequality and Erdős–Littlewood–Offord anti-concentration.
* `Cslib.BitString.IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add`: explicit quantitative bound
  `NS_δ[f] ≤ (2 / π) √δ + 4000 δ ^ (2 / 3) (log (e / δ)) ^ (1 / 3)` for all `0 < δ ≤ 1 / 2`.
* `Cslib.BitString.IsPTF.eventually_noiseSensitivity_le_two_div_pi_add`: uniform `ε`–`δ` upper
  bound `NS_δ[f] ≤ (2 / π + ε) √δ` for small `δ > 0`.
* `Cslib.BitString.two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt`: matching lower bound
  `2 / π ≤ sup_f NS_δ[f] / √δ` from odd majority functions.
* `Cslib.BitString.tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt`: exact asymptotic limit
  `lim_{δ → 0⁺} sup_{f ∈ LTF} NS_δ[f] / √δ = 2 / π`.

## References

* [P. Erdős, *On a lemma of Littlewood and Offord*][Erdos1945]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
* [R. A. Servedio, *Every linear threshold function has a low-weight approximator*][Servedio2007]
-/

public section

namespace Cslib.BitString

open Finset Function Filter MeasureTheory Topology
open scoped BigOperators

/-! ### Part A: Multiplicative-error regularity bound (Theorem 4.6) -/

/-- Discrete summation by parts for `binomWeight m`. -/
private theorem abel_sum_binomWeight (m L : ℕ) (a : ℕ → ℝ) :
    binomWeight m 1 * a 0 +
        ∑ ℓ ∈ Finset.Icc 1 L, (binomWeight m (ℓ + 1) - binomWeight m ℓ) * a ℓ =
      binomWeight m (L + 1) * a L +
        ∑ ℓ ∈ Finset.Icc 1 L, binomWeight m ℓ * (a (ℓ - 1) - a ℓ) := by
  induction L with
  | zero => simp only [show Finset.Icc 1 0 = ∅ by decide, sum_empty, add_zero, zero_add]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot, sum_insert hnot, Nat.add_sub_cancel]; linarith

/-- Telescoping sum of differences of `binomWeight m` over `Icc p q`. -/
private theorem sum_sub_binomWeight (m : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ ℓ ∈ Finset.Icc p q, (binomWeight m (ℓ + 1) - binomWeight m ℓ) =
      binomWeight m (q + 1) - binomWeight m p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq; clear hpq
  induction d with
  | zero => simp only [add_zero, Icc_self, sum_singleton]
  | succ k ih =>
    have hIcc : Finset.Icc p (p + (k + 1)) = insert (p + k + 1) (Finset.Icc p (p + k)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnot : p + k + 1 ∉ Finset.Icc p (p + k) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot, ih, show p + (k + 1) = p + k + 1 by omega]; ring

/-- Step-width-2 Riemann sum bound: for `β > 0`, `c ≥ 0`, and `K : ℕ`,
`∑_{j=0}^{K-1} exp (-β (c + 2 j + 2) ^ 2) ≤ (1 / 2) * ∫_{Ioi 0} exp (-β x ^ 2) = √(π / β) / 4`. -/
private theorem sum_exp_neg_mul_sq_step_two_le {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (K : ℕ) :
    ∑ j ∈ Finset.range K, Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2)) ≤ √(Real.pi / β) / 4 := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-(β * x ^ 2))) := by fun_prop
  have hstep (j : ℕ) : Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2)) ≤
      (1 / 2) * ∫ x in (c + 2 * (j : ℝ))..(c + 2 * (j : ℝ) + 2), Real.exp (-(β * x ^ 2)) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : c + 2 * (j : ℝ) ≤ c + 2 * (j : ℝ) + 2)
      (intervalIntegrable_const (c := Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2))))
      (hcont.intervalIntegrable _ _) fun x hx =>
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]) hx.2 2) hβ.le))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  have htelesc : ∑ j ∈ Finset.range K,
      ∫ x in (c + 2 * (j : ℝ))..(c + 2 * (j : ℝ) + 2), Real.exp (-(β * x ^ 2)) =
      ∫ x in c..(c + 2 * (K : ℝ)), Real.exp (-(β * x ^ 2)) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, show c + 2 * ((k + 1 : ℕ) : ℝ) = c + 2 * (k : ℝ) + 2 by
        push_cast; ring]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hint_le : ∫ x in c..(c + 2 * (K : ℝ)), Real.exp (-(β * x ^ 2)) ≤ √(Real.pi / β) / 2 := by
    rw [← show ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(β * x ^ 2)) = √(Real.pi / β) / 2 by
      simpa only [neg_mul] using integral_gaussian_Ioi β,
      intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) K])]
    exact setIntegral_mono_set
      (by simpa only [neg_mul] using (integrable_exp_neg_mul_sq hβ).integrableOn (s := Set.Ioi 0))
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hc)))
  refine (sum_le_sum fun j _ => hstep j).trans ?_
  rw [← mul_sum, htelesc]
  linarith [mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Reindexing step-2 Gaussian tail sum over `Icc 1 N` to `range N`. -/
private theorem sum_exp_neg_mul_sq_rev_Icc_le {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (N : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 N, Real.exp (-(β * (c + 2 * ((N - ℓ : ℕ) : ℝ) + 2) ^ 2)) ≤
      √(Real.pi / β) / 4 := by
  have hbij : ∑ ℓ ∈ Finset.Icc 1 N, Real.exp (-(β * (c + 2 * ((N - ℓ : ℕ) : ℝ) + 2) ^ 2)) =
      ∑ j ∈ Finset.range N, Real.exp (-(β * (c + 2 * (j : ℝ) + 2) ^ 2)) :=
    Finset.sum_nbij (fun ℓ => N - ℓ)
      (fun ℓ hℓ => mem_range.2 (by have := mem_Icc.1 hℓ; omega))
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h => by
        dsimp only at h
        have := mem_Icc.1 (mem_coe.1 hℓ₁); have := mem_Icc.1 (mem_coe.1 hℓ₂); omega)
      (fun j hj => ⟨N - j, mem_coe.2 (mem_Icc.2 (by have := mem_range.1 (mem_coe.1 hj); omega)),
        by dsimp only; have := mem_range.1 (mem_coe.1 hj); omega⟩)
      (fun _ _ => rfl)
  exact hbij ▸ sum_exp_neg_mul_sq_step_two_le hβ hc N

/-- Main Abel-sum bound for `gaussianErf (gam * (m - 2 ℓ))` weighted by increments of
`binomWeight m`. -/
private theorem abel_sum_gaussianErf_le {m : ℕ} (hm : 2 ≤ m) {gam : ℝ} (hgam : 0 < gam) :
    let L := (m - 1) / 2
    let β := 1 / (2 * (m : ℝ)) + gam ^ 2
    binomWeight m 1 * gaussianErf (gam * m) +
        ∑ ℓ ∈ Finset.Icc 1 L, (binomWeight m (ℓ + 1) - binomWeight m ℓ) *
          gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) ≤
      binomWeight m (L + 1) * (gam / √β + 6 * gam / √Real.pi) := by
  intro L β
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hβ_pos : 0 < β := by positivity
  have hp_nonneg : 0 ≤ binomWeight m (L + 1) := by simp only [binomWeight]; positivity
  let a : ℕ → ℝ := fun ℓ => gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ))
  rw [← show a 0 = gaussianErf (gam * m) by simp only [a, mul_zero, Nat.sub_zero],
    abel_sum_binomWeight m L a]
  have hdiff (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) :
      binomWeight m ℓ * (a (ℓ - 1) - a ℓ) ≤
        binomWeight m (L + 1) * (4 * gam / √Real.pi) * Real.exp (-(β * ((m : ℝ) - 2 * ℓ) ^ 2)) := by
    have hℓ1 : 1 ≤ ℓ := (mem_Icc.1 hℓ).1; have hℓL : ℓ ≤ L := (mem_Icc.1 hℓ).2
    have h2ℓ : 2 * ℓ ≤ m := by omega
    have hstep_nat : m - 2 * (ℓ - 1) = (m - 2 * ℓ) + 2 := by omega
    have hcast : ((m - 2 * ℓ : ℕ) : ℝ) = (m : ℝ) - 2 * ℓ := by
      rw [Nat.cast_sub h2ℓ, Nat.cast_mul, Nat.cast_ofNat]
    have ha_sub : a (ℓ - 1) - a ℓ ≤
        4 * gam / √Real.pi * Real.exp (-(gam ^ 2 * ((m : ℝ) - 2 * ℓ) ^ 2)) := by
      have h := gaussianErf_sub_le (a := gam * ((m - 2 * ℓ : ℕ) : ℝ))
        (b := gam * ((m - 2 * (ℓ - 1) : ℕ) : ℝ)) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m - 2 * ℓ ≤ m - 2 * (ℓ - 1)))
          hgam.le)
      simp only [a]; rw [hstep_nat, Nat.cast_add, Nat.cast_ofNat, hcast] at h ⊢
      exact h.trans_eq (by rw [mul_pow]; ring)
    have ha_sub_nn : 0 ≤ a (ℓ - 1) - a ℓ := sub_nonneg.2 (gaussianErf_mono
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : m - 2 * ℓ ≤ m - 2 * (ℓ - 1)))
        hgam.le))
    refine (mul_le_mul (binomWeight_le_mid_mul_exp hm hℓ1 hℓL) ha_sub ha_sub_nn
      (by positivity)).trans_eq ?_
    rw [show binomWeight m (L + 1) * Real.exp (-(((m : ℝ) - 2 * ℓ) ^ 2 / (2 * m))) *
        (4 * gam / √Real.pi * Real.exp (-(gam ^ 2 * ((m : ℝ) - 2 * ℓ) ^ 2))) =
        binomWeight m (L + 1) * (4 * gam / √Real.pi) *
          (Real.exp (-(((m : ℝ) - 2 * ℓ) ^ 2 / (2 * m))) *
            Real.exp (-(gam ^ 2 * ((m : ℝ) - 2 * ℓ) ^ 2))) by ring, ← Real.exp_add]
    congr 2; dsimp only [β]; ring
  have hsum_le : ∑ ℓ ∈ Finset.Icc 1 L, binomWeight m ℓ * (a (ℓ - 1) - a ℓ) ≤
      binomWeight m (L + 1) * (4 * gam / √Real.pi) *
        ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-(β * ((m : ℝ) - 2 * ℓ) ^ 2)) := by
    rw [mul_sum]; exact sum_le_sum hdiff
  have hcoef : (4 * gam / √Real.pi) * (√(Real.pi / β) / 4) = gam / √β := by
    rw [Real.sqrt_div Real.pi_pos.le, div_mul_div_comm, ← mul_div_assoc, div_right_comm,
      show 4 * gam * √Real.pi = gam * (√Real.pi * 4) by ring,
      mul_div_cancel_right₀ _ (by positivity)]
  have htail_and_aL : a L + (4 * gam / √Real.pi) *
      ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-(β * ((m : ℝ) - 2 * ℓ) ^ 2)) ≤
      gam / √β + 6 * gam / √Real.pi := by
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hL : L = r - 1 := by dsimp only [L]; omega
      have htail : ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-(β * ((2 * r : ℕ) - 2 * (ℓ : ℝ)) ^ 2)) ≤
          √(Real.pi / β) / 4 := by
        refine (sum_congr rfl fun ℓ hℓ => ?_).trans_le
          (sum_exp_neg_mul_sq_rev_Icc_le hβ_pos le_rfl L)
        have hℓm := mem_Icc.1 hℓ; congr 2
        rw [Nat.cast_sub hℓm.2]; push_cast [hL, Nat.cast_sub (show 1 ≤ r by omega)]; ring
      have haL : a L ≤ 4 * gam / √Real.pi := by
        have hmL : 2 * r - 2 * L = 2 := by omega
        simp only [a, hmL, Nat.cast_ofNat]
        exact (gaussianErf_le_two_div_sqrt_pi_mul (x := gam * 2) (by positivity)).trans_eq (by ring)
      have hmul := (mul_le_mul_of_nonneg_left htail
        (by positivity : 0 ≤ 4 * gam / √Real.pi)).trans_eq hcoef
      linarith [show (0 : ℝ) ≤ gam / √Real.pi by positivity,
        show 4 * gam / √Real.pi = 4 * (gam / √Real.pi) by ring,
        show 6 * gam / √Real.pi = 6 * (gam / √Real.pi) by ring]
    · have hL : L = r := by dsimp only [L]; omega
      have hL1 : 1 ≤ L := by omega
      have htail : ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-(β * ((2 * r + 1 : ℕ) - 2 * (ℓ : ℝ)) ^ 2)) ≤
          1 + √(Real.pi / β) / 4 := by
        rw [show Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) by
            ext j; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp only [mem_Icc]; omega)]
        refine add_le_add
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ_pos.le (sq_nonneg _)))) ?_
        refine (sum_congr rfl fun ℓ hℓ => ?_).trans_le
          (sum_exp_neg_mul_sq_rev_Icc_le hβ_pos zero_le_one (L - 1))
        have hℓm := mem_Icc.1 hℓ; congr 2
        rw [Nat.cast_sub hℓm.2, Nat.cast_sub hL1]; push_cast [hL]; ring
      have haL : a L ≤ 2 * gam / √Real.pi := by
        have hmL : 2 * r + 1 - 2 * L = 1 := by omega
        simp only [a, hmL, Nat.cast_one, mul_one]
        exact (gaussianErf_le_two_div_sqrt_pi_mul hgam.le).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4 * gam / √Real.pi)
      rw [mul_add, mul_one, hcoef] at hmul
      linarith [show 2 * gam / √Real.pi + 4 * gam / √Real.pi = 6 * gam / √Real.pi by ring]
  calc binomWeight m (L + 1) * a L + ∑ ℓ ∈ Finset.Icc 1 L, binomWeight m ℓ * (a (ℓ - 1) - a ℓ)
      ≤ binomWeight m (L + 1) * (a L + (4 * gam / √Real.pi) *
          ∑ ℓ ∈ Finset.Icc 1 L, Real.exp (-(β * ((m : ℝ) - 2 * ℓ) ^ 2))) := by
        rw [mul_add, ← mul_assoc]; exact add_le_add le_rfl hsum_le
    _ ≤ binomWeight m (L + 1) * (gam / √β + 6 * gam / √Real.pi) :=
        mul_le_mul_of_nonneg_left htail_and_aL hp_nonneg

/-- Uniform Berry–Esseen / Chebyshev / Jensen bound on `chainCrossingProb` for normalized weights
(`∑ a' i ^ 2 = m`, `∑ a' i ^ 4 ≤ η ^ 2 * m ^ 2`) in the central range `ℓ ∈ Icc ℓmin L`. -/
private theorem chainCrossingProb_le_of_normalized
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a' : ι → ℝ} {θ' η lam : ℝ} {m bmax ℓ : ℕ}
    (hm : 16 ≤ m) (hb2 : bmax ≤ m / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (ha'_sq : ∑ i, a' i ^ 2 = m) (ha'_four : ∑ i, a' i ^ 4 ≤ η ^ 2 * (m : ℝ) ^ 2)
    (hℓ_lo : (m - bmax + 1) / 2 ≤ ℓ) (hℓ_hi : ℓ ≤ (m - 1) / 2) :
    let v0 : ℝ := (1 - lam) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    let gam : ℝ := 1 / √(Real.pi * v0)
    chainCrossingProb a' θ' m ℓ ≤
      gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) +
        (48 * m + 2 * η ^ 2 * bmax * m) /
          (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
        60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) := by
  intro v0 gam
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpi_sub : 0 < 1 - 2 / Real.pi := by
    rw [sub_pos, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hmb : (0 : ℝ) < (m : ℝ) - bmax := sub_pos.2 (by exact_mod_cast (show bmax < m by omega))
  have hv0_pos : 0 < v0 := mul_pos (mul_pos (sub_pos.2 hlam1) hpi_sub) hmb
  have h2ℓ : 2 * ℓ ≤ m := by omega
  have hbm_le : ((m - 2 * ℓ : ℕ) : ℝ) ≤ bmax := by exact_mod_cast (show m - 2 * ℓ ≤ bmax by omega)
  have h2ℓ_ge : (m : ℝ) - bmax ≤ (2 * ℓ : ℝ) := by
    have : (m : ℝ) ≤ (2 * ℓ : ℝ) + bmax := by exact_mod_cast (show m ≤ 2 * ℓ + bmax by omega)
    linarith
  rw [chainCrossingProb_eq_expect_rademacher a' θ' h2ℓ]
  let Ω := (ι → Bool) × (ι → Fin m)
  let V : Ω → ℝ := fun p => blockPairDiffSqSum a' p.1 p.2 ℓ h2ℓ
  let B : Ω → ℝ := fun p => blockMidSum a' p.1 p.2 ℓ
  let D : Ω → Fin ℓ → ℝ := fun p r => blockPairDiff a' p.1 p.2 ℓ h2ℓ r
  let inner : Ω → ℝ := fun p =>
    𝔼 ε : Fin ℓ → Bool, if |∑ r : Fin ℓ, signVal (ε r) * D p r - θ'| < B p then (1 : ℝ) else 0
  have hB_nn (p : Ω) : 0 ≤ B p := sum_nonneg fun _ _ => abs_nonneg _
  have hD_nn (p : Ω) (r : Fin ℓ) : 0 ≤ D p r := abs_nonneg _
  have hpt (p : Ω) : inner p ≤ (if V p < v0 then (1 : ℝ) else 0) +
      gaussianErf (B p / √(2 * v0)) + 60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ) := by
    by_cases hVp : V p < v0
    · have h1 : inner p ≤ 1 := expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
      have h2 : 0 ≤ gaussianErf (B p / √(2 * v0)) :=
        gaussianErf_nonneg (div_nonneg (hB_nn p) (Real.sqrt_nonneg _))
      have h3 : 0 ≤ 60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun r _ => pow_nonneg (hD_nn p r) 3))
          (Real.rpow_nonneg hv0_pos.le _)
      simp only [hVp, ite_true]; linarith
    · have hv_le : v0 ≤ V p := not_lt.1 hVp
      have hbe := rademacher_abs_sub_lt_le_gaussianErf (D := D p) (hD_nn p)
        (lt_of_lt_of_le hv0_pos hv_le) θ' (hB_nn p)
      have herf_le : gaussianErf (B p / √(2 * V p)) ≤ gaussianErf (B p / √(2 * v0)) :=
        gaussianErf_mono (div_le_div_of_nonneg_left (hB_nn p) (Real.sqrt_pos.2 (by linarith))
          (Real.sqrt_le_sqrt (by linarith)))
      have hcube_le : 60 * (∑ r : Fin ℓ, D p r ^ 3) / V p ^ (3 / 2 : ℝ) ≤
          60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
          (sum_nonneg fun r _ => pow_nonneg (hD_nn p r) 3))
          (Real.rpow_pos_of_pos hv0_pos _) (Real.rpow_le_rpow hv0_pos.le hv_le (by norm_num))
      simp only [hVp, ite_false, zero_add]; exact hbe.trans (add_le_add herf_le hcube_le)
  have hcheb : (𝔼 p : Ω, if V p < v0 then (1 : ℝ) else 0) ≤
      (48 * m + 2 * η ^ 2 * bmax * m) /
        (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) := by
    set μ : ℝ := 𝔼 q : Ω, V q
    have hμ_ge : (1 - 2 / Real.pi) * ((m : ℝ) - bmax) ≤ μ := by
      have h := le_expect_blockPairDiffSqSum (by omega) h2ℓ ha'_sq
      rw [← Fintype.expect_prod_type (fun q : Ω => V q)] at h
      exact (mul_le_mul_of_nonneg_left h2ℓ_ge hpi_sub.le).trans h
    set Δ : ℝ := lam * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    have hΔ_pos : 0 < Δ := mul_pos (mul_pos hlam0 hpi_sub) hmb
    have hgap : Δ ≤ μ - v0 := by dsimp only [Δ, v0]; linarith
    have hind_le (p : Ω) : (if V p < v0 then (1 : ℝ) else 0) ≤ (V p - μ) ^ 2 / Δ ^ 2 := by
      split_ifs with hp
      · rw [one_le_div (sq_pos_of_pos hΔ_pos)]; nlinarith
      · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hvar_le : 𝔼 p : Ω, (V p - μ) ^ 2 ≤ 48 * m + 2 * η ^ 2 * bmax * m := by
      refine (variance_blockPairDiffSqSum_le (by omega) h2ℓ ha'_sq).trans ?_
      have h1 := mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbm_le zero_le_two) hmpos.le) ha'_four
        (sum_nonneg fun _ _ => by positivity) (by positivity)
      have h2 : 2 * (bmax : ℝ) / m * (η ^ 2 * (m : ℝ) ^ 2) = 2 * η ^ 2 * bmax * m := by
        field_simp
      linarith
    refine (expect_le_expect fun p _ => hind_le p).trans ?_
    rw [← Finset.expect_div]
    exact (div_le_div_of_nonneg_right hvar_le (sq_nonneg Δ)).trans_eq (by dsimp only [Δ]; ring)
  have hjensen : (𝔼 p : Ω, gaussianErf (B p / √(2 * v0))) ≤
      gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) := by
    have h1 := expect_gaussianErf_le (fun p : Ω => B p / √(2 * v0))
      fun p => div_nonneg (hB_nn p) (Real.sqrt_nonneg _)
    rw [← Finset.expect_div] at h1; refine h1.trans (gaussianErf_mono ?_)
    have hB_exp : (𝔼 p : Ω, B p) ≤ ((m - 2 * ℓ : ℕ) : ℝ) * √(2 / Real.pi) := by
      rw [Fintype.expect_prod_type]; exact expect_blockMidSum_le (by omega) h2ℓ ha'_sq
    have hratio : √(2 / Real.pi) / √(2 * v0) = gam := by
      rw [← Real.sqrt_div (by positivity),
        show 2 / Real.pi / (2 * v0) = 1 / (Real.pi * v0) by field_simp,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact (div_le_div_of_nonneg_right hB_exp (Real.sqrt_nonneg _)).trans_eq
      (by rw [mul_div_assoc, hratio, mul_comm])
  have hthird : (𝔼 p : Ω, 60 * (∑ r : Fin ℓ, D p r ^ 3) / v0 ^ (3 / 2 : ℝ)) ≤
      60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) := by
    rw [← Finset.expect_div, ← mul_expect]
    have h3 := expect_sum_blockPairDiff_pow_three_le (by omega) h2ℓ ha'_sq
    rw [← Fintype.expect_prod_type (fun p : Ω => ∑ r : Fin ℓ, D p r ^ 3)] at h3
    have h4 : (∑ i, a' i ^ 4) / m ≤ η ^ 2 * m := (div_le_iff₀ hmpos).2 (by linarith)
    have h5 := h3.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith : 3 + (∑ i, a' i ^ 4) / m ≤ 3 + η ^ 2 * m)) hmpos.le)
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hv0_pos.le _)
  rw [← Fintype.expect_prod_type inner]
  refine (expect_le_expect fun p _ => hpt p).trans ?_
  rw [expect_add_distrib, expect_add_distrib]; linarith

/-- Rescaling an `η`-regular LTF to `∑ a' i ^ 2 = m` yields `∑ a' i ^ 4 ≤ η ^ 2 * m ^ 2`. -/
private theorem regular_weights_normalize
    {ι : Type*} [Fintype ι] {g : (ι → Bool) → Bool} {a : ι → ℝ} {θ η : ℝ} {m : ℕ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ))
    (ha_pos : 0 < ∑ i, a i ^ 2)
    (hreg : ∀ i, |a i| ≤ η * √(∑ j, a j ^ 2)) (hm : 1 ≤ m) :
    ∃ (a' : ι → ℝ) (θ' : ℝ),
      (∀ x, 0 < signVal (g x) * (∑ i, a' i * signVal (x i) - θ')) ∧
      ∑ i, a' i ^ 2 = m ∧ ∑ i, a' i ^ 4 ≤ η ^ 2 * (m : ℝ) ^ 2 := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  let s : ℝ := √(m : ℝ) / √(∑ j, a j ^ 2)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  refine ⟨fun i => s * a i, s * θ, fun x => ?_, ?_, ?_⟩
  · rw [show ∑ i, s * a i * signVal (x i) - s * θ = s * (∑ i, a i * signVal (x i) - θ) by
      simp only [mul_assoc, ← mul_sum, ← mul_sub], ← mul_assoc, mul_comm (signVal (g x)) s,
      mul_assoc]
    exact mul_pos hs_pos (hg x)
  · simp only [mul_pow, ← mul_sum, s, div_pow, Real.sq_sqrt hmpos.le, Real.sq_sqrt ha_pos.le]
    exact div_mul_cancel₀ (m : ℝ) ha_pos.ne'
  · have hsq_sum : ∑ i, (s * a i) ^ 2 = m := by
      simp only [mul_pow, ← mul_sum, s, div_pow, Real.sq_sqrt hmpos.le, Real.sq_sqrt ha_pos.le]
      exact div_mul_cancel₀ (m : ℝ) ha_pos.ne'
    refine (sum_le_sum (g := fun i => (η ^ 2 * m) * (s * a i) ^ 2) fun i _ => ?_).trans_eq
      (by rw [← mul_sum, hsq_sum]; ring)
    have hreg' : |s * a i| ≤ η * √(m : ℝ) := by
      rw [abs_mul, abs_of_pos hs_pos]
      refine (mul_le_mul_of_nonneg_left (hreg i) hs_pos.le).trans_eq ?_
      dsimp only [s]; rw [mul_left_comm, div_mul_cancel₀ _ (by positivity)]
    have hsq : (s * a i) ^ 2 ≤ η ^ 2 * m := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hreg' 2
      rwa [sq_abs, show (η * √(m : ℝ)) ^ 2 = η ^ 2 * m by
        rw [mul_pow, Real.sq_sqrt hmpos.le]] at h
    exact (show (s * a i) ^ 4 = (s * a i) ^ 2 * (s * a i) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

/-- **Theorem 4.6 (Multiplicative-Error Regularity Bound for `η`-Regular LTFs)**:
for any tie-free `η`-regular linear threshold function `g(x) = sgn(a · x - θ)`, integer `m ≥ 16`,
`2 ≤ bmax ≤ m / 2`, and `0 < lam < 1`, `NS_{1/m}[g]` is bounded by `p_{m, L+1}` times the main
Gaussian factor `(1 + π v₀ / (2 m)) ^ (-1/2)` plus explicit boundary, tail, Chebyshev, and
Berry–Esseen error terms [Peres2004], [ODonnell2014]. -/
theorem noiseSensitivity_inv_le_of_regular
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {a : ι → ℝ} {θ η : ℝ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ))
    (ha_pos : 0 < ∑ i, a i ^ 2)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hreg : ∀ i, |a i| ≤ η * √(∑ j, a j ^ 2))
    {m bmax : ℕ} (hm : 16 ≤ m) (hb1 : 2 ≤ bmax) (hb2 : bmax ≤ m / 2)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let v0 : ℝ := (1 - lam) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    let gam : ℝ := 1 / √(Real.pi * v0)
    noiseSensitivity (m : ℝ)⁻¹ g ≤
      binomWeight m ((m - 1) / 2 + 1) *
        (1 / √(1 + Real.pi * v0 / (2 * m)) +
          6 * gam / √Real.pi +
          Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
          (48 * m + 2 * η ^ 2 * bmax * m) /
            (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
          60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)) := by
  intro v0 gam
  have _ := hη1; have : NeZero m := ⟨by omega⟩
  have hv0_pos : 0 < v0 := mul_pos (mul_pos (sub_pos.2 hlam1)
    (sub_pos.2 ((div_lt_one Real.pi_pos).2 (by linarith [Real.pi_gt_three]))))
    (sub_pos.2 (by exact_mod_cast (show bmax < m by omega)))
  have hgam_pos : 0 < gam := by dsimp only [gam]; positivity
  obtain ⟨a', θ', hg', ha'_sq, ha'_four⟩ :=
    regular_weights_normalize (m := m) hg ha_pos hreg (by omega)
  let L : ℕ := (m - 1) / 2
  let ℓmin : ℕ := (m - bmax + 1) / 2
  have hℓmin_le : ℓmin ≤ L := by omega
  let E_Cheb : ℝ := (48 * m + 2 * η ^ 2 * bmax * m) /
    (lam ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2)
  let E_BE : ℝ := 60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)
  let Δp : ℕ → ℝ := fun ℓ => binomWeight m (ℓ + 1) - binomWeight m ℓ
  have hq_le1 (ℓ : ℕ) : chainCrossingProb a' θ' m ℓ ≤ 1 :=
    expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
  have hp_mono (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) : 0 ≤ Δp ℓ :=
    sub_nonneg.2 (binomWeight_le_succ (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2)
  have hsplit_Icc : Finset.Icc 1 L = Finset.Icc 1 (ℓmin - 1) ∪ Finset.Icc ℓmin L := by
    ext ℓ; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (ℓmin - 1)) (Finset.Icc ℓmin L) :=
    Finset.disjoint_left.2 fun ℓ h1 h2 => by have := mem_Icc.1 h1; have := mem_Icc.1 h2; omega
  have hlow_sum : binomWeight m 1 * chainCrossingProb a' θ' m 0 +
      ∑ ℓ ∈ Finset.Icc 1 (ℓmin - 1), Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
        binomWeight m (L + 1) * Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) := by
    have h1 : binomWeight m 1 * chainCrossingProb a' θ' m 0 ≤ binomWeight m 1 :=
      mul_le_of_le_one_right (by simp only [binomWeight]; positivity) (hq_le1 0)
    have h2 : ∑ ℓ ∈ Finset.Icc 1 (ℓmin - 1), Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
        ∑ ℓ ∈ Finset.Icc 1 (ℓmin - 1), Δp ℓ := sum_le_sum fun ℓ hℓ =>
      mul_le_of_le_one_right
        (hp_mono ℓ (mem_Icc.2 ⟨(mem_Icc.1 hℓ).1, by have := (mem_Icc.1 hℓ).2; omega⟩)) (hq_le1 ℓ)
    rw [sum_sub_binomWeight m (show 1 ≤ ℓmin - 1 by omega), show ℓmin - 1 + 1 = ℓmin by omega] at h2
    refine (by linarith : _ ≤ binomWeight m ℓmin).trans
      ((binomWeight_le_mid_mul_exp (by omega) (by omega) hℓmin_le).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_
          (by positivity)))) (by simp only [binomWeight]; positivity)))
    have : (bmax : ℝ) + 2 * ℓmin ≤ (m : ℝ) + 1 := by
      exact_mod_cast (show bmax + 2 * ℓmin ≤ m + 1 by omega)
    have h2b : (2 : ℝ) ≤ bmax := by exact_mod_cast hb1
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hhigh_sum : ∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
      (binomWeight m 1 * gaussianErf (gam * m) +
        ∑ ℓ ∈ Finset.Icc 1 L, Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ))) +
      binomWeight m (L + 1) * (E_Cheb + E_BE) := by
    have h1 : ∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ * chainCrossingProb a' θ' m ℓ ≤
        ∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) +
          (∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ) * (E_Cheb + E_BE) := by
      rw [sum_mul, ← sum_add_distrib]; refine sum_le_sum fun ℓ hℓ => ?_
      have h := mul_le_mul_of_nonneg_left
        (chainCrossingProb_le_of_normalized (θ' := θ') hm hb2 hlam0 hlam1 ha'_sq ha'_four
          (mem_Icc.1 hℓ).1 (mem_Icc.1 hℓ).2)
        (hp_mono ℓ (mem_Icc.2 ⟨by have := (mem_Icc.1 hℓ).1; omega, (mem_Icc.1 hℓ).2⟩))
      dsimp only [v0, gam, E_Cheb, E_BE] at h ⊢; linarith
    have h2 : ∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) ≤
        binomWeight m 1 * gaussianErf (gam * m) +
          ∑ ℓ ∈ Finset.Icc 1 L, Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)) := by
      have h0 : 0 ≤ binomWeight m 1 * gaussianErf (gam * m) :=
        mul_nonneg (by simp only [binomWeight]; positivity) (gaussianErf_nonneg (by positivity))
      have hsub := sum_le_sum_of_subset_of_nonneg (s := Finset.Icc ℓmin L) (t := Finset.Icc 1 L)
        (f := fun ℓ => Δp ℓ * gaussianErf (gam * ((m - 2 * ℓ : ℕ) : ℝ)))
        (fun ℓ hℓ => mem_Icc.2 ⟨by have := (mem_Icc.1 hℓ).1; omega, (mem_Icc.1 hℓ).2⟩)
        fun ℓ hℓ _ => mul_nonneg (hp_mono ℓ hℓ) (gaussianErf_nonneg (by positivity))
      linarith
    have h3 : (∑ ℓ ∈ Finset.Icc ℓmin L, Δp ℓ) * (E_Cheb + E_BE) ≤
        binomWeight m (L + 1) * (E_Cheb + E_BE) := by
      rw [sum_sub_binomWeight m hℓmin_le]
      have hp_nn : 0 ≤ binomWeight m ℓmin := by simp only [binomWeight]; positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [E_Cheb, E_BE]; positivity)
    linarith
  have hmain := abel_sum_gaussianErf_le (by omega : 2 ≤ m) hgam_pos
  have hratio_main : gam / √(1 / (2 * (m : ℝ)) + gam ^ 2) = 1 / √(1 + Real.pi * v0 / (2 * m)) := by
    have hgam_sq : gam ^ 2 = 1 / (Real.pi * v0) := by
      dsimp only [gam]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [show gam / √(1 / (2 * (m : ℝ)) + gam ^ 2) = √(gam ^ 2) / √(1 / (2 * (m : ℝ)) + gam ^ 2)
        by rw [Real.sqrt_sq hgam_pos.le], ← Real.sqrt_div (sq_nonneg gam),
      show gam ^ 2 / (1 / (2 * (m : ℝ)) + gam ^ 2) = 1 / (1 + Real.pi * v0 / (2 * m)) by
        rw [hgam_sq]; field_simp; ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [noiseSensitivity_inv_eq_abel_sum hg' (by omega : 1 ≤ m), hsplit_Icc, sum_union hdisj]
  dsimp only [L, Δp] at hmain hhigh_sum hlow_sum; rw [hratio_main] at hmain; linarith

/-! ### Part B: Critical-index dichotomy (Lemma 4.7) -/

private theorem isPTF_one_of_linear {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {a : κ → ℝ} {θ : ℝ}
    (hg : ∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ)) :
    IsPTF 1 g := by
  rw [isPTF_iff]
  refine ⟨fun x => ∑ i, a i * signVal (x i) - θ, fun S hS => ?_, hg⟩
  have h1 : (fun x : κ → Bool => ∑ i, a i * signVal (x i) - θ) =
      fun x => (∑ i, a i * chi ℝ {i} x) - θ :=
    funext fun x => by simp only [chi_singleton]
  rw [h1, fourierCoeff_sub, fourierCoeff_sum_mul, fourierCoeff_const]
  have hne : S ≠ ∅ := by intro h; subst h; simp only [card_empty] at hS; omega
  rw [ite_eq_right hne, sub_zero]
  refine sum_eq_zero fun i _ => ?_
  have hne' : ({i} : Finset κ) ≠ S := by intro h; rw [← h, card_singleton] at hS; omega
  rw [fourierCoeff_chi, ite_eq_right hne', mul_zero]

private theorem noiseSensitivity_comp_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (f : (ι → Bool) → Bool) (z : ι → Bool) :
    noiseSensitivity δ (fun x => f (x + z)) = noiseSensitivity δ f := by
  rw [noiseSensitivity_eq_sum, noiseSensitivity_eq_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_comp_add (fun x => signVal (f x)) z S, mul_pow, sq, chi_mul_self, one_mul]

private theorem noiseSensitivity_comp_arrowCongr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) (δ : ℝ) (f : (ι → Bool) → Bool) :
    noiseSensitivity δ (fun y : κ → Bool => f fun i => y (e.symm i)) = noiseSensitivity δ f := by
  simp only [noiseSensitivity]
  refine (expect_congr rfl fun y _ => bernoulliAverage_reindex e δ fun Q =>
    if f (fun i => y (e.symm i)) ≠ f ((fun i => y (e.symm i)) + Q) then (1 : ℝ) else 0).trans ?_
  exact Fintype.expect_comp_arrowCongr e fun x =>
    bernoulliAverage δ fun Q => if f x ≠ f (x + Q) then (1 : ℝ) else 0

private theorem noiseSensitivity_comp_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Bool) (δ : ℝ) (g : ({i // s i = true} → Bool) → Bool) :
    noiseSensitivity δ (fun x : ι → Bool => g fun i => x i.val) = noiseSensitivity δ g := by
  simp only [noiseSensitivity]
  refine (expect_congr rfl fun x _ => bernoulliAverage_restrict δ s fun Q =>
    if g (fun i => x i.val) ≠ g ((fun i : {i // s i = true} => x i.val) + Q) then (1 : ℝ)
    else 0).trans ?_
  exact Fintype.expect_restrict_coordinates fun y =>
    bernoulliAverage δ fun Q => if g y ≠ g (y + Q) then (1 : ℝ) else 0

/-- Extract a canonical tie-free LTF representation with strictly positive, nonincreasing weights
on `Fin n` and the exact same noise sensitivity. -/
private theorem exists_ordered_ptf_rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) (δ : ℝ) :
    ∃ (n : ℕ) (g : BooleanFunction n) (a : Fin n → ℝ) (θ : ℝ),
      noiseSensitivity δ f = noiseSensitivity δ g ∧
      (∀ y, 0 < signVal (g y) * (∑ j, a j * signVal (y j) - θ)) ∧
      (∀ j, 0 < a j) ∧ Antitone a := by
  obtain ⟨p, hp0, hp⟩ := isPTF_iff.1 hf
  let a0 : ι → ℝ := fun i => fourierCoeff p {i}; let θ0 : ℝ := -fourierCoeff p ∅
  have hp_eq (x : ι → Bool) : p x = ∑ i, a0 i * signVal (x i) - θ0 := by
    have hsplit : ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)) =
        insert ∅ (univ.image fun i : ι => ({i} : Finset ι)) := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image,
        Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, card_eq_one, eq_comm]
    have hsub : ∑ S : Finset ι, fourierCoeff p S * chi ℝ S x =
        ∑ S ∈ ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)), fourierCoeff p S * chi ℝ S x :=
      (sum_subset (subset_univ _) fun S _ hS => by
        simp only [mem_filter, mem_univ, true_and, not_le] at hS; rw [hp0 S hS, zero_mul]).symm
    rw [← sum_fourierCoeff_mul_chi p x, hsub, hsplit, sum_insert (by
        simp only [mem_image, mem_univ, true_and, not_exists]
        exact fun i h => (Finset.singleton_nonempty i).ne_empty h),
      sum_image (fun _ _ _ _ h => singleton_injective h), chi_empty, mul_one]
    simp only [a0, θ0, chi_singleton]; ring
  let z : ι → Bool := fun i => decide (a0 i < 0)
  let f1 : (ι → Bool) → Bool := fun x => f (x + z); let a1 : ι → ℝ := fun i => |a0 i|
  have hf1 : ∀ x, 0 < signVal (f1 x) * (∑ i, a1 i * signVal (x i) - θ0) := fun x => by
    have hsum : ∑ i, a0 i * signVal ((x + z) i) = ∑ i, a1 i * signVal (x i) :=
      sum_congr rfl fun i _ => by
        simp only [Pi.add_apply, Bool.add_eq_xor, signVal_xor, z, a1]
        by_cases h : a0 i < 0
        · simp only [h, decide_true, signVal_true, abs_of_neg h]; ring
        · simp only [h, decide_false, signVal_false, abs_of_nonneg (not_lt.1 h)]; ring
    simpa only [f1, hp_eq, hsum] using hp (x + z)
  let s : ι → Bool := fun i => decide (0 < a1 i)
  let f2 : ({i // s i = true} → Bool) → Bool :=
    fun y => f1 fun i => if h : s i = true then y ⟨i, h⟩ else false
  have hsum_sub (x : ι → Bool) :
      ∑ i : ι, a1 i * signVal (x i) = ∑ i : {i // s i = true}, a1 i.val * signVal (x i.val) := by
    have h1 : ∑ i : ι, a1 i * signVal (x i) =
        ∑ i ∈ univ.filter fun i => s i = true, a1 i * signVal (x i) :=
      (sum_subset (subset_univ _) fun i _ hi => by
        simp only [mem_filter, mem_univ, true_and, s, decide_eq_true_eq, not_lt] at hi
        rw [le_antisymm hi (abs_nonneg _), zero_mul]).symm
    rw [h1, Finset.sum_subtype (p := fun i => s i = true) (univ.filter fun i => s i = true)
      (fun i => by simp only [mem_filter, mem_univ, true_and]) (fun i => a1 i * signVal (x i))]
  have hf1_eq (x : ι → Bool) : f1 x = f2 (fun i => x i.val) := by
    have h1 := hf1 x; have h2 := hf1 (fun i => if h : s i = true then x i else false)
    rw [hsum_sub, sum_congr rfl (g := fun i : {i // s i = true} => a1 i.val * signVal (x i.val))
      fun i _ => by simp only [i.property, dite_true], ← hsum_sub] at h2
    change f1 x = f1 (fun i => if h : s i = true then x i else false)
    cases hb1 : f1 x <;> cases hb2 : f1 (fun i => if h : s i = true then x i else false) <;>
      simp only [hb1, hb2, signVal_false, signVal_true, one_mul, neg_mul] at h1 h2 <;>
      first | rfl | linarith
  have hf2 : ∀ y, 0 < signVal (f2 y) * (∑ i : {i // s i = true}, a1 i.val * signVal (y i) - θ0) :=
    fun y => by
      have h := hf1 (fun i => if h : s i = true then y ⟨i, h⟩ else false)
      rw [hsum_sub, sum_congr rfl (g := fun i => a1 i.val * signVal (y i)) fun i _ => by
        simp only [i.property, dite_true, Subtype.coe_eta]] at h
      exact h
  let n : ℕ := Fintype.card {i // s i = true}; let e0 := Fintype.equivFin {i // s i = true}
  let w : Fin n → ℝ := fun k => a1 (e0.symm k).val; let σ := Tuple.sort fun k => -w k
  let e : Fin n ≃ {i // s i = true} := σ.trans e0.symm
  let g : BooleanFunction n := fun y => f2 fun i => y (e.symm i)
  let a : Fin n → ℝ := fun j => a1 (e j).val
  refine ⟨n, g, a, θ0, ?_, fun y => ?_, fun j => of_decide_eq_true (e j).property,
    fun j₁ j₂ hle => ?_⟩
  · have heq : f1 = fun x : ι → Bool => f2 fun i => x i.val := funext hf1_eq
    rw [← noiseSensitivity_comp_add δ f z]
    change noiseSensitivity δ f1 = noiseSensitivity δ g
    rw [heq, noiseSensitivity_comp_restrict s δ f2, ← noiseSensitivity_comp_arrowCongr e δ f2]
  · have hsum : ∑ i : {i // s i = true}, a1 i.val * signVal (y (e.symm i)) =
        ∑ j : Fin n, a j * signVal (y j) :=
      (Equiv.sum_comp e fun i => a1 i.val * signVal (y (e.symm i))).symm.trans
        (sum_congr rfl fun j _ => by simp only [a, Equiv.symm_apply_apply])
    simpa only [g, hsum] using hf2 fun i => y (e.symm i)
  · have hm := Tuple.monotone_sort (fun k => -w k) hle
    dsimp only [Function.comp_apply] at hm; change w (σ j₂) ≤ w (σ j₁); linarith

private theorem noiseSensitivity_le_card_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (g : (κ → Bool) → Bool) :
    noiseSensitivity δ g ≤ (Fintype.card κ : ℝ) * δ := by
  have h1 (x : κ → Bool) :
      (bernoulliAverage δ fun P => if g x ≠ g (x + P) then (1 : ℝ) else 0) ≤
        1 - (1 - δ) ^ Fintype.card κ := by
    rw [← bernoulliAverage_nonempty]
    refine bernoulliAverage_mono hδ0 hδ1 fun P => ?_
    by_cases hP : ∃ i, P i = true
    · simp only [hP, ite_true]; split_ifs <;> norm_num
    · have hzero : P = 0 := funext fun i => by
        cases hPi : P i with | false => rfl | true => exact absurd ⟨i, hPi⟩ hP
      simp only [hP, ite_false]; rw [hzero, add_zero]
      simp only [ne_eq, not_true_eq_false, ite_false, le_refl]
  have h2 : 1 - (1 - δ) ^ Fintype.card κ ≤ (Fintype.card κ : ℝ) * δ := by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ 1 - δ by linarith) (Fintype.card κ)]
  exact expect_le univ_nonempty fun x _ => (h1 x).trans h2

private def splitEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

private theorem splitEquiv_inl_val {n r : ℕ} (hr : r ≤ n) (j : Fin r) :
    (splitEquiv hr (Sum.inl j)).val = j.val := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
    Fin.val_cast, Fin.val_castAdd]

private theorem splitEquiv_inr_val {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    (splitEquiv hr (Sum.inr j)).val = r + j.val := by
  simp only [splitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
    Fin.val_cast, Fin.val_natAdd]

private theorem sum_sq_splitEquiv_inr {n r : ℕ} (hr : r ≤ n) (a : Fin n → ℝ) :
    ∑ j : Fin (n - r), a (splitEquiv hr (Sum.inr j)) ^ 2 =
      ∑ i : Fin n with r ≤ i.val, a i ^ 2 :=
  Finset.sum_nbij (fun j : Fin (n - r) => splitEquiv hr (Sum.inr j))
    (fun j _ => mem_filter.2 ⟨mem_univ _, by rw [splitEquiv_inr_val]; omega⟩)
    (fun _ _ _ _ h => Sum.inr.inj ((splitEquiv hr).injective h))
    (fun i hi => ⟨⟨i.val - r, by have := (mem_filter.1 (mem_coe.1 hi)).2; omega⟩,
      mem_coe.2 (mem_univ _), Fin.ext (by
        rw [splitEquiv_inr_val]; have := (mem_filter.1 (mem_coe.1 hi)).2; dsimp only; omega)⟩)
    (fun _ _ => rfl)

/-- Splitting `Fin n` into `r` head coordinates and `n - r` tail coordinates bounds `NS_δ[g]` by
`r * δ` plus the average noise sensitivity of the head-restricted tail functions. -/
private theorem noiseSensitivity_split_le {n r : ℕ} (hr : r ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (g : BooleanFunction n) :
    noiseSensitivity δ g ≤
      (r : ℝ) * δ +
        𝔼 u : Fin r → Bool,
          noiseSensitivity δ fun v : Fin (n - r) → Bool =>
            g fun i => Sum.elim u v ((splitEquiv hr).symm i) := by
  let h : (Fin r ⊕ Fin (n - r) → Bool) → Bool := fun z => g fun i => z ((splitEquiv hr).symm i)
  rw [← noiseSensitivity_comp_arrowCongr (splitEquiv hr) δ g, noiseSensitivity,
    Fintype.expect_sumElim]
  have hber (u : Fin r → Bool) (v : Fin (n - r) → Bool) :
      (bernoulliAverage δ fun P => if h (Sum.elim u v) ≠ h (Sum.elim u v + P) then (1 : ℝ) else 0) ≤
        (1 - (1 - δ) ^ r) + bernoulliAverage δ fun P₂ =>
          if h (Sum.elim u v) ≠ h (Sum.elim u (v + P₂)) then (1 : ℝ) else 0 := by
    rw [bernoulliAverage_sumElim]
    have hpt (P₁ : Fin r → Bool) (P₂ : Fin (n - r) → Bool) :
        (if h (Sum.elim u v) ≠ h (Sum.elim u v + Sum.elim P₁ P₂) then (1 : ℝ) else 0) ≤
          (if ∃ i : Fin r, P₁ i = true then (1 : ℝ) else 0) +
            if h (Sum.elim u v) ≠ h (Sum.elim u (v + P₂)) then (1 : ℝ) else 0 := by
      rw [show Sum.elim u v + Sum.elim P₁ P₂ = Sum.elim (u + P₁) (v + P₂) from
        funext fun q => by cases q <;> rfl]
      by_cases hP₁ : ∃ i : Fin r, P₁ i = true
      · simp only [hP₁, ite_true]; split_ifs <;> norm_num
      · have hzero : P₁ = 0 := funext fun i => by
          cases hPi : P₁ i with | false => rfl | true => exact absurd ⟨i, hPi⟩ hP₁
        simp only [hP₁, ite_false, zero_add]; rw [hzero, add_zero]
    refine (bernoulliAverage_mono hδ0 hδ1 fun P₁ =>
      bernoulliAverage_mono hδ0 hδ1 fun P₂ => hpt P₁ P₂).trans_eq ?_
    simp only [bernoulliAverage_add, bernoulliAverage_const]; congr 1
    have h0 := bernoulliAverage_nonempty (ι := Fin r) δ
    rw [Fintype.card_fin] at h0; rw [← h0]; congr 1; funext P
    by_cases hP : ∃ i, P i = true <;> simp only [hP, ite_true, ite_false]
  have h1 : 1 - (1 - δ) ^ r ≤ (r : ℝ) * δ := by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ 1 - δ by linarith) r]
  refine (expect_le_expect fun u _ => expect_le_expect fun v _ => hber u v).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, noiseSensitivity]; linarith

/-- Restricting a tie-free linear threshold function along `splitEquiv hk` yields a tie-free
linear threshold function on the tail coordinates with shifted threshold. -/
private theorem splitEquiv_tail_linear_pos {n k : ℕ} (hk : k ≤ n) {g : BooleanFunction n}
    {a : Fin n → ℝ} {θ : ℝ}
    (hg : ∀ y, 0 < signVal (g y) * (∑ j, a j * signVal (y j) - θ))
    (u : Fin k → Bool) (v : Fin (n - k) → Bool) :
    0 < signVal (g fun i => Sum.elim u v ((splitEquiv hk).symm i)) *
      (∑ j : Fin (n - k), a (splitEquiv hk (Sum.inr j)) * signVal (v j) -
        (θ - ∑ j : Fin k, a (splitEquiv hk (Sum.inl j)) * signVal (u j))) := by
  have h0 := hg fun i => Sum.elim u v ((splitEquiv hk).symm i)
  rw [← Equiv.sum_comp (splitEquiv hk), Fintype.sum_sum_type] at h0
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h0
  convert h0 using 2; ring

/-- Pointwise tail noise-sensitivity bound: when the head bias `|L|` exceeds `t * σ`, Hoeffding
shows the tail is `2 exp(-t²/2)`-close to a constant; otherwise Peres's central-binomial bound
applies. -/
private theorem noiseSensitivity_tail_le_of_margin {m : ℕ} {f : BooleanFunction m}
    {aTail : Fin m → ℝ} {L δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ht : 0 < t)
    (hT : 0 < ∑ j, aTail j ^ 2)
    (hf : ∀ v, 0 < signVal (f v) * (∑ j, aTail j * signVal (v j) + L)) :
    noiseSensitivity δ f ≤
      4 * Real.exp (-(t ^ 2 / 2)) +
        (if |L| ≤ t * √(∑ j, aTail j ^ 2) then (1 : ℝ) else 0) *
          (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) := by
  set σ : ℝ := √(∑ j, aTail j ^ 2)
  by_cases hL : |L| ≤ t * σ
  · have hptf : IsPTF 1 f := isPTF_one_of_linear (a := aTail) (θ := -L)
      fun v => by simpa only [sub_neg_eq_add] using hf v
    simp only [hL, ite_true, one_mul]
    linarith [hptf.noiseSensitivity_le_centralBinom_floor hδ0 hδ1, Real.exp_pos (-(t ^ 2 / 2))]
  · have hgt : t * σ < |L| := not_le.1 hL
    let b : Bool := decide (L < 0)
    have hham := noiseSensitivity_le_two_mul_hammingDist_div (by linarith : δ ≤ 1) f b
    have hcard_le : hammingDist f (fun _ => b) ≤
        #{v : Fin m → Bool | t * σ ≤ |∑ j, aTail j * signVal (v j)|} := by
      refine card_le_card fun v hv => ?_
      rw [mem_filter] at hv ⊢; refine ⟨mem_univ _, ?_⟩
      have hsign := hf v; have hne : f v ≠ b := hv.2
      by_cases hneg : L < 0
      · have hb : b = true := decide_eq_true hneg
        have htf : f v = false := by cases hval : f v <;> simp_all
        rw [htf, signVal_false, one_mul] at hsign; rw [abs_of_neg hneg] at hgt
        exact (le_of_lt (by linarith)).trans (le_abs_self _)
      · have hb : b = false := decide_eq_false hneg
        have htf : f v = true := by cases hval : f v <;> simp_all
        rw [htf, signVal_true, neg_mul, one_mul] at hsign
        rw [abs_of_nonneg (not_lt.1 hneg)] at hgt
        exact (le_of_lt (by linarith)).trans (neg_le_abs _)
    have hhoeff := card_filter_le_abs_sum_mul_signVal_le aTail hT (t := t * σ) (by positivity)
    rw [show (t * σ) ^ 2 / (2 * ∑ j, aTail j ^ 2) = t ^ 2 / 2 by
      rw [mul_pow, Real.sq_sqrt hT.le, mul_div_mul_right _ _ hT.ne'], Fintype.card_fin] at hhoeff
    have hdiv : (hammingDist f (fun _ => b) : ℝ) / 2 ^ m ≤ 2 * Real.exp (-(t ^ 2 / 2)) :=
      (div_le_iff₀ (by positivity)).2 ((Nat.cast_le.2 hcard_le).trans (hhoeff.trans_eq (by ring)))
    simp only [hL, ite_false, zero_mul, add_zero]; rw [Fintype.card_fin] at hham; linarith

/-- Geometric tail-variance decay: if the first `K` sorted weights each violate `η`-regularity,
then every weight in the prefix `j < K - s` exceeds `t * √(T K)`. -/
private theorem antitone_tail_decay_gt {n s K : ℕ} {a : Fin n → ℝ} {η t : ℝ}
    (ha_pos : ∀ j, 0 < a j) (hη0 : 0 < η) (hη1 : η < 1 / 2) (ht : 0 < t)
    (hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ))) (hKn : K < n)
    (hbig : ∀ j : ℕ, (hj : j < K) →
      η * √(∑ i : Fin n with j ≤ i.val, a i ^ 2) < a ⟨j, lt_trans hj hKn⟩)
    {j : ℕ} (hj : j < K - s) :
    t * √(∑ i : Fin n with K ≤ i.val, a i ^ 2) < a ⟨j, by omega⟩ := by
  let T : ℕ → ℝ := fun r => ∑ i : Fin n with r ≤ i.val, a i ^ 2
  have hT_pos (r : ℕ) (hr : r < n) : 0 < T r :=
    lt_of_lt_of_le (sq_pos_of_pos (ha_pos ⟨r, hr⟩))
      (single_le_sum (f := fun i : Fin n => a i ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.2 ⟨mem_univ _, le_rfl⟩))
  have hη_sq_lt : η ^ 2 < 1 := by nlinarith
  have hstep (r : ℕ) (hr : r < K) : T (r + 1) ≤ (1 - η ^ 2) * T r := by
    have hsq : η ^ 2 * T r < a ⟨r, lt_trans hr hKn⟩ ^ 2 := by
      have hpow := pow_lt_pow_left₀ (hbig r hr) (by positivity) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt (hT_pos r (lt_trans hr hKn)).le] at hpow
    have hT_eq : T r = a ⟨r, lt_trans hr hKn⟩ ^ 2 + T (r + 1) := by
      dsimp only [T]
      rw [show (univ.filter fun i : Fin n => r ≤ i.val) =
        insert ⟨r, lt_trans hr hKn⟩ (univ.filter fun i : Fin n => r + 1 ≤ i.val) by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
        sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega)]
    linarith
  have hdecay : ∀ (d r : ℕ), r + d ≤ K → T (r + d) ≤ (1 - η ^ 2) ^ d * T r := fun d => by
    induction d with
    | zero => intro r _; simp only [add_zero, pow_zero, one_mul, le_refl]
    | succ d ih =>
      intro r hr; rw [← add_assoc]
      exact (hstep (r + d) (by omega)).trans <|
        (mul_le_mul_of_nonneg_left (ih r (by omega)) (by linarith)).trans_eq
          (by rw [pow_succ']; ring)
  have hTK_pos : 0 < T K := hT_pos K hKn
  have hdec : T K ≤ (1 - η ^ 2) ^ (s + 1) * T j :=
    (sum_le_sum_of_subset_of_nonneg (fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega) fun _ _ _ => sq_nonneg _).trans
      (hdecay (s + 1) j (by omega))
  have hpow_pos : 0 < (1 - η ^ 2) ^ (s + 1) := pow_pos (by linarith) _
  have hs' : t ^ 2 ≤ η ^ 2 / (1 - η ^ 2) ^ (s + 1) := by
    rw [show -(s + 1 : ℤ) = -((s + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hs; exact hs
  have h1 : t ^ 2 * T K ≤ η ^ 2 * T j :=
    (mul_le_mul_of_nonneg_right hs' hTK_pos.le).trans <|
      (mul_le_mul_of_nonneg_left hdec (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_cancel₀ _ hpow_pos.ne'])
  have h2 : η ^ 2 * T j < a ⟨j, by omega⟩ ^ 2 := by
    have hpow := pow_lt_pow_left₀ (hbig j (by omega)) (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (hT_pos j (by omega)).le] at hpow
  exact (pow_lt_pow_iff_left₀ (by positivity) (ha_pos _).le two_ne_zero).1
    (by rw [mul_pow, Real.sq_sqrt hTK_pos.le]; linarith)

/-- Branch 2 of Lemma 4.7: if every prefix weight `j < K` violates `η`-regularity, then `NS_δ[g]`
is bounded by `K * δ + 4 exp (-t ^ 2 / 2) + √(2 / (π (K - s))) * c_{⌊⌊δ⁻¹⌋ / 2⌋}`. -/
private theorem noiseSensitivity_large_criticalIndex_le
    {n s K : ℕ} {g : BooleanFunction n} {a : Fin n → ℝ} {θ δ η t : ℝ}
    (hg : ∀ y, 0 < signVal (g y) * (∑ j, a j * signVal (y j) - θ))
    (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η < 1 / 2) (ht : 0 < t)
    (hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ))) (hK : s < K) (hKn : K < n)
    (hbig : ∀ j : ℕ, (hj : j < K) →
      η * √(∑ i : Fin n with j ≤ i.val, a i ^ 2) < a ⟨j, lt_trans hj hKn⟩) :
    noiseSensitivity δ g ≤
      (K : ℝ) * δ + 4 * Real.exp (-(t ^ 2 / 2)) +
        √(2 / (Real.pi * (K - s : ℕ))) *
          (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) := by
  have hK_le : K ≤ n := hKn.le
  let T : ℕ → ℝ := fun j => ∑ i : Fin n with j ≤ i.val, a i ^ 2
  have hTK_pos : 0 < T K :=
    lt_of_lt_of_le (sq_pos_of_pos (ha_pos ⟨K, hKn⟩))
      (single_le_sum (f := fun i : Fin n => a i ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.2 ⟨mem_univ _, le_rfl⟩))
  set σ : ℝ := √(T K)
  set cM : ℝ := ((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)
  let aTail : Fin (n - K) → ℝ := fun j => a (splitEquiv hK_le (Sum.inr j))
  have hTail_sq : ∑ j, aTail j ^ 2 = T K := sum_sq_splitEquiv_inr hK_le a
  let L : (Fin K → Bool) → ℝ := fun u =>
    ∑ j : Fin K, a (splitEquiv hK_le (Sum.inl j)) * signVal (u j) - θ
  let tailFn : (Fin K → Bool) → BooleanFunction (n - K) := fun u v =>
    g fun i => Sum.elim u v ((splitEquiv hK_le).symm i)
  have htail_pt (u : Fin K → Bool) :
      noiseSensitivity δ (tailFn u) ≤
        4 * Real.exp (-(t ^ 2 / 2)) + (if |L u| ≤ t * σ then (1 : ℝ) else 0) * cM := by
    have h := noiseSensitivity_tail_le_of_margin (f := tailFn u) (aTail := aTail) (L := L u)
      hδ0 hδ1 ht (hTail_sq.symm ▸ hTK_pos) fun v => by
        convert splitEquiv_tail_linear_pos hK_le hg u v using 2; dsimp only [L]; ring
    simpa only [hTail_sq] using h
  have hlo : (𝔼 u : Fin K → Bool, if |L u| ≤ t * σ then (1 : ℝ) else 0) ≤
      √(2 / (Real.pi * (K - s : ℕ))) := by
    let aHead : Fin K → ℝ := fun j => -2 * a (splitEquiv hK_le (Sum.inl j))
    let c0 : ℝ := (∑ j : Fin K, a (splitEquiv hK_le (Sum.inl j))) - θ
    have hL_eq (u : Fin K → Bool) : L u = c0 + ∑ j : Fin K, aHead j * ((u j).toNat : ℝ) := by
      dsimp only [L, c0, aHead]
      have hpt (j : Fin K) : a (splitEquiv hK_le (Sum.inl j)) * signVal (u j) =
          a (splitEquiv hK_le (Sum.inl j)) +
            -2 * a (splitEquiv hK_le (Sum.inl j)) * ((u j).toNat : ℝ) := by
        cases u j <;> simp only [signVal_false, signVal_true, Bool.toNat_false, Bool.toNat_true,
          Nat.cast_zero, Nat.cast_one] <;> ring
      simp only [hpt, sum_add_distrib]; ring
    let S : Finset (Fin K) := univ.filter fun j => j.val < K - s
    let δ_LO : ℝ := 2 * a ⟨K - s - 1, by omega⟩
    have hLO_wts : ∀ j ∈ S, δ_LO ≤ |aHead j| := fun j hj => by
      have hjlt : j.val < K - s := (mem_filter.1 hj).2
      have hle_idx : splitEquiv hK_le (Sum.inl j) ≤ ⟨K - s - 1, by omega⟩ := by
        change (splitEquiv hK_le (Sum.inl j)).val ≤ K - s - 1; rw [splitEquiv_inl_val]; omega
      dsimp only [aHead, δ_LO]; rw [abs_mul, abs_neg, abs_two, abs_of_pos (ha_pos _)]
      linarith [ha_anti hle_idx]
    have hLO_P : ∀ x y : ℝ, |c0 + x| ≤ t * σ → |c0 + y| ≤ t * σ → |x - y| < δ_LO :=
      fun x y hx hy => by
        have htri : |x - y| ≤ |c0 + x| + |c0 + y| := by
          rw [show x - y = (c0 + x) - (c0 + y) by ring]; exact abs_sub _ _
        have := antitone_tail_decay_gt ha_pos hη0 hη1 ht hs hKn hbig (j := K - s - 1) (by omega)
        dsimp only [δ_LO, σ, T] at *; linarith
    have hcard_LO := Cslib.Combinatorics.LittlewoodOfford.card_filter_sum_bool_le_of_subset
      aHead S (fun x => |c0 + x| ≤ t * σ) hLO_wts hLO_P
    rw [Fintype.card_fin, show #S = K - s by
      simp only [S, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le K s)]] at hcard_LO
    rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      show #{u : Fin K → Bool | |L u| ≤ t * σ} =
        #{u : Fin K → Bool | |c0 + ∑ j : Fin K, aHead j * ((u j).toNat : ℝ)| ≤ t * σ} by
          congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hL_eq]]
    refine (div_le_div_of_nonneg_right (Nat.cast_le.2 hcard_LO) (by positivity)).trans ?_
    rw [show ((2 ^ (K - (K - s)) * (K - s).choose ((K - s) / 2) : ℕ) : ℝ) / 2 ^ K =
      ((K - s).choose ((K - s) / 2) : ℝ) / 2 ^ (K - s) by
        push_cast
        rw [show (2 : ℝ) ^ K = 2 ^ (K - (K - s)) * 2 ^ (K - s) by
          rw [← pow_add, Nat.sub_add_cancel (Nat.sub_le K s)],
          mul_div_mul_left _ _ (by positivity)]]
    exact (choose_half_div_two_pow_lt_sqrt (by omega : 1 ≤ K - s)).le
  have hsp := noiseSensitivity_split_le hK_le hδ0.le (by linarith) g
  have hexp_tail : (𝔼 u : Fin K → Bool, noiseSensitivity δ (tailFn u)) ≤
      4 * Real.exp (-(t ^ 2 / 2)) + √(2 / (Real.pi * (K - s : ℕ))) * cM := by
    refine (expect_le_expect fun u _ => htail_pt u).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, ← expect_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ cM))
  linarith

/-- **Lemma 4.7 (Critical-Index Dichotomy)**: splits a linear threshold function at its
`η`-critical index `k` into either a `k < K` regular-tail branch (bounded via `hR`) or a `k ≥ K`
large-critical-index branch (bounded via Hoeffding's inequality [Hoeffding1963],
Erdős–Littlewood–Offord anti-concentration [Erdos1945], and the sharp central-binomial Peres
bound [Peres2004], [Servedio2007], [ODonnell2014]). -/
theorem noiseSensitivity_le_criticalIndex_dichotomy
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    {δ η t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (ht : 0 < t)
    {s K : ℕ} (hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ))) (hK : s < K)
    {R : ℝ} (hR : ∀ (k : ℕ) (g : BooleanFunction k) (a : Fin k → ℝ) (θ : ℝ),
      (∀ x, 0 < signVal (g x) * (∑ i, a i * signVal (x i) - θ)) →
      0 < ∑ i, a i ^ 2 →
      (∀ i, |a i| ≤ η * √(∑ j, a j ^ 2)) →
      noiseSensitivity (⌊δ⁻¹⌋₊ : ℝ)⁻¹ g ≤ R) :
    noiseSensitivity δ f ≤
      max (K * δ + R)
        (K * δ + 4 * Real.exp (-(t ^ 2 / 2)) +
          √(2 / (Real.pi * (K - s : ℕ))) *
            (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2))) := by
  obtain ⟨n, g, a, θ, hns_eq, hg, ha_pos, ha_anti⟩ := exists_ordered_ptf_rep hf δ
  rw [hns_eq]
  by_cases hnK : n ≤ K
  · have h1 : noiseSensitivity δ g ≤ (n : ℝ) * δ := by
      simpa only [Fintype.card_fin] using noiseSensitivity_le_card_mul hδ0.le (by linarith) g
    have h2 : (n : ℝ) * δ ≤ (K : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnK) hδ0.le
    have h3 : 0 ≤ 4 * Real.exp (-(t ^ 2 / 2)) + √(2 / (Real.pi * (K - s : ℕ))) *
        (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) := by positivity
    exact (h1.trans (by linarith)).trans (le_max_right _ _)
  have hKn : K < n := not_le.1 hnK
  let T : ℕ → ℝ := fun j => ∑ i : Fin n with j ≤ i.val, a i ^ 2
  have hex : ∃ j : ℕ, j = n ∨ ∃ h : j < n, a ⟨j, h⟩ ≤ η * √(T j) := ⟨n, Or.inl rfl⟩
  classical
  let k : ℕ := Nat.find hex
  by_cases hkK : k < K
  · have hkn : k < n := lt_trans hkK hKn
    have hk_le : k ≤ n := hkn.le
    have hk_reg : a ⟨k, hkn⟩ ≤ η * √(T k) :=
      (Nat.find_spec hex).resolve_left hkn.ne |>.2
    have hm2 : 2 ≤ ⌊δ⁻¹⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_ofNat, le_inv_comm₀ two_pos hδ0]; linarith)
    have hm_pos : (0 : ℝ) < (⌊δ⁻¹⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊δ⁻¹⌋₊ by omega)
    have hδm : δ ≤ (⌊δ⁻¹⌋₊ : ℝ)⁻¹ :=
      (le_inv_comm₀ hδ0 hm_pos).2 (Nat.floor_le (inv_nonneg.2 hδ0.le))
    have hm_half : (⌊δ⁻¹⌋₊ : ℝ)⁻¹ ≤ 1 / 2 :=
      one_div (2 : ℝ) ▸ inv_anti₀ two_pos (by exact_mod_cast hm2)
    have hT_split : ∑ j : Fin (n - k), a (splitEquiv hk_le (Sum.inr j)) ^ 2 = T k :=
      sum_sq_splitEquiv_inr hk_le a
    have hTk_pos : 0 < T k :=
      lt_of_lt_of_le (sq_pos_of_pos (ha_pos ⟨k, hkn⟩))
        (single_le_sum (f := fun i : Fin n => a i ^ 2) (fun _ _ => sq_nonneg _)
          (mem_filter.2 ⟨mem_univ _, le_rfl⟩))
    have htail_le (u : Fin k → Bool) :
        noiseSensitivity δ (fun v : Fin (n - k) → Bool =>
            g fun i => Sum.elim u v ((splitEquiv hk_le).symm i)) ≤ R := by
      let gu : BooleanFunction (n - k) := fun v =>
        g fun i => Sum.elim u v ((splitEquiv hk_le).symm i)
      let aTail : Fin (n - k) → ℝ := fun j => a (splitEquiv hk_le (Sum.inr j))
      let θTail : ℝ := θ - ∑ j : Fin k, a (splitEquiv hk_le (Sum.inl j)) * signVal (u j)
      have hgu : ∀ v, 0 < signVal (gu v) * (∑ j, aTail j * signVal (v j) - θTail) :=
        splitEquiv_tail_linear_pos hk_le hg u
      have hreg_tail (j : Fin (n - k)) : |aTail j| ≤ η * √(∑ j', aTail j' ^ 2) := by
        rw [hT_split, abs_of_pos (ha_pos _)]
        exact (ha_anti (show (⟨k, hkn⟩ : Fin n) ≤ splitEquiv hk_le (Sum.inr j) by
          change k ≤ (splitEquiv hk_le (Sum.inr j)).val; rw [splitEquiv_inr_val]; omega)).trans
          hk_reg
      exact (noiseSensitivity_mono hδm hm_half gu).trans
        (hR (n - k) gu aTail θTail hgu (hT_split.symm ▸ hTk_pos) hreg_tail)
    have hsp := noiseSensitivity_split_le hk_le hδ0.le (by linarith) g
    have hexp_le := expect_le (s := univ) univ_nonempty fun u _ => htail_le u
    have hk_mul : (k : ℝ) * δ ≤ (K : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hkK.le) hδ0.le
    exact (hsp.trans (by linarith)).trans (le_max_left _ _)
  · refine (noiseSensitivity_large_criticalIndex_le hg ha_pos ha_anti hδ0 hδ1 hη0 hη1 ht hs hK hKn
      fun j hj => ?_).trans (le_max_right _ _)
    have hnot := Nat.find_min hex (lt_of_lt_of_le hj (not_lt.1 hkK))
    push Not at hnot
    exact hnot.2 (lt_trans hj hKn)

/-! ### Part C: Flagship quantitative bound and exact asymptotic constant `2 / π` -/

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at hhalf
  have h1 : Real.exp (1 / 2) ≤ 2 := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hhalf; linarith
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  rw [← Real.exp_natCast_mul] at h2; norm_num at h2; exact h2

private theorem inv_sqrt_one_sub_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 / √(1 - u) ≤ 1 + u := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
  have hsq : (1 : ℝ) ^ 2 ≤ ((1 + u) * √(1 - u)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hquad : 0 ≤ 1 - u - u ^ 2 := by nlinarith
    nlinarith [mul_nonneg hu0 hquad]
  exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 hsq

/-- Leading-constant reduction for the Theorem 4.6 main factor in the small-`η` regime. -/
private theorem regular_main_term_le {m bmax : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_pos : (0 : ℝ) < m) (hbmax_div : (bmax : ℝ) / m ≤ η / 20)
    (hpm_sharp : binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ) :
    let v0 : ℝ := (1 - η) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    binomWeight m ((m - 1) / 2 + 1) * (1 / √(1 + Real.pi * v0 / (2 * m))) ≤
      2 / Real.pi * √δ + 4 * η * √δ := by
  intro v0
  have hmb_ge : (1 - η / 20) * (m : ℝ) ≤ (m : ℝ) - bmax := by
    linarith [(div_le_iff₀ hm_pos).1 hbmax_div]
  have hpi_v0 : (Real.pi / 2) * (1 - 2 * η) ≤ 1 + Real.pi * v0 / (2 * m) := by
    have hv_eq : Real.pi * v0 / (2 * m) = (1 - η) * (((m : ℝ) - bmax) / m) * (Real.pi / 2 - 1) := by
      dsimp only [v0]; field_simp
    have hprod : 1 - 2 * η ≤ (1 - η) * (((m : ℝ) - bmax) / m) :=
      (by nlinarith : 1 - 2 * η ≤ (1 - η) * (1 - η / 20)).trans
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ hm_pos).2 hmb_ge) (by linarith))
    rw [hv_eq]; nlinarith [Real.pi_gt_three]
  have hinv_rt : 1 / √(1 + Real.pi * v0 / (2 * m)) ≤ √(2 / Real.pi) * (1 + 2 * η) := by
    have h1 := one_div_le_one_div_of_le
      (Real.sqrt_pos.2 (mul_pos (by linarith [Real.pi_gt_three]) (by linarith)))
      (Real.sqrt_le_sqrt hpi_v0)
    rw [Real.sqrt_mul (by positivity), ← one_div_mul_one_div,
      show 1 / √(Real.pi / 2) = √(2 / Real.pi) by
        rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_two, one_div_div]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (inv_sqrt_one_sub_le_one_add (by linarith) (by linarith)) (Real.sqrt_nonneg _))
  have hmul := mul_le_mul hpm_sharp hinv_rt (by positivity) (by positivity)
  rw [show √(2 / Real.pi) * (1 + η) * √δ * (√(2 / Real.pi) * (1 + 2 * η)) =
    (√(2 / Real.pi) * √(2 / Real.pi)) * ((1 + η) * (1 + 2 * η)) * √δ by ring,
    Real.mul_self_sqrt (by positivity)] at hmul
  have hpi1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hq0 : (1 + η) * (1 + 2 * η) ≤ 1 + 4 * η := by nlinarith
  have hfin : 2 / Real.pi * ((1 + η) * (1 + 2 * η)) ≤ 2 / Real.pi + 4 * η := by
    have hq := mul_le_mul_of_nonneg_left hq0 (by positivity : 0 ≤ 2 / Real.pi)
    have h4 := mul_le_mul_of_nonneg_right hpi1 (by linarith : 0 ≤ 4 * η)
    linarith [show 2 / Real.pi * (1 + 4 * η) = 2 / Real.pi + 2 / Real.pi * (4 * η) by ring]
  exact hmul.trans ((mul_le_mul_of_nonneg_right hfin (Real.sqrt_nonneg δ)).trans_eq (by ring))

/-- Chebyshev error reduction `(48 m + 2 η² bmax m) / (η² (1 - 2/π)² (m - bmax)²) ≤ 8 η`
in the small-`η` regime. -/
private theorem regular_cheb_error_le {m bmax : ℕ} {δ η : ℝ}
    (hη0 : 0 < η) (hη_lt : η < 1 / 10) (hm_pos : (0 : ℝ) < m)
    (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ) (hδ_le_η6 : δ ≤ η ^ 6)
    (hbmax_mul : (bmax : ℝ) ≤ η / 20 * m) :
    (48 * m + 2 * η ^ 2 * bmax * m) /
      (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) ≤ 8 * η := by
  have hpi_sub_ge : (1 / 3 : ℝ) ≤ 1 - 2 / Real.pi := by
    linarith [div_le_div_of_nonneg_left zero_le_two (by norm_num : (0 : ℝ) < 3) Real.pi_gt_three.le]
  have hden_ge : η ^ 2 * (m : ℝ) ^ 2 / 36 ≤
      η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2 := by
    have h1 : (1 / 9 : ℝ) ≤ (1 - 2 / Real.pi) ^ 2 := by nlinarith
    have h2 : (m : ℝ) ^ 2 / 4 ≤ ((m : ℝ) - bmax) ^ 2 := by nlinarith
    have h12 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
      (sq_nonneg η)
    linarith [show η ^ 2 * ((1 / 9 : ℝ) * ((m : ℝ) ^ 2 / 4)) = η ^ 2 * (m : ℝ) ^ 2 / 36 by ring,
      show η ^ 2 * ((1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) =
        η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2 by ring]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hη3_le : η ^ 3 ≤ 1 / 1000 := by
    have := pow_le_pow_left₀ hη0.le hη_lt.le 3; norm_num at this; exact this
  have h1m : (1 : ℝ) ≤ 2 * η ^ 6 * m := by
    have := mul_le_mul_of_nonneg_right
      (hminv_le.trans (by linarith : 2 * δ ≤ 2 * η ^ 6)) hm_pos.le
    rwa [inv_mul_cancel₀ hm_pos.ne'] at this
  have hη3_m : 432 ≤ η ^ 3 * m := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * η ^ 3 ≤ 2 / 1000)
      (by positivity : 0 ≤ η ^ 3 * m), show 2 * η ^ 6 * m = 2 * η ^ 3 * (η ^ 3 * m) by ring]
  have h1728 : 1728 * (m : ℝ) ≤ 4 * η ^ 3 * (m : ℝ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hη3_m hm_pos.le,
      show η ^ 3 * m * m = η ^ 3 * (m : ℝ) ^ 2 by ring]
  have h72b : 72 * η ^ 2 * (bmax : ℝ) * m ≤ 4 * η ^ 3 * (m : ℝ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : 72 * (bmax : ℝ) ≤ 4 * η * m)
      (mul_nonneg (sq_nonneg η) hm_pos.le),
      show η ^ 2 * m * (72 * (bmax : ℝ)) = 72 * η ^ 2 * bmax * m by ring,
      show η ^ 2 * m * (4 * η * m) = 4 * η ^ 3 * (m : ℝ) ^ 2 by ring]
  linarith [show 8 * η * (η ^ 2 * (m : ℝ) ^ 2 / 36) = (8 * η ^ 3 * (m : ℝ) ^ 2) / 36 by ring]

/-- Elementary numerical reduction of the Theorem 4.6 upper bound in the small-`η` regime
(`η < 1 / 10`, `m ≥ 10 ^ 6`). -/
private theorem regular_bound_le {m bmax : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_ge : (10 ^ 6 : ℝ) ≤ m) (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ) (hδ_le_η6 : δ ≤ η ^ 6)
    (hlogm_gt1 : 1 < Real.log (m : ℝ))
    (hbmax_ge : 2 * √((m : ℝ) * Real.log (m : ℝ)) ≤ bmax)
    (hbmax_div : (bmax : ℝ) / m ≤ η / 20)
    (hpm_sharp : binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ)
    (hpm_sqrt : binomWeight m ((m - 1) / 2 + 1) ≤ √δ) :
    let v0 : ℝ := (1 - η) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
    let gam : ℝ := 1 / √(Real.pi * v0)
    binomWeight m ((m - 1) / 2 + 1) *
      (1 / √(1 + Real.pi * v0 / (2 * m)) +
        6 * gam / √Real.pi +
        Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
        (48 * m + 2 * η ^ 2 * bmax * m) /
          (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
        60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)) ≤
      2 / Real.pi * √δ + 985 * η * √δ := by
  intro v0 gam
  have hm_pos : (0 : ℝ) < m := by linarith
  have hpi_sub_ge : (1 / 3 : ℝ) ≤ 1 - 2 / Real.pi := by
    linarith [div_le_div_of_nonneg_left zero_le_two (by norm_num : (0 : ℝ) < 3) Real.pi_gt_three.le]
  have hbmax_mul : (bmax : ℝ) ≤ η / 20 * m := (div_le_iff₀ hm_pos).1 hbmax_div
  have hv0_ge : (m : ℝ) / 4 ≤ v0 := by
    dsimp only [v0]
    have hmb : (199 / 200 : ℝ) * (m : ℝ) ≤ (m : ℝ) - bmax := by nlinarith
    have h1 : (3 / 10 : ℝ) ≤ (1 - η) * (1 - 2 / Real.pi) := by nlinarith
    nlinarith
  have hv0_pos : 0 < v0 := by linarith
  have hinv_m_le_η2 : (m : ℝ)⁻¹ ≤ η ^ 2 := by
    have hη4 : 2 * η ^ 4 ≤ 1 := by
      have := pow_le_pow_left₀ hη0.le hη_lt.le 4; norm_num at this; linarith
    nlinarith [hminv_le.trans (by linarith : 2 * δ ≤ 2 * η ^ 6), sq_nonneg η,
      show (2 * η ^ 4) * η ^ 2 = 2 * η ^ 6 by ring]
  have hinv_sqrtm_le : 1 / √(m : ℝ) ≤ η :=
    (pow_le_pow_iff_left₀ (by positivity) hη0.le two_ne_zero).1 (by
      rwa [div_pow, one_pow, Real.sq_sqrt hm_pos.le, one_div])
  have hsqrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hterm1 := regular_main_term_le hδ0 hη0 hη_lt hm_pos hbmax_div hpm_sharp
  have hterm2 : 6 * gam / √Real.pi ≤ 12 * η := by
    have hgam_le : gam ≤ 2 / √(m : ℝ) := by
      have hle : (m : ℝ) / 4 ≤ Real.pi * v0 := by nlinarith [Real.pi_gt_three]
      have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity : 0 < (m : ℝ) / 4))
        (Real.sqrt_le_sqrt hle)
      rwa [Real.sqrt_div hm_pos.le, hsqrt4, one_div_div] at h1
    have hspi : (1 : ℝ) ≤ √Real.pi :=
      (Real.le_sqrt zero_le_one Real.pi_pos.le).2 (by linarith [Real.pi_gt_three])
    linarith [div_le_self (by positivity : 0 ≤ 6 * gam) hspi,
      show 2 / √(m : ℝ) = 2 * (1 / √(m : ℝ)) by ring]
  have hterm3 : Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) ≤ η := by
    have hrt_ge : (1000 : ℝ) ≤ √((m : ℝ) * Real.log (m : ℝ)) :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
    have hlb : √(2 * (m : ℝ) * Real.log (m : ℝ)) ≤ (bmax : ℝ) - 1 := by
      rw [mul_assoc, Real.sqrt_mul zero_le_two]
      have : √(2 : ℝ) ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      nlinarith [Real.sqrt_nonneg ((m : ℝ) * Real.log (m : ℝ))]
    have hsq : Real.log (m : ℝ) ≤ ((bmax : ℝ) - 1) ^ 2 / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlb 2
      rw [Real.sq_sqrt (by positivity)] at h2; linarith
    have hη5 : η ^ 5 ≤ 1 / 10 ^ 5 := by
      have := pow_le_pow_left₀ hη0.le hη_lt.le 5; norm_num at this ⊢; exact this
    have h2η6 : 2 * η ^ 6 ≤ η := by nlinarith [show η ^ 6 = η * η ^ 5 by ring]
    have hexp_inv : Real.exp (-Real.log (m : ℝ)) = (m : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hm_pos]
    exact (Real.exp_le_exp.2 (neg_le_neg hsq)).trans
      (hexp_inv.trans_le (hminv_le.trans (by linarith)))
  have hterm4 := regular_cheb_error_le hη0 hη_lt hm_pos hminv_le hδ_le_η6 hbmax_mul
  have hterm5 : 60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) ≤ 960 * η := by
    have hv0_32 : (m : ℝ) * √(m : ℝ) / 8 ≤ v0 ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv0_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hrt : √(m : ℝ) / 2 ≤ √v0 := by
        rw [show √(m : ℝ) / 2 = √((m : ℝ) / 4) by rw [Real.sqrt_div hm_pos.le, hsqrt4]]
        exact Real.sqrt_le_sqrt hv0_ge
      linarith [mul_le_mul hv0_ge hrt (by positivity) hv0_pos.le]
    have hrt_le : √(3 + η ^ 2 * m) ≤ 2 * η * √(m : ℝ) :=
      (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 (by
        rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
        have := mul_le_mul_of_nonneg_right hinv_m_le_η2 hm_pos.le
        rw [inv_mul_cancel₀ hm_pos.ne'] at this; linarith)
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hrt_le (by positivity))
      (by positivity) hv0_32).trans_eq ?_
    rw [div_div_eq_mul_div,
      show 60 * (m : ℝ) * (2 * η * √(m : ℝ)) * 8 = 960 * η * ((m : ℝ) * √(m : ℝ)) by ring,
      mul_div_cancel_right₀ _ (by positivity)]
  let err : ℝ := 6 * gam / √Real.pi + Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
    (48 * m + 2 * η ^ 2 * bmax * m) / (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
    60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ)
  have hmul_err := mul_le_mul hpm_sqrt (by linarith : err ≤ 981 * η)
    (by dsimp only [err]; positivity) (Real.sqrt_nonneg δ)
  rw [show 1 / √(1 + Real.pi * v0 / (2 * m)) + 6 * gam / √Real.pi +
      Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
      (48 * m + 2 * η ^ 2 * bmax * m) / (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
      60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ) =
      1 / √(1 + Real.pi * v0 / (2 * m)) + err by dsimp only [err]; ring, mul_add]
  linarith

/-- Sharp and coarse upper bounds on the middle binomial weight at `m = ⌊δ⁻¹⌋₊` in the
small-`η` regime (`η < 1 / 10`, `δ ≤ η ^ 6`, `m ≥ 10 ^ 6`). -/
private theorem binomWeight_mid_floor_inv_bounds {m : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_ge : 10 ^ 6 ≤ m) (hδinv_lt : δ⁻¹ < (m : ℝ) + 1)
    (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ) (hδ_le_η6 : δ ≤ η ^ 6) :
    binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ ∧
      binomWeight m ((m - 1) / 2 + 1) ≤ √δ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_ge_r : (10 ^ 6 : ℝ) ≤ m := by exact_mod_cast hm_ge
  have h1_div_mhalf : 1 / ((m : ℝ) - 1 / 2) ≤ δ * (1 + η) ^ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 1 / 2)]
    have hinv_le : (m : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hm_pos).2 (by linarith)
    have h1 : (m : ℝ) + 1 ≤ (1 + 2 * (m : ℝ)⁻¹) * ((m : ℝ) - 1 / 2) := by
      rw [show (1 + 2 * (m : ℝ)⁻¹) * ((m : ℝ) - 1 / 2) =
        (m : ℝ) - 1 / 2 + 2 * ((m : ℝ)⁻¹ * m) - (m : ℝ)⁻¹ by ring, inv_mul_cancel₀ hm_pos.ne']
      linarith
    have h4δ : 4 * δ ≤ η := by
      have h5 := pow_le_pow_left₀ hη0.le hη_lt.le 5; norm_num at h5
      nlinarith [show η ^ 6 = η * η ^ 5 by ring]
    have h2 : 1 + 2 * (m : ℝ)⁻¹ ≤ (1 + η) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left
      (hδinv_lt.le.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith)))) hδ0.le
    rw [mul_inv_cancel₀ hδ0.ne'] at h4; linarith
  have hpm_sharp : binomWeight m ((m - 1) / 2 + 1) ≤ √(2 / Real.pi) * (1 + η) * √δ := by
    have hrt : √(1 / ((m : ℝ) - 1 / 2)) ≤ (1 + η) * √δ :=
      (Real.sqrt_le_sqrt h1_div_mhalf).trans_eq
        (by rw [Real.sqrt_mul hδ0.le, Real.sqrt_sq (by linarith), mul_comm])
    refine (binomWeight_mid_lt_sqrt (by omega : 2 ≤ m)).le.trans ?_
    rw [show √(2 / (Real.pi * ((m : ℝ) - 1 / 2))) = √(2 / Real.pi) * √(1 / ((m : ℝ) - 1 / 2)) by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_one]]
    exact (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)).trans_eq (by ring)
  refine ⟨hpm_sharp, hpm_sharp.trans
    ((mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg δ)).trans_eq (one_mul _))⟩
  refine (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpi : 2 / Real.pi ≤ 2 / 3 :=
    div_le_div_of_nonneg_left zero_le_two (by norm_num) Real.pi_gt_three.le
  nlinarith

/-- Bounds on `bmax = ⌈2 √(m log m)⌉₊` in the small-`η` regime (`η < 1/10`, `δ < 10⁻⁶`). -/
private theorem bmax_small_eta_bounds {m : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 10 ^ 6) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hm_ge : (10 ^ 6 : ℝ) ≤ m) (hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ)
    (hlogm_gt1 : 1 < Real.log (m : ℝ)) (hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.exp 1 / δ))
    (hη_cube : η ^ 3 = √δ * Real.log (Real.exp 1 / δ)) (hsqrtδ_le_η3 : √δ ≤ η ^ 3) :
    let bmax : ℕ := ⌈2 * √((m : ℝ) * Real.log (m : ℝ))⌉₊
    2 ≤ bmax ∧ (bmax : ℝ) / m ≤ η / 20 ∧ bmax ≤ m / 2 := by
  intro bmax
  have hm_pos : (0 : ℝ) < m := by linarith
  have hb1 : 2 ≤ bmax := by
    have : (1 : ℝ) ≤ √((m : ℝ) * Real.log (m : ℝ)) :=
      (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith)
    exact_mod_cast (by linarith [Nat.le_ceil (2 * √((m : ℝ) * Real.log (m : ℝ)))] : (2 : ℝ) ≤ bmax)
  have hsqrt_mlogm : 2 * √((m : ℝ) * Real.log (m : ℝ)) ≤ 4 * (m : ℝ) * η ^ 3 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (by
      have hlogm_div_m : Real.log (m : ℝ) / m ≤ 2 * η ^ 6 :=
        calc Real.log (m : ℝ) / m = Real.log (m : ℝ) * (m : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ Real.log (Real.exp 1 / δ) * (2 * δ) :=
              mul_le_mul hlogm_le hminv_le (by positivity) (by linarith)
          _ = 2 * √δ * η ^ 3 := by
              rw [hη_cube, show 2 * √δ * (√δ * Real.log (Real.exp 1 / δ)) =
                2 * (√δ * √δ) * Real.log (Real.exp 1 / δ) by ring, Real.mul_self_sqrt hδ0.le]; ring
          _ ≤ 2 * η ^ 6 := by nlinarith [pow_nonneg hη0.le 3, show η ^ 3 * η ^ 3 = η ^ 6 by ring]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlogm_div_m (sq_nonneg (m : ℝ))
      rw [show (m : ℝ) ^ 2 * (Real.log (m : ℝ) / m) = (m : ℝ) * Real.log (m : ℝ) by
        rw [sq, mul_assoc, mul_div_cancel₀ _ hm_pos.ne']] at hmul
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ 2 * η ^ 6 by positivity])
  have hbmax_div : (bmax : ℝ) / m ≤ η / 20 := by
    have h1 : 1 / 2 ≤ (m : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_left hminv_le hm_pos.le
      rw [mul_inv_cancel₀ hm_pos.ne'] at this; linarith
    have h3 : (1 : ℝ) ≤ (m : ℝ) * √δ := by
      have := mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_left (by norm_num)).2 (by linarith) : √δ ≤ 1 / 1000)
        (mul_nonneg hm_pos.le (Real.sqrt_nonneg δ))
      rw [mul_assoc, Real.mul_self_sqrt hδ0.le] at this; linarith
    have hm_η3_ge1 : (1 : ℝ) ≤ (m : ℝ) * η ^ 3 := by nlinarith
    rw [div_le_iff₀ hm_pos]
    have hbmax_le_r : (bmax : ℝ) ≤ 5 * (m : ℝ) * η ^ 3 := by
      linarith [Nat.ceil_lt_add_one (a := 2 * √((m : ℝ) * Real.log (m : ℝ))) (by positivity)]
    have hη5 : 5 * η ^ 2 ≤ 1 / 20 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hη5 (mul_nonneg hm_pos.le hη0.le),
      show (m : ℝ) * η * (5 * η ^ 2) = 5 * m * η ^ 3 by ring,
      show (m : ℝ) * η * (1 / 20) = η / 20 * m by ring]
  have hb2 : bmax ≤ m / 2 := by
    have : 2 * bmax ≤ m := by
      exact_mod_cast (by nlinarith [(div_le_iff₀ hm_pos).1 hbmax_div] : 2 * (bmax : ℝ) ≤ m)
    omega
  exact ⟨hb1, hbmax_div, hb2⟩

/-- Explicit critical-index parameter choice `(t, s, K)` in the small-`η` regime satisfying the
tail-decay hypothesis `t² ≤ η² (1 - η²)^{-(s+1)}` and bounding `K δ`, `4 exp(-t²/2)`, and the
Littlewood–Offord term by `10 η √δ`. -/
private theorem exists_criticalIndex_params_small_eta {δ η : ℝ}
    (hδ0 : 0 < δ) (hη0 : 0 < η) (hη_lt : η < 1 / 10)
    (hlog_gt1 : 1 < Real.log δ⁻¹) (hδ_le_η6 : δ ≤ η ^ 6)
    (hη_cube : η ^ 3 = √δ * Real.log (Real.exp 1 / δ))
    (hpm_sqrt : binomWeight ⌊δ⁻¹⌋₊ ((⌊δ⁻¹⌋₊ - 1) / 2 + 1) ≤ √δ)
    (hm_ge : 1 ≤ ⌊δ⁻¹⌋₊) :
    ∃ (t : ℝ) (s K : ℕ), 0 < t ∧ t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ)) ∧ s < K ∧
      (K : ℝ) * δ ≤ 5 * η * √δ ∧
      4 * Real.exp (-(t ^ 2 / 2)) +
        √(2 / (Real.pi * (K - s : ℕ))) *
          (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) ≤ 5 * η * √δ := by
  set L₁ : ℝ := Real.log (Real.exp 1 / δ)
  have hL1_eq : L₁ = 1 + Real.log δ⁻¹ := by
    dsimp only [L₁]
    rw [Real.log_div (Real.exp_pos 1).ne' hδ0.ne', Real.log_exp, Real.log_inv]; ring
  have hL1_gt1 : 1 < L₁ := by linarith
  have hη2_le : η ^ 2 ≤ 1 / 100 := by nlinarith
  set t : ℝ := √(2 * Real.log δ⁻¹)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht_sq : t ^ 2 = 2 * Real.log δ⁻¹ := Real.sq_sqrt (by linarith)
  have ht_div_η_ge1 : 1 ≤ t ^ 2 / η ^ 2 := by rw [one_le_div (sq_pos_of_pos hη0), ht_sq]; linarith
  set s : ℕ := ⌈η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2)⌉₊
  set K : ℕ := s + ⌈η⁻¹ ^ 2⌉₊
  have hK : s < K := by have := Nat.ceil_pos.2 (by positivity : 0 < η⁻¹ ^ 2); omega
  have h1sub_pos : 0 < 1 - η ^ 2 := by linarith
  have hs : t ^ 2 ≤ η ^ 2 * (1 - η ^ 2) ^ (-(s + 1 : ℤ)) := by
    have h1 : 1 - η ^ 2 ≤ Real.exp (-(η ^ 2)) := by linarith [Real.add_one_le_exp (-(η ^ 2))]
    have h2 : (1 - η ^ 2) ^ (s + 1) ≤ Real.exp (-(((s + 1 : ℕ) : ℝ) * η ^ 2)) :=
      (pow_le_pow_left₀ h1sub_pos.le h1 (s + 1)).trans_eq (by rw [← Real.exp_natCast_mul, mul_neg])
    have h3 : Real.exp (((s + 1 : ℕ) : ℝ) * η ^ 2) ≤ (1 - η ^ 2) ^ (-(s + 1 : ℤ)) := by
      rw [show -(s + 1 : ℤ) = -((s + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast,
        show Real.exp (((s + 1 : ℕ) : ℝ) * η ^ 2) = (Real.exp (-(((s + 1 : ℕ) : ℝ) * η ^ 2)))⁻¹
          by rw [Real.exp_neg, inv_inv], inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (pow_pos h1sub_pos _) h2
    have h4 : Real.log (t ^ 2 / η ^ 2) ≤ ((s + 1 : ℕ) : ℝ) * η ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right
        (Nat.le_ceil _ : η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2) ≤ (s : ℝ)) (sq_nonneg η)
      conv_lhs at hmul =>
        rw [mul_assoc, mul_comm (Real.log _), ← mul_assoc, inv_pow,
          inv_mul_cancel₀ (sq_pos_of_pos hη0).ne', one_mul]
      push_cast; linarith [sq_nonneg η]
    have h5 : t ^ 2 / η ^ 2 ≤ (1 - η ^ 2) ^ (-(s + 1 : ℤ)) := by
      rw [← Real.exp_log (by positivity : 0 < t ^ 2 / η ^ 2)]; exact (Real.exp_le_exp.2 h4).trans h3
    rwa [div_le_iff₀ (sq_pos_of_pos hη0), mul_comm] at h5
  have hδ_le_ηsqrt : δ ≤ η * √δ := by
    have h1 : √δ ≤ η := by nlinarith [Real.sqrt_nonneg δ]
    exact (Real.mul_self_sqrt hδ0.le).symm.trans_le
      (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ))
  have hKδ_le : (K : ℝ) * δ ≤ 5 * η * √δ := by
    have hlog_ratio : Real.log (t ^ 2 / η ^ 2) ≤ 2 * L₁ := by
      have ht2_le : t ^ 2 ≤ Real.exp 1 ^ 2 / δ :=
        (by linarith : t ^ 2 ≤ 2 * L₁).trans <|
          (mul_le_mul (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
            (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 / δ)] :
              L₁ ≤ Real.exp 1 / δ) (by linarith) (Real.exp_pos 1).le).trans_eq (by ring)
      have hδ_le_η2 : δ ≤ η ^ 2 := by
        have h4 := pow_le_pow_left₀ hη0.le hη_lt.le 4; norm_num at h4
        nlinarith [sq_nonneg η, show η ^ 6 = η ^ 4 * η ^ 2 by ring]
      have hratio : t ^ 2 / η ^ 2 ≤ (Real.exp 1 / δ) ^ 2 :=
        (div_le_div₀ (by positivity) ht2_le hδ0 hδ_le_η2).trans_eq (by rw [div_pow, div_div, sq δ])
      exact (Real.log_le_log (by positivity) hratio).trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have hs_le : (s : ℝ) ≤ 2 * L₁ / η ^ 2 + 1 := by
      have hmul : η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2) ≤ 2 * L₁ / η ^ 2 := by
        rw [inv_pow, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hlog_ratio (sq_nonneg η)
      linarith [Nat.ceil_lt_add_one (a := η⁻¹ ^ 2 * Real.log (t ^ 2 / η ^ 2))
        (mul_nonneg (by positivity) (Real.log_nonneg ht_div_η_ge1))]
    have hdiff_le : (⌈η⁻¹ ^ 2⌉₊ : ℝ) ≤ L₁ / η ^ 2 + 1 := by
      have h1 : η⁻¹ ^ 2 ≤ L₁ / η ^ 2 := by
        rw [inv_pow, inv_eq_one_div]; exact div_le_div_of_nonneg_right hL1_gt1.le (sq_nonneg η)
      linarith [Nat.ceil_lt_add_one (a := η⁻¹ ^ 2) (by positivity)]
    have hK_le : (K : ℝ) ≤ 3 * L₁ / η ^ 2 + 2 := by
      dsimp only [K]; push_cast
      linarith [show 2 * L₁ / η ^ 2 + L₁ / η ^ 2 = 3 * L₁ / η ^ 2 by ring]
    have hterm_a : 3 * L₁ / η ^ 2 * δ = 3 * η * √δ := by
      rw [show 3 * L₁ / η ^ 2 * δ = 3 * (√δ * L₁) * √δ / η ^ 2 by
        conv_lhs => arg 2; rw [(Real.mul_self_sqrt hδ0.le).symm]
        ring, ← hη_cube]; field_simp
    linarith [mul_le_mul_of_nonneg_right hK_le hδ0.le,
      show (3 * L₁ / η ^ 2 + 2) * δ = 3 * L₁ / η ^ 2 * δ + 2 * δ by ring]
  have hexp_t_le : 4 * Real.exp (-(t ^ 2 / 2)) ≤ 4 * η * √δ := by
    rw [ht_sq, show 2 * Real.log δ⁻¹ / 2 = Real.log δ⁻¹ by ring,
      Real.exp_neg, Real.exp_log (inv_pos.2 hδ0), inv_inv]; linarith
  have hlo_term : √(2 / (Real.pi * (K - s : ℕ))) *
      (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) ≤ η * √δ := by
    have hKs_ge : η⁻¹ ^ 2 ≤ ((K - s : ℕ) : ℝ) := by
      rw [Nat.add_sub_cancel_left]; exact Nat.le_ceil _
    have hrt_le : √(2 / (Real.pi * ((K - s : ℕ) : ℝ))) ≤ η := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hη0.le)
      have h1 := div_le_div_of_nonneg_left zero_le_two (by positivity : 0 < Real.pi * η⁻¹ ^ 2)
        (mul_le_mul_of_nonneg_left hKs_ge Real.pi_pos.le)
      rw [show 2 / (Real.pi * η⁻¹ ^ 2) = 2 / Real.pi * η ^ 2 by
        rw [inv_pow, div_mul_eq_div_div, div_inv_eq_mul]] at h1
      have hpi1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
      nlinarith [sq_nonneg η]
    have hcM_le : (((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2)) ≤ √δ := by
      rw [← binomWeight_mid_eq_centralBinom hm_ge]; exact hpm_sqrt
    exact mul_le_mul hrt_le hcM_le (by positivity) hη0.le
  exact ⟨t, s, K, ht_pos, hs, hK, hKδ_le, by linarith⟩

/-- **Flagship quantitative bound**: every linear threshold function `f` satisfies
`NS_δ[f] ≤ (2 / π) √δ + 4000 δ ^ (2 / 3) (log (e / δ)) ^ (1 / 3)` for all `0 < δ ≤ 1 / 2`
[Peres2004], [Servedio2007], [ODonnell2014]. -/
theorem IsPTF.noiseSensitivity_le_two_div_pi_mul_sqrt_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤
      2 / Real.pi * √δ +
        4000 * δ ^ (2 / 3 : ℝ) * (Real.log (Real.exp 1 / δ)) ^ (1 / 3 : ℝ) := by
  set L₁ : ℝ := Real.log (Real.exp 1 / δ)
  set η : ℝ := δ ^ (1 / 6 : ℝ) * L₁ ^ (1 / 3 : ℝ)
  have hδinv_ge2 : (2 : ℝ) ≤ δ⁻¹ := (le_inv_comm₀ two_pos hδ0).2 (by linarith)
  have hL1_eq : L₁ = 1 + Real.log δ⁻¹ := by
    dsimp only [L₁]
    rw [Real.log_div (Real.exp_pos 1).ne' hδ0.ne', Real.log_exp, Real.log_inv]; ring
  have hL1_gt1 : 1 < L₁ := by linarith [Real.log_pos (by linarith : (1 : ℝ) < δ⁻¹)]
  have hη_pos : 0 < η := by positivity
  have hδsixth_le_η : δ ^ (1 / 6 : ℝ) ≤ η :=
    (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.one_le_rpow hL1_gt1.le (by norm_num)) (Real.rpow_nonneg hδ0.le _))
  have hη_mul_sqrt : η * √δ = δ ^ (2 / 3 : ℝ) * L₁ ^ (1 / 3 : ℝ) := by
    dsimp only [η]; rw [Real.sqrt_eq_rpow, mul_right_comm, ← Real.rpow_add hδ0]; norm_num
  have hη_cube : η ^ 3 = √δ * L₁ := by
    dsimp only [η]
    rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_natCast (L₁ ^ _),
      ← Real.rpow_mul hδ0.le, ← Real.rpow_mul (by linarith : 0 ≤ L₁)]; norm_num [Real.sqrt_eq_rpow]
  have hsqrtδ_le_η3 : √δ ≤ η ^ 3 := by nlinarith [Real.sqrt_nonneg δ]
  -- Case 1: large `η ≥ 1 / 10`.
  by_cases hη_large : 1 / 10 ≤ η
  · have hsqrt7 : √(7 : ℝ) ≤ 3 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    refine (hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul hδ0.le hδ1).trans
      ((mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 2 / Real.pi by positivity] :
        5 * √(7 : ℝ) / 16 ≤ 2 / Real.pi + 4000 * η) (Real.sqrt_nonneg δ)).trans_eq
        (by rw [add_mul, mul_assoc 4000, hη_mul_sqrt]; ring))
  -- Case 2: small `η < 1 / 10`, hence `δ < 10⁻⁶` and `m = ⌊δ⁻¹⌋₊ ≥ 10⁶`.
  have hη_lt : η < 1 / 10 := not_le.1 hη_large
  have hδ_lt : δ < 1 / 10 ^ 6 := by
    have h6 := pow_lt_pow_left₀ (hδsixth_le_η.trans_lt hη_lt) (Real.rpow_nonneg hδ0.le _)
      (by norm_num : 6 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le] at h6; norm_num at h6 ⊢; exact h6
  have hδ_le_η6 : δ ≤ η ^ 6 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg δ) hsqrtδ_le_η3 2
    rwa [Real.sq_sqrt hδ0.le, ← pow_mul] at hsq
  set m : ℕ := ⌊δ⁻¹⌋₊
  have hm_ge : 10 ^ 6 ≤ m := Nat.le_floor (by
    rw [Nat.cast_pow, Nat.cast_ofNat, le_inv_comm₀ (by positivity) hδ0]
    simpa only [one_div] using hδ_lt.le)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_ge_r : (10 ^ 6 : ℝ) ≤ m := by exact_mod_cast hm_ge
  have hm_le_δinv : (m : ℝ) ≤ δ⁻¹ := Nat.floor_le (inv_nonneg.2 hδ0.le)
  have hδinv_lt : δ⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
  have hminv_le : (m : ℝ)⁻¹ ≤ 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ hm_pos]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : δ⁻¹ ≤ 2 * (m : ℝ)) hδ0.le
    rw [mul_inv_cancel₀ hδ0.ne'] at h2; linarith
  obtain ⟨hpm_sharp, hpm_sqrt⟩ :=
    binomWeight_mid_floor_inv_bounds hδ0 hη_pos hη_lt hm_ge hδinv_lt hminv_le hδ_le_η6
  have hlogm_gt1 : 1 < Real.log (m : ℝ) :=
    Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) (exp_one_le_four.trans_lt (by linarith))
  have hlogm_le_L1 : Real.log (m : ℝ) ≤ L₁ := by linarith [Real.log_le_log hm_pos hm_le_δinv]
  set bmax : ℕ := ⌈2 * √((m : ℝ) * Real.log (m : ℝ))⌉₊
  obtain ⟨hb1, hbmax_div, hb2⟩ := bmax_small_eta_bounds hδ0 hδ_lt hη_pos hη_lt hm_ge_r hminv_le
    hlogm_gt1 hlogm_le_L1 hη_cube hsqrtδ_le_η3
  obtain ⟨t, s, K, ht_pos, hs, hK, hKδ_le, htail_le⟩ :=
    exists_criticalIndex_params_small_eta hδ0 hη_pos hη_lt
      (lt_of_lt_of_le hlogm_gt1 (Real.log_le_log hm_pos hm_le_δinv)) hδ_le_η6 hη_cube hpm_sqrt
      (by omega)
  let v0 : ℝ := (1 - η) * (1 - 2 / Real.pi) * ((m : ℝ) - bmax)
  let R : ℝ := binomWeight m ((m - 1) / 2 + 1) *
    (1 / √(1 + Real.pi * v0 / (2 * m)) + 6 * (1 / √(Real.pi * v0)) / √Real.pi +
      Real.exp (-(((bmax : ℝ) - 1) ^ 2 / (2 * m))) +
      (48 * m + 2 * η ^ 2 * bmax * m) / (η ^ 2 * (1 - 2 / Real.pi) ^ 2 * ((m : ℝ) - bmax) ^ 2) +
      60 * m * √(3 + η ^ 2 * m) / v0 ^ (3 / 2 : ℝ))
  have hR_le : R ≤ 2 / Real.pi * √δ + 985 * η * √δ :=
    regular_bound_le hδ0 hη_pos hη_lt hm_ge_r hminv_le hδ_le_η6 hlogm_gt1 (Nat.le_ceil _)
      hbmax_div hpm_sharp hpm_sqrt
  have hdich := noiseSensitivity_le_criticalIndex_dichotomy hf hδ0 hδ1 hη_pos (by linarith) ht_pos
    hs hK (R := R) fun k g' a' θ' hg' ha' hreg' =>
      noiseSensitivity_inv_le_of_regular hg' ha' hη_pos (by linarith) hreg' (by omega) hb1 hb2
        hη_pos (by linarith)
  have hgoal : max ((K : ℝ) * δ + R) ((K : ℝ) * δ + 4 * Real.exp (-(t ^ 2 / 2)) +
      √(2 / (Real.pi * (K - s : ℕ))) * (((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2))) ≤
      2 / Real.pi * √δ + 4000 * η * √δ :=
    max_le (by linarith [mul_nonneg hη_pos.le (Real.sqrt_nonneg δ)])
      (by linarith [mul_nonneg hη_pos.le (Real.sqrt_nonneg δ),
        show (0 : ℝ) ≤ 2 / Real.pi * √δ by positivity])
  exact (hdich.trans hgoal).trans_eq (by rw [mul_assoc 4000, hη_mul_sqrt]; ring)

/-- **Uniform asymptotic upper bound**: for every `ε > 0`, there is `δ₀ > 0` such that every
linear threshold function on any number of variables satisfies `NS_δ[f] ≤ (2 / π + ε) √δ` for
all `δ ∈ (0, δ₀)` [Peres2004], [ODonnell2014]. -/
theorem IsPTF.eventually_noiseSensitivity_le_two_div_pi_add {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f →
        noiseSensitivity δ f ≤ (2 / Real.pi + ε) * √δ := by
  refine ⟨min (1 / 2) ((ε / 8000) ^ 12), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδ n f hf
  have hδ0 : 0 < δ := hδ.1; have hδ1 : δ ≤ 1 / 2 := (lt_min_iff.1 hδ.2).1.le
  have hδ_ε : δ ≤ (ε / 8000) ^ 12 := (lt_min_iff.1 hδ.2).2.le
  have hmain := hf.noiseSensitivity_le_two_div_pi_mul_sqrt_add hδ0 hδ1
  set L₁ : ℝ := Real.log (Real.exp 1 / δ)
  have hL1_le : L₁ ≤ 8 * δ ^ (-(1 / 4 : ℝ)) := by
    have hlog4 : L₁ = 4 * Real.log ((Real.exp 1 / δ) ^ (1 / 4 : ℝ)) := by
      dsimp only [L₁]; rw [Real.log_rpow (by positivity)]; ring
    have hlog_le : Real.log ((Real.exp 1 / δ) ^ (1 / 4 : ℝ)) ≤ (Real.exp 1 / δ) ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (Real.exp 1 / δ) ^ (1 / 4 : ℝ))]
    have he16 : (Real.exp 1) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow (Real.exp_pos 1).le
        (exp_one_le_four.trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)))
        (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num)
    have hsplit : (Real.exp 1 / δ) ^ (1 / 4 : ℝ) =
        (Real.exp 1) ^ (1 / 4 : ℝ) * δ ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos 1).le (inv_nonneg.2 hδ0.le),
        Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le]
    rw [hsplit] at hlog4 hlog_le
    linarith [mul_le_mul_of_nonneg_right he16 (Real.rpow_nonneg hδ0.le (-(1 / 4 : ℝ)))]
  have hL1_third : L₁ ^ (1 / 3 : ℝ) ≤ 2 * δ ^ (-(1 / 12 : ℝ)) :=
    (Real.rpow_le_rpow (Real.log_nonneg (by
      rw [one_le_div hδ0]; linarith [Real.add_one_le_exp (1 : ℝ)])) hL1_le (by norm_num)).trans_eq
      (by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ0.le _),
          show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hδ0.le]
        norm_num)
  have hδ12 : δ ^ (1 / 12 : ℝ) ≤ ε / 8000 :=
    (Real.rpow_le_rpow hδ0.le hδ_ε (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
  have herr : 4000 * δ ^ (2 / 3 : ℝ) * L₁ ^ (1 / 3 : ℝ) ≤ ε * √δ := by
    refine (mul_le_mul_of_nonneg_left hL1_third (by positivity)).trans ?_
    rw [show 4000 * δ ^ (2 / 3 : ℝ) * (2 * δ ^ (-(1 / 12 : ℝ))) =
      8000 * (δ ^ (2 / 3 : ℝ) * δ ^ (-(1 / 12 : ℝ))) by ring,
      show 8000 * (δ ^ (2 / 3 : ℝ) * δ ^ (-(1 / 12 : ℝ))) = 8000 * δ ^ (1 / 12 : ℝ) * √δ by
        rw [← Real.rpow_add hδ0, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hδ0]; norm_num]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ12 (by norm_num))
      (Real.sqrt_nonneg δ)).trans_eq (by ring)
  linarith

/-- **Matching lower bound from odd majorities**: for every `0 < δ ≤ 1 / 2`, the supremum of
`NS_δ[f] / √δ` over all linear threshold functions is at least `2 / π` [ODonnell2014]. -/
theorem two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    2 / Real.pi ≤
      sSup {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
        IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ} := by
  set S : Set ℝ := {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
    IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ}
  have hbdd : BddAbove S := ⟨5 * √(7 : ℝ) / 16, by
    rintro r ⟨n, f, hf, rfl⟩
    rw [div_le_iff₀ (Real.sqrt_pos.2 hδ0)]
    exact hf.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul hδ0.le hδ1⟩
  have hlim_le : Real.arccos (1 - 2 * δ) / Real.pi / √δ ≤ sSup S :=
    le_of_tendsto ((tendsto_noiseSensitivity_majority hδ0.le (by linarith)).div_const √δ)
      (Eventually.of_forall fun m =>
        le_csSup hbdd ⟨2 * m + 1, majority (2 * m + 1), isPTF_one_threshold _ _, rfl⟩)
  have harccos : 2 * √δ ≤ Real.arccos (1 - 2 * δ) := by
    set θ : ℝ := Real.arcsin (√δ)
    have hsin : Real.sin θ = √δ :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg δ]) ((Real.sqrt_le_one).2 (by linarith))
    have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.2 (Real.sqrt_nonneg δ)
    have hθ_hi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hcos : Real.cos (2 * θ) = 1 - 2 * δ := by
      have h2 := Real.sin_sq_add_cos_sq θ
      rw [hsin, Real.sq_sqrt hδ0.le] at h2; linarith [Real.cos_two_mul θ]
    rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]; linarith [Real.sin_le hθ0]
  have hdiv_le : 2 / Real.pi ≤ Real.arccos (1 - 2 * δ) / Real.pi / √δ := by
    rw [show 2 / Real.pi = 2 * √δ / Real.pi / √δ by
      rw [div_right_comm, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hδ0).ne']]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right harccos Real.pi_pos.le) (Real.sqrt_nonneg δ)
  exact hdiv_le.trans hlim_le

/-- **Exact asymptotic constant `2 / π` in Peres's theorem**: as `δ → 0⁺`, the supremum of
`NS_δ[f] / √δ` over all linear threshold functions converges to `2 / π` [Peres2004],
[ODonnell2014]. -/
theorem tendsto_sSup_isPTF_one_noiseSensitivity_div_sqrt :
    Filter.Tendsto
      (fun δ : ℝ =>
        sSup {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
          IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.pi)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    IsPTF.eventually_noiseSensitivity_le_two_div_pi_add (ε := ε / 2) (by linarith)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num), fun δ hδ_pos hdist => ?_⟩
  have hδ0 : 0 < δ := hδ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hdist
  set S : Set ℝ := {r : ℝ | ∃ (n : ℕ) (f : BooleanFunction n),
    IsPTF 1 f ∧ r = noiseSensitivity δ f / √δ}
  have hlo : 2 / Real.pi ≤ sSup S :=
    two_div_pi_le_sSup_isPTF_one_noiseSensitivity_div_sqrt hδ0 (lt_min_iff.1 hdist).2.le
  have hhi : sSup S ≤ 2 / Real.pi + ε / 2 :=
    csSup_le ⟨_, 1, majority 1, isPTF_one_threshold _ _, rfl⟩ fun r hr => by
      rcases hr with ⟨n, f, hf, rfl⟩
      rw [div_le_iff₀ (Real.sqrt_pos.2 hδ0)]
      exact hδ₀ δ ⟨hδ0, (lt_min_iff.1 hdist).1⟩ n f hf
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]; linarith

end Cslib.BitString
