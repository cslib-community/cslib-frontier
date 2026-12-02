/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Single-Bit Strong Data Processing Inequality for the Binary Symmetric Channel

Proves the single-bit KL strong data processing inequality for the binary symmetric channel (BSC),
together with the resulting single-bit mutual-information contraction `I(U; N_ρ(X)) ≤ ρ² I(U; X)`
and binary erasure channel (BEC) identity `I(U; E_η(X)) = η I(U; X)`.

These single-bit steps support the heterogeneous vector-channel tensorization in
`CslibFrontier.Probability.SDPI.VectorChannel`, specializing the BSC/BEC case of
[PolyanskiyWu2017], §6.2, Theorem 20.

## Main definitions

* `Cslib.Probability.noisyBitChannel`: single-bit BSC `N_ρ` with flip probability `(1 - ρ) / 2`.
* `Cslib.Probability.erasureBitChannel`: single-bit BEC `E_η` with retention probability `η`.

## Main results

* `Cslib.Probability.binaryKL_bsc_le`: 1-bit KL contraction
  `D((1 - ρ)/2 + ρ q ‖ (1 - ρ)/2 + ρ p) ≤ ρ² D(q ‖ p)`.
* `Cslib.Probability.mutualInfo_noisyBit_le`: 1-bit BSC SDPI `I(U; N_ρ(X)) ≤ ρ² I(U; X)`.
* `Cslib.Probability.mutualInfo_erasureBit_eq`: 1-bit BEC identity `I(U; E_η(X)) = η I(U; X)`.

## References

* [Y. Polyanskiy and Y. Wu, *Strong Data-Processing Inequalities for Channels and Bayesian
  Networks*, Convexity and Concentration, Springer, 2017, §6.2, Theorem 20][PolyanskiyWu2017]
-/

public section

namespace Cslib.Probability

open scoped ENNReal unitInterval
open Cslib.Probability Cslib.Probability.PMF

variable {α β υ ω' : Type*}

section SingleBitSDPI

private lemma binaryKL_deriv_aux {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => binaryKL t p)
      (Real.log x - Real.log (1 - x) - (Real.log p - Real.log (1 - p))) x := by
  have hx_mem : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩
  have heq : (fun t : ℝ => binaryKL t p) =ᶠ[nhds x]
      fun t => t * Real.log (t / p) + (1 - t) * Real.log ((1 - t) / (1 - p)) := by
    refine Filter.eventually_of_mem hx_mem fun t _ => ?_
    exact binaryKL_eq_mul_log hp0 hp1
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hxp : x / p ≠ 0 := (div_pos hx0 hp0).ne'
  have h1xp : (1 - x) / (1 - p) ≠ 0 := (div_pos (sub_pos.mpr hx1) (sub_pos.mpr hp1)).ne'
  have hd_q1 : HasDerivAt (fun t : ℝ => t / p) (1 / p) x :=
    (hasDerivAt_id' x).div_const p
  have hd_l1 : HasDerivAt (fun t : ℝ => Real.log (t / p)) (x⁻¹) x := by
    have h := (Real.hasDerivAt_log hxp).comp x hd_q1
    convert h using 1
    · rfl
    · field_simp [hx0.ne', hp0.ne']
  have hd_t1 : HasDerivAt (fun t : ℝ => t * Real.log (t / p))
      (1 * Real.log (x / p) + x * x⁻¹) x :=
    (hasDerivAt_id' x).fun_mul hd_l1
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    convert (hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x) using 1
    ring
  have hd_q2 : HasDerivAt (fun t : ℝ => (1 - t) / (1 - p)) (-1 / (1 - p)) x :=
    hd_sub.div_const (1 - p)
  have hd_l2 : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - p))) (-((1 - x)⁻¹)) x := by
    have h := (Real.hasDerivAt_log h1xp).comp x hd_q2
    convert h using 1
    · rfl
    · field_simp [h1x, h1p]
  have hd_t2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - p)))
      (-1 * Real.log ((1 - x) / (1 - p)) + (1 - x) * (-((1 - x)⁻¹))) x :=
    hd_sub.fun_mul hd_l2
  have hd_sum := hd_t1.fun_add hd_t2
  refine (hd_sum.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.log_div hx0.ne' hp0.ne', Real.log_div h1x h1p,
    mul_inv_cancel₀ hx0.ne', mul_neg, mul_inv_cancel₀ h1x]
  ring

/-- **1-bit BSC KL strong data processing inequality**:
for `p ∈ (0, 1)`, `q ∈ [0, 1]`, and `ρ ∈ [0, 1]`, putting `T(x) = (1 - ρ)/2 + ρ * x`,
we have `binaryKL (T q) (T p) ≤ ρ^2 * binaryKL q p`. -/
theorem binaryKL_bsc_le {p q ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    binaryKL ((1 - ρ) / 2 + ρ * q) ((1 - ρ) / 2 + ρ * p) ≤ ρ ^ 2 * binaryKL q p := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp
  rcases hρ1.eq_or_lt with rfl | hρ_lt1
  · simp
  let T : ℝ → ℝ := fun x => (1 - ρ) / 2 + ρ * x
  have hT_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : T x ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [T]
    constructor <;> nlinarith
  have hTp : T p ∈ Set.Ioo (0 : ℝ) 1 := hT_mem hp0.le hp1.le
  let F : ℝ → ℝ := fun x => ρ ^ 2 * binaryKL x p - binaryKL (T x) (T p)
  let F' : ℝ → ℝ := fun x =>
    ρ ^ 2 * (Real.log x - Real.log (1 - x) - (Real.log p - Real.log (1 - p))) -
      ρ * (Real.log (T x) - Real.log (1 - T x) - (Real.log (T p) - Real.log (1 - T p)))
  have hFp : F p = 0 := by simp [F]
  have hF'p : F' p = 0 := by simp [F']
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    have h1 : Continuous fun x : ℝ => ρ ^ 2 * binaryKL x p :=
      continuous_const.mul (continuous_binaryKL_left p)
    have hT_cont : Continuous T := by fun_prop
    have h2 : Continuous fun x : ℝ => binaryKL (T x) (T p) :=
      (continuous_binaryKL_left (T p)).comp hT_cont
    exact (h1.sub h2).continuousOn
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := by
    intro x hx
    have hTx : T x ∈ Set.Ioo (0 : ℝ) 1 := hT_mem hx.1.le hx.2.le
    have hd1 := (binaryKL_deriv_aux hp0 hp1 hx.1 hx.2).const_mul (ρ ^ 2)
    have hdT : HasDerivAt T ρ x := by
      convert (hasDerivAt_const x ((1 - ρ) / 2)).fun_add ((hasDerivAt_id' x).const_mul ρ) using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ => binaryKL (T t) (T p))
        ((Real.log (T x) - Real.log (1 - T x) -
          (Real.log (T p) - Real.log (1 - T p))) * ρ) x :=
      (binaryKL_deriv_aux hTp.1 hTp.2 hTx.1 hTx.2).comp x hdT
    convert hd1.fun_sub hd2 using 1
    dsimp [F']
    ring
  let F'' : ℝ → ℝ := fun x => ρ ^ 2 * (1 / (x * (1 - x)) - 1 / (T x * (1 - T x)))
  have hF'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F' (F'' x) x := by
    intro x hx
    have hTx : T x ∈ Set.Ioo (0 : ℝ) 1 := hT_mem hx.1.le hx.2.le
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hTx0 : T x ≠ 0 := hTx.1.ne'
    have h1Tx : 1 - T x ≠ 0 := (sub_pos.mpr hTx.2).ne'
    have hd_log1x : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have hd := (Real.hasDerivAt_log h1x).comp x
        ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x))
      convert hd using 1
      · rfl
      · ring
    have hdT : HasDerivAt T ρ x := by
      convert (hasDerivAt_const x ((1 - ρ) / 2)).fun_add ((hasDerivAt_id' x).const_mul ρ) using 1
      ring
    have hd_logTx : HasDerivAt (fun t : ℝ => Real.log (T t)) (ρ / T x) x := by
      have hd := (Real.hasDerivAt_log hTx0).comp x hdT
      convert hd using 1
      · rfl
      · ring
    have hd_1Tx : HasDerivAt (fun t : ℝ => 1 - T t) (-ρ) x := by
      convert (hasDerivAt_const x 1).fun_sub hdT using 1
      ring
    have hd_log1Tx : HasDerivAt (fun t : ℝ => Real.log (1 - T t)) (-ρ / (1 - T x)) x := by
      have hd := (Real.hasDerivAt_log h1Tx).comp x hd_1Tx
      convert hd using 1
      · rfl
      · ring
    have hd_part1 : HasDerivAt
        (fun t : ℝ => ρ ^ 2 * (Real.log t - Real.log (1 - t) - (Real.log p - Real.log (1 - p))))
        (ρ ^ 2 * (x⁻¹ - (-1 / (1 - x)) - 0)) x :=
      (((Real.hasDerivAt_log hx0).fun_sub hd_log1x).fun_sub (hasDerivAt_const x _)).const_mul
        (ρ ^ 2)
    have hd_part2 : HasDerivAt
        (fun t : ℝ => ρ * (Real.log (T t) - Real.log (1 - T t) -
          (Real.log (T p) - Real.log (1 - T p))))
        (ρ * (ρ / T x - (-ρ / (1 - T x)) - 0)) x :=
      ((hd_logTx.fun_sub hd_log1Tx).fun_sub (hasDerivAt_const x _)).const_mul ρ
    convert hd_part1.fun_sub hd_part2 using 1
    dsimp [F'']
    field_simp [hx0, h1x, hTx0, h1Tx]
    ring
  have hF''_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F'' x := by
    intro x hx
    have hTx : T x ∈ Set.Ioo (0 : ℝ) 1 := hT_mem hx.1.le hx.2.le
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hprod_le : x * (1 - x) ≤ T x * (1 - T x) := by
      have hid : T x * (1 - T x) - x * (1 - x) = (1 - ρ ^ 2) * ((x - 1 / 2) ^ 2) := by
        dsimp [T]; ring
      have hρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x - 1 / 2)]
    have hinv : 1 / (T x * (1 - T x)) ≤ 1 / (x * (1 - x)) :=
      one_div_le_one_div_of_le hprod_pos hprod_le
    dsimp [F'']
    exact mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hinv)
  have hF'_mono : MonotoneOn F' (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro x hx
      have hTx : T x ∈ Set.Ioo (0 : ℝ) 1 := hT_mem hx.1.le hx.2.le
      have h1 : ContinuousAt (fun t : ℝ => Real.log t) x := Real.continuousAt_log hx.1.ne'
      have h2 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) x :=
        ContinuousAt.log (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hx.2).ne'
      have hT_cont : ContinuousAt T x := by fun_prop
      have h3 : ContinuousAt (fun t : ℝ => Real.log (T t)) x :=
        ContinuousAt.log hT_cont hTx.1.ne'
      have h4 : ContinuousAt (fun t : ℝ => Real.log (1 - T t)) x :=
        ContinuousAt.log (continuousAt_const.sub hT_cont) (sub_pos.mpr hTx.2).ne'
      exact (((h1.sub h2).sub continuousAt_const).const_mul (ρ ^ 2)).sub
        (((h3.sub h4).sub continuousAt_const).const_mul ρ) |>.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hF'_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hF'_deriv x hx).deriv]
      exact hF''_nonneg x hx
  have hF_left : AntitoneOn F (Set.Icc (0 : ℝ) p) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 p)
      (hF_cont.mono (Set.Icc_subset_Icc_right hp1.le)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF_deriv x ⟨hx.1, hx.2.trans hp1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp1⟩
      rw [(hF_deriv x hx_oo).deriv]
      have hle := hF'_mono hx_oo ⟨hp0, hp1⟩ hx.2.le
      linarith
  have hF_right : MonotoneOn F (Set.Icc p 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p 1)
      (hF_cont.mono (Set.Icc_subset_Icc_left hp0.le)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF_deriv x ⟨hp0.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0.trans hx.1, hx.2⟩
      rw [(hF_deriv x hx_oo).deriv]
      have hge := hF'_mono ⟨hp0, hp1⟩ hx_oo hx.1.le
      linarith
  have hFq : 0 ≤ F q := by
    rcases le_total q p with hqp | hpq
    · have h := hF_left ⟨hq.1, hqp⟩ ⟨hp0.le, le_rfl⟩ hqp
      linarith
    · have h := hF_right ⟨le_rfl, hp1.le⟩ ⟨hpq, hq.2⟩ hpq
      linarith
  dsimp [F] at hFq
  linarith

end SingleBitSDPI

section ChannelDefs

/-- Noise flip probability `(1 - ρ) / 2` in `[0, 1]` for bias parameter `ρ ∈ [0, 1]`. -/
private noncomputable def noisyFlipProb (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : I :=
  ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩

private lemma coe_noisyFlipProb (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ((noisyFlipProb ρ hρ : I) : ℝ) = (1 - ρ) / 2 := rfl

/-- Single-bit noisy channel `N_ρ`: flips bit `b` with probability `(1 - ρ) / 2`. -/
noncomputable def noisyBitChannel (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : PMF Bool :=
  (coin (noisyFlipProb ρ hρ)).map (fun flip => xor b flip)

lemma noisyBitChannel_apply_toReal (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b c : Bool) :
    (noisyBitChannel ρ hρ b c).toReal = if c = b then (1 + ρ) / 2 else (1 - ρ) / 2 := by
  rw [noisyBitChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> cases c <;> simp [coin_apply_toReal, coe_noisyFlipProb] <;> ring

private lemma noisyBitChannel_true_toReal (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (noisyBitChannel ρ hρ b true).toReal = (1 - ρ) / 2 + ρ * (if b then 1 else 0) := by
  rw [noisyBitChannel_apply_toReal]
  cases b <;> simp
  ring

/-- Single-bit erasure channel `E_η`: outputs `some b` with probability `η` and `none` with
probability `1 - η`. -/
noncomputable def erasureBitChannel (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    PMF (Option Bool) :=
  (coin ⟨η, hη⟩).map (fun keep => if keep then some b else none)

lemma erasureBitChannel_apply_toReal (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) (z : Option Bool) :
    (erasureBitChannel η hη b z).toReal =
      match z with
      | none => 1 - η
      | some c => if c = b then η else 0 := by
  rw [erasureBitChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases z with
  | none =>
    simp [coin_apply_toReal]
  | some c =>
    cases hb : b <;> cases hc : c <;> simp [coin_apply_toReal]

end ChannelDefs

section SingleBitMutualInfo

private lemma binaryKL_toReal_eq_negMulLog {q p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    binaryKL q p =
      -(Real.negMulLog q + Real.negMulLog (1 - q)) -
        (q * Real.log p + (1 - q) * Real.log (1 - p)) := by
  rw [binaryKL_eq_mul_log hp0 hp1]
  have h1 : q * Real.log (q / p) = -Real.negMulLog q - q * Real.log p := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Real.log_div hq0 hp0.ne', Real.negMulLog]; ring
  have h2 : (1 - q) * Real.log ((1 - q) / (1 - p)) =
      -Real.negMulLog (1 - q) - (1 - q) * Real.log (1 - p) := by
    by_cases hq1 : 1 - q = 0
    · simp [hq1]
    · rw [Real.log_div hq1 (sub_pos.mpr hp1).ne', Real.negMulLog]; ring
  linarith

private lemma map_snd_true_toReal_eq_sum [Fintype υ] (ν : PMF (υ × Bool)) :
    (ν.map Prod.snd true).toReal =
      ∑ u : υ, (ν.map Prod.fst u).toReal * (conditionalSnd ν u true).toReal := by
  classical
  have h1 : (ν.map Prod.snd true).toReal = ∑ u : υ, (ν (u, true)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.true_eq_false, add_zero]
    exact ENNReal.toReal_sum fun u _ => PMF.apply_ne_top ν (u, true)
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]

private lemma conditionalEntropy_bool_eq_sum [Fintype υ] (ν : PMF (υ × Bool)) :
    conditionalEntropy ν =
      ∑ u : υ, (ν.map Prod.fst u).toReal * entropy (conditionalSnd ν u) := by
  have hrec := bind_conditionalSnd ν
  nth_rw 1 [← hrec]
  exact conditionalEntropy_bind_pair (ν.map Prod.fst) (conditionalSnd ν)

private lemma mutualInfo_eq_sum_binaryKL [Fintype υ] (ν : PMF (υ × Bool)) :
    Real.log 2 * mutualInfo ν =
      ∑ u : υ, (ν.map Prod.fst u).toReal *
        binaryKL (conditionalSnd ν u true).toReal (ν.map Prod.snd true).toReal := by
  let w : υ → ℝ := fun u => (ν.map Prod.fst u).toReal
  let q : υ → ℝ := fun u => (conditionalSnd ν u true).toReal
  let p_bar : ℝ := (ν.map Prod.snd true).toReal
  have hp0 : 0 ≤ p_bar := ENNReal.toReal_nonneg
  have hp1 : p_bar ≤ 1 := toReal_apply_le_one _ _
  have hp_sum : p_bar = ∑ u : υ, w u * q u := map_snd_true_toReal_eq_sum ν
  have h1p_sum : 1 - p_bar = ∑ u : υ, w u * (1 - q u) := by
    have hsum_w : ∑ u : υ, w u = 1 := sum_toReal (ν.map Prod.fst)
    calc 1 - p_bar = (∑ u : υ, w u) - ∑ u : υ, w u * q u := by rw [hsum_w, hp_sum]
      _ = ∑ u : υ, w u * (1 - q u) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
  have hmi : mutualInfo ν = entropy (ν.map Prod.snd) - conditionalEntropy ν :=
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy ν
  rw [hmi, PMF.entropy_bool, conditionalEntropy_bool_eq_sum]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rcases hp0.eq_or_lt with hp_eq0 | hp_pos
  · have hsum_w0 : ∑ v : υ, w v * q v = 0 := by rw [← hp_sum, ← hp_eq0]
    have hzero : ∀ u : υ, w u * q u = 0 := fun u =>
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) |>.mp hsum_w0 u (Finset.mem_univ u)
    have hq_eq : ∀ u : υ, w u = 0 ∨ q u = 0 := fun u => mul_eq_zero.mp (hzero u)
    have hbin_snd : Real.binEntropy p_bar = 0 := by rw [← hp_eq0, Real.binEntropy_zero]
    have hcond_zero : ∑ u : υ, w u * entropy (conditionalSnd ν u) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rcases hq_eq u with hw | hqu
      · change w u = 0 at hw; simp [hw]
      · rw [PMF.entropy_bool]
        change w u * (Real.binEntropy (q u) / Real.log 2) = 0
        simp [hqu]
    have hrhs_zero : ∑ u : υ, w u * binaryKL (q u) p_bar = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rcases hq_eq u with hw | hqu
      · change w u = 0 at hw; simp [hw]
      · rw [← hp_eq0, hqu, binaryKL_self, mul_zero]
    change Real.log 2 * (Real.binEntropy p_bar / Real.log 2 -
        ∑ u : υ, w u * entropy (conditionalSnd ν u)) =
      ∑ u : υ, w u * binaryKL (q u) p_bar
    rw [hbin_snd, hcond_zero, hrhs_zero]
    simp
  rcases hp1.eq_or_lt with hp_eq1 | hp_lt1
  · have hzero : ∀ u : υ, w u * (1 - q u) = 0 := fun u =>
      Finset.sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg ENNReal.toReal_nonneg
        (sub_nonneg.mpr (toReal_apply_le_one _ _))) |>.mp (by rw [← h1p_sum, hp_eq1, sub_self]) u
        (Finset.mem_univ u)
    have hq_eq : ∀ u : υ, w u = 0 ∨ q u = 1 := fun u => by
      rcases mul_eq_zero.mp (hzero u) with hw | hqu
      · exact Or.inl hw
      · exact Or.inr (sub_eq_zero.mp hqu).symm
    have hbin_snd : Real.binEntropy p_bar = 0 := by rw [hp_eq1, Real.binEntropy_one]
    have hcond_zero : ∑ u : υ, w u * entropy (conditionalSnd ν u) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rcases hq_eq u with hw | hqu
      · change w u = 0 at hw; simp [hw]
      · rw [PMF.entropy_bool]
        change w u * (Real.binEntropy (q u) / Real.log 2) = 0
        simp [hqu]
    have hrhs_zero : ∑ u : υ, w u * binaryKL (q u) p_bar = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rcases hq_eq u with hw | hqu
      · change w u = 0 at hw; simp [hw]
      · rw [hp_eq1, hqu, binaryKL_self, mul_zero]
    change Real.log 2 * (Real.binEntropy p_bar / Real.log 2 -
        ∑ u : υ, w u * entropy (conditionalSnd ν u)) =
      ∑ u : υ, w u * binaryKL (q u) p_bar
    rw [hbin_snd, hcond_zero, hrhs_zero]
    simp
  have hlhs : Real.log 2 * (Real.binEntropy p_bar / Real.log 2 -
      ∑ u : υ, w u * entropy (conditionalSnd ν u)) =
      Real.binEntropy p_bar - ∑ u : υ, w u * Real.binEntropy (q u) := by
    have hterm (u : υ) : Real.log 2 * (w u * entropy (conditionalSnd ν u)) =
        w u * Real.binEntropy (q u) := by
      rw [PMF.entropy_bool]
      change Real.log 2 * (w u * (Real.binEntropy (q u) / Real.log 2)) =
        w u * Real.binEntropy (q u)
      field_simp [hlog2]
    rw [mul_sub, mul_div_cancel₀ _ hlog2, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => hterm u
  have hrhs : ∑ u : υ, w u * binaryKL (q u) p_bar =
      -(∑ u : υ, w u * Real.binEntropy (q u)) -
        (p_bar * Real.log p_bar + (1 - p_bar) * Real.log (1 - p_bar)) := by
    have hterm (u : υ) : w u * binaryKL (q u) p_bar =
        -(w u * Real.binEntropy (q u)) -
          ((w u * q u) * Real.log p_bar + (w u * (1 - q u)) * Real.log (1 - p_bar)) := by
      rw [binaryKL_toReal_eq_negMulLog hp_pos hp_lt1,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← hp_sum, ← h1p_sum]
  change Real.log 2 * (Real.binEntropy p_bar / Real.log 2 -
      ∑ u : υ, w u * entropy (conditionalSnd ν u)) =
    ∑ u : υ, w u * binaryKL (q u) p_bar
  rw [hlhs, hrhs, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

private lemma apply_noisyBit_marginal_fst (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)).map Prod.fst = ν.map Prod.fst := by
  rw [PMF.map_bind]
  have hconst : ∀ p : υ × Bool,
      ((noisyBitChannel ρ hρ p.2).map (p.1, ·)).map Prod.fst = PMF.pure p.1 := fun p => by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  simp_rw [hconst]
  rw [← PMF.bind_pure_comp]
  rfl

private lemma apply_noisyBit_snd_true_toReal [Finite υ] (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ((ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)).map Prod.snd true).toReal =
      (1 - ρ) / 2 + ρ * (ν.map Prod.snd true).toReal := by
  classical
  let := Fintype.ofFinite υ
  let jointY := ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)
  have h1 : (jointY.map Prod.snd true).toReal =
      ∑ u : υ, ∑ x : Bool, (ν (u, x)).toReal * (noisyBitChannel ρ hρ x true).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    conv_lhs =>
      arg 1; arg 2; ext u; rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.true_eq_false, add_zero]
    rw [ENNReal.toReal_sum fun u _ => PMF.apply_ne_top _ _]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hj (u : υ) : jointY (u, true) =
        ∑ x : Bool, ν (u, x) * noisyBitChannel ρ hρ x true := by
      rw [show jointY = ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·) from rfl,
        PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        cases x <;> simp [mul_comm]
      · intro v _ hvu
        simp [PMF.map_apply, hvu.symm]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [hj u, ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
  rw [h1]
  simp_rw [noisyBitChannel_true_toReal]
  have hp_eq : (ν.map Prod.snd true).toReal = ∑ u : υ, (ν (u, true)).toReal := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.true_eq_false, add_zero]
    exact ENNReal.toReal_sum fun u _ => PMF.apply_ne_top ν (u, true)
  have hsum_nu : ∑ u : υ, ∑ x : Bool, (ν (u, x)).toReal = 1 := by
    rw [← Fintype.sum_prod_type']
    exact sum_toReal ν
  have hsum_all :
      (∑ u : υ, ((ν (u, true)).toReal * ((1 - ρ) / 2) + (ν (u, false)).toReal * ((1 - ρ) / 2))) =
        (1 - ρ) / 2 := by
    calc (∑ u : υ, ((ν (u, true)).toReal * ((1 - ρ) / 2) +
            (ν (u, false)).toReal * ((1 - ρ) / 2)))
        = (∑ u : υ, ∑ x : Bool, (ν (u, x)).toReal) * ((1 - ρ) / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_bool]; ring
      _ = (1 - ρ) / 2 := by rw [hsum_nu, one_mul]
  calc (∑ u : υ, ∑ x : Bool, (ν (u, x)).toReal * ((1 - ρ) / 2 + ρ * if x then 1 else 0))
      = (∑ u : υ, ((ν (u, true)).toReal * ((1 - ρ) / 2) +
          (ν (u, false)).toReal * ((1 - ρ) / 2))) + ρ * ∑ u : υ, (ν (u, true)).toReal := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_bool]; simp; ring
    _ = (1 - ρ) / 2 + ρ * (ν.map Prod.snd true).toReal := by rw [hsum_all, hp_eq]

private lemma apply_noisyBit_conditionalSnd_true_toReal [Finite υ] (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {u : υ} (hu : (ν.map Prod.fst u).toReal ≠ 0) :
    (conditionalSnd (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) u true).toReal =
      (1 - ρ) / 2 + ρ * (conditionalSnd ν u true).toReal := by
  classical
  let := Fintype.ofFinite υ
  let jointY := ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)
  have hfst : jointY.map Prod.fst = ν.map Prod.fst := apply_noisyBit_marginal_fst ν ρ hρ
  have hw : (jointY.map Prod.fst u).toReal * (conditionalSnd jointY u true).toReal =
      (jointY (u, true)).toReal := by
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  have hw' : (ν.map Prod.fst u).toReal ≠ 0 := hu
  have hj : (jointY (u, true)).toReal =
      (ν (u, true)).toReal * ((1 - ρ) / 2 + ρ) + (ν (u, false)).toReal * ((1 - ρ) / 2) := by
    have hj_enn : jointY (u, true) =
        ν (u, true) * noisyBitChannel ρ hρ true true +
          ν (u, false) * noisyBitChannel ρ hρ false true := by
      rw [show jointY = ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·) from rfl,
        PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, Prod.mk.injEq, true_and,
          ↓reduceIte, Bool.true_eq_false, add_zero]
      · intro v _ hvu
        simp [PMF.map_apply, hvu.symm]
      · intro hu'; exact absurd (Finset.mem_univ _) hu'
    rw [hj_enn, ENNReal.toReal_add
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, noisyBitChannel_true_toReal,
      noisyBitChannel_true_toReal]
    simp
  have hnu_t :
      (ν (u, true)).toReal = (ν.map Prod.fst u).toReal * (conditionalSnd ν u true).toReal := by
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  have hnu_f : (ν (u, false)).toReal =
      (ν.map Prod.fst u).toReal * (1 - (conditionalSnd ν u true).toReal) := by
    rw [← toReal_false_eq_one_sub, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
  rw [hfst] at hw
  have heq : (ν.map Prod.fst u).toReal * (conditionalSnd jointY u true).toReal =
      (ν.map Prod.fst u).toReal * ((1 - ρ) / 2 + ρ * (conditionalSnd ν u true).toReal) := by
    rw [hw, hj, hnu_t, hnu_f]
    ring
  exact mul_left_cancel₀ hw' heq

/-- **1-bit BSC strong data processing inequality for mutual information**:
if `Y ~ N_ρ(X)`, then `I(U; Y) ≤ ρ^2 * I(U; X)`. -/
theorem mutualInfo_noisyBit_le [Finite υ] (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    mutualInfo (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) ≤
      ρ ^ 2 * mutualInfo ν := by
  let := Fintype.ofFinite υ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices h : Real.log 2 * mutualInfo (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) ≤
      Real.log 2 * (ρ ^ 2 * mutualInfo ν) from le_of_mul_le_mul_left h hlog2_pos
  let jointY := ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)
  rw [show Real.log 2 * (ρ ^ 2 * mutualInfo ν) = ρ ^ 2 * (Real.log 2 * mutualInfo ν) by ring,
    mutualInfo_eq_sum_binaryKL jointY, mutualInfo_eq_sum_binaryKL ν, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [apply_noisyBit_marginal_fst]
  by_cases hu : (ν.map Prod.fst u).toReal = 0
  · change (ν.map Prod.fst u).toReal * _ ≤ ρ ^ 2 * ((ν.map Prod.fst u).toReal * _)
    rw [hu]
    simp
  rw [apply_noisyBit_conditionalSnd_true_toReal ν ρ hρ hu, apply_noisyBit_snd_true_toReal]
  let p_bar := (ν.map Prod.snd true).toReal
  let qu := (conditionalSnd ν u true).toReal
  have hp0 : 0 ≤ p_bar := ENNReal.toReal_nonneg
  have hp1 : p_bar ≤ 1 := toReal_apply_le_one _ _
  have hqu_mem : qu ∈ Set.Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩
  have hw_nonneg : 0 ≤ (ν.map Prod.fst u).toReal := ENNReal.toReal_nonneg
  rcases hp0.eq_or_lt with hp_eq0 | hp_pos
  · have hsum0 : ∑ v : υ, (ν.map Prod.fst v).toReal * (conditionalSnd ν v true).toReal = 0 := by
      rw [← map_snd_true_toReal_eq_sum ν, hp_eq0]
    have hterm0 := Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) |>.mp hsum0 u (Finset.mem_univ u)
    have hqu0 : qu = 0 := (mul_eq_zero.mp hterm0).resolve_left hu
    change (ν.map Prod.fst u).toReal *
        binaryKL ((1 - ρ) / 2 + ρ * qu) ((1 - ρ) / 2 + ρ * p_bar) ≤
      ρ ^ 2 * ((ν.map Prod.fst u).toReal * binaryKL qu p_bar)
    rw [hqu0, ← hp_eq0, binaryKL_self, binaryKL_self]
    simp
  rcases hp1.eq_or_lt with hp_eq1 | hp_lt1
  · have hsum1 :
        ∑ v : υ, (ν.map Prod.fst v).toReal * (1 - (conditionalSnd ν v true).toReal) = 0 := by
      have hw1 : ∑ v : υ, (ν.map Prod.fst v).toReal = 1 := sum_toReal _
      have hm := map_snd_true_toReal_eq_sum ν
      simp only [mul_one_sub, Finset.sum_sub_distrib, hw1]
      linarith
    have hterm1 := Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (toReal_apply_le_one _ _))) |>.mp hsum1 u
      (Finset.mem_univ u)
    have hqu1 : qu = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hterm1).resolve_left hu) |>.symm
    change (ν.map Prod.fst u).toReal *
        binaryKL ((1 - ρ) / 2 + ρ * qu) ((1 - ρ) / 2 + ρ * p_bar) ≤
      ρ ^ 2 * ((ν.map Prod.fst u).toReal * binaryKL qu p_bar)
    rw [hqu1, hp_eq1, binaryKL_self, binaryKL_self]
    simp
  have hkl := binaryKL_bsc_le hp_pos hp_lt1 hqu_mem hρ.1 hρ.2
  calc (ν.map Prod.fst u).toReal *
        binaryKL ((1 - ρ) / 2 + ρ * qu) ((1 - ρ) / 2 + ρ * p_bar)
      ≤ (ν.map Prod.fst u).toReal * (ρ ^ 2 * binaryKL qu p_bar) :=
        mul_le_mul_of_nonneg_left hkl hw_nonneg
    _ = ρ ^ 2 * ((ν.map Prod.fst u).toReal * binaryKL qu p_bar) := by ring

private lemma mutualInfo_eq_zero_of_snd_const [Finite α] [Finite β] (m : PMF (α × β)) (b0 : β)
    (hb : ∀ p ∈ m.support, p.2 = b0) : mutualInfo m = 0 := by
  have hsnd_supp : (m.map Prod.snd).support.Subsingleton := by
    intro b₁ hb₁ b₂ hb₂
    rw [PMF.mem_support_map_iff] at hb₁ hb₂
    obtain ⟨p₁, hp₁, rfl⟩ := hb₁
    obtain ⟨p₂, hp₂, rfl⟩ := hb₂
    rw [hb p₁ hp₁, hb p₂ hp₂]
  have hsnd0 : entropy (m.map Prod.snd) = 0 :=
    entropy_eq_zero_of_subsingleton_support (m.map Prod.snd) hsnd_supp
  have h0 : 0 ≤ mutualInfo m := mutualInfo_nonneg m
  have hle : mutualInfo m ≤ entropy (m.map Prod.snd) := mutualInfo_le_entropy_map_snd m
  linarith

private lemma mutualInfo_eq_zero_of_const_map_snd [Finite α] [Finite β]
    (m : PMF ω') (A : ω' → α) (T : ω' → β) (b0 : β) (hb : ∀ w ∈ m.support, T w = b0) :
    mutualInfo (m.map fun w => (A w, T w)) = 0 := by
  refine mutualInfo_eq_zero_of_snd_const _ b0 fun p hp => ?_
  rw [PMF.mem_support_map_iff] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  exact hb w hw

/-- **1-bit erasure identity for mutual information**:
if `Z ~ E_η(X)` (`Z = some X` with probability `η`, `none` with probability `1 - η`),
then `I(U; Z) = η * I(U; X)`. -/
theorem mutualInfo_erasureBit_eq [Finite υ] (ν : PMF (υ × Bool))
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    mutualInfo (ν.bind fun p => (erasureBitChannel η hη p.2).map (p.1, ·)) =
      η * mutualInfo ν := by
  classical
  let jointZ := ν.bind fun p => (erasureBitChannel η hη p.2).map (p.1, ·)
  have hchain := mutualInfo_map_eq_add_sum jointZ Prod.fst Prod.snd
    (Option.isSome ∘ Prod.snd) Option.isSome (fun _ => rfl)
  have hid_map : jointZ.map (fun p : υ × Option Bool => (p.1, p.2)) = jointZ := PMF.map_id jointZ
  have hAB : jointZ.map (fun ω : υ × Option Bool => (ω.1, (Option.isSome ∘ Prod.snd) ω)) =
      (ν.map Prod.fst).bind fun u => (coin ⟨η, hη⟩).map (u, ·) := by
    dsimp [jointZ]
    rw [PMF.map_bind, PMF.bind_map]
    refine bind_congr_on_support ν _ _ fun p _ => ?_
    dsimp [erasureBitChannel]
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · (coin ⟨η, hη⟩)) (funext fun keep => ?_)
    cases keep <;> rfl
  have hB : jointZ.map (Option.isSome ∘ Prod.snd) = coin ⟨η, hη⟩ := by
    dsimp [jointZ]
    rw [PMF.map_bind]
    have hconst : ∀ p : υ × Bool,
        ((erasureBitChannel η hη p.2).map (p.1, ·)).map (Option.isSome ∘ Prod.snd) =
          coin ⟨η, hη⟩ := fun p => by
      dsimp [erasureBitChannel]
      rw [PMF.map_comp, PMF.map_comp]
      conv_rhs => rw [← PMF.map_id (coin ⟨η, hη⟩)]
      refine congrArg (PMF.map · (coin ⟨η, hη⟩)) (funext fun keep => ?_)
      cases keep <;> rfl
    simp_rw [hconst, PMF.bind_const]
  rw [hid_map, hAB, hB, mutualInfo_bind_map_prodMk, zero_add, Fintype.sum_bool] at hchain
  have hfalse : ((coin ⟨η, hη⟩ false).toReal *
      mutualInfo ((conditionalSnd (jointZ.map fun ω => ((Option.isSome ∘ Prod.snd) ω, ω)) false).map
        fun ω => (ω.1, ω.2))) = 0 := by
    by_cases hf : jointZ.map (Option.isSome ∘ Prod.snd) false = 0
    · rw [hB] at hf
      simp [hf]
    · have hf_cond : mutualInfo ((conditionalSnd
          (jointZ.map fun ω => ((Option.isSome ∘ Prod.snd) ω, ω)) false).map
          fun ω => (ω.1, ω.2)) = 0 := by
        refine mutualInfo_eq_zero_of_const_map_snd _ Prod.fst Prod.snd none fun p hp => ?_
        have hp' := eq_of_mem_support_conditionalSnd_map jointZ (Option.isSome ∘ Prod.snd) hf hp
        cases h2 : p.2 <;> simp [h2] at hp' ⊢
      rw [hf_cond, mul_zero]
  rw [hfalse, add_zero, coin_apply_toReal] at hchain
  simp only [↓reduceIte] at hchain
  rcases hη.1.eq_or_lt with rfl | hη_pos
  · simpa using hchain
  have htrue_ne : jointZ.map (Option.isSome ∘ Prod.snd) true ≠ 0 := by
    rw [hB, coin_apply]
    simp [hη_pos]
  have hcond_eq : conditionalSnd (jointZ.map fun ω => ((Option.isSome ∘ Prod.snd) ω, ω)) true =
      ν.map (fun p => (p.1, some p.2)) := by
    ext ⟨u, z⟩
    rw [conditionalSnd_map_prodMk_apply _ _ htrue_ne, hB, PMF.map_apply]
    cases z with
    | none =>
      simp only [Function.comp_def, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        ENNReal.zero_div]
      symm
      rw [tsum_eq_zero_iff]
      intro ⟨u', b'⟩
      simp
    | some b =>
      simp only [Function.comp_def, Option.isSome_some, ↓reduceIte]
      have hjz : jointZ (u, some b) = ν (u, b) * coin ⟨η, hη⟩ true := by
        have hbind : jointZ (u, some b) =
            ∑' p : υ × Bool, ν p * ((erasureBitChannel η hη p.2).map (p.1, ·)) (u, some b) :=
          PMF.bind_apply _ _ _
        rw [hbind]
        have hsum : (∑' p : υ × Bool, ν p * ((erasureBitChannel η hη p.2).map (p.1, ·)) (u,
          some b)) =
            ν (u, b) * ((erasureBitChannel η hη b).map (u, ·)) (u, some b) := by
          refine tsum_eq_single (u, b) fun ⟨u', b'⟩ hne => ?_
          rw [PMF.map_apply]
          have h0 : (∑' z' : Option Bool,
              if (u, some b) = (u', z') then erasureBitChannel η hη b' z' else 0) = 0 := by
            refine tsum_eq_zero_iff.mpr fun z' => ?_
            split_ifs with h
            · obtain ⟨rfl, hz'⟩ := Prod.mk.inj h
              have hb_ne : b ≠ b' := fun hbb' => hne (by rw [hbb'])
              rw [← hz', erasureBitChannel, PMF.map_apply]
              refine tsum_eq_zero_iff.mpr fun keep => ?_
              cases keep <;> simp [hb_ne]
            · rfl
          convert mul_zero _
          convert h0
        rw [hsum, PMF.map_apply, tsum_eq_single (some b) fun z' hz' => by simp [Ne.symm hz']]
        simp only [↓reduceIte, erasureBitChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp
      have hrhs : (∑' p : υ × Bool, if (u, some b) = (p.1, some p.2) then ν p else 0) =
        ν (u, b) := by
        rw [tsum_eq_single (u, b)]
        · simp
        · intro p hp
          exact ite_eq_right fun h => absurd (Prod.ext (Prod.mk.inj h).1.symm
            (Option.some.inj (Prod.mk.inj h).2).symm) hp
      have hc_ne0 : coin ⟨η, hη⟩ true ≠ 0 := by rw [coin_apply]; simp [hη_pos]
      have hc_top : coin ⟨η, hη⟩ true ≠ ⊤ := PMF.apply_ne_top _ _
      calc jointZ (u, some b) / coin ⟨η, hη⟩ true
          = (ν (u, b) * coin ⟨η, hη⟩ true) / coin ⟨η, hη⟩ true := by rw [hjz]
        _ = ν (u, b) := ENNReal.mul_div_cancel_right hc_ne0 hc_top
        _ = _ := by convert hrhs.symm
  rw [show (fun ω : υ × Option Bool => (ω.1, ω.2)) = id from funext fun _ => rfl,
    PMF.map_id] at hchain
  rw [hcond_eq, mutualInfo_map_congr ν Prod.fst (Option.some_injective (α := Bool))
    (fun _ _ => rfl)] at hchain
  rw [show (fun p : υ × Bool => (p.1, p.2)) = id from funext fun _ => rfl,
    PMF.map_id] at hchain
  exact hchain

end SingleBitMutualInfo

end Cslib.Probability
