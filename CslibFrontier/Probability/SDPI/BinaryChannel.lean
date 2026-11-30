/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strong Data Processing Inequality for the Binary Symmetric Channel

Proves the single-bit KL strong data processing inequality for the binary symmetric channel,
its chain-rule extension to `n`-bit inputs, and the conditional entropy comparison
`H(f(X) | E_{ρ²}(X)) ≤ H(f(X) | N_ρ(X))`.

## Provenance and Source Correspondence

* Single-bit and `n`-bit mutual-information SDPI (`mutualInfo_noisyChannel_le_erasureChannel`):
  corresponds to Polyanskiy–Wu (2017), *Strong data-processing inequalities for channels and
  Bayesian networks*, §3–4 (comparing the binary symmetric channel `N_ρ` with correlation `ρ`
  against the binary erasure channel `E_{ρ²}` with retention probability `ρ²`).
* Conditional-entropy comparison (`conditionalEntropy_erasureChannel_le_noisyChannel`):
  corresponds to Samorodnitsky (2016), *On the entropy of a function of a linear structure*,
  Theorem 1.1 (stated here for partial functions `f : (Fin n → Bool) → Option Bool` and
  homogeneous correlation `ρ ∈ [0, 1]`; see `VectorChannel.lean` for the heterogeneous
  per-coordinate bias extension `ρ : Fin k → [0, 1]`).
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
@[expose] noncomputable def noisyFlipProb (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : I :=
  ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩

@[simp]
lemma coe_noisyFlipProb (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ((noisyFlipProb ρ hρ : I) : ℝ) = (1 - ρ) / 2 := rfl

/-- Single-bit noisy channel `N_ρ`: flips bit `b` with probability `(1 - ρ) / 2`. -/
noncomputable def noisyBitChannel (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : PMF Bool :=
  (coin (noisyFlipProb ρ hρ)).map (fun flip => xor b flip)

lemma noisyBitChannel_apply_toReal (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b c : Bool) :
    (noisyBitChannel ρ hρ b c).toReal = if c = b then (1 + ρ) / 2 else (1 - ρ) / 2 := by
  rw [noisyBitChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> cases c <;> simp [coin_apply_toReal, coe_noisyFlipProb] <;> ring

lemma noisyBitChannel_true_toReal (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (noisyBitChannel ρ hρ b true).toReal = (1 - ρ) / 2 + ρ * (if b then 1 else 0) := by
  rw [noisyBitChannel_apply_toReal]
  cases b <;> simp
  ring

/-- `n`-bit noisy channel `N_ρ(x)`: flips each coordinate independently with probability
`(1 - ρ) / 2`. This coincides with `Cslib.BitString.bsc (noisyFlipProb ρ hρ) x`. -/
noncomputable def noisyChannel (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) : PMF (Fin n → Bool) :=
  Cslib.BitString.bsc (noisyFlipProb ρ hρ) x

lemma noisyChannel_eq_pi (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    noisyChannel n ρ hρ x = pi fun i => noisyBitChannel ρ hρ (x i) := by
  rw [noisyChannel, Cslib.BitString.bsc_eq_map, Cslib.BitString.bscNoise_eq_pi]
  ext y
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have hbool : ∀ a b c : Bool, a = b + c ↔ c = b + a := by decide
  have huniq : ∀ e : Fin n → Bool, y = x + e ↔ e = x + y := fun e => by
    constructor <;> intro h <;> funext i <;> exact (hbool _ _ _).mp (congrFun h i)
  simp_rw [huniq]
  rw [Fintype.sum_eq_single (x + y) (fun e he => ite_eq_right fun h => absurd h he)]
  simp only [↓reduceIte, pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [noisyBitChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hxyi : (x + y) i = xor (x i) (y i) := rfl
  cases hx : x i <;> cases hy : y i <;> simp [hxyi, hx, hy]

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

/-- `n`-bit erasure channel `E_η(x)`: keeps each coordinate independently with probability `η`. -/
noncomputable def erasureChannel (n : ℕ) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) : PMF (Fin n → Option Bool) :=
  pi fun i => erasureBitChannel η hη (x i)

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

lemma mutualInfo_eq_sum_binaryKL [Fintype υ] (ν : PMF (υ × Bool)) :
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

section NBitSDPI

private def splitFun {α : Type*} {n : ℕ} : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := Prod.ext rfl (by ext i; simp [Fin.tail])

private lemma noisyChannel_succ_apply (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x y : Fin (n + 1) → Bool) :
    noisyChannel (n + 1) ρ hρ x y =
      noisyBitChannel ρ hρ (x 0) (y 0) *
        noisyChannel n ρ hρ (Fin.tail x) (Fin.tail y) := by
  rw [noisyChannel_eq_pi, noisyChannel_eq_pi, pi_apply, pi_apply, Fin.prod_univ_succ]
  rfl

private lemma erasureChannel_succ_apply (n : ℕ) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin (n + 1) → Bool) (z : Fin (n + 1) → Option Bool) :
    erasureChannel (n + 1) η hη x z =
      erasureBitChannel η hη (x 0) (z 0) *
        erasureChannel n η hη (Fin.tail x) (Fin.tail z) := by
  rw [erasureChannel, erasureChannel, pi_apply, pi_apply, Fin.prod_univ_succ]
  rfl

lemma sq_mem_unit {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg ρ, by nlinarith [hρ.1, hρ.2]⟩

/-- Coupled joint distribution `(U, X, Y, Z)` with `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)`. -/
noncomputable def coupledChannels (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {υ : Type*}
    (μ : PMF (υ × (Fin n → Bool))) :
    PMF (υ × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Option Bool)) :=
  have hρ2 : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem_unit hρ
  μ.bind fun ux =>
    (noisyChannel n ρ hρ ux.2).bind fun y =>
      (erasureChannel n (ρ ^ 2) hρ2 ux.2).map fun z => (ux.1, ux.2, y, z)

private lemma coupledChannels_apply (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {υ : Type*}
    (μ : PMF (υ × (Fin n → Bool)))
    (u : υ) (x y : Fin n → Bool) (z : Fin n → Option Bool) :
    have hρ2 : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem_unit hρ
    coupledChannels n ρ hρ μ (u, x, y, z) =
      μ (u, x) * noisyChannel n ρ hρ x y * erasureChannel n (ρ ^ 2) hρ2 x z := by
  classical
  have hρ2 : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem_unit hρ
  rw [coupledChannels, PMF.bind_apply, tsum_eq_single (u, x)]
  · rw [PMF.bind_apply, tsum_eq_single y]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [Ne.symm hz']
    · intro y' hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' => by simp [hy'.symm], mul_zero]
  · intro ux' hux'
    rw [PMF.bind_apply]
    have h0 : (∑' y', noisyChannel n ρ hρ ux'.2 y' *
        ((erasureChannel n (ρ ^ 2) hρ2 ux'.2).map fun z' => (ux'.1, ux'.2, y', z')) (u, x, y, z)) =
        0 := by
      refine tsum_eq_zero_iff.mpr fun y' => ?_
      rw [PMF.map_apply]
      have h1 : (∑' a, if (u, x, y, z) = (ux'.1, ux'.2, y', a) then
          erasureChannel n (ρ ^ 2) hρ2 ux'.2 a else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun z' => ?_
        split_ifs with h
        · exfalso
          exact hux' (Prod.ext (congrArg Prod.fst h).symm (congrArg (Prod.fst ∘ Prod.snd) h).symm)
        · rfl
      convert mul_zero _
      convert h1
    rw [h0, mul_zero]

private lemma coupledChannels_map_UY (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin n → Bool))) :
    (coupledChannels n ρ hρ μ).map (fun t => (t.1, t.2.2.1)) =
      μ.bind fun ux => (noisyChannel n ρ hρ ux.2).map (ux.1, ·) := by
  dsimp [coupledChannels]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_congr_on_support μ _ _ fun ux _ => ?_
  have hc : ∀ (y : Fin n → Bool),
      (erasureChannel n (ρ ^ 2) (sq_mem_unit hρ) ux.2).map (fun _ => (ux.1, y)) =
        PMF.pure (ux.1, y) := fun y => PMF.map_const _ _
  simp_rw [hc]
  exact PMF.bind_pure_comp (ux.1, ·) (noisyChannel n ρ hρ ux.2)

private lemma coupledChannels_map_UZ (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin n → Bool))) :
    have hρ2 : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem_unit hρ
    (coupledChannels n ρ hρ μ).map (fun t => (t.1, t.2.2.2)) =
      μ.bind fun ux => (erasureChannel n (ρ ^ 2) hρ2 ux.2).map (ux.1, ·) := by
  dsimp [coupledChannels]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

/-- Pointwise evaluation of a mapped conditional distribution `conditionalSnd` on a projection. -/
theorem cond_map_eval {Ω γ δ : Type*} [Fintype Ω] [DecidableEq γ]
    [DecidableEq δ] (C : PMF Ω) (proj : Ω → γ) (c : γ) (hc : (C.map proj) c ≠ 0)
    (g : Ω → δ) (a : δ) :
    ((conditionalSnd (C.map fun t => (proj t, t)) c).map g) a =
      (∑ t : Ω, if proj t = c ∧ g t = a then C t else 0) / (C.map proj) c := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [conditionalSnd_map_prodMk_apply _ _ hc]
  have hterm (t : Ω) :
      (if a = g t then (if proj t = c then C t else 0) / (C.map proj) c else 0) =
        (if proj t = c ∧ g t = a then C t else 0) / (C.map proj) c := by
    by_cases h1 : proj t = c <;> by_cases h2 : g t = a
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]

private lemma cond_Y'_law [Finite υ] (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin (n + 1) → Bool))) (y' : Fin n → Bool)
    (hy' : ((coupledChannels (n + 1) ρ hρ μ).map fun t => Fin.tail t.2.2.1) y' ≠ 0) :
    let C := coupledChannels (n + 1) ρ hρ μ
    let cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
    cond.map (fun t => (t.1, t.2.2.1 0)) =
      (cond.map fun t => (t.1, t.2.1 0)).bind (fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) ∧
    cond.map (fun t => (t.1, t.2.2.2 0)) =
      (cond.map fun t => (t.1, t.2.1 0)).bind
        (fun p => (erasureBitChannel (ρ ^ 2) (sq_mem_unit hρ) p.2).map (p.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  have hρ2 : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem_unit hρ
  set C := coupledChannels (n + 1) ρ hρ μ
  set cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
  let marg := (C.map fun t => Fin.tail t.2.2.1) y'
  have hbase (u : υ) (x0 : Bool) :
      (cond.map fun t => (t.1, t.2.1 0)) (u, x0) =
        (∑ x' : Fin n → Bool, μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y') / marg := by
    rw [cond_map_eval C (fun t => Fin.tail t.2.2.1) y' hy']
    refine congrArg (· / marg) ?_
    calc (∑ t, if Fin.tail t.2.2.1 = y' ∧ (t.1, t.2.1 0) = (u, x0) then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            ∑ z : Fin (n + 1) → Option Bool,
              if Fin.tail y = y' ∧ (u₁, x 0) = (u, x0) then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            if Fin.tail y = y' ∧ x 0 = x0 then
              ∑ z : Fin (n + 1) → Option Bool, C (u, x, y, z) else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              by_cases hcond : Fin.tail y = y' ∧ x 0 = x0
              · simp [hcond]
              · simp [hcond]
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => ?_
              simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            if Fin.tail y = y' ∧ x 0 = x0 then
              μ (u, x) * noisyChannel (n + 1) ρ hρ x y else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            split_ifs
            · simp_rw [C, coupledChannels_apply, ← Finset.mul_sum]
              have hz : (∑ z : Fin (n + 1) →
                Option Bool, erasureChannel (n + 1) (ρ ^ 2) hρ2 x z) = 1 := by
                simpa [tsum_fintype] using (erasureChannel (n + 1) (ρ ^ 2) hρ2 x).tsum_coe
              rw [hz, mul_one]
            · rfl
      _ = ∑ p : Bool × (Fin n → Bool), ∑ q : Bool × (Fin n → Bool),
            if q.2 = y' ∧ p.1 = x0 then
              μ (u, Fin.cons p.1 p.2) *
                (noisyBitChannel ρ hρ p.1 q.1 * noisyChannel n ρ hρ p.2 q.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitFun.symm _ _ fun p =>
              Fintype.sum_equiv splitFun.symm _ _ fun q => ?_
            have hq2 : Fin.tail (splitFun.symm q) = q.2 := by ext i; simp [splitFun, Fin.tail]
            have hp1 : (splitFun.symm p) 0 = p.1 := rfl
            rw [hq2, hp1]
            split_ifs
            · rw [noisyChannel_succ_apply]
              rfl
            · rfl
      _ = ∑ x' : Fin n → Bool, μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y' := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x0]
            · refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Fintype.sum_prod_type]
              have hy0 : (∑ y₀ : Bool, ∑ q' : Fin n → Bool,
                  if q' = y' ∧ x0 = x0 then
                    μ (u, Fin.cons x0 x') * (noisyBitChannel ρ hρ x0 y₀ * noisyChannel n ρ hρ x' q')
                  else 0) =
                  (μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y') *
                    ∑ y₀ : Bool, noisyBitChannel ρ hρ x0 y₀ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y₀ _ => ?_
                rw [Finset.sum_eq_single y']
                · split_ifs with h
                  · ring
                  · exact absurd ⟨rfl, rfl⟩ h
                · intro q' _ hq'; simp [hq']
                · intro hy'mem; exact absurd (Finset.mem_univ _) hy'mem
              have hyb : (∑ y₀ : Bool, noisyBitChannel ρ hρ x0 y₀) = 1 := by
                simpa [tsum_fintype] using (noisyBitChannel ρ hρ x0).tsum_coe
              rw [hy0, hyb, mul_one]
            · intro b _ hb
              refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun q _ => ?_
              exact ite_eq_right fun h => absurd h.2 hb
            · intro hx0; exact absurd (Finset.mem_univ _) hx0
  constructor
  · ext ⟨u, y0⟩
    rw [cond_map_eval C (fun t => Fin.tail t.2.2.1) y' hy', PMF.bind_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hrhs : (∑ u₁ : υ, ∑ x0 : Bool, (cond.map fun t => (t.1, t.2.1 0)) (u₁, x0) *
        ((noisyBitChannel ρ hρ x0).map (u₁, ·)) (u, y0)) =
        ∑ x0 : Bool, ((∑ x' : Fin n → Bool, μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y') *
          noisyBitChannel ρ hρ x0 y0) / marg := by
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [hbase, PMF.map_apply, tsum_eq_single y0 (fun b hb => by simp [Ne.symm hb])]
        simp [div_eq_mul_inv, mul_right_comm]
      · intro u₁ _ hu₁
        refine Finset.sum_eq_zero fun x0 _ => ?_
        simp [PMF.map_apply, hu₁.symm]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [hrhs]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    refine congrArg (· * marg⁻¹) ?_
    calc (∑ t, if Fin.tail t.2.2.1 = y' ∧ (t.1, t.2.2.1 0) = (u, y0) then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            ∑ z : Fin (n + 1) → Option Bool,
              if Fin.tail y = y' ∧ (u₁, y 0) = (u, y0) then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            if Fin.tail y = y' ∧ y 0 = y0 then
              μ (u, x) * noisyChannel (n + 1) ρ hρ x y else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              simp only [Prod.mk.injEq, true_and]
              split_ifs with h
              · have hsum : (∑ z : Fin (n + 1) → Option Bool, C (u, x, y, z)) =
                    (μ (u, x) * noisyChannel (n + 1) ρ hρ x y) *
                      ∑ z : Fin (n + 1) → Option Bool, erasureChannel (n + 1) (ρ ^ 2) hρ2 x z := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  dsimp only [C]
                  rw [coupledChannels_apply]
                have hz : (∑ z : Fin (n + 1) → Option Bool,
                    erasureChannel (n + 1) (ρ ^ 2) hρ2 x z) = 1 := by
                  simpa [tsum_fintype] using (erasureChannel (n + 1) (ρ ^ 2) hρ2 x).tsum_coe
                rw [hsum, hz, mul_one]
              · exact Finset.sum_const_zero
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => ?_
              simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ p : Bool × (Fin n → Bool), ∑ q : Bool × (Fin n → Bool),
            if q.2 = y' ∧ q.1 = y0 then
              μ (u, Fin.cons p.1 p.2) *
                (noisyBitChannel ρ hρ p.1 q.1 * noisyChannel n ρ hρ p.2 q.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitFun.symm _ _ fun p =>
              Fintype.sum_equiv splitFun.symm _ _ fun q => ?_
            have hq1 : (splitFun.symm q) 0 = q.1 := rfl
            have hq2 : Fin.tail (splitFun.symm q) = q.2 := by ext i; simp [splitFun, Fin.tail]
            rw [hq1, hq2]
            split_ifs
            · rw [noisyChannel_succ_apply]; rfl
            · rfl
      _ = ∑ x0 : Bool, (∑ x' : Fin n → Bool, μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y') *
            noisyBitChannel ρ hρ x0 y0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single y0]
            · rw [Finset.sum_eq_single y']
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x' _ => ?_
                simp only [and_self, ↓reduceIte]
                ring
              · intro q' _ hq'; refine Finset.sum_eq_zero fun x' _ => by simp [hq']
              · intro hy'm; exact absurd (Finset.mem_univ _) hy'm
            · intro q₀ _ hq₀; refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun x' _ =>
                by simp [hq₀]
            · intro hy0m; exact absurd (Finset.mem_univ _) hy0m
  · ext ⟨u, z0⟩
    rw [cond_map_eval C (fun t => Fin.tail t.2.2.1) y' hy', PMF.bind_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hrhs : (∑ u₁ : υ, ∑ x0 : Bool, (cond.map fun t => (t.1, t.2.1 0)) (u₁, x0) *
        ((erasureBitChannel (ρ ^ 2) hρ2 x0).map (u₁, ·)) (u, z0)) =
        ∑ x0 : Bool, ((∑ x' : Fin n → Bool, μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y') *
          erasureBitChannel (ρ ^ 2) hρ2 x0 z0) / marg := by
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [hbase, PMF.map_apply, tsum_eq_single z0 (fun b hb => by simp [Ne.symm hb])]
        simp [div_eq_mul_inv, mul_right_comm]
      · intro u₁ _ hu₁
        refine Finset.sum_eq_zero fun x0 _ => ?_
        simp [PMF.map_apply, hu₁.symm]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [hrhs]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    refine congrArg (· * marg⁻¹) ?_
    calc (∑ t, if Fin.tail t.2.2.1 = y' ∧ (t.1, t.2.2.2 0) = (u, z0) then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            ∑ z : Fin (n + 1) → Option Bool,
              if Fin.tail y = y' ∧ (u₁, z 0) = (u, z0) then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool, ∑ z : Fin (n + 1) → Option Bool,
            if Fin.tail y = y' ∧ z 0 = z0 then
              μ (u, x) * noisyChannel (n + 1) ρ hρ x y * erasureChannel (n +
                1) (ρ ^ 2) hρ2 x z else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                Finset.sum_congr rfl fun z _ => ?_
              by_cases hcond : Fin.tail y = y' ∧ z 0 = z0
              · simp [hcond, C, coupledChannels_apply]
              · simp [hcond]
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => ?_
              simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ p : Bool × (Fin n → Bool), ∑ q : Bool × (Fin n → Bool),
            ∑ r : Option Bool × (Fin n → Option Bool),
              if q.2 = y' ∧ r.1 = z0 then
                μ (u, Fin.cons p.1 p.2) *
                  (noisyBitChannel ρ hρ p.1 q.1 * noisyChannel n ρ hρ p.2 q.2) *
                  (erasureBitChannel (ρ ^ 2) hρ2 p.1 r.1 *
                    erasureChannel n (ρ ^ 2) hρ2 p.2 r.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitFun.symm _ _ fun p =>
              Fintype.sum_equiv splitFun.symm _ _ fun q =>
                Fintype.sum_equiv splitFun.symm _ _ fun r => ?_
            have hq2 : Fin.tail (splitFun.symm q) = q.2 := by ext i; simp [splitFun, Fin.tail]
            have hr1 : (splitFun.symm r) 0 = r.1 := rfl
            rw [hq2, hr1]
            split_ifs
            · rw [noisyChannel_succ_apply, erasureChannel_succ_apply]
              rfl
            · rfl
      _ = ∑ x0 : Bool, (∑ x' : Fin n → Bool, μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y') *
            erasureBitChannel (ρ ^ 2) hρ2 x0 z0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            dsimp only
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y']
            · simp_rw [Fintype.sum_prod_type]
              have hinner (q0 : Bool) :
                  (∑ r0 : Option Bool, ∑ r' : Fin n → Option Bool,
                    if True ∧ r0 = z0 then
                      μ (u, Fin.cons x0 x') *
                        (noisyBitChannel ρ hρ x0 q0 * noisyChannel n ρ hρ x' y') *
                        (erasureBitChannel (ρ ^ 2) hρ2 x0 r0 *
                          erasureChannel n (ρ ^ 2) hρ2 x' r') else 0) =
                    (μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y' *
                      erasureBitChannel (ρ ^ 2) hρ2 x0 z0) * noisyBitChannel ρ hρ x0 q0 *
                        ∑ r' : Fin n → Option Bool, erasureChannel n (ρ ^ 2) hρ2 x' r' := by
                rw [Finset.sum_eq_single z0]
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  split_ifs with h
                  · ring
                  · exact absurd ⟨trivial, rfl⟩ h
                · intro r0 _ hr0; refine Finset.sum_eq_zero fun r' _ => by simp [hr0]
                · intro hz0m; exact absurd (Finset.mem_univ _) hz0m
              have hsum1 :
                  (∑ q0 : Bool, ∑ r0 : Option Bool, ∑ r' : Fin n → Option Bool,
                    if True ∧ r0 = z0 then
                      μ (u, Fin.cons x0 x') *
                        (noisyBitChannel ρ hρ x0 q0 * noisyChannel n ρ hρ x' y') *
                        (erasureBitChannel (ρ ^ 2) hρ2 x0 r0 *
                          erasureChannel n (ρ ^ 2) hρ2 x' r') else 0) =
                    (μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y' *
                      erasureBitChannel (ρ ^ 2) hρ2 x0 z0) *
                      ((∑ q0 : Bool, noisyBitChannel ρ hρ x0 q0) *
                        (∑ r' : Fin n → Option Bool, erasureChannel n (ρ ^ 2) hρ2 x' r')) := by
                calc (∑ q0 : Bool, ∑ r0 : Option Bool, ∑ r' : Fin n → Option Bool,
                        if True ∧ r0 = z0 then
                          μ (u, Fin.cons x0 x') *
                            (noisyBitChannel ρ hρ x0 q0 * noisyChannel n ρ hρ x' y') *
                            (erasureBitChannel (ρ ^ 2) hρ2 x0 r0 *
                              erasureChannel n (ρ ^ 2) hρ2 x' r') else 0)
                    = ∑ q0 : Bool, (μ (u, Fin.cons x0 x') * noisyChannel n ρ hρ x' y' *
                        erasureBitChannel (ρ ^ 2) hρ2 x0 z0) * noisyBitChannel ρ hρ x0 q0 *
                        ∑ r' : Fin n → Option Bool, erasureChannel n (ρ ^ 2) hρ2 x' r' :=
                      Finset.sum_congr rfl fun q0 _ => hinner q0
                  _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
              have hq0 : (∑ q0 : Bool, noisyBitChannel ρ hρ x0 q0) = 1 := by
                simpa [tsum_fintype] using (noisyBitChannel ρ hρ x0).tsum_coe
              have hr' : (∑ r' : Fin n → Option Bool, erasureChannel n (ρ ^ 2) hρ2 x' r') = 1 := by
                simpa [tsum_fintype] using (erasureChannel n (ρ ^ 2) hρ2 x').tsum_coe
              rw [hsum1, hq0, hr', mul_one, mul_one]
            · intro q' _ hq'
              refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq']
            · intro hy'm; exact absurd (Finset.mem_univ _) hy'm

private lemma cond_Z0_law [Finite υ] (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin (n + 1) → Bool))) (z0 : Option Bool)
    (hz0 : ((coupledChannels (n + 1) ρ hρ μ).map fun t => t.2.2.2 0) z0 ≠ 0) :
    (conditionalSnd ((coupledChannels (n + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0).map
        (fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)) =
      coupledChannels n ρ hρ
        ((conditionalSnd ((coupledChannels (n + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0).map
          fun t => (t.1, Fin.tail t.2.1)) := by
  classical
  let := Fintype.ofFinite υ
  have hρ2 : ρ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := sq_mem_unit hρ
  set C := coupledChannels (n + 1) ρ hρ μ
  set cond := conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0
  let marg := (C.map fun t => t.2.2.2 0) z0
  have hbase (u : υ) (x' : Fin n → Bool) :
      (cond.map fun t => (t.1, Fin.tail t.2.1)) (u, x') =
        (∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel (ρ ^ 2) hρ2 x0 z0) / marg := by
    rw [cond_map_eval C (fun t => t.2.2.2 0) z0 hz0]
    refine congrArg (· / marg) ?_
    calc (∑ t, if t.2.2.2 0 = z0 ∧ (t.1, Fin.tail t.2.1) = (u, x') then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
            ∑ z : Fin (n + 1) → Option Bool,
              if z 0 = z0 ∧ (u₁, Fin.tail x) = (u, x') then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (n + 1) → Bool, ∑ z : Fin (n + 1) → Option Bool,
            if z 0 = z0 ∧ Fin.tail x = x' then
              μ (u, x) * erasureChannel (n + 1) (ρ ^ 2) hρ2 x z else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Prod.mk.injEq, true_and]
              split_ifs with h
              · have hsum : (∑ y : Fin (n + 1) → Bool, C (u, x, y, z)) =
                    (μ (u, x) * erasureChannel (n + 1) (ρ ^ 2) hρ2 x z) *
                      ∑ y : Fin (n + 1) → Bool, noisyChannel (n + 1) ρ hρ x y := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  dsimp only [C]
                  rw [coupledChannels_apply]
                  ring
                have hy : (∑ y : Fin (n + 1) → Bool, noisyChannel (n + 1) ρ hρ x y) = 1 := by
                  simpa [tsum_fintype] using (noisyChannel (n + 1) ρ hρ x).tsum_coe
                rw [hsum, hy, mul_one]
              · exact Finset.sum_const_zero
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => ?_
              simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ p : Bool × (Fin n → Bool), ∑ r : Option Bool × (Fin n → Option Bool),
            if r.1 = z0 ∧ p.2 = x' then
              μ (u, Fin.cons p.1 p.2) *
                (erasureBitChannel (ρ ^ 2) hρ2 p.1 r.1 *
                  erasureChannel n (ρ ^ 2) hρ2 p.2 r.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitFun.symm _ _ fun p =>
              Fintype.sum_equiv splitFun.symm _ _ fun r => ?_
            have hr1 : (splitFun.symm r) 0 = r.1 := rfl
            have hp2 : Fin.tail (splitFun.symm p) = p.2 := by ext i; simp [splitFun, Fin.tail]
            rw [hr1, hp2]
            split_ifs
            · rw [erasureChannel_succ_apply]; rfl
            · rfl
      _ = ∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel (ρ ^ 2) hρ2 x0 z0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_eq_single x']
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
              · have hsum : (∑ r' : Fin n → Option Bool, if z0 = z0 ∧ x' = x' then
                    μ (u, Fin.cons x0 x') *
                      (erasureBitChannel (ρ ^ 2) hρ2 x0 z0 *
                        erasureChannel n (ρ ^ 2) hρ2 x' r') else 0) =
                    (μ (u, Fin.cons x0 x') * erasureBitChannel (ρ ^ 2) hρ2 x0 z0) *
                      ∑ r' : Fin n → Option Bool, erasureChannel n (ρ ^ 2) hρ2 x' r' := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  simp only [eq_self, and_self, ↓reduceIte]
                  ring
                have hr' : (∑ r' : Fin n → Option Bool,
                    erasureChannel n (ρ ^ 2) hρ2 x' r') = 1 := by
                  simpa [tsum_fintype] using (erasureChannel n (ρ ^ 2) hρ2 x').tsum_coe
                rw [hsum, hr', mul_one]
              · intro r0 _ hr0; refine Finset.sum_eq_zero fun r' _ => by simp [hr0]
              · intro hz0m; exact absurd (Finset.mem_univ _) hz0m
            · intro p' _ hp'; refine Finset.sum_eq_zero fun r _ => by simp [hp']
            · intro hx'm; exact absurd (Finset.mem_univ _) hx'm
  ext ⟨u, x', y', z'⟩
  rw [coupledChannels_apply, hbase, cond_map_eval C (fun t => t.2.2.2 0) z0 hz0]
  simp only [div_eq_mul_inv, mul_right_comm _ marg⁻¹]
  refine congrArg (· * marg⁻¹) ?_
  calc (∑ t, if t.2.2.2 0 = z0 ∧ (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2) =
          (u, x', y', z') then C t else 0)
      = ∑ u₁ : υ, ∑ x : Fin (n + 1) → Bool, ∑ y : Fin (n + 1) → Bool,
          ∑ z : Fin (n + 1) → Option Bool,
            if z 0 = z0 ∧ (u₁, Fin.tail x, Fin.tail y, Fin.tail z) = (u, x', y', z') then
              C (u₁, x, y, z) else 0 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ p : Bool × (Fin n → Bool), ∑ q : Bool × (Fin n → Bool),
          ∑ r : Option Bool × (Fin n → Option Bool),
            if r.1 = z0 ∧ (p.2, q.2, r.2) = (x', y', z') then
              μ (u, Fin.cons p.1 p.2) *
                (noisyBitChannel ρ hρ p.1 q.1 * noisyChannel n ρ hρ p.2 q.2) *
                (erasureBitChannel (ρ ^ 2) hρ2 p.1 r.1 *
                  erasureChannel n (ρ ^ 2) hρ2 p.2 r.2) else 0 := by
          rw [Finset.sum_eq_single u]
          · symm
            refine Fintype.sum_equiv splitFun.symm _ _ fun p =>
              Fintype.sum_equiv splitFun.symm _ _ fun q =>
                Fintype.sum_equiv splitFun.symm _ _ fun r => ?_
            have hr1 : (splitFun.symm r) 0 = r.1 := rfl
            have hp2 : Fin.tail (splitFun.symm p) = p.2 := by ext i; simp [splitFun, Fin.tail]
            have hq2 : Fin.tail (splitFun.symm q) = q.2 := by ext i; simp [splitFun, Fin.tail]
            have hr2 : Fin.tail (splitFun.symm r) = r.2 := by ext i; simp [splitFun, Fin.tail]
            rw [hr1, hp2, hq2, hr2]
            simp only [Prod.mk.injEq, true_and]
            split_ifs
            · dsimp only [C]
              rw [coupledChannels_apply, noisyChannel_succ_apply, erasureChannel_succ_apply]
              rfl
            · rfl
          · intro u₁ _ hu₁
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
              Finset.sum_eq_zero fun z _ => by simp [hu₁]
          · intro hu; exact absurd (Finset.mem_univ _) hu
    _ = (∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel (ρ ^ 2) hρ2 x0 z0) *
          noisyChannel n ρ hρ x' y' * erasureChannel n (ρ ^ 2) hρ2 x' z' := by
          rw [Fintype.sum_prod_type]
          dsimp only
          have hmain : (∑ x0 : Bool, ∑ p2 : Fin n → Bool, ∑ q : Bool × (Fin n → Bool),
                ∑ r : Option Bool × (Fin n → Option Bool),
                  if r.1 = z0 ∧ (p2, q.2, r.2) = (x', y', z') then
                    μ (u, Fin.cons x0 p2) *
                      (noisyBitChannel ρ hρ x0 q.1 * noisyChannel n ρ hρ p2 q.2) *
                      (erasureBitChannel (ρ ^ 2) hρ2 x0 r.1 *
                        erasureChannel n (ρ ^ 2) hρ2 p2 r.2) else 0) =
              ∑ x0 : Bool, (μ (u, Fin.cons x0 x') * erasureBitChannel (ρ ^ 2) hρ2 x0 z0) *
                noisyChannel n ρ hρ x' y' * erasureChannel n (ρ ^ 2) hρ2 x' z' := by
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_eq_single x']
            · rw [Fintype.sum_prod_type]
              have hinner (q0 : Bool) :
                  (∑ q2 : Fin n → Bool, ∑ r : Option Bool × (Fin n → Option Bool),
                    if r.1 = z0 ∧ (x', q2, r.2) = (x', y', z') then
                      μ (u, Fin.cons x0 x') *
                        (noisyBitChannel ρ hρ x0 q0 * noisyChannel n ρ hρ x' q2) *
                        (erasureBitChannel (ρ ^ 2) hρ2 x0 r.1 *
                          erasureChannel n (ρ ^ 2) hρ2 x' r.2) else 0) =
                    (μ (u, Fin.cons x0 x') * erasureBitChannel (ρ ^ 2) hρ2 x0 z0 *
                      noisyChannel n ρ hρ x' y' * erasureChannel n (ρ ^ 2) hρ2 x' z') *
                      noisyBitChannel ρ hρ x0 q0 := by
                rw [Finset.sum_eq_single y']
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
                  · rw [Finset.sum_eq_single z']
                    · simp only [and_self, ↓reduceIte]; ring
                    · intro r2 _ hr2; simp [hr2]
                    · intro hz'm; exact absurd (Finset.mem_univ _) hz'm
                  · intro r0 _ hr0
                    refine Finset.sum_eq_zero fun r2 _ => by simp [hr0]
                  · intro hz0m; exact absurd (Finset.mem_univ _) hz0m
                · intro q2 _ hq2
                  refine Finset.sum_eq_zero fun r _ => by simp [hq2]
                · intro hy'm; exact absurd (Finset.mem_univ _) hy'm
              simp_rw [hinner, ← Finset.mul_sum]
              have hq0 : (∑ q0 : Bool, noisyBitChannel ρ hρ x0 q0) = 1 := by
                simpa [tsum_fintype] using (noisyBitChannel ρ hρ x0).tsum_coe
              rw [hq0, mul_one]
            · intro p2 _ hp2
              refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by simp [hp2]
            · intro hx'm; exact absurd (Finset.mem_univ _) hx'm
          rw [hmain]
          simp_rw [← Finset.sum_mul]

/-- **Polyanskiy–Wu (BSC vs. erasure channel)**:
for any joint distribution of `(U, X)` on `υ × (Fin n → Bool)`, `Y ~ N_ρ(X)`, and `Z ~ E_{ρ²}(X)`,
we have `I(U; Y) ≤ I(U; Z)`.
-/
theorem mutualInfo_noisyChannel_le_erasureChannel [Finite υ] (n : ℕ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin n → Bool))) :
    mutualInfo (μ.bind fun ux => (noisyChannel n ρ hρ ux.2).map (ux.1, ·)) ≤
      mutualInfo (μ.bind fun ux => (erasureChannel n (ρ ^ 2) (sq_mem_unit hρ) ux.2).map
        (ux.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  induction n with
  | zero =>
    have hL : mutualInfo (μ.bind fun ux => (noisyChannel 0 ρ hρ ux.2).map (ux.1, ·)) = 0 :=
      mutualInfo_eq_zero_of_snd_const _ default fun p _ => Subsingleton.elim _ _
    have hR : mutualInfo (μ.bind fun ux =>
        (erasureChannel 0 (ρ ^ 2) (sq_mem_unit hρ) ux.2).map (ux.1, ·)) = 0 :=
      mutualInfo_eq_zero_of_snd_const _ default fun p _ => Subsingleton.elim _ _
    rw [hL, hR]
  | succ n ih =>
    let C := coupledChannels (n + 1) ρ hρ μ
    rw [← coupledChannels_map_UY (n + 1) ρ hρ μ, ← coupledChannels_map_UZ (n + 1) ρ hρ μ]
    have hsplitY :
        mutualInfo (C.map fun t => (t.1, t.2.2.1)) =
          mutualInfo (C.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) :=
      (mutualInfo_map_congr C (fun t => t.1) splitFun.injective (fun _ _ => rfl)).symm
    have hsplitZ :
        mutualInfo (C.map fun t => (t.1, t.2.2.2)) =
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) :=
      (mutualInfo_map_congr C (fun t => t.1) splitFun.injective (fun _ _ => rfl)).symm
    have hstep1 :
        mutualInfo (C.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) ≤
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) := by
      have hchainY := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (t.2.2.1 0, Fin.tail t.2.2.1)) (fun t => Fin.tail t.2.2.1) Prod.snd
        (fun _ => rfl)
      have hchainZ := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (t.2.2.2 0, Fin.tail t.2.2.1)) (fun t => Fin.tail t.2.2.1) Prod.snd
        (fun _ => rfl)
      rw [hchainY, hchainZ]
      refine add_le_add_right (Finset.sum_le_sum fun y' _ => ?_) _
      by_cases hy' : (C.map fun t => Fin.tail t.2.2.1) y' = 0
      · simp [hy']
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
      have hfix : ∀ t ∈ cond.support, Fin.tail t.2.2.1 = y' := fun t ht =>
        eq_of_mem_support_conditionalSnd_map C (fun t => Fin.tail t.2.2.1) hy' ht
      have hLHS : mutualInfo (cond.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) =
          mutualInfo (cond.map fun t => (t.1, t.2.2.1 0)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun b => (b, y'))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      have hRHS : mutualInfo (cond.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) =
          mutualInfo (cond.map fun t => (t.1, t.2.2.2 0)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun z0 => (z0, y'))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      rw [hLHS, hRHS]
      obtain ⟨hY_law, hZ_law⟩ := cond_Y'_law n ρ hρ μ y' hy'
      rw [hY_law, hZ_law, mutualInfo_erasureBit_eq]
      exact mutualInfo_noisyBit_le _ ρ hρ
    have hstep2 :
        mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) ≤
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) := by
      have hswap1 :
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) =
            mutualInfo (C.map fun t => (t.1, (Fin.tail t.2.2.1, t.2.2.2 0))) :=
        mutualInfo_map_congr C (fun t => t.1) Prod.swap_injective (fun _ _ => rfl)
      have hswap2 :
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) =
            mutualInfo (C.map fun t => (t.1, (Fin.tail t.2.2.2, t.2.2.2 0))) :=
        mutualInfo_map_congr C (fun t => t.1) Prod.swap_injective (fun _ _ => rfl)
      rw [hswap1, hswap2]
      have hchainY := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (Fin.tail t.2.2.1, t.2.2.2 0)) (fun t => t.2.2.2 0) Prod.snd (fun _ => rfl)
      have hchainZ := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (Fin.tail t.2.2.2, t.2.2.2 0)) (fun t => t.2.2.2 0) Prod.snd (fun _ => rfl)
      rw [hchainY, hchainZ]
      refine add_le_add_right (Finset.sum_le_sum fun z0 _ => ?_) _
      by_cases hz0 : (C.map fun t => t.2.2.2 0) z0 = 0
      · simp [hz0]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let cond := conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0
      have hfix : ∀ t ∈ cond.support, t.2.2.2 0 = z0 := fun t ht =>
        eq_of_mem_support_conditionalSnd_map C (fun t => t.2.2.2 0) hz0 ht
      have hLHS : mutualInfo (cond.map fun t => (t.1, (Fin.tail t.2.2.1, t.2.2.2 0))) =
          mutualInfo (cond.map fun t => (t.1, Fin.tail t.2.2.1)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun y' => (y', z0))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      have hRHS : mutualInfo (cond.map fun t => (t.1, (Fin.tail t.2.2.2, t.2.2.2 0))) =
          mutualInfo (cond.map fun t => (t.1, Fin.tail t.2.2.2)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun z' => (z', z0))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      rw [hLHS, hRHS]
      have hlaw := cond_Z0_law n ρ hρ μ z0 hz0
      let C' := coupledChannels n ρ hρ (cond.map fun t => (t.1, Fin.tail t.2.1))
      have hmY : cond.map (fun t => (t.1, Fin.tail t.2.2.1)) = C'.map fun q => (q.1, q.2.2.1) := by
        calc cond.map (fun t => (t.1, Fin.tail t.2.2.1))
            = (cond.map fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)).map
                (fun q => (q.1, q.2.2.1)) := by rw [PMF.map_comp]; rfl
          _ = C'.map fun q => (q.1, q.2.2.1) := by rw [hlaw]
      have hmZ : cond.map (fun t => (t.1, Fin.tail t.2.2.2)) = C'.map fun q => (q.1, q.2.2.2) := by
        calc cond.map (fun t => (t.1, Fin.tail t.2.2.2))
            = (cond.map fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)).map
                (fun q => (q.1, q.2.2.2)) := by rw [PMF.map_comp]; rfl
          _ = C'.map fun q => (q.1, q.2.2.2) := by rw [hlaw]
      rw [hmY, hmZ, coupledChannels_map_UY n ρ hρ _, coupledChannels_map_UZ n ρ hρ _]
      exact ih (cond.map fun t => (t.1, Fin.tail t.2.1))
    rw [hsplitY, hsplitZ]
    exact hstep1.trans hstep2

/-- **Samorodnitsky / Polyanskiy–Wu conditional-entropy SDPI**:
for any partial function `f : (Fin n → Bool) → Option Bool`, any distribution `μ` supported on
`f⁻¹({0, 1})`, and `0 ≤ ρ ≤ 1`, variables `X ~ μ`, `Y ~ N_ρ(X)`, `Z ~ E_{ρ²}(X)` satisfy
`H(f(X) | Y) ≥ H(f(X) | Z)`. -/
theorem conditionalEntropy_erasureChannel_le_noisyChannel (n : ℕ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Bool) → Option Bool)
    (μ : PMF (Fin n → Bool)) (_hsupp : ∀ x ∈ μ.support, (f x).isSome) :
    let jointZ := μ.bind fun x => (erasureChannel n (ρ ^ 2) (sq_mem_unit hρ) x).map (·, f x)
    let jointY := μ.bind fun x => (noisyChannel n ρ hρ x).map (·, f x)
    conditionalEntropy jointZ ≤ conditionalEntropy jointY := by
  intro jointZ jointY
  let ν : PMF (Option Bool × (Fin n → Bool)) := μ.map fun x => (f x, x)
  have hsdpi := mutualInfo_noisyChannel_le_erasureChannel n ρ hρ ν
  have hswap_Y : (ν.bind fun ux => (noisyChannel n ρ hρ ux.2).map (ux.1, ·)).map Prod.swap =
      jointY := by
    dsimp [jointY, ν]; rw [PMF.bind_map, PMF.map_bind]
    exact bind_congr_on_support μ _ _ fun x _ => by simp only [Function.comp_def, PMF.map_comp]; rfl
  have hswap_Z :
      (ν.bind fun ux => (erasureChannel n (ρ ^ 2) (sq_mem_unit hρ) ux.2).map (ux.1, ·)).map
        Prod.swap = jointZ := by
    dsimp [jointZ, ν]; rw [PMF.bind_map, PMF.map_bind]
    exact bind_congr_on_support μ _ _ fun x _ => by simp only [Function.comp_def, PMF.map_comp]; rfl
  have hf_Y : jointY.map Prod.snd = μ.map f := by
    have hc : ∀ x, ((noisyChannel n ρ hρ x).map (·, f x)).map Prod.snd = PMF.pure (f x) :=
      fun x => by rw [PMF.map_comp]; exact PMF.map_const _ _
    dsimp [jointY]; rw [PMF.map_bind]; simp_rw [hc]; rfl
  have hf_Z : jointZ.map Prod.snd = μ.map f := by
    have hc : ∀ x, ((erasureChannel n (ρ ^ 2) (sq_mem_unit hρ) x).map (·, f x)).map Prod.snd =
        PMF.pure (f x) := fun x => by rw [PMF.map_comp]; exact PMF.map_const _ _
    dsimp [jointZ]; rw [PMF.map_bind]; simp_rw [hc]; rfl
  have hY_eq : mutualInfo (ν.bind fun ux => (noisyChannel n ρ hρ ux.2).map (ux.1, ·)) =
      entropy (μ.map f) - conditionalEntropy jointY := by
    rw [← PMF.mutualInfo_map_swap, hswap_Y, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
      hf_Y]
  have hZ_eq :
      mutualInfo (ν.bind fun ux =>
          (erasureChannel n (ρ ^ 2) (sq_mem_unit hρ) ux.2).map (ux.1, ·)) =
        entropy (μ.map f) - conditionalEntropy jointZ := by
    rw [← PMF.mutualInfo_map_swap, hswap_Z, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
      hf_Z]
  rw [hY_eq, hZ_eq] at hsdpi
  linarith

end NBitSDPI

end Cslib.Probability
