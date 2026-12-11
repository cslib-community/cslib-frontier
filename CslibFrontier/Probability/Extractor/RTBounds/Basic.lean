/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Bernoulli, KL, and binomial bounds for Radhakrishnan–Ta-Shma

Supporting discrete probability and binomial estimates for Radhakrishnan–Ta-Shma
lower bounds [RadhakrishnanTaShma2000]:

* Expectation and variance of weighted `bitVal` sums under independent biased coins
  (`sum_pi_coin_bitVal_mean`, `sum_pi_coin_bitVal_var`), via
  `Cslib.Probability.PMF.sum_pi_mul_sum` and `Cslib.Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero`.
* KL upper bound for coordinate-tilted fair coins (`kl_pi_coin_uniform`), via
  `Cslib.Probability.PMF.sum_mul_log_div_pi`.
* Symmetrized Bernoulli Khintchine lower bound (`symmetrize_bernoulli_khintchine`), via
  `Cslib.BitString.sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq`, and heavy/light square-root
  lower bound (`heavy_light_sqrt_lower`).
* Exponential upper bound on the hypergeometric binomial ratio `C(M, t) / C(M - D, t)`
  (`choose_div_choose_le_exp`).

## Main results

* `Cslib.Probability.RTBounds.sum_pi_coin_bitVal_mean`,
  `Cslib.Probability.RTBounds.sum_pi_coin_bitVal_var`: biased-coin expectation and variance of
  weighted `bitVal` sums.
* `Cslib.Probability.RTBounds.kl_pi_coin_uniform`: tilted-coin KL divergence upper bound.
* `Cslib.Probability.RTBounds.symmetrize_bernoulli_khintchine`,
  `Cslib.Probability.RTBounds.heavy_light_sqrt_lower`: Bernoulli deviation lower bounds.
* `Cslib.Probability.RTBounds.choose_div_choose_le_exp`: exponential bound on
  `C(M, t) / C(M - D, t)`.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*, SIAM J. Discrete Math. 13(1), 2–24, 2000][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability.RTBounds

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators

section ProductBernoulli

/-- Mean of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * bitVal ℝ (x i)) =
      (q : ℝ) * ∑ i, w i := by
  rw [sum_pi_mul_sum (fun _ => PMF.coin q) (fun i b => w i * bitVal ℝ b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, mul_one, mul_zero, add_zero,
    Bool.false_eq_true, ↓reduceIte]

/-- Variance of a weighted sum of `bitVal` indicators under `PMF.pi fun _ => PMF.coin q`. -/
lemma sum_pi_coin_bitVal_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (w : ι → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (∑ i, w i * (bitVal ℝ (x i) - (q : ℝ))) ^ 2 =
      (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
  have hf (i : ι) : ∑ b : Bool, (PMF.coin q b).toReal * (w i * (bitVal ℝ b - (q : ℝ))) = 0 := by
    rw [Fintype.sum_bool]
    simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [sum_pi_mul_sum_sq_of_mean_zero (fun _ => PMF.coin q)
      (fun i b => w i * (bitVal ℝ b - (q : ℝ))) hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, bitVal_true, bitVal_false, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma sum_pi_coin_unique_hit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (H : Finset ι) {i : ι} (hiH : i ∈ H) :
    ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) =
      (q : ℝ) * (1 - (q : ℝ)) ^ (H.card - 1) := by
  let g : ι → Bool → ℝ := fun j b =>
    if j ∈ H then
      (if j = i then (if b = true then 1 else 0) else (if b = false then 1 else 0))
    else 1
  have hind (z : ι → Bool) :
      (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) = ∏ j, g j (z j) := by
    rw [← Finset.prod_subset (Finset.subset_univ H) fun j _ hj => by simp [g, hj],
      ← Finset.mul_prod_erase H _ hiH, Finset.prod_congr rfl fun j hj => show
        g j (z j) = if z j = false then (1 : ℝ) else 0 from
          by simp [g, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hj).2],
      Finset.prod_boole]
    by_cases hzi : z i = true <;> simp [g, hiH, hzi]
  simp_rw [hind, sum_pi_mul_prod]
  rw [← Finset.prod_subset (Finset.subset_univ H) fun j _ hj => by
      simp [g, hj, PMF.coin_apply_toReal],
    ← Finset.mul_prod_erase H _ hiH, Finset.prod_congr rfl fun j hj => show
      ∑ b : Bool, (PMF.coin q b).toReal * g j b = 1 - (q : ℝ) from by
        simp [g, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hj).2, PMF.coin_apply_toReal],
    Finset.prod_const, Finset.card_erase_of_mem hiH]
  simp [g, hiH, PMF.coin_apply_toReal]

end ProductBernoulli

section CoinKL

/-- KL divergence of a product of `S`-tilted `Bern(1/2 - δ)` coins against uniform is at most
`4 * |S| * δ ^ 2`. -/
lemma kl_pi_coin_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    let q : ι → unitInterval := fun i =>
      ⟨if i ∈ S then 1 / 2 - δ else 1 / 2, by
        have ⟨_, _⟩ := abs_le.mp hδ
        split_ifs <;> constructor <;> linarith⟩
    ∑ r : ι → Bool, ((PMF.pi fun i => PMF.coin (q i)) r).toReal *
        Real.log (((PMF.pi fun i => PMF.coin (q i)) r).toReal /
          ((PMF.uniformOfFintype (ι → Bool)) r).toReal) ≤
      4 * S.card * δ ^ 2 := by
  intro q
  have hsupp (i : ι) : (PMF.coin (q i)).support ⊆ (PMF.uniformOfFintype Bool).support :=
    fun b _ => PMF.mem_support_uniformOfFintype b
  rw [← pi_uniformOfFintype, sum_mul_log_div_pi hsupp]
  have ⟨hδ_lo, hδ_hi⟩ := abs_le.mp hδ
  have hcoord (i : ι) :
      ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / ((PMF.uniformOfFintype Bool) b).toReal) ≤
        if i ∈ S then 4 * δ ^ 2 else 0 := by
    rw [Fintype.sum_bool]
    have hu : ((PMF.uniformOfFintype Bool) true).toReal = 1 / 2 ∧
        ((PMF.uniformOfFintype Bool) false).toReal = 1 / 2 := by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, and_self]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, hu.1, hu.2, q]
      rw [show (1 / 2 - δ) / (1 / 2 : ℝ) = 1 - 2 * δ by ring,
        show (1 - (1 / 2 - δ)) / (1 / 2 : ℝ) = 1 + 2 * δ by ring]
      have ht1 : (1 / 2 - δ) * Real.log (1 - 2 * δ) ≤ (1 / 2 - δ) * -(2 * δ) := by
        rcases eq_or_lt_of_le hδ_hi with rfl | hhi
        · simp
        · exact mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 2 * δ by linarith)])
            (by linarith)
      have ht2 : (1 - (1 / 2 - δ)) * Real.log (1 + 2 * δ) ≤ (1 - (1 / 2 - δ)) * (2 * δ) := by
        rcases eq_or_lt_of_le hδ_lo with hlo | hlo
        · have hz : (1 - (1 / 2 - δ)) = 0 := by linarith
          rw [hz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * δ by linarith)])
            (by linarith)
      linarith
    · simp only [hi, ↓reduceIte, PMF.coin_apply_toReal, Bool.false_eq_true, hu.1, hu.2, q,
        sub_half, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, mul_zero, add_zero,
        le_refl]
  calc ∑ i, ∑ b : Bool, (PMF.coin (q i) b).toReal *
          Real.log ((PMF.coin (q i) b).toReal / ((PMF.uniformOfFintype Bool) b).toReal)
      ≤ ∑ i, (if i ∈ S then 4 * δ ^ 2 else 0) := Finset.sum_le_sum fun i _ => hcoord i
    _ = 4 * S.card * δ ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          show Finset.univ.filter (· ∈ S) = S by ext; simp]
        ring

end CoinKL

section SymmetrizationAndKhintchine

private lemma coin_bind_xor (q : unitInterval) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ((PMF.coin q).bind fun a => (PMF.coin q).map fun b => xor a b) = PMF.coin q2 := by
  intro q2
  ext c
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ c) (PMF.apply_ne_top _ c),
    bind_apply_toReal]
  simp_rw [map_apply_toReal, Fintype.sum_bool]
  cases c <;> simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false, PMF.coin_apply_toReal, q2] <;> ring

private lemma sum_pi_xor_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (F : (ι → Bool) → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal * F (fun i => xor (x i) (y i)) =
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal * F z := by
  intro q2
  have hpi : (PMF.pi fun _ : ι => PMF.coin q2) =
      (PMF.pi fun _ : ι => PMF.coin q).bind fun x =>
        (PMF.pi fun _ : ι => PMF.coin q).map fun y i => xor (x i) (y i) := by
    have hcb : PMF.coin q2 = (PMF.coin q).bind (fun a => (PMF.coin q).map (xor a)) :=
      (coin_bind_xor q).symm
    rw [show (PMF.pi fun _ : ι => PMF.coin q2) =
        PMF.pi fun _ : ι => (PMF.coin q).bind (fun a => (PMF.coin q).map (xor a)) from
      congrArg (fun μ => PMF.pi fun _ : ι => μ) hcb, pi_bind]
    exact congrArg (PMF.bind _) (funext fun x => pi_map (fun _ => PMF.coin q) (fun i => xor (x i)))
  rw [hpi, sum_bind_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private lemma paired_bernoulli_sign_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) (r : ι → Bool) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
        |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)| := by
  intro π
  let sw : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun p =>
    (fun i => if r i then p.2 i else p.1 i, fun i => if r i then p.1 i else p.2 i)
  have hinv : Function.Involutive sw := fun ⟨x, y⟩ => by
    ext i <;> by_cases hr : r i <;> simp only [sw, hr, ↓reduceIte, Bool.false_eq_true]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  have hprob : (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal =
      (π x).toReal * (π y).toReal := by
    simp only [π, PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hr : r i <;> simp only [sw, hr, ↓reduceIte, Bool.false_eq_true, mul_comm]
  have hsum_eq : ∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i)) =
      ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i) :=
    Finset.sum_congr rfl fun i _ => by
      cases hr : r i
      · simp only [sw, hr, Bool.false_eq_true, ↓reduceIte, signVal_false, mul_one]
      · simp only [sw, hr, ↓reduceIte, signVal_true, mul_neg, mul_one]; ring
  change (π (sw (x, y)).1).toReal * (π (sw (x, y)).2).toReal *
      |∑ i, c i * (bitVal ℝ ((sw (x, y)).1 i) - bitVal ℝ ((sw (x, y)).2 i))| = _
  rw [hprob, hsum_eq]

private lemma paired_bernoulli_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| ≤
      2 * ∑ x : ι → Bool, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
  intro π
  calc ∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))|
      ≤ ∑ x, ∑ y, (π x).toReal * (π y).toReal *
          (|∑ i, c i * bitVal ℝ (x i)| + |∑ i, c i * bitVal ℝ (y i)|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (by
            simpa only [mul_sub, Finset.sum_sub_distrib] using
              abs_sub (∑ i, c i * bitVal ℝ (x i)) (∑ i, c i * bitVal ℝ (y i)))
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = 2 * ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [show (∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (x i)|) =
            ∑ x, (π x).toReal * |∑ i, c i * bitVal ℝ (x i)| from
            Finset.sum_congr rfl fun x _ => by
              simp_rw [mul_right_comm (π x).toReal (π _).toReal, ← Finset.mul_sum,
                sum_toReal, mul_one],
          show (∑ x, ∑ y, (π x).toReal * (π y).toReal * |∑ i, c i * bitVal ℝ (y i)|) =
            ∑ y, (π y).toReal * |∑ i, c i * bitVal ℝ (y i)| from by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul],
          two_mul]

private lemma paired_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let π := PMF.pi fun _ : ι => PMF.coin q
    (1 / Real.sqrt 2) *
        ∑ x : ι → Bool, ∑ y : ι → Bool, (π x).toReal * (π y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) ≤
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (π x).toReal * (π y).toReal * |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| := by
  intro π
  have havg : ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i))| =
      ∑ x, ∑ y, (π x).toReal * (π y).toReal *
        𝔼 r : ι → Bool, |∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) * signVal (r i)| := by
    rw [← Fintype.expect_const (ι := ι → Bool) (∑ x, ∑ y, _),
      Finset.expect_congr rfl fun r _ => paired_bernoulli_sign_inv q c r]
    simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
    rfl
  rw [havg, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsq_eq : ∑ i, (c i * (bitVal ℝ (x i) - bitVal ℝ (y i))) ^ 2 =
      ∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)) :=
    Finset.sum_congr rfl fun i _ => by
      cases x i <;> cases y i <;> simp [bitVal_true, bitVal_false]
  have hk_sq := sum_sq_le_two_mul_expect_abs_sum_mul_signVal_sq
    (fun i => c i * (bitVal ℝ (x i) - bitVal ℝ (y i)))
  have hL : 0 ≤ 𝔼 r : ι → Bool,
      |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i)) * signVal (r i)| :=
    Finset.expect_nonneg fun _ _ => abs_nonneg _
  have hk : (1 / Real.sqrt 2) * Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i))) ≤
      𝔼 r : ι → Bool, |∑ i, c i * (bitVal ℝ (x i) - bitVal ℝ (y i)) * signVal (r i)| := by
    rw [← hsq_eq, one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
      mul_comm _ (Real.sqrt 2)]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hL, by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hk_sq⟩
  rw [← mul_assoc, mul_comm (1 / Real.sqrt 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- **Symmetrization + Khintchine** for i.i.d. Bernoulli sums:
`E[|∑ c_i I_i|] ≥ (1 / (2 √2)) E_{B ~ Bern(2q(1-q))}[√(∑ c_i^2 B_i)]`. -/
lemma symmetrize_bernoulli_khintchine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (c : ι → ℝ) :
    let q2 : unitInterval := ⟨2 * (q : ℝ) * (1 - (q : ℝ)), by
      have h0 := q.property.1; have h1 := q.property.2; constructor <;> nlinarith⟩
    (1 / (2 * Real.sqrt 2)) *
        ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q2) z).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)) ≤
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        |∑ i, c i * bitVal ℝ (x i)| := by
  intro q2
  have htri := paired_bernoulli_triangle q c
  have hkh := paired_bernoulli_khintchine q c
  rw [← sum_pi_xor_pushforward q (fun z => Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (z i)))]
  calc (1 / (2 * Real.sqrt 2)) * ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
        Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)))
      = ((1 / Real.sqrt 2) * ∑ x, ∑ y, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ((PMF.pi fun _ : ι => PMF.coin q) y).toReal *
          Real.sqrt (∑ i, (c i) ^ 2 * bitVal ℝ (xor (x i) (y i)))) / 2 := by ring
    _ ≤ _ := by linarith

end SymmetrizationAndKhintchine

section HeavyLightSqrt

private lemma sum_sq_cube_le_sum_sq_mul_fourth {α : Type*} [Fintype α] (p : PMF α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, (p a).toReal * f a ^ 2) ^ 3 ≤
      (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 4) := by
  have hnn (k : ℕ) (a : α) : 0 ≤ (p a).toReal * f a ^ k :=
    mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hf a) k)
  have hcs (k : ℕ) : (∑ a, (p a).toReal * f a ^ (k + 1)) ^ 2 ≤
      (∑ a, (p a).toReal * f a ^ k) * (∑ a, (p a).toReal * f a ^ (k + 2)) := by
    simpa only [← Real.sqrt_mul (hnn k _),
      show ∀ a, (p a).toReal * f a ^ k * ((p a).toReal * f a ^ (k + 2)) =
        ((p a).toReal * f a ^ (k + 1)) ^ 2 from fun a => by ring,
      Real.sqrt_sq (hnn _ _), Real.sq_sqrt (hnn _ _)] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a => Real.sqrt ((p a).toReal * f a ^ k))
        (fun a => Real.sqrt ((p a).toReal * f a ^ (k + 2)))
  set m2 := ∑ a, (p a).toReal * f a ^ 2
  rcases (Finset.sum_nonneg fun a _ => hnn 2 a : 0 ≤ m2).eq_or_lt with h0 | hpos
  · change 0 = m2 at h0; rw [← h0, zero_pow (by norm_num)]; positivity
  · have h1 := hcs 1; simp_rw [pow_one] at h1
    have h4 : m2 ^ 4 ≤ (∑ a, (p a).toReal * f a) ^ 2 * (m2 * ∑ a, (p a).toReal * f a ^ 4) :=
      calc m2 ^ 4 = (m2 ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = (∑ a, (p a).toReal * f a) ^ 2 * (∑ a, (p a).toReal * f a ^ 3) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcs 2) (sq_nonneg _)
    exact le_of_mul_le_mul_right (by linarith : m2 ^ 3 * m2 ≤ _ * m2) hpos

private lemma sq_le_sum_sq_mul_bitVal {ι : Type*} [Fintype ι] (d : ι → ℕ) (z : ι → Bool)
    {i : ι} (hi : z i = true) :
    (d i : ℝ) ^ 2 ≤ ∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j) := by
  simpa only [bitVal_true, hi, mul_one] using
    Finset.single_le_sum (f := fun j => (d j : ℝ) ^ 2 * bitVal ℝ (z j))
      (fun j _ => mul_nonneg (sq_nonneg _) (by cases z j <;> simp)) (Finset.mem_univ i)

private lemma heavy_sparse_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (H : Finset ι) (z : ι → Bool) :
    ∑ i ∈ H, (d i : ℝ) * (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) ≤
      Real.sqrt (∑ j, (d j : ℝ) ^ 2 * bitVal ℝ (z j)) := by
  by_cases hex : ∃ i ∈ H, z i = true ∧ ∀ j ∈ H.erase i, z j = false
  · obtain ⟨i₀, hi₀H, hzi₀, hrest⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun j hjH hji₀ => by
          simp [hrest j (Finset.mem_erase.mpr ⟨hji₀, hjH⟩)])
        (fun hni => absurd hi₀H hni),
      ite_eq_left ⟨hzi₀, hrest⟩, mul_one, ← Real.sqrt_sq (Nat.cast_nonneg (d i₀))]
    exact Real.sqrt_le_sqrt (sq_le_sum_sq_mul_bitVal d z hzi₀)
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hiH => by
      rw [ite_eq_right fun ⟨h1, h2⟩ => (hex i hiH h1).elim fun j hj => hj.2 (h2 j hj.1),
        mul_zero]]
    exact Real.sqrt_nonneg _

private lemma heavy_sqrt_lower_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ)
    (hH_half : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ)),
        (q : ℝ) * (d i : ℝ))
    (hqH : (q : ℝ) *
      (Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))).card <
      1 / 2) :
    (1 / 4 : ℝ) * (∑ i, (q : ℝ) * (d i : ℝ)) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set H := Finset.univ.filter (fun i => Real.sqrt (∑ j, (q : ℝ) * (d j : ℝ)) < (d i : ℝ))
  have hber : (1 / 2 : ℝ) ≤ (1 - (q : ℝ)) ^ (H.card - 1) := by
    have h1 := one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [q.property.2]) (H.card - 1)
    rw [← sub_eq_add_neg] at h1
    have hsub : H.card - 1 ≤ H.card := Nat.sub_le H.card 1
    cast_nlinarith [q.property.1]
  calc (1 / 4 : ℝ) * (∑ i, (q : ℝ) * (d i : ℝ))
      ≤ (1 - (q : ℝ)) ^ (H.card - 1) * ∑ i ∈ H, (q : ℝ) * (d i : ℝ) :=
        (by linarith : (1 / 4 : ℝ) * _ ≤ (1 / 2 : ℝ) * ∑ i ∈ H, _).trans
          (mul_le_mul_of_nonneg_right hber
            (Finset.sum_nonneg fun _ _ => mul_nonneg q.property.1 (Nat.cast_nonneg _)))
    _ = ∑ i ∈ H, (d i : ℝ) * ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by
          rw [sum_pi_coin_unique_hit q H hi]; ring
    _ = ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
          ∑ i ∈ H, (d i : ℝ) *
            (if z i = true ∧ ∀ j ∈ H.erase i, z j = false then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum, mul_left_comm (d _ : ℝ)]; rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (heavy_sparse_pointwise d H z) ENNReal.toReal_nonneg

private lemma min_weight_second_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) {s : ℝ} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ s) :
    let μ := PMF.pi fun _ : ι => PMF.coin q
    let W : (ι → Bool) → ℝ := fun z => ∑ i, w i * bitVal ℝ (z i)
    let E := ∑ z, (μ z).toReal * W z
    ∑ z, (μ z).toReal * (W z) ^ 2 ≤ E ^ 2 + s * E := by
  intro μ W E
  have hE_eq : E = (q : ℝ) * ∑ i, w i := sum_pi_coin_bitVal_mean q w
  have hVar : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 := by
    simp_rw [show ∀ z, W z - E = ∑ i, w i * (bitVal ℝ (z i) - (q : ℝ)) from fun z => by
      dsimp [W]; rw [hE_eq]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring]
    exact sum_pi_coin_bitVal_var q w
  have hw2 : (q : ℝ) * ∑ i, (w i) ^ 2 ≤ s * E := by
    rw [hE_eq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ q.property.1
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (sq (w i)).trans_le (mul_le_mul_of_nonneg_right (hw i).2 (hw i).1)
  have h1 : (q : ℝ) * (1 - (q : ℝ)) * ∑ i, (w i) ^ 2 ≤ (q : ℝ) * ∑ i, (w i) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right q.property.1 (by linarith [q.property.1]))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hexp : ∑ z, (μ z).toReal * (W z - E) ^ 2 = (∑ z, (μ z).toReal * (W z) ^ 2) - E ^ 2 :=
    PMF.variance_eq_expect_sq_sub_sq μ W
  linarith

private lemma min_weight_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) (hs_pos : 0 < ∑ i, (q : ℝ) * (d i : ℝ))
    (hE_ge : (∑ i, (q : ℝ) * (d i : ℝ)) / 2 ≤
      (q : ℝ) * ∑ i, min ((d i : ℝ) ^ 2) (∑ j, (q : ℝ) * (d j : ℝ))) :
    (1 / 4 : ℝ) * Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ)) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  set μ := PMF.pi fun _ : ι => PMF.coin q
  let w : ι → ℝ := fun i => min ((d i : ℝ) ^ 2) s
  let W : (ι → Bool) → ℝ := fun z => ∑ i, w i * bitVal ℝ (z i)
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ s := ⟨le_min (sq_nonneg _) hs_pos.le, min_le_right _ _⟩
  have hW_nn (z : ι → Bool) : 0 ≤ W z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (by cases z i <;> simp)
  set E := ∑ z, (μ z).toReal * W z
  have hE_eq : E = (q : ℝ) * ∑ i, w i := sum_pi_coin_bitVal_mean q w
  have hE2_le : ∑ z, (μ z).toReal * (W z) ^ 2 ≤ 3 * E ^ 2 := by
    have := min_weight_second_moment_le q w hw; nlinarith [hE_ge, hE_eq]
  have hcs := sum_sq_cube_le_sum_sq_mul_fourth μ (fun z => Real.sqrt (W z)) fun _ =>
    Real.sqrt_nonneg _
  simp_rw [Real.sq_sqrt (hW_nn _), show ∀ z, Real.sqrt (W z) ^ 4 = (W z) ^ 2 from fun z => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hW_nn z)]] at hcs
  set A := ∑ z, (μ z).toReal * Real.sqrt (W z)
  have hA_ge : (1 / 4 : ℝ) * Real.sqrt s ≤ A := by
    have hE_pos : 0 < E := by linarith [hE_eq]
    have hA2 : E ≤ 3 * A ^ 2 :=
      le_of_mul_le_mul_right (by nlinarith [hcs, hE2_le] : E * E ^ 2 ≤ 3 * A ^ 2 * E ^ 2)
        (sq_pos_of_pos hE_pos)
    have hA_nn : 0 ≤ A :=
      Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.sqrt s), ← Real.sqrt_sq hA_nn]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hs_pos.le]; linarith [hE_eq])
  exact hA_ge.trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by cases z i <;> simp)))
    ENNReal.toReal_nonneg)

/-- **Heavy/light square-root lower bound** for integer-weighted i.i.d. Bernoulli sums:
`E[√(∑ d_i^2 B_i)] ≥ (1 / 4) * min s (√s)` where `s = ∑ q * d_i`. -/
lemma heavy_light_sqrt_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : unitInterval) (d : ι → ℕ) :
    (1 / 4 : ℝ) * min (∑ i, (q : ℝ) * (d i : ℝ)) (Real.sqrt (∑ i, (q : ℝ) * (d i : ℝ))) ≤
      ∑ z : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) z).toReal *
        Real.sqrt (∑ i, (d i : ℝ) ^ 2 * bitVal ℝ (z i)) := by
  set s := ∑ i, (q : ℝ) * (d i : ℝ)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg q.property.1 (Nat.cast_nonneg _)
  rcases hs_nn.eq_or_lt with h0 | hs_pos
  · rw [← h0, Real.sqrt_zero, min_self, mul_zero]
    exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  · set H := Finset.univ.filter (fun i => Real.sqrt s < (d i : ℝ))
    set L := Finset.univ.filter (fun i => (d i : ℝ) ≤ Real.sqrt s)
    have hsplit : (∑ i ∈ H, (q : ℝ) * (d i : ℝ)) + (∑ i ∈ L, (q : ℝ) * (d i : ℝ)) = s := by
      simpa only [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i => Real.sqrt s < (d i : ℝ)) (fun i => (q : ℝ) * (d i : ℝ))
    by_cases hsparse : s / 2 ≤ ∑ i ∈ H, (q : ℝ) * (d i : ℝ) ∧ (q : ℝ) * H.card < 1 / 2
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
        (heavy_sqrt_lower_sparse q d hsparse.1 hsparse.2)
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (min_weight_sqrt_lower q d hs_pos ?_)
      have hmin_nn (i : ι) : 0 ≤ (q : ℝ) * min ((d i : ℝ) ^ 2) s :=
        mul_nonneg q.property.1 (le_min (sq_nonneg _) hs_pos.le)
      rw [Finset.mul_sum]
      by_cases hqH : (1 / 2 : ℝ) ≤ (q : ℝ) * H.card
      · refine le_trans (by nlinarith [hs_pos.le] : s / 2 ≤ ((q : ℝ) * H.card) * s) ?_
        rw [show ((q : ℝ) * H.card) * s = ∑ _i ∈ H, (q : ℝ) * s from by
          rw [Finset.sum_const, nsmul_eq_mul]; ring]
        exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_min
          (by nlinarith [Real.sqrt_nonneg s, Real.sq_sqrt hs_pos.le, (Finset.mem_filter.mp hi).2])
          le_rfl) q.property.1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun _ _ _ => hmin_nn _)
      · have hL : s / 2 ≤ ∑ i ∈ L, (q : ℝ) * (d i : ℝ) := by
          have : ¬ s / 2 ≤ ∑ i ∈ H, (q : ℝ) * (d i : ℝ) := fun h => hsparse ⟨h, not_le.mp hqH⟩
          linarith
        have hL_le : ∑ i ∈ L, (q : ℝ) * (d i : ℝ) ≤
            ∑ i ∈ L, (q : ℝ) * min ((d i : ℝ) ^ 2) s := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ q.property.1
          have hd2 : (d i : ℝ) ≤ (d i : ℝ) ^ 2 := by
            simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self (d i))
          have hdi_nn : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
          have hdi_le : (d i : ℝ) ≤ Real.sqrt s := (Finset.mem_filter.mp hi).2
          exact le_min hd2 (by nlinarith [Real.sq_sqrt hs_pos.le])
        exact hL.trans (hL_le.trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun _ _ _ => hmin_nn _))

end HeavyLightSqrt

section BinomialRatio

/-- Ratio of binomial coefficients bounded exponentially under `2 * D ≤ M` and `2 * t ≤ M`. -/
lemma choose_div_choose_le_exp {M D t : ℕ} (hDM : 2 * D ≤ M) (htM : 2 * t ≤ M) :
    (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) ≤
      Real.exp (16 * (D : ℝ) * t / M) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.choose_zero_right, Nat.cast_one, div_one, Nat.cast_zero, mul_zero, zero_div,
      Real.exp_zero, le_refl]
  · have hMposR : (0 : ℝ) < M := by cast_linarith
    by_cases hsmall : 4 * (D + t) ≤ 3 * M
    · have hpowR : ((M - D + 1 - t : ℕ) : ℝ) ^ t * (M.choose t : ℝ) ≤
          ((M - D).choose t : ℝ) * ((M + 1 - t : ℕ) : ℝ) ^ t := by
        exact_mod_cast Nat.pow_mul_choose_le_choose_mul_pow (Nat.sub_le M D) (s := t)
      have hsub1 : ((M - D + 1 - t : ℕ) : ℝ) = (M : ℝ) - D + 1 - t := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have hsub2 : ((M + 1 - t : ℕ) : ℝ) = (M : ℝ) + 1 - t := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hsub1, hsub2] at hpowR
      have hden_pos : 0 < (M : ℝ) - D + 1 - t := by cast_linarith
      have hden_ch : (0 : ℝ) < (M - D).choose t := by exact_mod_cast Nat.choose_pos (by omega)
      have hratio : (M.choose t : ℝ) / ((M - D).choose t : ℝ) ≤
          (((M : ℝ) + 1 - t) / ((M : ℝ) - D + 1 - t)) ^ t := by
        rw [div_pow, div_le_div_iff₀ hden_ch (pow_pos hden_pos t)]
        calc (M.choose t : ℝ) * ((M : ℝ) - D + 1 - t) ^ t
            = ((M : ℝ) - D + 1 - t) ^ t * (M.choose t : ℝ) := mul_comm _ _
          _ ≤ ((M - D).choose t : ℝ) * ((M : ℝ) + 1 - t) ^ t := hpowR
          _ = ((M : ℝ) + 1 - t) ^ t * ((M - D).choose t : ℝ) := mul_comm _ _
      have hbase : ((M : ℝ) + 1 - t) / ((M : ℝ) - D + 1 - t) ≤ Real.exp (4 * (D : ℝ) / M) := by
        have hsplit : ((M : ℝ) + 1 - t) / ((M : ℝ) - D + 1 - t) =
            1 + (D : ℝ) / ((M : ℝ) - D + 1 - t) := by
          rw [div_eq_iff hden_pos.ne', add_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']
          ring
        have hfrac : (D : ℝ) / ((M : ℝ) - D + 1 - t) ≤ 4 * (D : ℝ) / M := by
          rw [div_le_div_iff₀ hden_pos hMposR]
          nlinarith [show (M : ℝ) ≤ 4 * ((M : ℝ) - D + 1 - t) by cast_linarith,
            (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
        linarith [Real.add_one_le_exp (4 * (D : ℝ) / M)]
      calc (M.choose t : ℝ) / ((M - D).choose t : ℝ)
          ≤ (((M : ℝ) + 1 - t) / ((M : ℝ) - D + 1 - t)) ^ t := hratio
        _ ≤ (Real.exp (4 * (D : ℝ) / M)) ^ t :=
            pow_le_pow_left₀ (div_nonneg (by cast_linarith) hden_pos.le) hbase t
        _ = Real.exp (4 * (D : ℝ) * t / M) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (16 * (D : ℝ) * t / M) := Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by nlinarith [(by positivity : (0 : ℝ) ≤ (D : ℝ) * t)])
              hMposR.le)
    · have hden_ge1 : (1 : ℝ) ≤ Nat.choose (M - D) t := by
        exact_mod_cast Nat.choose_pos (by omega : t ≤ M - D)
      have hch_le : (Nat.choose M t : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast Nat.choose_le_two_pow M t
      calc (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ)
          ≤ (Nat.choose M t : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge1
        _ ≤ (2 : ℝ) ^ M := (div_one _).trans_le hch_le
        _ ≤ (Real.exp 1) ^ M :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) M
        _ = Real.exp M := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ Real.exp (16 * (D : ℝ) * t / M) :=
            Real.exp_le_exp.mpr ((le_div_iff₀ hMposR).mpr (by cast_nlinarith))

end BinomialRatio

end Cslib.Probability.RTBounds
