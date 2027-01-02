/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.ManyScales
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The real probabilistic degree of OR is at least logarithmic

A *probabilistic polynomial* for a Boolean function `f` with error `ε` is a random polynomial
that, on every input, computes `f` exactly with probability at least `1 - ε`
(`Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.ComputesWithError` over the basis `{0, 1}`).
Over the reals, a probabilistic polynomial for `OR_n` with error `ε = 2^(-ℓ)`, for
`2^(-n) ≤ ε ≤ 1/3`, has degree at least `ℓ log₂(2n/ℓ) / 3300`
(`ProbPoly.le_degree_of_computesWithError_orBool`), so at constant error `1/3` and `n ≥ 2` it
has degree at least `log₂ n / 3300` (`ProbPoly.logb_div_le_degree_of_computesWithError_orBool`).
The construction of Beigel, Reingold and Spielman and of Tarui matches this up to the constant
(`CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.RealOr.UpperBound`).

The proof passes from the *pointwise* error of the random polynomial to the *distributional*
error of a single polynomial: conditioning on being right at the all-false point and averaging
gives, for any distribution `ν` of inputs, one real polynomial `Q` of the same degree with
`Q(0) = 1` that is nonzero with `ν`-probability at most `1.5 ε + ν(0)`
(`Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.exists_small_support`, Lemma 6.1). Against
the scale mixture of `Cslib.BitString.le_prob_scaleMixture` (Theorem 5.1) this forces degree
`κ m / 20` for `ε ≤ 3^(-κ)` and `m ≈ log₂(2n/ℓ) / 24` scales; against the uniform distribution the
Schwartz–Zippel lemma forces degree about `log₂(1/ε)`.

This is Section 6 and Theorem 1.2 of [AnthropicCryptoNotes2026OrProbabilisticDegree]. The number of
rounds is `m = ⌊(log₂(2n/ℓ) - 3) / 24⌋`, a little simpler than the paper's choice and giving the
same constant, as in the authors' Lean proof.

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.exists_small_support`: **Lemma 6.1**.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.le_degree_of_computesWithError_orBool`:
  **Theorem 1.2**.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.ProbPoly.logb_div_le_degree_of_computesWithError_orBool`
  : **Theorem 1.2 at constant error**, the `Ω(log n)` lower bound.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Theorem 1.2 and Section 6][AnthropicCryptoNotes2026OrProbabilisticDegree]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset Real Cslib.Probability Cslib.BitString

namespace ProbPoly

variable {n d : ℕ} {ε : ℝ}

/-! ### From a probabilistic polynomial to one real polynomial -/

/-- **Lemma 6.1.** Condition a probabilistic polynomial for `OR_n` with error `ε ≤ 1/3` on being
right at the all-false point, and average against a distribution `ν` of inputs: some polynomial
`P` of the support gives a real function `1 - P` of the same degree that is `1` at the all-false
point and nonzero with `ν`-probability at most `1.5 ε + ν(0)`. -/
theorem exists_small_support {P : ProbPoly ℝ (Fin n)} (hdeg : P.DegreeLe d)
    (herr : P.ComputesWithError 0 1 (orBool n) ε) (h3 : ε ≤ 1 / 3)
    (ν : FinDist ℝ (Fin n → Bool)) :
    ∃ g ∈ lowDegree ℝ (Fin n) d, g (fun _ => false) = 1 ∧
      ν.prob (fun x => g x ≠ 0) ≤ 1.5 * ε + ν.prob fun x => x = fun _ => false := by
  classical
  have h0 := herr.error_nonneg
  let origin : Fin n → Bool := fun _ => false
  let ev (ω : P.Seed) (x : Fin n → Bool) : ℝ := MvPolynomial.eval (encodeBits 0 1 x) (P.poly ω)
  have hor {x : Fin n → Bool} (hx : x ≠ origin) : orBool n x = true := by
    simp only [orBool, decide_eq_true_eq]
    by_contra! h
    exact hx (funext fun i => by simpa using h i)
  -- Most seeds are right at the origin.
  have likely : 2 / 3 ≤ ∑ ω ∈ univ with ev ω origin = 0, P.weight ω := by
    have hbad := herr origin
    have horigin : orBool n origin = false := by simp [orBool, origin]
    simp only [errorProb, horigin, encodeBit_false] at hbad
    have hsplit : ∑ ω, P.weight ω = (∑ ω ∈ univ with ev ω origin = 0, P.weight ω) +
        ∑ ω, if MvPolynomial.eval (encodeBits 0 1 origin) (P.poly ω) = 0 then 0
          else P.weight ω := by
      rw [sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by split_ifs <;> simp
    linarith [P.sum_weight_eq_one]
  -- The mean error away from the origin is at most `ε`.
  let X (ω : P.Seed) : ℝ := ν.prob fun x => x ≠ origin ∧ ev ω x ≠ 1
  have mean : ∑ ω, P.weight ω * X ω ≤ ε := by
    calc ∑ ω, P.weight ω * X ω
        = ∑ x, ν.pmf x * ∑ ω, if x ≠ origin ∧ ev ω x ≠ 1 then P.weight ω else 0 := by
          simp only [X, FinDist.prob, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun ω _ => by
            split_ifs <;> simp [mul_comm]
      _ ≤ ∑ x, ν.pmf x * ε := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg x)
          by_cases hx : x = origin
          · simpa [hx] using h0
          · have := herr x
            simp only [errorProb, hor hx, encodeBit_true] at this
            refine le_trans (le_of_eq ?_) this
            refine sum_congr rfl fun ω _ => ?_
            simp only [ev, hx, ne_eq, not_false_eq_true, true_and]
            split_ifs <;> simp_all
      _ = ε := by rw [← sum_mul, ν.sum_eq_one, one_mul]
  obtain ⟨ω, hw, right, small⟩ := P.exists_le_of_sum_weight_mul_le (fun ω => ev ω origin = 0)
    (X := X) (fun ω => ν.prob_nonneg _) (by norm_num) likely mean
  have hev : ev ω = fun x => MvPolynomial.eval (fun i => bitVal ℝ (x i)) (P.poly ω) := by
    ext x
    simp only [ev]
    congr 1
  refine ⟨fun x => 1 - ev ω x, ?_, by change 1 - ev ω origin = 1; rw [right, sub_zero], ?_⟩
  · have := one_sub_mem_lowDegree (eval_mem_lowDegree _ (hdeg ω hw))
    rw [hev]
    exact this
  · calc ν.prob (fun x => 1 - ev ω x ≠ 0)
        ≤ ν.prob (fun x => x = origin ∨ (x ≠ origin ∧ ev ω x ≠ 1)) :=
          ν.prob_mono fun x hx => by
            by_cases h : x = origin
            · exact Or.inl h
            · exact Or.inr ⟨h, fun h1 => hx (by rw [h1]; norm_num)⟩
      _ ≤ ν.prob (fun x => x = origin) + X ω := ν.prob_or_le _ _
      _ ≤ _ := by
          have : ε / (2 / 3) = 1.5 * ε := by ring
          linarith

/-! ### Many scales, and one scale -/

/-- The all-false point is rare under the scale mixture `νₘ`. -/
theorem prob_scaleMixture_false_le (m : ℕ) [NeZero m] :
    (scaleMixture (Fin n) m).prob (fun x => x = fun _ => false) ≤
      exp (-(n * (keptFraction ^ m / 2))) := by
  classical
  rw [scaleMixture, FinDist.prob_bind]
  refine le_trans (FinDist.expect_mono _ fun j => ?_)
    (le_of_eq (FinDist.expect_const (FinDist.uniform ℝ (Fin m)) _))
  obtain ⟨h0, h1⟩ := keptFraction_pow_mem_Icc (j.val + 1)
  rw [FinDist.prob, sum_eq_single (fun _ => false) (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true, FinDist.pi_pmf, FinDist.coin_pmf, Bool.false_eq_true, ite_false,
    prod_const, card_univ, Fintype.card_fin]
  calc (1 - keptFraction ^ (j.val + 1) / 2) ^ n ≤ exp (-(keptFraction ^ m / 2)) ^ n := by
        have : keptFraction ^ m ≤ keptFraction ^ (j.val + 1) :=
          pow_le_pow_of_le_one keptFraction_mem_Icc.1 keptFraction_mem_Icc.2 j.isLt
        exact pow_le_pow_left₀ (by linarith)
          (by linarith [add_one_le_exp (-(keptFraction ^ m / 2))]) _
    _ = _ := by rw [← exp_natCast_mul, mul_neg]

/-- If the variables last for `m` rounds and the error is at most `3^(-κ)`, then the degree
exceeds `κ m / 20`. -/
theorem lt_degree_of_many_scales {κ m : ℕ} [NeZero m] {P : ProbPoly ℝ (Fin n)}
    (hdeg : P.DegreeLe d) (herr : P.ComputesWithError 0 1 (orBool n) ε) (hκ : 0 < κ)
    (small : ε ≤ 1 / 3 ^ κ) (last : exp (-(n * (keptFraction ^ m / 2))) ≤ ε / 4) :
    κ * m < 20 * d := by
  have h3 : ε ≤ 1 / 3 :=
    small.trans (one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) hκ.ne'))
  obtain ⟨g, hg, origin, rare⟩ := exists_small_support hdeg herr h3 (scaleMixture (Fin n) m)
  by_contra! low
  have common := le_prob_scaleMixture hg (by rw [origin]; exact one_ne_zero) hκ low
  rw [div_eq_mul_one_div] at common
  have : (0 : ℝ) < 1 / 3 ^ κ := by positivity
  linarith [prob_scaleMixture_false_le (n := n) m]

/-- The uniform distribution alone forces degree about `log₂ (1 / ε)`, by the Schwartz–Zippel
lemma. -/
theorem le_degree_of_one_scale {P : ProbPoly ℝ (Fin n)} (hdeg : P.DegreeLe d)
    (herr : P.ComputesWithError 0 1 (orBool n) ε) (hn : 1 / 2 ^ n ≤ ε) (h3 : ε ≤ 1 / 3) :
    logb 2 (1 / ε) - logb 2 2.5 ≤ d := by
  classical
  have h0 : 0 < ε := hn.trans_lt' (by positivity)
  obtain ⟨g, hg, origin, rare⟩ := exists_small_support hdeg herr h3
    (FinDist.uniform ℝ (Fin n → Bool))
  have common := one_div_two_pow_le_density_support hg
    ⟨_, show g (fun _ => false) ≠ 0 by rw [origin]; exact one_ne_zero⟩
  have huniform (Q : (Fin n → Bool) → Prop) [DecidablePred Q] :
      (FinDist.uniform ℝ (Fin n → Bool)).prob Q = #{x | Q x} / 2 ^ n := by
    rw [FinDist.prob_uniform]
    simp
  have hone : (#{x : Fin n → Bool | x = fun _ => false} : ℝ) = 1 := by
    rw [filter_eq' univ, ite_eq_left (mem_univ _)]
    simp
  have hsupp : (#{x : Fin n → Bool | x ∈ Function.support g} : ℝ) =
      #{x : Fin n → Bool | g x ≠ 0} := by
    congr 2
    ext x
    simp [Function.mem_support]
  rw [huniform, huniform, hone] at rare
  rw [cubeDensity_eq_card_div, Fintype.card_fin, hsupp] at common
  have : 1 / 2 ^ d ≤ ε * 2.5 := by linarith
  rw [← logb_div (by positivity) (by norm_num), logb_le_iff_le_rpow one_lt_two (by positivity),
    rpow_natCast, div_div, one_div_le (by positivity) (by positivity)]
  linarith

/-! ### The choice of `κ` and `m` -/

/-- Compare a power `2 ^ (p / q)` with a number `y` through the integer powers
`2 ^ p` and `y ^ q`. -/
private theorem two_rpow_le_iff {p q : ℕ} (hq : q ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    (2 : ℝ) ^ ((p : ℝ) / q) ≤ y ↔ (2 : ℝ) ^ p ≤ y ^ q := by
  have hpow : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q = 2 ^ p := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq),
      rpow_natCast]
  rw [← hpow, pow_le_pow_iff_left₀ (by positivity) hy hq]

private theorem le_two_rpow_iff {p q : ℕ} (hq : q ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    y ≤ (2 : ℝ) ^ ((p : ℝ) / q) ↔ y ^ q ≤ (2 : ℝ) ^ p := by
  have hpow : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q = 2 ^ p := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq),
      rpow_natCast]
  rw [← hpow, pow_le_pow_iff_left₀ hy (by positivity) hq]

private theorem three_halves_le_logb_three : (1.5 : ℝ) ≤ logb 2 3 := by
  rw [le_logb_iff_rpow_le one_lt_two (by norm_num),
    show (1.5 : ℝ) = ((3 : ℕ) : ℝ) / (2 : ℕ) by norm_num, two_rpow_le_iff two_ne_zero (by norm_num)]
  norm_num

private theorem logb_three_le : logb 2 3 ≤ (1.6 : ℝ) := by
  rw [logb_le_iff_le_rpow one_lt_two (by norm_num),
    show (1.6 : ℝ) = ((8 : ℕ) : ℝ) / (5 : ℕ) by norm_num,
    le_two_rpow_iff (by norm_num) (by norm_num)]
  norm_num

private theorem logb_five_halves_le : logb 2 2.5 ≤ (1.4 : ℝ) := by
  rw [logb_le_iff_le_rpow one_lt_two (by norm_num),
    show (1.4 : ℝ) = ((7 : ℕ) : ℝ) / (5 : ℕ) by norm_num,
    le_two_rpow_iff (by norm_num) (by norm_num)]
  norm_num

private theorem log_two_le_one : log 2 ≤ 1 := by
  linarith [Real.log_two_lt_d9]

private theorem log_four_le : log 4 ≤ 1.5 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private theorem three_halves_le_logb_inv (h0 : 0 < ε) (h3 : ε ≤ 1 / 3) : 1.5 ≤ logb 2 (1 / ε) :=
  three_halves_le_logb_three.trans
    (logb_le_logb_of_le one_lt_two (by norm_num) ((le_div_iff₀ h0).2 (by linarith)))

/-- Take `κ = ⌊log₃ (1 / ε)⌋`. -/
private theorem exists_κ (h0 : 0 < ε) (h3 : ε ≤ 1 / 3) :
    ∃ κ : ℕ, 0 < κ ∧ ε ≤ 1 / 3 ^ κ ∧ logb 2 (1 / ε) ≤ 3.2 * κ := by
  have three : 3 ≤ 1 / ε := (le_div_iff₀ h0).2 (by linarith)
  obtain ⟨κ, below, above⟩ := exists_nat_pow_near (x := 1 / ε) (y := 3) (by linarith) (by norm_num)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h => three.not_gt (by simpa [h] using above)
  refine ⟨κ, hκ, (le_one_div (by positivity) h0).1 below, ?_⟩
  calc logb 2 (1 / ε) ≤ logb 2 (3 ^ (κ + 1)) :=
        logb_le_logb_of_le one_lt_two (by positivity) above.le
    _ ≤ (κ + 1) * 1.6 := by
        rw [logb_pow, Nat.cast_succ]
        gcongr
        exact logb_three_le
    _ ≤ 3.2 * κ := by linarith [(Nat.one_le_cast (α := ℝ)).2 hκ]

/-- If `log₂ (2 n / ℓ)` is at least `24 m + 3`, then `n` variables last for `m` rounds. -/
private theorem variables_last {m : ℕ} (hn : 0 < n) (h0 : 0 < ε) (h3 : ε ≤ 1 / 3)
    (h : 24 * m + 3 ≤ logb 2 (2 * n / logb 2 (1 / ε))) :
    exp (-(n * (keptFraction ^ m / 2))) ≤ ε / 4 := by
  have hℓ := three_halves_le_logb_inv h0 h3
  have hε : log ε = -(logb 2 (1 / ε) * log 2) := by
    rw [logb, div_mul_cancel₀ _ (log_pos one_lt_two).ne', one_div, log_inv, neg_neg]
  generalize logb 2 (1 / ε) = ℓ at *
  have many : 4 * ℓ ≤ n * keptFraction ^ m := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity),
      show (24 * m + 3 : ℝ) = (24 * m + 3 : ℕ) by simp, rpow_natCast,
      le_div_iff₀ (by linarith), pow_add, pow_mul] at h
    rw [keptFraction, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  rw [← le_log_iff_exp_le (by positivity), log_div h0.ne' (by norm_num), hε]
  have := log_four_le
  linarith [mul_le_of_le_one_right (by linarith : 0 ≤ ℓ) log_two_le_one]

/-- **Theorem 1.2.** Over the reals, a probabilistic polynomial for `OR_n` with error `ε`,
for `2^(-n) ≤ ε ≤ 1/3`, has degree at least `ℓ log₂ (2n/ℓ) / 3300`, where `ℓ = log₂ (1/ε)`. -/
theorem le_degree_of_computesWithError_orBool {P : ProbPoly ℝ (Fin n)} (hdeg : P.DegreeLe d)
    (herr : P.ComputesWithError 0 1 (orBool n) ε) (hn : 1 / 2 ^ n ≤ ε) (h3 : ε ≤ 1 / 3) :
    logb 2 (1 / ε) * logb 2 (2 * n / logb 2 (1 / ε)) / 3300 ≤ d := by
  have h0 : 0 < ε := hn.trans_lt' (by positivity)
  have pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h] at hn; norm_num at hn; linarith
  have hℓ := three_halves_le_logb_inv h0 h3
  set ℓ := logb 2 (1 / ε)
  set scales := logb 2 (2 * n / ℓ)
  obtain few | many := le_or_gt scales 27
  · linarith [le_degree_of_one_scale hdeg herr hn h3, logb_five_halves_le,
      mul_le_mul_of_nonneg_left few (by linarith : 0 ≤ ℓ)]
  · obtain ⟨κ, hκ, small, κ_large⟩ := exists_κ h0 h3
    let m := ⌊(scales - 3) / 24⌋₊
    have hm : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    have m_small : 24 * m + 3 ≤ scales := by
      linarith [Nat.floor_le (by linarith : 0 ≤ (scales - 3) / 24)]
    have m_large : scales ≤ 51 * m := by
      linarith [Nat.lt_floor_add_one ((scales - 3) / 24), (Nat.one_le_cast (α := ℝ)).2 hm]
    have : NeZero m := ⟨by omega⟩
    have main : (κ * m : ℝ) < 20 * d :=
      mod_cast lt_degree_of_many_scales hdeg herr hκ small (variables_last pos h0 h3 m_small)
    have : ℓ * scales ≤ 3.2 * κ * (51 * m) :=
      mul_le_mul κ_large m_large (by linarith) (by positivity)
    linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]

/-- **Theorem 1.2 at constant error: the real probabilistic degree of `OR_n` is `Ω(log n)`.** A
probabilistic polynomial over the reals for `OR_n`, `n ≥ 2`, that is right with probability at
least `2/3` on every input has degree at least `log₂ n / 3300`. -/
theorem logb_div_le_degree_of_computesWithError_orBool (hn : 2 ≤ n) {P : ProbPoly ℝ (Fin n)}
    (hdeg : P.DegreeLe d) (herr : P.ComputesWithError 0 1 (orBool n) (1 / 3)) :
    logb 2 n / 3300 ≤ d := by
  have four : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  refine le_trans ?_ (le_degree_of_computesWithError_orBool hdeg herr
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) le_rfl)
  have one : 1 ≤ logb 2 (1 / (1 / 3 : ℝ)) := by
    rw [one_div_one_div]
    linarith [three_halves_le_logb_three]
  have two : logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    rw [one_div_one_div]
    linarith [logb_three_le]
  replace hn : (2 : ℝ) ≤ n := mod_cast hn
  generalize logb 2 (1 / (1 / 3 : ℝ)) = ℓ at *
  generalize (n : ℝ) = x at *
  have more : logb 2 x ≤ logb 2 (2 * x / ℓ) :=
    logb_le_logb_of_le one_lt_two (by linarith) ((le_div_iff₀ (by linarith)).2 (by nlinarith))
  gcongr ?_ / _
  exact more.trans (le_mul_of_one_le_left ((logb_nonneg one_lt_two (by linarith)).trans more) one)

end ProbPoly

end Cslib.Circuits.Boolean.ProbabilisticPoly
