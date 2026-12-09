/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jensen–Shannon divergence and squared Hellinger inequality

The Jensen–Shannon divergence in bits (`Cslib.Probability.PMF.jsDiv`) between two discrete
distributions `p, q : PMF α` on a finite type is the mutual information `I(B; T)` where
`B ~ Unif(Bool)` selects `p` (`false`) or `q` (`true`), equivalently
`H((p + q) / 2) - (H(p) + H(q)) / 2` (`Cslib.Probability.PMF.jsDiv_eq_entropy_sub`).

The main inequality `Cslib.Probability.PMF.hellingerSq_le_jsDiv` proves
`hellingerSq p q ≤ jsDiv p q` via the exact one-variable inflection split at
`t* = √(1 - (log 2)²)` [BarYossefJayramKumarSivakumar2004, Lemma 6.2].

## Main definitions

* `Cslib.Probability.PMF.jsDiv`: Jensen–Shannon divergence in bits.

## Main results

* `Cslib.Probability.PMF.jsDiv_eq_mutualInfo`: unfolding identity in terms of `mutualInfo`.
* `Cslib.Probability.PMF.jsDiv_eq_entropy_sub`: entropy-difference form of `jsDiv`.
* `Cslib.Probability.PMF.hellingerSq_le_jsDiv`: `h²(p, q) ≤ JS_bits(p, q)`
  [BarYossefJayramKumarSivakumar2004, Lemma 6.2].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*][BarYossefJayramKumarSivakumar2004], Lemma 6.2.
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators ENNReal

variable {α : Type*}

/-- The **Jensen–Shannon divergence** in bits between two discrete distributions `p, q : PMF α`,
defined as the mutual information `I(B; T)` where `B ~ Unif(Bool)` selects `p` (`false`) or `q`
(`true`). -/
noncomputable def jsDiv [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b => (if b then q else p).map (b, ·))

/-- Unfolding identity for `jsDiv` in terms of `mutualInfo`. -/
theorem jsDiv_eq_mutualInfo [Finite α] (p q : PMF α) :
    jsDiv p q =
      mutualInfo ((PMF.uniformOfFintype Bool).bind fun b => (if b then q else p).map (b, ·)) := by
  rw [jsDiv]

private lemma mixBool_apply (p q : PMF α) (a : α) :
    (((PMF.uniformOfFintype Bool).bind fun b => if b then q else p) a).toReal =
      ((p a).toReal + (q a).toReal) / 2 := by
  rw [bind_apply_toReal, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
    Bool.false_eq_true, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- `jsDiv p q` equals the entropy of the uniform mixture `(p + q) / 2` minus the average of the
entropies of `p` and `q`. -/
theorem jsDiv_eq_entropy_sub [Finite α] (p q : PMF α) :
    jsDiv p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b => if b then q else p) -
        (entropy p + entropy q) / 2 := by
  rw [jsDiv, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, conditionalEntropy_bind_pair]
  have hsnd : ((PMF.uniformOfFintype Bool).bind fun b => (if b then q else p).map (b, ·)).map
      Prod.snd = (PMF.uniformOfFintype Bool).bind fun b => if b then q else p := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg _ (funext fun b => PMF.map_id _)
  rw [hsnd, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
    Bool.false_eq_true, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma one_sub_sqrt_le_jsTerm {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - Real.sqrt (1 - t ^ 2) ≤
      ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / (2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_one
  let g : ℝ → ℝ := fun x =>
    ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / (2 * Real.log 2) -
      (1 - Real.sqrt (1 - x ^ 2))
  let g' : ℝ → ℝ := fun x =>
    (Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2) - x / Real.sqrt (1 - x ^ 2)
  rw [← sub_nonneg]
  change 0 ≤ g t
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by
    simp only [g, one_add_one_eq_two, sub_self, zero_mul, add_zero, one_pow, Real.sqrt_zero,
      sub_zero]
    field_simp
    ring
  have hg'0 : g' 0 = 0 := by simp [g']
  have hderiv_g : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x ⟨hx0, hx1⟩
    have h1p : (1 + x) ≠ 0 := by linarith
    have h1m : (1 - x) ≠ 0 := by linarith
    have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa using hlin.log h1p
      convert hlin.mul hlog using 1
      field_simp
    have hd2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
        simpa using hlin.log h1m
      convert hlin.mul hlog using 1
      field_simp
      ring
    have hd_num : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y))
        (Real.log (1 + x) - Real.log (1 - x)) x := by
      convert hd1.add hd2 using 1; ring
    have hd_log : HasDerivAt (fun y : ℝ =>
        ((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / (2 * Real.log 2))
        ((Real.log (1 + x) - Real.log (1 - x)) / (2 * Real.log 2)) x :=
      hd_num.div_const (2 * Real.log 2)
    have hd_inner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.const_sub 1 using 1; ring
    have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2))
        (-x / Real.sqrt (1 - x ^ 2)) x := by
      convert hd_inner.sqrt hsq_pos.ne' using 1
      field_simp
    have hd_sub : HasDerivAt (fun y : ℝ => 1 - Real.sqrt (1 - y ^ 2))
        (x / Real.sqrt (1 - x ^ 2)) x := by
      convert hd_sqrt.const_sub 1 using 1; ring
    exact hd_log.sub hd_sub
  have hderiv_g' : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g'
        (1 / (Real.log 2 * (1 - x ^ 2)) - 1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) x := by
    intro x ⟨hx0, hx1⟩
    have h1p : (1 + x) ≠ 0 := by linarith
    have h1m : (1 - x) ≠ 0 := by linarith
    have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith
    have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have hlp : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1p
    have hlm : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h1m
    have hd_l : HasDerivAt (fun y : ℝ => (Real.log (1 + y) - Real.log (1 - y)) / (2 * Real.log 2))
        (1 / (Real.log 2 * (1 - x ^ 2))) x := by
      convert (hlp.sub hlm).div_const (2 * Real.log 2) using 1
      have : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
      field_simp
      linarith
    have hd_inner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
      convert (hasDerivAt_pow 2 x).const_sub 1 using 1; ring
    have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2))
        (-x / Real.sqrt (1 - x ^ 2)) x := by
      convert hd_inner.sqrt hsq_pos.ne' using 1; field_simp
    have hd_r : HasDerivAt (fun y : ℝ => y / Real.sqrt (1 - y ^ 2))
        (1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) x := by
      refine ((hasDerivAt_id x).div hd_sqrt hrt_pos.ne').congr_deriv ?_
      have hrt2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hsq_pos.le
      have hsq_ne : 1 - x ^ 2 ≠ 0 := hsq_pos.ne'
      field_simp
      rw [hrt2]
      simp only [id_eq]
      ring
    exact hd_l.sub hd_r
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun y : ℝ => (1 + y) * Real.log (1 + y)) (Set.Icc 0 1) :=
      Real.continuous_mul_log.comp_continuousOn ((continuous_const.add continuous_id).continuousOn)
    have h2 : ContinuousOn (fun y : ℝ => (1 - y) * Real.log (1 - y)) (Set.Icc 0 1) :=
      Real.continuous_mul_log.comp_continuousOn ((continuous_const.sub continuous_id).continuousOn)
    have h3 : ContinuousOn (fun y : ℝ => 1 - Real.sqrt (1 - y ^ 2)) (Set.Icc 0 1) :=
      continuousOn_const.sub
        (Real.continuous_sqrt.comp_continuousOn
          ((continuous_const.sub (continuous_pow 2)).continuousOn))
    exact ((h1.add h2).div_const (2 * Real.log 2)).sub h3
  set tStar : ℝ := Real.sqrt (1 - Real.log 2 ^ 2)
  have htStar_sq : tStar ^ 2 = 1 - Real.log 2 ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  have htStar_pos : 0 < tStar := Real.sqrt_pos.mpr (by nlinarith)
  have htStar_lt : tStar < 1 := by
    have : 1 - Real.log 2 ^ 2 < 1 ^ 2 := by nlinarith
    exact (Real.sqrt_lt' one_pos).mpr this
  have hg'_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) tStar, 0 ≤ g' x := by
    have hmono : MonotoneOn g' (Set.Icc 0 tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar) ?_ ?_ ?_
      · exact fun x hx =>
          (hderiv_g' x ⟨hx.1, hx.2.trans_lt htStar_lt⟩).continuousAt.continuousWithinAt
      · exact fun x hx =>
          (hderiv_g' x ⟨(interior_subset hx).1,
            (interior_subset hx).2.trans_lt htStar_lt⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxlt : x < 1 := hx.2.trans htStar_lt
        rw [(hderiv_g' x ⟨hx.1.le, hxlt⟩).deriv]
        have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
        have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
        have hrt_ge : Real.log 2 ≤ Real.sqrt (1 - x ^ 2) := by
          rw [Real.le_sqrt hlog2.le hsq_pos.le]
          have : x ^ 2 ≤ tStar ^ 2 := by nlinarith [hx.1, hx.2]
          linarith [htStar_sq]
        rw [sub_nonneg]
        refine one_div_le_one_div_of_le (mul_pos hlog2 hsq_pos) ?_
        have := mul_le_mul_of_nonneg_left hrt_ge hsq_pos.le
        linarith
    intro x hx
    simpa only [hg'0] using hmono ⟨le_rfl, htStar_pos.le⟩ hx hx.1
  have hg_left : ∀ x ∈ Set.Icc (0 : ℝ) tStar, 0 ≤ g x := by
    have hmono : MonotoneOn g (Set.Icc 0 tStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar)
        (hg_cont.mono (Set.Icc_subset_Icc_right htStar_lt.le)) ?_ ?_
      · exact fun x hx =>
          (hderiv_g x ⟨(interior_subset hx).1,
            (interior_subset hx).2.trans_lt htStar_lt⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_g x ⟨hx.1.le, hx.2.trans htStar_lt⟩).deriv]
        exact hg'_nonneg x ⟨hx.1.le, hx.2.le⟩
    intro x hx
    simpa only [hg0] using hmono ⟨le_rfl, htStar_pos.le⟩ hx hx.1
  by_cases ht_le : t ≤ tStar
  · exact hg_left t ⟨ht0, ht_le⟩
  · push Not at ht_le
    by_cases ht_eq : t = 1
    · subst ht_eq; linarith [hg1]
    have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    by_contra hneg
    push Not at hneg
    obtain ⟨c, ⟨htc, hc1⟩, hc_eq⟩ := exists_deriv_eq_slope g ht_lt
      (hg_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx => (hderiv_g x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt)
    have hgc_pos : 0 < g' c := by
      rw [← (hderiv_g c ⟨by linarith, hc1⟩).deriv, hc_eq, hg1, zero_sub]
      exact div_pos (by linarith) (by linarith)
    have hanti : AntitoneOn g' (Set.Icc tStar c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc tStar c) ?_ ?_ ?_
      · exact fun x hx =>
          (hderiv_g' x ⟨by linarith [hx.1], hx.2.trans_lt hc1⟩).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv_g' x
          ⟨by linarith [(interior_subset hx).1],
            (interior_subset hx).2.trans_lt hc1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxlt : x < 1 := hx.2.trans hc1
        rw [(hderiv_g' x ⟨by linarith [hx.1], hxlt⟩).deriv]
        have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hxlt]
        have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
        have hrt_le : Real.sqrt (1 - x ^ 2) ≤ Real.log 2 := by
          rw [Real.sqrt_le_left hlog2.le]
          have : tStar ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, htStar_pos]
          linarith [htStar_sq]
        rw [sub_nonpos]
        refine one_div_le_one_div_of_le (mul_pos hsq_pos hrt_pos) ?_
        have := mul_le_mul_of_nonneg_left hrt_le hsq_pos.le
        linarith
    have hg_mono_mid : MonotoneOn g (Set.Icc tStar t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc tStar t)
        (hg_cont.mono (Set.Icc_subset_Icc htStar_pos.le ht1)) ?_ ?_
      · exact fun x hx => (hderiv_g x
          ⟨by linarith [(interior_subset hx).1],
            (interior_subset hx).2.trans_lt ht_lt⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv_g x ⟨by linarith [hx.1], hx.2.trans ht_lt⟩).deriv]
        exact hgc_pos.le.trans (hanti ⟨hx.1.le, hx.2.le.trans htc.le⟩
          ⟨ht_le.le.trans htc.le, le_rfl⟩ (hx.2.le.trans htc.le))
    have hgt_ge : g tStar ≤ g t := hg_mono_mid ⟨le_rfl, ht_le.le⟩ ⟨ht_le.le, le_rfl⟩ ht_le.le
    linarith [hg_left tStar ⟨htStar_pos.le, le_rfl⟩]

private lemma pointwise_hellinger_le_js {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 / 2 ≤
      (Real.negMulLog ((u + v) / 2) - (Real.negMulLog u + Real.negMulLog v) / 2) / Real.log 2 := by
  by_cases hsum : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0]
  have hsum_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hsum)
  set s := (u + v) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  set t := |u - v| / (u + v)
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hsum_pos.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hsum_pos, abs_le]
    constructor <;> linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpair : (u = s * (1 + t) ∧ v = s * (1 - t)) ∨ (u = s * (1 - t) ∧ v = s * (1 + t)) := by
    rcases le_total v u with hvu | huv
    · left
      have habs : |u - v| = u - v := abs_of_nonneg (by linarith)
      constructor <;> (dsimp only [s, t]; rw [habs]; field_simp; ring)
    · right
      have habs : |u - v| = v - u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      constructor <;> (dsimp only [s, t]; rw [habs]; field_simp; ring)
  have hlhs : (Real.sqrt u - Real.sqrt v) ^ 2 / 2 = s * (1 - Real.sqrt (1 - t ^ 2)) := by
    have hmul : u * v = s ^ 2 * (1 - t ^ 2) := by
      rcases hpair with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ <;> (rw [hu', hv']; ring)
    have hsq : Real.sqrt (u * v) = s * Real.sqrt (1 - t ^ 2) := by
      rw [hmul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, mul_assoc 2, ← Real.sqrt_mul hu, hsq]
    dsimp only [s]; ring
  have hrhs : (Real.negMulLog ((u + v) / 2) - (Real.negMulLog u + Real.negMulLog v) / 2) /
      Real.log 2 =
      s * (((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / (2 * Real.log 2)) := by
    have hnm : Real.negMulLog u + Real.negMulLog v =
        2 * Real.negMulLog s -
          s * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) := by
      rcases hpair with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ <;>
        (rw [hu', hv', Real.negMulLog_mul, Real.negMulLog_mul]; simp only [Real.negMulLog]; ring)
    rw [show (u + v) / 2 = s from rfl, hnm]
    field_simp
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (one_sub_sqrt_le_jsTerm ht0 ht1) hs_pos.le

/-- **BJKS Lemma 6.2:** For any two discrete distributions `p, q : PMF α` on a finite type, the
squared Hellinger distance is at most the Jensen–Shannon divergence in bits:
`hellingerSq p q ≤ jsDiv p q` [BarYossefJayramKumarSivakumar2004, Lemma 6.2]. -/
theorem hellingerSq_le_jsDiv [Finite α] (p q : PMF α) :
    hellingerSq p q ≤ jsDiv p q := by
  let := Fintype.ofFinite α
  rw [hellingerSq_eq_sum, jsDiv_eq_entropy_sub, entropy_eq_sum, entropy_eq_sum, entropy_eq_sum]
  simp_rw [mixBool_apply]
  have hrhs : (∑ a, Real.negMulLog (((p a).toReal + (q a).toReal) / 2)) / Real.log 2 -
      ((∑ a, Real.negMulLog (p a).toReal) / Real.log 2 +
        (∑ a, Real.negMulLog (q a).toReal) / Real.log 2) / 2 =
      ∑ a, (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) -
        (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / 2) / Real.log 2 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hrhs, Finset.sum_div]
  exact Finset.sum_le_sum fun a _ =>
    pointwise_hellinger_le_js ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end Cslib.Probability.PMF
