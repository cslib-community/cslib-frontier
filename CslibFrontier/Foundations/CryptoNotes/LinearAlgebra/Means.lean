/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.CryptoNotes.LinearAlgebra.Convexity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-! # Inequalities between means

Further forms of the inequalities of the means, of Hölder and of Minkowski, for finite sums of real
numbers: with weights,
with many factors, and without roots. Also the comparison of power means and of `p`-norms.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

namespace Real
open _root_.Real Cslib.CryptoNotes.Real

variable {ι κ : Type*} (s : Finset ι) {p q : ℝ}

/-! ## Arithmetic and geometric means -/

/-- **AM-GM** without roots: a product is at most the same power of the average. -/
theorem prod_le_average_pow (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) : ∏ i ∈ s, z i ≤ ((∑ i ∈ s,
    z i) / #s) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have n0 : #s ≠ 0 := (card_pos.2 hs).ne'
  have := geom_mean_le_arith_mean_weighted s (fun _ => (#s : ℝ)⁻¹) z (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0)]) hz
  rw [finsetProd_rpow s z hz, ← mul_sum, inv_mul_eq_div] at this
  exact (rpow_inv_natCast_pow (prod_nonneg hz) n0).symm.trans_le
    (pow_le_pow_left₀ (rpow_nonneg (prod_nonneg hz) _) this _)

/-- The harmonic mean is at most the arithmetic mean. -/
theorem card_sq_div_sum_le_sum_inv (z : ι → ℝ) (hz : ∀ i ∈ s, 0 < z i) :
    (#s : ℝ) ^ 2 / ∑ i ∈ s, z i ≤ ∑ i ∈ s, (z i)⁻¹ := by
  simpa using sq_sum_div_le_sum_sq_div s (fun _ => (1 : ℝ)) hz

/-! ## Hölder -/

/-- **Hölder's inequality** for any number of factors, with exponents `θ k` that sum to one. -/
theorem sum_prod_rpow_le_prod_sum_rpow (t : Finset κ) (θ : κ → ℝ) (f : κ → ι → ℝ) (hθ : ∀ k ∈ t,
    0 ≤ θ k)
    (hθ' : ∑ k ∈ t, θ k = 1) (hf : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) :
    ∑ i ∈ s, ∏ k ∈ t, f k i ^ θ k ≤ ∏ k ∈ t, (∑ i ∈ s, f k i) ^ θ k := by
  have hS (k) (hk : k ∈ t) : 0 ≤ ∑ i ∈ s, f k i := sum_nonneg (hf k hk)
  have hP : 0 ≤ ∏ k ∈ t, (∑ i ∈ s, f k i) ^ θ k := prod_nonneg fun k hk => rpow_nonneg (hS k hk) _
  -- Divide each factor by its sum, and apply AM-GM term by term.
  calc ∑ i ∈ s, ∏ k ∈ t, f k i ^ θ k
      = (∏ k ∈ t, (∑ i ∈ s, f k i) ^ θ k) * ∑ i ∈ s, ∏ k ∈ t, (f k i / ∑ j ∈ s, f k j) ^ θ k := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k hk => ?_
        rw [← mul_rpow (hS k hk) (div_nonneg (hf k hk i hi) (hS k hk))]
        by_cases h : ∑ j ∈ s, f k j = 0
        · rw [(sum_eq_zero_iff_of_nonneg (hf k hk)).1 h i hi, zero_div, mul_zero]
        · rw [mul_div_cancel₀ _ h]
    _ ≤ _ := mul_le_of_le_one_right hP <| by
        refine (sum_le_sum fun i hi => geom_mean_le_arith_mean_weighted t θ _ hθ hθ' fun k hk =>
          div_nonneg (hf k hk i hi) (hS k hk)).trans ?_
        rw [sum_comm, ← hθ']
        refine sum_le_sum fun k hk => ?_
        rw [← mul_sum, ← sum_div]
        exact mul_le_of_le_one_right (hθ k hk) (div_self_le_one _)

/-- Hölder's inequality in the form used for interpolation. -/
theorem sum_rpow_mul_rpow_le {f g : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i ^ a * g i ^ b ≤ (∑ i ∈ s, f i) ^ a * (∑ i ∈ s, g i) ^ b := by
  simpa using sum_prod_rpow_le_prod_sum_rpow s univ (cond · a b) (cond · f g) (by simp [ha, hb])
    (by simpa using hab) fun k _ => by cases k; exacts [hg, hf]

/-- Hölder's inequality for `n` factors with the exponent `n` each, and with weights. -/
theorem sum_mul_prod_pow_card_le (t : Finset κ) (w : ι → ℝ) (f : κ → ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ k ∈ t, ∀ i ∈ s, 0 ≤ f k i) :
    (∑ i ∈ s, w i * ∏ k ∈ t, f k i) ^ #t ≤ ∏ k ∈ t, ∑ i ∈ s, w i * f k i ^ #t := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  have n0 : #t ≠ 0 := (card_pos.2 ht).ne'
  have nn (k) (hk : k ∈ t) (i) (hi : i ∈ s) : 0 ≤ w i * f k i ^ #t :=
      mul_nonneg (hw i hi) (pow_nonneg (hf k hk i hi) _)
  have := sum_prod_rpow_le_prod_sum_rpow s t (fun _ => (#t : ℝ)⁻¹) _ (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0)]) nn
  rw [finsetProd_rpow t _ fun k hk => sum_nonneg (nn k hk)] at this
  refine (pow_le_pow_left₀ (sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (prod_nonneg fun k hk => hf k hk i hi))
    ((sum_congr rfl fun i hi => ?_).trans_le this) _).trans_eq
    (rpow_inv_natCast_pow (prod_nonneg fun k hk => sum_nonneg (nn k hk)) n0)
  rw [finsetProd_rpow t _ fun k hk =>
      nn k hk i hi, prod_mul_distrib, prod_const, prod_pow, ← mul_pow,
    pow_rpow_inv_natCast (mul_nonneg (hw i hi) (prod_nonneg fun k hk => hf k hk i hi)) n0]

/-- **Hölder's inequality** with weights, for instance for expectations. -/
theorem sum_mul_mul_le_Lp_mul_Lq {w f g : ι → ℝ} (h : p.HolderConjugate q) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * (f i * g i) ≤ (∑ i ∈ s, w i * f i ^ p) ^ (1 / p) * (∑ i ∈ s,
        w i * g i ^ q) ^ (1 / q) := by
  rw [one_div, one_div]
  refine (sum_congr rfl fun i hi => ?_).trans_le (sum_rpow_mul_rpow_le s (inv_pos.2 h.pos).le
    (inv_pos.2 h.right_pos).le h.inv_add_inv_eq_one (fun i hi =>
        mul_nonneg (hw i hi) (rpow_nonneg (hf i hi) p))
    fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (hg i hi) q))
  rw [mul_rpow (hw i hi) (rpow_nonneg (hf i hi) p), mul_rpow (hw i hi) (rpow_nonneg (hg i hi) q),
    rpow_rpow_inv (hf i hi) h.pos.ne', rpow_rpow_inv (hg i hi) h.right_pos.ne', mul_mul_mul_comm,
    ← rpow_add' (hw i hi) (h.inv_add_inv_eq_one ▸ one_ne_zero), h.inv_add_inv_eq_one, rpow_one]

/-! ## Minkowski -/

/-- **Minkowski's inequality** with weights. -/
theorem Lp_add_le_weighted (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * |f i + g i| ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, w i * |f i| ^ p) ^ (1 / p) + (∑ i ∈ s, w i * |g i| ^ p) ^ (1 / p) := by
  have p0 : 0 < p := by linarith
  have e (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) : ∑ i ∈ s, (w i ^ p⁻¹ * u i) ^ p = ∑ i ∈ s,
      w i * u i ^ p :=
    sum_congr rfl fun i hi =>
        by rw [mul_rpow (rpow_nonneg (hw i hi) _) (hu i), rpow_inv_rpow (hw i hi) p0.ne']
  have := Lp_add_le_of_nonneg s hp (fun i hi =>
      mul_nonneg (rpow_nonneg (hw i hi) p⁻¹) (abs_nonneg (f i)))
    fun i hi => mul_nonneg (rpow_nonneg (hw i hi) p⁻¹) (abs_nonneg (g i))
  simp only [← mul_add] at this
  rw [e _ fun i => abs_nonneg (f i), e _ fun i => abs_nonneg (g i),
    e _ fun i => add_nonneg (abs_nonneg (f i)) (abs_nonneg (g i))] at this
  exact (rpow_le_rpow (sum_nonneg fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (abs_nonneg _) _))
    (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) p0.le) (hw i hi))
    (by positivity)).trans this

/-! ## Power means -/

/-- Power means increase with the exponent. -/
theorem rpow_mean_le_rpow_mean (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, w i * z i ^ p) ^ (1 / p) ≤ (∑ i ∈ s, w i * z i ^ q) ^ (1 / q) := by
  have nn (r : ℝ) : 0 ≤ ∑ i ∈ s, w i * z i ^ r := sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (rpow_nonneg (hz i hi) r)
  rw [one_div, one_div, le_rpow_inv_iff_of_pos (rpow_nonneg (nn p) _) (nn q) (hp.trans_le hpq),
      ← rpow_mul (nn p)]
  refine (rpow_arith_mean_le_arith_mean_rpow s w _ hw hw' (fun i hi => rpow_nonneg (hz i hi) p)
    (by rwa [inv_mul_eq_div, one_le_div hp])).trans_eq (sum_congr rfl fun i hi => ?_)
  rw [← rpow_mul (hz i hi), mul_inv_cancel_left₀ hp.ne']

theorem sum_rpow_le_const_mul_rpow_sum {f : ι → ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hf : ∀ i ∈ s,
    0 ≤ f i) :
    ∑ i ∈ s, f i ^ p ≤ (#s : ℝ) ^ (1 - p) * (∑ i ∈ s, f i) ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact (sum_empty (f := fun i => f i ^ p)).trans_le
      (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (sum_nonneg hf) _))
  have n0 : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 hs)
  have := ConcaveOn.le_map_sum_div_card (concaveOn_rpow h₀ h₁) hs hf
  rw [div_rpow (sum_nonneg hf) n0.le, div_le_iff₀ n0] at this
  rw [rpow_sub n0, rpow_one]
  exact this.trans_eq (by ring)

/-! ## Powers of a sum -/

theorem rpow_add_le_mul_rpow_add_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have := ConvexOn.map_add_div_two_le (convexOn_rpow hp) ha hb
  rw [div_rpow (add_nonneg ha hb) zero_le_two, div_le_iff₀ (rpow_pos_of_pos two_pos p)] at this
  rw [rpow_sub_one two_ne_zero]
  exact this.trans_eq (by ring)

theorem sum_rpow_le_rpow_sum {f : ι → ℝ} (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rpow_nonneg le_rfl p
  | insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi, sum_insert hi]
    linarith [ih hf.2, add_rpow_le_rpow_add hf.1 (sum_nonneg hf.2) hp]

theorem rpow_sum_le_sum_rpow {f : ι → ℝ} (h₀ : 0 < p) (h₁ : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_rpow h₀.ne']
  | insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi, sum_insert hi]
    linarith [ih hf.2, rpow_add_le_add_rpow hf.1 (sum_nonneg hf.2) h₀.le h₁]

/-- The `p`-norms of a vector decrease as `p` grows. -/
theorem Lq_le_Lp_of_nonneg {f : ι → ℝ} (hp : 0 < p) (hpq : p ≤ q) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have nn (r : ℝ) : 0 ≤ ∑ i ∈ s, f i ^ r := sum_nonneg fun i hi => rpow_nonneg (hf i hi) r
  rw [one_div, one_div, rpow_inv_le_iff_of_pos (nn q) (rpow_nonneg (nn p) _) (hp.trans_le hpq),
      ← rpow_mul (nn p)]
  refine (sum_congr rfl fun i hi => ?_).trans_le (sum_rpow_le_rpow_sum s
    (by rwa [inv_mul_eq_div, one_le_div hp]) fun i hi => rpow_nonneg (hf i hi) p)
  rw [← rpow_mul (hf i hi), mul_inv_cancel_left₀ hp.ne']

end Real

end Cslib.CryptoNotes
