/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Logic.Equiv.Prod

/-!
# Coins, products and conditioning for real finite distributions

Tools for real-valued finite distributions `Cslib.Probability.FinDist ℝ α`: a biased coin, the
exchange of two expectations, a point in the support that is at most the mean, Jensen's inequality
for the logarithm, pushing an independent product forward coordinatewise, and a conditioning
principle for independent samples read through a partial view.

## Main definitions

* `Cslib.Probability.FinDist.coin`: the coin that shows `true` with probability `q`.

## Main results

* `Cslib.Probability.FinDist.expect_coin`: the expectation under a coin.
* `Cslib.Probability.FinDist.expect_comm`: Fubini's theorem for two finite distributions.
* `Cslib.Probability.FinDist.exists_pmf_ne_zero_le_expect`: some outcome of positive mass is at
  most the mean.
* `Cslib.Probability.FinDist.expect_log_le_log_expect`: Jensen's inequality for the logarithm.
* `Cslib.Probability.FinDist.expect_pi_comp`: an independent product pushed forward coordinatewise
  is the independent product of the pushforwards.
* `Cslib.Probability.FinDist.prob_pi_forall`: events on the coordinates of an independent product
  are independent.
* `Cslib.Probability.FinDist.expect_pi_uniform`: the uniform expectation over a cube.
* `Cslib.Probability.FinDist.expect_pi_expect_pi`: two independent products are the independent
  product of the pairs.
* `Cslib.Probability.FinDist.expect_pi_le_of_view`: if an event `E` has conditional probability at
  most `η` given each value of a view, then, given the views of independent samples, the samples
  in `E` form an independent random set of rates at most `η`.
-/

public section

namespace Cslib.Probability.FinDist

open Finset
open scoped BigOperators

variable {α β ι : Type*} [Fintype α]

/-! ### Coins -/

/-- The coin that shows `true` with probability `q` and `false` with probability `1 - q`. -/
@[expose] def coin (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FinDist ℝ Bool where
  pmf b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [h0, h1]
  sum_eq_one := by simp

@[simp]
theorem coin_pmf {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    (coin q h0 h1).pmf b = if b then q else 1 - q :=
  rfl

/-- The expectation under a coin. -/
theorem expect_coin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (g : Bool → ℝ) :
    (coin q h0 h1).expect g = q * g true + (1 - q) * g false := by
  simp only [expect, Fintype.sum_bool, coin_pmf, ite_true, Bool.false_eq_true, ite_false]

/-! ### Expectations -/

/-- **Fubini's theorem** for two finite distributions. -/
theorem expect_comm [Fintype β] (D₁ : FinDist ℝ α) (D₂ : FinDist ℝ β) (g : α → β → ℝ) :
    D₁.expect (fun a => D₂.expect (g a)) = D₂.expect fun b => D₁.expect fun a => g a b := by
  simp only [expect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Some outcome of positive mass takes a value at most the mean. -/
theorem exists_pmf_ne_zero_le_expect (D : FinDist ℝ α) (g : α → ℝ) :
    ∃ a, D.pmf a ≠ 0 ∧ g a ≤ D.expect g := by
  by_contra! h
  have hlt : D.expect g < D.expect g := by
    calc D.expect g = ∑ a, D.pmf a * D.expect g := by rw [← sum_mul, D.sum_eq_one, one_mul]
      _ < ∑ a, D.pmf a * g a := by
          obtain ⟨a, ha⟩ : ∃ a, D.pmf a ≠ 0 := by
            by_contra! h0
            simpa [h0] using D.sum_eq_one
          refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, ?_⟩
          · by_cases hb : D.pmf b = 0
            · simp [hb]
            · exact mul_le_mul_of_nonneg_left (h b hb).le (D.nonneg b)
          · exact mul_lt_mul_of_pos_left (h a ha) (lt_of_le_of_ne (D.nonneg a) (Ne.symm ha))
  exact hlt.false

/-- **Jensen's inequality for the logarithm.** -/
theorem expect_log_le_log_expect (D : FinDist ℝ α) {X : α → ℝ} (hX : ∀ a, 0 < X a) :
    (D.expect fun a => Real.log (X a)) ≤ Real.log (D.expect X) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := D.pmf) (p := X)
    (fun a _ => D.nonneg a) D.sum_eq_one fun a _ => hX a
  simpa only [expect, smul_eq_mul] using h

/-! ### Independent products -/

section Pi

variable [Fintype ι] [DecidableEq ι]

/-- Pushing an independent product forward coordinatewise gives the independent product of the
pushforwards. -/
theorem expect_pi_comp [Fintype β] [DecidableEq β] (D : ι → FinDist ℝ α) (f : α → β)
    (g : (ι → β) → ℝ) :
    (pi D).expect (fun a => g fun i => f (a i)) = (pi fun i => (D i).map f).expect g := by
  classical
  simp only [expect, pi_pmf, map_pmf]
  symm
  calc ∑ w : ι → β, (∏ i, ∑ x ∈ univ.filter fun x => f x = w i, (D i).pmf x) * g w
      = ∑ w : ι → β, ∑ a ∈ univ.filter fun a : ι → α => (fun i => f (a i)) = w,
          (∏ i, (D i).pmf (a i)) * g w := by
        refine sum_congr rfl fun w _ => ?_
        rw [prod_univ_sum, ← sum_mul]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, funext_iff]
    _ = ∑ a : ι → α, (∏ i, (D i).pmf (a i)) * g fun i => f (a i) := by
        rw [← sum_fiberwise univ (fun a : ι → α => fun i => f (a i))]
        exact sum_congr rfl fun w _ => sum_congr rfl fun a ha => by
          rw [(mem_filter.1 ha).2]

/-- Events on the coordinates of an independent product are independent. -/
theorem prob_pi_forall (D : ι → FinDist ℝ α) (P : ι → α → Prop) :
    (pi D).prob (fun f => ∀ i, P i (f i)) = ∏ i, (D i).prob (P i) := by
  classical
  simp only [prob_eq_expect_ite]
  rw [← expect_pi_prod]
  refine expect_congr _ fun f => ?_
  by_cases h : ∀ i, P i (f i)
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ite_eq_right h, prod_eq_zero (mem_univ i) (by simp [hi])]

/-- The uniform expectation over a finite cube `ι → α` is the expectation under the independent
product of uniform coordinates. -/
theorem expect_pi_uniform [Nonempty α] (g : (ι → α) → ℝ) :
    (pi fun _ : ι => uniform ℝ α).expect g = 𝔼 x, g x := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, expect]
  simp only [pi_pmf, uniform_pmf, prod_const, card_univ, div_eq_mul_inv, inv_pow,
    Nat.cast_pow]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Two independent products are the independent product of the pairs. -/
theorem expect_pi_expect_pi [Fintype β] (D : ι → FinDist ℝ α) (D' : ι → FinDist ℝ β)
    (g : (ι → α) → (ι → β) → ℝ) :
    ((pi D).expect fun a => (pi D').expect (g a)) =
      (pi fun i => (D i).prod (D' i)).expect fun w => g (fun i => (w i).1) fun i => (w i).2 := by
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => β)
  simp only [expect, pi_pmf, prod_pmf, mul_sum, prod_mul_distrib]
  rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
  refine sum_congr rfl fun w _ => ?_
  simp only [e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, mul_assoc]

/-- **Conditioning on a view of independent samples.** Suppose that the event `E` has probability
at most `η` times the probability of each value `v` of a `view` of a sample. Then any bound that
holds for every independent random set of rates at most `η`, whatever the views, also holds when
the set is that of the independent samples in `E`, given their views. -/
theorem expect_pi_le_of_view [Finite β] (D : FinDist ℝ α) (view : α → β) (E : α → Bool) {η c : ℝ}
    (hη : 0 ≤ η)
    (rare : ∀ v, D.prob (fun a => view a = v ∧ E a = true) ≤ η * D.prob (fun a => view a = v))
    (φ : (ι → β) → (ι → Bool) → ℝ)
    (h : ∀ (v : ι → β) (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1), (∀ i, p i ≤ η) →
      (pi fun i => coin (p i) (hp i).1 (hp i).2).expect (φ v) ≤ c) :
    (pi fun _ : ι => D).expect (fun a => φ (fun i => view (a i)) fun i => E (a i)) ≤ c := by
  classical
  have := Fintype.ofFinite β
  let pv (v : β) : ℝ := D.prob fun a => view a = v
  let q (v : β) : ℝ := D.prob (fun a => view a = v ∧ E a = true) / pv v
  have hprob_le (v : β) : D.prob (fun a => view a = v ∧ E a = true) ≤ pv v :=
    D.prob_mono fun _ ha => ha.1
  have hq (v : β) : q v ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (D.prob_nonneg _) (D.prob_nonneg _), div_le_one_of_le₀ (hprob_le v)
      (D.prob_nonneg _)⟩
  have hqη (v : β) : q v ≤ η := by
    rcases (D.prob_nonneg fun a => view a = v).eq_or_lt with h0 | hpos
    · simp only [q, pv, ← h0, div_zero, hη]
    · exact (div_le_iff₀ hpos).2 (rare v)
  -- The joint law of a view and its event is the law of the view times a coin.
  have hjoint (v : β) (r : Bool) :
      (D.map fun a => (view a, E a)).pmf (v, r) = pv v * (coin (q v) (hq v).1 (hq v).2).pmf r := by
    have hfib (P : α → Prop) [DecidablePred P] :
        ∑ a ∈ univ.filter P, D.pmf a = D.prob P := by
      rw [sum_filter]
      exact sum_congr rfl fun a _ => by congr
    have hsplit : pv v = D.prob (fun a => view a = v ∧ E a = true) +
        D.prob (fun a => view a = v ∧ E a = false) := by
      simp only [pv, prob]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      by_cases hv : view a = v <;> by_cases hE : E a = true <;> simp_all
    rw [map_pmf, coin_pmf]
    rcases (D.prob_nonneg fun a => view a = v).eq_or_lt with h0 | hpos
    · have hzero (r : Bool) : D.prob (fun a => view a = v ∧ E a = r) = 0 :=
        le_antisymm ((D.prob_mono fun _ ha => ha.1).trans h0.ge) (D.prob_nonneg _)
      rw [show pv v = 0 from h0.symm, zero_mul, hfib]
      exact (D.prob_congr fun a => by simp only [Prod.mk.injEq]).trans (hzero r)
    · rw [hfib (fun a => (view a, E a) = (v, r)),
        D.prob_congr (Q := fun a => view a = v ∧ E a = r) fun a => by simp only [Prod.mk.injEq]]
      have hc : pv v * q v = D.prob (fun a => view a = v ∧ E a = true) := by
        simp only [q]
        exact mul_div_cancel₀ _ hpos.ne'
      cases r
      · simp only [Bool.false_eq_true, ite_false, mul_sub, mul_one, hc]
        linarith [hsplit]
      · simp only [ite_true, hc]
  rw [expect_pi_comp (fun _ => D) (fun a => (view a, E a))
    (fun w => φ (fun i => (w i).1) fun i => (w i).2)]
  -- Split a sample of pairs into its views and its set.
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => β) (fun _ => Bool)
  have hsum : (pi fun _ : ι => D.map fun a => (view a, E a)).expect
        (fun w => φ (fun i => (w i).1) fun i => (w i).2) =
      ∑ v : ι → β, (∏ i, pv (v i)) *
        (pi fun i => coin (q (v i)) (hq (v i)).1 (hq (v i)).2).expect (φ v) := by
    simp only [expect, pi_pmf, hjoint, mul_sum]
    rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
    refine sum_congr rfl fun w _ => ?_
    simp only [e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, prod_mul_distrib,
      mul_assoc]
  rw [hsum]
  have hweights : ∑ v : ι → β, ∏ i, pv (v i) = 1 := by
    rw [← Fintype.prod_sum (fun _ b => pv b)]
    refine prod_eq_one fun _ _ => ?_
    have := (D.map view).sum_eq_one
    simp only [map_pmf, sum_filter] at this
    convert this using 2 with b
    simp only [pv, prob]
  calc ∑ v : ι → β, (∏ i, pv (v i)) *
        (pi fun i => coin (q (v i)) (hq (v i)).1 (hq (v i)).2).expect (φ v)
      ≤ ∑ v : ι → β, (∏ i, pv (v i)) * c := sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (h v (fun i => q (v i)) (fun i => hq (v i)) fun i => hqη (v i))
          (prod_nonneg fun _ _ => D.prob_nonneg _)
    _ = c := by rw [← sum_mul, hweights, one_mul]

end Pi

end Cslib.Probability.FinDist
