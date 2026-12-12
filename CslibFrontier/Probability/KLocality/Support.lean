/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal support in a marginal fiber

A maximum-entropy law assigns positive mass to every point that occurs in any
competitor. A new atom of mass proportional to the mixing weight `t` gives an
entropy gain of order `-t log t`, whereas the loss on the old support is at most
linear in `t`. We choose a concrete weight that makes the gain strictly larger.

## Main results

* `Cslib.Probability.PMF.exists_entropy_gt_of_new_atom` gives the entropy gain.
* `Cslib.BitString.IsKLocal.support_subset` rules out new atoms for all laws
  matching the prescribed marginals.

This is the maximal-support step of the face characterization in
[Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.Probability.PMF

variable {α : Type*}

/-- Real, nonnegative masses with sum one define a probability law with those masses. -/
theorem exists_of_toReal [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∃ p : PMF α, ∀ a, (p a).toReal = w a := by
  have h : ∑ a, ENNReal.ofReal (w a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hw a, hs, ENNReal.ofReal_one]
  exact ⟨PMF.ofFintype _ h, fun a => ENNReal.toReal_ofReal (hw a)⟩

private theorem negMulLog_mix_ge {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * Real.negMulLog x ≤ Real.negMulLog ((1 - t) * x + t * y) := by
  have h := Real.concaveOn_negMulLog.2 (show x ∈ Set.Ici (0 : ℝ) from hx)
    (show y ∈ Set.Ici (0 : ℝ) from hy) (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  exact (le_add_of_nonneg_right (mul_nonneg ht (Real.negMulLog_nonneg hy hy'))).trans h

/-- If `q` has even one atom missing from `p`, some strict mixture improves entropy over `p`. -/
theorem exists_entropy_gt_of_new_atom [Finite α] {p q : PMF α} {a : α}
    (ha : a ∉ p.support)
    (hb : a ∈ q.support) :
    ∃ (t : ℝ) (r : PMF α), 0 < t ∧ t < 1 ∧
      (∀ x, (r x).toReal = (1 - t) * (p x).toReal + t * (q x).toReal) ∧
      entropy p < entropy r := by
  classical
  let := Fintype.ofFinite α
  let T := ∑ x, Real.negMulLog (p x).toReal
  have hT : 0 ≤ T := Finset.sum_nonneg fun x _ =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_apply_le_one p x)
  have hq := ENNReal.toReal_pos hb (q.apply_ne_top a)
  let t := Real.exp (-((T + 1) / (q a).toReal))
  have ht : 0 < t := Real.exp_pos _
  have ht' : t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (by positivity) hq))
  obtain ⟨r, hr⟩ := exists_of_toReal (fun x => (1 - t) * (p x).toReal + t * (q x).toReal)
    (fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) ENNReal.toReal_nonneg)
      (mul_nonneg ht.le ENNReal.toReal_nonneg)) (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_toReal, sum_toReal,
          mul_one, mul_one, sub_add_cancel])
  refine ⟨t, r, ht, ht', hr, ?_⟩
  have gain : (q a).toReal * Real.negMulLog t = t * (T + 1) := by
    rw [Real.negMulLog, show Real.log t = -((T + 1) / (q a).toReal) from Real.log_exp _]
    rw [neg_mul_neg, mul_left_comm, mul_div_cancel₀ _ hq.ne']
  have lower (x : α) : (1 - t) * Real.negMulLog (p x).toReal +
      (if x = a then t * (T + 1) else 0) ≤ Real.negMulLog (r x).toReal := by
    rw [hr]
    by_cases he : x = a
    · subst x
      simp only [ite_true, (p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero,
        Real.negMulLog_zero, mul_zero, zero_add, Real.negMulLog_mul, gain]
      exact le_add_of_nonneg_right
        (mul_nonneg ht.le (Real.negMulLog_nonneg ENNReal.toReal_nonneg (toReal_apply_le_one q a)))
    rw [ite_eq_right he, add_zero]
    exact negMulLog_mix_ge ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (toReal_apply_le_one q x) ht.le ht'.le
  rw [entropy_eq_sum, entropy_eq_sum]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun x _ => lower x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change T < (1 - t) * T + t * (T + 1)
  linarith

end Cslib.Probability.PMF

namespace Cslib.BitString

open Cslib.Probability.PMF

/-- Every law with the same prescribed marginals is supported on the entropy maximizer. -/
theorem IsKLocal.support_subset {ι : Type*} [Finite ι] {k : ℕ} {p q : PMF (ι → Bool)}
    (hp : IsKLocal k p) (h : SameMarginals k p q) : q.support ⊆ p.support := by
  classical
  let := Fintype.ofFinite ι
  intro a ha
  by_contra hn
  obtain ⟨t, r, _, _, hr, hlt⟩ := exists_entropy_gt_of_new_atom hn ha
  refine hlt.not_ge (hp r fun s hs => ?_)
  ext u
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hm := congrArg (fun μ : PMF (s → Bool) => (μ u).toReal) (h s hs)
  simp only [map_apply_toReal, ← Finset.sum_filter] at hm ⊢
  simp only [hr, Finset.sum_add_distrib, ← Finset.mul_sum, ← hm]
  ring

end Cslib.BitString
