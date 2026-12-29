/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Configurations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Basic

/-!
# A lower bound on simplicity

A uniform matching of the stubs is simple with probability at least 0.126 for
`N ≥ 2000` [HeckettCostaWaldchen2026, Appendix A.5, display (6), p. 36].
Bonferroni's inequality through order nine reduces this to ten binomial moments.
We use the lower bounds at even orders and the upper bounds at odd orders.

## Main results

* `simple_probability_ge`
* `card_stubGraph_mem`

## References

* [HeckettCostaWaldchen2026, A.5, (6), pp. 35 to 36]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private theorem truncation (d : ℕ) :
    ∑ k ∈ range 10, (-1 : ℚ)^k * (d.choose k : ℚ) ≤ if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp [show 10 = 9 + 1 from rfl, sum_range_succ']
  | succ d =>
    have h := congrArg (Int.cast (R := ℚ))
      (Int.alternating_sum_range_choose_eq_choose (n := d) (m := 9))
    push_cast at h
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    apply le_of_eq_of_le h
    norm_num

open Classical in
private theorem simple_lower (N : ℕ) :
    ∑ k ∈ range 10, (-1 : ℚ)^k * doubledMoment N k ≤
      (#{σ : Equiv.Perm (Fin N × Fin 3) | CubicBipartite (stubGraph σ)} : ℚ) /
        (3 * N).factorial := by
  simp only [doubledMoment, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sum]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (sum_le_sum fun σ _ => truncation (doubledPairs σ)).trans_eq ?_
  simp only [sum_boole, cubicBipartite_stubGraph_iff]

private def signedBound (k : ℕ) : ℚ :=
  let c := (2 : ℚ)^k / k.factorial
  if Even k then
    c * (1 - k * ((k : ℚ) - 1) / 2000) * (1 - 2 * (k : ℚ) / (18000 - 6 * k))
  else -(c * (1 + 1 / 5999))

private theorem signedBound_le (hn : 2000 ≤ N) (k : ℕ) (hk : k < 10) :
    signedBound k ≤ (-1 : ℚ)^k * doubledMoment N k := by
  obtain ⟨lo, hi⟩ := doubledMoment_bounds (N := N) (k := k) (by omega) (by omega)
  have hN : (2000 : ℚ) ≤ N := by exact_mod_cast hn
  have hK : (k : ℚ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
  unfold signedBound
  dsimp only
  split_ifs with he
  · rw [he.neg_one_pow, one_mul]
    apply le_trans _ lo
    have hp : 0 ≤ (k : ℚ) * (k - 1 : ℚ) := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
    have h1 : 0 ≤ 1 - k * ((k : ℚ) - 1) / 2000 := by nlinarith
    have h2 : 0 ≤ 1 - 2 * (k : ℚ) / (18000 - 6 * k) := by
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℚ) < 18000 - 6 * k)).mpr
        (by linarith))
    have h3 : 0 ≤ 1 - k * ((k : ℚ) - 1) / N :=
      h1.trans (sub_le_sub_left (div_le_div_of_nonneg_left hp (by norm_num) hN) _)
    have h4 := mul_nonneg (show 0 ≤ (2 : ℚ)^k / k.factorial by positivity) h3
    gcongr <;> linarith
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul, neg_le_neg_iff]
    refine (hi (Nat.pos_of_ne_zero fun h => he (by simp [h]))).trans ?_
    gcongr
    linarith

open Classical in
/-- At least 12.6 percent of the matchings give simple cubic graphs for every `N ≥ 2000`
[HeckettCostaWaldchen2026, Appendix A.5, display (6), p. 36]. -/
theorem simple_probability_ge (hn : 2000 ≤ N) :
    63 / 500 ≤
      (#{σ : Equiv.Perm (Fin N × Fin 3) | CubicBipartite (stubGraph σ)} : ℚ) /
        (3 * N).factorial := by
  have h : (63 : ℚ) / 500 ≤ ∑ k ∈ range 10, signedBound k := by
    norm_num [sum_range_succ, signedBound, Nat.factorial, Nat.even_iff]
  exact h.trans ((sum_le_sum fun k hk => signedBound_le hn k (mem_range.mp hk)).trans
    (simple_lower N))

open Classical in
/-- Counting matchings over a family of simple cubic graphs multiplies its size by
the same factor for every family. -/
theorem card_stubGraph_mem (S : Finset (Fin N → Fin N → Prop))
    (h : ∀ G ∈ S, CubicBipartite G) :
    #{σ : Equiv.Perm (Fin N × Fin 3) | stubGraph σ ∈ S} = #S * 6 ^ (2 * N) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_const_nat fun G hG => card_stubGraph_eq (h G hG)

end

end Cslib.GameTheory.Debate.SAT
