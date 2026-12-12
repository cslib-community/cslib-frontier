/-
Copyright (c) 2026 Daniel M. Borkhus and Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus, Liyang1145
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.BernoulliMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Tactic.RealLog

/-!
# Light codeword probabilities for sparse Bernoulli matrices

A sparse random binary matrix should map each nonzero vector to a word whose weight depends on
the weight of the input. The two ranges are separated at `p * wt(b) = 1 / 2`. The existing
Bernoulli matrix tail bound gives a decaying bound in either range. A binary generating function
in the small range and a union bound over all vectors in the large range bound the
probability of any nonzero input producing a light word.

This formalizes the finite probabilistic S2 claim proposed in CSLib Frontier issue #13414. It
does not assert a circuit lower bound.

## Main definitions

* `NoLightCodeword`: a weight threshold for all nonzero inputs.

## Main results

* `bernoulliMatrixDist_prob_not_noLightCodeword`: the failure probability for a sparse Bernoulli
  matrix at positive input dimension.
-/

public section

namespace Cslib.Circuits.Linear.MatroidGirthLB

open Cslib.Probability (FinDist)

private theorem exp_neg_two_mul_le_sparse {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have he : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa only [add_comm] using Real.add_one_le_exp (2 * x)
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have hn : 0 ≤ 1 - x := by linarith
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  exact hprod.trans (mul_le_mul_of_nonneg_left he hn)

/-- A single input vector is unlikely to map to a word lighter than either its weight-dependent
threshold or one eighth of the output length. -/
private theorem bernoulliMatrixDist_prob_lt_min_weight {Q n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hphalf : p ≤ 1 / 2) (b : Fin n → ZMod 2) :
    (bernoulliMatrixDist Q n p hp (by linarith)).prob
        (fun A => (hammingWeight (A.mulVec b) : ℝ) <
          min ((Q : ℝ) * (p * hammingWeight b) / 4) ((Q : ℝ) / 8)) ≤
      if p * hammingWeight b ≤ 1 / 2
      then Real.exp (-(Q : ℝ) * (p * hammingWeight b) / 16)
      else Real.exp (-(Q : ℝ) / 32) := by
  let x : ℝ := p * hammingWeight b
  let a : ℝ := min ((Q : ℝ) * x / 4) ((Q : ℝ) / 8)
  let q : ℝ := (1 - (1 - 2 * p) ^ hammingWeight b) / 2
  let D := bernoulliMatrixDist Q n p hp (by linarith : p ≤ 1)
  change D.prob (fun A => (hammingWeight (A.mulVec b) : ℝ) < a) ≤
    if x ≤ 1 / 2 then Real.exp (-(Q : ℝ) * x / 16) else Real.exp (-(Q : ℝ) / 32)
  have htail := bernoulliMatrixDist_prob_weight_le (m := Q) hp hphalf b 0 a
  simp only [add_zero] at htail
  refine (D.prob_mono (fun _ h => h.le)).trans (htail.trans ?_)
  change Real.exp (a * Real.log 2 - (Q : ℝ) * q / 2) ≤ _
  have hx : 0 ≤ x := mul_nonneg hp (Nat.cast_nonneg _)
  have ha : 0 ≤ a := le_min (by positivity) (by positivity)
  have hQ : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hlog : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlogmul := mul_le_mul_of_nonneg_left hlog ha
  have hbias : (1 - 2 * p) ^ hammingWeight b ≤ Real.exp (-2 * x) := by
    simpa only [x, mul_assoc] using one_sub_two_mul_pow_le_exp hphalf (hammingWeight b)
  split_ifs with hhalf
  · have hq : x / 2 ≤ q := by
      dsimp only [q]
      linarith [hbias.trans (exp_neg_two_mul_le_sparse hx hhalf)]
    have hQq := mul_le_mul_of_nonneg_left hq hQ
    have ha_le : a ≤ (Q : ℝ) * x / 4 := min_le_left _ _
    exact Real.exp_le_exp.mpr (by linarith)
  · have hq : 1 / 4 ≤ q := by
      dsimp only [q]
      have hmid := exp_neg_two_mul_le_sparse (x := 1 / 2) (by norm_num) le_rfl
      have hmono : Real.exp (-2 * x) ≤ Real.exp (-2 * (1 / 2)) :=
        Real.exp_le_exp.mpr (by linarith [lt_of_not_ge hhalf])
      linarith [hbias.trans (hmono.trans hmid)]
    have hQq := mul_le_mul_of_nonneg_left hq hQ
    have ha_le : a ≤ (Q : ℝ) / 8 := min_le_right _ _
    exact Real.exp_le_exp.mpr (by linarith)

open scoped BigOperators
open Finset

private theorem exp_lt_weight_small_bound {n w : ℕ} (hn : 2 ≤ n) {N : ℝ}
    (hN : 32 * Real.log n ≤ N) :
    Real.exp (-N * w / 16) ≤ ((n : ℝ)⁻¹) ^ (2 * w) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
  calc
    Real.exp (-N * w / 16) ≤ Real.exp ((↑(2 * w) : ℝ) * (-Real.log n)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    _ = ((n : ℝ)⁻¹) ^ (2 * w) := by
      rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hnpos]

private theorem sum_nonzero_inv_pow_weight_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ b ∈ (univ : Finset (Fin n → ZMod 2)).filter (· ≠ 0),
      ((n : ℝ)⁻¹) ^ (2 * hammingWeight b)) ≤ 2 / (n : ℝ) := by
  classical
  let r : ℝ := (n : ℝ)⁻¹
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hr1 : |r| ≤ 1 := by rw [abs_of_nonneg hr]; exact inv_le_one_of_one_le₀ (by linarith)
  have hf (b : Fin n → ZMod 2) : r ^ (2 * hammingWeight b) =
      ∏ i, if b i ≠ 0 then r ^ 2 else 1 := by
    rw [pow_mul, ← Finset.prod_filter, Finset.prod_const, hammingWeight_eq_card_filter]
  have htotal : (∑ b : Fin n → ZMod 2, r ^ (2 * hammingWeight b)) = (1 + r ^ 2) ^ n := by
    simp_rw [hf]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) => if a ≠ 0 then r ^ 2 else 1)]
    have hc : (∑ x : ZMod 2, if x ≠ 0 then r ^ 2 else 1) = 1 + r ^ 2 :=
      (Fin.sum_univ_two _).trans rfl
    simp only [hc, prod_const, card_univ, Fintype.card_fin]
  have hnr : (n : ℝ) * r ^ 2 = r := by dsimp only [r]; field_simp
  have hp : (1 + r ^ 2) ^ n ≤ Real.exp r := by
    calc
      (1 + r ^ 2) ^ n ≤ (Real.exp (r ^ 2)) ^ n := pow_le_pow_left₀ (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp (r ^ 2)) _
      _ = Real.exp r := by rw [← Real.exp_natCast_mul, hnr]
  rw [filter_ne', sum_erase_eq_sub (mem_univ (0 : Fin n → ZMod 2)), htotal]
  simp only [hammingWeight_eq_hammingNorm, hammingNorm_zero, mul_zero, pow_zero, div_eq_mul_inv]
  exact (sub_le_sub_right hp 1).trans ((le_abs_self _).trans (by
    simpa only [abs_of_nonneg hr] using Real.abs_exp_sub_one_le hr1))

/-- No nonzero input vector maps to a word below its weight-dependent lower threshold. -/
@[expose] def NoLightCodeword {Q n : ℕ} (A : Matrix (Fin Q) (Fin n) (ZMod 2)) (N : ℝ) : Prop :=
  ∀ b : Fin n → ZMod 2, b ≠ 0 →
    min (N * hammingWeight b / 4) ((Q : ℝ) / 8) ≤ (hammingWeight (A.mulVec b) : ℝ)

/-- For sufficiently many rows and sufficiently large expected column weight, failure of
`NoLightCodeword` has probability at most `2/n + exp(-n/2)`. -/
theorem bernoulliMatrixDist_prob_not_noLightCodeword {Q n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hphalf : p ≤ 1 / 2) (hnpos : 1 ≤ n) (hQ : 40 * n ≤ Q)
    (hN : 32 * Real.log n ≤ (Q : ℝ) * p) :
    (bernoulliMatrixDist Q n p hp (by linarith)).prob
        (fun A => ¬ NoLightCodeword A ((Q : ℝ) * p)) ≤
      2 / (n : ℝ) + Real.exp (-(n : ℝ) / 2) := by
  classical
  let D := bernoulliMatrixDist Q n p hp (by linarith : p ≤ 1)
  change D.prob (fun A => ¬ NoLightCodeword A ((Q : ℝ) * p)) ≤ _
  by_cases hn : 2 ≤ n
  · let s := (univ : Finset (Fin n → ZMod 2)).filter (· ≠ 0)
    let E := Real.exp (-(Q : ℝ) / 32)
    let P (b : Fin n → ZMod 2) (A : Matrix (Fin Q) (Fin n) (ZMod 2)) :=
      (hammingWeight (A.mulVec b) : ℝ) <
        min ((Q : ℝ) * (p * hammingWeight b) / 4) ((Q : ℝ) / 8)
    have hE : (2 : ℝ) ^ n * E ≤ Real.exp (-(n : ℝ) / 2) := calc
      _ = Real.exp ((n : ℝ) * Real.log 2 - (Q : ℝ) / 32) := by
        dsimp only [E]
        real_log
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hlog : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
        linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          (show 40 * (n : ℝ) ≤ Q by exact_mod_cast hQ)])
    rw [D.prob_congr (Q := fun A => ∃ b ∈ s, P b A) (fun _ => by
      simp only [NoLightCodeword, not_forall, not_le, exists_prop, s, mem_filter, mem_univ,
        true_and, P, mul_assoc])]
    refine (D.prob_exists_finset_le s P).trans ?_
    calc
      (∑ b ∈ s, D.prob (P b)) ≤ ∑ b ∈ s, (((n : ℝ)⁻¹) ^ (2 * hammingWeight b) + E) := by
        refine sum_le_sum fun b _ => ?_
        refine (bernoulliMatrixDist_prob_lt_min_weight (Q := Q) hp hphalf b).trans ?_
        split_ifs
        · rw [show -(Q : ℝ) * (p * hammingWeight b) = -((Q : ℝ) * p) * hammingWeight b
            by ring]
          exact (exp_lt_weight_small_bound hn hN).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        · exact le_add_of_nonneg_left (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) _)
      _ ≤ 2 / (n : ℝ) + Real.exp (-(n : ℝ) / 2) := by
        rw [sum_add_distrib]
        refine add_le_add (sum_nonzero_inv_pow_weight_le hn) ?_
        calc
          (∑ _ ∈ s, E) ≤ ∑ _ : Fin n → ZMod 2, E :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
          _ = (2 : ℝ) ^ n * E := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
            norm_cast
          _ ≤ _ := hE
  · interval_cases n
    exact (D.prob_le_one _).trans (by linarith [Real.exp_pos (-(1 : ℝ) / 2)])

/-- The explicit probability bound is less than one at these sparse parameters, so a matrix
satisfying the lower bound actually exists. -/
private example : ∃ A : Matrix (Fin 256) (Fin 3) (ZMod 2), NoLightCodeword A 64 := by
  classical
  let D := bernoulliMatrixDist 256 3 (1 / 4) (by norm_num) (by norm_num)
  have hlog : Real.log (3 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)]
  have hN : 32 * Real.log (↑(3 : ℕ)) ≤ (↑(256 : ℕ) : ℝ) * (1 / 4) := by
    push_cast
    linarith
  have hbound : D.prob (fun A => ¬ NoLightCodeword A 64) ≤
      2 / (3 : ℝ) + Real.exp (-(3 : ℝ) / 2) := by
    have h := bernoulliMatrixDist_prob_not_noLightCodeword (Q := 256) (n := 3)
      (p := 1 / 4) (by norm_num) (by norm_num) (by decide) (by decide) hN
    norm_num at h ⊢
    exact h
  have hsmall : Real.exp (-(3 : ℝ) / 2) < 1 / 3 := by
    rw [show -(3 : ℝ) / 2 = -(3 / 2) by ring, Real.exp_neg, ← one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    have h := Real.quadratic_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num)
    linarith
  simpa only [not_not] using D.exists_not_of_prob_lt_one (hbound.trans_lt (by linarith))

-- The zero matrix fails the property for the nonzero one-bit input.
private example : ¬ NoLightCodeword (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 := by
  intro h
  let b : Fin 1 → ZMod 2 := fun _ => 1
  have hb : b ≠ 0 := fun he => (by decide : (1 : ZMod 2) ≠ 0) (congrFun he 0)
  have hw : hammingWeight b = 1 := by
    rw [hammingWeight_eq_card_filter]
    decide
  have hz : hammingWeight (0 : Fin 1 → ZMod 2) = 0 := by
    rw [hammingWeight_eq_hammingNorm, hammingNorm_zero]
  have hh := h b hb
  rw [Matrix.zero_mulVec, hw, hz] at hh
  norm_num at hh

end Cslib.Circuits.Linear.MatroidGirthLB
