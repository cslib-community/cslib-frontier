/-
Copyright (c) 2026 Samuel Schlesinger, Matthew Doty, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Matthew Doty, Johannes Bausch
-/

module
-- upstream: candidate

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
public import CslibFrontier.Probability.PMF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete distributions and the standard simplex

`ofStdSimplex` takes a finitely supported simplex point to a probability mass function. On a
finite type, `toStdSimplex` recovers the real weights of any PMF, `ofRealWeights` accepts a
normalized real weight vector directly, and `projectToPMF` projects an arbitrary real-valued
quasi-distribution onto the probability simplex with statistical-distance guarantees
`dist_projectToPMF_le` and `dist_projectToPMF_le_half_of_sum_eq_one`.
-/

public section

namespace Cslib.Probability.PMF

open Convexity
open scoped Cslib.Probability.PMF

/-- The finitely supported distribution whose probabilities are the weights of a point of the
standard simplex on an arbitrary type `I`. -/
@[expose] noncomputable def ofStdSimplex {I : Type*} (p : StdSimplex ℝ I) : PMF I :=
  PMF.ofFinset (fun i => ENNReal.ofReal (p.weights i)) p.weights.support
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => p.weights_nonneg i]
      exact (congrArg ENNReal.ofReal p.total).trans ENNReal.ofReal_one)
    (fun i hi => by rw [Finsupp.notMem_support_iff.mp hi, ENNReal.ofReal_zero])

@[simp] theorem ofStdSimplex_apply {I : Type*} (p : StdSimplex ℝ I) (i : I) :
    ofStdSimplex p i = ENNReal.ofReal (p.weights i) :=
  rfl

/-- The probability of `i` under `ofStdSimplex p` is the weight of `i` in `p`. -/
theorem toReal_ofStdSimplex {I : Type*} (p : StdSimplex ℝ I) (i : I) :
    (ofStdSimplex p i).toReal = p.weights i :=
  ENNReal.toReal_ofReal (p.weights_nonneg i)

/-- Every distribution obtained from `StdSimplex` has finite support. -/
theorem finite_support_ofStdSimplex {I : Type*} (p : StdSimplex ℝ I) :
    (ofStdSimplex p).support.Finite :=
  p.weights.support.finite_toSet.subset fun i hi => by
    contrapose hi
    rw [PMF.mem_support_iff, not_not, ofStdSimplex_apply,
      Finsupp.notMem_support_iff.mp hi, ENNReal.ofReal_zero]

variable {I : Type*} [Fintype I]

/-- The point of the standard simplex whose weights are the probabilities of a distribution on a
finite type. -/
@[expose] noncomputable def toStdSimplex (μ : PMF I) : StdSimplex ℝ I :=
  .ofFintype (fun i => (μ i).toReal) (fun _ => ENNReal.toReal_nonneg) (sum_toReal μ)

/-- The weight of `i` in `toStdSimplex μ` is the probability of `i`, as a real number. -/
@[simp] theorem weights_toStdSimplex (μ : PMF I) (i : I) :
    (toStdSimplex μ).weights i = (μ i).toReal :=
  rfl

/-- Passing from a distribution to the simplex and back returns the distribution. -/
@[simp] theorem ofStdSimplex_toStdSimplex (μ : PMF I) : ofStdSimplex (toStdSimplex μ) = μ :=
  PMF.ext fun i => by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top μ i), ← weights_toStdSimplex]
    rfl

/-- The law of a nonnegative real weight vector of total mass one on a finite type. -/
noncomputable def ofRealWeights {w : I → ℝ} (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) : PMF I :=
  ofStdSimplex (.ofFintype w h.1 h.2)

theorem ofRealWeights_apply {w : I → ℝ} (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (i : I) :
    ofRealWeights h i = ENNReal.ofReal (w i) := by
  rw [ofRealWeights, ofStdSimplex_apply, StdSimplex.weights_ofFintype]

@[simp] theorem ofRealWeights_toReal {w : I → ℝ} (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (i : I) :
    (ofRealWeights h i).toReal = w i := by
  rw [ofRealWeights_apply, ENNReal.toReal_ofReal (h.1 i)]

theorem mem_support_ofRealWeights_iff {w : I → ℝ}
    (h : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) (i : I) : i ∈ (ofRealWeights h).support ↔ 0 < w i := by
  rw [← PMF.apply_pos_iff, ofRealWeights_apply, ENNReal.ofReal_pos]

/-! ### Simplex projection of real quasi-distributions -/

/-- Simplex projection of a real-valued quasi-distribution `q : I → ℝ` onto a genuine `PMF I`:
clamps negative entries to `0` and normalizes by `Z = ∑ y, max (q y) 0` when `Z > 0`, falling back
to the uniform distribution when `Z = 0`. -/
noncomputable def projectToPMF [Nonempty I] (q : I → ℝ) : PMF I :=
  if hZ : 0 < ∑ y : I, max (q y) 0 then
    ofRealWeights (w := fun x => max (q x) 0 / ∑ y : I, max (q y) 0)
      ⟨fun _ => div_nonneg (le_max_right _ _) hZ.le,
        by rw [← Finset.sum_div, div_self hZ.ne']⟩
  else
    ofRealWeights (w := fun _ => (Fintype.card I : ℝ)⁻¹)
      ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),
        by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩

private theorem projectToPMF_apply_toReal_of_pos [Nonempty I] (q : I → ℝ)
    (hZ : 0 < ∑ y : I, max (q y) 0) (x : I) :
    (projectToPMF q x).toReal = max (q x) 0 / ∑ y : I, max (q y) 0 := by
  unfold projectToPMF
  rw [dite_eq_left hZ, ofRealWeights_toReal]

private theorem abs_sub_max_zero_add_neg_part {a b : ℝ} (ha : 0 ≤ a) :
    |a - max b 0| + max (-b) 0 = |a - b| := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb, max_eq_right (by linarith : -b ≤ 0), add_zero]
  · push Not at hb
    rw [max_eq_right hb.le, max_eq_left (by linarith : 0 ≤ -b), sub_zero,
      abs_of_nonneg ha, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring

private theorem abs_sub_max_zero_le {a b : ℝ} (ha : 0 ≤ a) :
    |a - max b 0| ≤ |a - b| := by
  have h := abs_sub_max_zero_add_neg_part (b := b) ha
  have hneg : 0 ≤ max (-b) 0 := le_max_right _ _
  linarith

private theorem sum_abs_sub_normalized_pos (p : PMF I) (q : I → ℝ)
    (hZ : 0 < ∑ y : I, max (q y) 0) :
    ∑ x : I, |(p x).toReal - max (q x) 0 / ∑ y : I, max (q y) 0| ≤
      (∑ x : I, |(p x).toReal - max (q x) 0|) + |(∑ y : I, max (q y) 0) - 1| := by
  set Z := ∑ y : I, max (q y) 0
  calc ∑ x : I, |(p x).toReal - max (q x) 0 / Z|
      ≤ ∑ x : I, (|(p x).toReal - max (q x) 0| + |max (q x) 0 - max (q x) 0 / Z|) := by
        refine Finset.sum_le_sum fun x _ => abs_sub_le _ (max (q x) 0) _
    _ = (∑ x : I, |(p x).toReal - max (q x) 0|) +
          ∑ x : I, |max (q x) 0 - max (q x) 0 / Z| := Finset.sum_add_distrib
    _ = (∑ x : I, |(p x).toReal - max (q x) 0|) + |Z - 1| := by
        congr 1
        have hterm : ∀ x : I,
            |max (q x) 0 - max (q x) 0 / Z| = (max (q x) 0 / Z) * |Z - 1| := by
          intro x
          have heq : max (q x) 0 - max (q x) 0 / Z = (max (q x) 0 / Z) * (Z - 1) := by
            field_simp [hZ.ne']
          rw [heq, abs_mul, abs_of_nonneg (div_nonneg (le_max_right _ _) hZ.le)]
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← Finset.sum_div, div_self hZ.ne', one_mul]

/-- **General simplex-projection `ℓ₁` bound**: projecting any real-valued quasi-distribution `q`
onto `projectToPMF q` has statistical distance at most the full `ℓ₁` error `∑_x |p(x) - q(x)|`. -/
theorem dist_projectToPMF_le [Nonempty I] (p : PMF I) (q : I → ℝ) :
    dist p (projectToPMF q) ≤ ∑ x : I, |(p x).toReal - q x| := by
  by_cases hZ : 0 < ∑ y : I, max (q y) 0
  · rw [dist_eq]
    simp_rw [projectToPMF_apply_toReal_of_pos q hZ]
    have h1 := sum_abs_sub_normalized_pos p q hZ
    have h2 : ∑ x : I, |(p x).toReal - max (q x) 0| ≤ ∑ x : I, |(p x).toReal - q x| :=
      Finset.sum_le_sum fun x _ => abs_sub_max_zero_le ENNReal.toReal_nonneg
    have h3 : |(∑ y : I, max (q y) 0) - 1| ≤ ∑ x : I, |(p x).toReal - max (q x) 0| := by
      have hsub : (∑ y : I, max (q y) 0) - 1 = ∑ x : I, (max (q x) 0 - (p x).toReal) := by
        rw [Finset.sum_sub_distrib, sum_toReal]
      rw [hsub]
      calc |∑ x : I, (max (q x) 0 - (p x).toReal)|
          ≤ ∑ x : I, |max (q x) 0 - (p x).toReal| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : I, |(p x).toReal - max (q x) 0| :=
            Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
    linarith
  · have hZ0 : ∑ y : I, max (q y) 0 = 0 :=
      le_antisymm (not_lt.mp hZ) (Finset.sum_nonneg fun y _ => le_max_right _ _)
    have hq_nonpos : ∀ x : I, q x ≤ 0 := by
      intro x
      have hx0 : max (q x) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => le_max_right (q y) 0).mp hZ0 x
          (Finset.mem_univ x)
      exact (le_max_left (q x) 0).trans_eq hx0
    have hge1 : 1 ≤ ∑ x : I, |(p x).toReal - q x| := by
      calc (1 : ℝ) = ∑ x : I, (p x).toReal := (sum_toReal p).symm
        _ ≤ ∑ x : I, |(p x).toReal - q x| := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hp0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
          have hq0 : q x ≤ 0 := hq_nonpos x
          rw [abs_of_nonneg (by linarith)]
          linarith
    exact (dist_le_one p (projectToPMF q)).trans hge1

/-- **Sharp simplex-projection bound for unit-sum quasi-distributions**: when `∑_x q(x) = 1`,
simplex projection incurs zero factor-of-2 loss:
`dist p (projectToPMF q) ≤ (1 / 2) * ∑_x |p(x) - q(x)|`. -/
theorem dist_projectToPMF_le_half_of_sum_eq_one [Nonempty I] (p : PMF I) (q : I → ℝ)
    (hsum : ∑ x : I, q x = 1) :
    dist p (projectToPMF q) ≤ (1 / 2 : ℝ) * ∑ x : I, |(p x).toReal - q x| := by
  have hsplit : ∀ x : I, max (q x) 0 - max (-q x) 0 = q x := by
    intro x
    by_cases hx : 0 ≤ q x
    · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
    · push Not at hx
      rw [max_eq_right hx.le, max_eq_left (by linarith), zero_sub, neg_neg]
  have hZN : (∑ x : I, max (q x) 0) - (∑ x : I, max (-q x) 0) = 1 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hsplit]
    exact hsum
  have hN_nonneg : 0 ≤ ∑ x : I, max (-q x) 0 := Finset.sum_nonneg fun x _ => le_max_right _ _
  have hZ : 0 < ∑ x : I, max (q x) 0 := by linarith
  have hZsub : |(∑ x : I, max (q x) 0) - 1| = ∑ x : I, max (-q x) 0 := by
    rw [show (∑ x : I, max (q x) 0) - 1 = ∑ x : I, max (-q x) 0 by linarith,
      abs_of_nonneg hN_nonneg]
  rw [dist_eq]
  simp_rw [projectToPMF_apply_toReal_of_pos q hZ]
  have h1 := sum_abs_sub_normalized_pos p q hZ
  rw [hZsub, ← Finset.sum_add_distrib] at h1
  have h2 : ∑ x : I, (|(p x).toReal - max (q x) 0| + max (-q x) 0) =
      ∑ x : I, |(p x).toReal - q x| :=
    Finset.sum_congr rfl fun x _ => abs_sub_max_zero_add_neg_part ENNReal.toReal_nonneg
  rw [h2] at h1
  linarith

end Cslib.Probability.PMF
