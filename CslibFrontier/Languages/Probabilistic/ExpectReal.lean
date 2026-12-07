/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Languages.Probabilistic.Vector

/-!
# Real expectation on closed probabilistic programs

Finite branching ensures finite support even for programs with infinite output types.
Signed scores therefore admit linear expectation, the tower law and factorization on
independent coordinates without summability hypotheses on the score.
-/

public section

namespace Cslib.ProbComp
open scoped ENNReal BigOperators

/-- A closed probabilistic computation has finitely many possible outputs. -/
theorem finite_support {α : Type} (p : ProbComp α) : p.support.Finite := by
  induction p using OracleComp.induction with
  | pure a => simp [OracleComp.support]
  | query_bind k cont ih =>
    rw [OracleComp.support, OracleComp.supportWith_freeMBind, OracleComp.supportWith_query]
    simpa only [Set.biUnion_univ] using Set.finite_iUnion ih

/-- The expected positive score minus the expected negative score. Both expectations are
finite because a closed program has finite support. -/
noncomputable def expectReal {α : Type} (p : ProbComp α) (f : α → ℝ) : ℝ :=
  (p.expect fun a => ENNReal.ofReal (f a)).toReal -
    (p.expect fun a => ENNReal.ofReal (-f a)).toReal

private theorem expect_eq_finset_sum {α : Type} (p : ProbComp α) (s : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ s) (g : α → ℝ≥0∞) :
    p.expect g = ∑ a ∈ s, p.eval a * g a := by
  unfold expect
  refine tsum_eq_sum fun a ha => ?_
  have hzero : p.eval a = 0 := by
    refine not_not.mp fun h => ?_
    have hb : a ∈ p.eval.support := (PMF.mem_support_iff _ _).mpr h
    exact ha (hs a (support_eval p ▸ hb))
  exact mul_eq_zero_of_left hzero _

private theorem ofReal_sub_ofReal_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  by_cases h : 0 ≤ r
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h),
      ENNReal.toReal_ofReal (neg_nonneg.mpr (le_of_not_ge h))]
    simp

/-- A finite cover of the support suffices to compute real expectation. -/
theorem expectReal_eq_finset_sum {α : Type} (p : ProbComp α) (s : Finset α)
    (hs : ∀ a ∈ p.support, a ∈ s) (f : α → ℝ) :
    p.expectReal f = ∑ a ∈ s, (p.eval a).toReal * f a := by
  unfold expectReal
  rw [expect_eq_finset_sum p s hs, expect_eq_finset_sum p s hs]
  simp only [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ a)
    ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ← Finset.sum_sub_distrib, ← mul_sub,
    ofReal_sub_ofReal_neg]

/-- Real expectation is the mass-weighted sum of the signed scores. -/
theorem expectReal_eq_tsum {α : Type} (p : ProbComp α) (f : α → ℝ) :
    p.expectReal f = ∑' a, (p.eval a).toReal * f a := by
  classical
  let s := (finite_support p).toFinset
  rw [expectReal_eq_finset_sum p s (fun a ha => by simpa [s] using ha)]
  exact (tsum_eq_sum fun a ha => by
    have hz : p.eval a = 0 := by
      have hs : ∀ a ∈ p.support, a ∈ s := fun a ha => by simpa [s] using ha
      refine not_not.mp fun h => ha (hs a ?_)
      rw [← support_eval]
      exact (PMF.mem_support_iff _ _).mpr h
    simp [hz]).symm

/-- Pointwise comparison of scores on the support bounds their expectations. -/
theorem expectReal_mono_on_support {α : Type} {p : ProbComp α} {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) : p.expectReal f ≤ p.expectReal g := by
  classical
  let s := (finite_support p).toFinset
  have hs : ∀ a ∈ p.support, a ∈ s := fun a ha => by simpa [s] using ha
  rw [expectReal_eq_finset_sum p s hs, expectReal_eq_finset_sum p s hs]
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (h a (by simpa [s] using ha)) ENNReal.toReal_nonneg

/-- Real expectation depends on the scores at possible outputs. -/
theorem expectReal_congr_on_support {α : Type} {p : ProbComp α} {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) : p.expectReal f = p.expectReal g :=
  le_antisymm (expectReal_mono_on_support fun a ha => (h a ha).le)
    (expectReal_mono_on_support fun a ha => (h a ha).ge)

/-- Real expectation distributes over pointwise subtraction. -/
theorem expectReal_sub {α : Type} (p : ProbComp α) (f g : α → ℝ) :
    p.expectReal (fun a => f a - g a) = p.expectReal f - p.expectReal g := by
  classical
  let s := (finite_support p).toFinset
  have hs : ∀ a ∈ p.support, a ∈ s := fun a ha => by simpa [s] using ha
  simp only [expectReal_eq_finset_sum p s hs, mul_sub, Finset.sum_sub_distrib]

/-- A real scalar can be moved outside the expectation. -/
theorem expectReal_mul_left {α : Type} (p : ProbComp α) (c : ℝ) (f : α → ℝ) :
    p.expectReal (fun a => c * f a) = c * p.expectReal f := by
  classical
  let s := (finite_support p).toFinset
  have hs : ∀ a ∈ p.support, a ∈ s := fun a ha => by simpa [s] using ha
  simp only [expectReal_eq_finset_sum p s hs, mul_left_comm _ c, Finset.mul_sum]

private theorem expect_ofReal_ne_top {α : Type} (p : ProbComp α) (f : α → ℝ) :
    p.expect (fun a => ENNReal.ofReal (f a)) ≠ ⊤ := by
  classical
  let s := (finite_support p).toFinset
  rw [expect_eq_finset_sum p s (fun a ha => by simpa [s] using ha)]
  exact ENNReal.sum_ne_top.mpr (fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ a) ENNReal.ofReal_ne_top)

/-- For a score finite on the support, the real and nonnegative expectations agree. -/
theorem expectReal_toReal {α : Type} (p : ProbComp α) (g : α → ℝ≥0∞)
    (h : ∀ a ∈ p.support, g a ≠ ⊤) :
    p.expectReal (fun a => (g a).toReal) = (p.expect g).toReal := by
  unfold expectReal
  have hh : p.expect (fun a => ENNReal.ofReal (g a).toReal) = p.expect g :=
    expect_congr_on_support fun a ha => ENNReal.ofReal_toReal (h a ha)
  simp only [hh, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg),
    expect_zero, ENNReal.toReal_zero, sub_zero]

/-- Average the conditional real expectations to evaluate a probabilistic bind. -/
theorem expectReal_bind {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (f : β → ℝ) :
    (p >>= k).expectReal f = p.expectReal (fun a => (k a).expectReal f) := by
  conv_lhs => unfold expectReal
  rw [expect_bind, expect_bind]
  conv_rhs => enter [2, a]; unfold expectReal
  rw [expectReal_sub, expectReal_toReal _ _ (fun a _ => expect_ofReal_ne_top (k a) f),
    expectReal_toReal _ _ (fun a _ => expect_ofReal_ne_top (k a) (fun b => -f b))]

/-- A deterministic postprocessing map composes into the score function. -/
theorem expectReal_map {α β : Type} (p : ProbComp α) (f : α → β) (g : β → ℝ) :
    (f <$> p).expectReal g = p.expectReal (fun a => g (f a)) := by
  simp only [expectReal, expect_map]

/-- The expectation of a point mass is its score. -/
theorem expectReal_pure {α : Type} (a : α) (f : α → ℝ) :
    (pure a : ProbComp α).expectReal f = f a := by
  simp only [expectReal, expect_pure, ofReal_sub_ofReal_neg]

/-- Constant scores have the same expectation under every output law. -/
theorem expectReal_const {α : Type} (p : ProbComp α) (c : ℝ) :
    p.expectReal (fun _ => c) = c := by
  simp only [expectReal, expect_const, ofReal_sub_ofReal_neg]

/-- A product of coordinate scores on independent draws has the product expectation. -/
theorem expectReal_pi_prod :
    ∀ {k : ℕ} {α : Fin k → Type} (programs : ∀ i, ProbComp (α i)) (score : ∀ i, α i → ℝ),
      expectReal (OracleComp.pi programs) (fun values => ∏ i, score i (values i)) =
        ∏ i, (programs i).expectReal (score i)
  | 0, _, _, _ => by simp [expectReal_pure]
  | k + 1, α, programs, score => by
    simp only [OracleComp.pi_succ, expectReal_bind, expectReal_map, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, expectReal_mul_left,
      expectReal_pi_prod (fun j => programs j.succ) (fun j => score j.succ)]
    conv_lhs => arg 2; ext a; rw [mul_comm]
    rw [expectReal_mul_left, mul_comm]

/-- Equality of output laws preserves real expectation. -/
theorem expectReal_eval_congr {α : Type} {p q : ProbComp α} (h : p.eval = q.eval)
    (f : α → ℝ) : p.expectReal f = q.expectReal f := by
  simp only [expectReal, expect, h]

/-- Real expectation distributes over pointwise addition. -/
theorem expectReal_add {α : Type} (p : ProbComp α) (f g : α → ℝ) :
    p.expectReal (fun a => f a + g a) = p.expectReal f + p.expectReal g := by
  classical
  let s := (finite_support p).toFinset
  have hs : ∀ a ∈ p.support, a ∈ s := fun a ha => by simpa [s] using ha
  simp only [expectReal_eq_finset_sum p s hs, mul_add, Finset.sum_add_distrib]

/-- Real expectation commutes with finite sums. -/
theorem expectReal_sum {α ι : Type} (p : ProbComp α) (s : Finset ι) (f : ι → α → ℝ) :
    p.expectReal (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, p.expectReal (f i) := by
  classical
  let t := (finite_support p).toFinset
  have ht : ∀ a ∈ p.support, a ∈ t := fun a ha => by simpa [t] using ha
  simp only [expectReal_eq_finset_sum p t ht, Finset.mul_sum]
  exact Finset.sum_comm

/-- Nonnegative scores on the support have the same real and nonnegative expectations. -/
theorem ofReal_expectReal {α : Type} (p : ProbComp α) (f : α → ℝ)
    (hf : ∀ a ∈ p.support, 0 ≤ f a) :
    ENNReal.ofReal (p.expectReal f) = p.expect (fun a => ENNReal.ofReal (f a)) := by
  have hzero : p.expect (fun a => ENNReal.ofReal (-f a)) = 0 :=
    (expect_congr_on_support fun a ha => ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hf a ha))).trans
      (expect_zero p)
  simp only [expectReal, hzero, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (expect_ofReal_ne_top p f)]

/-- A product over selected coordinates depends only on the draws at those coordinates. -/
theorem expectReal_pi_prod_on {k : ℕ} {α : Fin k → Type}
    (programs : ∀ i, ProbComp (α i)) (score : ∀ i, α i → ℝ) (selected : Finset (Fin k)) :
    expectReal (OracleComp.pi programs) (fun values => ∏ i ∈ selected, score i (values i)) =
      ∏ i ∈ selected, (programs i).expectReal (score i) := by
  let scores (i : Fin k) (v : α i) := if i ∈ selected then score i v else 1
  have hprod (v : ∀ i, α i) : (∏ i, scores i (v i)) = ∏ i ∈ selected, score i (v i) := by
    simp [scores]
  have hcoord (i : Fin k) :
      (programs i).expectReal (scores i) =
        if i ∈ selected then (programs i).expectReal (score i) else 1 := by
    by_cases hi : i ∈ selected <;> simp [scores, hi, expectReal_const]
  calc
    _ = expectReal (OracleComp.pi programs) (fun v => ∏ i, scores i (v i)) := by
      simp only [hprod]
    _ = ∏ i, (programs i).expectReal (scores i) := expectReal_pi_prod programs scores
    _ = _ := by
      simp [hcoord]

/-- Two distinct coordinates have the product expectation for a product of their scores. -/
theorem expectReal_pi_pair_mul {n : ℕ} {α : Type} (programs : Fin n → ProbComp α)
    (i j : Fin n) (hij : i ≠ j) (f g : α → ℝ) :
    expectReal (OracleComp.pi programs) (fun v => f (v i) * g (v j)) =
      (programs i).expectReal f * (programs j).expectReal g := by
  let scores (k : Fin n) (a : α) := if k = i then f a else if k = j then g a else 1
  have hi : (Finset.univ.filter fun k : Fin n => k = i) = {i} := by
    ext k
    simp
  have hprod (v : Fin n → α) : (∏ k, scores k (v k)) = f (v i) * g (v j) := by
    simp [scores, Finset.prod_ite, hi, Ne.symm hij]
  have hcoord (k : Fin n) :
      (programs k).expectReal (scores k) =
        if k = i then (programs k).expectReal f else
          if k = j then (programs k).expectReal g else 1 := by
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [scores, hi, hj, Ne.symm hij, expectReal_const]
  calc
    _ = expectReal (OracleComp.pi programs) (fun v => ∏ k, scores k (v k)) := by
      simp only [hprod]
    _ = ∏ k, (programs k).expectReal (scores k) := expectReal_pi_prod programs scores
    _ = _ := by
      simp [hcoord, Finset.prod_ite, hi, Ne.symm hij]

/-- A score depending on one coordinate of independent draws has its coordinate expectation. -/
theorem expectReal_pi_coord {n : ℕ} {α : Type} (programs : Fin n → ProbComp α) (i : Fin n)
    (score : α → ℝ) :
    expectReal (OracleComp.pi programs) (fun v => score (v i)) = (programs i).expectReal score := by
  rw [← expectReal_map]
  apply expectReal_eval_congr
  rw [eval_map, eval_pi_eq_piFin, Probability.PMF.piFin_map_eval]

/-- Scores of two matrix coordinates have the product expectation whenever they belong to
different cells, or the two scores factor in the law of the cell they share. -/
theorem expectReal_pi_pi_pair_mul {n m : ℕ} {α : Type}
    (programs : Fin n → Fin m → ProbComp α) (r s : Fin n) (i j : Fin m) (f g : α → ℝ)
    (hsame : r = s → i = j → (programs r i).expectReal (fun a => f a * g a) =
      (programs r i).expectReal f * (programs s j).expectReal g) :
    expectReal (OracleComp.pi fun k => OracleComp.pi (programs k))
        (fun v => f (v r i) * g (v s j)) =
      (programs r i).expectReal f * (programs s j).expectReal g := by
  by_cases h : r = s
  · subst s
    rw [expectReal_pi_coord (fun k => OracleComp.pi (programs k)) r
      (fun row => f (row i) * g (row j))]
    by_cases h' : i = j
    · subst j
      rw [expectReal_pi_coord (programs r) i (fun a => f a * g a)]
      exact hsame rfl rfl
    · exact expectReal_pi_pair_mul (programs r) i j h' f g
  · simpa only [expectReal_pi_coord] using
      expectReal_pi_pair_mul (fun k => OracleComp.pi (programs k)) r s h
        (fun v => f (v i)) (fun v => g (v j))

end Cslib.ProbComp
