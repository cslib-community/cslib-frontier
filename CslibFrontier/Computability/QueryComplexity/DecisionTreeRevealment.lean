/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Revealment Inequalities for Decision Trees

Revealment measures how likely a deterministic or randomized decision tree is to query each
coordinate of a uniformly random Boolean input (`DecisionTree.revealment`,
`RandomizedDecisionTree.revealment`, and their coordinate maxima `DecisionTree.maxRevealment`,
`RandomizedDecisionTree.maxRevealment`). Coupling independent uniform inputs `x, y : ι → Bool`
along `t.queries x` via `Finset.piecewise` yields three fundamental revealment inequalities on the
uniform Boolean hypercube:

* **Schramm–Steif level-`k` Fourier weight inequality**
  [Schramm and Steif, Theorem 1.8][SchrammSteif2010] (`decisionTree_schramm_steif`,
  `randomizedDecisionTree_schramm_steif`): for any exact deterministic decision tree or finite
  zero-error mixture (`μ.Computes 0 f`) computing `f : (ι → Bool) → ℝ` and any `k ≥ 1`,
  `levelWeight k f ≤ δ * k * 𝔼 x, f x ^ 2` (eq. (1.3) in Section 1, proved in Section 2.2 of
  `arXiv:math/0504586v2`).
* **O'Donnell–Saks–Schramm–Servedio (OSSS) inequality (uniform cube)**
  [O'Donnell, Saks, Schramm, and Servedio, Theorem 1.1][ODonnellSaksSchrammServedio2005],
  [O'Donnell, Section 8.6][ODonnell2014] (`decisionTree_osss`, `randomizedDecisionTree_osss`): for
  any exact deterministic decision tree or finite zero-error mixture computing
  `f : (ι → Bool) → Bool`, `Var(signVal ∘ f) ≤ ∑ i, δ_i * influence i (signVal ∘ f)`. This is the
  uniform-measure (`p = 1 / 2`) specialization of the product-measure theorem of
  [ODonnellSaksSchrammServedio2005] (at `p = 1 / 2`, `influence i (signVal ∘ f)` agrees directly
  with `Inf_i(f) = Pr[f(x) ≠ f(x ⊕ i)]`); read-once reduction uses `Cslib.DecisionTree.prune`.
* **Benjamini–Schramm–Wilson (BSW) average-error revealment inequality**
  [Benjamini, Schramm, and Wilson, Theorem 2(1) and Section 3][BenjaminiSchrammWilson2005]
  (`randomizedDecisionTree_bsw`): for any `f : (ι → Bool) → Bool` and any
  `μ : RandomizedDecisionTree ι Bool`,
  `(1 / 8) * Var(signVal ∘ f) - (1 / 4) * |ι| * μ.maxRevealment ^ 2 ≤ μ.avgError f`
  (proved by the two-run hybrid coupling in Section 3, p. 9 of `arXiv:math/0410282v1`).

## Main definitions

* `Cslib.DecisionTree.revealment`, `Cslib.DecisionTree.maxRevealment`: coordinate revealment
  `δ_i(t) = Pr_x[i ∈ t.queries x]` and maximum revealment `max_i δ_i(t)` of a deterministic
  decision tree on uniform inputs [O'Donnell, Definition 8.62][ODonnell2014].
* `Cslib.RandomizedDecisionTree.revealment`, `Cslib.RandomizedDecisionTree.maxRevealment`,
  `Cslib.RandomizedDecisionTree.avgError`: coordinate revealment, maximum revealment, and uniform
  average error probability of a randomized decision tree (`StdSimplex ℝ (DecisionTree ι β)`).

## Main results

* `Cslib.QueryComplexity.randomizedDecisionTree_schramm_steif`,
  `Cslib.QueryComplexity.decisionTree_schramm_steif`: level-`k` Fourier weight bounded by
  `δ * k * 𝔼[f^2]` for `k ≥ 1` [SchrammSteif2010, Theorem 1.8].
* `Cslib.QueryComplexity.decisionTree_osss`,
  `Cslib.QueryComplexity.randomizedDecisionTree_osss`: uniform-cube OSSS variance-influence
  inequality [ODonnellSaksSchrammServedio2005, Theorem 1.1], [ODonnell2014, Section 8.6].
* `Cslib.QueryComplexity.randomizedDecisionTree_bsw`: average-error revealment lower bound
  [BenjaminiSchrammWilson2005, Theorem 2(1)].

## References

* [I. Benjamini, O. Schramm, D. B. Wilson, *Balanced Boolean functions that can be evaluated so
  that every input bit is unlikely to be read*][BenjaminiSchrammWilson2005]
* [R. O'Donnell, *Analysis of Boolean Functions*, Section 8.6][ODonnell2014]
* [R. O'Donnell, M. Saks, O. Schramm, R. A. Servedio, *Every decision tree has an influential
  variable*][ODonnellSaksSchrammServedio2005]
* [O. Schramm, J. E. Steif, *Quantitative noise sensitivity and exceptional times for
  percolation*][SchrammSteif2010]
-/

public section

open scoped BigOperators Finset
open Cslib.BitString Convexity

namespace Cslib

/-! ### Coordinate revealment, maximum revealment, and uniform average error -/

namespace DecisionTree

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate revealment `δ_i(t) = Pr_x[i ∈ t.queries x]` of a deterministic decision tree `t`
under the uniform distribution on `ι → Bool` [O'Donnell, Definition 8.62][ODonnell2014]. -/
@[expose] noncomputable def revealment (t : DecisionTree ι β) (i : ι) : ℝ :=
  𝔼 x : ι → Bool, if i ∈ t.queries x then (1 : ℝ) else 0

/-- Maximum coordinate revealment `δ(t) = max_i δ_i(t)` of a deterministic decision tree `t`. -/
@[expose] noncomputable def maxRevealment (t : DecisionTree ι β) : ℝ :=
  Finset.univ.fold max 0 t.revealment

theorem revealment_nonneg (t : DecisionTree ι β) (i : ι) : 0 ≤ t.revealment i :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem revealment_le_maxRevealment (t : DecisionTree ι β) (i : ι) :
    t.revealment i ≤ t.maxRevealment :=
  (Finset.le_fold_max (t.revealment i)).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem maxRevealment_nonneg (t : DecisionTree ι β) : 0 ≤ t.maxRevealment :=
  (Finset.le_fold_max (f := t.revealment) 0).mpr (Or.inl le_rfl)

end DecisionTree

namespace RandomizedDecisionTree

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate revealment `δ_i(μ)` of a randomized decision tree `μ` on uniform inputs. -/
@[expose] noncomputable def revealment (μ : RandomizedDecisionTree ι β) (i : ι) : ℝ :=
  μ.weights.sum fun t w => w * t.revealment i

/-- Maximum coordinate revealment `δ(μ) = max_i δ_i(μ)` of a randomized decision tree `μ`. -/
@[expose] noncomputable def maxRevealment (μ : RandomizedDecisionTree ι β) : ℝ :=
  Finset.univ.fold max 0 μ.revealment

/-- Average error probability of a randomized decision tree `μ` against `f` on uniform inputs. -/
@[expose] noncomputable def avgError (μ : RandomizedDecisionTree ι β)
    (f : (ι → Bool) → β) : ℝ :=
  𝔼 x : ι → Bool, μ.errorProb f x

theorem revealment_nonneg (μ : RandomizedDecisionTree ι β) (i : ι) : 0 ≤ μ.revealment i :=
  Finset.sum_nonneg fun t _ => mul_nonneg (μ.weights_nonneg t) (t.revealment_nonneg i)

theorem revealment_le_maxRevealment (μ : RandomizedDecisionTree ι β) (i : ι) :
    μ.revealment i ≤ μ.maxRevealment :=
  (Finset.le_fold_max (μ.revealment i)).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem maxRevealment_nonneg (μ : RandomizedDecisionTree ι β) : 0 ≤ μ.maxRevealment :=
  (Finset.le_fold_max (f := μ.revealment) 0).mpr (Or.inl le_rfl)

@[simp] theorem revealment_single (t : DecisionTree ι β) (i : ι) :
    revealment (StdSimplex.single t : RandomizedDecisionTree ι β) i = t.revealment i :=
  (Finsupp.sum_single_index (zero_mul _)).trans (one_mul _)

@[simp] theorem maxRevealment_single (t : DecisionTree ι β) :
    maxRevealment (StdSimplex.single t : RandomizedDecisionTree ι β) = t.maxRevealment := by
  simp only [maxRevealment, DecisionTree.maxRevealment]
  congr 1
  funext i
  exact revealment_single t i

end RandomizedDecisionTree

namespace QueryComplexity

/-! ### Query-set hybrid coupling -/

section Hybrid

variable {ι β : Type*} [DecidableEq ι]

/-- Hybrid input taking `onQueried` on `t.queries mask` and `offQueried` outside it. Both
orientations are used: `queryHybrid t x x y` keeps `x` on `t.queries x` (Schramm–Steif and BSW),
while `queryHybrid t x y x` resamples `t.queries x` from `y` (OSSS). -/
private def queryHybrid (t : DecisionTree ι β) (mask onQueried offQueried : ι → Bool) :
    ι → Bool :=
  (t.queries mask).piecewise onQueried offQueried

private theorem eval_queryHybrid_self (t : DecisionTree ι β) (x y : ι → Bool) :
    t.eval (queryHybrid t x x y) = t.eval x :=
  t.eval_eq_of_forall_mem_queries fun _ hi => Finset.piecewise_eq_of_mem _ _ _ hi

private theorem queries_queryHybrid_self (t : DecisionTree ι β) (x y : ι → Bool) :
    t.queries (queryHybrid t x x y) = t.queries x :=
  t.queries_eq_of_forall_mem_queries fun _ hi => Finset.piecewise_eq_of_mem _ _ _ hi

/-- Exchanging unqueried coordinates `(x, y) ↦ (queryHybrid t x x y, queryHybrid t x y x)` is an
involution because `t.queries (queryHybrid t x x y) = t.queries x`. -/
private theorem involutive_queryHybrid_pair (t : DecisionTree ι β) :
    Function.Involutive fun p : (ι → Bool) × (ι → Bool) =>
      (queryHybrid t p.fst p.fst p.snd, queryHybrid t p.fst p.snd p.fst) := by
  rintro ⟨x, y⟩
  have hq := queries_queryHybrid_self t x y
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    (change (t.queries (queryHybrid t x x y)).piecewise _ _ i = _
     rw [hq]; by_cases hi : i ∈ t.queries x <;> simp [queryHybrid, hi])

/-- For independent uniform `x, y : ι → Bool`, `queryHybrid t x x y` is uniform on `ι → Bool`. -/
private theorem expect_queryHybrid [Fintype ι] (t : DecisionTree ι β) (h : (ι → Bool) → ℝ) :
    (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, h (queryHybrid t x x y)) = 𝔼 z : ι → Bool, h z := by
  rw [← Fintype.expect_prod_type fun p : (ι → Bool) × (ι → Bool) =>
    h (queryHybrid t p.fst p.fst p.snd)]
  exact (Fintype.expect_equiv (involutive_queryHybrid_pair t).toPerm _
    (fun q => h q.fst) fun _ => rfl).trans (Fintype.expect_comp_fst h)

end Hybrid

/-! ### Schramm–Steif Fourier-level revealment inequality -/

section SchrammSteif

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `g = levelPart k f` and `#U = k`, restricting `t.queries x` to `x` preserves `ĝ(U)` when
`U` avoids `t.queries x` and kills it otherwise. -/
private theorem fourierCoeff_levelPart_queryHybrid (f : (ι → Bool) → ℝ) (t : DecisionTree ι ℝ)
    {k : ℕ} (x : ι → Bool) {U : Finset ι} (hU : #U = k) :
    fourierCoeff (fun y => levelPart k f (queryHybrid t x x y)) U =
      if Disjoint U (t.queries x) then fourierCoeff f U else 0 := by
  have hpw : (fun y => levelPart k f (queryHybrid t x x y)) =
      fun y => levelPart k f ((t.queries x)ᶜ.piecewise y x) :=
    funext fun y => congrArg (levelPart k f) (funext fun i => by
      by_cases hi : i ∈ t.queries x <;> simp [queryHybrid, hi])
  rw [hpw, fourierCoeff_piecewise]
  by_cases hd : Disjoint U (t.queries x)
  · have hsub : U ⊆ (t.queries x)ᶜ := fun _ hu =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hu)
    simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single U]
    · simp [fourierCoeff_levelPart, hU, Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    · intro S hS hSU
      have hSU' : U ⊆ S := (Finset.mem_filter.mp hS).2 ▸ Finset.inter_subset_left
      have hlt : k < #S := hU ▸ Finset.card_lt_card (lt_of_le_of_ne hSU' hSU.symm)
      simp [fourierCoeff_levelPart, hlt.ne']
    · exact fun hnot =>
        (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, Finset.inter_eq_left.mpr hsub⟩)).elim
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hdisj : Disjoint U (t.queries x) := by
      rw [← (Finset.mem_filter.mp hS).2]
      exact disjoint_compl_left.mono_left Finset.inter_subset_right
    exact (hd hdisj).elim

/-- Per-tree Schramm–Steif inequality: `levelWeight k f ^ 2` is bounded by `𝔼[f ^ 2]` times the
revealment-weighted level-`k` Fourier spectrum. -/
private theorem sq_levelWeight_le_decisionTree (f : (ι → Bool) → ℝ) (t : DecisionTree ι ℝ)
    (ht : t.Computes f) {k : ℕ} (hk : 1 ≤ k) :
    levelWeight k f ^ 2 ≤ (𝔼 x : ι → Bool, f x ^ 2) *
      ∑ S : Finset ι with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, t.revealment i := by
  set g := levelPart k f
  let leafAvg (x : ι → Bool) : ℝ := 𝔼 y : ι → Bool, g (queryHybrid t x x y)
  have hparseval (x : ι → Bool) :
      leafAvg x ^ 2 + ∑ U with #U = k, (if Disjoint U (t.queries x) then fourierCoeff f U ^ 2
        else 0) ≤ 𝔼 y : ι → Bool, g (queryHybrid t x x y) ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    have h0 : (∅ : Finset ι) ∉ Finset.univ.filter (fun U : Finset ι => #U = k) := by simp; omega
    have hsub : ∑ U ∈ insert (∅ : Finset ι) (Finset.univ.filter fun U : Finset ι => #U = k),
          fourierCoeff (fun y => g (queryHybrid t x x y)) U ^ 2 ≤
        ∑ U : Finset ι, fourierCoeff (fun y => g (queryHybrid t x x y)) U ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [Finset.sum_insert h0, fourierCoeff_empty] at hsub
    refine le_trans (add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun U hU => ?_))) hsub
    rw [fourierCoeff_levelPart_queryHybrid f t x (Finset.mem_filter.mp hU).2]
    split_ifs <;> simp
  have havg := Finset.expect_le_expect (s := Finset.univ) fun x _ => hparseval x
  rw [Finset.expect_add_distrib, Finset.expect_sum_comm, expect_queryHybrid t (fun z => g z ^ 2),
    expect_levelPart_sq, levelWeight] at havg
  have hleaf : 𝔼 x : ι → Bool, leafAvg x ^ 2 ≤
      ∑ U with #U = k, fourierCoeff f U ^ 2 * ∑ i ∈ U, t.revealment i := by
    have hterm (U : Finset ι) : fourierCoeff f U ^ 2 -
        (𝔼 x : ι → Bool, if Disjoint U (t.queries x) then fourierCoeff f U ^ 2 else 0) =
        fourierCoeff f U ^ 2 *
          𝔼 x : ι → Bool, (if Disjoint U (t.queries x) then (0 : ℝ) else 1) := by
      have hsub : (𝔼 x : ι → Bool, (fourierCoeff f U ^ 2 -
          if Disjoint U (t.queries x) then fourierCoeff f U ^ 2 else 0)) =
          𝔼 x : ι → Bool, fourierCoeff f U ^ 2 *
            if Disjoint U (t.queries x) then (0 : ℝ) else 1 :=
        Finset.expect_congr rfl fun _ _ => by split_ifs <;> ring
      rwa [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect] at hsub
    have hdiff : 𝔼 x : ι → Bool, leafAvg x ^ 2 ≤ ∑ U with #U = k, fourierCoeff f U ^ 2 *
        𝔼 x : ι → Bool, (if Disjoint U (t.queries x) then (0 : ℝ) else 1) := by
      have hsum : ∑ U with #U = k, fourierCoeff f U ^ 2 *
          (𝔼 x : ι → Bool, if Disjoint U (t.queries x) then (0 : ℝ) else 1) =
          (∑ U with #U = k, fourierCoeff f U ^ 2) - ∑ U with #U = k,
            𝔼 x : ι → Bool, if Disjoint U (t.queries x) then fourierCoeff f U ^ 2 else 0 := by
        simp_rw [← hterm, Finset.sum_sub_distrib]
      linarith
    refine hdiff.trans (Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    simp_rw [DecisionTree.revealment, ← Finset.expect_sum_comm]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases hd : Disjoint U (t.queries x)
    · simp only [hd, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · obtain ⟨i, hiU, hiq⟩ := Finset.not_disjoint_iff.mp hd
      simp only [hd, ↓reduceIte]
      exact (Finset.single_le_sum (f := fun j => if j ∈ t.queries x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hiU).trans' (by simp [hiq])
  have hcorr : levelWeight k f = 𝔼 x : ι → Bool, f x * leafAvg x := by
    calc levelWeight k f = 𝔼 z : ι → Bool, f z * g z := by
          rw [expect_mul_eq_sum_fourierCoeff_mul, levelWeight, Finset.sum_filter]; simp [g, sq]
      _ = 𝔼 x : ι → Bool, 𝔼 y : ι → Bool, f (queryHybrid t x x y) * g (queryHybrid t x x y) :=
          (expect_queryHybrid t fun z => f z * g z).symm
      _ = 𝔼 x : ι → Bool, f x * leafAvg x := Finset.expect_congr rfl fun x _ => by
          rw [Finset.mul_expect]
          exact Finset.expect_congr rfl fun y _ => by
            rw [← ht (queryHybrid t x x y), eval_queryHybrid_self, ht x]
  rw [hcorr]
  exact (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f leafAvg).trans
    (mul_le_mul_of_nonneg_left hleaf (Finset.expect_nonneg fun _ _ => sq_nonneg _))

/-- **Schramm–Steif level-`k` Fourier weight inequality** for zero-error randomized decision trees
[Schramm and Steif, Theorem 1.8][SchrammSteif2010]: for any finite mixture `μ` of exact decision
trees computing `f : (ι → Bool) → ℝ` (`μ.Computes 0 f`) and any `k ≥ 1`,
`levelWeight k f ≤ μ.maxRevealment * k * 𝔼 x, f x ^ 2`. -/
theorem randomizedDecisionTree_schramm_steif (f : (ι → Bool) → ℝ)
    (μ : RandomizedDecisionTree ι ℝ) (hμ : μ.Computes 0 f) {k : ℕ} (hk : 1 ≤ k) :
    levelWeight k f ≤ μ.maxRevealment * (k : ℝ) * 𝔼 x : ι → Bool, f x ^ 2 := by
  have htree := RandomizedDecisionTree.computes_zero_iff.mp hμ
  have htot : ∑ t ∈ μ.weights.support, μ.weights t = 1 := μ.total
  set E2 : ℝ := 𝔼 x : ι → Bool, f x ^ 2
  have hsq : levelWeight k f ^ 2 ≤
      E2 * (μ.maxRevealment * (k : ℝ) * levelWeight k f) := by
    calc levelWeight k f ^ 2
        = ∑ t ∈ μ.weights.support, μ.weights t * levelWeight k f ^ 2 := by
          rw [← Finset.sum_mul, htot, one_mul]
      _ ≤ ∑ t ∈ μ.weights.support, μ.weights t * (E2 *
            ∑ S with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, t.revealment i) :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (sq_levelWeight_le_decisionTree f t (htree t ht) hk) (μ.weights_nonneg t)
      _ = E2 * ∑ S with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, μ.revealment i := by
          have hpull : ∑ t ∈ μ.weights.support, μ.weights t * (E2 *
              ∑ S with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, t.revealment i) =
              E2 * ∑ t ∈ μ.weights.support, μ.weights t *
                ∑ S with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, t.revealment i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
          rw [hpull]
          congr 1
          simp only [RandomizedDecisionTree.revealment, Finsupp.sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      _ ≤ E2 * (μ.maxRevealment * (k : ℝ) * levelWeight k f) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.expect_nonneg fun _ _ => sq_nonneg _)
          rw [levelWeight, Finset.mul_sum]
          refine Finset.sum_le_sum fun S hS => ?_
          have hSsum : ∑ i ∈ S, μ.revealment i ≤ (k : ℝ) * μ.maxRevealment := by
            calc ∑ i ∈ S, μ.revealment i ≤ ∑ _i ∈ S, μ.maxRevealment :=
                  Finset.sum_le_sum fun i _ => μ.revealment_le_maxRevealment i
              _ = (k : ℝ) * μ.maxRevealment := by simp [(Finset.mem_filter.mp hS).2]
          calc fourierCoeff f S ^ 2 * ∑ i ∈ S, μ.revealment i
              ≤ fourierCoeff f S ^ 2 * ((k : ℝ) * μ.maxRevealment) :=
                mul_le_mul_of_nonneg_left hSsum (sq_nonneg _)
            _ = μ.maxRevealment * (k : ℝ) * fourierCoeff f S ^ 2 := by ring
  rcases eq_or_lt_of_le (levelWeight_nonneg k f) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg μ.maxRevealment_nonneg (Nat.cast_nonneg k))
      (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

/-- **Schramm–Steif level-`k` Fourier weight inequality** for deterministic decision trees
[Schramm and Steif, Theorem 1.8][SchrammSteif2010]: if `t.Computes f` and `k ≥ 1`, then
`levelWeight k f ≤ t.maxRevealment * k * 𝔼 x, f x ^ 2`. -/
theorem decisionTree_schramm_steif (f : (ι → Bool) → ℝ) (t : DecisionTree ι ℝ)
    (ht : t.Computes f) {k : ℕ} (hk : 1 ≤ k) :
    levelWeight k f ≤ t.maxRevealment * (k : ℝ) * 𝔼 x : ι → Bool, f x ^ 2 := by
  simpa using randomizedDecisionTree_schramm_steif f (StdSimplex.single t)
    (RandomizedDecisionTree.computes_single ht le_rfl) hk

end SchrammSteif

/-! ### Uniform-cube OSSS variance-influence inequality -/

section OSSS

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Revealment recursion at the root of a read-once tree `.node i t₀ t₁`. -/
private theorem revealment_node_of_queriesDistinctFrom {i : ι} {t₀ t₁ : DecisionTree ι β}
    (h₀ : t₀.QueriesDistinctFrom {i}) (h₁ : t₁.QueriesDistinctFrom {i}) (j : ι) :
    (DecisionTree.node i t₀ t₁).revealment j =
      (if j = i then 1 else 0) + (t₀.revealment j + t₁.revealment j) / 2 := by
  by_cases hji : j = i
  · subst hji
    have hzero {u : DecisionTree ι β} (hu : u.QueriesDistinctFrom {j}) : u.revealment j = 0 :=
      Finset.expect_eq_zero fun x _ =>
        ite_eq_right_iff.mpr fun hj => (hu.notMem_queries x hj (Finset.mem_singleton_self j)).elim
    rw [hzero h₀, hzero h₁]
    simp [DecisionTree.revealment]
  · have hsplit := expect_update_false_add_update_true
      (fun x => if j ∈ (DecisionTree.node i t₀ t₁).queries x then (1 : ℝ) else 0) i
    have hbr (b : Bool) (hb : (cond b t₁ t₀).QueriesDistinctFrom {i}) (x : ι → Bool) :
        (if j ∈ (DecisionTree.node i t₀ t₁).queries (Function.update x i b) then (1 : ℝ) else 0) =
          if j ∈ (cond b t₁ t₀).queries x then 1 else 0 := by
      have hq := hb.queries_update_of_mem (Finset.mem_singleton_self i) x b
      cases b <;> dsimp only [cond] at hq ⊢ <;> simp [DecisionTree.queries, hji, hq]
    simp only [hbr false h₀, hbr true h₁, Bool.cond_false, Bool.cond_true,
      Finset.expect_add_distrib] at hsplit
    simp only [DecisionTree.revealment, hji, ↓reduceIte, zero_add]
    linarith

/-- Resampling `i` from `y` into `A.piecewise y x` distributes identically to a fresh uniform bit
update on a uniform input `z`. -/
private theorem expect_abs_piecewise_insert (g : (ι → Bool) → ℝ) (A : Finset ι) {i : ι}
    (hi : i ∉ A) :
    (𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
      |g (A.piecewise y x) - g ((insert i A).piecewise y x)|) =
      𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z i b)| := by
  let φ : ((ι → Bool) × (ι → Bool)) → ((ι → Bool) × (ι → Bool)) :=
    fun p => (A.piecewise p.snd p.fst, A.piecewise p.fst p.snd)
  have hinv : Function.Involutive φ := fun ⟨x, y⟩ =>
    Prod.ext (funext fun j => by by_cases hj : j ∈ A <;> simp [φ, hj])
      (funext fun j => by by_cases hj : j ∈ A <;> simp [φ, hj])
  have hupd (x y : ι → Bool) :
      (insert i A).piecewise y x = Function.update (A.piecewise y x) i (y i) :=
    funext fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · by_cases hj : j ∈ A <;> simp [hji, hj]
  have hswap : (𝔼 p : (ι → Bool) × (ι → Bool),
      |g (A.piecewise p.snd p.fst) - g (Function.update (A.piecewise p.snd p.fst) i (p.snd i))|) =
      𝔼 q : (ι → Bool) × (ι → Bool), |g q.fst - g (Function.update q.fst i (q.snd i))| :=
    Fintype.expect_equiv hinv.toPerm _ _ fun p => by
      simp [Function.Involutive.coe_toPerm, φ, Finset.piecewise_eq_of_notMem _ _ _ hi]
  simp_rw [hupd]
  rw [← Fintype.expect_prod_type fun p : (ι → Bool) × (ι → Bool) =>
    |g (A.piecewise p.snd p.fst) - g (Function.update (A.piecewise p.snd p.fst) i (p.snd i))|,
    hswap, Fintype.expect_prod_type]
  refine Finset.expect_congr rfl fun z _ => ?_
  have hbi := Fintype.expect_expect_update
    (fun w : ι → Bool => |g z - g (Function.update z i (w i))|) i
  simp only [Function.update_self, Fintype.expect_const] at hbi
  exact hbi.symm

omit [Fintype ι] in
private theorem queriesDistinctFrom_mono {B C : Finset ι} (hBC : B ⊆ C) :
    ∀ {t : DecisionTree ι β}, t.QueriesDistinctFrom C → t.QueriesDistinctFrom B
  | .leaf _, _ => trivial
  | .node r _ _, ⟨hr, hl, hl'⟩ =>
    ⟨fun h => hr (hBC h), queriesDistinctFrom_mono (Finset.insert_subset_insert r hBC) hl,
      queriesDistinctFrom_mono (Finset.insert_subset_insert r hBC) hl'⟩

/-- Read-once resampling telescope: the expected `L¹` change of `g` when resampling `t.queries x`
outside `A` is bounded by `∑ j, t.revealment j * 𝔼 z, 𝔼 b, |g z - g (update z j b)|`. -/
private theorem osss_step_bound (g : (ι → Bool) → ℝ) :
    ∀ (t : DecisionTree ι β) (A : Finset ι), t.QueriesDistinctFrom A →
      (𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
        |g (A.piecewise y x) - g ((A ∪ t.queries x).piecewise y x)|) ≤
        ∑ j : ι, t.revealment j * 𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z j b)|
  | .leaf v, A, _ => by
    have hpw (x y : ι → Bool) :
        (A ∪ (DecisionTree.leaf v).queries x).piecewise y x = A.piecewise y x :=
      funext fun j => by by_cases hj : j ∈ A <;> simp [DecisionTree.queries, hj]
    simp_rw [hpw, sub_self, abs_zero, Finset.expect_const_zero]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg ((DecisionTree.leaf (ι := ι) v).revealment_nonneg j)
        (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => abs_nonneg _)
  | .node i t₀ t₁, A, ⟨hi, h₀, h₁⟩ => by
    have htri : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
        |g (A.piecewise y x) - g ((A ∪ (DecisionTree.node i t₀ t₁).queries x).piecewise y x)|) ≤
        (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, |g (A.piecewise y x) - g ((insert i A).piecewise y x)|) +
        𝔼 x : ι → Bool, 𝔼 y : ι → Bool, |g ((insert i A).piecewise y x) -
          g ((A ∪ (DecisionTree.node i t₀ t₁).queries x).piecewise y x)| := by
      simp_rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
        abs_sub_le _ _ _
    have hpw_upd (S : Finset ι) (hSi : i ∈ S) (x y : ι → Bool) (b : Bool) :
        S.piecewise y (Function.update x i b) = S.piecewise y x :=
      funext fun j => by
        by_cases hji : j = i
        · subst hji; simp [hSi]
        · by_cases hj : j ∈ S <;> simp [hj, hji]
    let F (x : ι → Bool) : ℝ := 𝔼 y : ι → Bool, |g ((insert i A).piecewise y x) -
      g ((A ∪ (DecisionTree.node i t₀ t₁).queries x).piecewise y x)|
    have hbr (b : Bool) (hb : (cond b t₁ t₀).QueriesDistinctFrom (insert i A)) (x : ι → Bool) :
        F (Function.update x i b) = 𝔼 y : ι → Bool, |g ((insert i A).piecewise y x) -
          g ((insert i A ∪ (cond b t₁ t₀).queries x).piecewise y x)| := by
      refine Finset.expect_congr rfl fun y _ => ?_
      have hunion : A ∪ (DecisionTree.node i t₀ t₁).queries (Function.update x i b) =
          insert i A ∪ (cond b t₁ t₀).queries x := by
        have hq := hb.queries_update_of_mem (Finset.mem_insert_self i A) x b
        cases b <;> dsimp only [cond] at hq ⊢ <;>
          simp [DecisionTree.queries, hq, Finset.insert_union]
      rw [hpw_upd _ (Finset.mem_insert_self i A), hunion,
        hpw_upd _ (Finset.mem_union_left _ (Finset.mem_insert_self i A))]
    have hsplit := expect_update_false_add_update_true F i
    simp only [hbr false h₀, hbr true h₁, Finset.expect_add_distrib] at hsplit
    dsimp only [cond] at hsplit
    have hsub : {i} ⊆ insert i A := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i A)
    have hrhs : ∑ j : ι, (DecisionTree.node i t₀ t₁).revealment j *
          (𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z j b)|) =
        (𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z i b)|) +
          ((∑ j : ι, t₀.revealment j *
              𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z j b)|) +
            ∑ j : ι, t₁.revealment j *
              𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z j b)|) / 2 := by
      simp only [revealment_node_of_queriesDistinctFrom (queriesDistinctFrom_mono hsub h₀)
        (queriesDistinctFrom_mono hsub h₁), add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrhs, ← expect_abs_piecewise_insert g A hi]
    linarith [osss_step_bound g t₀ (insert i A) h₀, osss_step_bound g t₁ (insert i A) h₁]

/-- For `g = signVal ∘ f`, the expected `L¹` change under a uniform bit update equals the Boolean
influence `influence j g`. -/
private theorem expect_abs_sub_update_signVal (f : (ι → Bool) → Bool) (j : ι) :
    (𝔼 z : ι → Bool, 𝔼 b : Bool, |signVal (f z) - signVal (f (Function.update z j b))|) =
      influence j (fun x => signVal (f x)) := by
  rw [influence_signVal]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Fintype.expect_bool]
  have hsame : Function.update z j (z j) = z := Function.update_eq_self j z
  cases hz : z j <;> simp only [Bool.not_false, Bool.not_true]
  · rw [show Function.update z j false = z from hz ▸ hsame]
    cases f z <;> cases f (Function.update z j true) <;> simp [signVal] <;> norm_num
  · rw [show Function.update z j true = z from hz ▸ hsame]
    cases f z <;> cases f (Function.update z j false) <;> simp [signVal] <;> norm_num

/-- **O'Donnell–Saks–Schramm–Servedio (OSSS) inequality (uniform cube)** for deterministic decision
trees [O'Donnell, Saks, Schramm, and Servedio, Theorem 1.1][ODonnellSaksSchrammServedio2005],
[O'Donnell, Section 8.6][ODonnell2014]: if `t` computes `f : (ι → Bool) → Bool`, then
`Var(signVal ∘ f) ≤ ∑ i, t.revealment i * influence i (signVal ∘ f)`. -/
theorem decisionTree_osss (f : (ι → Bool) → Bool) (t : DecisionTree ι Bool) (ht : t.Computes f) :
    𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2 ≤
      ∑ i : ι, t.revealment i * influence i (fun x => signVal (f x)) := by
  let t' := t.prune PartialAssignment.empty
  set g : (ι → Bool) → ℝ := fun x => signVal (f x)
  have ht' : t'.Computes f := fun x => (t.eval_prune_empty x).trans (ht x)
  have hdecouple : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, g x * g (queryHybrid t' x y x)) =
      (𝔼 x : ι → Bool, g x) ^ 2 := by
    rw [← Fintype.expect_prod_type fun p : (ι → Bool) × (ι → Bool) =>
      g p.fst * g (queryHybrid t' p.fst p.snd p.fst)]
    have hswap : (𝔼 p : (ι → Bool) × (ι → Bool),
          g p.fst * g (queryHybrid t' p.fst p.snd p.fst)) =
        𝔼 q : (ι → Bool) × (ι → Bool), g q.fst * g q.snd :=
      Fintype.expect_equiv (involutive_queryHybrid_pair t').toPerm _ _ fun ⟨x, y⟩ => by
        have hg1 : g (queryHybrid t' x x y) = g x :=
          congrArg signVal ((ht' (queryHybrid t' x x y)).symm.trans
            ((eval_queryHybrid_self t' x y).trans (ht' x)))
        simp only [Function.Involutive.coe_toPerm]
        rw [hg1]
    rw [hswap, Fintype.expect_prod_type]
    simp [← Finset.mul_expect, ← Finset.expect_mul, sq]
  have hvar : 𝔼 x : ι → Bool, (g x - 𝔼 y : ι → Bool, g y) ^ 2 =
      𝔼 x : ι → Bool, 𝔼 y : ι → Bool, g x * (g x - g (queryHybrid t' x y x)) := by
    simp_rw [mul_sub, Finset.expect_sub_distrib, Fintype.expect_const, hdecouple, ← sq]
    exact Fintype.expect_sub_expect_sq g
  have hl1 : 𝔼 x : ι → Bool, (g x - 𝔼 y : ι → Bool, g y) ^ 2 ≤
      𝔼 x : ι → Bool, 𝔼 y : ι → Bool, |g x - g (queryHybrid t' x y x)| := by
    rw [hvar]
    refine Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ => ?_
    have h1 : |g x| = 1 := by simp [g]
    calc g x * (g x - g (queryHybrid t' x y x))
        ≤ |g x * (g x - g (queryHybrid t' x y x))| := le_abs_self _
      _ = |g x - g (queryHybrid t' x y x)| := by rw [abs_mul, h1, one_mul]
  have hstep : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, |g x - g (queryHybrid t' x y x)|) ≤
      ∑ i : ι, t'.revealment i * influence i g := by
    have h0 := osss_step_bound g t' ∅ (t.queriesDistinctFrom_prune (by simp))
    have hpw₀ (x y : ι → Bool) : (∅ : Finset ι).piecewise y x = x := funext fun _ => rfl
    have hpw (x y : ι → Bool) : (∅ ∪ t'.queries x).piecewise y x = queryHybrid t' x y x :=
      funext fun i => by by_cases hi : i ∈ t'.queries x <;> simp [queryHybrid, hi]
    simp_rw [hpw₀, hpw] at h0
    simpa only [g, expect_abs_sub_update_signVal f] using h0
  refine (hl1.trans hstep).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Finset.expect_le_expect fun x _ => ?_) (influence_nonneg i g))
  by_cases hi : i ∈ t'.queries x
  · simp [hi, t.queries_prune_empty_subset x hi]
  · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num

/-- **O'Donnell–Saks–Schramm–Servedio (OSSS) inequality (uniform cube)** for zero-error randomized
decision trees
[O'Donnell, Saks, Schramm, and Servedio, Theorem 1.1][ODonnellSaksSchrammServedio2005],
[O'Donnell, Section 8.6][ODonnell2014]. -/
theorem randomizedDecisionTree_osss (f : (ι → Bool) → Bool) (μ : RandomizedDecisionTree ι Bool)
    (hμ : μ.Computes 0 f) :
    𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2 ≤
      ∑ i : ι, μ.revealment i * influence i (fun x => signVal (f x)) := by
  have htree := RandomizedDecisionTree.computes_zero_iff.mp hμ
  have htot : ∑ t ∈ μ.weights.support, μ.weights t = 1 := μ.total
  calc 𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2
      = ∑ t ∈ μ.weights.support, μ.weights t *
          𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2 := by
        rw [← Finset.sum_mul, htot, one_mul]
    _ ≤ ∑ t ∈ μ.weights.support, μ.weights t *
          ∑ i : ι, t.revealment i * influence i (fun x => signVal (f x)) :=
        Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (decisionTree_osss f t (htree t ht)) (μ.weights_nonneg t)
    _ = ∑ i : ι, μ.revealment i * influence i (fun x => signVal (f x)) := by
        simp only [RandomizedDecisionTree.revealment, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end OSSS

/-! ### Benjamini–Schramm–Wilson average-error revealment inequality -/

section BSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variance of `signVal ∘ f` equals twice the disagreement probability on independent inputs. -/
private theorem variance_signVal_eq_two_mul_expect_ne (f : (ι → Bool) → Bool) :
    (𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2) =
      2 * 𝔼 x : ι → Bool, 𝔼 y : ι → Bool, if f x = f y then (0 : ℝ) else 1 := by
  have h1 : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, (1 - signVal (f x) * signVal (f y))) =
      1 - (𝔼 x : ι → Bool, signVal (f x)) ^ 2 := by
    simp [Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.expect_mul, sq]
  rw [expect_sub_expect_sq_signVal, ← h1, Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.mul_expect]
  exact Finset.expect_congr rfl fun y _ => by cases f x <;> cases f y <;> norm_num [signVal]

/-- Deterministic two-tree hybrid coupling: half the variance of `signVal ∘ f` is bounded by the
expected query intersection of `t₁` and `t₂` plus twice each tree's uniform error rate. -/
private theorem half_variance_le_revealment_add_err (f : (ι → Bool) → Bool)
    (t₁ t₂ : DecisionTree ι Bool) :
    (𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2) / 2 ≤
      (∑ i : ι, t₁.revealment i * t₂.revealment i) +
        2 * (𝔼 x : ι → Bool, if t₁.eval x = f x then (0 : ℝ) else 1) +
        2 * 𝔼 x : ι → Bool, if t₂.eval x = f x then (0 : ℝ) else 1 := by
  let err (t : DecisionTree ι Bool) (x : ι → Bool) : ℝ := if t.eval x = f x then 0 else 1
  have herr_nn (t : DecisionTree ι Bool) (u : ι → Bool) : 0 ≤ err t u := by
    dsimp only [err]; split_ifs <;> norm_num
  have hpt (x y : ι → Bool) : (if f x = f y then (0 : ℝ) else 1) ≤
      (#(t₁.queries x ∩ t₂.queries y) : ℝ) + err t₁ x + err t₂ y +
        err t₁ (queryHybrid t₁ x x y) + err t₂ (queryHybrid t₁ x x y) := by
    set z := queryHybrid t₁ x x y
    have hc : (0 : ℝ) ≤ #(t₁.queries x ∩ t₂.queries y) := Nat.cast_nonneg _
    by_cases hxy : f x = f y
    · simp only [hxy, ↓reduceIte]
      linarith [herr_nn t₁ x, herr_nn t₂ y, herr_nn t₁ z, herr_nn t₂ z]
    · simp only [hxy, ↓reduceIte]
      by_cases hd : Disjoint (t₁.queries x) (t₂.queries y)
      · by_contra hlt
        have heq {t : DecisionTree ι Bool} {u : ι → Bool} (h : err t u < 1) : t.eval u = f u := by
          dsimp only [err] at h
          split_ifs at h with he
          · exact he
          · norm_num at h
        have h1 := heq (t := t₁) (u := x)
          (by linarith [herr_nn t₂ y, herr_nn t₁ z, herr_nn t₂ z])
        have h2 := heq (t := t₂) (u := y)
          (by linarith [herr_nn t₁ x, herr_nn t₁ z, herr_nn t₂ z])
        have h3 := heq (t := t₁) (u := z)
          (by linarith [herr_nn t₁ x, herr_nn t₂ y, herr_nn t₂ z])
        have h4 := heq (t := t₂) (u := z)
          (by linarith [herr_nn t₁ x, herr_nn t₂ y, herr_nn t₁ z])
        have ht₂ : t₂.eval z = t₂.eval y := t₂.eval_eq_of_forall_mem_queries fun _ hi =>
          Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.mp hd hi)
        exact hxy (h1.symm.trans ((eval_queryHybrid_self t₁ x y).symm.trans
          (h3.trans (h4.symm.trans (ht₂.trans h2)))))
      · have h1 : (1 : ℝ) ≤ #(t₁.queries x ∩ t₂.queries y) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
        linarith [herr_nn t₁ x, herr_nn t₂ y, herr_nn t₁ z, herr_nn t₂ z]
  have hinter : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, (#(t₁.queries x ∩ t₂.queries y) : ℝ)) =
      ∑ i : ι, t₁.revealment i * t₂.revealment i := by
    have hcard (x y : ι → Bool) : (#(t₁.queries x ∩ t₂.queries y) : ℝ) =
        ∑ i : ι, (if i ∈ t₁.queries x then (1 : ℝ) else 0) *
          (if i ∈ t₂.queries y then (1 : ℝ) else 0) := by
      rw [show (#(t₁.queries x ∩ t₂.queries y) : ℝ) =
        ∑ i : ι, if i ∈ t₁.queries x ∩ t₂.queries y then (1 : ℝ) else 0 by
          rw [Finset.sum_boole]; exact_mod_cast (congrArg Finset.card (by ext; simp)).symm]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h1 : i ∈ t₁.queries x <;> by_cases h2 : i ∈ t₂.queries y <;> simp [h1, h2]
    simp_rw [hcard, Finset.expect_sum_comm, ← Finset.mul_expect, ← Finset.expect_mul]
    rfl
  have hle := Finset.expect_le_expect (s := Finset.univ) fun x _ =>
    Finset.expect_le_expect (s := Finset.univ) fun y _ => hpt x y
  simp_rw [Finset.expect_add_distrib, Fintype.expect_const] at hle
  rw [hinter, expect_queryHybrid t₁ (err t₁), expect_queryHybrid t₁ (err t₂)] at hle
  linarith [variance_signVal_eq_two_mul_expect_ne f]

/-- **Benjamini–Schramm–Wilson average-error revealment inequality** for randomized decision trees
[Benjamini, Schramm, and Wilson, Theorem 2(1) and Section 3][BenjaminiSchrammWilson2005]: for any
`f : (ι → Bool) → Bool` and any `μ : RandomizedDecisionTree ι Bool`,
`(1 / 8) * Var(signVal ∘ f) - (1 / 4) * |ι| * μ.maxRevealment ^ 2 ≤ μ.avgError f`. -/
theorem randomizedDecisionTree_bsw (f : (ι → Bool) → Bool) (μ : RandomizedDecisionTree ι Bool) :
    (1 / 8 : ℝ) * (𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2) -
        (1 / 4 : ℝ) * (Fintype.card ι : ℝ) * μ.maxRevealment ^ 2 ≤
      μ.avgError f := by
  set v : ℝ := 𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2
  set S := μ.weights.support
  let err (t : DecisionTree ι Bool) : ℝ := 𝔼 x : ι → Bool, if t.eval x = f x then (0 : ℝ) else 1
  have herr : ∑ t ∈ S, μ.weights t * err t = μ.avgError f := by
    simp only [RandomizedDecisionTree.avgError, RandomizedDecisionTree.errorProb_eq_sum,
      Finsupp.sum, Finset.expect_sum_comm, Finset.mul_expect, err, S]
  have htot : ∑ t ∈ S, μ.weights t = 1 := μ.total
  have hrev_sq : ∑ i : ι, μ.revealment i ^ 2 =
      ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ *
        ∑ i : ι, t₁.revealment i * t₂.revealment i := by
    simp only [RandomizedDecisionTree.revealment, Finsupp.sum, sq, S]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun i _ => by ring
  have hpair : v / 2 ≤ (∑ i : ι, μ.revealment i ^ 2) + 4 * μ.avgError f := by
    have h1 : ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (v / 2) = v / 2 := by
      calc ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (v / 2)
          = (∑ t₁ ∈ S, μ.weights t₁ * ∑ t₂ ∈ S, μ.weights t₂) * (v / 2) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = v / 2 := by simp [htot]
    have hle := Finset.sum_le_sum (s := S) fun t₁ _ => Finset.sum_le_sum (s := S) fun t₂ _ =>
      mul_le_mul_of_nonneg_left (half_variance_le_revealment_add_err f t₁ t₂)
        (mul_nonneg (μ.weights_nonneg t₁) (μ.weights_nonneg t₂))
    have hlin₁ : ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (2 * err t₁) =
        2 * μ.avgError f := by
      rw [← herr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      calc ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (2 * err t₁)
          = (∑ t₂ ∈ S, μ.weights t₂) * (2 * (μ.weights t₁ * err t₁)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 2 * (μ.weights t₁ * err t₁) := by rw [htot, one_mul]
    have hlin₂ : ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (2 * err t₂) =
        2 * μ.avgError f := by
      rw [Finset.sum_comm, ← hlin₁]
      exact Finset.sum_congr rfl fun t₂ _ => Finset.sum_congr rfl fun t₁ _ => by ring
    simp only [mul_add, Finset.sum_add_distrib] at hle
    change ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (v / 2) ≤
      ((∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ *
          ∑ i : ι, t₁.revealment i * t₂.revealment i) +
        ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (2 * err t₁)) +
      ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (2 * err t₂) at hle
    linarith
  have hsq : ∑ i : ι, μ.revealment i ^ 2 ≤ (Fintype.card ι : ℝ) * μ.maxRevealment ^ 2 := by
    calc ∑ i : ι, μ.revealment i ^ 2 ≤ ∑ _i : ι, μ.maxRevealment ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_sq'
            (by linarith [μ.revealment_nonneg i, μ.revealment_le_maxRevealment i])
            (μ.revealment_le_maxRevealment i)
      _ = (Fintype.card ι : ℝ) * μ.maxRevealment ^ 2 := by simp
  linarith

end BSW

end QueryComplexity

end Cslib
