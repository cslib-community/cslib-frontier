/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Optimization.SDP.BasicCSP
public import CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.EfronStein
public import CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Domain Dictator Tests from Basic SDP Solutions

Formalizes Raghavendra's finite-domain dictator test `DICT^ε_{V, μ}` induced by any feasible
`BasicSdpSolution` of a `WeightedGCSP` instance, its completeness bound, `(β, τ, ε)`-quasirandom
functions and soundness threshold, a Boolean specialization bridge onto Vincent Liew's
`Cslib.Logic.PL.CSP.IsDictatorVsNoNotables`, and a threshold Basic SDP integrality-gap curve
[Raghavendra2009Thesis, Chapter 7, Sections 7.1--7.4, printed pp. 120--133].

## Main definitions

* `IsSimplexValued`, `constSimplexFn`, `ofDiscreteFn`, `dictatorFn`, `payoffExt`:
  simplex-valued (`Δ_D`) functions, dictator embeddings, and multilinear payoff extensions.
* `varDist`, `localFinDist`, `ScopeTuple`, `localProbSpace`, `scopeVarProbSpace`:
  SDP marginals and scope-consistent `α`-smooth local probability spaces.
* `noiseStepDist`, `noiseCubeDist`, `resampNoiseOp`: finite-domain `ε`-resampling noise kernel.
* `dictatorTestConstraint`, `dictatorTest`: Raghavendra's dictator test `DICT^ε_{V, μ}`.
* `distInfluence`, `IsConstraintQuasirandom`, `IsQuasirandom`, `dictatorSoundness`:
  relative coordinate influences, `(β, τ, ε)`-quasirandomness, and `Soundness_{β, τ, ε}`.
* `boolMeanToSimplex`, `BooleanSdpEncoding`, `booleanDictatorCSP`:
  Boolean specialization bridge onto `Cslib.Logic.PL.CSP.IsDictatorVsNoNotables`.
* `IsNormalizedInstanceOf`, `gapCurve`, `gapRatio`: threshold (`c ≤ I.sdpValue`) Basic SDP
  integrality-gap curve inspired by `Gap_Λ(c)` [Raghavendra2009Thesis, Section 5.2, p. 79;
  Section 7.1, p. 120], and worst-case ratio `GapRatio_Λ`.

## Main results

* `expect_pi_payoffExt`, `dictatorTestConstraint_eq_resamp`: arithmetization of `DICT^ε_{V, μ}`.
* `expect_noiseCubeDist_eq_noiseOp`: coincidence of `noiseCubeDist` with `ProductSpace.noiseOp`.
* `le_dictatorTest_dictatorFn`, `dictatorTest_smooth_dictatorFn`, `exists_smooth_euclidean_sdp`:
  completeness (Section 7.2.4, Lemma 7.4.1 and Section 7.3.2, Lemma 7.4.2) and Euclidean
  `α`-smooth lifting.
* `sum_distInfluence_resampNoiseOp_le`: coordinatewise vector-valued extension of
  `∑ ℓ, Inf_ℓ(T_{1-ε} F) ≤ 1 / (2 ε)` on `Δ_D` [Raghavendra2009Thesis, Lemma 3.0.2, pp. 40--41].
* `isDictatorVsNoNotables_of_dictatorSoundness`: bridge onto `CSP.IsDictatorVsNoNotables`.
* `gapCurve_le_integralOpt`, `gapRatio_le_integralityGap`, `gapRatio_mul_le_gapCurve`:
  threshold Basic SDP integrality-gap curve monotonicity and ratio bounds.

## Attribution

Original Lean 4 formalization from the primary sources below. Direct in-repo imports include:
* Vincent Liew: `CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables` (re-exporting
  `RandomizedAssignment` and `StableInfluence`).
* Samuel Schlesinger: `CslibFrontier.Init`, `CslibFrontier.Algorithms.Optimization.SDP.BasicCSP`,
  `CslibFrontier.Foundations.Probability.Multilinear.ProductSpace.EfronStein`, and
  `CslibFrontier.Foundations.Data.Finset.Expect`.

## References

* [P. Raghavendra, *Approximating NP-hard Problems: Efficient Algorithms and their Limits*
  ][Raghavendra2009Thesis], Chapter 3 (Section 3.4, printed pp. 40--41), Chapter 5
  (Section 5.2, printed p. 79), and Chapter 7 (Sections 7.1--7.4, printed pp. 120--133;
  Section 7.5, printed p. 140). Printed page numbers equal PDF page numbers minus 18 in the
  314-page author-hosted thesis; the thesis's internal numbering places Lemma 7.4.1 in
  Section 7.2.4 (pp. 125--126) and Lemma 7.4.2 in Section 7.3.2 (p. 127).
* [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?*
  ][Raghavendra2008] (bibliographic reference; exact theorem and page locators follow
  [Raghavendra2009Thesis]).
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapter 7 (Definition 7.37).
-/

public section

open Finset Filter Topology
open Cslib.Algorithms.Optimization.SDP Cslib.Probability Cslib.Probability.ProductSpace
open scoped BigOperators RealInnerProductSpace

namespace Cslib.PCP.Raghavendra

/-! ### 1. Simplex-valued functions, dictator embeddings, and multilinear payoff extensions -/

section DiscreteFns

variable {α D : Type*} [DecidableEq D]
/-- The `Δ_D`-representation `x ↦ e_{f x}` of `f : α → D`
[Raghavendra2009Thesis, Section 7.2.2, Definition 7.2.3, p. 123]. -/
def ofDiscreteFn (f : α → D) : α → D → ℝ := fun x a => if f x = a then 1 else 0
/-- Defining equation of `ofDiscreteFn`. -/
@[simp, scoped grind =] theorem ofDiscreteFn_eq (f : α → D) (x : α) (a : D) :
    ofDiscreteFn f x a = if f x = a then 1 else 0 := by rw [ofDiscreteFn]
/-- Constant simplex-valued function placing unit mass on `d₀ : D`. -/
def constSimplexFn (α : Type*) (d₀ : D) : α → D → ℝ := ofDiscreteFn fun _ : α => d₀
/-- Defining equation of `constSimplexFn`. -/
@[simp, scoped grind =] theorem constSimplexFn_eq (α : Type*) (d₀ : D) (x : α) (a : D) :
    constSimplexFn α d₀ x a = if d₀ = a then 1 else 0 := by
  rw [constSimplexFn, ofDiscreteFn_eq]
/-- The `j`-th dictator function `x ↦ e_{x j}` on `Fin R → D`
[Raghavendra2009Thesis, Section 7.2.2, p. 123]. -/
def dictatorFn (R : ℕ) (j : Fin R) : (Fin R → D) → D → ℝ := ofDiscreteFn fun x : Fin R → D => x j
/-- Defining equation of `dictatorFn`. -/
@[simp, scoped grind =] theorem dictatorFn_eq (R : ℕ) (j : Fin R) (x : Fin R → D) (a : D) :
    dictatorFn R j x a = if x j = a then 1 else 0 := by rw [dictatorFn, ofDiscreteFn_eq]
end DiscreteFns

section SimplexPayoff
variable {α D : Type*} [Fintype D]
/-- A function `F : α → D → ℝ` is simplex-valued (`Δ_D`) when every output is a probability
distribution on `D` [Raghavendra2009Thesis, Section 7.2.2, pp. 123--124]. -/
def IsSimplexValued (F : α → D → ℝ) : Prop := ∀ x, (∀ a, 0 ≤ F x a) ∧ ∑ a : D, F x a = 1
/-- Unfolding characterization of `IsSimplexValued`. -/
theorem isSimplexValued_iff (F : α → D → ℝ) :
    IsSimplexValued F ↔ ∀ x, (∀ a, 0 ≤ F x a) ∧ ∑ a : D, F x a = 1 := Iff.rfl
/-- Every entry of a simplex-valued function is at most `1`. -/
theorem IsSimplexValued.le_one {F : α → D → ℝ} (hF : IsSimplexValued F) (x : α) (a : D) :
    F x a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => (hF x).1 b) (Finset.mem_univ a)).trans_eq (hF x).2
/-- Every entry of a simplex-valued function lies in `[0, 1]`. -/
theorem IsSimplexValued.mem_Icc {F : α → D → ℝ} (hF : IsSimplexValued F) (x : α) (a : D) :
    F x a ∈ Set.Icc (0 : ℝ) 1 := ⟨(hF x).1 a, hF.le_one x a⟩
/-- Every discrete function's `Δ_D`-representation is simplex-valued. -/
theorem isSimplexValued_ofDiscreteFn [DecidableEq D] (f : α → D) :
    IsSimplexValued (ofDiscreteFn f) := fun x =>
  ⟨fun a => by
      rw [ofDiscreteFn_eq]
      split_ifs <;> norm_num,
    by simp [ofDiscreteFn_eq]⟩
/-- `constSimplexFn` is simplex-valued. -/
theorem isSimplexValued_constSimplexFn (α : Type*) [DecidableEq D] (d₀ : D) :
    IsSimplexValued (constSimplexFn α d₀) := isSimplexValued_ofDiscreteFn _
/-- Every dictator function is simplex-valued. -/
theorem isSimplexValued_dictatorFn [DecidableEq D] (R : ℕ) (j : Fin R) :
    IsSimplexValued (dictatorFn R j : (Fin R → D) → D → ℝ) := isSimplexValued_ofDiscreteFn _
/-- Multilinear extension of a `k`-ary payoff `P : (Fin k → D) → ℝ` to `(Fin k → D → ℝ)`
[Raghavendra2009Thesis, Section 7.2.2, p. 124]. -/
def payoffExt {k : ℕ} (P : (Fin k → D) → ℝ) (u : Fin k → D → ℝ) : ℝ :=
  ∑ σ : Fin k → D, P σ * ∏ r : Fin k, u r (σ r)
/-- Defining equation of `payoffExt`. -/
theorem payoffExt_eq {k : ℕ} (P : (Fin k → D) → ℝ) (u : Fin k → D → ℝ) :
    payoffExt P u = ∑ σ : Fin k → D, P σ * ∏ r : Fin k, u r (σ r) := by rw [payoffExt]
/-- The zero payoff has identically zero multilinear extension. -/
@[simp, scoped grind =] theorem payoffExt_zero {k : ℕ} (u : Fin k → D → ℝ) :
    payoffExt (0 : (Fin k → D) → ℝ) u = 0 := by simp [payoffExt_eq]
/-- Product weights over `Fin k → D` sum to `1` when each coordinate vector sums to `1`. -/
theorem sum_prod_eq_one {k : ℕ} {u : Fin k → D → ℝ} (hu : ∀ r, ∑ a : D, u r a = 1) :
    ∑ σ : Fin k → D, ∏ r : Fin k, u r (σ r) = 1 :=
  (Fintype.prod_sum u).symm.trans (Finset.prod_eq_one fun r _ => hu r)
/-- Constant payoffs evaluate to the same constant on simplex tuples. -/
theorem payoffExt_const {k : ℕ} (c : ℝ) {u : Fin k → D → ℝ} (hu : ∀ r, ∑ a : D, u r a = 1) :
    payoffExt (fun _ : Fin k → D => c) u = c := by
  rw [payoffExt_eq, ← Finset.mul_sum, sum_prod_eq_one hu, mul_one]
/-- On indicator vectors `e_{x r}`, `payoffExt P` recovers `P x`. -/
@[simp]
theorem payoffExt_indicator [DecidableEq D] {k : ℕ} (P : (Fin k → D) → ℝ) (x : Fin k → D) :
    payoffExt P (fun r a => if x r = a then 1 else 0) = P x := by
  rw [payoffExt_eq, Finset.sum_eq_single x]
  · simp
  · intro σ _ hσ
    have ⟨r, hr⟩ : ∃ r, x r ≠ σ r := by
      by_contra h
      push Not at h
      exact hσ (funext fun r => (h r).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), mul_zero]
  · exact fun h => absurd (Finset.mem_univ x) h
/-- On discrete representations `ofDiscreteFn f`, `payoffExt P` evaluates `P` directly. -/
@[simp]
theorem payoffExt_ofDiscreteFn [DecidableEq D] {k : ℕ} (P : (Fin k → D) → ℝ)
    (f : Fin k → α → D) (x : Fin k → α) :
    payoffExt P (fun r => ofDiscreteFn (f r) (x r)) = P (fun r => f r (x r)) := by
  rw [show (fun r => ofDiscreteFn (f r) (x r)) = fun r a => if f r (x r) = a then 1 else 0 from
    funext fun _ => funext fun _ => ofDiscreteFn_eq ..]
  exact payoffExt_indicator P (fun r => f r (x r))
/-- `payoffExt P u` preserves payoff bounds `[L, U]` on simplex tuples. -/
theorem payoffExt_mem_Icc {k : ℕ} {P : (Fin k → D) → ℝ} {L U : ℝ}
    (hP : ∀ σ, P σ ∈ Set.Icc L U) {u : Fin k → D → ℝ} (hu : IsSimplexValued u) :
    payoffExt P u ∈ Set.Icc L U := by
  have hnn (σ : Fin k → D) : 0 ≤ ∏ r : Fin k, u r (σ r) :=
    Finset.prod_nonneg fun r _ => (hu r).1 (σ r)
  have hsum : ∑ σ : Fin k → D, ∏ r : Fin k, u r (σ r) = 1 := sum_prod_eq_one fun r => (hu r).2
  rw [payoffExt_eq]
  refine ⟨?_, ?_⟩
  · calc L = ∑ σ : Fin k → D, L * ∏ r : Fin k, u r (σ r) := by rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hP σ).1 (hnn σ)
  · calc _ ≤ ∑ σ : Fin k → D, U * ∏ r : Fin k, u r (σ r) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (hP σ).2 (hnn σ)
      _ = U := by rw [← Finset.mul_sum, hsum, mul_one]
/-- Product multilinearity of `payoffExt`: expectation under an independent product distribution
passes inside each coordinate
[Raghavendra2009Thesis, Section 7.2.2, p. 124; Section 7.4.1, pp. 131--132]. -/
theorem expect_pi_payoffExt {k : ℕ} {β : Fin k → Type*} [∀ r, Fintype (β r)]
    (M : ∀ r, FinDist ℝ (β r)) (P : (Fin k → D) → ℝ) (g : ∀ r, β r → D → ℝ) :
    (FinDist.pi M).expect (fun y => payoffExt P fun r => g r (y r)) =
      payoffExt P (fun r a => (M r).expect fun b => g r b a) := by
  simp_rw [payoffExt_eq, FinDist.expect_sum, FinDist.expect_const_mul]
  exact Finset.sum_congr rfl fun σ _ =>
    congrArg (P σ * ·) (FinDist.expect_pi_prod M fun r b => g r b (σ r))
end SimplexPayoff
/-! ### 2. SDP marginal distributions and scope-consistent `α`-smooth probability spaces -/
section SdpDistributions
variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Single-variable marginal distribution `μ_i(a) = ‖b_{i, a}‖²` induced by a `BasicSdpSolution`
[Raghavendra2009Thesis, Section 7.3.1, p. 126]. -/
noncomputable def varDist (S : BasicSdpSolution I E) (i : V) : FinDist ℝ D where
  pmf a := ‖S.vec i a‖ ^ 2
  nonneg _ := sq_nonneg _
  sum_eq_one := S.sum_norm_sq_vec i
/-- Point mass formula for `varDist`. -/
@[simp, scoped grind =]
theorem varDist_pmf (S : BasicSdpSolution I E) (i : V) (a : D) :
    (varDist S i).pmf a = ‖S.vec i a‖ ^ 2 := by rw [varDist]
/-- `varDist` at a scoped variable equals the diagonal marginal of `S.localDist c`. -/
theorem varDist_pmf_eq_localPairProb (S : BasicSdpSolution I E)
    (c : Fin I.constraints.length) (r : Fin k) (a : D) :
    (varDist S ((I.constraints.get c).scope r)).pmf a = localPairProb (S.localDist c) r r a a := by
  rw [varDist_pmf, ← real_inner_self_eq_norm_sq, S.inner_eq_localPairProb c r r a a]
/-- Local constraint distribution `μ_c` as a `FinDist ℝ (Fin k → D)`. -/
noncomputable def localFinDist (S : BasicSdpSolution I E)
    (c : Fin I.constraints.length) : FinDist ℝ (Fin k → D) where
  pmf := S.localDist c
  nonneg := S.localDist_nonneg c
  sum_eq_one := S.localDist_sum_eq_one c
/-- Point mass formula for `localFinDist`. -/
@[simp, scoped grind =]
theorem localFinDist_pmf (S : BasicSdpSolution I E) (c : Fin I.constraints.length)
    (x : Fin k → D) : (localFinDist S c).pmf x = S.localDist c x := by rw [localFinDist]
/-- Expectation of a function depending only on coordinate `r` under `localFinDist S c` equals its
expectation under `varDist S (scope r)`. -/
theorem expect_localFinDist_coord (S : BasicSdpSolution I E) (c : Fin I.constraints.length)
    (r : Fin k) (f : D → ℝ) :
    (localFinDist S c).expect (fun x => f (x r)) =
      (varDist S ((I.constraints.get c).scope r)).expect f := by
  classical
  simp only [FinDist.expect, varDist_pmf_eq_localPairProb, localPairProb_def, localFinDist_pmf,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [and_self, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- For an `α`-smooth SDP solution, every variable occurring in a constraint has every domain atom
weighted by at least `α`. -/
theorem alpha_le_varDist_scope {S : BasicSdpSolution I E} {α : ℝ} (hα : S.IsAlphaSmooth α)
    (c : Fin I.constraints.length) (r : Fin k) (a : D) :
    α ≤ (varDist S ((I.constraints.get c).scope r)).pmf a := by
  classical
  rw [varDist_pmf_eq_localPairProb, localPairProb_def]
  have hcons : IsScopeConsistent (I.constraints.get c).scope (fun _ => a) :=
    (isScopeConsistent_iff _ _).mpr fun _ _ _ => rfl
  refine ((S.isAlphaSmooth_iff α).mp hα c (fun _ => a) hcons).trans ?_
  simpa only [and_self, ↓reduceIte] using Finset.single_le_sum (f := fun x : Fin k → D =>
    if x r = a ∧ x r = a then S.localDist c x else 0) (fun x _ => by
      split_ifs
      · exact S.localDist_nonneg c x
      · exact le_rfl) (Finset.mem_univ (fun _ => a))
/-- Subtype of local tuples consistent with constraint `c`'s scope. -/
abbrev ScopeTuple (I : WeightedGCSP V D k) (c : Fin I.constraints.length) : Type _ :=
  {x : Fin k → D // ∀ r s : Fin k, (I.constraints.get c).scope r = (I.constraints.get c).scope s →
    x r = x s}
/-- The scope-consistent local probability space `Ω_c` of an `α`-smooth `BasicSdpSolution`,
whose actual minimum atom (`FiniteProbSpace.minAtom`) is bounded below by `α`
[Raghavendra2009Thesis, Section 7.4.1, proof of Lemma 7.4.4, p. 133]. -/
noncomputable def localProbSpace [DecidableEq V] [DecidableEq D] (S : BasicSdpSolution I E)
    {α : ℝ} (hα0 : 0 < α) (hα : S.IsAlphaSmooth α) (c : Fin I.constraints.length) :
    FiniteProbSpace (ScopeTuple I c) where
  dist :=
    { pmf := fun x => S.localDist c x.val
      nonneg := fun x => S.localDist_nonneg c x.val
      sum_eq_one := by
        have h0 : ∑ x : {x : Fin k → D // ¬ ∀ r s : Fin k,
            (I.constraints.get c).scope r = (I.constraints.get c).scope s → x r = x s},
            S.localDist c x.val = 0 :=
          Finset.sum_eq_zero fun x _ => S.localDist_eq_zero_of_not_isScopeConsistent c
            (by simpa [isScopeConsistent_iff] using x.property)
        linarith [Fintype.sum_subtype_add_sum_subtype
          (fun x : Fin k → D => ∀ r s : Fin k,
            (I.constraints.get c).scope r = (I.constraints.get c).scope s → x r = x s)
          (fun x => S.localDist c x), S.localDist_sum_eq_one c] }
  pmf_pos x := hα0.trans_le <|
    (S.isAlphaSmooth_iff α).mp hα c x.val ((isScopeConsistent_iff _ _).mpr x.property)
/-- Point mass formula for `localProbSpace`. -/
@[simp, scoped grind =] theorem localProbSpace_pmf [DecidableEq V] [DecidableEq D]
    (S : BasicSdpSolution I E) {α : ℝ} (hα0 : 0 < α) (hα : S.IsAlphaSmooth α)
    (c : Fin I.constraints.length) (x : ScopeTuple I c) :
    (localProbSpace S hα0 hα c).dist.pmf x = S.localDist c x.val := by rw [localProbSpace]
/-- Minimum atom lower bound for `localProbSpace`. -/
theorem alpha_le_localProbSpace_minAtom [DecidableEq V] [DecidableEq D]
    (S : BasicSdpSolution I E) {α : ℝ} (hα0 : 0 < α) (hα : S.IsAlphaSmooth α)
    (c : Fin I.constraints.length) : α ≤ (localProbSpace S hα0 hα c).minAtom :=
  Finset.le_inf' _ _ fun x _ =>
    (S.isAlphaSmooth_iff α).mp hα c x.val ((isScopeConsistent_iff _ _).mpr x.property)
scoped grind_pattern alpha_le_localProbSpace_minAtom => (localProbSpace S hα0 hα c).minAtom
/-- Expectations on `localProbSpace` agree with expectations on `localFinDist`. -/
theorem expect_localProbSpace [DecidableEq V] [DecidableEq D] (S : BasicSdpSolution I E) {α : ℝ}
    (hα0 : 0 < α) (hα : S.IsAlphaSmooth α) (c : Fin I.constraints.length) (g : (Fin k → D) → ℝ) :
    (localProbSpace S hα0 hα c).dist.expect (fun x => g x.val) = (localFinDist S c).expect g := by
  simp only [FinDist.expect, localProbSpace_pmf, localFinDist_pmf]
  have h0 : ∑ x : {x : Fin k → D // ¬ ∀ r s : Fin k,
      (I.constraints.get c).scope r = (I.constraints.get c).scope s → x r = x s},
      S.localDist c x.val * g x.val = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [S.localDist_eq_zero_of_not_isScopeConsistent c
        (by simpa [isScopeConsistent_iff] using x.property), zero_mul]
  linarith [Fintype.sum_subtype_add_sum_subtype
    (fun x : Fin k → D => ∀ r s : Fin k,
      (I.constraints.get c).scope r = (I.constraints.get c).scope s → x r = x s)
    (fun x => S.localDist c x * g x)]
/-- Coordinate marginal expectation on `localProbSpace` matches `varDist`. -/
@[simp] theorem expect_localProbSpace_coord [DecidableEq V] [DecidableEq D]
    (S : BasicSdpSolution I E) {α : ℝ} (hα0 : 0 < α) (hα : S.IsAlphaSmooth α)
    (c : Fin I.constraints.length) (r : Fin k) (f : D → ℝ) :
    (localProbSpace S hα0 hα c).dist.expect (fun x => f (x.val r)) =
      (varDist S ((I.constraints.get c).scope r)).expect f :=
  (expect_localProbSpace S hα0 hα c fun x => f (x r)).trans (expect_localFinDist_coord S c r f)
/-- The single-variable `FiniteProbSpace` `Ω_{s_r}` induced by an `α`-smooth `BasicSdpSolution`
at position `r` of constraint `c` [Raghavendra2009Thesis, Section 7.3.1, p. 126]. -/
noncomputable def scopeVarProbSpace (S : BasicSdpSolution I E) {α : ℝ} (hα0 : 0 < α)
    (hα : S.IsAlphaSmooth α) (c : Fin I.constraints.length) (r : Fin k) :
    FiniteProbSpace D where
  dist := varDist S ((I.constraints.get c).scope r)
  pmf_pos a := hα0.trans_le (alpha_le_varDist_scope hα c r a)
/-- Underlying distribution of `scopeVarProbSpace`. -/
@[simp, scoped grind =] theorem scopeVarProbSpace_dist (S : BasicSdpSolution I E) {α : ℝ}
    (hα0 : 0 < α) (hα : S.IsAlphaSmooth α) (c : Fin I.constraints.length) (r : Fin k) :
    (scopeVarProbSpace S hα0 hα c r).dist = varDist S ((I.constraints.get c).scope r) := by
  rw [scopeVarProbSpace]
/-- Minimum atom lower bound for `scopeVarProbSpace`. -/
theorem alpha_le_scopeVarProbSpace_minAtom (S : BasicSdpSolution I E) {α : ℝ} (hα0 : 0 < α)
    (hα : S.IsAlphaSmooth α) (c : Fin I.constraints.length) (r : Fin k) :
    α ≤ (scopeVarProbSpace S hα0 hα c r).minAtom :=
  Finset.le_inf' _ _ fun a _ => alpha_le_varDist_scope hα c r a
scoped grind_pattern alpha_le_scopeVarProbSpace_minAtom => (scopeVarProbSpace S hα0 hα c r).minAtom
end SdpDistributions
/-! ### 3. Coordinate resampling kernel and equivalence with `ProductSpace.noiseOp` -/
section NoiseKernel
variable {D : Type*} [Fintype D]
/-- Single-coordinate `ε`-resampling distribution: keep `a` with probability `1 - ε`, otherwise
draw from `μ` [Raghavendra2009Thesis, Section 7.3.1, p. 126]. -/
noncomputable def noiseStepDist (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a : D) : FinDist ℝ D where
  pmf b := open Classical in (if b = a then 1 - ε else 0) + ε * μ.pmf b
  nonneg b := by
    classical
    refine add_nonneg ?_ (mul_nonneg hε0 (μ.nonneg b))
    split_ifs <;> linarith
  sum_eq_one := by
    classical
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_eq_one]
/-- Point mass formula for `noiseStepDist`. -/
@[simp, scoped grind =]
theorem noiseStepDist_pmf [DecidableEq D] (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a b : D) :
    (noiseStepDist μ ε hε0 hε1 a).pmf b = (if b = a then 1 - ε else 0) + ε * μ.pmf b := by
  classical
  simp only [noiseStepDist]
  split_ifs <;> rfl
/-- Expectation under `noiseStepDist`: `(1 - ε) * g a + ε * μ.expect g`. -/
theorem expect_noiseStepDist (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a : D) (g : D → ℝ) :
    (noiseStepDist μ ε hε0 hε1 a).expect g = (1 - ε) * g a + ε * μ.expect g := by
  classical
  simp only [FinDist.expect, noiseStepDist_pmf, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
/-- Product `ε`-resampling distribution on `Fin R → D`. -/
noncomputable def noiseCubeDist (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (x : Fin R → D) : FinDist ℝ (Fin R → D) :=
  FinDist.pi fun j => noiseStepDist μ ε hε0 hε1 (x j)
/-- Defining equation of `noiseCubeDist`. -/
theorem noiseCubeDist_eq (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (x : Fin R → D) :
    noiseCubeDist μ ε hε0 hε1 x = FinDist.pi fun j => noiseStepDist μ ε hε0 hε1 (x j) := by
  rw [noiseCubeDist]
/-- Point mass formula for `noiseCubeDist`. -/
theorem noiseCubeDist_pmf [DecidableEq D] (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (x y : Fin R → D) :
    (noiseCubeDist μ ε hε0 hε1 x).pmf y =
      ∏ j : Fin R, ((if y j = x j then 1 - ε else 0) + ε * μ.pmf (y j)) := by
  simp [noiseCubeDist_eq]
/-- Resampling noise operator `(T_{1-ε} F)(x, a) = E_{y ~ noiseCubeDist}[F y a]`. -/
noncomputable def resampNoiseOp (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (F : (Fin R → D) → D → ℝ) (x : Fin R → D) (a : D) : ℝ :=
  (noiseCubeDist μ ε hε0 hε1 x).expect fun y => F y a
/-- Defining equation of `resampNoiseOp`. -/
theorem resampNoiseOp_eq (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (F : (Fin R → D) → D → ℝ) (x : Fin R → D) (a : D) :
    resampNoiseOp μ ε hε0 hε1 F x a = (noiseCubeDist μ ε hε0 hε1 x).expect fun y => F y a := by
  rw [resampNoiseOp]
/-- `resampNoiseOp` preserves simplex-valued functions. -/
theorem isSimplexValued_resampNoiseOp (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} {F : (Fin R → D) → D → ℝ} (hF : IsSimplexValued F) :
    IsSimplexValued (resampNoiseOp μ ε hε0 hε1 F) := fun x =>
  ⟨fun a => (noiseCubeDist μ ε hε0 hε1 x).expect_nonneg fun y => (hF y).1 a, by
    simp only [resampNoiseOp_eq, ← FinDist.expect_sum]
    simpa [FinDist.expect_const] using (noiseCubeDist μ ε hε0 hε1 x).expect_congr fun y => (hF y).2⟩
/-- Stationary marginal invariance: averaging `noiseStepDist μ ε a` over `a ~ μ` recovers `μ`. -/
theorem expect_expect_noiseStepDist (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (g : D → ℝ) : μ.expect (fun a => (noiseStepDist μ ε hε0 hε1 a).expect g) = μ.expect g := by
  simp_rw [expect_noiseStepDist]
  rw [FinDist.expect_add, FinDist.expect_const_mul, FinDist.expect_const]
  ring
private theorem expect_pi_replace_indep {R : ℕ} (μ : FinDist ℝ D) (T : Finset (Fin R))
    (D₁ : ∀ _ : {j : Fin R // j ∈ T}, FinDist ℝ D) (f : (Fin R → D) → ℝ) (x : Fin R → D) :
    (FinDist.pi fun j : Fin R => if hj : j ∈ T then D₁ ⟨j, hj⟩ else μ).expect
        (fun y => f fun j => if j ∈ T then x j else y j) =
      (FinDist.pi fun _ : {j : Fin R // j ∉ T} => μ).expect fun y₂ =>
        f ((Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => D)).symm
          (fun j => x j.val, y₂)) := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : Fin R => j ∈ T) (fun _ => D)
  have hg_eq (y₁ : ∀ j : {j : Fin R // j ∈ T}, D) (y₂ : ∀ j : {j : Fin R // j ∉ T}, D) :
      f (fun j => if j ∈ T then x j else e.symm (y₁, y₂) j) =
        f (e.symm (fun j => x j.val, y₂)) :=
    congrArg f (funext fun j => by by_cases hj : j ∈ T <;> simp [e, hj])
  rw [FinDist.expect, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have hpmf (p : (∀ j : {j : Fin R // j ∈ T}, D) × (∀ j : {j : Fin R // j ∉ T}, D)) :
      (FinDist.pi fun j : Fin R => if hj : j ∈ T then D₁ ⟨j, hj⟩ else μ).pmf (e.symm p) =
        (FinDist.pi D₁).pmf p.1 * (FinDist.pi fun _ : {j : Fin R // j ∉ T} => μ).pmf p.2 := by
    simp only [FinDist.pi_pmf]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ T)]
    congr 1
    · exact Finset.prod_congr (Finset.ext fun _ => by simp) fun j _ => by simp [e, j.property]
    · exact Finset.prod_congr (Finset.ext fun _ => by simp) fun j _ => by simp [e, j.property]
  simp_rw [hpmf, hg_eq, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [← Finset.sum_mul, (FinDist.pi D₁).sum_eq_one, one_mul]
private theorem sum_cond_ite_eq {R : ℕ} [DecidableEq D] (μ : FinDist ℝ D) (T : Finset (Fin R))
    (f : (Fin R → D) → ℝ) (x : Fin R → D) :
    (∑ y : Fin R → D, (∏ j ∈ T, if y j = x j then (1 : ℝ) else 0) *
        (∏ j ∈ univ \ T, μ.pmf (y j)) * f y) =
      (FinDist.pi fun _ : Fin R => μ).expect fun y => f fun j => if j ∈ T then x j else y j := by
  have h1 (y : Fin R → D) :
      (∏ j ∈ T, if y j = x j then (1 : ℝ) else 0) * (∏ j ∈ univ \ T, μ.pmf (y j)) * f y =
        (FinDist.pi fun j : Fin R => if hj : j ∈ T then FinDist.point (x j) else μ).pmf y *
          f (fun j => if j ∈ T then x j else y j) := by
    have hpmf : (∏ j ∈ T, if y j = x j then (1 : ℝ) else 0) * (∏ j ∈ univ \ T, μ.pmf (y j)) =
        (FinDist.pi fun j : Fin R => if hj : j ∈ T then FinDist.point (x j) else μ).pmf y := by
      rw [FinDist.pi_pmf, ← Finset.prod_mul_prod_compl T, Finset.compl_eq_univ_sdiff]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => by simp [hj, FinDist.point_pmf]
      · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
    rw [← hpmf]
    by_cases hT : ∀ j ∈ T, y j = x j
    · congr 1
      exact congrArg f (funext fun j => by by_cases hj : j ∈ T <;> simp [hj, hT])
    · push Not at hT
      obtain ⟨j₀, hj₀, hne⟩ := hT
      rw [Finset.prod_eq_zero hj₀ (by simp [hne]), zero_mul, zero_mul, zero_mul]
  simp_rw [h1]
  rw [← FinDist.expect, expect_pi_replace_indep μ T (fun j => FinDist.point (x j.val)) f x]
  simpa only [dite_eq_ite, ite_self] using
    (expect_pi_replace_indep μ T (fun _ => μ) f x).symm
/-- **Resampling equivalence**: averaging under `noiseCubeDist μ ε` agrees identically with
`ProductSpace.noiseOp` at correlation `1 - ε`. -/
theorem expect_noiseCubeDist_eq_noiseOp (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {R : ℕ} (f : (Fin R → D) → ℝ) (x : Fin R → D) :
    (noiseCubeDist μ ε hε0 hε1 x).expect f =
      noiseOp (fun _ : Fin R => μ) (1 - ε) f x := by
  classical
  rw [FinDist.expect, noiseOp_eq_resampling]
  simp_rw [noiseCubeDist_pmf, Finset.prod_add, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hterm (y : Fin R → D) :
      (∏ j ∈ T, if y j = x j then 1 - ε else 0) * (∏ j ∈ univ \ T, ε * μ.pmf (y j)) * f y =
        (1 - ε) ^ T.card * (1 - (1 - ε)) ^ (univ \ T).card *
          ((∏ j ∈ T, if y j = x j then (1 : ℝ) else 0) *
            (∏ j ∈ univ \ T, μ.pmf (y j)) * f y) := by
    have h1 : (∏ j ∈ T, if y j = x j then 1 - ε else 0) =
        (1 - ε) ^ T.card * ∏ j ∈ T, if y j = x j then (1 : ℝ) else 0 := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, sub_sub_cancel]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cond_ite_eq]
  rfl
/-- `resampNoiseOp` agrees with `ProductSpace.noiseOp` on any `FinDist ℝ D`. -/
theorem resampNoiseOp_eq_noiseOp (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (F : (Fin R → D) → D → ℝ) (x : Fin R → D) (a : D) :
    resampNoiseOp μ ε hε0 hε1 F x a =
      noiseOp (fun _ : Fin R => μ) (1 - ε) (fun y => F y a) x :=
  expect_noiseCubeDist_eq_noiseOp μ ε hε0 hε1 (fun y => F y a) x
/-- Stationary invariance of `noiseCubeDist` under `FinDist.pi (fun _ => μ)`. -/
theorem expect_pi_expect_noiseCubeDist (μ : FinDist ℝ D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (f : (Fin R → D) → ℝ) :
    (FinDist.pi fun _ : Fin R => μ).expect (fun x => (noiseCubeDist μ ε hε0 hε1 x).expect f) =
      (FinDist.pi fun _ : Fin R => μ).expect f := by
  classical
  simp only [FinDist.expect, noiseCubeDist_pmf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hswap : (∑ x : Fin R → D, (FinDist.pi fun _ : Fin R => μ).pmf x *
        ((∏ j : Fin R, ((if y j = x j then 1 - ε else 0) + ε * μ.pmf (y j))) * f y)) =
      (∑ x : Fin R → D, ∏ j : Fin R,
        μ.pmf (x j) * ((if y j = x j then 1 - ε else 0) + ε * μ.pmf (y j))) * f y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FinDist.pi_pmf, ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hswap, ← Fintype.prod_sum (fun j a =>
    μ.pmf a * ((if y j = a then 1 - ε else 0) + ε * μ.pmf (y j))), FinDist.pi_pmf]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
  ring
private theorem expect_pi_comp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {R : ℕ}
    (M : Fin R → FinDist ℝ α) (N : Fin R → FinDist ℝ β) (proj : α → β)
    (hpush : ∀ j b, (M j).expect (fun a => if proj a = b then (1 : ℝ) else 0) = (N j).pmf b)
    (g : (Fin R → β) → ℝ) :
    (FinDist.pi M).expect (fun ω => g fun j => proj (ω j)) = (FinDist.pi N).expect g := by
  have hexp (ω : Fin R → α) : g (fun j => proj (ω j)) =
      ∑ x : Fin R → β, g x * ∏ j : Fin R, if proj (ω j) = x j then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (fun j => proj (ω j)) (fun x _ hx => by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      rw [Finset.prod_eq_zero (mem_univ j) (by simp [hj.symm]), mul_zero]) (by simp)]
    simp
  simp_rw [hexp, FinDist.expect_sum, FinDist.expect_const_mul]
  rw [FinDist.expect]
  exact Finset.sum_congr rfl fun x _ => by
    rw [FinDist.expect_pi_prod M fun j a => if proj a = x j then (1 : ℝ) else 0, FinDist.pi_pmf,
      mul_comm]
    exact congrArg (· * g x) (Finset.prod_congr rfl fun j _ => hpush j (x j))
end NoiseKernel
/-! ### 4. Raghavendra's dictator test `DICT^ε_{V, μ}` and completeness (Section 7.3) -/
section DictatorTestDef
variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Per-constraint expected payoff of `DICT^ε_{V, μ}` on `F : (Fin R → D) → D → ℝ`
[Raghavendra2009Thesis, Section 7.3.1, pp. 126--127]. -/
noncomputable def dictatorTestConstraint (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (R : ℕ) (c : Fin I.constraints.length) (F : (Fin R → D) → D → ℝ) : ℝ :=
  (FinDist.pi fun _ : Fin R => localFinDist S c).expect fun z =>
    (FinDist.pi fun r : Fin k =>
      noiseCubeDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 fun j => z j r).expect
      fun z' => payoffExt (I.constraints.get c).payoff fun r => F (z' r)
/-- Defining equation of `dictatorTestConstraint`. -/
theorem dictatorTestConstraint_eq (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R : ℕ) (c : Fin I.constraints.length) (F : (Fin R → D) → D → ℝ) :
    dictatorTestConstraint S ε hε0 hε1 R c F =
      (FinDist.pi fun _ : Fin R => localFinDist S c).expect fun z =>
        (FinDist.pi fun r : Fin k =>
          noiseCubeDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 fun j => z j r).expect
          fun z' => payoffExt (I.constraints.get c).payoff fun r => F (z' r) := by
  rw [dictatorTestConstraint]
/-- **Raghavendra's finite-domain dictator test** `DICT^ε_{V, μ}(F)` weighted over all constraints
of `I` [Raghavendra2009Thesis, Section 7.3.1 and Definition 7.3.1, pp. 126--127]. -/
noncomputable def dictatorTest (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R : ℕ) (F : (Fin R → D) → D → ℝ) : ℝ :=
  ∑ c : Fin I.constraints.length,
    (I.constraints.get c).weight * dictatorTestConstraint S ε hε0 hε1 R c F
/-- Defining equation of `dictatorTest`. -/
theorem dictatorTest_eq (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R : ℕ) (F : (Fin R → D) → D → ℝ) :
    dictatorTest S ε hε0 hε1 R F = ∑ c : Fin I.constraints.length,
      (I.constraints.get c).weight * dictatorTestConstraint S ε hε0 hε1 R c F := by
  rw [dictatorTest]
/-- **Arithmetization of `DICT^ε_{V, μ}`**
[Raghavendra2009Thesis, Section 7.4.1, pp. 131--132, Eq. (7.7)]:
independent coordinate perturbations push inside `payoffExt` as `resampNoiseOp`. -/
theorem dictatorTestConstraint_eq_resamp (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (R : ℕ) (c : Fin I.constraints.length) (F : (Fin R → D) → D → ℝ) :
    dictatorTestConstraint S ε hε0 hε1 R c F =
      (FinDist.pi fun _ : Fin R => localFinDist S c).expect fun z =>
        payoffExt (I.constraints.get c).payoff fun r =>
          resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 F fun j => z j r := by
  rw [dictatorTestConstraint_eq]
  refine (FinDist.pi _).expect_congr fun z => ?_
  rw [expect_pi_payoffExt]
  rfl
/-- Per-constraint dictator test payoffs stay inside `[L, U]` for simplex-valued `F`. -/
theorem dictatorTestConstraint_mem_Icc (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (R : ℕ) (c : Fin I.constraints.length) {L U : ℝ}
    (hb : ∀ x, (I.constraints.get c).payoff x ∈ Set.Icc L U)
    {F : (Fin R → D) → D → ℝ} (hF : IsSimplexValued F) :
    dictatorTestConstraint S ε hε0 hε1 R c F ∈ Set.Icc L U := by
  rw [dictatorTestConstraint_eq_resamp]
  have hpt (z : Fin R → Fin k → D) :
      payoffExt (I.constraints.get c).payoff (fun r =>
        resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 F fun j => z j r) ∈
        Set.Icc L U :=
    payoffExt_mem_Icc hb fun r =>
      isSimplexValued_resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 hF
        (fun j => z j r)
  exact ⟨(FinDist.expect_const _ L).symm.trans_le ((FinDist.pi _).expect_mono fun z => (hpt z).1),
    ((FinDist.pi _).expect_mono fun z => (hpt z).2).trans_eq (FinDist.expect_const _ U)⟩
/-- Global range bound for `dictatorTest` on simplex-valued `F`. -/
theorem dictatorTest_mem_Icc (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R : ℕ) {L U : ℝ} (hw : I.NonnegWeights) (hb : I.PayoffBounded L U)
    {F : (Fin R → D) → D → ℝ} (hF : IsSimplexValued F) :
    dictatorTest S ε hε0 hε1 R F ∈ Set.Icc (I.totalWeight * L) (I.totalWeight * U) := by
  rw [dictatorTest_eq, WeightedGCSP.totalWeight_eq_sum_fin, Finset.sum_mul, Finset.sum_mul]
  refine ⟨Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
      (dictatorTestConstraint_mem_Icc S ε hε0 hε1 R c
        ((I.payoffBounded_iff_get L U).mp hb c) hF).1 (I.nonnegWeights_iff_get.mp hw c),
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
      (dictatorTestConstraint_mem_Icc S ε hε0 hε1 R c
        ((I.payoffBounded_iff_get L U).mp hb c) hF).2 (I.nonnegWeights_iff_get.mp hw c)⟩
/-- Exact formula for `dictatorTestConstraint` on the `j`-th dictator function: depends only on the
single-coordinate marginal `localFinDist S c`, independent of `j` and `R`. -/
theorem dictatorTestConstraint_dictatorFn [DecidableEq D] (S : BasicSdpSolution I E) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℕ} (j : Fin R) (c : Fin I.constraints.length) :
    dictatorTestConstraint S ε hε0 hε1 R c (dictatorFn R j) =
      (localFinDist S c).expect fun x =>
        (FinDist.pi fun r : Fin k =>
          noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (x r)).expect
          (I.constraints.get c).payoff := by
  rw [dictatorTestConstraint_eq_resamp]
  have hcoord (z : Fin R → Fin k → D) (r : Fin k) (a : D) :
      resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (dictatorFn R j)
        (fun i => z i r) a =
        (noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (z j r)).pmf a := by
    rw [resampNoiseOp_eq, noiseCubeDist_eq]
    simp_rw [dictatorFn_eq]
    rw [FinDist.expect_pi_eval
      (fun i : Fin R => noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (z i r))
      j (fun b => if b = a then (1 : ℝ) else 0), FinDist.expect]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hstep (z : Fin R → Fin k → D) :
      payoffExt (I.constraints.get c).payoff (fun r =>
        resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (dictatorFn R j)
          (fun i => z i r)) =
        (FinDist.pi fun r : Fin k =>
          noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (z j r)).expect
          (I.constraints.get c).payoff := by
    simp_rw [payoffExt_eq, hcoord, FinDist.expect, FinDist.pi_pmf, mul_comm]
  simp_rw [hstep]
  simpa using FinDist.expect_pi_eval (fun _ : Fin R => localFinDist S c) j
    (fun x : Fin k → D => (FinDist.pi fun r : Fin k =>
      noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (x r)).expect
      (I.constraints.get c).payoff)
/-- Every dictator coordinate `j : Fin R` achieves the exact same `dictatorTest` value. -/
theorem dictatorTest_dictatorFn_indep [DecidableEq D] (S : BasicSdpSolution I E) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R₁ R₂ : ℕ} (j₁ : Fin R₁) (j₂ : Fin R₂) :
    dictatorTest S ε hε0 hε1 R₁ (dictatorFn R₁ j₁) =
      dictatorTest S ε hε0 hε1 R₂ (dictatorFn R₂ j₂) := by
  simp_rw [dictatorTest_eq, dictatorTestConstraint_dictatorFn]
private theorem abs_dictatorTestConstraint_dictatorFn_sub_le [DecidableEq D]
    (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℕ} (j : Fin R)
    (c : Fin I.constraints.length) {L U : ℝ}
    (hb : ∀ x, (I.constraints.get c).payoff x ∈ Set.Icc L U) :
    |dictatorTestConstraint S ε hε0 hε1 R c (dictatorFn R j) -
      (localFinDist S c).expect (I.constraints.get c).payoff| ≤ (k : ℝ) * ε * (U - L) := by
  rw [dictatorTestConstraint_dictatorFn, ← FinDist.expect_sub]
  have hL_le_U : L ≤ U := by
    obtain ⟨x₀⟩ := (localFinDist S c).nonempty
    exact (hb x₀).1.trans (hb x₀).2
  have hpt (x : Fin k → D) :
      |(FinDist.pi fun r : Fin k =>
          noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (x r)).expect
          (I.constraints.get c).payoff - (I.constraints.get c).payoff x| ≤
        (k : ℝ) * ε * (U - L) := by
    let M := FinDist.pi fun r : Fin k =>
      noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (x r)
    have hpmf_ge : (1 - ε) ^ k ≤ M.pmf x := by
      rw [FinDist.pi_pmf, show (1 - ε) ^ k = ∏ _ : Fin k, (1 - ε) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hε1) fun r _ => ?_
      rw [noiseStepDist_pmf, ite_eq_left rfl]
      linarith [mul_nonneg hε0 ((varDist S ((I.constraints.get c).scope r)).nonneg (x r))]
    have hsum_rem : ∑ y ∈ univ.erase x, M.pmf y = 1 - M.pmf x :=
      eq_sub_of_add_eq (Finset.sum_erase_add univ M.pmf (Finset.mem_univ x) ▸ M.sum_eq_one)
    have hdiff : M.expect (I.constraints.get c).payoff - (I.constraints.get c).payoff x =
        ∑ y ∈ univ.erase x, M.pmf y * ((I.constraints.get c).payoff y -
          (I.constraints.get c).payoff x) := by
      rw [FinDist.expect, ← Finset.add_sum_erase univ _ (Finset.mem_univ x)]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_rem]
      ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y ∈ univ.erase x, |M.pmf y * ((I.constraints.get c).payoff y -
            (I.constraints.get c).payoff x)|
        ≤ ∑ y ∈ univ.erase x, M.pmf y * (U - L) := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (M.nonneg y)]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr
            ⟨by linarith [(hb y).1, (hb x).2], by linarith [(hb y).2, (hb x).1]⟩) (M.nonneg y)
      _ = (1 - M.pmf x) * (U - L) := by rw [← Finset.sum_mul, hsum_rem]
      _ ≤ (k : ℝ) * ε * (U - L) := mul_le_mul_of_nonneg_right
          (by linarith [one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - ε) k])
          (sub_nonneg.mpr hL_le_U)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : Fin k → D, |(localFinDist S c).pmf x *
          ((FinDist.pi fun r : Fin k =>
            noiseStepDist (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 (x r)).expect
            (I.constraints.get c).payoff - (I.constraints.get c).payoff x)|
      ≤ ∑ x : Fin k → D, (localFinDist S c).pmf x * ((k : ℝ) * ε * (U - L)) :=
        Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg ((localFinDist S c).nonneg x)]
          exact mul_le_mul_of_nonneg_left (hpt x) ((localFinDist S c).nonneg x)
    _ = (k : ℝ) * ε * (U - L) := by rw [← Finset.sum_mul, (localFinDist S c).sum_eq_one, one_mul]
/-- **Completeness of `DICT^ε_{V, μ}`**
[Raghavendra2009Thesis, Section 7.3.2, Lemma 7.4.2, p. 127]:
every dictator function achieves expected payoff at least `S.obj - k * ε * (U - L) * I.totalWeight`
(yielding `S.obj - 2 * ε * k` for normalized `[-1, 1]`-bounded instances). -/
theorem le_dictatorTest_dictatorFn [DecidableEq D] (S : BasicSdpSolution I E) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℕ} (j : Fin R) {L U : ℝ} (hw : I.NonnegWeights)
    (hb : I.PayoffBounded L U) :
    S.obj - (k : ℝ) * ε * (U - L) * I.totalWeight ≤
      dictatorTest S ε hε0 hε1 R (dictatorFn R j) := by
  have hdiff : |dictatorTest S ε hε0 hε1 R (dictatorFn R j) - S.obj| ≤
      (k : ℝ) * ε * (U - L) * I.totalWeight := by
    rw [dictatorTest_eq, S.obj_def, ← Finset.sum_sub_distrib, WeightedGCSP.totalWeight_eq_sum_fin,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (I.nonnegWeights_iff_get.mp hw c),
      mul_comm _ (I.constraints.get c).weight]
    exact mul_le_mul_of_nonneg_left (abs_dictatorTestConstraint_dictatorFn_sub_le S ε hε0 hε1 j c
      ((I.payoffBounded_iff_get L U).mp hb c)) (I.nonnegWeights_iff_get.mp hw c)
  linarith [(abs_le.mp hdiff).1]
/-- **Smoothed dictator-test completeness** combining `BasicSdpSolution.smooth`
(Section 7.2.4, Lemma 7.4.1, pp. 125--126) and `le_dictatorTest_dictatorFn`
(Section 7.3.2, Lemma 7.4.2, p. 127) [Raghavendra2009Thesis]. -/
theorem dictatorTest_smooth_dictatorFn [Fintype V] [Nonempty D] [DecidableEq D]
    (S : BasicSdpSolution I E) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α * (Fintype.card D : ℝ) ^ k ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R : ℕ} (j : Fin R) {L U : ℝ} (hw : I.NonnegWeights)
    (hb : I.PayoffBounded L U) :
    S.obj - (α * (Fintype.card D : ℝ) ^ k + (k : ℝ) * ε) * (U - L) * I.totalWeight ≤
      dictatorTest (S.smooth hα0 hα1) ε hε0 hε1 R (dictatorFn R j) := by
  have hs := (abs_le.mp (S.abs_smooth_obj_sub_le hα0 hα1 hw hb)).1
  have hc := le_dictatorTest_dictatorFn (S.smooth hα0 hα1) ε hε0 hε1 j hw hb
  linarith
/-- Lift any `BasicSdpSolution` to an `α`-smooth solution in `EuclideanSpace ℝ (Option (V × D))`
with objective loss at most `α * |D|^k * (U - L) * I.totalWeight`. -/
theorem exists_smooth_euclidean_sdp [Fintype V] [Nonempty D] (S : BasicSdpSolution I E)
    {α L U : ℝ} (hα0 : 0 ≤ α) (hα1 : α * (Fintype.card D : ℝ) ^ k ≤ 1)
    (hw : I.NonnegWeights) (hb : I.PayoffBounded L U) :
    ∃ S' : BasicSdpSolution I (EuclideanSpace ℝ (Option (V × D))),
      S'.IsAlphaSmooth α ∧
      S.obj - α * (Fintype.card D : ℝ) ^ k * (U - L) * I.totalWeight ≤ S'.obj := by
  obtain ⟨S', hS'⟩ := (S.smooth hα0 hα1).toGram.exists_vectorSolution
  have hld : S'.localDist = (S.smooth hα0 hα1).localDist := by
    simpa only [BasicSdpSolution.toGram_localDist] using
      congrArg BasicSdpGramSolution.localDist hS'
  have hobj : S'.obj = (S.smooth hα0 hα1).obj := by
    simpa only [BasicSdpSolution.toGram_obj] using congrArg BasicSdpGramSolution.obj hS'
  have hsm : S'.IsAlphaSmooth α := (BasicSdpSolution.isAlphaSmooth_iff S' α).mpr fun c x hx =>
    hld ▸ (BasicSdpSolution.isAlphaSmooth_iff (S.smooth hα0 hα1) α).mp
      (S.smooth_isAlphaSmooth hα0 hα1) c x hx
  have hloss := (abs_le.mp (S.abs_smooth_obj_sub_le hα0 hα1 hw hb)).1
  exact ⟨S', hsm, by linarith⟩
end DictatorTestDef
/-! ### 5. Relative coordinate influences, `(β, τ, ε)`-quasirandomness, and soundness -/
section Quasirandomness
variable {V D : Type*} [Fintype D] {k : ℕ} {I : WeightedGCSP V D k}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Coordinatewise vector-valued coordinate influence
`Inf_ℓ(F) = ∑ a, E_{x_{-ℓ}}[Var_{x_ℓ}[F(x)_a]]` of `F : (Fin R → D) → D → ℝ` under product
distribution `μ^R` [Raghavendra2009Thesis, Sections 3.4.3 and 3.4.5, pp. 40--41;
Section 7.3.3, pp. 127--128]. -/
noncomputable def distInfluence (μ : FinDist ℝ D) {R : ℕ} (ℓ : Fin R)
    (F : (Fin R → D) → D → ℝ) : ℝ :=
  ∑ a : D, (FinDist.pi fun _ : Fin R => μ).expect fun x =>
    μ.variance fun b => F (Function.update x ℓ b) a
/-- Defining equation of `distInfluence`. -/
theorem distInfluence_eq (μ : FinDist ℝ D) {R : ℕ} (ℓ : Fin R) (F : (Fin R → D) → D → ℝ) :
    distInfluence μ ℓ F = ∑ a : D, (FinDist.pi fun _ : Fin R => μ).expect fun x =>
      μ.variance fun b => F (Function.update x ℓ b) a := by rw [distInfluence]
/-- `distInfluence` is always nonnegative. -/
theorem distInfluence_nonneg (μ : FinDist ℝ D) {R : ℕ} (ℓ : Fin R) (F : (Fin R → D) → D → ℝ) :
    0 ≤ distInfluence μ ℓ F :=
  Finset.sum_nonneg fun _ _ => (FinDist.pi _).expect_nonneg fun _ => FinDist.variance_nonneg _ _
scoped grind_pattern distInfluence_nonneg => distInfluence μ ℓ F
/-- Constant functions have zero coordinate influence. -/
@[simp] theorem distInfluence_const (μ : FinDist ℝ D) {R : ℕ} (ℓ : Fin R) (p : D → ℝ) :
    distInfluence μ ℓ (fun _ => p) = 0 := by
  simp [distInfluence_eq, FinDist.variance_const, FinDist.expect_const]
/-- For any `μ : FinDist ℝ D` and coordinate equivalence `e : D ≃ Fin d`, `distInfluence` matches
`ProductSpace.vecInfluence`. -/
theorem distInfluence_eq_vecInfluence (μ : FinDist ℝ D) {d R : ℕ} (e : D ≃ Fin d)
    (ℓ : Fin R) (F : (Fin R → D) → D → ℝ) :
    distInfluence μ ℓ F =
      vecInfluence (fun _ : Fin R => μ) ℓ fun x r => F x (e.symm r) := by
  rw [distInfluence_eq, vecInfluence, ← e.symm.sum_comp]
  rfl
/-- Smoothed `distInfluence` matches `ProductSpace.vecInfluence` of `vecNoiseOp`. -/
theorem distInfluence_resampNoiseOp_eq_vecInfluence (μ : FinDist ℝ D) {d R : ℕ}
    (e : D ≃ Fin d) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ℓ : Fin R) (F : (Fin R → D) → D → ℝ) :
    distInfluence μ ℓ (resampNoiseOp μ ε hε0 hε1 F) =
      vecInfluence (fun _ : Fin R => μ) ℓ
        (vecNoiseOp (fun _ : Fin R => μ) (1 - ε) fun x r => F x (e.symm r)) := by
  rw [distInfluence_eq_vecInfluence μ e]
  congr 1
  funext x r
  exact resampNoiseOp_eq_noiseOp μ ε hε0 hε1 F x (e.symm r)
/-- Coordinatewise vector-valued extension of the sum-of-influences bound: for a simplex-valued
function, `∑ ℓ, Inf_ℓ(T_{1-ε} F) ≤ 1 / (2 ε)`
[Raghavendra2009Thesis, Section 3.4.3, Lemma 3.0.2, pp. 40--41; Section 7.5, p. 140]. -/
theorem sum_distInfluence_resampNoiseOp_le (μ : FinDist ℝ D) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) {R : ℕ} {F : (Fin R → D) → D → ℝ} (hF : IsSimplexValued F) :
    ∑ ℓ : Fin R, distInfluence μ ℓ (resampNoiseOp μ ε hε0.le hε1 F) ≤ 1 / (2 * ε) := by
  let e := Fintype.equivFin D
  simp_rw [distInfluence_resampNoiseOp_eq_vecInfluence μ e ε hε0.le hε1]
  refine (sum_vecInfluence_vecNoiseOp_le_exp (fun _ : Fin R => μ) hε0 hε1 _).trans ?_
  have hvar : vecVariance (fun _ : Fin R => μ) (fun x r => F x (e.symm r)) ≤ 1 :=
    vecVariance_le_one_of_mem_simplex (fun _ : Fin R => μ)
      (fun x r => (hF x).1 (e.symm r)) (fun x => ((e.symm.sum_comp (F x)).trans (hF x).2).le)
  have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine (div_le_div_of_nonneg_right hvar (by positivity)).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
/-- Coordinatewise vector-valued convexity of `distInfluence`: the influence of a mixture is at
most the average influence
[Raghavendra2009Thesis, Section 3.4.3, Proposition 3.0.13, p. 41; Section 7.5, p. 140]. -/
theorem distInfluence_expect_le {κ : Type*} [Fintype κ] (μ : FinDist ℝ D) (M : FinDist ℝ κ)
    {R : ℕ} (ℓ : Fin R) (F : κ → (Fin R → D) → D → ℝ) :
    distInfluence μ ℓ (fun x a => M.expect fun t => F t x a) ≤
      M.expect fun t => distInfluence μ ℓ (F t) := by
  let e := Fintype.equivFin D
  simp_rw [distInfluence_eq_vecInfluence μ e]
  exact vecInfluence_expect_le (fun _ : Fin R => μ) M ℓ fun t x r => F t x (e.symm r)
/-- **`(τ, ε)`-quasirandomness with respect to constraint `c`**: every variable in `c.scope` has
all smoothed coordinate influences at most `τ`
[Raghavendra2009Thesis, Section 7.3.3, Definition 7.3.2, p. 128]. -/
def IsConstraintQuasirandom (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (τ : ℝ) (c : Fin I.constraints.length) {R : ℕ} (F : (Fin R → D) → D → ℝ) : Prop :=
  ∀ (r : Fin k) (ℓ : Fin R),
    distInfluence (varDist S ((I.constraints.get c).scope r)) ℓ
      (resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 F) ≤ τ
/-- Unfolding characterization of `IsConstraintQuasirandom`. -/
theorem isConstraintQuasirandom_iff (S : BasicSdpSolution I E) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (τ : ℝ) (c : Fin I.constraints.length) {R : ℕ} (F : (Fin R → D) → D → ℝ) :
    IsConstraintQuasirandom S ε hε0 hε1 τ c F ↔
      ∀ (r : Fin k) (ℓ : Fin R),
        distInfluence (varDist S ((I.constraints.get c).scope r)) ℓ
          (resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 F) ≤ τ := Iff.rfl
/-- **`(β, τ, ε)`-quasirandomness with respect to `(V, μ)`**: the total weight of constraints on
which `F` fails `(τ, ε)`-quasirandomness is at most `β * I.totalWeight`
[Raghavendra2009Thesis, Section 7.3.3, Definition 7.3.3, p. 128]. -/
def IsQuasirandom (S : BasicSdpSolution I E) (β τ ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (F : (Fin R → D) → D → ℝ) : Prop :=
  open Classical in
  (∑ c : Fin I.constraints.length,
    if IsConstraintQuasirandom S ε hε0 hε1 τ c F then 0 else (I.constraints.get c).weight) ≤
      β * I.totalWeight
/-- Unfolding characterization of `IsQuasirandom`. -/
theorem isQuasirandom_iff (S : BasicSdpSolution I E) (β τ ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {R : ℕ} (F : (Fin R → D) → D → ℝ) :
    IsQuasirandom S β τ ε hε0 hε1 F ↔
      (open Classical in
        ∑ c : Fin I.constraints.length,
          if IsConstraintQuasirandom S ε hε0 hε1 τ c F then 0 else (I.constraints.get c).weight) ≤
        β * I.totalWeight := Iff.rfl
/-- Constant functions are `(β, τ, ε)`-quasirandom whenever `0 ≤ β`, `0 ≤ τ`, and weights are
nonnegative. -/
theorem isQuasirandom_const (S : BasicSdpSolution I E) {β τ ε : ℝ} (hβ0 : 0 ≤ β) (hτ0 : 0 ≤ τ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hw : I.NonnegWeights) {R : ℕ} (p : D → ℝ) :
    IsQuasirandom S β τ ε hε0 hε1 (fun _ : Fin R → D => p) := by
  classical
  have hres (μ : FinDist ℝ D) :
      resampNoiseOp μ ε hε0 hε1 (fun _ : Fin R → D => p) = fun _ => p :=
    funext fun x => funext fun a => by rw [resampNoiseOp_eq, FinDist.expect_const]
  have hgood (c : Fin I.constraints.length) :
      IsConstraintQuasirandom S ε hε0 hε1 τ c (fun _ : Fin R → D => p) := fun r ℓ => by
    rw [hres, distInfluence_const]
    exact hτ0
  rw [isQuasirandom_iff]
  simp only [hgood, ↓reduceIte, Finset.sum_const_zero]
  exact mul_nonneg hβ0 (I.totalWeight_nonneg hw)
/-- Monotonicity of `IsQuasirandom` in `β` and `τ`. -/
theorem IsQuasirandom.mono {S : BasicSdpSolution I E} {β₁ β₂ τ₁ τ₂ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hw : I.NonnegWeights) (hβ : β₁ ≤ β₂) (hτ : τ₁ ≤ τ₂)
    {R : ℕ} {F : (Fin R → D) → D → ℝ} (hF : IsQuasirandom S β₁ τ₁ ε hε0 hε1 F) :
    IsQuasirandom S β₂ τ₂ ε hε0 hε1 F := by
  classical
  refine (Finset.sum_le_sum fun c _ => ?_).trans
    (hF.trans (mul_le_mul_of_nonneg_right hβ (I.totalWeight_nonneg hw)))
  by_cases h1 : IsConstraintQuasirandom S ε hε0 hε1 τ₁ c F
  · have h2 : IsConstraintQuasirandom S ε hε0 hε1 τ₂ c F := fun r ℓ => (h1 r ℓ).trans hτ
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact I.nonnegWeights_iff_get.mp hw c
    · exact le_rfl
/-- **Soundness threshold `Soundness_{β, τ, ε}(DICT^ε_{V, μ})`**: supremum of `dictatorTest` over
all simplex-valued `(β, τ, ε)`-quasirandom functions
[Raghavendra2009Thesis, Section 7.3.3, Definition 7.3.4, p. 128]. -/
noncomputable def dictatorSoundness (S : BasicSdpSolution I E) (β τ ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (R : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ F : (Fin R → D) → D → ℝ,
    IsSimplexValued F ∧ IsQuasirandom S β τ ε hε0 hε1 F ∧ dictatorTest S ε hε0 hε1 R F = v}
/-- Defining equation of `dictatorSoundness`. -/
theorem dictatorSoundness_eq (S : BasicSdpSolution I E) (β τ ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R : ℕ) :
    dictatorSoundness S β τ ε hε0 hε1 R = sSup {v : ℝ | ∃ F : (Fin R → D) → D → ℝ,
      IsSimplexValued F ∧ IsQuasirandom S β τ ε hε0 hε1 F ∧ dictatorTest S ε hε0 hε1 R F = v} := by
  rw [dictatorSoundness]
/-- Every simplex-valued `(β, τ, ε)`-quasirandom function achieves at most `dictatorSoundness`. -/
theorem dictatorTest_le_dictatorSoundness (S : BasicSdpSolution I E) {β τ ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {R : ℕ} {F : (Fin R → D) → D → ℝ} (hF : IsSimplexValued F)
    (hqr : IsQuasirandom S β τ ε hε0 hε1 F) :
    dictatorTest S ε hε0 hε1 R F ≤ dictatorSoundness S β τ ε hε0 hε1 R := by
  rw [dictatorSoundness_eq]
  refine le_csSup ⟨∑ c : Fin I.constraints.length, |(I.constraints.get c).weight| *
      ∑ σ : Fin k → D, |(I.constraints.get c).payoff σ|, ?_⟩ ⟨F, hF, hqr, rfl⟩
  rintro _ ⟨G, hG, _, rfl⟩
  rw [dictatorTest_eq]
  refine Finset.sum_le_sum fun c _ => (le_abs_self _).trans <| (abs_mul ..).trans_le <|
    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [dictatorTestConstraint_eq_resamp, FinDist.expect]
  let M := FinDist.pi fun _ : Fin R => localFinDist S c
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
    (g := fun z => M.pmf z * ∑ σ : Fin k → D, |(I.constraints.get c).payoff σ|)
    fun z _ => ?_).trans_eq (by rw [← Finset.sum_mul, M.sum_eq_one, one_mul])
  rw [abs_mul, abs_of_nonneg (M.nonneg z), payoffExt_eq]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun σ _ => ?_) (M.nonneg z)
  have hu r := isSimplexValued_resampNoiseOp
    (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 hG (fun j => z j r)
  have hnn : 0 ≤ ∏ r : Fin k,
      resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ε hε0 hε1 G (fun j => z j r)
        (σ r) := Finset.prod_nonneg fun r _ => (hu r).1 (σ r)
  rw [abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun r _ => (hu r).1 (σ r))
    fun r _ => (isSimplexValued_resampNoiseOp _ ε hε0 hε1 hG).le_one _ _)
/-- Upper-bounding `dictatorSoundness` from a uniform bound over all simplex-valued
`(β, τ, ε)`-quasirandom functions. -/
theorem dictatorSoundness_le_of_forall [Nonempty D] (S : BasicSdpSolution I E) {β τ ε B : ℝ}
    (hβ0 : 0 ≤ β) (hτ0 : 0 ≤ τ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hw : I.NonnegWeights) (R : ℕ)
    (hB : ∀ F : (Fin R → D) → D → ℝ, IsSimplexValued F → IsQuasirandom S β τ ε hε0 hε1 F →
      dictatorTest S ε hε0 hε1 R F ≤ B) :
    dictatorSoundness S β τ ε hε0 hε1 R ≤ B := by
  classical
  obtain ⟨d₀⟩ := ‹Nonempty D›
  rw [dictatorSoundness_eq]
  refine csSup_le ⟨dictatorTest S ε hε0 hε1 R (constSimplexFn (Fin R → D) d₀),
    constSimplexFn (Fin R → D) d₀, isSimplexValued_constSimplexFn _ d₀,
    isQuasirandom_const S hβ0 hτ0 hε0 hε1 hw _, rfl⟩ ?_
  rintro _ ⟨F, hF, hqr, rfl⟩
  exact hB F hF hqr
end Quasirandomness
/-! ### 6. Boolean specialization bridge onto `Cslib.Logic.PL.CSP.IsDictatorVsNoNotables` -/
section BooleanBridge
open Cslib.Logic.PL Cslib.BitString
/-- Map a Boolean randomized assignment `g : α → ℝ` (sign means in `[-1, 1]`, with `true` = `-1`)
to its `Δ_Bool`-representation `b ↦ (1 + signVal b * g x) / 2`. -/
noncomputable def boolMeanToSimplex {α : Type*} (g : α → ℝ) (x : α) (b : Bool) : ℝ :=
  (1 + signVal b * g x) / 2
/-- Defining equation of `boolMeanToSimplex`. -/
@[simp, scoped grind =]
theorem boolMeanToSimplex_eq {α : Type*} (g : α → ℝ) (x : α) (b : Bool) :
    boolMeanToSimplex g x b = (1 + signVal b * g x) / 2 := by rw [boolMeanToSimplex]
/-- Any `[-1, 1]`-valued function maps to a simplex-valued function on `Bool`. -/
theorem isSimplexValued_boolMeanToSimplex {α : Type*} {g : α → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    IsSimplexValued (boolMeanToSimplex g) := fun x =>
  ⟨fun b => by
    have h := abs_le.mp (hg x)
    cases b <;> simp only [boolMeanToSimplex_eq, signVal_true, signVal_false] <;> linarith,
   by
    simp only [Fintype.sum_bool, boolMeanToSimplex_eq, signVal_true, signVal_false]
    ring⟩
/-- On signs of a Boolean function `f`, `boolMeanToSimplex` recovers `ofDiscreteFn f`. -/
@[simp]
theorem boolMeanToSimplex_signVal {α : Type*} (f : α → Bool) :
    boolMeanToSimplex (fun x => signVal (f x)) = ofDiscreteFn f :=
  funext fun x => funext fun b => by
    cases h : f x <;> cases b <;> simp [boolMeanToSimplex_eq, ofDiscreteFn_eq, h]
/-- On a Boolean dictator's signs, `boolMeanToSimplex` recovers `dictatorFn`. -/
theorem boolMeanToSimplex_dictator (n : ℕ) (i : Fin n) :
    boolMeanToSimplex (fun x : Fin n → Bool => signVal (x i)) = dictatorFn n i :=
  boolMeanToSimplex_signVal (fun x : Fin n → Bool => x i)
/-- A Boolean constraint's `satProb` equals `payoffExt` of its `{0, 1}` truth table on
`boolMeanToSimplex g`. -/
theorem satProb_eq_payoffExt {Rel V : Type*} (sem : Rel → List Bool → Bool) (g : V → ℝ)
    (c : Constraint Rel V) :
    c.satProb sem g =
      payoffExt (fun a : Fin c.scope.length → Bool => if sem c.rel (List.ofFn a) then 1 else 0)
        (fun r => boolMeanToSimplex g c.scope[r]) := by
  rw [Constraint.satProb_def, payoffExt_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [meanWeight_def, mul_comm]
  rfl
private theorem expect_noiseCubeDist_uniform_eq_noiseOp {n : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    (noiseCubeDist (FinDist.uniform ℝ Bool) ε hε0 hε1 x).expect f =
      BitString.noiseOp (1 - ε) f x := by
  rw [FinDist.expect, BitString.noiseOp, bernoulliAverage, ← Equiv.sum_comp (Equiv.addLeft x)]
  refine Finset.sum_congr rfl fun P _ => congrArg (· * f (x + P)) ?_
  rw [noiseCubeDist_pmf, bernoulliWeight]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addLeft, Pi.add_apply, FinDist.uniform_pmf, Fintype.card_bool,
    Nat.cast_ofNat]
  rcases Bool.eq_false_or_eq_true (x j) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (P j) with hP | hP <;>
    simp [hx, hP, show (0 : Bool) = false from rfl] <;> ring
/-- Under `FinDist.uniform ℝ Bool`, `resampNoiseOp` acts on `boolMeanToSimplex g` via
`BitString.noiseOp (1 - ε)`. -/
theorem resampNoiseOp_uniform_boolMeanToSimplex {n : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (b : Bool) :
    resampNoiseOp (FinDist.uniform ℝ Bool) ε hε0 hε1 (boolMeanToSimplex g) x b =
      boolMeanToSimplex (BitString.noiseOp (1 - ε) g) x b := by
  rw [resampNoiseOp_eq, expect_noiseCubeDist_uniform_eq_noiseOp, boolMeanToSimplex_eq,
    BitString.noiseOp, BitString.noiseOp,
    show (fun P : Fin n → Bool => boolMeanToSimplex g (x + P) b) =
      fun P => (1 / 2 : ℝ) + (signVal b / 2) * g (x + P) from funext fun P => by
        rw [boolMeanToSimplex_eq]
        ring]
  rw [bernoulliAverage_add, bernoulliAverage_const, bernoulliAverage_const_mul]
  ring
private theorem finDist_pi_uniform {m : ℕ} (α : Type*) [Fintype α] [Nonempty α] :
    FinDist.pi (fun _ : Fin m => FinDist.uniform ℝ α) = FinDist.uniform ℝ (Fin m → α) := by
  ext x
  simp [FinDist.pi_pmf, FinDist.uniform_pmf]
private theorem expect_fun_prod {m : ℕ} {α : Type*} [Fintype α] [Nonempty α] (f : Fin m → α → ℝ) :
    (𝔼 x : Fin m → α, ∏ r : Fin m, f r (x r)) = ∏ r : Fin m, 𝔼 a : α, f r a := by
  simp_rw [Fintype.expect_eq_sum_div_card, ← FinDist.expect_uniform]
  rw [← finDist_pi_uniform, FinDist.expect_pi_prod]
private theorem varDist_eq_uniform_of_balanced {V : Type*} {k : ℕ} {I : WeightedGCSP V Bool k}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : BasicSdpSolution I E)
    (hbal : ∀ s a, ‖S.vec s a‖ ^ 2 = 1 / 2) (s : V) :
    varDist S s = FinDist.uniform ℝ Bool := by
  ext a
  simp [varDist_pmf, hbal s a, FinDist.uniform_pmf, Fintype.card_bool]
/-- **Exact influence bridge**: on the uniform Boolean cube, the smoothed product-space influence
of `boolMeanToSimplex g` is half `BitString.influence i (BitString.noiseOp (1 - ε) g)`. -/
theorem distInfluence_uniform_resampNoiseOp_boolMeanToSimplex {n : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    distInfluence (FinDist.uniform ℝ Bool) i
      (resampNoiseOp (FinDist.uniform ℝ Bool) ε hε0 hε1 (boolMeanToSimplex g)) =
      1 / 2 * BitString.influence i (BitString.noiseOp (1 - ε) g) := by
  have hvar (h : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
      (FinDist.uniform ℝ Bool).variance (fun a => h (Function.update x i a)) =
        BitString.derivative i h x ^ 2 := by
    rw [FinDist.variance_eq_expect_sq_sub_sq, FinDist.expect_uniform, FinDist.expect_uniform,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.card_bool, BitString.derivative]
    push_cast
    ring
  have hterm (b : Bool) :
      (FinDist.uniform ℝ (Fin n → Bool)).expect (fun x =>
        BitString.derivative i (fun y => boolMeanToSimplex (BitString.noiseOp (1 - ε) g) y b)
          x ^ 2) = 1 / 4 * BitString.influence i (BitString.noiseOp (1 - ε) g) := by
    have hpt (x : Fin n → Bool) :
        BitString.derivative i (fun y => boolMeanToSimplex (BitString.noiseOp (1 - ε) g) y b)
          x ^ 2 = 1 / 4 * BitString.derivative i (BitString.noiseOp (1 - ε) g) x ^ 2 := by
      simp only [BitString.derivative, boolMeanToSimplex_eq]
      cases b <;> simp only [signVal_true, signVal_false] <;> ring
    simp_rw [hpt, FinDist.expect_const_mul, FinDist.expect_uniform, BitString.influence,
      Fintype.expect_eq_sum_div_card]
  rw [distInfluence_eq]
  simp_rw [resampNoiseOp_uniform_boolMeanToSimplex, finDist_pi_uniform Bool]
  have hupd (b : Bool) (x : Fin n → Bool) :
      (FinDist.uniform ℝ Bool).variance
        (fun a => boolMeanToSimplex (BitString.noiseOp (1 - ε) g) (Function.update x i a) b) =
        BitString.derivative i (fun y => boolMeanToSimplex (BitString.noiseOp (1 - ε) g) y b)
          x ^ 2 :=
    hvar (fun y => boolMeanToSimplex (BitString.noiseOp (1 - ε) g) y b) x
  simp_rw [hupd]
  rw [Fintype.sum_bool, hterm true, hterm false]
  ring
/-- For a balanced Boolean SDP solution (`∀ s a, ‖S.vec s a‖² = 1 / 2`), low `(1 - ε)`-stable
influence implies `(0, τ / 2, ε₀)`-quasirandomness whenever `ε ≤ ε₀` and `0 ≤ ε₀ ≤ 1`. -/
theorem isQuasirandom_boolMeanToSimplex_of_stableInfluence_le
    {V : Type*} {k : ℕ} {I : WeightedGCSP V Bool k} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : BasicSdpSolution I E)
    (hbal : ∀ s a, ‖S.vec s a‖ ^ 2 = 1 / 2) {ε ε₀ τ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (hεle : ε ≤ ε₀) {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hinf : ∀ i, BitString.stableInfluence (1 - ε) i g ≤ τ) :
    IsQuasirandom S 0 (τ / 2) ε₀ hε0 hε1 (boolMeanToSimplex g) := by
  classical
  have hgood (c : Fin I.constraints.length) :
      IsConstraintQuasirandom S ε₀ hε0 hε1 (τ / 2) c (boolMeanToSimplex g) := fun r i => by
    rw [varDist_eq_uniform_of_balanced S hbal,
      distInfluence_uniform_resampNoiseOp_boolMeanToSimplex]
    have h1 : BitString.influence i (BitString.noiseOp (1 - ε₀) g) ≤
        BitString.stableInfluence (1 - ε₀) i g :=
      BitString.influence_noiseOp_le_stableInfluence (sub_nonneg.mpr hε1) (by linarith) i g
    have h2 : BitString.stableInfluence (1 - ε₀) i g ≤ BitString.stableInfluence (1 - ε) i g :=
      BitString.stableInfluence_mono (sub_nonneg.mpr hε1) (by linarith) i g
    linarith [hinf i]
  rw [isQuasirandom_iff]
  simp [hgood]
/-- Rational uniform-sampling realization of a balanced Boolean `BasicSdpSolution` over a fixed
arity-`k` Boolean constraint language `(Rel, arity, sem)`, enabling compilation of `DICT^{a/q}_S`
into a finite `CSP Rel (Fin n → Bool)` for `Cslib.Logic.PL.CSP.IsDictatorVsNoNotables`. -/
structure BooleanSdpEncoding {Rel V : Type*} {k : ℕ} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) (I : WeightedGCSP V Bool k) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : BasicSdpSolution I E) where
  /-- Number of uniform constraint draws. -/
  numDraws : ℕ
  /-- Positivity of `numDraws`. -/
  numDraws_pos : 0 < numDraws
  /-- Number of uniform local-assignment draws per constraint. -/
  localDraws : ℕ
  /-- Positivity of `localDraws`. -/
  localDraws_pos : 0 < localDraws
  /-- Constraint index chosen at each draw. -/
  drawConstraint : Fin numDraws → Fin I.constraints.length
  /-- Relation symbol realizing each constraint of `I`. -/
  constraintRel : Fin I.constraints.length → Rel
  /-- Every relation symbol has declared arity `k`. -/
  arity_rel : ∀ c, arity (constraintRel c) = k
  /-- Constraint payoffs match `sem (constraintRel c)`. -/
  payoff_eq : ∀ c (x : Fin k → Bool),
    (I.constraints.get c).payoff x = if sem (constraintRel c) (List.ofFn x) then 1 else 0
  /-- Local assignment sampled at each `(c, l)` draw. -/
  drawLocal : Fin I.constraints.length → Fin localDraws → Fin k → Bool
  /-- Uniform sampling of `drawConstraint` reproduces constraint weights `c.weight`. -/
  weight_eq : ∀ c, (I.constraints.get c).weight =
    ((univ.filter fun m : Fin numDraws => drawConstraint m = c).card : ℝ) / numDraws
  /-- Uniform sampling of `drawLocal c` reproduces `S.localDist c`. -/
  localDist_eq : ∀ c x, S.localDist c x =
    ((univ.filter fun l : Fin localDraws => drawLocal c l = x).card : ℝ) / localDraws
  /-- Every variable marginal of `S` is uniform (`1 / 2`). -/
  balanced : ∀ s a, ‖S.vec s a‖ ^ 2 = 1 / 2

section BooleanEncoding
variable {Rel V : Type*} {k : ℕ} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
  {I : WeightedGCSP V Bool k} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : BasicSdpSolution I E}
/-- Any `BooleanSdpEncoding` has nonnegative constraint weights. -/
theorem BooleanSdpEncoding.nonnegWeights (enc : BooleanSdpEncoding arity sem I S) :
    I.NonnegWeights := (I.nonnegWeights_iff_get).mpr fun c => by
  rw [enc.weight_eq c]
  positivity
/-- Any `BooleanSdpEncoding` has total constraint weight `1`. -/
theorem BooleanSdpEncoding.totalWeight_eq_one (enc : BooleanSdpEncoding arity sem I S) :
    I.totalWeight = 1 := by
  rw [WeightedGCSP.totalWeight_eq_sum_fin]
  simp_rw [enc.weight_eq, ← Finset.sum_div]
  rw [← Nat.cast_sum, show ∑ c : Fin I.constraints.length,
      (univ.filter fun m : Fin enc.numDraws => enc.drawConstraint m = c).card = enc.numDraws by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset (Fin enc.numDraws)))
      (t := (univ : Finset (Fin I.constraints.length))) (g := enc.drawConstraint),
    div_self (Nat.cast_ne_zero.mpr enc.numDraws_pos.ne')]
/-- Any `BooleanSdpEncoding` has `{0, 1}`-valued (hence `[0, 1]`-bounded) payoffs. -/
theorem BooleanSdpEncoding.payoffBounded (enc : BooleanSdpEncoding arity sem I S) :
    I.PayoffBounded 0 1 := (I.payoffBounded_iff_get 0 1).mpr fun c x => by
  rw [enc.payoff_eq]
  split_ifs <;> simp
/-- Finite `CSP Rel (Fin n → Bool)` realizing `DICT^{a / q}_S` at rational noise rate `a / q`
for a `BooleanSdpEncoding` (paralleling Vincent Liew's `hastadTest`). -/
noncomputable def booleanDictatorCSP (enc : BooleanSdpEncoding arity sem I S) (a q n : ℕ) :
    CSP Rel (Fin n → Bool) :=
  (univ : Finset (Fin enc.numDraws × (Fin n → Fin enc.localDraws) ×
      (Fin k → Fin n → Fin q) × (Fin k → Fin n → Bool))).toList.map
    fun (d, z, mask, bit) =>
      ⟨enc.constraintRel (enc.drawConstraint d),
        List.ofFn fun r : Fin k => fun j : Fin n =>
          if (mask r j : ℕ) < a then bit r j else enc.drawLocal (enc.drawConstraint d) (z j) r⟩
/-- Defining equation of `booleanDictatorCSP`. -/
theorem booleanDictatorCSP_eq (enc : BooleanSdpEncoding arity sem I S) (a q n : ℕ) :
    booleanDictatorCSP enc a q n =
      (univ : Finset (Fin enc.numDraws × (Fin n → Fin enc.localDraws) ×
          (Fin k → Fin n → Fin q) × (Fin k → Fin n → Bool))).toList.map
        fun (d, z, mask, bit) =>
          ⟨enc.constraintRel (enc.drawConstraint d),
            List.ofFn fun r : Fin k => fun j : Fin n =>
              if (mask r j : ℕ) < a then bit r j
              else enc.drawLocal (enc.drawConstraint d) (z j) r⟩ := by
  rw [booleanDictatorCSP]
/-- Every check of `booleanDictatorCSP` has exact arity `k`. -/
theorem wellFormed_booleanDictatorCSP (enc : BooleanSdpEncoding arity sem I S) (a q n : ℕ) :
    (booleanDictatorCSP enc a q n).WellFormed arity := by
  intro c hc
  rw [booleanDictatorCSP_eq, List.mem_map] at hc
  obtain ⟨⟨d, _, _, _⟩, _, rfl⟩ := hc
  simpa [List.length_ofFn] using (enc.arity_rel (enc.drawConstraint d)).symm
private theorem expect_noiseMaskCube {n a q : ℕ} (hq : 0 < q) (ha : a ≤ q) (x : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) :
    (𝔼 mask : Fin n → Fin q, 𝔼 bit : Fin n → Bool,
      f fun j => if (mask j).val < a then bit j else x j) =
      (noiseCubeDist (FinDist.uniform ℝ Bool) ((a : ℝ) / q) (by positivity)
        ((div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr ha)) x).expect f := by
  rw [expect_noiseCubeDist_uniform_eq_noiseOp, BitString.noiseOp, bernoulliAverage]
  have hbit (mask : Fin n → Fin q) :
      (𝔼 bit : Fin n → Bool, f fun j => if (mask j).val < a then bit j else x j) =
        bernoulliAverage (1 / 2) fun bit : Fin n → Bool =>
          f (x + fun j => decide ((mask j).val < a) && bit j) := by
    rw [bernoulliAverage_one_half, ← Fintype.expect_add_left _ x]
    refine Finset.expect_congr rfl fun bit _ => congrArg f (funext fun j => ?_)
    rcases Bool.eq_false_or_eq_true (x j) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (bit j) with hb | hb <;>
      by_cases h : (mask j).val < a <;> simp [hx, hb, h, show (0 : Bool) = false from rfl]
  simp_rw [hbit]
  rw [expect_fin_lt_eq_bernoulliAverage hq ha fun P =>
      bernoulliAverage (1 / 2) fun bit => f (x + fun j => P j && bit j),
    bernoulliAverage_bernoulliAverage_eq_sum _ _ (· && ·) fun Q => f (x + Q)]
  refine Finset.sum_congr rfl fun Q _ => (mul_comm _ _).trans <| congrArg (· * f (x + Q)) <|
    Finset.prod_congr rfl fun j _ => ?_
  cases Q j <;> simp <;> ring
private theorem expect_noiseMask_payoff (enc : BooleanSdpEncoding arity sem I S) {a q : ℕ}
    (hq : 0 < q) (ha : a ≤ q) {n : ℕ} (g : (Fin n → Bool) → ℝ) (c : Fin I.constraints.length)
    (z : Fin n → Fin enc.localDraws) :
    (𝔼 mask : Fin k → Fin n → Fin q, 𝔼 bit : Fin k → Fin n → Bool,
      Constraint.satProb sem g ⟨enc.constraintRel c,
        List.ofFn fun r : Fin k => fun j : Fin n =>
          if (mask r j : ℕ) < a then bit r j else enc.drawLocal c (z j) r⟩) =
      payoffExt (I.constraints.get c).payoff fun r =>
        resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ((a : ℝ) / q) (by positivity)
          ((div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr ha)) (boolMeanToSimplex g)
          fun j => enc.drawLocal c (z j) r := by
  have _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hsat (f : Fin k → Fin n → Bool) :
      Constraint.satProb sem g ⟨enc.constraintRel c, List.ofFn f⟩ =
        payoffExt (I.constraints.get c).payoff fun r => boolMeanToSimplex g (f r) := by
    rw [satProb_eq_payoffExt, payoffExt_eq, payoffExt_eq]
    let e0 : Fin (List.ofFn f).length ≃ Fin k := finCongr List.length_ofFn
    refine Finset.sum_equiv (Equiv.arrowCongr e0 (Equiv.refl Bool)) (by simp) fun τ _ => ?_
    have hlist : List.ofFn τ = List.ofFn (fun r : Fin k => τ (e0.symm r)) :=
      List.ext_getElem (by simp) fun j hj _ => by simp [e0]
    simp only [Equiv.arrowCongr_apply, hlist, enc.payoff_eq]
    exact congrArg (_ * ·) (Finset.prod_equiv e0 (by simp) fun r _ => by simp [e0, Fin.cast])
  simp_rw [hsat, payoffExt_eq, Finset.expect_sum_comm, ← Finset.mul_expect]
  refine Finset.sum_congr rfl fun σ _ => congrArg ((I.constraints.get c).payoff σ * ·) ?_
  refine (Finset.expect_congr rfl fun mask _ => expect_fun_prod (α := Fin n → Bool) fun r b =>
      boolMeanToSimplex g (fun j =>
        if (mask r j : ℕ) < a then b j else enc.drawLocal c (z j) r) (σ r)).trans ?_
  rw [expect_fun_prod (α := Fin n → Fin q) fun r m => 𝔼 b : Fin n → Bool,
    boolMeanToSimplex g (fun j =>
      if (m j : ℕ) < a then b j else enc.drawLocal c (z j) r) (σ r)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [expect_noiseMaskCube hq ha (fun j => enc.drawLocal c (z j) r)
      (fun y => boolMeanToSimplex g y (σ r)),
    resampNoiseOp_eq, varDist_eq_uniform_of_balanced S enc.balanced]
private theorem expect_drawLocal_eq (enc : BooleanSdpEncoding arity sem I S) {n : ℕ}
    (c : Fin I.constraints.length) (h : (Fin n → Fin k → Bool) → ℝ) :
    (𝔼 z : Fin n → Fin enc.localDraws, h fun j => enc.drawLocal c (z j)) =
      (FinDist.pi fun _ : Fin n => localFinDist S c).expect h := by
  have _ : Nonempty (Fin enc.localDraws) := ⟨⟨0, enc.localDraws_pos⟩⟩
  rw [Fintype.expect_eq_sum_div_card, ← FinDist.expect_uniform, ← finDist_pi_uniform]
  refine expect_pi_comp _ _ (enc.drawLocal c) (fun _ x => ?_) h
  rw [FinDist.expect_uniform, Finset.sum_boole, localFinDist_pmf, enc.localDist_eq,
    Fintype.card_fin]
/-- **Exact value match**: `booleanDictatorCSP` evaluates `expectedSatFraction` to
`dictatorTest S (a / q) n (boolMeanToSimplex g)`. -/
theorem expectedSatFraction_booleanDictatorCSP (enc : BooleanSdpEncoding arity sem I S) {a q : ℕ}
    (hq : 0 < q) (ha : a ≤ q) (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    (booleanDictatorCSP enc a q n).expectedSatFraction sem g =
      dictatorTest S ((a : ℝ) / q) (by positivity)
        ((div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr ha)) n (boolMeanToSimplex g) := by
  have _ : Nonempty (Fin enc.numDraws) := ⟨⟨0, enc.numDraws_pos⟩⟩
  have _ : Nonempty (Fin enc.localDraws) := ⟨⟨0, enc.localDraws_pos⟩⟩
  have _ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hε0 : 0 ≤ (a : ℝ) / q := by positivity
  have hε1 : (a : ℝ) / q ≤ 1 := (div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr ha)
  rw [booleanDictatorCSP_eq, CSP.expectedSatFraction_map_toList _ _ Finset.univ_nonempty]
  simp only [Fintype.expect_prod_type, expect_noiseMask_payoff enc hq ha g]
  rw [dictatorTest_eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Fin I.constraints.length)))
      (g := enc.drawConstraint) (fun _ _ => Finset.mem_univ _), Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2],
    Finset.sum_const, nsmul_eq_mul, mul_div_right_comm, ← enc.weight_eq c,
    expect_drawLocal_eq enc c (fun y => payoffExt (I.constraints.get c).payoff fun r =>
      resampNoiseOp (varDist S ((I.constraints.get c).scope r)) ((a : ℝ) / q) hε0 hε1
        (boolMeanToSimplex g) fun j => y j r), ← dictatorTestConstraint_eq_resamp]
/-- Exact value match on Boolean functions `f : (Fin n → Bool) → Bool`. -/
theorem satFraction_booleanDictatorCSP (enc : BooleanSdpEncoding arity sem I S) {a q : ℕ}
    (hq : 0 < q) (ha : a ≤ q) (n : ℕ) (f : (Fin n → Bool) → Bool) :
    (booleanDictatorCSP enc a q n).satFraction sem f =
      dictatorTest S ((a : ℝ) / q) (by positivity)
        ((div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr ha)) n (ofDiscreteFn f) := by
  rw [← CSP.expectedSatFraction_signVal, expectedSatFraction_booleanDictatorCSP enc hq ha,
    boolMeanToSimplex_signVal]
/-- **Bridge onto Vincent Liew's `Cslib.Logic.PL.CSP.IsDictatorVsNoNotables`**: any
`BooleanSdpEncoding` whose `dictatorTest` admits a `τ → 0⁺` soundness bound yields a genuine
`(α, S.obj - k * (a / q))`-Dictator-vs.-No-Notables test. -/
theorem isDictatorVsNoNotables_of_dictatorSoundness [Finite Rel]
    (enc : BooleanSdpEncoding arity sem I S) {a q : ℕ} (ha0 : 0 < a) (ha : a ≤ q)
    {α β : ℝ} (hαpos : 0 < α) (hαβ : α < β) (hβle : β ≤ S.obj - (k : ℝ) * ((a : ℝ) / q))
    (hsound : ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ, 0 < τ → τ ≤ 1 → ∀ n, 0 < n → ∀ F : (Fin n → Bool) → Bool → ℝ,
        IsSimplexValued F →
        IsQuasirandom S 0 (τ / 2) ((a : ℝ) / q) (by positivity)
          ((div_le_one (Nat.cast_pos.mpr (ha0.trans_le ha))).mpr (Nat.cast_le.mpr ha)) F →
        dictatorTest S ((a : ℝ) / q) (by positivity)
          ((div_le_one (Nat.cast_pos.mpr (ha0.trans_le ha))).mpr (Nat.cast_le.mpr ha)) n F ≤
          α + err τ) :
    CSP.IsDictatorVsNoNotables arity sem α β (booleanDictatorCSP enc a q) := by
  have hq : 0 < q := ha0.trans_le ha
  have hε0 : 0 < (a : ℝ) / q := by positivity
  have hε1 : (a : ℝ) / q ≤ 1 := (div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr ha)
  have hw := enc.nonnegWeights
  have htot := enc.totalWeight_eq_one
  have hb := enc.payoffBounded
  have hβ1 : β ≤ 1 := by
    have hobj : S.obj ≤ 1 := by simpa [htot] using S.obj_le_totalWeight_mul hw hb
    have hkε : 0 ≤ (k : ℝ) * ((a : ℝ) / q) := by positivity
    linarith
  obtain ⟨err, herr, hsb⟩ := hsound
  refine ⟨‹Finite Rel›, hαpos, hαβ, hβ1, fun n _ => wellFormed_booleanDictatorCSP enc a q n,
    fun n i => ?_, fun ε => if ε ≤ (a : ℝ) / q then err ε else 1, ?_,
    fun ε hε hε' n hn g hg hinf => ?_⟩
  · rw [satFraction_booleanDictatorCSP enc hq ha]
    have hcomp := le_dictatorTest_dictatorFn S ((a : ℝ) / q) hε0.le hε1 i hw hb
    simp only [sub_zero, mul_one, htot] at hcomp
    exact hβle.trans hcomp
  · refine herr.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    exact (ite_eq_left hε.2.le).symm
  · dsimp only
    split_ifs with hεa
    · rw [expectedSatFraction_booleanDictatorCSP enc hq ha]
      exact hsb ε hε hε' n hn _ (isSimplexValued_boolMeanToSimplex hg)
        (isQuasirandom_boolMeanToSimplex_of_stableInfluence_le S enc.balanced hε0.le hε1 hεa g hinf)
    · linarith [(CSP.expectedSatFraction_mem_Icc sem hg (booleanDictatorCSP enc a q n)).2]
end BooleanEncoding
end BooleanBridge
/-! ### 7. Threshold Basic SDP integrality-gap curve (Section 5.2, p. 79; Section 7.1, p. 120) -/
section GapCurve
variable {D : Type*} [Fintype D] {k : ℕ}
/-- A `WeightedGCSP` is a normalized `Λ`-instance if weights are nonnegative, sum to `1`, and
every constraint payoff lies in `Λ`. -/
def IsNormalizedInstanceOf {V : Type*} (Λ : Set ((Fin k → D) → ℝ)) (I : WeightedGCSP V D k) :
    Prop := I.NonnegWeights ∧ I.totalWeight = 1 ∧ ∀ c ∈ I.constraints, c.payoff ∈ Λ
omit [Fintype D] in
/-- Unfolding characterization of `IsNormalizedInstanceOf`. -/
theorem isNormalizedInstanceOf_iff {V : Type*} (Λ : Set ((Fin k → D) → ℝ))
    (I : WeightedGCSP V D k) : IsNormalizedInstanceOf Λ I ↔
      I.NonnegWeights ∧ I.totalWeight = 1 ∧ ∀ c ∈ I.constraints, c.payoff ∈ Λ := Iff.rfl
/-- **Threshold Basic SDP integrality-gap curve** (using `c ≤ I.sdpValue`), inspired by the
exact-value `Gap_Λ(c)` (where `sdp(I) = c`)
[Raghavendra2009Thesis, Section 5.2, p. 79; Section 7.1, p. 120]. -/
noncomputable def gapCurve (Λ : Set ((Fin k → D) → ℝ)) (c : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (n : ℕ) (I : WeightedGCSP (Fin n) D k),
    IsNormalizedInstanceOf Λ I ∧ c ≤ I.sdpValue ∧ I.integralOpt = v}
/-- Defining equation of `gapCurve`. -/
theorem gapCurve_eq (Λ : Set ((Fin k → D) → ℝ)) (c : ℝ) :
    gapCurve Λ c = sInf {v : ℝ | ∃ (n : ℕ) (I : WeightedGCSP (Fin n) D k),
      IsNormalizedInstanceOf Λ I ∧ c ≤ I.sdpValue ∧ I.integralOpt = v} := by rw [gapCurve]
/-- Worst-case Basic SDP integrality-gap ratio of `Λ` over normalized instances (`sdpValue > 0`),
matching `GapRatio_Λ` [Raghavendra2009Thesis, Section 7.1, p. 120]. -/
noncomputable def gapRatio (Λ : Set ((Fin k → D) → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (I : WeightedGCSP (Fin n) D k),
    IsNormalizedInstanceOf Λ I ∧ 0 < I.sdpValue ∧ I.integralityGap = r}
/-- Defining equation of `gapRatio`. -/
theorem gapRatio_eq (Λ : Set ((Fin k → D) → ℝ)) :
    gapRatio Λ = sInf {r : ℝ | ∃ (n : ℕ) (I : WeightedGCSP (Fin n) D k),
      IsNormalizedInstanceOf Λ I ∧ 0 < I.sdpValue ∧ I.integralityGap = r} := by rw [gapRatio]
private theorem bddBelow_gapRatioSet [Nonempty D] {Λ : Set ((Fin k → D) → ℝ)}
    (hΛ : ∀ P ∈ Λ, ∀ x, 0 ≤ P x) :
    0 ∈ lowerBounds {r : ℝ | ∃ (n : ℕ) (I : WeightedGCSP (Fin n) D k),
      IsNormalizedInstanceOf Λ I ∧ 0 < I.sdpValue ∧ I.integralityGap = r} := by
  rintro _ ⟨n, I, hI, _, rfl⟩
  have hI' := (isNormalizedInstanceOf_iff Λ I).mp hI
  have heval : 0 ≤ I.eval (fun _ => Classical.arbitrary D) := by
    rw [WeightedGCSP.eval_eq_sum_fin]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (I.nonnegWeights_iff_get.mp hI'.1 c)
      (hΛ _ (hI'.2.2 _ (List.get_mem _ _)) _)
  exact I.integralityGap_nonneg (heval.trans (I.eval_le_integralOpt _))
/-- Every normalized `Λ`-instance with `0 < I.sdpValue` has `gapRatio Λ ≤ I.integralityGap`. -/
theorem gapRatio_le_integralityGap [Nonempty D] {Λ : Set ((Fin k → D) → ℝ)}
    (hΛ : ∀ P ∈ Λ, ∀ x, 0 ≤ P x) {n : ℕ} {I : WeightedGCSP (Fin n) D k}
    (hI : IsNormalizedInstanceOf Λ I) (hpos : 0 < I.sdpValue) :
    gapRatio Λ ≤ I.integralityGap :=
  gapRatio_eq Λ ▸ csInf_le ⟨0, bddBelow_gapRatioSet hΛ⟩ ⟨n, I, hI, hpos, rfl⟩
/-- Every normalized `Λ`-instance with `c ≤ I.sdpValue` has `gapCurve Λ c ≤ I.integralOpt`. -/
theorem gapCurve_le_integralOpt [Nonempty D] {Λ : Set ((Fin k → D) → ℝ)} {L c : ℝ}
    (hΛ : ∀ P ∈ Λ, ∀ x, L ≤ P x) {n : ℕ} {I : WeightedGCSP (Fin n) D k}
    (hI : IsNormalizedInstanceOf Λ I) (hc : c ≤ I.sdpValue) : gapCurve Λ c ≤ I.integralOpt := by
  rw [gapCurve_eq]
  refine csInf_le ⟨L, ?_⟩ ⟨n, I, hI, hc, rfl⟩
  rintro _ ⟨m, J, hJ, _, rfl⟩
  have hJ' := (isNormalizedInstanceOf_iff Λ J).mp hJ
  have hle : L ≤ J.eval (fun _ => Classical.arbitrary D) := by
    calc L = ∑ c' : Fin J.constraints.length, (J.constraints.get c').weight * L := by
          rw [← Finset.sum_mul, ← WeightedGCSP.totalWeight_eq_sum_fin, hJ'.2.1, one_mul]
      _ ≤ _ := by
          rw [WeightedGCSP.eval_eq_sum_fin]
          exact Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left
            (hΛ _ (hJ'.2.2 _ (List.get_mem _ _)) _) (J.nonnegWeights_iff_get.mp hJ'.1 c')
  exact hle.trans (J.eval_le_integralOpt _)
/-- For nonnegative payoffs, `gapRatio Λ * c ≤ gapCurve Λ c` whenever `0 < c` is attained. -/
theorem gapRatio_mul_le_gapCurve [Nonempty D] {Λ : Set ((Fin k → D) → ℝ)} {c : ℝ}
    (hΛ : ∀ P ∈ Λ, ∀ x, 0 ≤ P x) (hc0 : 0 < c)
    (hne : ∃ (n : ℕ) (I : WeightedGCSP (Fin n) D k), IsNormalizedInstanceOf Λ I ∧ c ≤ I.sdpValue) :
    gapRatio Λ * c ≤ gapCurve Λ c := by
  obtain ⟨n₀, I₀, hI₀, hc₀⟩ := hne
  rw [gapCurve_eq]
  refine le_csInf ⟨I₀.integralOpt, n₀, I₀, hI₀, hc₀, rfl⟩ ?_
  rintro _ ⟨m, J, hJ, hJc, rfl⟩
  have hJpos : 0 < J.sdpValue := hc0.trans_le hJc
  have hgr0 : 0 ≤ gapRatio Λ :=
    gapRatio_eq Λ ▸ le_csInf ⟨J.integralityGap, m, J, hJ, hJpos, rfl⟩ (bddBelow_gapRatioSet hΛ)
  exact (mul_le_mul_of_nonneg_left hJc hgr0).trans ((J.hasRoundingRatio_iff _).mp
    ((WeightedGCSP.hasRoundingRatio_iff_le_integralityGap hJpos _).mpr
      (gapRatio_le_integralityGap hΛ hJ hJpos)))
end GapCurve
/-! ### 8. Concrete boundary and non-vacuity witnesses -/
section Witnesses
/-- Non-vacuity witness: on `threeCycleMaxCutWitness` (`obj = 3 / 4`), every dictator passes
`DICT^{1 / 16}` with expected payoff at least `5 / 8`. -/
private example (j : Fin 2) :
    (5 / 8 : ℝ) ≤ dictatorTest threeCycleMaxCutWitness (1 / 16) (by norm_num) (by norm_num) 2
      (dictatorFn 2 j) := by
  have hw : threeCycleMaxCut.NonnegWeights := (WeightedGCSP.nonnegWeights_iff _).mpr fun c hc => by
    simp only [threeCycleMaxCut, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num
  have hb : threeCycleMaxCut.PayoffBounded 0 1 :=
    (WeightedGCSP.payoffBounded_iff _ _ _).mpr fun c hc x => by
      simp only [threeCycleMaxCut, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> dsimp only <;> split_ifs <;> simp
  have htot : threeCycleMaxCut.totalWeight = 1 := by
    norm_num [WeightedGCSP.totalWeight, threeCycleMaxCut]
  have hcomp := le_dictatorTest_dictatorFn threeCycleMaxCutWitness (1 / 16) (by norm_num)
    (by norm_num) j hw hb
  rw [threeCycleMaxCutWitness_obj, htot] at hcomp
  linarith
/-- Non-vacuity witness: `BasicSdpSolution.uniform threeCycleMaxCut` admits a `BooleanSdpEncoding`
realizing 2-ary Max-Cut over the 3-cycle (using `uniform threeCycleMaxCut`, since
`threeCycleMaxCutWitness` is non-exposed without public `localDist`/`vec` equations). -/
private example :
    Nonempty (BooleanSdpEncoding (fun () => 2)
      (fun () xs => match xs with | [a, b] => a != b | _ => false)
      threeCycleMaxCut (BasicSdpSolution.uniform threeCycleMaxCut)) := by
  let S := BasicSdpSolution.uniform threeCycleMaxCut
  let draws : Fin 4 → Fin 2 → Bool :=
    ![![false, false], ![false, true], ![true, false], ![true, true]]
  have hlocal (c : Fin threeCycleMaxCut.constraints.length) (x : Fin 2 → Bool) :
      S.localDist c x = 1 / 4 := by
    have hcard : (univ.filter fun σ : Fin 3 → Bool =>
        (fun r : Fin 2 => σ ((threeCycleMaxCut.constraints.get c).scope r)) = x).card = 2 := by
      have hx : x = ![x 0, x 1] := funext fun r => by fin_cases r <;> rfl
      rw [hx]
      fin_cases c <;> cases x 0 <;> cases x 1 <;> decide
    rw [BasicSdpSolution.uniform_localDist, hcard]
    norm_num
  refine ⟨⟨3, by decide, 4, by decide, id, fun _ => (), fun _ => rfl, ?_, fun _ => draws,
    ?_, ?_, ?_⟩⟩
  · intro c x
    fin_cases c <;> cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [threeCycleMaxCut, List.ofFn_succ, h0, h1]
  · intro c
    change (threeCycleMaxCut.constraints.get c).weight =
      ((univ.filter fun m : Fin threeCycleMaxCut.constraints.length => m = c).card : ℝ) / 3
    rw [Finset.filter_eq', ite_eq_left (mem_univ c), Finset.card_singleton]
    fin_cases c <;> norm_num [threeCycleMaxCut]
  · intro c x
    have hcard : (univ.filter fun l : Fin 4 => draws l = x).card = 1 := by
      have hx : x = ![x 0, x 1] := funext fun r => by fin_cases r <;> rfl
      rw [hx]
      cases x 0 <;> cases x 1 <;> decide
    rw [hlocal, hcard]
    norm_num
  · intro s a
    let cs : Fin threeCycleMaxCut.constraints.length := s
    have hsc : (threeCycleMaxCut.constraints.get cs).scope 0 = s := by fin_cases s <;> rfl
    have hpmf := varDist_pmf_eq_localPairProb S cs 0 a
    rw [hsc, varDist_pmf, localPairProb_def] at hpmf
    have hcard : (univ.filter fun x : Fin 2 → Bool => x 0 = a).card = 2 := by cases a <;> decide
    rw [hpmf]
    simp only [hlocal, and_self, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
end Witnesses

end Cslib.PCP.Raghavendra
