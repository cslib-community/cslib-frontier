/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.PatternMatrix
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Algebra.Polynomial.DyadicSignProduct
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.IndividualDegreeEval
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Threshold degree of the intersection of two halfspaces

This module formalizes upper and lower bounds on the polynomial threshold function (PTF) degree
(`BitString.IsPTF`) and rational-approximation degree (`BitString.HasRationalApprox`) of
intersections of integer-weight halfspaces (`WeightedThreshold.ltfEval`), together with
pattern-matrix discrepancy and communication-complexity corollaries.

## Main results

1. **Beigel–Reingold–Spielman and Newman `O(M)` (`O(log W_margin)`) upper bounds**
   [BeigelReingoldSpielman1995], [Newman1964]:
   * `Cslib.BitString.hasRationalApprox_ltfEval`: every integer-weight halfspace with odd-shifted
     margin `|2 * (∑ i, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M` admits a rational approximation of
     degree `2 * s * (M + 1)` and error `< 2 / 3 ^ (2 * s)` (directly reusing
     `Polynomial.three_mul_abs_prod_two_pow_sub_le` from `DyadicSignProduct.lean`).
   * `Cslib.BitString.isPTF_and_of_hasRationalApprox`: any two Boolean functions admitting
     rational approximations of degrees `d₁, d₂` with errors `ε₁ + ε₂ ≤ 1` have conjunction
     represented by a PTF of degree at most `d₁ + d₂`.
   * `Cslib.BitString.isPTF_and_ltfEval`: the intersection of any two integer-weight halfspaces
     with odd-shifted margin bound `W_margin = 2 ^ M` has PTF degree at most `4 * (M + 1)`
     (`O(log W_margin)`, parameterized directly by the margin exponent `M`, distinct from the
     per-coordinate weight ceiling `W` in `exists_two_ltfEval_threshold_degree_bounds`).
   * `Cslib.BitString.isPTF_all_ltfEval`: the intersection of `k` integer-weight halfspaces with
     odd-shifted margin bound `W_margin = 2 ^ M` has PTF degree at most `2 * k * s * (M + 1)`
     whenever `3 * k ≤ 3 ^ (2 * s)` (`O(k · log k · log W_margin)`).

2. **Sherstov's one-way rational-approximation necessity lemma for conjunctions**
   [Sherstov2013Halfspaces]:
   * `Cslib.BitString.hasRationalApprox_or_of_isPTF_and`: if `f(x) && g(y)` on disjoint variables
     is a degree-`d` PTF, then either `f` or `g` admits a degree-`d` rational approximation with
     uniform error `< 4 / 5` (one-way implication with a disjunction; the converse
     `isPTF_and_of_hasRationalApprox` requires rational approximations of both factors with
     `ε₁ + ε₂ ≤ 1`). Proved via Hahn–Banach separation (`geometric_hahn_banach_open`) and an
     explicit four-quadrant bilinear dual matrix.

3. **Newman's univariate rational-approximation lower bound and `MAJ_n ∧ MAJ_n = Θ(log n)`**
   [Newman1964], [Sherstov2013Halfspaces]:
   * `Cslib.BitString.le_two_mul_natDegree_of_univariate_rational_approx`: any univariate rational
     approximation `(p, q)` of degree `≤ d` approximating `sgn(t)` to error `< 4 / 5` on
     `{±(R ^ 2) ^ i | i < k}` (`17 ≤ R`) satisfies `k ≤ 2 * d`, proved via complex factorization
     (`IsAlgClosed.splits`) and a finite geometric root-exclusion product bound.
   * `Cslib.BitString.isPTF_and_majority` and `Cslib.BitString.not_isPTF_and_majority_of_pow_le`:
     tight `Θ(log n)` threshold degree for the intersection of two majority functions
     `majority n (x) && majority n (y)` (settling the O'Donnell–Servedio conjecture).

4. **Explicit `Θ(√n)` and `Ω(min(√n, log W))` two-halfspace threshold-degree bounds**
   [Sherstov2013Halfspaces]:
   * `Cslib.BitString.dyadicBlockHalfspace`: an explicit integer-weight halfspace (`ltfEval`) on
     `(L + 1) * (d + 1)` bits with per-coordinate weights in `[-2 ^ L, 2 ^ L]` formed from `d + 1`
     copies of each power `2 ^ t` (`t < L`) minus `2 ^ L` times `d + 1` carry-subtraction bits.
   * `Cslib.BitString.not_hasRationalApprox_dyadicBlockHalfspace` and
     `Cslib.BitString.not_isPTF_and_dyadicBlockHalfspace`: whenever `20 * d < L`,
     `dyadicBlockHalfspace L d` has no degree-`d` `(4 / 5)`-rational approximation and the
     intersection of two disjoint copies has threshold degree `> d`, matching the BRS upper bound
     `isPTF_and_dyadicBlockHalfspace` up to constants (`Θ(√N)` at `L = 20 * d + 1`; both upper and
     lower bounds sit strictly below the trivial degree ceiling `N` starting at `d = 2`, `N = 252`).
   * `Cslib.BitString.twoHalfspacesFin`, `Cslib.BitString.not_isPTF_twoHalfspacesFin`,
     `Cslib.BitString.isPTF_twoHalfspacesFin`: re-indexed `Fin N → Bool` explicit two-halfspace
     intersections achieving threshold degree `Ω(min(√N, log W))` and tight `Θ(√N)` (for
     per-coordinate weight ceiling `W`).

5. **Pattern-matrix discrepancy and randomized communication lower bounds**
   [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]:
   * `Cslib.Communication.exists_discrepancy_patternFun_le_of_not_isPTF`: any Boolean function with
     `¬ IsPTF d f` lifts to a distribution `ν` on the `(N, k)`-pattern matrix with
     `discrepancy ν (patternFun N k f) ≤ 1 / √(k ^ (d + 1))`.
   * `Cslib.BitString.exists_discrepancy_patternFun_twoHalfspacesFin_le`,
     `Cslib.BitString.publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge`,
     `Cslib.BitString.privateCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge`: `2 ^ (-Ω(√N))`
     discrepancy, weakly unbounded-error (`PP`), and `Ω(√N)` / `Ω(min(√N, log W))` bounded-error
     randomized communication lower bounds for the pattern-matrix lift of two halfspaces.

## Scope

This module formalizes the Beigel–Reingold–Spielman / Newman `O(M)` (`O(log W_margin)`) upper
bounds together with Sherstov's *SIAM J. Comput.* 2013 (`FOCS 2009`) results (`Θ(log n)` for
`MAJ_n ∧ MAJ_n`, the one-way disjunctive rational-approximation necessity lemma for disjoint
conjunctions paired with the two-factor `ε₁ + ε₂ ≤ 1` converse, and the explicit `Θ(√n)` /
`Ω(min(√n, log W))` two-halfspace lower bounds and pattern-matrix corollaries, where both `Θ(√N)`
halves beat the trivial ceiling `N` from `d = 2`, `N = 252`). The subsequent non-constructive
`Ω(√n) → Ω(n)` upgrade from Sherstov (STOC 2010 / *Combinatorica* 2013) and the explicit `Ω(n)`
hardest-halfspace construction remain open for follow-up work.

Primary journal texts were not consulted for section or theorem numbering, so citations reference
entries only without theorem numbers.

## References

* [R. Beigel, N. Reingold, D. A. Spielman, *PP Is Closed under Intersection*]
  [BeigelReingoldSpielman1995]
* [D. J. Newman, *Rational Approximation to `|x|`*][Newman1964]
* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [A. A. Sherstov, *The Intersection of Two Halfspaces Has High Threshold Degree*]
  [Sherstov2013Halfspaces]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Cslib.Circuits.Boolean.WeightedThreshold Cslib.Communication Finset Polynomial
open scoped BigOperators

/-! ### Part 1: Rational approximation and Beigel–Reingold–Spielman / Newman upper bounds -/

/-- A Boolean function `f` on `ι → Bool` admits a *rational approximation of degree at most `d`
and error `< ε`* if there exist real functions `p, q ∈ lowDegree ℝ ι d` with `q > 0` everywhere
such that `|p x / q x - signVal (f x)| < ε` for all `x` [Sherstov2013Halfspaces]. -/
@[expose] def HasRationalApprox {ι : Type*}
    (d : ℕ) (ε : ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ p q : (ι → Bool) → ℝ,
    p ∈ lowDegree ℝ ι d ∧ q ∈ lowDegree ℝ ι d ∧
    (∀ x, 0 < q x) ∧ ∀ x, |p x / q x - signVal (f x)| < ε

/-- Raising the degree or error bound preserves `HasRationalApprox`. -/
theorem HasRationalApprox.mono {ι : Type*}
    {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ} {f : (ι → Bool) → Bool}
    (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) (h : HasRationalApprox d₁ ε₁ f) :
    HasRationalApprox d₂ ε₂ f := by
  obtain ⟨p, q, hp, hq, hq_pos, herr⟩ := h
  exact ⟨p, q, lowDegree_mono hd hp, lowDegree_mono hd hq, hq_pos,
    fun x => (herr x).trans_le hε⟩

/-- Helper: an integer-weight linear form `x ↦ 2 * (∑ a i * x_i - θ) + 1` has degree at most `1`
in `lowDegree ℝ ι 1`. -/
private theorem oddShiftLinear_mem_lowDegree {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (θ : ℤ) :
    (fun x : ι → Bool => (2 : ℝ) * (∑ i : ι, (a i : ℝ) * (x i).toNat - (θ : ℝ)) + 1) ∈
      lowDegree ℝ ι 1 := by
  have hsum : (fun x : ι → Bool => ∑ i : ι, (a i : ℝ) * (x i).toNat) ∈ lowDegree ℝ ι 1 := by
    have heq : (fun x : ι → Bool => ∑ i : ι, (a i : ℝ) * (x i).toNat) =
        ∑ i : ι, (a i : ℝ) • (fun x : ι → Bool => bitVal ℝ (x i)) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp [bitVal]
    rw [heq]
    exact sum_mem_lowDegree _ fun i _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree i)
  have hsub : (fun x : ι → Bool => ∑ i : ι, (a i : ℝ) * (x i).toNat - (θ : ℝ)) ∈
      lowDegree ℝ ι 1 := Submodule.sub_mem _ hsum (const_mem_lowDegree 1 (θ : ℝ))
  exact Submodule.add_mem _ (Submodule.smul_mem _ (2 : ℝ) hsub) (const_mem_lowDegree 1 1)

/-- Helper: the dyadic sign product `(∏ j ∈ range (M + 1), (2 ^ j + g x)) ^ (2 * s)` has degree at
most `2 * s * (M + 1)` whenever `g ∈ lowDegree ℝ ι 1`. -/
private theorem dyadicProd_mem_lowDegree {ι : Type*} (M s : ℕ) {g : (ι → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ ι 1) :
    (fun x : ι → Bool => (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + g x)) ^ (2 * s)) ∈
      lowDegree ℝ ι (2 * s * (M + 1)) := by
  have hprod : (fun x : ι → Bool => ∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + g x)) ∈
      lowDegree ℝ ι (M + 1) := by
    have hfun : (fun x : ι → Bool => ∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + g x)) =
        ∏ j ∈ range (M + 1), fun x : ι → Bool => (2 : ℝ) ^ j + g x := by
      funext x; simp [Finset.prod_apply]
    rw [hfun]
    have h := prod_mem_lowDegree (range (M + 1)) (a := 1)
      (f := fun j x => (2 : ℝ) ^ j + g x) fun j _ =>
        Submodule.add_mem _ (const_mem_lowDegree 1 _) hg
    simpa [card_range] using h
  have hpow := pow_mem_lowDegree hprod (2 * s)
  exact hpow

/-- Helper: Newman–Beigel–Reingold–Spielman dyadic sign witnesses `A, B` for an integer-weight
halfspace with odd-shifted margin bounded by `2 ^ M`. -/
private theorem exists_dyadic_ltf_pair {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (θ : ℤ) (M s : ℕ)
    (hM : ∀ x : ι → Bool, |2 * (∑ i : ι, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M) :
    ∃ A B : (ι → Bool) → ℝ,
      A ∈ lowDegree ℝ ι (2 * s * (M + 1)) ∧
      B ∈ lowDegree ℝ ι (2 * s * (M + 1)) ∧
      (∀ x, 0 ≤ A x) ∧ (∀ x, 0 ≤ B x) ∧
      (∀ x, ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x = true →
        1 ≤ A x ∧ (3 : ℝ) ^ (2 * s) * B x ≤ A x) ∧
      (∀ x, ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x = false →
        1 ≤ B x ∧ (3 : ℝ) ^ (2 * s) * A x ≤ B x) := by
  let g : (ι → Bool) → ℝ := fun x =>
    (2 : ℝ) * (∑ i : ι, (a i : ℝ) * (x i).toNat - (θ : ℝ)) + 1
  let A : (ι → Bool) → ℝ := fun x => (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + g x)) ^ (2 * s)
  let B : (ι → Bool) → ℝ := fun x => (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j - g x)) ^ (2 * s)
  have hg : g ∈ lowDegree ℝ ι 1 := oddShiftLinear_mem_lowDegree a θ
  have hB_deg : B ∈ lowDegree ℝ ι (2 * s * (M + 1)) := by
    have hBeq : B = fun x => (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + (-g x))) ^ (2 * s) :=
      funext fun x => by simp [B, sub_eq_add_neg]
    exact hBeq ▸ dyadicProd_mem_lowDegree M s (Submodule.neg_mem _ hg)
  have hg_int (x : ι → Bool) :
      g x = ((2 * (∑ i : ι, a i * (x i).toNat - θ) + 1 : ℤ) : ℝ) := by
    simp only [g, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_sum,
      Int.cast_natCast, Int.cast_one]
  have hg_abs_le (x : ι → Bool) : |g x| ≤ (2 : ℝ) ^ M := by
    rw [hg_int x]
    simpa [Int.cast_abs] using (by exact_mod_cast hM x :
      (|2 * (∑ i : ι, a i * (x i).toNat - θ) + 1| : ℝ) ≤ ((2 ^ M : ℤ) : ℝ))
  have hpair {z : ℝ} (hge1 : 1 ≤ z) (hleM : z ≤ (2 : ℝ) ^ M) :
      1 ≤ (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + z)) ^ (2 * s) ∧
      (3 : ℝ) ^ (2 * s) * (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j - z)) ^ (2 * s) ≤
        (∏ j ∈ range (M + 1), ((2 : ℝ) ^ j + z)) ^ (2 * s) := by
    refine ⟨one_le_pow₀ ((by simp : (1 : ℝ) = ∏ _j ∈ range (M + 1), (1 : ℝ)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ =>
        by linarith [one_le_pow₀ (a := (2 : ℝ)) (by norm_num) (n := j)])), ?_⟩
    have hpow := pow_le_pow_left₀ (by positivity)
      (Polynomial.three_mul_abs_prod_two_pow_sub_le hge1 hleM) (2 * s)
    rwa [mul_pow, Even.pow_abs (even_two_mul s)] at hpow
  refine ⟨A, B, dyadicProd_mem_lowDegree M s hg, hB_deg,
    fun _ => Even.pow_nonneg (even_two_mul s) _, fun _ => Even.pow_nonneg (even_two_mul s) _,
    fun x hx => ?_, fun x hx => ?_⟩
  · have hle_real : (θ : ℝ) ≤ ∑ i : ι, (a i : ℝ) * (x i).toNat := by simpa [ltfEval] using hx
    exact hpair (by simp only [g]; linarith) ((le_abs_self _).trans (hg_abs_le x))
  · have hlt_int : ∑ i : ι, a i * (x i).toNat < θ := by
      have hlt_real : ∑ i : ι, (a i : ℝ) * (x i).toNat < (θ : ℝ) := by simpa [ltfEval] using hx
      exact_mod_cast (by simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hlt_real :
        ((∑ i : ι, a i * (x i).toNat : ℤ) : ℝ) < (θ : ℝ))
    have hge1 : 1 ≤ -g x := by
      rw [hg_int x]
      exact_mod_cast (by omega : (1 : ℤ) ≤ -(2 * (∑ i : ι, a i * (x i).toNat - θ) + 1))
    simpa only [A, B, sub_eq_add_neg, neg_neg] using
      hpair hge1 ((le_abs_self _).trans (by rw [abs_neg]; exact hg_abs_le x))

/-- **Newman / Beigel–Reingold–Spielman rational approximation of a halfspace**
[Newman1964], [BeigelReingoldSpielman1995]: any integer-weight halfspace with odd-shifted margin
bounded by `2 ^ M` admits a rational approximation of degree `2 * s * (M + 1)` and uniform error
strictly less than `2 / 3 ^ (2 * s)`. -/
theorem hasRationalApprox_ltfEval {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (θ : ℤ) (M s : ℕ)
    (hM : ∀ x : ι → Bool, |2 * (∑ i : ι, a i * (x i).toNat - θ) + 1| ≤ 2 ^ M) :
    HasRationalApprox (2 * s * (M + 1)) (2 / (3 : ℝ) ^ (2 * s))
      (ltfEval (fun i => (a i : ℝ)) (θ : ℝ)) := by
  obtain ⟨A, B, hA_deg, hB_deg, hA_nn, hB_nn, htrue, hfalse⟩ :=
    exists_dyadic_ltf_pair a θ M s hM
  refine ⟨B - A, A + B, Submodule.sub_mem _ hB_deg hA_deg, Submodule.add_mem _ hA_deg hB_deg,
    fun x => ?_, fun x => ?_⟩
  · cases hx : ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x
    · have hB := (hfalse x hx).1
      have hA := hA_nn x
      simp only [Pi.add_apply]
      linarith
    · have hA := (htrue x hx).1
      have hB := hB_nn x
      simp only [Pi.add_apply]
      linarith
  · have h3pos : (0 : ℝ) < (3 : ℝ) ^ (2 * s) := by positivity
    cases hx : ltfEval (fun i => (a i : ℝ)) (θ : ℝ) x
    · obtain ⟨hB1, h3A⟩ := hfalse x hx
      have hA := hA_nn x
      have hAB_pos : 0 < A x + B x := by linarith
      have hdiff : (B x - A x) / (A x + B x) - signVal false = -(2 * A x / (A x + B x)) := by
        rw [signVal_false]
        field_simp
        ring
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_lt_div_iff₀ hAB_pos h3pos]
      nlinarith
    · obtain ⟨hA1, h3B⟩ := htrue x hx
      have hB := hB_nn x
      have hAB_pos : 0 < A x + B x := by linarith
      have hdiff : (B x - A x) / (A x + B x) - signVal true = 2 * B x / (A x + B x) := by
        rw [signVal_true]
        field_simp
        ring
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [hdiff, abs_of_nonneg (by positivity), div_lt_div_iff₀ hAB_pos h3pos]
      nlinarith

/-- **Conjunction of two rational-approximable Boolean functions is a PTF**
[BeigelReingoldSpielman1995], [Sherstov2013Halfspaces]: if `f` and `g` admit rational
approximations of degrees `d₁` and `d₂` on the same cube `ι → Bool` with errors `ε₁ + ε₂ ≤ 1`,
then `f && g` is a PTF of degree at most `d₁ + d₂` (via the clearing polynomial
`p₁ * q₂ + p₂ * q₁ + q₁ * q₂`). -/
theorem isPTF_and_of_hasRationalApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ + ε₂ ≤ 1) {f g : (ι → Bool) → Bool}
    (hf : HasRationalApprox d₁ ε₁ f) (hg : HasRationalApprox d₂ ε₂ g) :
    IsPTF (d₁ + d₂) (fun x => f x && g x) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hq₁_pos, herr₁⟩ := hf
  obtain ⟨p₂, q₂, hp₂, hq₂, hq₂_pos, herr₂⟩ := hg
  let Q : (ι → Bool) → ℝ := p₁ * q₂ + p₂ * q₁ + q₁ * q₂
  have hQ_deg : Q ∈ lowDegree ℝ ι (d₁ + d₂) :=
    Submodule.add_mem _ (Submodule.add_mem _ (mul_mem_lowDegree hp₁ hq₂)
      (by simpa only [add_comm d₂ d₁] using mul_mem_lowDegree hp₂ hq₁))
      (mul_mem_lowDegree hq₁ hq₂)
  refine isPTF_iff.mpr ⟨Q, mem_lowDegree_iff_fourierCoeff_eq_zero.mp hQ_deg, fun x => ?_⟩
  have h1 := abs_lt.mp (herr₁ x)
  have h2 := abs_lt.mp (herr₂ x)
  have hq : 0 < q₁ x * q₂ x := mul_pos (hq₁_pos x) (hq₂_pos x)
  have hQ_eq : Q x = (p₁ x / q₁ x + p₂ x / q₂ x + 1) * (q₁ x * q₂ x) := by
    simp only [Q, Pi.add_apply, Pi.mul_apply]
    field_simp [(hq₁_pos x).ne', (hq₂_pos x).ne']
  rw [hQ_eq]
  cases hf' : f x <;> cases hg' : g x <;>
    simp only [hf', hg', Bool.false_and, Bool.and_false, Bool.true_and,
      signVal_false, signVal_true, one_mul, neg_one_mul] at h1 h2 ⊢ <;>
    nlinarith

/-- **Beigel–Reingold–Spielman `O(M)` (`O(log W_margin)`) PTF upper bound for two halfspaces**
[BeigelReingoldSpielman1995], [Newman1964]: the intersection of any two integer-weight halfspaces
whose odd-shifted margins are bounded by `W_margin = 2 ^ M` (parameterized by the margin exponent
`M`, distinct from the per-coordinate weight ceiling `W` in
`exists_two_ltfEval_threshold_degree_bounds`) is a PTF of degree at most `4 * (M + 1)`. -/
theorem isPTF_and_ltfEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ a₂ : ι → ℤ) (θ₁ θ₂ : ℤ) (M : ℕ)
    (hM₁ : ∀ x : ι → Bool, |2 * (∑ i : ι, a₁ i * (x i).toNat - θ₁) + 1| ≤ 2 ^ M)
    (hM₂ : ∀ x : ι → Bool, |2 * (∑ i : ι, a₂ i * (x i).toNat - θ₂) + 1| ≤ 2 ^ M) :
    IsPTF (4 * (M + 1))
      (fun x => ltfEval (fun i => (a₁ i : ℝ)) (θ₁ : ℝ) x &&
                ltfEval (fun i => (a₂ i : ℝ)) (θ₂ : ℝ) x) :=
  (isPTF_and_of_hasRationalApprox (by norm_num) (hasRationalApprox_ltfEval a₁ θ₁ M 1 hM₁)
    (hasRationalApprox_ltfEval a₂ θ₂ M 1 hM₂)).mono (by omega)

/-- **Beigel–Reingold–Spielman `O(k · log k · log W_margin)` PTF upper bound for `k` halfspaces**
[BeigelReingoldSpielman1995]: the intersection of `k` integer-weight halfspaces with odd-shifted
margin bound `W_margin = 2 ^ M` is a PTF of degree at most `2 * k * s * (M + 1)` whenever
`3 * k ≤ 3 ^ (2 * s)`. -/
theorem isPTF_all_ltfEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (a : Fin k → ι → ℤ) (θ : Fin k → ℤ) (M s : ℕ)
    (hs : 3 * k ≤ 3 ^ (2 * s))
    (hM : ∀ r : Fin k, ∀ x : ι → Bool,
      |2 * (∑ i : ι, a r i * (x i).toNat - θ r) + 1| ≤ 2 ^ M) :
    IsPTF (2 * k * s * (M + 1))
      (fun x => decide (∀ r : Fin k, ltfEval (fun i => (a r i : ℝ)) (θ r : ℝ) x = true)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isPTF_iff.mpr ⟨-(1 : (ι → Bool) → ℝ), fun S hS =>
      mem_lowDegree_iff_fourierCoeff_eq_zero.mp
        (Submodule.neg_mem _ (one_mem_lowDegree (R := ℝ) (ι := ι) 0)) S (by simpa using hS),
      fun _ => by simp [signVal_true]⟩
  choose A B hA_deg hB_deg hA_nn hB_nn htrue hfalse using
    fun r : Fin k => exists_dyadic_ltf_pair (a r) (θ r) M s (hM r)
  let Q : (ι → Bool) → ℝ := (1 / 2 : ℝ) • (∏ r : Fin k, (A r + B r)) - ∏ r : Fin k, A r
  have hdeg_eq : k * (2 * s * (M + 1)) = 2 * k * s * (M + 1) := by ring
  have hAB_prod : (∏ r : Fin k, (A r + B r)) ∈ lowDegree ℝ ι (2 * k * s * (M + 1)) := by
    simpa [hdeg_eq] using prod_mem_lowDegree (univ : Finset (Fin k))
      (f := fun r => A r + B r) fun r _ => Submodule.add_mem _ (hA_deg r) (hB_deg r)
  have hA_prod : (∏ r : Fin k, A r) ∈ lowDegree ℝ ι (2 * k * s * (M + 1)) := by
    simpa [hdeg_eq] using prod_mem_lowDegree (univ : Finset (Fin k)) (f := A) fun r _ => hA_deg r
  have hQ_deg : Q ∈ lowDegree ℝ ι (2 * k * s * (M + 1)) :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hAB_prod) hA_prod
  have h3k : (3 : ℝ) * (k : ℝ) ≤ (3 : ℝ) ^ (2 * s) := by exact_mod_cast hs
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine isPTF_iff.mpr ⟨Q, mem_lowDegree_iff_fourierCoeff_eq_zero.mp hQ_deg, fun x => ?_⟩
  have hQ_val : Q x = (1 / 2 : ℝ) * (∏ r : Fin k, (A r x + B r x)) - ∏ r : Fin k, A r x := by
    simp [Q, Finset.prod_apply]
  rw [hQ_val]
  by_cases hall : ∀ r : Fin k, ltfEval (fun i => (a r i : ℝ)) (θ r : ℝ) x = true
  · rw [decide_eq_true hall, signVal_true, neg_one_mul, neg_sub]
    have hprod_le : ∏ r : Fin k, (A r x + B r x) ≤
        (1 + 1 / (3 * (k : ℝ))) ^ k * ∏ r : Fin k, A r x := by
      calc ∏ r : Fin k, (A r x + B r x)
          ≤ ∏ r : Fin k, ((1 + 1 / (3 * (k : ℝ))) * A r x) :=
            Finset.prod_le_prod₀ (fun r _ => add_nonneg (hA_nn r x) (hB_nn r x)) fun r _ => by
              have h3kB : 3 * (k : ℝ) * B r x ≤ A r x :=
                (mul_le_mul_of_nonneg_right h3k (hB_nn r x)).trans (htrue r x (hall r)).2
              have hBle : B r x ≤ A r x / (3 * (k : ℝ)) :=
                (le_div_iff₀ (by positivity)).mpr (by linarith)
              linarith [show (1 + 1 / (3 * (k : ℝ))) * A r x = A r x + A r x / (3 * (k : ℝ)) by
                ring]
        _ = (1 + 1 / (3 * (k : ℝ))) ^ k * ∏ r : Fin k, A r x := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
    have hpow_lt_two : (1 + 1 / (3 * (k : ℝ))) ^ k < 2 := by
      have hexp1 : (1 + 1 / (3 * (k : ℝ))) ^ k ≤ Real.exp (1 / 3) :=
        (pow_le_pow_left₀ (by positivity)
          (by simpa [add_comm] using Real.add_one_le_exp (1 / (3 * (k : ℝ)))) k).trans_eq
          (by rw [← Real.exp_natCast_mul]; congr 1; field_simp)
      have hlt2 : Real.exp (1 / 3) < 2 := by
        by_contra hge
        have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (not_lt.mp hge) 3
        rw [← Real.exp_natCast_mul] at h3
        norm_num at h3
        linarith [Real.exp_one_lt_d9]
      exact hexp1.trans_lt hlt2
    have hA_prod_pos : 0 < ∏ r : Fin k, A r x :=
      Finset.prod_pos fun r _ => lt_of_lt_of_le zero_lt_one (htrue r x (hall r)).1
    nlinarith
  · rw [decide_eq_false hall, signVal_false, one_mul, sub_pos]
    push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    obtain ⟨hB1, h3A⟩ := hfalse r₀ x (Bool.eq_false_iff.mpr hr₀)
    have h3kA : 3 * (k : ℝ) * A r₀ x ≤ B r₀ x :=
      (mul_le_mul_of_nonneg_right h3k (hA_nn r₀ x)).trans h3A
    have h2A_lt : 2 * A r₀ x < A r₀ x + B r₀ x := by
      have hA0 := hA_nn r₀ x
      cast_nlinarith
    have hrest : ∏ r ∈ univ.erase r₀, A r x ≤ ∏ r ∈ univ.erase r₀, (A r x + B r x) :=
      Finset.prod_le_prod₀ (fun r _ => hA_nn r x) fun r _ => le_add_of_nonneg_right (hB_nn r x)
    have hrest_pos : 0 < ∏ r ∈ univ.erase r₀, (A r x + B r x) :=
      Finset.prod_pos fun r _ => by
        cases hrx : ltfEval (fun i => (a r i : ℝ)) (θ r : ℝ) x <;>
          [linarith [(hfalse r x hrx).1, hA_nn r x]; linarith [(htrue r x hrx).1, hB_nn r x]]
    rw [← Finset.mul_prod_erase univ (fun r => A r x) (mem_univ r₀),
      ← Finset.mul_prod_erase univ (fun r => A r x + B r x) (mem_univ r₀)]
    linarith [mul_le_mul_of_nonneg_left hrest (show 0 ≤ 2 * A r₀ x by linarith [hA_nn r₀ x]),
      mul_lt_mul_of_pos_right h2A_lt hrest_pos]

/-! ### Part 2: Sherstov's one-way rational-approximation necessity lemma for `f(x) && g(y)` -/

/-- Farkas / Hahn–Banach dual for `¬ HasRationalApprox d (4 / 5) f`: produces nonnegative weights
`a, b` (not both zero) such that `s_f · (a - b)` and `9 b - a` are both orthogonal to
`lowDegree ℝ ι d`. -/
private theorem exists_dual_of_not_hasRationalApprox_four_fifths
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {f : (ι → Bool) → Bool}
    (hnot : ¬ HasRationalApprox d (4 / 5) f) :
    ∃ a b : (ι → Bool) → ℝ,
      (∀ x, 0 ≤ a x) ∧ (∀ x, 0 ≤ b x) ∧ (0 < ∑ x, (a x + b x)) ∧
      (∀ p ∈ lowDegree ℝ ι d,
        ∑ x, (if f x then (1 : ℝ) else -1) * (a x - b x) * p x = 0) ∧
      (∀ q ∈ lowDegree ℝ ι d, ∑ x, (9 * b x - a x) * q x = 0) := by
  classical
  let E := ((ι → Bool) → ℝ) × ((ι → Bool) → ℝ)
  let sf : (ι → Bool) → ℝ := fun x => if f x then 1 else -1
  let T : (lowDegree ℝ ι d × lowDegree ℝ ι d) →ₗ[ℝ] E :=
    { toFun := fun pq =>
        (fun x => sf x * pq.1.val x - (1 / 5 : ℝ) * pq.2.val x,
         fun x => -sf x * pq.1.val x + (9 / 5 : ℝ) * pq.2.val x)
      map_add' := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ => Prod.ext
        (funext fun _ => by
          simp only [E, Prod.mk_add_mk, Submodule.coe_add, Pi.add_apply]; ring)
        (funext fun _ => by
          simp only [E, Prod.mk_add_mk, Submodule.coe_add, Pi.add_apply]; ring)
      map_smul' := fun _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ => Prod.ext
        (funext fun _ => by
          simp only [E, Prod.smul_mk, Submodule.coe_smul, Pi.smul_apply,
            RingHom.id_apply, smul_eq_mul]; ring)
        (funext fun _ => by
          simp only [E, Prod.smul_mk, Submodule.coe_smul, Pi.smul_apply,
            RingHom.id_apply, smul_eq_mul]; ring) }
  let Ppos : Set ((ι → Bool) → ℝ) := Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)
  let U : Set E := Ppos ×ˢ Ppos
  have hU_conv : Convex ℝ U :=
    (convex_pi fun _ _ => convex_Ioi (0 : ℝ)).prod (convex_pi fun _ _ => convex_Ioi (0 : ℝ))
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).prod
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi)
  have hdisj : Disjoint (LinearMap.range T : Set E) U := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, rfl⟩ ⟨hz1, hz2⟩
    have h12 (x : ι → Bool) :
        0 < sf x * p x - (1 / 5 : ℝ) * q x ∧ 0 < -sf x * p x + (9 / 5 : ℝ) * q x :=
      ⟨hz1 x (Set.mem_univ x), hz2 x (Set.mem_univ x)⟩
    have hq_pos (x : ι → Bool) : 0 < q x := by
      obtain ⟨h1, h2⟩ := h12 x
      linarith
    refine hnot ⟨-p, q, Submodule.neg_mem _ hp, hq, hq_pos, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := h12 x
    rw [Pi.neg_apply, abs_lt]
    cases hx : f x <;>
      simp only [sf, hx, ↓reduceIte, Bool.false_eq_true, signVal_true, signVal_false] at h1 h2 ⊢ <;>
      exact ⟨lt_sub_iff_add_lt.mpr ((lt_div_iff₀ (hq_pos x)).mpr (by linarith)),
        sub_lt_iff_lt_add.mpr ((div_lt_iff₀ (hq_pos x)).mpr (by linarith))⟩
  obtain ⟨L, c, hU_lt, hW_ge⟩ :=
    geometric_hahn_banach_open hU_conv hU_open (LinearMap.range T).convex hdisj.symm
  have hc_nonpos : c ≤ 0 := by simpa using hW_ge 0 (LinearMap.range T).zero_mem
  have hL_W : ∀ w ∈ LinearMap.range T, L w = 0 := fun w hw => by
    by_contra hne
    have hge := hW_ge ((-(|c| + 1) / L w) • w) ((LinearMap.range T).smul_mem _ hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hge
    linarith [neg_abs_le c]
  let a : (ι → Bool) → ℝ := fun x => -L (Pi.single x 1, 0)
  let b : (ι → Bool) → ℝ := fun x => -L (0, Pi.single x 1)
  have hL_eq (z : E) : -L z = ∑ x, a x * z.1 x + ∑ x, b x * z.2 x := by
    have hz : z = ∑ x, z.1 x • (Pi.single x (1 : ℝ), (0 : (ι → Bool) → ℝ)) +
        ∑ x, z.2 x • ((0 : (ι → Bool) → ℝ), Pi.single x (1 : ℝ)) :=
      Prod.ext
        (funext fun y => by simp [Prod.fst_add, Prod.fst_sum, Pi.single_apply])
        (funext fun y => by simp [Prod.snd_add, Prod.snd_sum, Pi.single_apply])
    conv_lhs => rw [hz]
    rw [map_add, map_sum, map_sum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => by simp only [map_smul, smul_eq_mul]; ring
  let ones : E := (fun _ => 1, fun _ => 1)
  have hones_pos : 0 < -L ones := by
    linarith [hU_lt ones ⟨fun _ _ => one_pos, fun _ _ => one_pos⟩]
  have hnonneg (z : E) (hz1 : ∀ x, 0 ≤ z.1 x) (hz2 : ∀ x, 0 ≤ z.2 x) : 0 ≤ -L z := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := L z / (-2 * L ones)
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have hmem : z + ε • ones ∈ U :=
      ⟨fun x _ => show 0 < z.1 x + ε * 1 by linarith [hz1 x],
       fun x _ => show 0 < z.2 x + ε * 1 by linarith [hz2 x]⟩
    have hlt' := hU_lt (z + ε • ones) hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt'
    have hL_ne : L ones ≠ 0 := by linarith
    have hmul : ε * (-L ones) = L z / 2 := by
      dsimp only [ε]
      field_simp [hL_ne]
    linarith
  refine ⟨a, b,
    fun x => hnonneg (Pi.single x 1, 0) (fun y => by simp [Pi.single_apply]; split_ifs <;> norm_num)
      (fun _ => le_rfl),
    fun x => hnonneg (0, Pi.single x 1) (fun _ => le_rfl)
      (fun y => by simp [Pi.single_apply]; split_ifs <;> norm_num),
    by
      have h1 := hL_eq ones
      simp only [ones, mul_one, ← Finset.sum_add_distrib] at h1
      linarith,
    fun p hp => ?_, fun q hq => ?_⟩
  · have h0 : -L (T (⟨p, hp⟩, ⟨0, Submodule.zero_mem _⟩)) = 0 := by
      rw [hL_W _ ⟨_, rfl⟩, neg_zero]
    rw [hL_eq, ← Finset.sum_add_distrib] at h0
    convert h0 using 1
    exact Finset.sum_congr rfl fun x _ => by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, sf, Pi.zero_apply]
      ring
  · have h0 : -L (T (⟨0, Submodule.zero_mem _⟩, ⟨q, hq⟩)) = 0 := by
      rw [hL_W _ ⟨_, rfl⟩, neg_zero]
    rw [hL_eq, ← Finset.sum_add_distrib] at h0
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have h5 : ∑ x, (9 * b x - a x) * q x =
        5 * ∑ x, (a x * (sf x * 0 - 1 / 5 * q x) + b x * (-sf x * 0 + 9 / 5 * q x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h5, h0, mul_zero]

/-- Helper for `hasRationalApprox_or_of_isPTF_and`: orthogonality of the two dual functions to `1`
forces positive `a`-mass on `{h = true}`. -/
private theorem exists_true_pos_of_dual_orth {α : Type*} [Fintype α] [DecidableEq α]
    {h : (α → Bool) → Bool} {u v : (α → Bool) → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hpos : 0 < ∑ x, (u x + v x))
    (h1 : ∑ x, (if h x then (1 : ℝ) else -1) * (u x - v x) * 1 = 0)
    (h2 : ∑ x, (9 * v x - u x) * 1 = 0) :
    ∃ x₀ : α → Bool, h x₀ = true ∧ 0 < u x₀ := by
  have h2' : 9 * (∑ x, v x) = ∑ x, u x := by
    simp only [mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    linarith
  have hv_pos : 0 < ∑ x, v x := by
    rw [Finset.sum_add_distrib] at hpos
    linarith
  have htwice : 2 * ∑ x ∈ univ.filter (fun x => h x = true), (u x - v x) = ∑ x, (u x - v x) := by
    have hsum : ∑ x, ((if h x then (1 : ℝ) else -1) + 1) * (u x - v x) =
        2 * ∑ x ∈ univ.filter (fun x => h x = true), (u x - v x) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by cases h x <;> norm_num
    rw [← hsum]
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
    simp only [mul_one] at h1
    rw [h1, zero_add]
  have hAT_pos : 0 < ∑ x ∈ univ.filter (fun x => h x = true), u x := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htwice
    linarith [Finset.sum_nonneg (s := univ.filter (fun x => h x = true)) fun x _ => hv x]
  by_contra hall
  push Not at hall
  exact (Finset.sum_nonpos fun x hx => hall x (mem_filter.mp hx).2).not_gt hAT_pos

/-- Four-quadrant bilinear dual contradiction for Sherstov's rational-approximation lemma:
no matrix `P` strictly positive exactly on `{f = true} × {g = true}` can have every row and column
orthogonal to both pairs of `(4 / 5)`-rational-approximation duals for `f` and `g`. -/
private theorem false_of_fourQuadrant_dual {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → Bool) → Bool} {g : (κ → Bool) → Bool} {P : (ι → Bool) → (κ → Bool) → ℝ}
    {a b : (ι → Bool) → ℝ} {a' b' : (κ → Bool) → ℝ}
    (hP_pos : ∀ x y, (f x = true ∧ g y = true → 0 < P x y) ∧
      (¬ (f x = true ∧ g y = true) → P x y < 0))
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x)
    (ha'_nn : ∀ y, 0 ≤ a' y) (hb'_nn : ∀ y, 0 ≤ b' y)
    (hcol₁ : ∀ x, ∑ y, (if g y then (1 : ℝ) else -1) * (a' y - b' y) * P x y = 0)
    (hcol₂ : ∀ x, ∑ y, (9 * b' y - a' y) * P x y = 0)
    (hrow₁ : ∀ y, ∑ x, (if f x then (1 : ℝ) else -1) * (a x - b x) * P x y = 0)
    (hrow₂ : ∀ y, ∑ x, (9 * b x - a x) * P x y = 0)
    (hx₀ : ∃ x₀, f x₀ = true ∧ 0 < a x₀) (hy₀ : ∃ y₀, g y₀ = true ∧ 0 < a' y₀) :
    False := by
  let φ₁ : (ι → Bool) → ℝ := fun x => (if f x then 1 else -1) * (a x - b x)
  let φ₂ : (ι → Bool) → ℝ := fun x => 9 * b x - a x
  let ψ₁ : (κ → Bool) → ℝ := fun y => (if g y then 1 else -1) * (a' y - b' y)
  let ψ₂ : (κ → Bool) → ℝ := fun y => 9 * b' y - a' y
  let u₁ : (ι → Bool) → ℝ := fun x => if f x then 2 * a x + 4 * b x else a x - 5 * b x
  let u₂ : (ι → Bool) → ℝ := fun x => if f x then 2 * b x else -a x - 3 * b x
  let v₁ : (κ → Bool) → ℝ := fun y => if g y then 2 * a' y + 4 * b' y else a' y - 5 * b' y
  let v₂ : (κ → Bool) → ℝ := fun y => if g y then 2 * b' y else -a' y - 3 * b' y
  let Ψ : (ι → Bool) → (κ → Bool) → ℝ := fun x y =>
    u₁ x * ψ₁ y + u₂ x * ψ₂ y + φ₁ x * v₁ y + φ₂ x * v₂ y
  have hsum_zero : ∑ x, ∑ y, Ψ x y * P x y = 0 := by
    have hcol (u : (ι → Bool) → ℝ) (ψ : (κ → Bool) → ℝ) (hc : ∀ x, ∑ y, ψ y * P x y = 0) :
        ∑ x, ∑ y, u x * ψ y * P x y = 0 :=
      Finset.sum_eq_zero fun x _ => by
        simpa only [Finset.mul_sum, mul_assoc, mul_zero] using congrArg (u x * ·) (hc x)
    have hrow (φ : (ι → Bool) → ℝ) (v : (κ → Bool) → ℝ) (hr : ∀ y, ∑ x, φ x * P x y = 0) :
        ∑ x, ∑ y, φ x * v y * P x y = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y _ => by
        simpa only [Finset.mul_sum, mul_left_comm, mul_assoc, mul_zero] using
          congrArg (v y * ·) (hr y)
    simp only [Ψ, add_mul, Finset.sum_add_distrib]
    rw [hcol u₁ ψ₁ hcol₁, hcol u₂ ψ₂ hcol₂, hrow φ₁ v₁ hrow₁, hrow φ₂ v₂ hrow₂]
    ring
  have hterm_nn (x : ι → Bool) (y : κ → Bool) : 0 ≤ Ψ x y * P x y := by
    obtain ⟨hP_T, hP_F⟩ := hP_pos x y
    cases hfx : f x <;> cases hgy : g y <;>
      simp only [Ψ, u₁, u₂, v₁, v₂, φ₁, φ₂, ψ₁, ψ₂, hfx, hgy, ↓reduceIte, Bool.false_eq_true]
    · nlinarith [hP_F (by simp [hfx]), mul_nonneg (hb_nn x) (hb'_nn y)]
    · nlinarith [hP_F (by simp [hfx]), mul_nonneg (ha_nn x) (hb'_nn y)]
    · nlinarith [hP_F (by simp [hgy]), mul_nonneg (hb_nn x) (ha'_nn y)]
    · nlinarith [hP_T ⟨hfx, hgy⟩, mul_nonneg (ha_nn x) (ha'_nn y), mul_nonneg (hb_nn x) (hb'_nn y)]
  obtain ⟨x₀, hx₀_true, ha₀_pos⟩ := hx₀
  obtain ⟨y₀, hy₀_true, ha'₀_pos⟩ := hy₀
  have hstrict : 0 < Ψ x₀ y₀ * P x₀ y₀ := by
    have hΨ_eq : Ψ x₀ y₀ = 4 * a x₀ * a' y₀ + 28 * b x₀ * b' y₀ := by
      simp only [Ψ, u₁, u₂, v₁, v₂, φ₁, φ₂, ψ₁, ψ₂, hx₀_true, hy₀_true, ↓reduceIte]
      ring
    rw [hΨ_eq]
    exact mul_pos (by nlinarith [mul_pos ha₀_pos ha'₀_pos, mul_nonneg (hb_nn x₀) (hb'_nn y₀)])
      ((hP_pos x₀ y₀).1 ⟨hx₀_true, hy₀_true⟩)
  have hsum_pos : 0 < ∑ x, ∑ y, Ψ x y * P x y :=
    Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => hterm_nn x y)
      ⟨x₀, mem_univ x₀, Finset.sum_pos' (fun y _ => hterm_nn x₀ y) ⟨y₀, mem_univ y₀, hstrict⟩⟩
  linarith

/-- **One-way rational-approximation necessity lemma for disjoint conjunctions**
[Sherstov2013Halfspaces]: if the disjoint-variable conjunction
`f (z ∘ Sum.inl) && g (z ∘ Sum.inr)` is a PTF of degree at most `d`, then either `f` or `g`
admits a degree-`d` rational approximation with error `< 4 / 5`. (This is a one-way lemma with a
disjunction; the converse `isPTF_and_of_hasRationalApprox` requires rational approximations of
both `f` and `g` with `ε₁ + ε₂ ≤ 1`.) -/
theorem hasRationalApprox_or_of_isPTF_and {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {f : (ι → Bool) → Bool} {g : (κ → Bool) → Bool}
    (hptf : IsPTF d (fun z : ι ⊕ κ → Bool => f (z ∘ Sum.inl) && g (z ∘ Sum.inr))) :
    HasRationalApprox d (4 / 5) f ∨ HasRationalApprox d (4 / 5) g := by
  by_contra hboth
  push Not at hboth
  obtain ⟨a, b, ha_nn, hb_nn, hab_pos, hφ₁_orth, hφ₂_orth⟩ :=
    exists_dual_of_not_hasRationalApprox_four_fifths hboth.1
  obtain ⟨a', b', ha'_nn, hb'_nn, hab'_pos, hψ₁_orth, hψ₂_orth⟩ :=
    exists_dual_of_not_hasRationalApprox_four_fifths hboth.2
  obtain ⟨p, hp_deg_fc, hp_sign⟩ := isPTF_iff.mp hptf
  have hp_deg : p ∈ lowDegree ℝ (ι ⊕ κ) d := mem_lowDegree_iff_fourierCoeff_eq_zero.mpr hp_deg_fc
  let P : (ι → Bool) → (κ → Bool) → ℝ := fun x y => -p (Sum.elim x y)
  have hP_pos (x : ι → Bool) (y : κ → Bool) :
      (f x = true ∧ g y = true → 0 < P x y) ∧ (¬ (f x = true ∧ g y = true) → P x y < 0) := by
    have hs := hp_sign (Sum.elim x y)
    rw [show Sum.elim x y ∘ Sum.inl = x from rfl, show Sum.elim x y ∘ Sum.inr = y from rfl] at hs
    cases hfx : f x <;> cases hgy : g y <;>
      simp only [hfx, hgy, Bool.false_and, Bool.and_false, Bool.true_and,
        signVal_false, signVal_true, one_mul, neg_one_mul] at hs
    · exact ⟨fun h => (Bool.false_ne_true h.1).elim, fun _ => by simp only [P]; linarith⟩
    · exact ⟨fun h => (Bool.false_ne_true h.1).elim, fun _ => by simp only [P]; linarith⟩
    · exact ⟨fun h => (Bool.false_ne_true h.2).elim, fun _ => by simp only [P]; linarith⟩
    · exact ⟨fun _ => by simp only [P]; linarith, fun h => (h ⟨rfl, rfl⟩).elim⟩
  have hP_row (y : κ → Bool) : (fun x => P x y) ∈ lowDegree ℝ ι d :=
    Submodule.neg_mem _ (comp_mem_lowDegree (fun s => by
      cases s with
      | inl i => simpa using bitVal_mem_lowDegree (R := ℝ) i
      | inr j => simpa using const_mem_lowDegree (R := ℝ) (ι := ι) 1 (bitVal ℝ (y j))) hp_deg)
  have hP_col (x : ι → Bool) : (fun y => P x y) ∈ lowDegree ℝ κ d :=
    Submodule.neg_mem _ (comp_mem_lowDegree (fun s => by
      cases s with
      | inl i => simpa using const_mem_lowDegree (R := ℝ) (ι := κ) 1 (bitVal ℝ (x i))
      | inr j => simpa using bitVal_mem_lowDegree (R := ℝ) j) hp_deg)
  exact false_of_fourQuadrant_dual hP_pos ha_nn hb_nn ha'_nn hb'_nn
    (fun x => hψ₁_orth _ (hP_col x)) (fun x => hψ₂_orth _ (hP_col x))
    (fun y => hφ₁_orth _ (hP_row y)) (fun y => hφ₂_orth _ (hP_row y))
    (exists_true_pos_of_dual_orth hb_nn hab_pos
      (by simpa only [Pi.one_apply] using hφ₁_orth 1 (one_mem_lowDegree d))
      (by simpa only [Pi.one_apply] using hφ₂_orth 1 (one_mem_lowDegree d)))
    (exists_true_pos_of_dual_orth hb'_nn hab'_pos
      (by simpa only [Pi.one_apply] using hψ₁_orth 1 (one_mem_lowDegree d))
      (by simpa only [Pi.one_apply] using hψ₂_orth 1 (one_mem_lowDegree d)))

/-! ### Part 3: Newman's univariate rational lower bound and `MAJ_n ∧ MAJ_n = Θ(log n)` -/

/-- Single complex-root ratio lower bound: for `t > 0`, `a = r.re > 0`, and `x > 0` with
`min (t / a) (a / t) ≤ x` and `2 * x ≤ 1`, we have `(1 - 2 * x) * ‖(t : ℂ) + r‖ ≤ ‖(t : ℂ) - r‖`. -/
private theorem one_sub_two_mul_le_norm_sub_div_add {t x : ℝ} {r : ℂ}
    (ht : 0 < t) (ha : 0 < r.re) (hx0 : 0 ≤ x) (hx : 2 * x ≤ 1)
    (hmin : t ≤ x * r.re ∨ r.re ≤ x * t) :
    (1 - 2 * x) * ‖(t : ℂ) + r‖ ≤ ‖(t : ℂ) - r‖ := by
  have hsq : ((1 - 2 * x) * ‖(t : ℂ) + r‖) ^ 2 ≤ ‖(t : ℂ) - r‖ ^ 2 := by
    have hnorm_sub : ‖(t : ℂ) - r‖ ^ 2 = (t - r.re) ^ 2 + r.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hnorm_add : ‖(t : ℂ) + r‖ ^ 2 = (t + r.re) ^ 2 + r.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    rw [mul_pow, hnorm_sub, hnorm_add]
    have h1 : (1 - 2 * x) ^ 2 * r.im ^ 2 ≤ r.im ^ 2 := by
      have : (1 - 2 * x) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r.im]
    have h2 : (1 - 2 * x) * (t + r.re) ≤ |t - r.re| := by
      rcases hmin with hle | hle
      · have hle_ta : t ≤ r.re := by nlinarith
        rw [abs_of_nonpos (sub_nonpos.mpr hle_ta)]
        nlinarith
      · have hle_at : r.re ≤ t := by nlinarith
        rw [abs_of_nonneg (sub_nonneg.mpr hle_at)]
        nlinarith
    have h3 : (1 - 2 * x) ^ 2 * (t + r.re) ^ 2 ≤ (t - r.re) ^ 2 := by
      have hnn : 0 ≤ (1 - 2 * x) * (t + r.re) := mul_nonneg (by linarith) (by linarith)
      have := pow_le_pow_left₀ hnn h2 2
      simpa [mul_pow, sq_abs] using this
    linarith
  have hnn_lhs : 0 ≤ (1 - 2 * x) * ‖(t : ℂ) + r‖ :=
    mul_nonneg (by linarith) (norm_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn_lhs, Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Finite geometric sum bound: for `B ≥ 2` and any `m`,
`∑ j ∈ range m, (1 / B) ^ j ≤ B / (B - 1)`. -/
private theorem sum_inv_pow_le {B : ℝ} (hB : 2 ≤ B) (m : ℕ) :
    ∑ j ∈ range m, (1 / B) ^ j ≤ B / (B - 1) := by
  have hne : (1 / B : ℝ) ≠ 1 := fun h => by linarith [(div_eq_one_iff_eq (by linarith)).mp h]
  rw [geom_sum_eq hne]
  have h1 : ((1 / B) ^ m - 1) / (1 / B - 1) = (1 - (1 / B) ^ m) * B / (B - 1) := by
    have hden : (1 / B : ℝ) - 1 = -(B - 1) / B := by field_simp; ring
    rw [hden]
    field_simp [(by linarith : B ≠ 0), (by linarith : B - 1 ≠ 0)]
    ring
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / B) m]

/-- For a single complex root `r` and geometric grid `t i = (R ^ 2) ^ i` (`17 ≤ R`), excluding at
most one index gives `(3 / 4) * ∏ i ∈ S, ‖t i + r‖ ≤ ∏ i ∈ S, ‖t i - r‖`. -/
private theorem exists_bad_idx_three_fourths_prod_le {k : ℕ} {R : ℝ} (hR : 17 ≤ R) (r : ℂ) :
    ∃ bad : Finset (Fin k), #bad ≤ 1 ∧
      ∀ S : Finset (Fin k), Disjoint S bad →
        (3 / 4 : ℝ) * ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r‖ ≤
          ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) - r‖ := by
  let B : ℝ := R ^ 2
  have hR_pos : 0 < R := by linarith
  have hB_ge : 256 ≤ B := by simp only [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  by_cases hre : r.re ≤ 0
  · refine ⟨∅, by simp, fun S _ => ?_⟩
    have hprod_le : ∏ i ∈ S, ‖((B ^ (i : ℕ) : ℝ) : ℂ) + r‖ ≤
        ∏ i ∈ S, ‖((B ^ (i : ℕ) : ℝ) : ℂ) - r‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
        have hsq : ‖((B ^ (i : ℕ) : ℝ) : ℂ) + r‖ ^ 2 ≤ ‖((B ^ (i : ℕ) : ℝ) : ℂ) - r‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
            zero_add, Complex.sub_re, Complex.sub_im, zero_sub]
          nlinarith [pow_pos hB_pos (i : ℕ)]
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    linarith [Finset.prod_nonneg (s := S) fun i _ => norm_nonneg (((B ^ (i : ℕ) : ℝ) : ℂ) + r)]
  · push Not at hre
    let bad : Finset (Fin k) := univ.filter fun i : Fin k =>
      r.re / R ≤ B ^ (i : ℕ) ∧ B ^ (i : ℕ) < R * r.re
    refine ⟨bad, Finset.card_le_one.mpr fun a ha b hb => ?_, fun S hdisj => ?_⟩
    · by_contra hne
      have hstep {u v : Fin k} (hu : u ∈ bad) (hv : v ∈ bad) (hlt : u < v) : False := by
        have hu' := (mem_filter.mp hu).2
        have hv' := (mem_filter.mp hv).2
        have hpow : B * B ^ (u : ℕ) ≤ B ^ (v : ℕ) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by linarith) hlt
        have hRB : B * (r.re / R) = R * r.re := by simp only [B]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left hu'.1 hB_pos.le]
      rcases lt_or_gt_of_ne hne with h | h
      · exact hstep ha hb h
      · exact hstep hb ha h
    · let x : Fin k → ℝ := fun i =>
        if B ^ (i : ℕ) < r.re / R then B ^ (i : ℕ) / r.re else r.re / B ^ (i : ℕ)
      let y : Fin k → ℝ := fun i => 2 * x i
      have hS_out (i : Fin k) (hi : i ∈ S) : B ^ (i : ℕ) < r.re / R ∨ R * r.re ≤ B ^ (i : ℕ) := by
        by_contra hnot
        push Not at hnot
        exact Finset.disjoint_left.mp hdisj hi (mem_filter.mpr ⟨mem_univ i, hnot.1, hnot.2⟩)
      have hx_le (i : Fin k) (hi : i ∈ S) : 0 ≤ x i ∧ x i ≤ 1 / R := by
        rcases hS_out i hi with hlt | hge
        · simp only [x, hlt, ↓reduceIte]
          exact ⟨by positivity, (div_le_div_iff₀ hre hR_pos).mpr
            (by linarith [(lt_div_iff₀ hR_pos).mp hlt])⟩
        · have hnot : ¬ B ^ (i : ℕ) < r.re / R := by
            have : r.re / R ≤ R * r.re := by
              rw [div_le_iff₀ hR_pos]
              nlinarith
            linarith
          simp only [x, hnot, ↓reduceIte]
          exact ⟨by positivity, (div_le_div_iff₀ (pow_pos hB_pos _) hR_pos).mpr (by linarith)⟩
      have hy_bounds (i : Fin k) (hi : i ∈ S) : 0 ≤ y i ∧ y i ≤ 1 := by
        obtain ⟨h0, h1⟩ := hx_le i hi
        exact ⟨by linarith, by
          calc 2 * x i ≤ 2 * (1 / R) := by linarith
            _ = 2 / R := by ring
            _ ≤ 1 := (div_le_one hR_pos).mpr (by linarith)⟩
      have hfac (i : Fin k) (hi : i ∈ S) :
          (1 - y i) * ‖((B ^ (i : ℕ) : ℝ) : ℂ) + r‖ ≤ ‖((B ^ (i : ℕ) : ℝ) : ℂ) - r‖ := by
        refine one_sub_two_mul_le_norm_sub_div_add (pow_pos hB_pos _) hre (hx_le i hi).1
          (hy_bounds i hi).2 ?_
        rcases hS_out i hi with hlt | hge
        · left
          simp only [x, hlt, ↓reduceIte, div_mul_cancel₀ _ hre.ne', le_rfl]
        · right
          have hnot : ¬ B ^ (i : ℕ) < r.re / R := by
            have : r.re / R ≤ R * r.re := (div_le_iff₀ hR_pos).mpr (by nlinarith)
            linarith
          simp only [x, hnot, ↓reduceIte, div_mul_cancel₀ _ (pow_ne_zero _ hB_pos.ne'), le_rfl]
      have htail (T : Finset (Fin k)) (g : Fin k → ℕ) (hsub : T.image g ⊆ range k)
          (hinj : ∀ a ∈ T, ∀ b ∈ T, g a = g b → a = b)
          (hle : ∀ i ∈ T, x i ≤ (1 / R) * (1 / B) ^ (g i)) :
          ∑ i ∈ T, x i ≤ (1 / R) * (B / (B - 1)) := by
        calc ∑ i ∈ T, x i ≤ ∑ i ∈ T, (1 / R) * (1 / B) ^ (g i) := Finset.sum_le_sum hle
          _ = (1 / R) * ∑ j ∈ T.image g, (1 / B) ^ j := by
              rw [← Finset.mul_sum, Finset.sum_image fun a ha b hb h => hinj a ha b hb h]
          _ ≤ (1 / R) * ∑ j ∈ range k, (1 / B) ^ j :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                (by positivity)
          _ ≤ (1 / R) * (B / (B - 1)) :=
              mul_le_mul_of_nonneg_left (sum_inv_pow_le (by linarith) k) (by positivity)
      have hsum_y : ∑ i ∈ S, y i ≤ 1 / 4 := by
        rw [show ∑ i ∈ S, y i = 2 * ∑ i ∈ S, x i by simp only [y, Finset.mul_sum],
          ← Finset.sum_filter_add_sum_filter_not S (fun i : Fin k => B ^ (i : ℕ) < r.re / R) x]
        set S₁ := S.filter (fun i : Fin k => B ^ (i : ℕ) < r.re / R)
        set S₂ := S.filter (fun i : Fin k => ¬ B ^ (i : ℕ) < r.re / R)
        have hS₁ : ∑ i ∈ S₁, x i ≤ (1 / R) * (B / (B - 1)) := by
          rcases S₁.eq_empty_or_nonempty with h | hne
          · rw [h, Finset.sum_empty]
            exact mul_nonneg (by positivity) (div_nonneg hB_pos.le (by linarith))
          · set m := S₁.max' hne
            have hm_lt : B ^ (m : ℕ) < r.re / R := (mem_filter.mp (S₁.max'_mem hne)).2
            refine htail S₁ (fun i => (m : ℕ) - (i : ℕ))
              (fun j hj => by obtain ⟨i, _, rfl⟩ := mem_image.mp hj; exact mem_range.mpr (by omega))
              (fun a ha b hb h => Fin.ext (by
                have := S₁.le_max' a ha; have := S₁.le_max' b hb; omega))
              fun i hi => ?_
            have hi' : B ^ (i : ℕ) < r.re / R := (mem_filter.mp hi).2
            have him : (i : ℕ) ≤ (m : ℕ) := S₁.le_max' i hi
            have hpow : B ^ (i : ℕ) = B ^ (m : ℕ) * (1 / B) ^ ((m : ℕ) - (i : ℕ)) := by
              rw [one_div, inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hB_pos.ne'),
                ← pow_add, Nat.add_sub_cancel' him]
            simp only [x, hi', ↓reduceIte]
            rw [hpow, mul_div_right_comm]
            have hbm : B ^ (m : ℕ) / r.re ≤ 1 / R :=
              (div_le_div_iff₀ hre hR_pos).mpr (by linarith [(lt_div_iff₀ hR_pos).mp hm_lt])
            exact mul_le_mul_of_nonneg_right hbm (by positivity)
        have hS₂ : ∑ i ∈ S₂, x i ≤ (1 / R) * (B / (B - 1)) := by
          rcases S₂.eq_empty_or_nonempty with h | hne
          · rw [h, Finset.sum_empty]
            exact mul_nonneg (by positivity) (div_nonneg hB_pos.le (by linarith))
          · set m := S₂.min' hne
            have hm_ge : R * r.re ≤ B ^ (m : ℕ) :=
              (hS_out m (mem_filter.mp (S₂.min'_mem hne)).1).resolve_left
                (mem_filter.mp (S₂.min'_mem hne)).2
            refine htail S₂ (fun i => (i : ℕ) - (m : ℕ))
              (fun j hj => by obtain ⟨i, _, rfl⟩ := mem_image.mp hj; exact mem_range.mpr (by omega))
              (fun a ha b hb h => Fin.ext (by
                have := S₂.min'_le a ha; have := S₂.min'_le b hb; omega))
              fun i hi => ?_
            have hi' : ¬ B ^ (i : ℕ) < r.re / R := (mem_filter.mp hi).2
            have hmi : (m : ℕ) ≤ (i : ℕ) := S₂.min'_le i hi
            have hpow : B ^ (i : ℕ) = B ^ (m : ℕ) * B ^ ((i : ℕ) - (m : ℕ)) := by
              rw [← pow_add, Nat.add_sub_cancel' hmi]
            simp only [x, hi', ↓reduceIte]
            rw [hpow, div_mul_eq_div_div, div_eq_mul_inv (r.re / B ^ (m : ℕ)),
              ← one_div, ← one_div_pow]
            have hbm : r.re / B ^ (m : ℕ) ≤ 1 / R :=
              (div_le_div_iff₀ (pow_pos hB_pos _) hR_pos).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right hbm (by positivity)
        have h4R : 4 * (1 / R) * (B / (B - 1)) ≤ 1 / 4 := by
          have h1 : 4 * (1 / R) * (B / (B - 1)) = 4 * R / (R ^ 2 - 1) := by
            simp only [B]
            field_simp [hR_pos.ne', (by nlinarith : R ^ 2 - 1 ≠ 0)]
          rw [h1, div_le_div_iff₀ (by nlinarith) (by norm_num)]
          nlinarith
        linarith
      have hber := MvPolynomial.one_sub_sum_le_prod_one_sub (R := ℝ) S y
        (fun i hi => (hy_bounds i hi).1) (fun i hi => (hy_bounds i hi).2)
      calc (3 / 4 : ℝ) * ∏ i ∈ S, ‖((B ^ (i : ℕ) : ℝ) : ℂ) + r‖
          ≤ (∏ i ∈ S, (1 - y i)) * ∏ i ∈ S, ‖((B ^ (i : ℕ) : ℝ) : ℂ) + r‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = ∏ i ∈ S, ((1 - y i) * ‖((B ^ (i : ℕ) : ℝ) : ℂ) + r‖) := Finset.prod_mul_distrib.symm
        _ ≤ ∏ i ∈ S, ‖((B ^ (i : ℕ) : ℝ) : ℂ) - r‖ :=
            Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by linarith [(hy_bounds i hi).2])
              (norm_nonneg _)) hfac

/-- **Root-exclusion geometric product lower bound for a real polynomial**: for any nonzero
`F : ℝ[X]` and `17 ≤ R`, there exists `S : Finset (Fin k)` of size at least `k - F.natDegree` on
which `(3 / 4) ^ F.natDegree * ∏ i ∈ S, |F.eval (-(R ^ 2) ^ i)| ≤ ∏ i ∈ S, |F.eval ((R ^ 2) ^ i)|`.
-/
private theorem exists_subset_three_fourths_pow_mul_prod_eval_le {k : ℕ} {R : ℝ} (hR : 17 ≤ R)
    {F : ℝ[X]} :
    ∃ S : Finset (Fin k), k - F.natDegree ≤ #S ∧
      (3 / 4 : ℝ) ^ F.natDegree * ∏ i ∈ S, |F.eval (-((R ^ 2) ^ (i : ℕ)))| ≤
        ∏ i ∈ S, |F.eval ((R ^ 2) ^ (i : ℕ))| := by
  let FC : ℂ[X] := F.map (algebraMap ℝ ℂ)
  have hsplits : FC.Splits := IsAlgClosed.splits FC
  have hcard_roots : FC.roots.card = F.natDegree := by
    rw [← hsplits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hnorm_mprod (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  have hcomm (S : Finset (Fin k)) (m : Multiset ℂ) (f : Fin k → ℂ → ℝ) :
      ∏ i ∈ S, (m.map fun r => f i r).prod = (m.map fun r => ∏ i ∈ S, f i r).prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih]
  have hfactor_norm (u : ℝ) :
      |F.eval u| = ‖FC.leadingCoeff‖ * (FC.roots.map fun r : ℂ => ‖(u : ℂ) - r‖).prod := by
    have heval : ‖FC.eval (u : ℂ)‖ = |F.eval u| := by
      change ‖(F.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ u)‖ = |F.eval u|
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, Complex.coe_algebraMap,
        Complex.norm_real, Real.norm_eq_abs]
    rw [← heval, hsplits.eval_eq_prod_roots (u : ℂ), norm_mul, hnorm_mprod, Multiset.map_map]
    rfl
  choose bad hbad_card hbad_bound using fun r : ℂ =>
    exists_bad_idx_three_fourths_prod_le (k := k) hR r
  let badAll : Finset (Fin k) := FC.roots.toFinset.biUnion bad
  have hbadAll_card : #badAll ≤ F.natDegree :=
    calc #badAll ≤ ∑ r ∈ FC.roots.toFinset, #(bad r) := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ FC.roots.toFinset, 1 := Finset.sum_le_sum fun r _ => hbad_card r
      _ ≤ FC.roots.card := by simpa using Multiset.toFinset_card_le FC.roots
      _ = F.natDegree := hcard_roots
  let S : Finset (Fin k) := univ \ badAll
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (subset_univ badAll), card_univ, Fintype.card_fin]
    omega
  have hS_disj (r : ℂ) (hr : r ∈ FC.roots) : Disjoint S (bad r) :=
    Finset.disjoint_left.mpr fun i hi hbi =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr ⟨r, Multiset.mem_toFinset.mpr hr, hbi⟩)
  have hnorm_neg (i : Fin k) :
      |F.eval (-((R ^ 2) ^ (i : ℕ)))| = ‖FC.leadingCoeff‖ *
        (FC.roots.map fun r : ℂ => ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r‖).prod := by
    rw [hfactor_norm (-((R ^ 2) ^ (i : ℕ)))]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by
      rw [show ((-(R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) - r = -((((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r) by
        push_cast; ring, norm_neg])
  have hlhs : ∏ i ∈ S, |F.eval (-((R ^ 2) ^ (i : ℕ)))| = ‖FC.leadingCoeff‖ ^ #S *
      (FC.roots.map fun r : ℂ => ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r‖).prod := by
    simp_rw [hnorm_neg, Finset.prod_mul_distrib, Finset.prod_const, hcomm]
  have hrhs : ∏ i ∈ S, |F.eval ((R ^ 2) ^ (i : ℕ))| = ‖FC.leadingCoeff‖ ^ #S *
      (FC.roots.map fun r : ℂ => ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) - r‖).prod := by
    simp_rw [hfactor_norm, Finset.prod_mul_distrib, Finset.prod_const, hcomm]
  have hbind : ∀ m : Multiset ℂ, (∀ r ∈ m, Disjoint S (bad r)) →
      (3 / 4 : ℝ) ^ m.card *
        (m.map fun r : ℂ => ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) + r‖).prod ≤
        (m.map fun r : ℂ => ∏ i ∈ S, ‖(((R ^ 2) ^ (i : ℕ) : ℝ) : ℂ) - r‖).prod := fun m hm => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons, mul_mul_mul_comm]
      exact mul_le_mul (hbad_bound a S (hm a (Multiset.mem_cons_self a m)))
        (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
        (mul_nonneg (by positivity) (Multiset.prod_nonneg fun x hx => by
          obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
          exact Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [← hcard_roots, hlhs, hrhs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbind FC.roots hS_disj) (by positivity)

/-- Clear a positive denominator from `|p / q - v| < ε`. -/
private theorem abs_sub_mul_lt_of_abs_div_sub_lt {p q v ε : ℝ} (hq : 0 < q)
    (h : |p / q - v| < ε) : |p - v * q| < ε * q :=
  calc |p - v * q| = |(p / q - v) * q| := by rw [sub_mul, div_mul_cancel₀ _ hq.ne']
    _ = |p / q - v| * q := by rw [abs_mul, abs_of_pos hq]
    _ < ε * q := mul_lt_mul_of_pos_right h hq

/-- Divide out a positive denominator in `|p - v * q| < ε * q`. -/
private theorem abs_div_sub_lt_of_abs_sub_mul_lt {p q v ε : ℝ} (hq : 0 < q)
    (h : |p - v * q| < ε * q) : |p / q - v| < ε :=
  calc |p / q - v| = |(p - v * q) / q| := by rw [sub_div, mul_div_cancel_right₀ _ hq.ne']
    _ = |p - v * q| / q := by rw [abs_div, abs_of_pos hq]
    _ < ε * q / q := div_lt_div_of_pos_right h hq
    _ = ε := mul_div_cancel_right₀ _ hq.ne'

/-- **Newman's univariate rational-approximation lower bound** [Newman1964]: if univariate
polynomials `p, q : ℝ[X]` of degree at most `d` satisfy `q > 0` and approximate `sgn` to error
`< 4 / 5` on `{±(R ^ 2) ^ i | i < k}` (`17 ≤ R`), then `k ≤ 2 * d`. -/
theorem le_two_mul_natDegree_of_univariate_rational_approx {d k : ℕ} {R : ℝ} (hR : 17 ≤ R)
    {p q : ℝ[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hq_pos : ∀ i : Fin k, 0 < q.eval ((R ^ 2) ^ (i : ℕ)) ∧ 0 < q.eval (-((R ^ 2) ^ (i : ℕ))))
    (herr : ∀ i : Fin k,
      |p.eval ((R ^ 2) ^ (i : ℕ)) / q.eval ((R ^ 2) ^ (i : ℕ)) - 1| < 4 / 5 ∧
      |p.eval (-((R ^ 2) ^ (i : ℕ))) / q.eval (-((R ^ 2) ^ (i : ℕ))) + 1| < 4 / 5) :
    k ≤ 2 * d := by
  by_contra hgt
  push Not at hgt
  let F : ℝ[X] := (q - p) + (q + p).comp (-X)
  have hF_deg : F.natDegree ≤ d := by
    dsimp only [F]
    nat_degree
  have hF_ratio (i : Fin k) :
      0 < F.eval (-((R ^ 2) ^ (i : ℕ))) ∧
      3 * |F.eval ((R ^ 2) ^ (i : ℕ))| < 2 * F.eval (-((R ^ 2) ^ (i : ℕ))) := by
    set t : ℝ := (R ^ 2) ^ (i : ℕ)
    obtain ⟨hq1, hq2⟩ := hq_pos i
    have h1 := abs_sub_mul_lt_of_abs_div_sub_lt hq1 (herr i).1
    have h2 : |p.eval (-t) + q.eval (-t)| < (4 / 5 : ℝ) * q.eval (-t) := by
      have h2' := abs_sub_mul_lt_of_abs_div_sub_lt (v := -1) hq2
        (by simpa only [sub_neg_eq_add] using (herr i).2)
      simpa only [neg_one_mul, sub_neg_eq_add] using h2'
    have hFp : F.eval t = (q.eval t - p.eval t) + (q.eval (-t) + p.eval (-t)) := by
      simp [F, Polynomial.eval_comp]
    have hFn : F.eval (-t) = 2 * (q.eval t + q.eval (-t)) - F.eval t := by
      simp [F, Polynomial.eval_comp]
      ring
    have habs : |F.eval t| < (4 / 5 : ℝ) * (q.eval t + q.eval (-t)) := by
      rw [hFp, abs_lt]
      rw [abs_lt] at h1 h2
      constructor <;> linarith
    rw [abs_lt] at habs
    have hlt3 : |F.eval t| < (2 / 3 : ℝ) * F.eval (-t) := by
      rw [abs_lt]
      constructor <;> linarith
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS_ge, hroot_prod⟩ :=
    exists_subset_three_fourths_pow_mul_prod_eval_le (k := k) hR (F := F)
  have hupper_prod :
      ∏ i ∈ S, |F.eval ((R ^ 2) ^ (i : ℕ))| ≤
        (2 / 3 : ℝ) ^ #S * ∏ i ∈ S, |F.eval (-((R ^ 2) ^ (i : ℕ)))| := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    obtain ⟨hpos, hlt⟩ := hF_ratio i
    rw [abs_of_pos hpos]
    linarith
  have hpow_le : (3 / 4 : ℝ) ^ F.natDegree ≤ (2 / 3 : ℝ) ^ #S :=
    le_of_mul_le_mul_right (hroot_prod.trans hupper_prod)
      (Finset.prod_pos fun i _ => abs_pos.mpr (hF_ratio i).1.ne')
  have h34_ge := pow_le_pow_of_le_one (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num) hF_deg
  have h23_le := pow_le_pow_of_le_one (a := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    (show d + 1 ≤ #S by omega)
  have hcontra : (2 / 3 : ℝ) ^ (d + 1) < (3 / 4 : ℝ) ^ d := by
    rw [pow_succ']
    nlinarith [pow_le_pow_left₀ (a := (2 / 3 : ℝ)) (b := 3 / 4) (by norm_num) (by norm_num) d,
      show (0 : ℝ) < (3 / 4 : ℝ) ^ d by positivity]
  linarith

/-- **Upper bound for `MAJ_n ∧ MAJ_n`** [BeigelReingoldSpielman1995]: the intersection of two
disjoint `n`-bit majority functions is a PTF of degree at most `4 * (Nat.clog 2 (2 * n + 1) + 1)`
(`O(log n)`). -/
theorem isPTF_and_majority (n : ℕ) :
    IsPTF (4 * (Nat.clog 2 (2 * n + 1) + 1))
      (fun z : Fin n ⊕ Fin n → Bool =>
        majority n (z ∘ Sum.inl) && majority n (z ∘ Sum.inr)) := by
  let a₁ : Fin n ⊕ Fin n → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)
  let a₂ : Fin n ⊕ Fin n → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
  let θ : ℤ := ((n + 1) / 2 : ℕ)
  have heq (a : Fin n ⊕ Fin n → ℤ) (proj : (Fin n ⊕ Fin n → Bool) → (Fin n → Bool))
      (ha : ∀ z, ∑ i, a i * (z i).toNat = (weight (proj z) : ℤ)) (z : Fin n ⊕ Fin n → Bool) :
      ltfEval (fun i => (a i : ℝ)) (θ : ℝ) z = majority n (proj z) := by
    simp only [ltfEval, majority, threshold, θ]
    have hcast : ∑ i, (a i : ℝ) * ((z i).toNat : ℝ) = ((weight (proj z) : ℕ) : ℝ) := by
      exact_mod_cast ha z
    rw [hcast]
    exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)
  have hsum₁ (z : Fin n ⊕ Fin n → Bool) :
      ∑ i, a₁ i * (z i).toNat = (weight (z ∘ Sum.inl) : ℤ) := by
    simp [a₁, Fintype.sum_sum_type, weight_eq_sum_toNat]
  have hsum₂ (z : Fin n ⊕ Fin n → Bool) :
      ∑ i, a₂ i * (z i).toNat = (weight (z ∘ Sum.inr) : ℤ) := by
    simp [a₂, Fintype.sum_sum_type, weight_eq_sum_toNat]
  have hfun : (fun z : Fin n ⊕ Fin n → Bool =>
      majority n (z ∘ Sum.inl) && majority n (z ∘ Sum.inr)) =
      fun z => ltfEval (fun i => (a₁ i : ℝ)) (θ : ℝ) z &&
               ltfEval (fun i => (a₂ i : ℝ)) (θ : ℝ) z := by
    funext z
    rw [heq a₁ (· ∘ Sum.inl) hsum₁ z, heq a₂ (· ∘ Sum.inr) hsum₂ z]
  rw [hfun]
  have hclog : (2 * n + 1 : ℤ) ≤ 2 ^ Nat.clog 2 (2 * n + 1) := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (2 * n + 1)
  have hbound (a : Fin n ⊕ Fin n → ℤ) (proj : (Fin n ⊕ Fin n → Bool) → (Fin n → Bool))
      (ha : ∀ z, ∑ i, a i * (z i).toNat = (weight (proj z) : ℤ)) (z : Fin n ⊕ Fin n → Bool) :
      |2 * (∑ i, a i * (z i).toNat - θ) + 1| ≤ 2 ^ Nat.clog 2 (2 * n + 1) := by
    have hw_le : weight (proj z) ≤ n := by
      simpa [weight, Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun i => proj z i = true)
    rw [ha z, abs_le]
    constructor <;> omega
  exact isPTF_and_ltfEval a₁ a₂ θ θ (Nat.clog 2 (2 * n + 1))
    (hbound a₁ (· ∘ Sum.inl) hsum₁) (hbound a₂ (· ∘ Sum.inr) hsum₂)

/-- Averaging a pointwise rational approximation bound `|p x - v * q x| < ε * q x` over a
nonempty finite set `S` preserves positivity of `q` and the `< ε` relative error bound. -/
private theorem expect_rational_err_lt {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {p q : α → ℝ} {v ε : ℝ}
    (hq : ∀ x ∈ S, 0 < q x) (herr : ∀ x ∈ S, |p x - v * q x| < ε * q x) :
    0 < 𝔼 x ∈ S, q x ∧ |(𝔼 x ∈ S, p x) - v * (𝔼 x ∈ S, q x)| < ε * (𝔼 x ∈ S, q x) := by
  have hcard_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hq_avg : 0 < 𝔼 x ∈ S, q x := by
    rw [Finset.expect_eq_sum_div_card]
    exact div_pos (Finset.sum_pos hq hS) hcard_pos
  refine ⟨hq_avg, ?_⟩
  have hsum_lt : |∑ x ∈ S, (p x - v * q x)| < ∑ x ∈ S, ε * q x :=
    (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum_of_nonempty hS herr)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  simp only [Finset.expect_eq_sum_div_card]
  have hl : (∑ x ∈ S, p x) / (#S : ℝ) - v * ((∑ x ∈ S, q x) / (#S : ℝ)) =
      (∑ x ∈ S, p x - v * ∑ x ∈ S, q x) / (#S : ℝ) := by ring
  rw [hl, abs_div, abs_of_pos hcard_pos,
    show ε * ((∑ x ∈ S, q x) / (#S : ℝ)) = (ε * ∑ x ∈ S, q x) / (#S : ℝ) by ring]
  exact div_lt_div_of_pos_right hsum_lt hcard_pos

/-- **Lower bound for rational approximation of `majority n`** [Newman1964],
[Sherstov2013Halfspaces]: if `289 ^ (2 * d) ≤ n`, then `majority n` has no degree-`d` rational
approximation with uniform error `< 4 / 5`. -/
theorem not_hasRationalApprox_majority_of_pow_le {n d : ℕ} (hn : 289 ^ (2 * d) ≤ n) :
    ¬ HasRationalApprox d (4 / 5) (majority n) := by
  intro ⟨p, q, hp_deg, hq_deg, hq_pos, herr⟩
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp_deg
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hq_deg
  let m : ℕ := (n + 1) / 2
  let lin : ℝ[X] := C ((m : ℝ) - 1 / 2) + C (1 / 2 : ℝ) * X
  let Ps : ℝ[X] := (-P).comp lin
  let Qs : ℝ[X] := Q.comp lin
  have hPs_deg : Ps.natDegree ≤ d := by
    dsimp only [Ps, lin]
    nat_degree
  have hQs_deg : Qs.natDegree ≤ d := by
    dsimp only [Qs, lin]
    nat_degree
  have hlayer_pos {r : ℕ} (hr : r ≤ n) :
      0 < layerAverage q r ∧
      |layerAverage p r / layerAverage q r - signVal (decide (m ≤ r))| < 4 / 5 := by
    have hS_ne : ({x : Fin n → Bool | weight x = r} : Finset (Fin n → Bool)).Nonempty :=
      Finset.card_pos.mp (by rw [card_filter_weight_eq, Fintype.card_fin]; exact Nat.choose_pos hr)
    obtain ⟨hq_avg, hexp_lt⟩ := expect_rational_err_lt hS_ne (fun x _ => hq_pos x) fun x hx => by
      have hmaj : majority n x = decide (m ≤ r) := by
        simp [majority, threshold, m, (mem_filter.mp hx).2]
      exact abs_sub_mul_lt_of_abs_div_sub_lt (hq_pos x) (hmaj ▸ herr x)
    exact ⟨hq_avg, abs_div_sub_lt_of_abs_sub_mul_lt hq_avg hexp_lt⟩
  have hgrid (i : Fin (2 * d + 1)) :
      (0 < Qs.eval (((17 : ℝ) ^ 2) ^ (i : ℕ)) ∧ 0 < Qs.eval (-(((17 : ℝ) ^ 2) ^ (i : ℕ)))) ∧
      (|Ps.eval (((17 : ℝ) ^ 2) ^ (i : ℕ)) / Qs.eval (((17 : ℝ) ^ 2) ^ (i : ℕ)) - 1| < 4 / 5 ∧
       |Ps.eval (-(((17 : ℝ) ^ 2) ^ (i : ℕ))) / Qs.eval (-(((17 : ℝ) ^ 2) ^ (i : ℕ))) + 1| <
         4 / 5) := by
    have h17 : ((17 : ℝ) ^ 2) ^ (i : ℕ) = ((289 ^ (i : ℕ) : ℕ) : ℝ) := by norm_num
    rw [h17]
    have hle : 289 ^ (i : ℕ) ≤ n :=
      (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp i.isLt)).trans hn
    obtain ⟨t, ht⟩ := Odd.pow (n := i.val) (by decide : Odd 289)
    have hr1_le : m + t ≤ n := by omega
    have hr2_le : m - 1 - t ≤ n := by omega
    have hlin1 : lin.eval ((289 ^ (i : ℕ) : ℕ) : ℝ) = ((m + t : ℕ) : ℝ) := by
      simp [lin, ht]; ring
    have hlin2 : lin.eval (-((289 ^ (i : ℕ) : ℕ) : ℝ)) = ((m - 1 - t : ℕ) : ℝ) := by
      simp [lin, ht, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : t ≤ m - 1)]; ring
    simp only [Ps, Qs, Polynomial.eval_comp, Polynomial.eval_neg, hlin1, hlin2,
      hP_eval (m + t) (by simpa [Fintype.card_fin] using hr1_le),
      hQ_eval (m + t) (by simpa [Fintype.card_fin] using hr1_le),
      hP_eval (m - 1 - t) (by simpa [Fintype.card_fin] using hr2_le),
      hQ_eval (m - 1 - t) (by simpa [Fintype.card_fin] using hr2_le)]
    obtain ⟨hq1, he1⟩ := hlayer_pos hr1_le
    obtain ⟨hq2, he2⟩ := hlayer_pos hr2_le
    rw [decide_eq_true (by omega : m ≤ m + t), signVal_true] at he1
    rw [decide_eq_false (by omega : ¬ m ≤ m - 1 - t), signVal_false] at he2
    refine ⟨⟨hq1, hq2⟩, ?_, ?_⟩
    · rwa [neg_div, show -(layerAverage p (m + t) / layerAverage q (m + t)) - 1 =
        -(layerAverage p (m + t) / layerAverage q (m + t) - (-1)) by ring, abs_neg]
    · rwa [neg_div, show -(layerAverage p (m - 1 - t) / layerAverage q (m - 1 - t)) + 1 =
        -(layerAverage p (m - 1 - t) / layerAverage q (m - 1 - t) - 1) by ring, abs_neg]
  have hle := le_two_mul_natDegree_of_univariate_rational_approx (R := 17) (by norm_num)
    hPs_deg hQs_deg (fun i => (hgrid i).1) (fun i => (hgrid i).2)
  omega

/-- **Tight `Ω(log n)` threshold-degree lower bound for `MAJ_n ∧ MAJ_n`**
[Sherstov2013Halfspaces]: settling the O'Donnell–Servedio conjecture, whenever `289 ^ (2 * d) ≤ n`,
the intersection of two disjoint `n`-bit majority functions is not a PTF of degree `d`. Together
with `isPTF_and_majority`, `deg_±(MAJ_n ∧ MAJ_n) = Θ(log n)`. -/
theorem not_isPTF_and_majority_of_pow_le {n d : ℕ} (hn : 289 ^ (2 * d) ≤ n) :
    ¬ IsPTF d (fun z : Fin n ⊕ Fin n → Bool =>
      majority n (z ∘ Sum.inl) && majority n (z ∘ Sum.inr)) := by
  intro hptf
  rcases hasRationalApprox_or_of_isPTF_and hptf with h | h <;>
    exact not_hasRationalApprox_majority_of_pow_le hn h

/-! ### Part 4: Explicit `Θ(√n)` and `Ω(min(√n, log W))` two-halfspace lower bounds -/

/-- Coordinate index type for the explicit hard halfspace `dyadicBlockHalfspace L d`:
`L` dyadic blocks of `d + 1` positive-weight bits (`Sum.inl (t, i)` with weight `2 ^ t`)
together with `d + 1` carry-subtraction bits (`Sum.inr j` with weight `-2 ^ L`). -/
abbrev DyadicBlockIdx (L d : ℕ) : Type := (Fin L × Fin (d + 1)) ⊕ Fin (d + 1)

/-- Integer weights for `dyadicBlockHalfspace L d`: `2 ^ t` on block `t < L`, and `-2 ^ L` on
each of the `d + 1` carry-subtraction bits. -/
@[expose] def dyadicBlockWeights (L d : ℕ) : DyadicBlockIdx L d → ℤ
  | Sum.inl (t, _) => (2 : ℤ) ^ (t : ℕ)
  | Sum.inr _ => -((2 : ℤ) ^ L)

/-- Explicit integer-weight halfspace on `(L + 1) * (d + 1)` bits with weights in
`[-2 ^ L, 2 ^ L]`: `∑_{t < L} 2 ^ t * ∑_{i ≤ d} x_{t, i} - 2 ^ L * ∑_{j ≤ d} y_j ≥ 0`. -/
@[expose] noncomputable def dyadicBlockHalfspace (L d : ℕ) :
    (DyadicBlockIdx L d → Bool) → Bool :=
  ltfEval (fun idx => (dyadicBlockWeights L d idx : ℝ)) 0

/-- Every weight of `dyadicBlockWeights L d` has magnitude at most `2 ^ L`. -/
theorem abs_dyadicBlockWeights_le (L d : ℕ) (idx : DyadicBlockIdx L d) :
    |dyadicBlockWeights L d idx| ≤ 2 ^ L := by
  cases idx with
  | inl p =>
    simp only [dyadicBlockWeights]
    have hnn : (0 : ℤ) ≤ 2 ^ (p.1 : ℕ) := by positivity
    rw [abs_of_nonneg hnn]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) p.1.isLt.le
  | inr j =>
    simp only [dyadicBlockWeights, abs_neg]
    have hnn : (0 : ℤ) ≤ 2 ^ L := by positivity
    rw [abs_of_nonneg hnn]

/-- The positive-weight dyadic block sum `∑ t < L, 2 ^ t * ∑ i ≤ d, x_{t, i}`. -/
private def dyadicSum (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool) : ℕ :=
  ∑ t : Fin L, 2 ^ (t : ℕ) * ∑ i : Fin (d + 1), (x (t, i)).toNat

/-- Upper bound `dyadicSum L d x ≤ (d + 1) * (2 ^ L - 1)`. -/
private theorem dyadicSum_le (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool) :
    dyadicSum L d x ≤ (d + 1) * (2 ^ L - 1) := by
  calc dyadicSum L d x
      ≤ ∑ t : Fin L, 2 ^ (t : ℕ) * (d + 1) := by
        refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_
        calc ∑ i : Fin (d + 1), (x (t, i)).toNat
            ≤ ∑ _i : Fin (d + 1), 1 := Finset.sum_le_sum fun i _ => by cases x (t, i) <;> simp
          _ = d + 1 := by simp
    _ = (∑ t : Fin L, 2 ^ (t : ℕ)) * (d + 1) := (Finset.sum_mul ..).symm
    _ = (d + 1) * (2 ^ L - 1) := by rw [Nat.sum_fin_two_pow, mul_comm]

/-- Linear-form identity for `dyadicBlockWeights` on `Sum.elim x y`. -/
private theorem sum_dyadicBlockWeights_eq (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool)
    (y : Fin (d + 1) → Bool) :
    ∑ idx : DyadicBlockIdx L d, dyadicBlockWeights L d idx * (Sum.elim x y idx).toNat =
      (dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (weight y : ℤ) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ p : Fin L × Fin (d + 1), dyadicBlockWeights L d (Sum.inl p) * (x p).toNat =
      (dyadicSum L d x : ℤ) := by
    rw [Fintype.sum_prod_type]
    simp only [dyadicSum, dyadicBlockWeights, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
  have h2 : ∑ j : Fin (d + 1), dyadicBlockWeights L d (Sum.inr j) * (y j).toNat =
      -((2 : ℤ) ^ L * (weight y : ℤ)) := by
    simp only [dyadicBlockWeights, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
      weight_eq_sum_toNat, Nat.cast_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h1, h2, sub_eq_add_neg]

/-- `dyadicSum L d`, read in `ℝ`, has degree at most `1`. -/
private theorem dyadicSum_mem_lowDegree (L d : ℕ) :
    (fun x : Fin L × Fin (d + 1) → Bool => (dyadicSum L d x : ℝ)) ∈
      lowDegree ℝ (Fin L × Fin (d + 1)) 1 := by
  have heq : (fun x : Fin L × Fin (d + 1) → Bool => (dyadicSum L d x : ℝ)) =
      ∑ p : Fin L × Fin (d + 1), ((2 : ℝ) ^ (p.1 : ℕ)) •
        (fun x : Fin L × Fin (d + 1) → Bool => bitVal ℝ (x p)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dyadicSum, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by cases x (t, i) <;> simp [bitVal]
  rw [heq]
  exact sum_mem_lowDegree _ fun p _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree p)

/-- Shifted residue uniqueness: for any `base : ℕ` and `r < 2 ^ L`, there is a unique
`b : BitString L` such that `(base + (equivFin L b : ℕ)) % 2 ^ L = r`. -/
private theorem existsUnique_add_equivFin_mod (L base r : ℕ) (hr : r < 2 ^ L) :
    ∃! b : BitString L, (base + (equivFin L b : ℕ)) % 2 ^ L = r := by
  have h2pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hmod (a : ℕ) (ha : a < 2 * 2 ^ L) : a % 2 ^ L = if a < 2 ^ L then a else a - 2 ^ L := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  let m : ℕ := (2 ^ L + r - base % 2 ^ L) % 2 ^ L
  have hm : m < 2 ^ L := Nat.mod_lt _ h2pos
  have hbm : base % 2 ^ L < 2 ^ L := Nat.mod_lt base h2pos
  have hiff (v : ℕ) (hv : v < 2 ^ L) : (base + v) % 2 ^ L = r ↔ v = m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hv, hmod (base % 2 ^ L + v) (by omega)]
    dsimp only [m]
    rw [hmod (2 ^ L + r - base % 2 ^ L) (by omega)]
    split_ifs <;> omega
  refine ⟨(equivFin L).symm ⟨m, hm⟩, ?_, fun b hb => (equivFin L).injective (Fin.ext ?_)⟩
  · simpa only [Equiv.apply_symm_apply, Fin.val_mk] using (hiff m hm).mpr rfl
  · simpa only [Equiv.apply_symm_apply, Fin.val_mk] using (hiff _ (equivFin L b).isLt).mp hb

/-- Fiber of `dyadicSum L d` with fixed residue `r` modulo `2 ^ L`. -/
private def dyadicFiber (L d r : ℕ) : Finset (Fin L × Fin (d + 1) → Bool) :=
  univ.filter fun x => dyadicSum L d x % 2 ^ L = r

/-- Every set `S ⊆ Fin L × Fin (d + 1)` of size `≤ d` leaves at least one coordinate free in each
block `t : Fin L`. -/
private theorem exists_free_coord_per_block {L d : ℕ} (S : Finset (Fin L × Fin (d + 1)))
    (hS : #S ≤ d) (t : Fin L) : ∃ i : Fin (d + 1), (t, i) ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : (univ : Finset (Fin (d + 1))).image (fun i => (t, i)) ⊆ S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact hall i
  have hcard : d + 1 ≤ #S := by
    have hinj : Function.Injective (fun i : Fin (d + 1) => (t, i)) := fun _ _ h => by simpa using h
    calc d + 1 = #(univ : Finset (Fin (d + 1))) := by simp
      _ = #((univ : Finset (Fin (d + 1))).image fun i => (t, i)) :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ #S := Finset.card_le_card hsub
  omega

/-- **Exact `d`-wise uniformity of `dyadicFiber L d r`**: every character `chi ℝ S` with `#S ≤ d`
sums over `dyadicFiber L d r` to `2 ^ (L * d)` if `S = ∅` and `0` otherwise. -/
private theorem sum_dyadicFiber_chi (L d r : ℕ) (hr : r < 2 ^ L)
    (S : Finset (Fin L × Fin (d + 1))) (hS : #S ≤ d) :
    ∑ x ∈ dyadicFiber L d r, chi ℝ S x = if S = ∅ then (2 : ℝ) ^ (L * d) else 0 := by
  classical
  choose i₀ hi₀ using exists_free_coord_per_block S hS
  let Free : Type := Fin L
  let Rest : Type := { p : Fin L × Fin (d + 1) // p.2 ≠ i₀ p.1 }
  let combine : (Free → Bool) × (Rest → Bool) → (Fin L × Fin (d + 1) → Bool) :=
    fun br p => if h : p.2 = i₀ p.1 then br.1 p.1 else br.2 ⟨p, h⟩
  let split : (Fin L × Fin (d + 1) → Bool) → (Free → Bool) × (Rest → Bool) :=
    fun x => (fun t => x (t, i₀ t), fun q => x q.val)
  have hcombine_split (x : Fin L × Fin (d + 1) → Bool) : combine (split x) = x := by
    funext p
    simp only [combine, split]
    split_ifs with h
    · exact congrArg x (Prod.ext rfl h.symm)
    · rfl
  let e : (Fin L × Fin (d + 1) → Bool) ≃ (Free → Bool) × (Rest → Bool) :=
    ⟨split, combine, hcombine_split, fun br => Prod.ext (funext fun t => by simp [split, combine])
      (funext fun q => by simp [split, combine, q.property])⟩
  have hchi_indep (b : Free → Bool) (y : Rest → Bool) :
      chi ℝ S (combine (b, y)) = chi ℝ S (combine (fun _ => false, y)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p.2 ≠ i₀ p.1 := fun heq => hi₀ p.1 ((Prod.ext rfl heq : p = (p.1, i₀ p.1)) ▸ hp)
    simp [combine, hne]
  let base : (Rest → Bool) → ℕ := fun y =>
    ∑ t : Fin L, 2 ^ (t : ℕ) *
      ∑ i ∈ (univ : Finset (Fin (d + 1))).erase (i₀ t),
        (combine (fun _ => false, y) (t, i)).toNat
  have hdyadic_split (b : Free → Bool) (y : Rest → Bool) :
      dyadicSum L d (combine (b, y)) = base y + (equivFin L b : ℕ) := by
    simp only [dyadicSum, base, val_equivFin_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hinner : ∑ i : Fin (d + 1), (combine (b, y) (t, i)).toNat =
        (b t).toNat + ∑ i ∈ (univ : Finset (Fin (d + 1))).erase (i₀ t),
          (combine (fun _ => false, y) (t, i)).toNat := by
      rw [← Finset.add_sum_erase univ (fun i => (combine (b, y) (t, i)).toNat) (mem_univ (i₀ t))]
      congr 1
      · simp [combine]
      · refine Finset.sum_congr rfl fun i hi => by simp [combine, (mem_erase.mp hi).1]
    rw [hinner]
    ring
  have hfiber_eq : ∑ x ∈ dyadicFiber L d r, chi ℝ S x =
      ∑ y : Rest → Bool, chi ℝ S (combine (fun _ => false, y)) := by
    rw [dyadicFiber, Finset.sum_filter,
      Fintype.sum_equiv e _
        (fun p => if dyadicSum L d (combine p) % 2 ^ L = r then chi ℝ S (combine p) else 0)
        (fun x => by simp only [e, Equiv.coe_fn_mk, hcombine_split]),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨b₀, hb₀, huniq⟩ := existsUnique_add_equivFin_mod L (base y) r hr
    rw [Finset.sum_eq_single b₀]
    · rw [hdyadic_split, ite_eq_left_iff.mpr fun h => (h hb₀).elim, hchi_indep]
    · intro b _ hne
      rw [hdyadic_split, ite_eq_right_iff.mpr fun h => (hne (huniq b h)).elim]
    · intro h
      exact (h (mem_univ b₀)).elim
  have hfull : (2 : ℝ) ^ L * ∑ y : Rest → Bool, chi ℝ S (combine (fun _ => false, y)) =
      ∑ x : Fin L × Fin (d + 1) → Bool, chi ℝ S x := by
    rw [Fintype.sum_equiv e _ (fun p => chi ℝ S (combine p))
        (fun x => by simp only [e, Equiv.coe_fn_mk, hcombine_split]),
      Fintype.sum_prod_type, Finset.sum_comm]
    have h2 (y : Rest → Bool) :
        ∑ b : Free → Bool, chi ℝ S (combine (b, y)) =
          (2 : ℝ) ^ L * chi ℝ S (combine (fun _ => false, y)) := by
      rw [Finset.sum_congr rfl fun b _ => hchi_indep b y, Finset.sum_const, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
    simp_rw [h2, ← Finset.mul_sum]
  rw [hfiber_eq]
  refine mul_left_cancel₀ (by positivity : ((2 : ℝ) ^ L) ≠ 0) ?_
  rw [hfull, sum_chi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  split_ifs with hS0
  · rw [← pow_add, show L + L * d = L * (d + 1) by ring]
  · ring

/-- Exact cardinality `#(dyadicFiber L d r) = 2 ^ (L * d)` for `r < 2 ^ L`. -/
private theorem card_dyadicFiber (L d r : ℕ) (hr : r < 2 ^ L) :
    #(dyadicFiber L d r) = 2 ^ (L * d) := by
  have h := sum_dyadicFiber_chi L d r hr ∅ (by simp)
  simp only [chi_empty, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte] at h
  exact_mod_cast h

/-- Exact expectation invariance: every `g ∈ lowDegree ℝ (Fin L × Fin (d + 1)) d` has the same
average on `dyadicFiber L d r` (`r < 2 ^ L`) as on the full cube. -/
private theorem expect_dyadicFiber_eq_of_mem_lowDegree (L d r : ℕ) (hr : r < 2 ^ L)
    {g : (Fin L × Fin (d + 1) → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ (Fin L × Fin (d + 1)) d) :
    𝔼 x ∈ dyadicFiber L d r, g x = 𝔼 x : Fin L × Fin (d + 1) → Bool, g x := by
  rw [lowDegree_eq_signSpan] at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    rw [Finset.expect_eq_sum_div_card, sum_dyadicFiber_chi L d r hr S hS,
      card_dyadicFiber L d r hr, expect_chi, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs <;> simp
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, Finset.expect_add_distrib, ih₁, ih₂]
  | smul c f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect, ih]

/-- Monomial base case of partial layer-symmetrization with affine substitution: for any monomial
`monomial ℝ W` on `α ⊕ β` with `#W ≤ d`, `S ∈ lowDegree ℝ α 1`, and `c ≠ 0`, averaging over
layers of `β` yields `Φ : (α → Bool) → ℝ[X]` and `R : ℝ[X]` of degree `≤ d`. -/
private theorem exists_partial_symm_poly_monomial {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {d : ℕ} {W : Finset (α ⊕ β)} (hW : #W ≤ d)
    {S : (α → Bool) → ℝ} (hS : S ∈ lowDegree ℝ α 1) {c : ℝ} (hc : c ≠ 0) :
    ∃ (Φ : (α → Bool) → ℝ[X]) (R : ℝ[X]),
      (∀ x : α → Bool, ∀ m ≤ Fintype.card β,
        (Φ x).eval (m : ℝ) = layerAverage (fun y => monomial ℝ W (Sum.elim x y)) m) ∧
      (∀ u : ℝ, (fun x => (Φ x).eval ((S x - u) / c)) ∈ lowDegree ℝ α d) ∧
      R.natDegree ≤ d ∧
      (∀ u : ℝ, R.eval u = 𝔼 x : α → Bool, (Φ x).eval ((S x - u) / c)) := by
  let W₁ : Finset α := univ.filter fun a : α => Sum.inl a ∈ W
  let W₂ : Finset β := univ.filter fun b : β => Sum.inr b ∈ W
  have hW_eq : W = W₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ W₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [W₁, W₂]
  have hW_disj : Disjoint (W₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (W₂.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
      cases h
  have hcard_sum : #W₁ + #W₂ = #W := by
    rw [hW_eq, Finset.card_union_of_disjoint hW_disj, Finset.card_map, Finset.card_map]
  obtain ⟨q, hq_deg, hq_eval⟩ :=
    exists_natDegree_le_eval_eq_layerAverage (monomial_mem_lowDegree (R := ℝ) (S := W₂) le_rfl)
  let Φ : (α → Bool) → ℝ[X] := fun x => C (monomial ℝ W₁ x) * q
  let R : ℝ[X] := (Fintype.card (α → Bool) : ℝ)⁻¹ •
    ∑ x : α → Bool, C (monomial ℝ W₁ x) * q.comp (C (c⁻¹ * S x) + C (-c⁻¹) * X)
  refine ⟨Φ, R, ?_, ?_, ?_, ?_⟩
  · intro x m hm
    have hsplit : (fun y => monomial ℝ W (Sum.elim x y)) =
        fun y => monomial ℝ W₁ x * monomial ℝ W₂ y := funext fun y => by
      simp only [monomial]
      rw [hW_eq, Finset.prod_union hW_disj, Finset.prod_map, Finset.prod_map]
      simp
    simp only [Φ, Polynomial.eval_mul, Polynomial.eval_C, hq_eval m hm, hsplit, layerAverage,
      ← Finset.mul_expect]
  · intro u
    have haff : (fun x => (S x - u) / c) ∈ lowDegree ℝ α 1 := by
      have : (fun x => (S x - u) / c) = c⁻¹ • (S - fun _ => u) :=
        funext fun x => by simp [div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ c⁻¹ (Submodule.sub_mem _ hS (const_mem_lowDegree 1 u))
    have hq_ld : (fun x => q.eval ((S x - u) / c)) ∈ lowDegree ℝ α #W₂ := by
      simpa only [mul_one] using polynomial_eval_mem_lowDegree haff hq_deg
    have hfn : (fun x => (Φ x).eval ((S x - u) / c)) =
        monomial ℝ W₁ * (fun x => q.eval ((S x - u) / c)) := funext fun x => by simp [Φ]
    rw [hfn]
    exact lowDegree_mono (by omega) (mul_mem_lowDegree (monomial_mem_lowDegree le_rfl) hq_ld)
  · refine (Polynomial.natDegree_smul_le _ _).trans
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_)
    have hq_le : q.natDegree ≤ d := hq_deg.trans (by omega)
    nat_degree
  · intro u
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    have hsum := map_sum (Polynomial.evalRingHom u)
      (fun x : α → Bool => C (monomial ℝ W₁ x) * q.comp (C (c⁻¹ * S x) + C (-c⁻¹) * X)) univ
    simp only [R, Φ, Polynomial.eval_smul, smul_eq_mul, Polynomial.coe_evalRingHom] at hsum ⊢
    rw [hsum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X,
      show ∀ x, c⁻¹ * S x + -c⁻¹ * u = (S x - u) / c from fun x => by field_simp; ring]

/-- **Partial layer-symmetrization with affine substitution**: for any `f ∈ lowDegree ℝ (α ⊕ β) d`,
any degree-`1` function `S ∈ lowDegree ℝ α 1`, and any `c ≠ 0`, averaging `f (Sum.elim x y)` over
layers of `y` gives polynomials `Φ x` such that `x ↦ (Φ x).eval ((S x - u) / c)` lies in
`lowDegree ℝ α d` and its expectation over `x` is a univariate polynomial `R` of degree `≤ d`. -/
private theorem exists_partial_symm_poly {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {d : ℕ} {f : (α ⊕ β → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ (α ⊕ β) d) {S : (α → Bool) → ℝ} (hS : S ∈ lowDegree ℝ α 1)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ (Φ : (α → Bool) → ℝ[X]) (R : ℝ[X]),
      (∀ x : α → Bool, ∀ m ≤ Fintype.card β,
        (Φ x).eval (m : ℝ) = layerAverage (fun y => f (Sum.elim x y)) m) ∧
      (∀ u : ℝ, (fun x => (Φ x).eval ((S x - u) / c)) ∈ lowDegree ℝ α d) ∧
      R.natDegree ≤ d ∧
      (∀ u : ℝ, R.eval u = 𝔼 x : α → Bool, (Φ x).eval ((S x - u) / c)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨W, hW, rfl⟩ := hf
    exact exists_partial_symm_poly_monomial hW hS hc
  | zero =>
    refine ⟨fun _ => 0, 0, fun _ _ _ => by simp [layerAverage], fun _ => ?_, by simp,
      fun _ => by simp⟩
    simp only [Polynomial.eval_zero]
    exact const_mem_lowDegree d 0
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨Φ₁, R₁, h1, hdeg1, hR1, hev1⟩ := ih₁
    obtain ⟨Φ₂, R₂, h2, hdeg2, hR2, hev2⟩ := ih₂
    refine ⟨fun x => Φ₁ x + Φ₂ x, R₁ + R₂, fun x m hm => ?_, fun u => ?_,
      natDegree_add_le_of_degree_le hR1 hR2, fun u => ?_⟩
    · rw [Polynomial.eval_add, h1 x m hm, h2 x m hm]
      simp only [layerAverage, Pi.add_apply, Finset.expect_add_distrib]
    · have : (fun x => (Φ₁ x + Φ₂ x).eval ((S x - u) / c)) =
          (fun x => (Φ₁ x).eval ((S x - u) / c)) + (fun x => (Φ₂ x).eval ((S x - u) / c)) := by
        funext x; simp
      rw [this]
      exact Submodule.add_mem _ (hdeg1 u) (hdeg2 u)
    · rw [Polynomial.eval_add, hev1 u, hev2 u, ← Finset.expect_add_distrib]
      exact Finset.expect_congr rfl fun x _ => by simp
  | smul a f _ ih =>
    obtain ⟨Φ, R, h1, hdeg, hR, hev⟩ := ih
    refine ⟨fun x => C a * Φ x, C a * R, fun x m hm => ?_, fun u => ?_,
      (natDegree_C_mul_le _ _).trans hR, fun u => ?_⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_C, h1 x m hm]
      simp only [layerAverage, Pi.smul_apply, smul_eq_mul, Finset.mul_expect]
    · have : (fun x => (C a * Φ x).eval ((S x - u) / c)) =
          a • fun x => (Φ x).eval ((S x - u) / c) := by
        funext x; simp
      rw [this]
      exact Submodule.smul_mem _ a (hdeg u)
    · rw [Polynomial.eval_mul, Polynomial.eval_C, hev u, Finset.mul_expect]
      exact Finset.expect_congr rfl fun x _ => by simp

/-- The carry quotient `dyadicSum L d x / 2 ^ L` is strictly less than `d + 1`. -/
private theorem dyadicSum_div_lt (L d : ℕ) (x : Fin L × Fin (d + 1) → Bool) :
    dyadicSum L d x / 2 ^ L < d + 1 := by
  have hlt : dyadicSum L d x < 2 ^ L * (d + 1) := by
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    calc dyadicSum L d x ≤ (d + 1) * (2 ^ L - 1) := dyadicSum_le L d x
      _ < (d + 1) * 2 ^ L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 2 ^ L * (d + 1) := mul_comm _ _
  exact Nat.div_lt_of_lt_mul hlt

/-- On any carry string `y` of Hamming weight `m`, `dyadicBlockHalfspace L d (Sum.elim x y)` is
the sign of `(dyadicSum L d x : ℤ) - 2 ^ L * m`. -/
private theorem dyadicBlockHalfspace_eq_decide {L d m : ℕ} (x : Fin L × Fin (d + 1) → Bool)
    {y : Fin (d + 1) → Bool} (hwy : weight y = m) :
    dyadicBlockHalfspace L d (Sum.elim x y) =
      decide ((0 : ℤ) ≤ (dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (m : ℤ)) := by
  simp only [dyadicBlockHalfspace, ltfEval]
  have h := sum_dyadicBlockWeights_eq L d x y
  rw [hwy] at h
  have hcast : ∑ idx : DyadicBlockIdx L d,
      (dyadicBlockWeights L d idx : ℝ) * (Sum.elim x y idx).toNat =
      (((dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (m : ℤ) : ℤ) : ℝ) := by
    have h' : ((∑ idx : DyadicBlockIdx L d,
        dyadicBlockWeights L d idx * (Sum.elim x y idx).toNat : ℤ) : ℝ) =
        (((dyadicSum L d x : ℤ) - (2 : ℤ) ^ L * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h'
  rw [hcast]
  exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)

/-- **Rational-approximation lower bound for `dyadicBlockHalfspace L d`**
[Sherstov2013Halfspaces]: whenever `20 * d < L`, the explicit integer-weight halfspace
`dyadicBlockHalfspace L d` on `(L + 1) * (d + 1)` bits (with weights in `[-2 ^ L, 2 ^ L]`) admits
no degree-`d` rational approximation with error `< 4 / 5`. -/
theorem not_hasRationalApprox_dyadicBlockHalfspace {L d : ℕ} (hL : 20 * d < L) :
    ¬ HasRationalApprox d (4 / 5) (dyadicBlockHalfspace L d) := by
  intro ⟨p, q, hp_deg, hq_deg, hq_pos, herr⟩
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  obtain ⟨Φp, Rp, hΦp_eval, hΦp_deg, hRp_deg, hRp_eval⟩ :=
    exists_partial_symm_poly hp_deg (dyadicSum_mem_lowDegree L d) h2L_pos.ne'
  obtain ⟨Φq, Rq, hΦq_eval, hΦq_deg, hRq_deg, hRq_eval⟩ :=
    exists_partial_symm_poly hq_deg (dyadicSum_mem_lowDegree L d) h2L_pos.ne'
  have hlayer_err (x : Fin L × Fin (d + 1) → Bool) (m : ℕ) (hm : m ≤ d + 1) (b : Bool)
      (hb : ∀ y : Fin (d + 1) → Bool, weight y = m →
        dyadicBlockHalfspace L d (Sum.elim x y) = b) :
      0 < (Φq x).eval (m : ℝ) ∧
      |(Φp x).eval (m : ℝ) - signVal b * (Φq x).eval (m : ℝ)| <
        (4 / 5 : ℝ) * (Φq x).eval (m : ℝ) := by
    rw [hΦp_eval x m (by simpa [Fintype.card_fin] using hm),
      hΦq_eval x m (by simpa [Fintype.card_fin] using hm)]
    let T : Finset (Fin (d + 1) → Bool) := {y : Fin (d + 1) → Bool | weight y = m}
    have hT_ne : T.Nonempty := Finset.card_pos.mp
      ((by simpa [T, Fintype.card_fin] using card_filter_weight_eq (ι := Fin (d + 1)) m :
        #T = (d + 1).choose m) ▸ Nat.choose_pos hm)
    exact expect_rational_err_lt hT_ne (fun y _ => hq_pos (Sum.elim x y)) fun y hy =>
      abs_sub_mul_lt_of_abs_div_sub_lt (hq_pos (Sum.elim x y))
        (hb y (mem_filter.mp hy).2 ▸ herr (Sum.elim x y))
  have hfiber_eval (u : ℝ) (r : ℕ) (hr : r < 2 ^ L) (b : Bool)
      (hpt : ∀ x ∈ dyadicFiber L d r,
        0 < (Φq x).eval (((dyadicSum L d x : ℝ) - u) / (2 : ℝ) ^ L) ∧
        |(Φp x).eval (((dyadicSum L d x : ℝ) - u) / (2 : ℝ) ^ L) -
          signVal b * (Φq x).eval (((dyadicSum L d x : ℝ) - u) / (2 : ℝ) ^ L)| <
          (4 / 5 : ℝ) * (Φq x).eval (((dyadicSum L d x : ℝ) - u) / (2 : ℝ) ^ L)) :
      0 < Rq.eval u ∧ |(-Rp).eval u / Rq.eval u - (-signVal b)| < 4 / 5 := by
    have hF_ne : (dyadicFiber L d r).Nonempty :=
      Finset.card_pos.mp (card_dyadicFiber L d r hr ▸ Nat.two_pow_pos (L * d))
    obtain ⟨hRq_pos, hexp_lt⟩ := expect_rational_err_lt hF_ne
      (fun x hx => (hpt x hx).1) (fun x hx => (hpt x hx).2)
    rw [expect_dyadicFiber_eq_of_mem_lowDegree L d r hr (hΦq_deg u), ← hRq_eval u]
      at hRq_pos hexp_lt
    rw [expect_dyadicFiber_eq_of_mem_lowDegree L d r hr (hΦp_deg u), ← hRp_eval u] at hexp_lt
    refine ⟨hRq_pos, ?_⟩
    have hdiv := abs_div_sub_lt_of_abs_sub_mul_lt hRq_pos hexp_lt
    rwa [← abs_neg, show -(Rp.eval u / Rq.eval u - signVal b) =
      (-Rp).eval u / Rq.eval u - (-signVal b) by rw [Polynomial.eval_neg, neg_div]; ring] at hdiv
  have h32_eq (i : Fin (2 * d + 1)) :
      ((32 : ℝ) ^ 2) ^ (i : ℕ) = ((2 ^ (10 * (i : ℕ)) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]; norm_num
  have hpos_branch (i : Fin (2 * d + 1)) :
      0 < Rq.eval (((32 : ℝ) ^ 2) ^ (i : ℕ)) ∧
      |(-Rp).eval (((32 : ℝ) ^ 2) ^ (i : ℕ)) / Rq.eval (((32 : ℝ) ^ 2) ^ (i : ℕ)) - 1| < 4 / 5 := by
    rw [h32_eq i]
    set u : ℕ := 2 ^ (10 * (i : ℕ))
    simpa [signVal_true] using
      hfiber_eval (u : ℝ) u (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)) true fun x hx => by
        let m : ℕ := dyadicSum L d x / 2 ^ L
        have hdm : 2 ^ L * m + u = dyadicSum L d x := by
          simpa [m, (mem_filter.mp hx).2] using Nat.div_add_mod (dyadicSum L d x) (2 ^ L)
        have hquot : ((dyadicSum L d x : ℝ) - (u : ℝ)) / (2 : ℝ) ^ L = (m : ℝ) := by
          rw [div_eq_iff h2L_pos.ne']
          cast_linarith
        rw [hquot]
        refine hlayer_err x m (dyadicSum_div_lt L d x).le true fun y hwy => ?_
        rw [dyadicBlockHalfspace_eq_decide x hwy]
        have hdmZ : (2 : ℤ) ^ L * (m : ℤ) + (u : ℤ) = (dyadicSum L d x : ℤ) := by exact_mod_cast hdm
        exact decide_eq_true (by linarith [Nat.cast_nonneg (α := ℤ) u])
  have hneg_branch (i : Fin (2 * d + 1)) :
      0 < Rq.eval (-(((32 : ℝ) ^ 2) ^ (i : ℕ))) ∧
      |(-Rp).eval (-(((32 : ℝ) ^ 2) ^ (i : ℕ))) /
        Rq.eval (-(((32 : ℝ) ^ 2) ^ (i : ℕ))) + 1| < 4 / 5 := by
    rw [h32_eq i]
    set u : ℕ := 2 ^ (10 * (i : ℕ))
    have hu_pos : 1 ≤ u := Nat.one_le_two_pow
    have hu : u < 2 ^ L := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    simpa [signVal_false, sub_neg_eq_add] using
      hfiber_eval (-(u : ℝ)) (2 ^ L - u) (by omega) false fun x hx => by
        let m : ℕ := dyadicSum L d x / 2 ^ L + 1
        have hdm2 : 2 ^ L * m = dyadicSum L d x + u := by
          have hdm : 2 ^ L * (dyadicSum L d x / 2 ^ L) + (2 ^ L - u) = dyadicSum L d x := by
            simpa [(mem_filter.mp hx).2] using Nat.div_add_mod (dyadicSum L d x) (2 ^ L)
          have : 2 ^ L * m = 2 ^ L * (dyadicSum L d x / 2 ^ L) + 2 ^ L := by
            simp only [m, mul_add, mul_one]
          omega
        have hquot : ((dyadicSum L d x : ℝ) - -(u : ℝ)) / (2 : ℝ) ^ L = (m : ℝ) := by
          rw [div_eq_iff h2L_pos.ne']
          cast_linarith
        rw [hquot]
        refine hlayer_err x m (by have := dyadicSum_div_lt L d x; omega) false fun y hwy => ?_
        rw [dyadicBlockHalfspace_eq_decide x hwy]
        have hdmZ : (2 : ℤ) ^ L * (m : ℤ) = (dyadicSum L d x : ℤ) + (u : ℤ) := by
          exact_mod_cast hdm2
        exact decide_eq_false (by cast_linarith)
  have hle := le_two_mul_natDegree_of_univariate_rational_approx (R := 32) (by norm_num)
    (by simpa using hRp_deg) hRq_deg
    (fun i => ⟨(hpos_branch i).1, (hneg_branch i).1⟩)
    (fun i => ⟨(hpos_branch i).2, (hneg_branch i).2⟩)
  omega

/-- **Matching BRS upper bound for two disjoint copies of `dyadicBlockHalfspace L d`**
[BeigelReingoldSpielman1995]: at `L = 20 * d + 1` (`N = 2 * (20 * d + 2) * (d + 1)`), this gives
`O(d) = O(√N)` matching `not_isPTF_and_dyadicBlockHalfspace` up to a constant factor (strictly
below the trivial degree ceiling `N` from `d = 2`, `N = 252`, where `180 < 252`). -/
theorem isPTF_and_dyadicBlockHalfspace (L d : ℕ) :
    IsPTF (4 * (L + Nat.clog 2 (2 * d + 3) + 1))
      (fun z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool =>
        dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr)) := by
  let a₁ : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → ℤ :=
    Sum.elim (dyadicBlockWeights L d) (fun _ => 0)
  let a₂ : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → ℤ :=
    Sum.elim (fun _ => 0) (dyadicBlockWeights L d)
  have heq_l (z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool) :
      ltfEval (fun i => (a₁ i : ℝ)) (0 : ℤ) z = dyadicBlockHalfspace L d (z ∘ Sum.inl) := by
    simp [ltfEval, dyadicBlockHalfspace, a₁, Fintype.sum_sum_type]
  have heq_r (z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool) :
      ltfEval (fun i => (a₂ i : ℝ)) (0 : ℤ) z = dyadicBlockHalfspace L d (z ∘ Sum.inr) := by
    simp [ltfEval, dyadicBlockHalfspace, a₂, Fintype.sum_sum_type]
  have hfun : (fun z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool =>
      dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr)) =
      fun z => ltfEval (fun i => (a₁ i : ℝ)) (0 : ℤ) z &&
               ltfEval (fun i => (a₂ i : ℝ)) (0 : ℤ) z := by
    funext z; rw [heq_l, heq_r]
  rw [hfun]
  have hmargin (w : DyadicBlockIdx L d → Bool) :
      |2 * (∑ idx, dyadicBlockWeights L d idx * (w idx).toNat - 0) + 1| ≤
        2 ^ (L + Nat.clog 2 (2 * d + 3)) := by
    have hw_eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext idx; cases idx <;> rfl
    rw [hw_eq, sub_zero, sum_dyadicBlockWeights_eq]
    have hds : dyadicSum L d (w ∘ Sum.inl) ≤ (d + 1) * (2 ^ L - 1) := dyadicSum_le L d _
    have hwy : weight (w ∘ Sum.inr) ≤ d + 1 := by
      simpa [weight, Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun j : Fin (d + 1) => (w ∘ Sum.inr) j = true)
    have h2L : (1 : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.one_le_two_pow (n := L)
    have hds_int : (dyadicSum L d (w ∘ Sum.inl) : ℤ) ≤ ((d : ℤ) + 1) * 2 ^ L := by
      have h1 : dyadicSum L d (w ∘ Sum.inl) ≤ (d + 1) * 2 ^ L :=
        hds.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact_mod_cast h1
    have hwy_int : (weight (w ∘ Sum.inr) : ℤ) ≤ (d : ℤ) + 1 := by exact_mod_cast hwy
    have hclog : (2 * (d : ℤ) + 3) ≤ 2 ^ Nat.clog 2 (2 * d + 3) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (2 * d + 3)
    have hprod_le : (2 * (d : ℤ) + 3) * 2 ^ L ≤ 2 ^ (L + Nat.clog 2 (2 * d + 3)) := by
      rw [pow_add, mul_comm ((2 : ℤ) ^ L)]
      exact mul_le_mul_of_nonneg_right hclog (by positivity)
    rw [abs_le]
    have hwy_mul : (2 : ℤ) ^ L * (weight (w ∘ Sum.inr) : ℤ) ≤ ((d : ℤ) + 1) * 2 ^ L := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hwy_int (by positivity)
    have hds_nn : (0 : ℤ) ≤ dyadicSum L d (w ∘ Sum.inl) := Nat.cast_nonneg _
    have hwy_nn : (0 : ℤ) ≤ (2 : ℤ) ^ L * (weight (w ∘ Sum.inr) : ℤ) := by positivity
    constructor <;> linarith
  refine isPTF_and_ltfEval a₁ a₂ 0 0 (L + Nat.clog 2 (2 * d + 3)) ?_ ?_
  · intro z
    have hs : ∑ i, a₁ i * (z i).toNat =
        ∑ idx, dyadicBlockWeights L d idx * (z (Sum.inl idx)).toNat := by
      simp [a₁, Fintype.sum_sum_type]
    rw [hs]; exact hmargin (z ∘ Sum.inl)
  · intro z
    have hs : ∑ i, a₂ i * (z i).toNat =
        ∑ idx, dyadicBlockWeights L d idx * (z (Sum.inr idx)).toNat := by
      simp [a₂, Fintype.sum_sum_type]
    rw [hs]; exact hmargin (z ∘ Sum.inr)

/-- **Explicit `Θ(√N)` two-halfspace threshold-degree lower bound** [Sherstov2013Halfspaces]:
whenever `20 * d < L`, the intersection of two disjoint copies of `dyadicBlockHalfspace L d` on
`2 * (L + 1) * (d + 1)` bits (with integer weights in `[-2 ^ L, 2 ^ L]`) has threshold degree
strictly greater than `d`. Taking `L = 20 * d + 1` yields `N = 2 * (20 * d + 2) * (d + 1)` and
tight threshold degree `Θ(√N)` matching `isPTF_and_dyadicBlockHalfspace` (both halves sit strictly
below the trivial ceiling `N` starting at `d = 2`, `N = 252`). -/
theorem not_isPTF_and_dyadicBlockHalfspace {L d : ℕ} (hL : 20 * d < L) :
    ¬ IsPTF d (fun z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool =>
      dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr)) := by
  intro hptf
  rcases hasRationalApprox_or_of_isPTF_and hptf with h | h <;>
    exact not_hasRationalApprox_dyadicBlockHalfspace hL h

private theorem card_dyadicBlockIdx_sum (L d : ℕ) :
    Fintype.card (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d) = 2 * (L + 1) * (d + 1) := by
  simp only [DyadicBlockIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private noncomputable def twoHalfspacesEquiv (L d : ℕ) :
    (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d) ≃ Fin (2 * (L + 1) * (d + 1)) :=
  (Fintype.equivFin (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d)).trans
    (finCongr (card_dyadicBlockIdx_sum L d))

/-- Left integer weight vector on `Fin N` embedding `dyadicBlockWeights L d` into the first
`2 * (L + 1) * (d + 1)` coordinates (and `0` on any padding coordinates). -/
noncomputable def twoHalfspacesWeightsLeft (N L d : ℕ) (i : Fin N) : ℤ :=
  if h : (i : ℕ) < 2 * (L + 1) * (d + 1) then
    Sum.elim (dyadicBlockWeights L d) (fun _ => 0) ((twoHalfspacesEquiv L d).symm ⟨i, h⟩)
  else 0

/-- Right integer weight vector on `Fin N` embedding the disjoint second copy of
`dyadicBlockWeights L d` into the first `2 * (L + 1) * (d + 1)` coordinates. -/
noncomputable def twoHalfspacesWeightsRight (N L d : ℕ) (i : Fin N) : ℤ :=
  if h : (i : ℕ) < 2 * (L + 1) * (d + 1) then
    Sum.elim (fun _ => 0) (dyadicBlockWeights L d) ((twoHalfspacesEquiv L d).symm ⟨i, h⟩)
  else 0

/-- Explicit intersection of two integer-weight halfspaces on `Fin N → Bool` with weights in
`[-2 ^ L, 2 ^ L]`. -/
@[expose] noncomputable def twoHalfspacesFin (N L d : ℕ) : (Fin N → Bool) → Bool :=
  fun x =>
    ltfEval (fun i => (twoHalfspacesWeightsLeft N L d i : ℝ)) 0 x &&
    ltfEval (fun i => (twoHalfspacesWeightsRight N L d i : ℝ)) 0 x

/-- Every coordinate weight in `twoHalfspacesWeightsLeft` and `twoHalfspacesWeightsRight` has
magnitude at most `2 ^ L`. -/
theorem abs_twoHalfspacesWeights_le (N L d : ℕ) (i : Fin N) :
    |twoHalfspacesWeightsLeft N L d i| ≤ 2 ^ L ∧ |twoHalfspacesWeightsRight N L d i| ≤ 2 ^ L := by
  have h2L : (0 : ℤ) ≤ 2 ^ L := by positivity
  constructor <;>
    (first | unfold twoHalfspacesWeightsLeft | unfold twoHalfspacesWeightsRight) <;>
    split_ifs with h
  · cases (twoHalfspacesEquiv L d).symm ⟨i, h⟩ with
    | inl idx => exact abs_dyadicBlockWeights_le L d idx
    | inr _ => simp [h2L]
  · simp [h2L]
  · cases (twoHalfspacesEquiv L d).symm ⟨i, h⟩ with
    | inl _ => simp [h2L]
    | inr idx => exact abs_dyadicBlockWeights_le L d idx
  · simp [h2L]

/-- Helper relating `twoHalfspacesFin N L d` to `dyadicBlockHalfspace L d` under coordinate
re-indexing when `2 * (L + 1) * (d + 1) ≤ N`. -/
private theorem twoHalfspacesFin_eq_comp {N L d : ℕ} (hN : 2 * (L + 1) * (d + 1) ≤ N)
    (x : Fin N → Bool) :
    twoHalfspacesFin N L d x =
      (dyadicBlockHalfspace L d
          (fun idx => x ⟨(twoHalfspacesEquiv L d (Sum.inl idx) : ℕ),
            (twoHalfspacesEquiv L d (Sum.inl idx)).isLt.trans_le hN⟩) &&
       dyadicBlockHalfspace L d
          (fun idx => x ⟨(twoHalfspacesEquiv L d (Sum.inr idx) : ℕ),
            (twoHalfspacesEquiv L d (Sum.inr idx)).isLt.trans_le hN⟩)) := by
  let M : ℕ := 2 * (L + 1) * (d + 1)
  have hsum (w : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → ℤ) :
      ∑ i : Fin N,
        ((if h : (i : ℕ) < M then w ((twoHalfspacesEquiv L d).symm ⟨i, h⟩) else 0 : ℤ) : ℝ) *
          (x i).toNat =
      ∑ s : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d,
        (w s : ℝ) * (x ⟨(twoHalfspacesEquiv L d s : ℕ),
          (twoHalfspacesEquiv L d s).isLt.trans_le hN⟩).toNat := by
    let emb : Fin M ↪ Fin N :=
      ⟨fun j => ⟨j.val, j.isLt.trans_le hN⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
    have hsplit : ∑ i : Fin N,
          ((if h : (i : ℕ) < M then w ((twoHalfspacesEquiv L d).symm ⟨i, h⟩) else 0 : ℤ) : ℝ) *
            (x i).toNat =
        ∑ j : Fin M, (w ((twoHalfspacesEquiv L d).symm j) : ℝ) * (x (emb j)).toNat := by
      rw [← Finset.sum_subset (subset_univ ((univ : Finset (Fin M)).map emb)) fun i _ hi => by
        have hnot : ¬ (i : ℕ) < M := fun hlt =>
          hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        simp [hnot], Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => by
        have hj : ((emb j : Fin N) : ℕ) < M := j.isLt
        simp only [hj, ↓reduceDIte]
        rfl
    rw [hsplit]
    exact (Fintype.sum_equiv (twoHalfspacesEquiv L d) _ _ fun s => by
      simp only [Equiv.symm_apply_apply, emb]; rfl).symm
  simp only [twoHalfspacesFin, twoHalfspacesWeightsLeft, twoHalfspacesWeightsRight,
    ltfEval, dyadicBlockHalfspace]
  congr 1
  · exact decide_eq_decide.mpr (by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero] using
        iff_of_eq (congrArg (0 ≤ ·) (hsum (Sum.elim (dyadicBlockWeights L d) (fun _ => 0)))))
  · exact decide_eq_decide.mpr (by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add] using
        iff_of_eq (congrArg (0 ≤ ·) (hsum (Sum.elim (fun _ => 0) (dyadicBlockWeights L d)))))

/-- **BRS upper bound for `twoHalfspacesFin N L d`** [BeigelReingoldSpielman1995]. -/
theorem isPTF_twoHalfspacesFin {N L d : ℕ} (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    IsPTF (4 * (L + Nat.clog 2 (2 * d + 3) + 1)) (twoHalfspacesFin N L d) := by
  let π : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Fin N :=
    fun s => ⟨(twoHalfspacesEquiv L d s : ℕ), (twoHalfspacesEquiv L d s).isLt.trans_le hN⟩
  have hcomp := (isPTF_and_dyadicBlockHalfspace L d).comp_add_comp (fun _ => false) π
  have heq : (fun x : Fin N → Bool =>
      (fun z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool =>
        dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr))
      ((fun _ => false) + fun s => x (π s))) = twoHalfspacesFin N L d := by
    funext x
    rw [twoHalfspacesFin_eq_comp hN x]
    have harg : ((fun _ => false) + fun s => x (π s)) = fun s => x (π s) := by
      funext s; simp [Pi.add_apply, Bool.add_eq_xor]
    rw [harg]
    rfl
  rwa [heq] at hcomp

/-- **Explicit threshold-degree lower bound for `twoHalfspacesFin N L d`**
[Sherstov2013Halfspaces]: whenever `20 * d < L` and `2 * (L + 1) * (d + 1) ≤ N`,
`twoHalfspacesFin N L d` has threshold degree strictly greater than `d`. -/
theorem not_isPTF_twoHalfspacesFin {N L d : ℕ} (hL : 20 * d < L)
    (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    ¬ IsPTF d (twoHalfspacesFin N L d) := by
  intro hptf
  let M : ℕ := 2 * (L + 1) * (d + 1)
  let embed : (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool) → (Fin N → Bool) :=
    fun z i => if h : (i : ℕ) < M then z ((twoHalfspacesEquiv L d).symm ⟨i, h⟩) else false
  obtain ⟨p, hp_fc, hp_sign⟩ := isPTF_iff.mp hptf
  have hp_deg : p ∈ lowDegree ℝ (Fin N) d := mem_lowDegree_iff_fourierCoeff_eq_zero.mpr hp_fc
  have hcomp_deg :
      (fun z => p (embed z)) ∈ lowDegree ℝ (DyadicBlockIdx L d ⊕ DyadicBlockIdx L d) d := by
    refine comp_mem_lowDegree (fun i => ?_) hp_deg
    by_cases hi : (i : ℕ) < M
    · have hfn : (fun z => bitVal ℝ (embed z i)) =
          fun z => bitVal ℝ (z ((twoHalfspacesEquiv L d).symm ⟨i, hi⟩)) := by
        funext z; simp [embed, hi]
      rw [hfn]
      exact bitVal_mem_lowDegree _
    · have hfn : (fun z => bitVal ℝ (embed z i)) = fun _ => 0 := by
        funext z; simp [embed, hi, bitVal]
      rw [hfn]
      exact const_mem_lowDegree 1 0
  have heq (z : DyadicBlockIdx L d ⊕ DyadicBlockIdx L d → Bool) :
      twoHalfspacesFin N L d (embed z) =
        (dyadicBlockHalfspace L d (z ∘ Sum.inl) && dyadicBlockHalfspace L d (z ∘ Sum.inr)) := by
    rw [twoHalfspacesFin_eq_comp hN (embed z)]
    congr 1 <;> (congr 1; funext idx; simp [embed, M, (twoHalfspacesEquiv L d _).isLt])
  apply not_isPTF_and_dyadicBlockHalfspace hL
  refine isPTF_iff.mpr ⟨fun z => p (embed z),
    mem_lowDegree_iff_fourierCoeff_eq_zero.mp hcomp_deg, fun z => ?_⟩
  rw [← heq z]
  exact hp_sign (embed z)

/-- **Explicit `Ω(min(√N, log W))` and tight `Θ(√N)` two-halfspace threshold-degree theorem**
[Sherstov2013Halfspaces], [BeigelReingoldSpielman1995]: for any `N, W, d` with
`2 * (20 * d + 2) * (d + 1) ≤ N` and `2 ^ (20 * d + 1) ≤ W` (where `W` is the per-coordinate
integer weight ceiling `|a_k i| ≤ W`, distinct from the odd-shifted margin bound `2 ^ M` in
`isPTF_and_ltfEval`), there exist integer weight vectors `a₁, a₂ : Fin N → ℤ` bounded in magnitude
by `W` whose halfspace intersection has threshold degree strictly greater than `d` and at most
`4 * (20 * d + 1 + Nat.clog 2 (2 * d + 3) + 1)` (both halves are simultaneously non-trivial, i.e.
strictly below `N`, starting at `d = 2`, `N = 252`, where `deg_± > 2` and `deg_± ≤ 180`). -/
theorem exists_two_ltfEval_threshold_degree_bounds {N W d : ℕ}
    (hN : 2 * (20 * d + 2) * (d + 1) ≤ N) (hW : 2 ^ (20 * d + 1) ≤ W) :
    ∃ a₁ a₂ : Fin N → ℤ,
      (∀ i, |a₁ i| ≤ (W : ℤ) ∧ |a₂ i| ≤ (W : ℤ)) ∧
      ¬ IsPTF d (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) ∧
      IsPTF (4 * (20 * d + 1 + Nat.clog 2 (2 * d + 3) + 1)) (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) := by
  let L : ℕ := 20 * d + 1
  have hW_int : (2 : ℤ) ^ L ≤ (W : ℤ) := by exact_mod_cast hW
  refine ⟨twoHalfspacesWeightsLeft N L d, twoHalfspacesWeightsRight N L d, fun i => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_twoHalfspacesWeights_le N L d i
    exact ⟨h1.trans hW_int, h2.trans hW_int⟩
  · exact not_isPTF_twoHalfspacesFin (by omega) hN
  · exact isPTF_twoHalfspacesFin hN

/-! ### Part 5: Pattern-matrix discrepancy and randomized communication lower bounds -/

/-- **Exponential discrepancy lower bound for the pattern-matrix lift of two halfspaces**
[Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]: whenever `20 * d < L` and
`2 * (L + 1) * (d + 1) ≤ N`, the `(N, 4)`-pattern matrix of `twoHalfspacesFin N L d` has
discrepancy at most `1 / 2 ^ (d + 1)` (`2 ^ (-Ω(√N))` at `L = 20 * d + 1`). -/
theorem exists_discrepancy_patternFun_twoHalfspacesFin_le {N L d : ℕ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    ∃ ν : PMF ((Fin N → Fin 4 → Bool) × ((Fin N → Fin 4) × (Fin N → Bool))),
      discrepancy ν (patternFun N 4 (twoHalfspacesFin N L d)) ≤ 1 / (2 : ℝ) ^ (d + 1) :=
  exists_discrepancy_patternFun_four_le_of_not_isPTF (not_isPTF_twoHalfspacesFin hL hN)

/-- **Weakly unbounded-error (`PP`) public-coin communication lower bound for the pattern-matrix
lift of two halfspaces** [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]: every public-coin
protocol of depth at most `c` computing `patternFun N 4 (twoHalfspacesFin N L d)` with error at
most `1 / 2 - γ` satisfies `2 * γ * 2 ^ (d + 1) ≤ 2 ^ c`. -/
theorem publicCoin_solves_patternFun_twoHalfspacesFin_bound {N L d c : ℕ} {γ : ℝ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N)
    {μ : PublicCoin (Fin N → Fin 4 → Bool) ((Fin N → Fin 4) × (Fin N → Bool)) Bool}
    (hsol : μ.Solves (1 / 2 - γ)
      (fun x y b => patternFun N 4 (twoHalfspacesFin N L d) x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    2 * γ * (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ c :=
  PublicCoin.two_mul_pow_le_of_discrepancy_le_inv_two_pow
    (exists_discrepancy_patternFun_twoHalfspacesFin_le hL hN) hsol hdepth

/-- **Bounded-error public-coin communication lower bound for the pattern-matrix lift of two
halfspaces** [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]: `d` bits are required with
error `1 / 3` (`Ω(√N)` at `L = 20 * d + 1`, `N = 2 * (20 * d + 2) * (d + 1)`). -/
theorem publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge {N L d : ℕ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    (d : ℕ∞) ≤ PublicCoin.ecomplexityFun (1 / 3) (patternFun N 4 (twoHalfspacesFin N L d)) :=
  PublicCoin.le_ecomplexityFun_of_discrepancy_le_inv_two_pow
    (exists_discrepancy_patternFun_twoHalfspacesFin_le hL hN)

/-- **Bounded-error private-coin communication lower bound for the pattern-matrix lift of two
halfspaces** [Sherstov2011PatternMatrix], [Sherstov2013Halfspaces]. -/
theorem privateCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge {N L d : ℕ}
    (hL : 20 * d < L) (hN : 2 * (L + 1) * (d + 1) ≤ N) :
    (d : ℕ∞) ≤ PrivateCoin.ecomplexityFun (1 / 3) (patternFun N 4 (twoHalfspacesFin N L d)) :=
  (publicCoin_ecomplexityFun_patternFun_twoHalfspacesFin_ge hL hN).trans
    (PublicCoin.ecomplexityFun_le_privateCoin)

end Cslib.BitString
