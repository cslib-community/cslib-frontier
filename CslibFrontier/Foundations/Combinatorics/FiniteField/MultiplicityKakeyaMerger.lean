/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.Extractor.LeftoverHash
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat

/-!
# Multiplicity Kakeya Bounds, Lagrange Curve Mergers, and Weak-Source Extractors

This module formalizes a self-contained algebraic-combinatorial and pseudorandomness package over
arbitrary finite fields:

1. **Characteristic-free multivariate Hasse calculus and Multiplicity Schwartz–Zippel**:
   defining `mvHasseDeriv i P := (MvPolynomial.shift X P).coeff i` over any `CommSemiring`
   avoids factorials and works uniformly in all characteristics. We expose its coefficient and
   degree formulas (`coeff_mvHasseDeriv`, `totalDegree_mvHasseDeriv_le`), downward composition
   (`mvHasseDeriv_comp`, `vanishesToOrder_mvHasseDeriv`), the parametric curve Hasse chain rule
   (`eval_hasseDeriv_aeval_curve_eq_zero`), and the Multiplicity Schwartz–Zippel lemma in both
   sum-of-multiplicities and filtered counting forms (`sum_vanishingMult_piFinset_mul_le`,
   `card_filter_vanishesToOrder_piFinset_mul_le`), following [DvirKoppartySarafSudan2013].
2. **Unified parametric multiplicity Kakeya lower bound**: for any Kakeya set `K ⊆ F^n` (`n ≥ 1`)
   over a finite field `F` of size `q` and parameters `1 ≤ r`, `1 ≤ m`, `d < r * q`,
   `(q - 1) * (r - 1) + d < q * m`, we prove `C(d + n, n) ≤ #K * C(m + n - 1, n)`
   (`card_kakeya_mul_choose_ge_choose`), yielding Dvir's `C(q + n - 1, n) ≤ #K`
   (`dvir_kakeya_card_ge`), the sharp Kopparty–Lev–Saraf–Sudan bound
   `q^(2n) ≤ #K * (2q - 1)^n` (`klss_kakeya_card_mul_pow_ge`), and the DKSS bound
   `q^n ≤ #K * 2^n` (`dkss_kakeya_card_mul_two_pow_ge`).
3. **DKSS Lagrange curve-tube incidence and somewhere-source curve merger**: we prove the
   heavy-tube incidence bound for degree-`(Λ - 1)` Lagrange curves (`curveTubeIncidenceBound_of_le`)
   and deduce the somewhere-`k`-source curve merger (`isSource_curveMerger`) into
   `Cslib.Probability.PMF.IsSource` with exact min-entropy `log₂ K_out` (via probability-mass
   redistribution, with zero `log₂(1 - ε)` loss).
4. **Extractor composition, weak-source seed-majority simulation, and read-once branching-program
   lower bounds**: composing `curveMergerDist` (with the curve seed `t : F` marginalized out) with
   strong extractors (`dist_curveMergerExtractor_le`) or two-universal hashing
   (`dist_curveMergerTwoUniversal_le`) bounds `(s, output)` statistical distance to uniform on
   `Seed × Output`; for any bounded-error predicate `V : Output → Bool`, voting over all seed pairs
   `(t, s) : F × Seed` in `seedMajority` yields a weak-source failure-probability bound over
   `x ~ μ` (`toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`) and a per-`(V, ans)`
   support witness (`exists_seedMajority_eq_of_curveMergerExtractor`), paired with the source-first
   `ReadOnceProgram` width lower bound `(2 : ℝ) ^ (N - k) < Fintype.card S` for strong extractors
   (`rpow_lt_card_state_of_isStrongExtractor_readOnce`).

## Main definitions

* `Cslib.Combinatorics.FiniteField.mvHasseDeriv`,
  `Cslib.Combinatorics.FiniteField.VanishesToOrder`,
  `Cslib.Combinatorics.FiniteField.vanishingMult`: characteristic-free multivariate Hasse
  derivatives and vanishing multiplicity.
* `Cslib.Combinatorics.FiniteField.IsKakeyaSet`: finite-field Kakeya set predicate.
* `Cslib.Combinatorics.FiniteField.CurveTubeParams`,
  `Cslib.Combinatorics.FiniteField.lagrangeCurvePoly`,
  `Cslib.Combinatorics.FiniteField.lagrangeCurve`,
  `Cslib.Combinatorics.FiniteField.CurveTubeIncidenceBound`: degree-`(Λ - 1)` Lagrange curve
  interpolation and heavy-tube incidence predicate.
* `Cslib.Combinatorics.FiniteField.curveMergerDist`,
  `Cslib.Combinatorics.FiniteField.curveMergerError`,
  `Cslib.Combinatorics.FiniteField.seedMajority`: DKSS somewhere-source curve merger distribution,
  error bound, and strict-majority vote over `F × Seed`.

## Main results

* `Cslib.Combinatorics.FiniteField.coeff_mvHasseDeriv`,
  `Cslib.Combinatorics.FiniteField.eval_mvHasseDeriv`,
  `Cslib.Combinatorics.FiniteField.totalDegree_mvHasseDeriv_le`,
  `Cslib.Combinatorics.FiniteField.mvHasseDeriv_comp`,
  `Cslib.Combinatorics.FiniteField.vanishesToOrder_mvHasseDeriv`,
  `Cslib.Combinatorics.FiniteField.eval_hasseDeriv_aeval_curve_eq_zero`: Hasse derivative
  coefficients, degree bound, composition, downward vanishing order, and univariate curve chain
  rule.
* `Cslib.Combinatorics.FiniteField.sum_vanishingMult_piFinset_mul_le`,
  `Cslib.Combinatorics.FiniteField.card_filter_vanishesToOrder_piFinset_mul_le`: Multiplicity
  Schwartz–Zippel bounds over finite grids.
* `Cslib.Combinatorics.FiniteField.card_kakeya_mul_choose_ge_choose`,
  `Cslib.Combinatorics.FiniteField.dvir_kakeya_card_ge`,
  `Cslib.Combinatorics.FiniteField.klss_kakeya_card_mul_pow_ge`,
  `Cslib.Combinatorics.FiniteField.dkss_kakeya_card_mul_two_pow_ge`: finite-field Kakeya lower
  bounds.
* `Cslib.Combinatorics.FiniteField.curveTubeIncidenceBound_of_le`,
  `Cslib.Combinatorics.FiniteField.isSource_curveMerger`,
  `Cslib.Combinatorics.FiniteField.dist_curveMergerExtractor_le`,
  `Cslib.Combinatorics.FiniteField.dist_curveMergerTwoUniversal_le`,
  `Cslib.Combinatorics.FiniteField.toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`,
  `Cslib.Combinatorics.FiniteField.exists_seedMajority_eq_of_curveMergerExtractor`:
  DKSS curve-tube incidence discharge, exact-min-entropy somewhere-source merger bound,
  marginalized-curve-seed extractor compositions, weak-source seed-majority failure bound, and
  support averaging witness.
* `Cslib.Combinatorics.FiniteField.rpow_lt_card_state_of_isStrongExtractor_readOnce`: source-first
  read-once branching-program width lower bound from strong extractors.

## References

* [Z. Dvir, *On the Size of Kakeya Sets in Finite Fields*][Dvir2009]
* [Z. Dvir, S. Kopparty, S. Saraf, M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* S. Kopparty, V. F. Lev, S. Saraf, M. Sudan, *Kakeya-type sets in finite vector spaces*,
  J. Algebraic Combin. 34(3):337–355, 2011.
* [B. Chor, O. Goldreich, *Unbiased Bits from Sources of Weak Randomness and Probabilistic
  Communication Complexity*][ChorGoldreich1988]
* [P. Hatami, W. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024]
* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby, *A Pseudorandom Generator from any One-way
  Function*][HILL1999]
* [N. Nisan, D. Zuckerman, *Randomness is Linear in Space*][NisanZuckerman1996]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6
-/

public section

namespace Cslib.Combinatorics.FiniteField

open Finset MvPolynomial Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Cslib.BranchingPrograms
open scoped BigOperators NNReal

/-! ### Part 1: Characteristic-Free Multivariate Hasse Calculus & Multiplicity Schwartz–Zippel -/

/-- Characteristic-free `i`-th multivariate Hasse derivative `D^(i) P`, defined as the `i`-th
monomial coefficient of `MvPolynomial.shift X P` (valid over any `CommSemiring`). -/
@[expose] noncomputable def mvHasseDeriv {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  (MvPolynomial.shift (MvPolynomial.X : σ → MvPolynomial σ R) P).coeff i

/-- `P` vanishes at `a` to multiplicity at least `m` if all multivariate Hasse derivatives of
total order `< m` vanish at `a`. -/
@[expose] def VanishesToOrder {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) : Prop :=
  ∀ i : σ →₀ ℕ, i.degree < m → MvPolynomial.eval a (mvHasseDeriv i P) = 0

/-- The vanishing multiplicity of `P` at `a`: the least total order `k` for which some order-`k`
Hasse derivative of `P` is nonzero at `a` (and `0` if all Hasse derivatives vanish at `a`). -/
noncomputable def vanishingMult {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (a : σ → R) : ℕ :=
  open scoped Classical in
  if ∃ i : σ →₀ ℕ, MvPolynomial.eval a (mvHasseDeriv i P) ≠ 0 then
    sInf {k : ℕ | ∃ i : σ →₀ ℕ, i.degree = k ∧ MvPolynomial.eval a (mvHasseDeriv i P) ≠ 0}
  else 0

private theorem mvHasseDeriv_zero_right {σ R : Type*} [CommSemiring R] (i : σ →₀ ℕ) :
    mvHasseDeriv i (0 : MvPolynomial σ R) = 0 := by
  rw [mvHasseDeriv, map_zero]; rfl

private theorem mvHasseDeriv_add {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv i (P + Q) = mvHasseDeriv i P + mvHasseDeriv i Q := by
  rw [mvHasseDeriv, map_add]; rfl

private theorem mvHasseDeriv_smul {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (c : R) (P : MvPolynomial σ R) :
    mvHasseDeriv i (c • P) = c • mvHasseDeriv i P := by
  rw [mvHasseDeriv, map_smul]; rfl

private theorem mvHasseDeriv_mul {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv i (P * Q) =
      ∑ pq ∈ Finset.antidiagonal i, mvHasseDeriv pq.1 P * mvHasseDeriv pq.2 Q := by
  simp only [mvHasseDeriv, map_mul, MvPolynomial.coeff_mul]

private theorem mvHasseDeriv_C {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (i : σ →₀ ℕ) (c : R) :
    mvHasseDeriv i (C c : MvPolynomial σ R) = if i = 0 then C c else 0 := by
  have hsh : MvPolynomial.shift (X : σ → MvPolynomial σ R) (C c : MvPolynomial σ R) = C (C c) := by
    rw [MvPolynomial.shift, aeval_C]; rfl
  rw [mvHasseDeriv, hsh, coeff_C]
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem mvHasseDeriv_X_pow {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (v : σ) (b : ℕ) :
    mvHasseDeriv i ((X v : MvPolynomial σ R) ^ b) =
      if i ≤ Finsupp.single v b then
        monomial (Finsupp.single v b - i) ((b.choose (i v)) • (1 : R))
      else 0 := by
  classical
  have hshift : MvPolynomial.shift (X : σ → MvPolynomial σ R) ((X v : MvPolynomial σ R) ^ b) =
      ∑ k ∈ range (b + 1),
        monomial (Finsupp.single v k) ((b.choose k) • (X v : MvPolynomial σ R) ^ (b - k)) := by
    rw [map_pow, shift_X, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [X_pow_eq_monomial, ← C_pow, mul_comm (monomial _ _), C_mul_monomial, mul_one,
      mul_comm _ ((b.choose k : MvPolynomial σ (MvPolynomial σ R))), ← nsmul_eq_mul,
      smul_monomial]
  rw [mvHasseDeriv, hshift, coeff_sum]
  by_cases hle : i ≤ Finsupp.single v b
  · rw [ite_eq_left hle]
    have hiv : i v ≤ b := by simpa only [Finsupp.single_eq_same] using Finsupp.le_def.mp hle v
    have hi_eq : i = Finsupp.single v (i v) := by
      ext w
      by_cases hw : w = v
      · rw [hw, Finsupp.single_eq_same]
      · have h0 : i w ≤ 0 := by
          have := Finsupp.le_def.mp hle w
          rwa [Finsupp.single_eq_of_ne hw] at this
        rw [Nat.le_zero.mp h0, Finsupp.single_eq_of_ne hw]
    rw [sum_eq_single (i v)]
    · rw [coeff_monomial, ite_eq_left hi_eq.symm, X_pow_eq_monomial, smul_monomial]
      refine congrArg (fun e => monomial e _) (Finsupp.ext fun w => ?_)
      by_cases hw : w = v
      · rw [hw, Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw, Finsupp.single_eq_of_ne hw,
          Nat.zero_sub]
    · intro k _ hk
      rw [coeff_monomial, ite_eq_right]
      intro heq
      apply hk
      have hval := congrArg (fun f : σ →₀ ℕ => f v) heq
      simpa only [Finsupp.single_eq_same] using hval
    · intro hmem
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hiv)) hmem
  · rw [ite_eq_right hle]
    refine sum_eq_zero fun k hk => ?_
    rw [coeff_monomial, ite_eq_right]
    intro heq
    apply hle
    rw [← heq, Finsupp.le_def]
    intro w
    by_cases hw : w = v
    · rw [hw, Finsupp.single_eq_same, Finsupp.single_eq_same]
      exact Nat.le_of_lt_succ (mem_range.mp hk)
    · rw [Finsupp.single_eq_of_ne hw, Finsupp.single_eq_of_ne hw]

private theorem mvHasseDeriv_monomial {σ R : Type*} [CommSemiring R]
    (i d : σ →₀ ℕ) (c : R) :
    mvHasseDeriv i (monomial d c) =
      if i ≤ d then
        monomial (d - i) ((∏ v ∈ d.support, (d v).choose (i v)) • c)
      else 0 := by
  classical
  induction d using Finsupp.induction generalizing i with
  | zero =>
    rw [monomial_zero', mvHasseDeriv_C, Finsupp.support_zero, prod_empty, one_smul]
    have hiff : i = 0 ↔ i ≤ (0 : σ →₀ ℕ) :=
      ⟨fun h => h ▸ le_rfl, fun h => le_antisymm h zero_le⟩
    by_cases h0 : i = 0
    · rw [ite_eq_left h0, ite_eq_left (hiff.mp h0), h0, tsub_zero, monomial_zero']
    · rw [ite_eq_right h0, ite_eq_right (mt hiff.mpr h0)]
  | single_add a b d ha hb ih =>
    have hmon : monomial (Finsupp.single a b + d) c =
        (X a : MvPolynomial σ R) ^ b * monomial d c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hmon, mvHasseDeriv_mul]
    set p₀ : σ →₀ ℕ := Finsupp.single a (i a)
    set q₀ : σ →₀ ℕ := i - p₀
    have hpq₀ : p₀ + q₀ = i := by
      ext w
      by_cases hw : w = a
      · rw [hw, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self, add_zero]
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw, zero_add, tsub_zero]
    have hda : d a = 0 := Finsupp.notMem_support_iff.mp ha
    have hsum :
        ∑ pq ∈ Finset.antidiagonal i,
          mvHasseDeriv pq.1 ((X a : MvPolynomial σ R) ^ b) * mvHasseDeriv pq.2 (monomial d c) =
        mvHasseDeriv p₀ ((X a : MvPolynomial σ R) ^ b) * mvHasseDeriv q₀ (monomial d c) := by
      refine sum_eq_single (p₀, q₀) ?_ ?_
      · rintro ⟨p, q⟩ hmem hne
        rw [mvHasseDeriv_X_pow, ih]
        by_cases hp : p ≤ Finsupp.single a b
        · by_cases hq : q ≤ d
          · exfalso
            apply hne
            have hpq : p + q = i := Finset.mem_antidiagonal.mp hmem
            have hqa : q a = 0 := Nat.le_zero.mp ((Finsupp.le_def.mp hq a).trans_eq hda)
            have hp_eq : p = p₀ := by
              ext w
              by_cases hw : w = a
              · rw [hw]
                have hwa := congrArg (fun f : σ →₀ ℕ => f a) hpq
                simp only [Finsupp.add_apply, hqa, add_zero] at hwa
                rw [hwa, Finsupp.single_eq_same]
              · have hpw : p w = 0 := Nat.le_zero.mp (by
                  have := Finsupp.le_def.mp hp w
                  rwa [Finsupp.single_eq_of_ne hw] at this)
                rw [hpw, Finsupp.single_eq_of_ne hw]
            have hq_eq : q = q₀ := by
              ext w
              have hww := congrArg (fun f : σ →₀ ℕ => f w) hpq
              simp only [Finsupp.add_apply] at hww
              rw [hp_eq] at hww
              simp only [q₀, Finsupp.tsub_apply]
              omega
            exact Prod.ext hp_eq hq_eq
          · rw [ite_eq_right hq, mul_zero]
        · rw [ite_eq_right hp, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr hpq₀) hnot
    rw [hsum, mvHasseDeriv_X_pow, ih]
    have hle_iff : i ≤ Finsupp.single a b + d ↔ p₀ ≤ Finsupp.single a b ∧ q₀ ≤ d := by
      constructor
      · intro h
        refine ⟨Finsupp.le_def.mpr fun w => ?_, Finsupp.le_def.mpr fun w => ?_⟩
        · by_cases hw : w = a
          · rw [hw]
            have hwa := Finsupp.le_def.mp h a
            simpa only [p₀, Finsupp.add_apply, Finsupp.single_eq_same, hda, add_zero] using hwa
          · rw [Finsupp.single_eq_of_ne hw, Finsupp.single_eq_of_ne hw]
        · by_cases hw : w = a
          · rw [hw]
            simp only [q₀, p₀, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self, Nat.zero_le]
          · have hww := Finsupp.le_def.mp h w
            simpa only [q₀, p₀, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hw,
              tsub_zero, zero_add] using hww
      · rintro ⟨hp, hq⟩
        rw [Finsupp.le_def]
        intro w
        have hww := congrArg (fun f : σ →₀ ℕ => f w) hpq₀
        simp only [Finsupp.add_apply] at hww ⊢
        rw [← hww]
        exact add_le_add (Finsupp.le_def.mp hp w) (Finsupp.le_def.mp hq w)
    by_cases hle : i ≤ Finsupp.single a b + d
    · obtain ⟨hp, hq⟩ := hle_iff.mp hle
      rw [ite_eq_left hle, ite_eq_left hp, ite_eq_left hq, monomial_mul_monomial, smul_mul_assoc,
        one_mul, ← mul_smul]
      have hsupp : (Finsupp.single a b + d).support = insert a d.support := by
        ext w
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, mem_insert]
        by_cases hw : w = a
        · rw [hw, Finsupp.single_eq_same, hda, add_zero]
          exact ⟨fun _ => Or.inl rfl, fun _ => hb⟩
        · rw [Finsupp.single_eq_of_ne hw, zero_add]
          exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' hw) id⟩
      refine congr_arg₂ (fun e r => monomial e r) (Finsupp.ext fun w => ?_) (congrArg (· • c) ?_)
      · by_cases hw : w = a
        · rw [hw]
          simp only [p₀, q₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            hda, add_zero, tsub_self]
        · simp only [p₀, q₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hw,
            zero_add, tsub_zero]
      · rw [hsupp, prod_insert ha, Finsupp.add_apply, Finsupp.single_eq_same, hda, add_zero]
        simp only [Finsupp.single_eq_same]
        refine congrArg (b.choose (i a) * ·) (prod_congr rfl fun w hw => ?_)
        have hwa : w ≠ a := fun h => ha (h ▸ hw)
        simp only [p₀, q₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hwa,
          zero_add, tsub_zero]
    · rw [ite_eq_right hle]
      by_cases hp : p₀ ≤ Finsupp.single a b
      · have hq : ¬ q₀ ≤ d := fun hq => hle (hle_iff.mpr ⟨hp, hq⟩)
        rw [ite_eq_left hp, ite_eq_right hq, mul_zero]
      · rw [ite_eq_right hp, zero_mul]

/-- Coefficient formula for the `i`-th multivariate Hasse derivative: the `e`-th coefficient of
`mvHasseDeriv i P` equals `(∏ v ∈ (e + i).support, C((e + i) v, i v)) • P.coeff (e + i)`. -/
theorem coeff_mvHasseDeriv {σ R : Type*} [CommSemiring R]
    (i e : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv i P).coeff e =
      (∏ v ∈ (e + i).support, ((e + i) v).choose (i v)) • P.coeff (e + i) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [mvHasseDeriv_add]
    change (mvHasseDeriv i P).coeff e + (mvHasseDeriv i Q).coeff e =
      _ • (P.coeff (e + i) + Q.coeff (e + i))
    rw [hP, hQ, smul_add]
  | monomial d c =>
    rw [mvHasseDeriv_monomial, coeff_monomial]
    by_cases hde : d = e + i
    · subst hde
      rw [ite_eq_left (le_add_left le_rfl), coeff_monomial, ite_eq_left (add_tsub_cancel_right e i),
        ite_eq_left rfl]
    · rw [ite_eq_right hde, smul_zero]
      by_cases hle : i ≤ d
      · rw [ite_eq_left hle, coeff_monomial, ite_eq_right]
        intro heq
        apply hde
        rw [← heq, tsub_add_cancel_of_le hle]
      · rw [ite_eq_right hle]
        rfl

/-- Evaluating `mvHasseDeriv i P` at `a` equals the `i`-th coefficient of `MvPolynomial.shift a P`.
-/
theorem eval_mvHasseDeriv {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (P : MvPolynomial σ R) (a : σ → R) :
    MvPolynomial.eval a (mvHasseDeriv i P) = (MvPolynomial.shift a P).coeff i := by
  have h := MvPolynomial.map_shift (aeval a : MvPolynomial σ R →ₐ[R] R)
    (X : σ → MvPolynomial σ R) P
  have h1 : (fun v => (aeval a : MvPolynomial σ R →ₐ[R] R) (X v)) = a := by
    funext v; simp only [aeval_X]
  rw [h1] at h
  rw [← h, mvHasseDeriv, coeff_map]
  exact (congrFun (aeval_eq_eval a) _).symm

/-- Characteristic-free composition law for multivariate Hasse derivatives:
`D^(i') (D^(i) P) = (∏ v, C(i v + i' v, i v)) • D^(i + i') P`. -/
theorem mvHasseDeriv_comp {σ R : Type*} [CommSemiring R]
    (i i' : σ →₀ ℕ) (P : MvPolynomial σ R) :
    mvHasseDeriv i' (mvHasseDeriv i P) =
      (∏ v ∈ (i + i').support, (i v + i' v).choose (i v)) • mvHasseDeriv (i + i') P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [mvHasseDeriv_add, mvHasseDeriv_add, mvHasseDeriv_add, hP, hQ, smul_add]
  | monomial d c =>
    rw [mvHasseDeriv_monomial, mvHasseDeriv_monomial]
    have hiff : i ≤ d ∧ i' ≤ d - i ↔ i + i' ≤ d := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [Finsupp.le_def]
        intro v
        have h1v := Finsupp.le_def.mp h1 v
        have h2v := Finsupp.le_def.mp h2 v
        simp only [Finsupp.tsub_apply] at h2v
        simp only [Finsupp.add_apply]
        omega
      · intro h
        refine ⟨Finsupp.le_def.mpr fun v => le_trans (Nat.le_add_right _ _) (Finsupp.le_def.mp h v),
          Finsupp.le_def.mpr fun v => ?_⟩
        have hv := Finsupp.le_def.mp h v
        simp only [Finsupp.add_apply] at hv
        simp only [Finsupp.tsub_apply]
        omega
    by_cases hsum : i + i' ≤ d
    · obtain ⟨h1, h2⟩ := hiff.mpr hsum
      rw [ite_eq_left h1, mvHasseDeriv_monomial, ite_eq_left h2, ite_eq_left hsum, smul_monomial,
        smul_smul, smul_smul, tsub_tsub]
      congr 2
      have hsub1 : (d - i).support ⊆ d.support := fun v hv => by
        rw [Finsupp.mem_support_iff] at hv ⊢
        intro hd0; apply hv; simp only [Finsupp.tsub_apply, hd0, Nat.zero_sub]
      have hsub2 : (i + i').support ⊆ d.support := fun v hv => by
        rw [Finsupp.mem_support_iff] at hv ⊢
        intro hd0
        have := Finsupp.le_def.mp hsum v
        rw [hd0] at this
        exact hv (Nat.le_zero.mp this)
      rw [prod_subset hsub1 (fun v _ hv => by
        have h0 : (d - i) v = 0 := Finsupp.notMem_support_iff.mp hv
        have hi'0 : i' v = 0 := Nat.le_zero.mp ((Finsupp.le_def.mp h2 v).trans_eq h0)
        simp only [h0, hi'0, Nat.choose_zero_right])]
      rw [prod_subset hsub2 (fun v _ hv => by
        have h0 : (i + i') v = 0 := Finsupp.notMem_support_iff.mp hv
        simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at h0
        simp only [h0.1, h0.2, add_zero, Nat.choose_zero_right])]
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun v _ => ?_
      have hcm := Nat.choose_mul (n := d v) (k := i v + i' v) (s := i v) (Nat.le_add_right _ _)
      simp only [Nat.add_sub_cancel_left] at hcm
      simp only [Finsupp.tsub_apply, Finsupp.add_apply]
      linarith
    · rw [ite_eq_right hsum, smul_zero]
      by_cases h1 : i ≤ d
      · have h2 : ¬ i' ≤ d - i := fun h2 => hsum (hiff.mp ⟨h1, h2⟩)
        rw [ite_eq_left h1, mvHasseDeriv_monomial, ite_eq_right h2]
      · rw [ite_eq_right h1, mvHasseDeriv_zero_right]

/-- Downward vanishing order: if `P` vanishes to order `m` at `a`, then `mvHasseDeriv i P`
vanishes to order `m - i.degree` at `a` (in every characteristic). -/
theorem vanishesToOrder_mvHasseDeriv {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) (i : σ →₀ ℕ) :
    VanishesToOrder (mvHasseDeriv i P) a (m - i.degree) := by
  intro i' hi'
  rw [mvHasseDeriv_comp, map_nsmul, hP (i + i') (by rw [map_add]; omega), smul_zero]

/-- For any nonzero polynomial over a commutative ring, vanishing to order `m` at `a` is
equivalent to `m ≤ vanishingMult P a`. -/
theorem vanishesToOrder_iff_le_vanishingMult {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) (a : σ → R) (m : ℕ) :
    VanishesToOrder P a m ↔ m ≤ vanishingMult P a := by
  classical
  have hex : ∃ i : σ →₀ ℕ, MvPolynomial.eval a (mvHasseDeriv i P) ≠ 0 := by
    have hsh : MvPolynomial.shift a P ≠ 0 := fun h =>
      hP (MvPolynomial.shift_injective (R := R) (A := R) Function.injective_id a
        (by rw [h, map_zero]))
    obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr hsh
    exact ⟨i, by rw [eval_mvHasseDeriv]; exact MvPolynomial.mem_support_iff.mp hi⟩
  have hne : {k : ℕ | ∃ i : σ →₀ ℕ, i.degree = k ∧
      MvPolynomial.eval a (mvHasseDeriv i P) ≠ 0}.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i.degree, i, rfl, hi⟩
  rw [vanishingMult, ite_eq_left hex]
  constructor
  · intro hV
    refine le_csInf hne ?_
    rintro k ⟨i, rfl, hi⟩
    by_contra hlt
    exact hi (hV i (not_le.mp hlt))
  · intro hle i hi
    by_contra hne0
    have hmem : i.degree ∈ {k : ℕ | ∃ j : σ →₀ ℕ, j.degree = k ∧
        MvPolynomial.eval a (mvHasseDeriv j P) ≠ 0} := ⟨i, rfl, hne0⟩
    have hle' := Nat.sInf_le hmem
    omega

/-- **Parametric Curve Hasse Chain Rule**: if `P` vanishes to order `m` at `γ(t₀)`, then all
univariate Hasse derivatives of `aeval γ P` of order `< m` vanish at `t₀`. -/
theorem eval_hasseDeriv_aeval_curve_eq_zero {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} {γ : σ → Polynomial R} {t₀ : R} {m : ℕ}
    (hP : VanishesToOrder P (fun v => (γ v).eval t₀) m) {j : ℕ} (hj : j < m) :
    (Polynomial.hasseDeriv j (MvPolynomial.aeval γ P)).eval t₀ = 0 := by
  classical
  rw [← Polynomial.taylor_coeff]
  set a : σ → R := fun v => (γ v).eval t₀
  set δ : σ → Polynomial R := fun v => Polynomial.taylor t₀ (γ v) - Polynomial.C (a v)
  have hXdvd : ∀ v : σ, Polynomial.X ∣ δ v := fun v =>
    Polynomial.X_dvd_iff.mpr (by
      rw [Polynomial.coeff_sub, Polynomial.taylor_coeff_zero, Polynomial.coeff_C_zero, sub_self])
  have htay : Polynomial.taylor t₀ (MvPolynomial.aeval γ P) =
      MvPolynomial.aeval δ (MvPolynomial.shift a P) := by
    change (Polynomial.taylorAlgHom t₀) (MvPolynomial.aeval γ P) = _
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.shift, MvPolynomial.comp_aeval_apply]
    refine congrFun (congrArg DFunLike.coe (congrArg MvPolynomial.aeval ?_)) P
    funext v
    simp only [Polynomial.taylorAlgHom_apply, map_add, aeval_X, aeval_C,
      Polynomial.algebraMap_eq, δ, sub_add_cancel]
  rw [htay, (MvPolynomial.shift a P).as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  have hdeg : m ≤ i.degree := by
    by_contra hlt
    have h0 := hP i (not_le.mp hlt)
    rw [eval_mvHasseDeriv] at h0
    exact MvPolynomial.mem_support_iff.mp hi h0
  have hdvd : Polynomial.X ^ i.degree ∣
      MvPolynomial.aeval δ (monomial i ((shift a P).coeff i)) := by
    rw [aeval_monomial, Finsupp.prod]
    refine dvd_mul_of_dvd_right ?_ _
    have hprod : ∏ v ∈ i.support, Polynomial.X ^ (i v) ∣ ∏ v ∈ i.support, (δ v) ^ (i v) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun v _ => pow_dvd_pow_of_dvd (hXdvd v) (i v)
    rw [Finset.prod_pow_eq_pow_sum] at hprod
    exact hprod
  have hXm : Polynomial.X ^ m ∣ MvPolynomial.aeval δ (monomial i ((shift a P).coeff i)) :=
    (pow_dvd_pow Polynomial.X hdeg).trans hdvd
  obtain ⟨q, hq⟩ := hXm
  rw [hq, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (not_le.mpr hj)

/-- The total degree of `mvHasseDeriv i P` is at most `P.totalDegree - i.degree`. -/
theorem totalDegree_mvHasseDeriv_le {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv i P).totalDegree ≤ P.totalDegree - i.degree := by
  classical
  refine Finset.sup_le fun e he => ?_
  have hne : P.coeff (e + i) ≠ 0 := by
    intro h0
    have hc := coeff_mvHasseDeriv i e P
    rw [h0, smul_zero] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hle : (e + i).degree ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [map_add] at hle
  change e.degree ≤ P.totalDegree - i.degree
  omega

private theorem degreeOf_mvHasseDeriv_le {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (v : σ) (P : MvPolynomial σ R) :
    (mvHasseDeriv i P).degreeOf v ≤ P.degreeOf v - i v := by
  classical
  refine degreeOf_le_iff.mpr fun e he => ?_
  have hne : P.coeff (e + i) ≠ 0 := by
    intro h0
    have hc := coeff_mvHasseDeriv i e P
    rw [h0, smul_zero] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hle : (e + i) v ≤ P.degreeOf v :=
    MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply] at hle
  omega

private theorem rootMultiplicity_ge_of_forall_eval_hasseDeriv_eq_zero {R : Type*}
    [CommRing R] {g : Polynomial R} (hg : g ≠ 0) {b : R} {m : ℕ}
    (h : ∀ j < m, (Polynomial.hasseDeriv j g).eval b = 0) :
    m ≤ g.rootMultiplicity b := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  have htne : Polynomial.taylor b g ≠ 0 := (Polynomial.taylor_eq_zero b g).not.mpr hg
  exact Polynomial.le_natTrailingDegree htne fun j hj => by
    change (Polynomial.taylor b g).coeff j = 0
    rw [Polynomial.taylor_coeff]
    exact h j hj

private theorem sum_rootMultiplicity_le_natDegree {R : Type*} [CommRing R] [IsDomain R]
    {g : Polynomial R} (S : Finset R) :
    ∑ b ∈ S, g.rootMultiplicity b ≤ g.natDegree := by
  classical
  have h1 : ∑ b ∈ S, g.rootMultiplicity b = ∑ b ∈ S, g.roots.count b :=
    sum_congr rfl fun b _ => (Polynomial.count_roots g).symm
  have h2 : ∑ b ∈ S, g.roots.count b = ∑ b ∈ S ∩ g.roots.toFinset, g.roots.count b := by
    refine (Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_).symm
    have hnot' : b ∉ g.roots := fun hm =>
      hnot (Finset.mem_inter.mpr ⟨hb, Multiset.mem_toFinset.mpr hm⟩)
    exact Multiset.count_eq_zero_of_notMem hnot'
  have h3 : ∑ b ∈ S ∩ g.roots.toFinset, g.roots.count b ≤
      ∑ b ∈ g.roots.toFinset, g.roots.count b :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have h4 : ∑ b ∈ g.roots.toFinset, g.roots.count b = Multiset.card g.roots :=
    Multiset.toFinset_sum_count_eq g.roots
  exact h1.le.trans (h2.le.trans (h3.trans (h4.le.trans (Polynomial.card_roots' g))))

private theorem lastVariableEquiv_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (d : Fin (n + 1) →₀ ℕ) (c : R) :
    lastVariableEquiv R n (monomial d c) =
      Polynomial.C (monomial (d.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) c) *
        Polynomial.X ^ (d (Fin.last n)) := by
  have hmon : monomial d c =
      C c * ∏ v : Fin (n + 1), (X v : MvPolynomial (Fin (n + 1)) R) ^ d v := by
    rw [monomial_eq, Finsupp.prod_of_support_subset d (subset_univ _) _ (fun _ _ => pow_zero _)]
  have hmon' : monomial (d.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) c =
      C c * ∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ d j.castSucc := by
    rw [monomial_eq, Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ => pow_zero _)]
    rfl
  rw [hmon, map_mul, map_prod, lastVariableEquiv_C, Fin.prod_univ_castSucc, map_pow,
    lastVariableEquiv_X_last, ← mul_assoc, hmon', map_mul, map_prod]
  congr 2
  refine prod_congr rfl fun j _ => ?_
  rw [map_pow, lastVariableEquiv_X_castSucc, map_pow]

private theorem coeff_coeff_lastVariableEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (m : Fin n →₀ ℕ) :
    ((lastVariableEquiv R n P).coeff k).coeff m =
      P.coeff (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add]
    change ((lastVariableEquiv R n P).coeff k).coeff m +
        ((lastVariableEquiv R n Q).coeff k).coeff m =
      P.coeff _ + Q.coeff _
    rw [hP, hQ]
  | monomial d c =>
    rw [lastVariableEquiv_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    have hiff : d = m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k ↔
        k = d (Fin.last n) ∧ d.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn = m := by
      constructor
      · intro hd
        subst hd
        refine ⟨?_, Finsupp.ext fun j => ?_⟩
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          have h0 : m.mapDomain Fin.castSucc (Fin.last n) = 0 :=
            Finsupp.mapDomain_of_notMem_range m (Fin.last n) (by
              rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
          rw [h0, zero_add]
        · simp only [Finsupp.comapDomain_apply, Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
      · rintro ⟨hk, hm⟩
        ext v
        refine Fin.lastCases ?_ (fun j => ?_) v
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same, hk]
          have h0 : m.mapDomain Fin.castSucc (Fin.last n) = 0 :=
            Finsupp.mapDomain_of_notMem_range m (Fin.last n) (by
              rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
          rw [h0, zero_add]
        · have hj := congrArg (fun f : Fin n →₀ ℕ => f j) hm
          simp only [Finsupp.comapDomain_apply] at hj
          simp only [Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero, hj]
    by_cases hk : k = d (Fin.last n)
    · rw [ite_eq_left hk, coeff_monomial]
      by_cases hm : d.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn = m
      · rw [ite_eq_left hm, ite_eq_left (hiff.mpr ⟨hk, hm⟩)]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mp h).2)]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk (hiff.mp h).1)]; rfl

private theorem coeff_lastVariableEquiv_mvHasseDeriv_mapDomain {R : Type*} [CommSemiring R]
    {n : ℕ} (i₀ : Fin n →₀ ℕ) (P : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    (lastVariableEquiv R n (mvHasseDeriv (i₀.mapDomain Fin.castSucc) P)).coeff k =
      mvHasseDeriv i₀ ((lastVariableEquiv R n P).coeff k) := by
  ext m
  rw [coeff_coeff_lastVariableEquiv, coeff_mvHasseDeriv, coeff_mvHasseDeriv,
    coeff_coeff_lastVariableEquiv]
  set i₁ : Fin (n + 1) →₀ ℕ := i₀.mapDomain Fin.castSucc
  have hexp :
      (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) + i₁ =
        (m + i₀).mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k := by
    rw [add_right_comm, ← Finsupp.mapDomain_add]
  rw [hexp]
  congr 1
  have h1 :
      ∏ v ∈ ((m + i₀).mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k).support,
        (((m + i₀).mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) v).choose (i₁ v) =
      ∏ v : Fin (n + 1),
        (((m + i₀).mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) v).choose (i₁ v) := by
    refine Finset.prod_subset (subset_univ _) fun v _ hv => ?_
    have hv0 : ((m + i₀).mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) v = 0 :=
      Finsupp.notMem_support_iff.mp hv
    have hi1v : i₁ v = 0 := by
      revert hv0
      refine Fin.lastCases (fun _ => ?_) (fun j hv0 => ?_) v
      · exact Finsupp.mapDomain_of_notMem_range i₀ (Fin.last n) (by
          rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
      · have h0 : (m + i₀) j = 0 := by
          simpa only [Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero] using hv0
        rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at h0
        dsimp only [i₁]
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), h0.2]
    rw [hv0, hi1v, Nat.choose_zero_right]
  have h2 :
      ∏ j ∈ (m + i₀).support, ((m + i₀) j).choose (i₀ j) =
        ∏ j : Fin n, ((m + i₀) j).choose (i₀ j) := by
    refine Finset.prod_subset (subset_univ _) fun j _ hj => ?_
    have hj0 : (m + i₀) j = 0 := Finsupp.notMem_support_iff.mp hj
    have hi0 : i₀ j = 0 := by
      rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at hj0
      exact hj0.2
    rw [hj0, hi0, Nat.choose_zero_right]
  rw [h1, h2, Fin.prod_univ_castSucc]
  have hlast : i₁ (Fin.last n) = 0 :=
    Finsupp.mapDomain_of_notMem_range i₀ (Fin.last n) (by
      rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
  rw [hlast, Nat.choose_zero_right, mul_one]
  refine prod_congr rfl fun j _ => ?_
  simp only [i₁, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]

private theorem totalDegree_coeff_lastVariableEquiv_add_le {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} {k : ℕ}
    (hk : (lastVariableEquiv R n P).coeff k ≠ 0) :
    ((lastVariableEquiv R n P).coeff k).totalDegree + k ≤ P.totalDegree := by
  have hsupp : ((lastVariableEquiv R n P).coeff k).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr hk
  have hle : ∀ m ∈ ((lastVariableEquiv R n P).coeff k).support, m.degree + k ≤ P.totalDegree := by
    intro m hm
    have hcoeff : P.coeff (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) ≠ 0 := by
      rw [← coeff_coeff_lastVariableEquiv]
      exact MvPolynomial.mem_support_iff.mp hm
    have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    change (m.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k).degree ≤ P.totalDegree at hdeg
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single] at hdeg
    exact hdeg
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hsupp (fun e : Fin n →₀ ℕ => e.degree)
  change ((lastVariableEquiv R n P).coeff k).support.sup (fun e => e.degree) + k ≤ P.totalDegree
  rw [hmax]
  exact hle m hm

private theorem map_lastVariableEquiv_eq_aeval {R : Type*} [CommSemiring R] {n : ℕ}
    (a' : Fin n → R) (Q : MvPolynomial (Fin (n + 1)) R) :
    (lastVariableEquiv R n Q).map (MvPolynomial.eval a') =
      MvPolynomial.aeval (Fin.snoc (fun j => Polynomial.C (a' j)) Polynomial.X) Q := by
  have h : (Polynomial.mapRingHom (MvPolynomial.eval a')).comp
      (lastVariableEquiv R n).toRingHom =
      (MvPolynomial.aeval (Fin.snoc (fun j => Polynomial.C (a' j)) Polynomial.X)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change Polynomial.map (MvPolynomial.eval a') (lastVariableEquiv R n (C r)) =
        MvPolynomial.aeval (Fin.snoc (fun j => Polynomial.C (a' j)) Polynomial.X) (C r)
      simp only [lastVariableEquiv_C, Polynomial.map_C, eval_C, aeval_C, Polynomial.algebraMap_eq]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · change Polynomial.map (MvPolynomial.eval a') (lastVariableEquiv R n (X (Fin.last n))) =
          MvPolynomial.aeval (Fin.snoc (fun j => Polynomial.C (a' j)) Polynomial.X) (X (Fin.last n))
        simp only [lastVariableEquiv_X_last, Polynomial.map_X, aeval_X, Fin.snoc_last]
      · change Polynomial.map (MvPolynomial.eval a') (lastVariableEquiv R n (X j.castSucc)) =
          MvPolynomial.aeval (Fin.snoc (fun j => Polynomial.C (a' j)) Polynomial.X) (X j.castSucc)
        simp only [lastVariableEquiv_X_castSucc, Polynomial.map_C, eval_X, aeval_X,
          Fin.snoc_castSucc]
  exact RingHom.congr_fun h Q

/-- **Multiplicity Schwartz–Zippel Lemma (sum form)**: over an integral domain `R` and finite
grid `S ^ n`, the sum of vanishing multiplicities of a nonzero polynomial of total degree `≤ d`
satisfies `(∑ a ∈ S^n, vanishingMult P a) * #S ≤ d * #S ^ n`. -/
theorem sum_vanishingMult_piFinset_mul_le {R : Type*} [CommRing R] [IsDomain R]
    {n d : ℕ} {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (hd : P.totalDegree ≤ d) (S : Finset R) :
    (∑ a ∈ Fintype.piFinset (fun _ : Fin n => S), vanishingMult P a) * #S ≤ d * #S ^ n := by
  classical
  induction n generalizing d with
  | zero =>
    have h0 : ∀ a : Fin 0 → R, vanishingMult P a = 0 := fun a => by
      have hne : MvPolynomial.eval a (mvHasseDeriv 0 P) ≠ 0 := by
        rw [eval_mvHasseDeriv]
        have heq : MvPolynomial.shift a P = P := by
          rw [MvPolynomial.shift]
          have : (fun i : Fin 0 => (X i + C (a i) : MvPolynomial (Fin 0) R)) = X :=
            funext fun i => i.elim0
          rw [this, aeval_X_left_apply]
        rw [heq]
        intro hzero
        apply hP
        ext e
        have he0 : e = 0 := Finsupp.ext fun i => i.elim0
        rw [he0, hzero]; rfl
      have hnot : ¬ VanishesToOrder P a 1 := fun hV => hne (hV 0 (by simp only [map_zero]; omega))
      have hlt : ¬ 1 ≤ vanishingMult P a :=
        mt (vanishesToOrder_iff_le_vanishingMult hP a 1).mpr hnot
      omega
    simp only [h0, sum_const_zero, zero_mul, Nat.zero_le]
  | succ n ih =>
    set k := (lastVariableEquiv R n P).natDegree
    set Pk := (lastVariableEquiv R n P).coeff k
    have hPk_ne : Pk ≠ 0 := by
      have hne : lastVariableEquiv R n P ≠ 0 := fun h =>
        hP ((lastVariableEquiv R n).injective (by rw [h, map_zero]))
      exact Polynomial.leadingCoeff_ne_zero.mpr hne
    have hPk_add : Pk.totalDegree + k ≤ P.totalDegree :=
      totalDegree_coeff_lastVariableEquiv_add_le hPk_ne
    have hPk_deg : Pk.totalDegree ≤ d - k := by omega
    have hk_le : k ≤ d := by omega
    have hslice : ∀ a' : Fin n → R,
        ∑ b ∈ S, vanishingMult P (Fin.snoc a' b) ≤ #S * vanishingMult Pk a' + k := by
      intro a'
      set r := vanishingMult Pk a'
      have hex : ∃ i₀ : Fin n →₀ ℕ, i₀.degree = r ∧
          MvPolynomial.eval a' (mvHasseDeriv i₀ Pk) ≠ 0 := by
        have hnot : ¬ VanishesToOrder Pk a' (r + 1) :=
          mt (vanishesToOrder_iff_le_vanishingMult hPk_ne a' (r + 1)).mp (by omega)
        unfold VanishesToOrder at hnot
        push Not at hnot
        obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hnot
        have hi₀_ge : r ≤ i₀.degree := by
          by_contra hlt
          have hVr : VanishesToOrder Pk a' r :=
            (vanishesToOrder_iff_le_vanishingMult hPk_ne a' r).mpr le_rfl
          exact hi₀_ne (hVr i₀ (not_le.mp hlt))
        exact ⟨i₀, by omega, hi₀_ne⟩
      obtain ⟨i₀, hi₀_deg, hi₀_ne⟩ := hex
      set Q := mvHasseDeriv (i₀.mapDomain Fin.castSucc) P
      set g := (lastVariableEquiv R n Q).map (MvPolynomial.eval a')
      have hg_coeff : g.coeff k = MvPolynomial.eval a' (mvHasseDeriv i₀ Pk) := by
        dsimp only [g]
        rw [Polynomial.coeff_map, coeff_lastVariableEquiv_mvHasseDeriv_mapDomain]
      have hg_ne : g ≠ 0 := fun h => by
        rw [h, Polynomial.coeff_zero] at hg_coeff
        exact hi₀_ne hg_coeff.symm
      have hg_deg : g.natDegree ≤ k := by
        have h1 : g.natDegree ≤ (lastVariableEquiv R n Q).natDegree := Polynomial.natDegree_map_le
        have h2 : Q.degreeOf (Fin.last n) ≤ P.degreeOf (Fin.last n) :=
          (degreeOf_mvHasseDeriv_le _ (Fin.last n) P).trans (Nat.sub_le _ _)
        exact h1.trans ((natDegree_lastVariableEquiv Q).le.trans
          (h2.trans_eq (natDegree_lastVariableEquiv P).symm))
      have hpt : ∀ b ∈ S, vanishingMult P (Fin.snoc a' b) ≤ r + g.rootMultiplicity b := by
        intro b _
        set M := vanishingMult P (Fin.snoc a' b)
        have hVP : VanishesToOrder P (Fin.snoc a' b) M :=
          (vanishesToOrder_iff_le_vanishingMult hP _ M).mpr le_rfl
        have hVQ : VanishesToOrder Q (Fin.snoc a' b) (M - r) := by
          have h1 := vanishesToOrder_mvHasseDeriv hVP (i₀.mapDomain Fin.castSucc)
          rwa [Finsupp.degree_mapDomain, hi₀_deg] at h1
        have heval_eq : (fun v : Fin (n + 1) =>
            ((Fin.snoc (fun j => Polynomial.C (a' j)) Polynomial.X :
              Fin (n + 1) → Polynomial R) v).eval b) = Fin.snoc a' b := by
          funext v
          refine Fin.lastCases ?_ (fun j => ?_) v <;>
            simp only [Fin.snoc_last, Fin.snoc_castSucc, Polynomial.eval_X, Polynomial.eval_C]
        have hhasse : ∀ j < M - r, (Polynomial.hasseDeriv j g).eval b = 0 := fun j hj => by
          dsimp only [g]
          rw [map_lastVariableEquiv_eq_aeval]
          exact eval_hasseDeriv_aeval_curve_eq_zero (heval_eq.symm ▸ hVQ) hj
        have hrm := rootMultiplicity_ge_of_forall_eval_hasseDeriv_eq_zero hg_ne hhasse
        omega
      calc ∑ b ∈ S, vanishingMult P (Fin.snoc a' b)
          ≤ ∑ b ∈ S, (r + g.rootMultiplicity b) := sum_le_sum hpt
        _ = #S * r + ∑ b ∈ S, g.rootMultiplicity b := by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
        _ ≤ #S * r + g.natDegree := Nat.add_le_add_left (sum_rootMultiplicity_le_natDegree S) _
        _ ≤ #S * r + k := Nat.add_le_add_left hg_deg _
    have hsplit :
        ∑ a ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), vanishingMult P a =
          ∑ a' ∈ Fintype.piFinset (fun _ : Fin n => S),
            ∑ b ∈ S, vanishingMult P (Fin.snoc a' b) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun a => (Fin.init a, a (Fin.last n)))
        (fun p => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        rw [Fintype.mem_piFinset] at ha
        rw [mem_product, Fintype.mem_piFinset]
        exact ⟨fun j => ha j.castSucc, ha (Fin.last n)⟩
      · intro p hp
        rw [mem_product, Fintype.mem_piFinset] at hp
        rw [Fintype.mem_piFinset]
        intro v
        refine Fin.lastCases ?_ (fun j => ?_) v
        · simpa only [Fin.snoc_last] using hp.2
        · simpa only [Fin.snoc_castSucc] using hp.1 j
      · intro a _; exact Fin.snoc_init_self a
      · intro p _; exact Prod.ext (by simp only [Fin.init_snoc]) (by simp only [Fin.snoc_last])
      · intro a _; rw [Fin.snoc_init_self]
    have hcard_pi : #(Fintype.piFinset (fun _ : Fin n => S)) = #S ^ n := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hIH := ih hPk_ne hPk_deg
    calc (∑ a ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), vanishingMult P a) * #S
        = (∑ a' ∈ Fintype.piFinset (fun _ : Fin n => S),
            ∑ b ∈ S, vanishingMult P (Fin.snoc a' b)) * #S := by rw [hsplit]
      _ ≤ (∑ a' ∈ Fintype.piFinset (fun _ : Fin n => S),
            (#S * vanishingMult Pk a' + k)) * #S :=
          Nat.mul_le_mul_right _ (sum_le_sum fun a' _ => hslice a')
      _ = ((∑ a' ∈ Fintype.piFinset (fun _ : Fin n => S), vanishingMult Pk a') * #S) * #S +
            k * #S ^ (n + 1) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hcard_pi, pow_succ]
          ring
      _ ≤ ((d - k) * #S ^ n) * #S + k * #S ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hIH) _
      _ = d * #S ^ (n + 1) := by
          rw [mul_assoc, ← pow_succ, ← add_mul, Nat.sub_add_cancel hk_le]

/-- **Multiplicity Schwartz–Zippel Lemma (counting form)**: at most `d * #S ^ n / (m * #S)` grid
points in `S ^ n` can have vanishing multiplicity at least `m`. -/
theorem card_filter_vanishesToOrder_piFinset_mul_le {R : Type*} [CommRing R] [IsDomain R]
    {n d m : ℕ} {P : MvPolynomial (Fin n) R}
    [DecidablePred fun a : Fin n → R => VanishesToOrder P a m]
    (hP : P ≠ 0) (hd : P.totalDegree ≤ d) (S : Finset R) :
    #{a ∈ Fintype.piFinset (fun _ : Fin n => S) | VanishesToOrder P a m} * m * #S ≤
      d * #S ^ n := by
  have h1 : #{a ∈ Fintype.piFinset (fun _ : Fin n => S) | VanishesToOrder P a m} * m ≤
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n => S), vanishingMult P a := by
    calc #{a ∈ Fintype.piFinset (fun _ : Fin n => S) | VanishesToOrder P a m} * m
        = ∑ _a ∈ (Fintype.piFinset (fun _ : Fin n => S)).filter (fun a => VanishesToOrder P a m),
            m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ (Fintype.piFinset (fun _ : Fin n => S)).filter (fun a => VanishesToOrder P a m),
            vanishingMult P a :=
          sum_le_sum fun a ha =>
            (vanishesToOrder_iff_le_vanishingMult hP a m).mp (mem_filter.mp ha).2
      _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin n => S), vanishingMult P a :=
          sum_le_sum_of_subset (filter_subset _ _)
  exact (Nat.mul_le_mul_right _ h1).trans (sum_vanishingMult_piFinset_mul_le hP hd S)

/-! ### Part 2: Unified Parametric Multiplicity Kakeya Lower Bounds -/

private noncomputable def monomialsOfDegreeLe : (n d : ℕ) → Finset (Fin n →₀ ℕ)
  | 0, _ => {0}
  | n + 1, d =>
      (range (d + 1)).biUnion fun k =>
        (monomialsOfDegreeLe n (d - k)).image fun e =>
          e.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k

private theorem mem_monomialsOfDegreeLe {n d : ℕ} {e : Fin n →₀ ℕ} :
    e ∈ monomialsOfDegreeLe n d ↔ e.degree ≤ d := by
  induction n generalizing d with
  | zero =>
    have he0 : e = 0 := Finsupp.ext fun i => i.elim0
    rw [he0, monomialsOfDegreeLe, mem_singleton, map_zero]
    exact ⟨fun _ => Nat.zero_le d, fun _ => rfl⟩
  | succ n ih =>
    simp only [monomialsOfDegreeLe, mem_biUnion, mem_range, mem_image, ih]
    constructor
    · rintro ⟨k, hk, e', he', rfl⟩
      rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
      omega
    · intro hle
      set k := e (Fin.last n)
      set e' := e.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
      have heq : e'.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k = e := by
        ext v
        refine Fin.lastCases ?_ (fun j => ?_) v
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same, k]
          have h0 : e'.mapDomain Fin.castSucc (Fin.last n) = 0 :=
            Finsupp.mapDomain_of_notMem_range e' (Fin.last n) (by
              rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
          rw [h0, zero_add]
        · simp only [Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero, e',
            Finsupp.comapDomain_apply]
      have hdeg : e'.degree + k = e.degree := by
        have h := congrArg Finsupp.degree heq
        rwa [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single] at h
      exact ⟨k, by omega, e', by omega, heq⟩

private theorem sum_range_choose_add (d n : ℕ) :
    ∑ j ∈ range (d + 1), Nat.choose (j + n) n = Nat.choose (d + (n + 1)) (n + 1) := by
  induction d with
  | zero => simp only [zero_add, range_one, sum_singleton, Nat.choose_self]
  | succ d ih =>
    rw [sum_range_succ, ih, show d + 1 + (n + 1) = (d + (n + 1)) + 1 by omega,
      Nat.choose_succ_succ, show d + 1 + n = d + (n + 1) by omega, add_comm]

private theorem card_monomialsOfDegreeLe (n d : ℕ) :
    #(monomialsOfDegreeLe n d) = Nat.choose (d + n) n := by
  induction n generalizing d with
  | zero => simp only [monomialsOfDegreeLe, card_singleton, add_zero, Nat.choose_zero_right]
  | succ n ih =>
    simp only [monomialsOfDegreeLe]
    rw [card_biUnion]
    · have himg : ∀ k ∈ range (d + 1),
          #((monomialsOfDegreeLe n (d - k)).image fun e =>
            e.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) =
          Nat.choose ((d - k) + n) n := fun k _ => by
        rw [card_image_of_injective, ih]
        intro e₁ e₂ h
        ext j
        have hj := congrArg (fun f : Fin (n + 1) →₀ ℕ => f j.castSucc) h
        simpa only [Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero] using hj
      rw [sum_congr rfl himg]
      have href := Finset.sum_range_reflect (fun k => Nat.choose (k + n) n) (d + 1)
      have hcongr : ∑ k ∈ range (d + 1), Nat.choose (d - k + n) n =
          ∑ k ∈ range (d + 1), Nat.choose (d + 1 - 1 - k + n) n :=
        sum_congr rfl fun k _ => by simp only [Nat.add_sub_cancel]
      rw [hcongr, href, sum_range_choose_add]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ => hne ?_
      obtain ⟨e₁, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨e₂, _, heq⟩ := mem_image.mp he₂
      have hlast := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) heq
      have h0₁ : e₁.mapDomain Fin.castSucc (Fin.last n) = 0 :=
        Finsupp.mapDomain_of_notMem_range e₁ (Fin.last n) (by
          rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
      have h0₂ : e₂.mapDomain Fin.castSucc (Fin.last n) = 0 :=
        Finsupp.mapDomain_of_notMem_range e₂ (Fin.last n) (by
          rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
      simpa only [Finsupp.add_apply, h0₁, h0₂, Finsupp.single_eq_same, zero_add] using hlast.symm

private noncomputable def mvHasseDerivLinearMap {σ F : Type*} [CommSemiring F]
    (i : σ →₀ ℕ) : MvPolynomial σ F →ₗ[F] MvPolynomial σ F where
  toFun := mvHasseDeriv i
  map_add' := mvHasseDeriv_add i
  map_smul' c P := mvHasseDeriv_smul i c P

private theorem exists_ne_zero_vanishesToOrder {F : Type*} [Field F] {n m d : ℕ}
    {B : Finset (Fin n → F)} (hm : 1 ≤ m)
    (hcard : #B * Nat.choose (m + n - 1) n < Nat.choose (d + n) n) :
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ a ∈ B, VanishesToOrder P a m := by
  classical
  set T : Finset (Fin n →₀ ℕ) := monomialsOfDegreeLe n d
  set I : Finset (Fin n →₀ ℕ) := monomialsOfDegreeLe n (m - 1)
  let ι : (T → F) →ₗ[F] MvPolynomial (Fin n) F :=
    Fintype.linearCombination F fun e : T => monomial e.val (1 : F)
  let E : MvPolynomial (Fin n) F →ₗ[F] ((B ×ˢ I) → F) :=
    LinearMap.pi fun p : B ×ˢ I =>
      (aeval p.val.1 : MvPolynomial (Fin n) F →ₐ[F] F).toLinearMap.comp
        (mvHasseDerivLinearMap p.val.2)
  have hι (c : T → F) : ι c = ∑ e : T, monomial e.val (c e) := by
    simp only [ι, Fintype.linearCombination_apply, smul_monomial, smul_eq_mul, mul_one]
  have hcoeff (c : T → F) (e : T) : (ι c).coeff e.val = c e := by
    rw [hι, coeff_sum, Fintype.sum_eq_single e]
    · simp only [coeff_monomial, ite_true]
    · intro e' he'
      rw [coeff_monomial, ite_eq_right fun h => he' (Subtype.ext h)]
  have hrank : Module.finrank F ((B ×ˢ I) → F) < Module.finrank F (T → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, card_product, card_monomialsOfDegreeLe,
      card_monomialsOfDegreeLe, show m - 1 + n = m + n - 1 by omega]
    exact hcard
  have hker : LinearMap.ker (E.comp ι) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hrank
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨ι c, fun h0 => hc0 (funext fun e => ?_), ?_, fun a ha i hi => ?_⟩
  · rw [← hcoeff c e, h0]; rfl
  · refine Finset.sup_le fun e he => ?_
    have heT : e ∈ T := by
      by_contra heT
      refine MvPolynomial.mem_support_iff.mp he ?_
      rw [hι, coeff_sum]
      exact sum_eq_zero fun e' _ => by
        rw [coeff_monomial, ite_eq_right fun h : e'.val = e => heT (h ▸ e'.property)]
    exact mem_monomialsOfDegreeLe.mp heT
  · have hiI : i ∈ I := mem_monomialsOfDegreeLe.mpr (by omega)
    have hmem : (a, i) ∈ B ×ˢ I := mem_product.mpr ⟨ha, hiI⟩
    have h0 := congrFun (LinearMap.mem_ker.mp hc) ⟨(a, i), hmem⟩
    simpa only [LinearMap.comp_apply, E, LinearMap.pi_apply, AlgHom.toLinearMap_apply,
      aeval_eq_eval, mvHasseDerivLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] using h0

private theorem polynomial_coeff_mul_add_of_natDegree_le {R : Type*} [CommSemiring R]
    {p q : Polynomial R} {A B : ℕ} (hp : p.natDegree ≤ A) (hq : q.natDegree ≤ B) :
    (p * q).coeff (A + B) = p.coeff A * q.coeff B := by
  rw [Polynomial.coeff_mul, sum_eq_single (A, B)]
  · rintro ⟨x, y⟩ hxy hne
    have hsum : x + y = A + B := Finset.mem_antidiagonal.mp hxy
    by_cases hx : A < x
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hx), zero_mul]
    · have hy : B < y := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hy), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : A + B = A + B)) hnot

private theorem coeff_affineLine_monomial_top {σ R : Type*} [CommSemiring R]
    (u v : σ → R) (e : σ →₀ ℕ) (c : R) :
    (affineLineHom u v (monomial e c)).coeff e.degree = MvPolynomial.eval v (monomial e c) := by
  classical
  induction e using Finsupp.induction with
  | zero =>
    rw [monomial_zero', map_zero, affineLineHom, aeval_C, Polynomial.algebraMap_eq,
      Polynomial.coeff_C_zero, eval_C]
  | single_add a b d ha _ ih =>
    have hmon : monomial (Finsupp.single a b + d) c =
        (X a : MvPolynomial σ R) ^ b * monomial d c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, map_mul, map_add, Finsupp.degree_single]
    have hdeg1 : (affineLineHom u v ((X a : MvPolynomial σ R) ^ b)).natDegree ≤ b := by
      have ht : ((X a : MvPolynomial σ R) ^ b).totalDegree ≤ b := by
        rw [X_pow_eq_monomial]
        exact (totalDegree_monomial_le (Finsupp.single a b) (1 : R)).trans_eq
          (Finsupp.degree_single a b)
      exact (natDegree_restrictAffineLine_le _ u v).trans ht
    have hdeg2 : (affineLineHom u v (monomial d c)).natDegree ≤ d.degree :=
      (natDegree_restrictAffineLine_le _ u v).trans (totalDegree_monomial_le d c)
    rw [polynomial_coeff_mul_add_of_natDegree_le hdeg1 hdeg2, ih]
    congr 1
    rw [map_pow, map_pow, eval_X]
    have hlin : ∀ k : ℕ, ((Polynomial.C (u a) + Polynomial.C (v a) * Polynomial.X) ^ k).coeff k =
        v a ^ k := fun k => by
      have hd2 : (Polynomial.C (u a) + Polynomial.C (v a) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp only [Polynomial.natDegree_C, Nat.zero_le]) ?_)
        exact Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
      induction k with
      | zero => simp only [pow_zero, Polynomial.coeff_one, ite_true]
      | succ k ihk =>
        have hd1 : ((Polynomial.C (u a) + Polynomial.C (v a) * Polynomial.X) ^ k).natDegree ≤ k :=
          Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left k hd2).trans_eq (mul_one k))
        rw [pow_succ, polynomial_coeff_mul_add_of_natDegree_le hd1 hd2, ihk, Polynomial.coeff_add,
          Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, pow_succ]
    simpa only [affineLineHom, aeval_X] using hlin b

private theorem coeff_restrictAffineLine_top {σ R : Type*} [CommSemiring R]
    {Q : MvPolynomial σ R} {k : ℕ} (hQ : Q.totalDegree ≤ k) (u v : σ → R) :
    (Q.restrictAffineLine u v).coeff k = MvPolynomial.eval v (homogeneousComponent k Q) := by
  classical
  rw [Q.as_sum, restrictAffineLine, map_sum, Polynomial.finsetSum_coeff, map_sum, map_sum]
  refine sum_congr rfl fun e he => ?_
  have hle : e.degree ≤ k := (MvPolynomial.le_totalDegree he).trans hQ
  by_cases hlt : e.degree < k
  · have hdeg : (affineLineHom u v (monomial e (Q.coeff e))).natDegree < k :=
      ((natDegree_restrictAffineLine_le _ u v).trans (totalDegree_monomial_le e _)).trans_lt hlt
    have hhc : homogeneousComponent k (monomial e (Q.coeff e)) = 0 := by
      ext m
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hm : m.degree = k
      · rw [ite_eq_left hm, ite_eq_right (fun h => by rw [h] at hlt; omega)]; rfl
      · rw [ite_eq_right hm]; rfl
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, hhc, map_zero]
  · have heq : e.degree = k := by omega
    rw [← heq, coeff_affineLine_monomial_top,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        (isHomogeneous_monomial _ rfl))]
    simp only [ite_true]

private theorem mvHasseDeriv_homogeneousComponent {σ R : Type*} [CommSemiring R]
    (i : σ →₀ ℕ) (P : MvPolynomial σ R) {d : ℕ} (hi : i.degree ≤ d) :
    mvHasseDeriv i (homogeneousComponent d P) =
      homogeneousComponent (d - i.degree) (mvHasseDeriv i P) := by
  ext e
  rw [coeff_mvHasseDeriv, coeff_homogeneousComponent, coeff_homogeneousComponent,
    coeff_mvHasseDeriv]
  have hiff : (e + i).degree = d ↔ e.degree = d - i.degree := by
    rw [map_add]; omega
  by_cases h : e.degree = d - i.degree
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), smul_zero]

/-- A finite-field **Kakeya set**: contains an affine line in every nonzero direction. -/
@[expose] def IsKakeyaSet {F : Type*} [Semiring F] {n : ℕ} (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ u : Fin n → F, ∀ t : F, u + t • v ∈ K

/-- **Unified Parametric Multiplicity Kakeya Bound** (Dvir 2009; DKSS 2013; KLSS 2011):
for any Kakeya set `K ⊆ F^n` (`1 ≤ n`) over a finite field `F` of cardinality `q` and parameters
`1 ≤ r`, `1 ≤ m`, `d < r * q`, `(q - 1) * (r - 1) + d < q * m`,
`Nat.choose (d + n) n ≤ #K * Nat.choose (m + n - 1) n`. -/
theorem card_kakeya_mul_choose_ge_choose {F : Type*} [Field F] [Fintype F]
    {n r m d : ℕ} {K : Finset (Fin n → F)} (hn : 1 ≤ n) (hK : IsKakeyaSet K)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hd_lt : d < r * Fintype.card F)
    (hline : (Fintype.card F - 1) * (r - 1) + d < Fintype.card F * m) :
    Nat.choose (d + n) n ≤ #K * Nat.choose (m + n - 1) n := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_vanishesToOrder hm hlt
  set d' := P.totalDegree
  set H := homogeneousComponent d' P
  have hd'_le : d' ≤ d := hP_deg
  have hH_ne : H ≠ 0 := by
    have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
    obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup _ hsupp (fun e : Fin n →₀ ℕ => e.degree)
    intro h0
    have hc : H.coeff e = 0 := by rw [h0]; rfl
    have hmax' : e.degree = d' := hmax.symm
    rw [coeff_homogeneousComponent, ite_eq_left hmax'] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  have hH_deg : H.totalDegree ≤ d' := by
    refine Finset.sup_le fun e he => ?_
    have hc : H.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [coeff_homogeneousComponent] at hc
    by_cases h : e.degree = d'
    · exact h.le
    · rw [ite_eq_right h] at hc; exact absurd rfl hc
  have hvan_nz : ∀ v : Fin n → F, v ≠ 0 → VanishesToOrder H v r := by
    intro v hv i hi
    by_cases hid : d' < i.degree
    · have hzero : mvHasseDeriv i H = 0 := by
        ext e
        rw [coeff_mvHasseDeriv]
        have hdeg : d' < (e + i).degree := by rw [map_add]; omega
        have h0 : H.coeff (e + i) = 0 := by
          by_contra hne
          exact not_le_of_gt hdeg ((MvPolynomial.le_totalDegree
            (MvPolynomial.mem_support_iff.mpr hne)).trans hH_deg)
        rw [h0, smul_zero]; rfl
      rw [hzero, map_zero]
    · push Not at hid
      obtain ⟨u, hu⟩ := hK v hv
      set Q := mvHasseDeriv i P
      have hQ_deg : Q.totalDegree ≤ d' - i.degree := totalDegree_mvHasseDeriv_le i P
      set g := Q.restrictAffineLine u v
      have hg_zero : g = 0 := by
        by_contra hg_ne
        have hrm : ∀ t : F, m - i.degree ≤ g.rootMultiplicity t := fun t => by
          have hVQ : VanishesToOrder Q (u + t • v) (m - i.degree) :=
            vanishesToOrder_mvHasseDeriv (hP_van (u + t • v) (hu t)) i
          have heval_eq : (fun j : Fin n =>
              (Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X).eval t) = u + t • v := by
            funext j
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v j) t]
          refine rootMultiplicity_ge_of_forall_eval_hasseDeriv_eq_zero hg_ne fun j hj => ?_
          exact eval_hasseDeriv_aeval_curve_eq_zero (heval_eq.symm ▸ hVQ) hj
        have hsum : Fintype.card F * (m - i.degree) ≤ g.natDegree := by
          calc Fintype.card F * (m - i.degree)
              = ∑ _t : F, (m - i.degree) := by rw [sum_const, card_univ, smul_eq_mul]
            _ ≤ ∑ t : F, g.rootMultiplicity t := sum_le_sum fun t _ => hrm t
            _ ≤ g.natDegree := sum_rootMultiplicity_le_natDegree univ
        have hg_deg : g.natDegree ≤ d' - i.degree :=
          (natDegree_restrictAffineLine_le Q u v).trans hQ_deg
        have hq : 1 ≤ Fintype.card F := Fintype.card_pos
        have hi_le_r : i.degree ≤ r - 1 := by omega
        have hi_le_d : i.degree ≤ d := hid.trans hd'_le
        have hmul_le : (Fintype.card F - 1) * i.degree ≤ (Fintype.card F - 1) * (r - 1) :=
          Nat.mul_le_mul_left _ hi_le_r
        have him : i.degree < m := by
          have h1 : Fintype.card F * i.degree = (Fintype.card F - 1) * i.degree + i.degree := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq)]
          have h2 : Fintype.card F * i.degree < Fintype.card F * m := by omega
          exact Nat.lt_of_mul_lt_mul_left h2
        have hsub : Fintype.card F * (m - i.degree) =
            Fintype.card F * m - Fintype.card F * i.degree := Nat.mul_sub_left_distrib _ _ _
        have h1 : Fintype.card F * i.degree = (Fintype.card F - 1) * i.degree + i.degree := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq)]
        omega
      have hcoeff := coeff_restrictAffineLine_top hQ_deg u v
      change g.coeff (d' - i.degree) = _ at hcoeff
      rw [hg_zero, Polynomial.coeff_zero, ← mvHasseDeriv_homogeneousComponent i P hid] at hcoeff
      exact hcoeff.symm
  by_cases hdr : d' < r
  · set v₀ : Fin n → F := fun _ => 1
    have hv₀ : v₀ ≠ 0 := fun h =>
      one_ne_zero (congrFun h ⟨0, hn⟩)
    have hV := hvan_nz v₀ hv₀
    have hsh0 : MvPolynomial.shift v₀ H = 0 := by
      ext e
      by_cases he : e.degree ≤ d'
      · have h0 := hV e (lt_of_le_of_lt he hdr)
        rw [eval_mvHasseDeriv] at h0
        exact h0
      · push Not at he
        have hsh_deg : (MvPolynomial.shift v₀ H).totalDegree ≤ d' :=
          (totalDegree_shift_le v₀ H).trans hH_deg
        by_contra hne
        exact not_le_of_gt he ((MvPolynomial.le_totalDegree
          (MvPolynomial.mem_support_iff.mpr hne)).trans hsh_deg)
    exact hH_ne (MvPolynomial.shift_injective (R := F) (A := F) Function.injective_id v₀
      (by rw [hsh0, map_zero]))
  · push Not at hdr
    have hvan_all : ∀ v : Fin n → F, VanishesToOrder H v r := by
      intro v
      by_cases hv : v = 0
      · subst hv
        intro i hi
        rw [eval_zero, constantCoeff_eq, coeff_mvHasseDeriv, zero_add, coeff_homogeneousComponent]
        have hne : i.degree ≠ d' := by omega
        rw [ite_eq_right hne, smul_zero]
      · exact hvan_nz v hv
    have hsz := card_filter_vanishesToOrder_piFinset_mul_le (m := r) hH_ne (hH_deg.trans hd'_le)
      (univ : Finset F)
    have hfilt : (Fintype.piFinset (fun _ : Fin n => (univ : Finset F))).filter
        (fun a => VanishesToOrder H a r) = univ := by
      ext a
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and, hvan_all a]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, card_univ] at hsz
    have hq_pos : 0 < Fintype.card F ^ n := pow_pos Fintype.card_pos n
    have h1 : Fintype.card F ^ n * (r * Fintype.card F) ≤ Fintype.card F ^ n * d := by
      simpa only [mul_assoc, mul_comm (Fintype.card F ^ n)] using hsz
    have h2 : r * Fintype.card F ≤ d := Nat.le_of_mul_le_mul_left h1 hq_pos
    omega

/-- **Dvir (2009) Kakeya Lower Bound**: every Kakeya set `K ⊆ F^n` (`1 ≤ n`) satisfies
`Nat.choose (Fintype.card F + n - 1) n ≤ #K`. -/
theorem dvir_kakeya_card_ge {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {K : Finset (Fin n → F)} (hn : 1 ≤ n) (hK : IsKakeyaSet K) :
    Nat.choose (Fintype.card F + n - 1) n ≤ #K := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h := card_kakeya_mul_choose_ge_choose (r := 1) (m := 1) (d := Fintype.card F - 1)
    hn hK le_rfl le_rfl (by omega) (by omega)
  have h1 : Fintype.card F - 1 + n = Fintype.card F + n - 1 := by omega
  have h2 : Nat.choose (1 + n - 1) n = 1 := by
    rw [show 1 + n - 1 = n by omega, Nat.choose_self]
  rwa [h1, h2, mul_one] at h

/-- **KLSS (2011) / DKSS (2013) Sharp Asymptotic Multiplicity Kakeya Bound**: every Kakeya set
`K ⊆ F^n` (`1 ≤ n`) satisfies `q ^ (2 * n) ≤ #K * (2 * q - 1) ^ n`. -/
theorem klss_kakeya_card_mul_pow_ge {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {K : Finset (Fin n → F)} (hn : 1 ≤ n) (hK : IsKakeyaSet K) :
    Fintype.card F ^ (2 * n) ≤ #K * (2 * Fintype.card F - 1) ^ n := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hstep : ∀ s : ℕ, 1 ≤ s →
      ((q ^ 2 : ℝ) ^ n) ≤ (#K : ℝ) * ((2 * q - 1 : ℝ) + (n : ℝ) / (s : ℝ)) ^ n := by
    intro s hs
    have hr : 1 ≤ q * s := Nat.mul_pos (by omega) hs
    have hm : 1 ≤ (2 * q - 1) * s := Nat.mul_pos (by omega) hs
    have hd_lt : q ^ 2 * s - 1 < (q * s) * q := by
      have : 1 ≤ q ^ 2 * s := Nat.mul_pos (pow_pos (by omega) 2) hs
      have : (q * s) * q = q ^ 2 * s := by ring
      omega
    have hline : (q - 1) * (q * s - 1) + (q ^ 2 * s - 1) < q * ((2 * q - 1) * s) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q * s by omega,
        show 1 ≤ q ^ 2 * s by exact Nat.mul_pos (pow_pos (by omega) 2) hs,
        show 1 ≤ 2 * q by omega]
      nlinarith
    have hkak := card_kakeya_mul_choose_ge_choose (r := q * s) (m := (2 * q - 1) * s)
      (d := q ^ 2 * s - 1) hn hK hr hm hd_lt hline
    have hmul := Nat.mul_le_mul_right (Nat.factorial n) hkak
    have hlhs : (q ^ 2 * s) ^ n ≤ Nat.choose (q ^ 2 * s - 1 + n) n * Nat.factorial n := by
      rw [mul_comm (Nat.choose _ n), ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
      calc (q ^ 2 * s) ^ n
          = ∏ _i ∈ range n, (q ^ 2 * s) := by rw [prod_const, card_range]
        _ ≤ ∏ i ∈ range n, (q ^ 2 * s - 1 + n - i) :=
          Finset.prod_le_prod fun i hi => by
            have := mem_range.mp hi
            have : 1 ≤ q ^ 2 * s := Nat.mul_pos (pow_pos (by omega) 2) hs
            omega
    have hrhs : Nat.choose ((2 * q - 1) * s + n - 1) n * Nat.factorial n ≤
        ((2 * q - 1) * s + n) ^ n := by
      rw [mul_comm (Nat.choose _ n), ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
      calc ∏ i ∈ range n, ((2 * q - 1) * s + n - 1 - i)
          ≤ ∏ _i ∈ range n, ((2 * q - 1) * s + n) :=
            Finset.prod_le_prod fun i _ => by omega
        _ = ((2 * q - 1) * s + n) ^ n := by rw [prod_const, card_range]
    have hnat : (q ^ 2 * s) ^ n ≤ #K * ((2 * q - 1) * s + n) ^ n := by
      calc (q ^ 2 * s) ^ n
          ≤ Nat.choose (q ^ 2 * s - 1 + n) n * Nat.factorial n := hlhs
        _ ≤ #K * (Nat.choose ((2 * q - 1) * s + n - 1) n * Nat.factorial n) := by
            simpa only [mul_assoc] using hmul
        _ ≤ #K * ((2 * q - 1) * s + n) ^ n := Nat.mul_le_mul_left _ hrhs
    have hreal : (((q ^ 2 : ℝ) * (s : ℝ)) ^ n) ≤
        (#K : ℝ) * (((2 * q - 1 : ℝ) * (s : ℝ) + (n : ℝ)) ^ n) := by
      have hcast : ((2 * q - 1 : ℕ) : ℝ) = (2 * (q : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, hcast] using this
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hsn_pos : (0 : ℝ) < (s : ℝ) ^ n := pow_pos hs_pos n
    rw [mul_pow] at hreal
    have hdiv : ((2 * (q : ℝ) - 1) * (s : ℝ) + (n : ℝ)) ^ n =
        ((2 * (q : ℝ) - 1) + (n : ℝ) / (s : ℝ)) ^ n * (s : ℝ) ^ n := by
      rw [← mul_pow, add_mul, div_mul_cancel₀ _ hs_pos.ne']
    rw [hdiv, ← mul_assoc] at hreal
    exact le_of_mul_le_mul_right hreal hsn_pos
  have htend : Filter.Tendsto
      (fun s : ℕ => (#K : ℝ) * ((2 * (q : ℝ) - 1) + (n : ℝ) / (s : ℝ)) ^ n)
      Filter.atTop (nhds ((#K : ℝ) * (2 * (q : ℝ) - 1) ^ n)) := by
    have h0 : Filter.Tendsto (fun s : ℕ => (n : ℝ) / (s : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)
    simpa only [add_zero] using ((tendsto_const_nhds.add h0).pow n).const_mul (#K : ℝ)
  have hle_real : (q ^ 2 : ℝ) ^ n ≤ (#K : ℝ) * (2 * (q : ℝ) - 1) ^ n :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun s hs => hstep s hs⟩)
  have hcast : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← pow_mul, ← hcast] at hle_real
  exact_mod_cast hle_real

/-- **DKSS (2013) Multiplicity Kakeya Bound**: every Kakeya set `K ⊆ F^n` (`1 ≤ n`) satisfies
`Fintype.card F ^ n ≤ #K * 2 ^ n` (equivalently `#K ≥ (q / 2) ^ n`). -/
theorem dkss_kakeya_card_mul_two_pow_ge {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {K : Finset (Fin n → F)} (hn : 1 ≤ n) (hK : IsKakeyaSet K) :
    Fintype.card F ^ n ≤ #K * 2 ^ n := by
  have hklss := klss_kakeya_card_mul_pow_ge hn hK
  have hle : (2 * Fintype.card F - 1) ^ n ≤ (2 * Fintype.card F) ^ n :=
    Nat.pow_le_pow_left (Nat.sub_le _ 1) n
  have h1 : Fintype.card F ^ n * Fintype.card F ^ n ≤ (#K * 2 ^ n) * Fintype.card F ^ n := by
    calc Fintype.card F ^ n * Fintype.card F ^ n
        = Fintype.card F ^ (2 * n) := by rw [two_mul, pow_add]
      _ ≤ #K * (2 * Fintype.card F - 1) ^ n := hklss
      _ ≤ #K * (2 * Fintype.card F) ^ n := Nat.mul_le_mul_left _ hle
      _ = (#K * 2 ^ n) * Fintype.card F ^ n := by rw [mul_pow, mul_assoc]
  exact Nat.le_of_mul_le_mul_right h1 (pow_pos Fintype.card_pos n)

/-! ### Part 3: DKSS Lagrange Curve-Tube Incidence & Somewhere-Source Curve Merger -/

/-- Parameter record for DKSS degree-`(Λ - 1)` Lagrange curve incidence in `F ^ n`. -/
structure CurveTubeParams (F : Type*) (n Λ : ℕ) where
  /-- Distinct interpolation nodes in `F`. -/
  nodes : Fin Λ ↪ F
  /-- Vanishing multiplicity `m` enforced on the target set `B`. -/
  mult : ℕ
  /-- Dropped vanishing order `r ≤ m` defining the exceptional set `Z`. -/
  dropOrder : ℕ
  /-- Total degree bound `d` of the interpolating polynomial. -/
  polyDeg : ℕ

/-- Coordinatewise degree-`(Λ - 1)` Lagrange interpolating polynomial for `x : Fin Λ → Fin n → F`.
-/
@[expose] noncomputable def lagrangeCurvePoly {F : Type*} [Field F] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (x : Fin Λ → (Fin n → F)) (v : Fin n) : Polynomial F :=
  Lagrange.interpolate Finset.univ nodes (fun j => x j v)

/-- Degree-`(Λ - 1)` Lagrange interpolating curve `γ_x(t) ∈ F ^ n` with `γ_x(nodes j) = x j`. -/
@[expose] noncomputable def lagrangeCurve {F : Type*} [Field F] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (x : Fin Λ → (Fin n → F)) (t : F) : Fin n → F :=
  fun v => (lagrangeCurvePoly nodes x v).eval t

/-- Pure-math heavy-tube incidence bound for degree-`(Λ - 1)` Lagrange curves hitting a target
set `B ⊆ F ^ n`. -/
@[expose] def CurveTubeIncidenceBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ) : Prop :=
  ∀ B : Finset (Fin n → F),
    #B * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n →
    ∃ Z : Finset (Fin n → F),
      #Z * P.dropOrder * Fintype.card F ≤ P.polyDeg * Fintype.card F ^ n ∧
      ∀ (x : Fin Λ → (Fin n → F)) (i₀ : Fin Λ), x i₀ ∉ Z →
        #{t : F | lagrangeCurve P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1) ≤
          P.polyDeg * (Λ - 1)

/-- **Unconditional Discharge of Curve-Tube Incidence** [DvirKoppartySarafSudan2013]: holds
whenever `1 ≤ P.dropOrder ≤ P.mult`. -/
theorem curveTubeIncidenceBound_of_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ)
    (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult) :
    CurveTubeIncidenceBound P := by
  classical
  intro B hB
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_van⟩ := exists_ne_zero_vanishesToOrder (hr.trans hrm) hB
  set Z : Finset (Fin n → F) := univ.filter fun y => VanishesToOrder Q y P.dropOrder
  refine ⟨Z, ?_, fun x i₀ hx => ?_⟩
  · have hsz := card_filter_vanishesToOrder_piFinset_mul_le (m := P.dropOrder) hQ_ne hQ_deg
      (univ : Finset F)
    have hpi : Fintype.piFinset (fun _ : Fin n => (univ : Finset F)) = univ := by
      ext y; simp only [Fintype.mem_piFinset, mem_univ, implies_true]
    simpa only [Z, hpi, card_univ] using hsz
  · have hnot : ¬ VanishesToOrder Q (x i₀) P.dropOrder := fun h =>
      hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold VanishesToOrder at hnot
    push Not at hnot
    obtain ⟨idx, hidx_lt, hidx_ne⟩ := hnot
    set R := mvHasseDeriv idx Q
    set g : Polynomial F := MvPolynomial.aeval (lagrangeCurvePoly P.nodes x) R
    have hnode : lagrangeCurve P.nodes x (P.nodes i₀) = x i₀ := by
      funext v
      exact Lagrange.eval_interpolate_at_node (fun j => x j v) P.nodes.injective.injOn (mem_univ i₀)
    have hg_eval : g.eval (P.nodes i₀) = MvPolynomial.eval (x i₀) R := by
      rw [eval_polynomial_aeval]
      exact congrArg (fun a => MvPolynomial.eval a R) hnode
    have hg_ne : g ≠ 0 := fun h => by
      rw [h, Polynomial.eval_zero] at hg_eval
      exact hidx_ne hg_eval.symm
    have hpoly_deg : ∀ v : Fin n, (lagrangeCurvePoly P.nodes x v).natDegree ≤ Λ - 1 := fun v => by
      have h1 := Lagrange.degree_interpolate_le (fun j => x j v) (s := (univ : Finset (Fin Λ)))
        P.nodes.injective.injOn
      rw [card_univ, Fintype.card_fin] at h1
      exact Polynomial.natDegree_le_of_degree_le h1
    have hg_deg : g.natDegree ≤ P.polyDeg * (Λ - 1) := by
      have h1 : g.natDegree ≤ R.totalDegree * (Λ - 1) := natDegree_aeval_le_mul hpoly_deg R
      have h2 : R.totalDegree ≤ P.polyDeg :=
        ((totalDegree_mvHasseDeriv_le idx Q).trans (Nat.sub_le _ _)).trans hQ_deg
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hrm_ge : ∀ t ∈ univ.filter (fun t : F => lagrangeCurve P.nodes x t ∈ B),
        P.mult - P.dropOrder + 1 ≤ g.rootMultiplicity t := by
      intro t ht
      have htB : lagrangeCurve P.nodes x t ∈ B := (mem_filter.mp ht).2
      have hVR : VanishesToOrder R (lagrangeCurve P.nodes x t) (P.mult - idx.degree) :=
        vanishesToOrder_mvHasseDeriv (hQ_van _ htB) idx
      refine rootMultiplicity_ge_of_forall_eval_hasseDeriv_eq_zero hg_ne fun j hj => ?_
      exact eval_hasseDeriv_aeval_curve_eq_zero hVR (by omega)
    calc #{t : F | lagrangeCurve P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1)
        = ∑ _t ∈ univ.filter (fun t : F => lagrangeCurve P.nodes x t ∈ B),
            (P.mult - P.dropOrder + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ univ.filter (fun t : F => lagrangeCurve P.nodes x t ∈ B),
            g.rootMultiplicity t := sum_le_sum hrm_ge
      _ ≤ g.natDegree := sum_rootMultiplicity_le_natDegree _
      _ ≤ P.polyDeg * (Λ - 1) := hg_deg

private theorem isSource_of_heavy_le_exact {α : Type*} [Fintype α] (p : PMF α)
    {K : ℕ} (hK_pos : 1 ≤ K) (hK_le : K ≤ Fintype.card α) {δ : ℝ≥0}
    (hheavy : (p.toOuterMeasure {a | (K : ℝ)⁻¹ < (p a).toReal}).toReal ≤ δ) :
    IsSource p (Real.logb 2 K) δ := by
  classical
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have h2pow : (2 : ℝ) ^ (-(Real.logb 2 (K : ℝ))) = (K : ℝ)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hK_real_pos]
  set M : ℝ := (K : ℝ)⁻¹
  set l : α → ℝ := fun a => min (p a).toReal M
  set D : ℝ := ∑ a : α, ((p a).toReal - l a)
  set R : ℝ := ∑ a : α, (M - l a)
  have hl_le_p : ∀ a, l a ≤ (p a).toReal := fun a => min_le_left _ _
  have hl_le_M : ∀ a, l a ≤ M := fun a => min_le_right _ _
  have hl_nonneg : ∀ a, 0 ≤ l a := fun a => le_min ENNReal.toReal_nonneg (by positivity)
  have hD_nonneg : 0 ≤ D := sum_nonneg fun a _ => sub_nonneg.mpr (hl_le_p a)
  have hD_le_heavy : D ≤ (p.toOuterMeasure {a | M < (p a).toReal}).toReal := by
    rw [toOuterMeasure_apply_toReal]
    refine sum_le_sum fun a _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases ha : M < (p a).toReal
    · rw [ite_eq_left ha, show l a = M from min_eq_right ha.le]
      have hM : 0 ≤ M := by positivity
      linarith
    · rw [ite_eq_right ha, show l a = (p a).toReal from min_eq_left (not_lt.mp ha), sub_self]
  have hD_le_δ : D ≤ (δ : ℝ) := hD_le_heavy.trans hheavy
  have hDR : D ≤ R := by
    have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) * M := by
      rw [← div_eq_mul_inv, one_le_div hK_real_pos]
      exact_mod_cast hK_le
    have hsum_p : ∑ a : α, (p a).toReal = 1 := sum_toReal p
    have hsum_M : ∑ _a : α, M = (Fintype.card α : ℝ) * M := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    have hdiff : R - D = (Fintype.card α : ℝ) * M - 1 := by
      dsimp only [R, D]
      rw [sum_sub_distrib, sum_sub_distrib, hsum_M, hsum_p]
      ring
    linarith
  by_cases hD0 : D = 0
  · refine ⟨p, (le_minEntropy_iff p).mpr fun a => ?_,
      StatisticallyClose.mono (zero_le (a := δ)) (StatisticallyClose.refl p)⟩
    rw [h2pow]
    have hterm : (p a).toReal - l a = 0 :=
      (sum_eq_zero_iff_of_nonneg fun b _ => sub_nonneg.mpr (hl_le_p b)).mp hD0 a (mem_univ a)
    have heq : (p a).toReal = l a := sub_eq_zero.mp hterm
    exact heq.le.trans (hl_le_M a)
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
    have hR_pos : 0 < R := lt_of_lt_of_le hD_pos hDR
    have hratio_le : D / R ≤ 1 := (div_le_one hR_pos).mpr hDR
    have hratio_nonneg : 0 ≤ D / R := div_nonneg hD_nonneg hR_pos.le
    set qfun : α → ℝ := fun a => l a + (D / R) * (M - l a)
    have hq_nonneg : ∀ a, 0 ≤ qfun a := fun a =>
      add_nonneg (hl_nonneg a) (mul_nonneg hratio_nonneg (sub_nonneg.mpr (hl_le_M a)))
    have hq_le_M : ∀ a, qfun a ≤ M := fun a => by
      have h1 : (D / R) * (M - l a) ≤ 1 * (M - l a) :=
        mul_le_mul_of_nonneg_right hratio_le (sub_nonneg.mpr (hl_le_M a))
      dsimp only [qfun]
      linarith
    have hq_sum : ∑ a : α, qfun a = 1 := by
      have h1 : ∑ a : α, l a = 1 - D := by
        have hsp : ∑ a : α, (p a).toReal = 1 := sum_toReal p
        have hD' : D = (∑ a : α, (p a).toReal) - ∑ a : α, l a := by
          dsimp only [D]; rw [sum_sub_distrib]
        linarith
      dsimp only [qfun]
      rw [sum_add_distrib, ← mul_sum, h1, show (∑ a : α, (M - l a)) = R from rfl,
        div_mul_cancel₀ _ hR_pos.ne']
      ring
    let q : PMF α := ⟨fun a => ENNReal.ofReal (qfun a), by
      have hsum_enn : ∑ a : α, ENNReal.ofReal (qfun a) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hq_nonneg a), hq_sum, ENNReal.ofReal_one]
      rw [← hsum_enn]
      exact hasSum_fintype _⟩
    have hq_toReal : ∀ a, (q a).toReal = qfun a := fun a =>
      ENNReal.toReal_ofReal (hq_nonneg a)
    refine ⟨q, (le_minEntropy_iff q).mpr fun a => ?_, ?_⟩
    · rw [hq_toReal, h2pow]; exact hq_le_M a
    · rw [StatisticallyClose, dist_eq]
      have habs : ∀ a : α, |(p a).toReal - (q a).toReal| =
          ((p a).toReal - l a) + (D / R) * (M - l a) := fun a => by
        rw [hq_toReal]
        by_cases ha : M < (p a).toReal
        · have hlM : l a = M := min_eq_right ha.le
          have hqM : qfun a = M := by simp only [qfun, hlM, sub_self, mul_zero, add_zero]
          rw [hqM, hlM, sub_self, mul_zero, add_zero, abs_of_nonneg (by linarith)]
        · have hlp : l a = (p a).toReal := min_eq_left (not_lt.mp ha)
          have hsub : (p a).toReal - qfun a = -((D / R) * (M - l a)) := by
            dsimp only [qfun]; rw [hlp]; ring
          rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hratio_nonneg (sub_nonneg.mpr (hl_le_M a))),
            hlp, sub_self, zero_add]
      have hsum_abs : ∑ a : α, |(p a).toReal - (q a).toReal| = 2 * D := by
        rw [sum_congr rfl fun a _ => habs a, sum_add_distrib, ← mul_sum,
          show (∑ a : α, ((p a).toReal - l a)) = D from rfl,
          show (∑ a : α, (M - l a)) = R from rfl, div_mul_cancel₀ _ hR_pos.ne']
        ring
      rw [hsum_abs]
      linarith

/-- Output distribution of the DKSS Lagrange curve merger on a joint block source `μ` (sampling
`x ~ μ` and a uniform curve parameter `t : F`, then outputting `lagrangeCurve nodes x t` with `t`
marginalized out). -/
@[expose] noncomputable def curveMergerDist {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (μ : PMF (Fin Λ → (Fin n → F))) : PMF (Fin n → F) :=
  μ.bind fun x => (PMF.uniformOfFintype F).map fun t => lagrangeCurve nodes x t

/-- Error bound of the DKSS Lagrange curve merger at block min-entropy `k` (for parameters
satisfying `1 ≤ P.dropOrder ≤ P.mult`). -/
@[expose] noncomputable def curveMergerError {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (k : ℝ) : ℝ≥0 :=
  ⟨((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
      ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ), by positivity⟩

/-- **DKSS Somewhere-Source Curve Merger** [DvirKoppartySarafSudan2013]: if
`1 ≤ P.dropOrder ≤ P.mult` and the `i₀`-th marginal of `μ` has min-entropy `≥ k`
(i.e. `μ` is a somewhere-`k`-source at coordinate `i₀`), then `curveMergerDist P.nodes μ` is a
`(Real.logb 2 K_out, curveMergerError P k)`-source (exact min-entropy via mass redistribution). -/
theorem isSource_curveMerger
    {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    IsSource (curveMergerDist P.nodes μ) (Real.logb 2 K_out) (curveMergerError P k) := by
  classical
  set out := curveMergerDist P.nodes μ
  set B : Finset (Fin n → F) := univ.filter fun y => (K_out : ℝ)⁻¹ < (out y).toReal
  have hK_real_pos : (0 : ℝ) < (K_out : ℝ) := by exact_mod_cast hK_pos
  have hB_lt : #B < K_out := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · rw [hBe, card_empty]; omega
    · have hlt : (#B : ℝ) * (K_out : ℝ)⁻¹ < 1 := by
        calc (#B : ℝ) * (K_out : ℝ)⁻¹
            = ∑ _y ∈ B, (K_out : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
          _ < ∑ y ∈ B, (out y).toReal :=
              Finset.sum_lt_sum_of_nonempty hBne fun y hy => (mem_filter.mp hy).2
          _ ≤ ∑ y : Fin n → F, (out y).toReal :=
              sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          _ = 1 := sum_toReal out
      have hlt' : (#B : ℝ) < (K_out : ℝ) := by
        rwa [← div_eq_mul_inv, div_lt_one hK_real_pos] at hlt
      exact_mod_cast hlt'
  have hB_card : #B * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n :=
    (Nat.mul_le_mul_right _ hB_lt.le).trans_lt hK
  obtain ⟨Z, hZ_card, hZ_good⟩ := curveTubeIncidenceBound_of_le P hr hrm B hB_card
  have hcard_fn : K_out ≤ Fintype.card (Fin n → F) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hK_le
  refine isSource_of_heavy_le_exact out hK_pos hcard_fn ?_
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hheavy_eq : (out.toOuterMeasure {y | (K_out : ℝ)⁻¹ < (out y).toReal}).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F) := by
    rw [toOuterMeasure_apply_toReal]
    have hsumB :
        (∑ y : Fin n → F, if y ∈ {y | (K_out : ℝ)⁻¹ < (out y).toReal} then (out y).toReal else 0) =
        ∑ y ∈ B, (out y).toReal := by
      simp only [Set.mem_ofPred_eq]
      exact (sum_filter _ _).symm
    rw [hsumB]
    have hout_y : ∀ y : Fin n → F, (out y).toReal =
        ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
          ((#{t : F | lagrangeCurve P.nodes x t = y} : ℝ) / Fintype.card F) := fun y => by
      dsimp only [out, curveMergerDist]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ => by
        split_ifs <;> simp only [PMF.apply_ne_top, ENNReal.zero_ne_top, ne_eq, not_false_eq_true])]
      calc _ = ∑ t : F, if lagrangeCurve P.nodes x t = y then (Fintype.card F : ℝ)⁻¹ else 0 := by
            refine sum_congr rfl fun t _ => ?_
            by_cases ht : lagrangeCurve P.nodes x t = y
            · rw [ite_eq_left ht.symm, ite_eq_left ht, PMF.uniformOfFintype_apply,
                ENNReal.toReal_inv, ENNReal.toReal_natCast]
            · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, ENNReal.toReal_zero]
        _ = (#{t : F | lagrangeCurve P.nodes x t = y} : ℝ) / Fintype.card F := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [sum_congr rfl fun y _ => hout_y y, Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← sum_div]
    congr 2
    norm_cast
    rw [← card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    refine congrArg Finset.card (Finset.ext fun t => ?_)
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨lagrangeCurve P.nodes x t, h, rfl⟩⟩
  rw [hheavy_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin Λ → Fin n → F))
    (fun x => x i₀ ∈ Z)
    (fun x => (μ x).toReal * ((#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F))
  rw [← hsplit]
  change _ ≤ ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
      ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
  refine add_le_add ?_ ?_
  · have hpart1 :
        ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z),
          (μ x).toReal * ((#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F) ≤
        ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z), (μ x).toReal := by
      refine sum_le_sum fun x _ => ?_
      have hfrac : (#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F ≤ 1 := by
        rw [div_le_one hq_pos]
        exact_mod_cast (card_filter_le (univ : Finset F) _).trans_eq (card_univ)
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hfrac
    have hmarg : ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z), (μ x).toReal =
        ∑ z ∈ Z, ((μ.map fun x => x i₀) z).toReal := by
      have hmap : ∀ z : Fin n → F, ((μ.map fun x => x i₀) z).toReal =
          ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ = z), (μ x).toReal := fun z => by
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
          split_ifs <;> simp only [PMF.apply_ne_top, ENNReal.zero_ne_top, ne_eq,
            not_false_eq_true])]
        calc _ = ∑ x : Fin Λ → Fin n → F, if x i₀ = z then (μ x).toReal else 0 := by
              refine sum_congr rfl fun x _ => ?_
              by_cases hx : x i₀ = z
              · rw [ite_eq_left hx.symm, ite_eq_left hx]
              · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, ENNReal.toReal_zero]
          _ = ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ = z), (μ x).toReal :=
              (sum_filter _ _).symm
      rw [sum_congr rfl fun z _ => hmap z, ← Finset.sum_biUnion (fun z₁ _ z₂ _ hne =>
        Finset.disjoint_left.mpr fun x h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      refine sum_congr (by
        ext x
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨x i₀, h, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha⟩) fun _ _ => rfl
    have hZ_real : (#Z : ℝ) ≤
        ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) / ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hr Fintype.card_pos
      rw [le_div_iff₀ hden]
      have h1 : (#Z * (P.dropOrder * Fintype.card F) : ℕ) ≤ P.polyDeg * Fintype.card F ^ n := by
        simpa only [mul_assoc] using hZ_card
      exact_mod_cast h1
    calc ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z),
            (μ x).toReal * ((#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F)
        ≤ ∑ z ∈ Z, ((μ.map fun x => x i₀) z).toReal := hpart1.trans_eq hmarg
      _ ≤ ∑ _z ∈ Z, (2 : ℝ) ^ (-k) := sum_le_sum fun z _ => (le_minEntropy_iff _).mp hk z
      _ = (#Z : ℝ) * (2 : ℝ) ^ (-k) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
            ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) :=
          mul_le_mul_of_nonneg_right hZ_real (by positivity)
  · set B_err : ℝ := ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
        (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
    have hgood_bound : ∀ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z),
        (#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F ≤ B_err := by
      intro x hx
      have hnotZ : x i₀ ∉ Z := (mem_filter.mp hx).2
      have hcnt := hZ_good x i₀ hnotZ
      have hm_pos : (0 : ℝ) < ((P.mult - P.dropOrder + 1 : ℕ) : ℝ) := by positivity
      have hden : (0 : ℝ) < (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
      dsimp only [B_err]
      rw [div_le_div_iff₀ hq_pos hden]
      have hnat : #{t : F | lagrangeCurve P.nodes x t ∈ B} *
          ((P.mult - P.dropOrder + 1) * Fintype.card F) ≤
          (P.polyDeg * (Λ - 1)) * Fintype.card F := by
        calc #{t : F | lagrangeCurve P.nodes x t ∈ B} *
              ((P.mult - P.dropOrder + 1) * Fintype.card F)
            = (#{t : F | lagrangeCurve P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1)) *
                Fintype.card F := by ring
          _ ≤ (P.polyDeg * (Λ - 1)) * Fintype.card F := Nat.mul_le_mul_right _ hcnt
      exact_mod_cast hnat
    calc ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z),
            (μ x).toReal * ((#{t : F | lagrangeCurve P.nodes x t ∈ B} : ℝ) / Fintype.card F)
        ≤ ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z),
            (μ x).toReal * B_err :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hgood_bound x hx) ENNReal.toReal_nonneg
      _ = (∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z), (μ x).toReal) * B_err := by
          rw [sum_mul]
      _ ≤ (∑ x : Fin Λ → Fin n → F, (μ x).toReal) * B_err :=
          mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg)
            (by positivity)
      _ = B_err := by rw [sum_toReal μ, one_mul]

/-! ### Part 4: Extractor Composition, Weak-Source Seed-Majority, and `ReadOnceProgram` LB -/

/-- **Curve-Merger + Strong-Extractor Composition**: composing `curveMergerDist P.nodes μ` (with
the curve seed `t : F` marginalized out) with any strong `(Real.logb 2 K_out, ε_ext)`-extractor
produces `(s, ext y s)` (revealing only the extractor seed `s : Seed`) within statistical distance
`curveMergerError P k + ε_ext` of uniform on `Seed × Output`. -/
theorem dist_curveMergerExtractor_le
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsStrongExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    dist ((curveMergerDist P.nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => (s, ext y s))
      (PMF.uniformOfFintype (Seed × Output)) ≤ (curveMergerError P k : ℝ) + ε_ext :=
  hExt.dist_le_of_isSource (isSource_curveMerger P hr hrm hK_pos hK_le hK μ i₀ hk)

/-- **Curve-Merger + Two-Universal Hashing Composition**: composing `curveMergerDist P.nodes μ`
(with the curve seed `t : F` marginalized out) with a two-universal hash family (`IsTwoUniversal`,
[HILL1999], [Vadhan2012]) produces `(s, hash s y)` (revealing only the hash seed `s : Seed`) within
statistical distance `curveMergerError P k + δ / 2` of uniform on `Seed × Output`. -/
theorem dist_curveMergerTwoUniversal_le
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    {hash : Seed → (Fin n → F) → Output}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    {δ : ℝ} (hδ : 0 < δ)
    (hlog : Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹ ≤ Real.logb 2 K_out)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    dist ((curveMergerDist P.nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => (s, hash s y))
      (PMF.uniformOfFintype (Seed × Output)) ≤ (curveMergerError P k : ℝ) + δ / 2 :=
  dist_curveMergerExtractor_le P hr hrm hK_pos hK_le hK (fun y s => hash s y)
    (hhash.isStrongExtractor_of_logb_le hδ hlog) μ i₀ hk

/-- Strict-majority vote of `V : Output → Bool` over all seed pairs `(t, s) : F × Seed` evaluating
`ext (lagrangeCurve nodes x t) s` on a fixed block tuple `x`. -/
@[expose] noncomputable def seedMajority {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (ext : (Fin n → F) → Seed → Output)
    (V : Output → Bool) (x : Fin Λ → (Fin n → F)) : Bool :=
  decide (Fintype.card (F × Seed) <
    2 * #{p : F × Seed | V (ext (lagrangeCurve nodes x p.1) p.2) = true})

/-- **Weak-Source Seed-Majority Simulation Bound**: for any predicate `V : Output → Bool` and
target answer `ans : Bool` whose uniform acceptance fraction on `Output` errs by at most `δ_V`
(`1 - δ_V ≤ #{y | V y = true} / card Output` when `ans = true`, and
`#{y | V y = true} / card Output ≤ δ_V` when `ans = false`), drawing `x ~ μ` from a
somewhere-`k`-source and taking the strict majority vote `seedMajority P.nodes ext V x` over all
seed pairs `(t, s) : F × Seed` disagrees with `ans` with `μ`-probability at most
`2 * (δ_V + curveMergerError P k + ε_ext)`. -/
theorem toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀))
    (V : Output → Bool) (ans : Bool) {δ_V : ℝ}
    (hTrue : ans = true →
      1 - δ_V ≤ (#{y : Output | V y = true} : ℝ) / Fintype.card Output)
    (hFalse : ans = false →
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output ≤ δ_V) :
    (μ.toOuterMeasure {x | seedMajority P.nodes ext V x ≠ ans}).toReal ≤
      2 * (δ_V + (curveMergerError P k : ℝ) + ε_ext) := by
  classical
  set D : PMF Output := (curveMergerDist P.nodes μ).bind fun y =>
    (PMF.uniformOfFintype Seed).map fun s => ext y s
  have hdist : dist D (PMF.uniformOfFintype Output) ≤ (curveMergerError P k : ℝ) + ε_ext :=
    hExt.dist_le_of_isSource (isSource_curveMerger P hr hrm hK_pos hK_le hK μ i₀ hk)
  set score : Output → ℝ := fun y => (if V y = true then (1 : ℝ) else 0) - 1 / 2
  have hscore_bd : ∀ y, |score y| ≤ 1 / 2 := fun y => by
    dsimp only [score]; split_ifs <;> norm_num
  have hgap := abs_sum_mul_sub_le D (PMF.uniformOfFintype Output) score hscore_bd
  have hD_score : ∑ y : Output, (D y).toReal * score y =
      (∑ y : Output, (D y).toReal * if V y = true then (1 : ℝ) else 0) - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
  have hU_score : ∑ y : Output, ((PMF.uniformOfFintype Output) y).toReal * score y =
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
    congr 1
    have hterm : ∀ y : Output, ((PMF.uniformOfFintype Output) y).toReal *
        (if V y = true then (1 : ℝ) else 0) =
        if V y = true then (Fintype.card Output : ℝ)⁻¹ else 0 := fun y => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      split_ifs <;> ring
    rw [sum_congr rfl fun y _ => hterm y, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hD_score, hU_score, sub_sub_sub_cancel_right] at hgap
  set frac : (Fin Λ → Fin n → F) → ℝ := fun x =>
    (#{p : F × Seed | V (ext (lagrangeCurve P.nodes x p.1) p.2) = true} : ℝ) /
      Fintype.card (F × Seed)
  have hexp_eq : (∑ y : Output, (D y).toReal * if V y = true then (1 : ℝ) else 0) =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal * frac x := by
    have hD_eq : ∀ y : Output, (D y).toReal =
        ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
          ((#{p : F × Seed | ext (lagrangeCurve P.nodes x p.1) p.2 = y} : ℝ) /
            Fintype.card (F × Seed)) := fun y => by
      dsimp only [D, curveMergerDist]
      rw [PMF.bind_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [PMF.bind_map, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      simp only [Function.comp_apply]
      calc ∑ t : F,
              ((PMF.uniformOfFintype F) t *
                ((PMF.uniformOfFintype Seed).map fun s =>
                  ext (lagrangeCurve P.nodes x t) s) y).toReal
          = ∑ t : F, ∑ s : Seed, if ext (lagrangeCurve P.nodes x t) s = y then
              (Fintype.card (F × Seed) : ℝ)⁻¹ else 0 := by
            refine sum_congr rfl fun t _ => ?_
            rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
              ENNReal.toReal_natCast, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ => by
                split_ifs <;> simp only [PMF.apply_ne_top, ENNReal.zero_ne_top, ne_eq,
                  not_false_eq_true]), mul_sum]
            refine sum_congr rfl fun s _ => ?_
            by_cases hs : ext (lagrangeCurve P.nodes x t) s = y
            · rw [ite_eq_left hs.symm, ite_eq_left hs, PMF.uniformOfFintype_apply,
                ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul,
                mul_inv]
            · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs, ENNReal.toReal_zero, mul_zero]
        _ = (#{p : F × Seed | ext (lagrangeCurve P.nodes x p.1) p.2 = y} : ℝ) /
              Fintype.card (F × Seed) := by
            rw [← Fintype.sum_prod_type', ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [sum_congr rfl fun y _ => by rw [hD_eq y, sum_mul], Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have hsum_y : (∑ y : Output,
        (#{p : F × Seed | ext (lagrangeCurve P.nodes x p.1) p.2 = y} : ℝ) /
          Fintype.card (F × Seed) * if V y = true then (1 : ℝ) else 0) =
        (∑ y ∈ univ.filter (fun y : Output => V y = true),
          (#{p : F × Seed | ext (lagrangeCurve P.nodes x p.1) p.2 = y} : ℝ)) /
          Fintype.card (F × Seed) := by
      rw [sum_div, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hsum_y]
    dsimp only [frac]
    congr 1
    norm_cast
    rw [← card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨ext (lagrangeCurve P.nodes x p.1) p.2, h, rfl⟩⟩
  have hgap_le : |(∑ x : Fin Λ → Fin n → F, (μ x).toReal * frac x) -
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output| ≤
      (curveMergerError P k : ℝ) + ε_ext := by
    rw [hexp_eq] at hgap
    linarith
  have hFS_pos : (0 : ℝ) < (Fintype.card (F × Seed) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F × Seed)
  have hfrac_nonneg : ∀ x, 0 ≤ frac x := fun x => by positivity
  have hfrac_le_one : ∀ x, frac x ≤ 1 := fun x => by
    dsimp only [frac]
    rw [div_le_one hFS_pos]
    exact_mod_cast (card_filter_le (univ : Finset (F × Seed)) _).trans_eq card_univ
  rw [toOuterMeasure_apply_toReal]
  cases ans with
  | true =>
    have hmean : 1 - ∑ x : Fin Λ → Fin n → F, (μ x).toReal * frac x ≤
        δ_V + (curveMergerError P k : ℝ) + ε_ext := by
      have ht := hTrue rfl
      have h1 := (abs_le.mp hgap_le).1
      linarith
    refine (sum_le_sum (g := fun x => 2 * ((μ x).toReal * (1 - frac x))) fun x _ => ?_).trans ?_
    · simp only [Set.mem_ofPred_eq]
      by_cases hne : seedMajority P.nodes ext V x ≠ true
      · rw [ite_eq_left hne]
        have hmaj : seedMajority P.nodes ext V x = false := Bool.eq_false_iff.mpr hne
        have hnotlt : ¬ Fintype.card (F × Seed) <
            2 * #{p : F × Seed | V (ext (lagrangeCurve P.nodes x p.1) p.2) = true} := by
          simpa only [seedMajority, decide_eq_false_iff_not] using hmaj
        have hfx : frac x ≤ 1 / 2 := by
          dsimp only [frac]
          rw [div_le_div_iff₀ hFS_pos two_pos]
          have hcast : (2 : ℝ) *
              (#{p : F × Seed | V (ext (lagrangeCurve P.nodes x p.1) p.2) = true} : ℝ) ≤
              (Fintype.card (F × Seed) : ℝ) := by exact_mod_cast not_lt.mp hnotlt
          linarith
        have h1 : (1 : ℝ) ≤ 2 * (1 - frac x) := by linarith
        calc (μ x).toReal = (μ x).toReal * 1 := (mul_one _).symm
          _ ≤ (μ x).toReal * (2 * (1 - frac x)) :=
            mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
          _ = 2 * ((μ x).toReal * (1 - frac x)) := by ring
      · rw [ite_eq_right hne]
        exact mul_nonneg zero_le_two
          (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hfrac_le_one x)))
    · calc ∑ x : Fin Λ → Fin n → F, 2 * ((μ x).toReal * (1 - frac x))
          = 2 * (1 - ∑ x : Fin Λ → Fin n → F, (μ x).toReal * frac x) := by
            simp only [← mul_sum, mul_sub, mul_one, sum_sub_distrib, sum_toReal]
        _ ≤ 2 * (δ_V + (curveMergerError P k : ℝ) + ε_ext) := by linarith
  | false =>
    have hmean : ∑ x : Fin Λ → Fin n → F, (μ x).toReal * frac x ≤
        δ_V + (curveMergerError P k : ℝ) + ε_ext := by
      have hf := hFalse rfl
      have h2 := (abs_le.mp hgap_le).2
      linarith
    refine (sum_le_sum (g := fun x => 2 * ((μ x).toReal * frac x)) fun x _ => ?_).trans ?_
    · simp only [Set.mem_ofPred_eq]
      by_cases hne : seedMajority P.nodes ext V x ≠ false
      · rw [ite_eq_left hne]
        have hmaj : seedMajority P.nodes ext V x = true := Bool.eq_true_of_not_eq_false hne
        have hlt' : Fintype.card (F × Seed) <
            2 * #{p : F × Seed | V (ext (lagrangeCurve P.nodes x p.1) p.2) = true} := by
          simpa only [seedMajority, decide_eq_true_eq] using hmaj
        have hfx : 1 / 2 ≤ frac x := by
          dsimp only [frac]
          rw [div_le_div_iff₀ two_pos hFS_pos]
          have hcast : (Fintype.card (F × Seed) : ℝ) < (2 : ℝ) *
              (#{p : F × Seed | V (ext (lagrangeCurve P.nodes x p.1) p.2) = true} : ℝ) := by
            exact_mod_cast hlt'
          linarith
        have h1 : (1 : ℝ) ≤ 2 * frac x := by linarith
        calc (μ x).toReal = (μ x).toReal * 1 := (mul_one _).symm
          _ ≤ (μ x).toReal * (2 * frac x) :=
            mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
          _ = 2 * ((μ x).toReal * frac x) := by ring
      · rw [ite_eq_right hne]
        exact mul_nonneg zero_le_two (mul_nonneg ENNReal.toReal_nonneg (hfrac_nonneg x))
    · calc ∑ x : Fin Λ → Fin n → F, 2 * ((μ x).toReal * frac x)
          = 2 * ∑ x : Fin Λ → Fin n → F, (μ x).toReal * frac x := by rw [← mul_sum]
        _ ≤ 2 * (δ_V + (curveMergerError P k : ℝ) + ε_ext) := by linarith

/-- **Seed-Majority Averaging Witness**: for a fixed predicate `V : Output → Bool` and target
`ans : Bool` with `2 / 3` vs `1 / 3` uniform acceptance gap, if `curveMergerError P k + ε_ext <
1 / 6`, then the `μ`-failure probability of `seedMajority P.nodes ext V` is strictly `< 1`, so
there exists a sample `x ∈ μ.support` (depending on `V` and `ans`) with
`seedMajority P.nodes ext V x = ans`. -/
theorem exists_seedMajority_eq_of_curveMergerExtractor
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀))
    (hErr : (curveMergerError P k : ℝ) + ε_ext < 1 / 6)
    (V : Output → Bool) (ans : Bool)
    (hTrue : ans = true →
      (2 / 3 : ℝ) ≤ (#{y : Output | V y = true} : ℝ) / Fintype.card Output)
    (hFalse : ans = false →
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output ≤ 1 / 3) :
    ∃ x ∈ μ.support, seedMajority P.nodes ext V x = ans := by
  set E : Set (Fin Λ → Fin n → F) := {x | seedMajority P.nodes ext V x = ans}
  have hfail : (μ.toOuterMeasure Eᶜ).toReal ≤
      2 * ((1 / 3 : ℝ) + (curveMergerError P k : ℝ) + ε_ext) :=
    toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor P hr hrm hK_pos hK_le hK ext hExt
      μ i₀ hk V ans (fun h => by linarith [hTrue h]) hFalse
  have hsum := toOuterMeasure_toReal_add_compl μ E
  have hpos : 0 < (μ.toOuterMeasure E).toReal := by linarith
  obtain ⟨x, hxE, hx_supp⟩ := (toOuterMeasure_toReal_pos_iff μ E).mp hpos
  exact ⟨x, hx_supp, hxE⟩

/-- **Source-First `ReadOnceProgram` Width Lower Bound from `IsStrongExtractor`**: any read-once
branching program ([HatamiHoza2024]) reading `N` source bits before `r` seed bits that computes a
strong `(k, ε)`-extractor ([NisanZuckerman1996]) with `ε < 1 / 2` has strictly more than
`2 ^ (N - k)` states. -/
theorem rpow_lt_card_state_of_isStrongExtractor_readOnce {N r : ℕ} {S : Type*} [Fintype S]
    (ext : BitString N → BitString r → Bool) {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (hε : ε < 1 / 2)
    (prog : ReadOnceProgram (N + r) S Bool)
    (hComp : ∀ (x : BitString N) (s : BitString r),
      prog.eval (Fin.append x s) = ext x s) :
    (2 : ℝ) ^ ((N : ℝ) - k) < Fintype.card S := by
  classical
  let st : BitString N → S := fun x => (List.ofFn x).foldlIdx prog.stepAt prog.start
  let g : S → BitString r → Bool := fun q s =>
    prog.accept ((List.ofFn s).foldlIdx prog.stepAt q N)
  have hfac : ∀ (x : BitString N) (s : BitString r), ext x s = g (st x) s := by
    intro x s
    rw [← hComp x s, ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
    have hsplit : List.ofFn (Fin.append x s) =
        (List.ofFn (Fin.append x s)).take N ++ (List.ofFn (Fin.append x s)).drop N :=
      (List.take_append_drop N _).symm
    have htake : (List.ofFn (Fin.append x s)).take N = List.ofFn x := by
      refine List.ext_getElem (by
        rw [List.length_take, List.length_ofFn, List.length_ofFn,
          min_eq_left (Nat.le_add_right N r)]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
      have hiN : i < N := by simpa only [List.length_ofFn] using hi₂
      change Fin.append x s (Fin.castAdd r ⟨i, hiN⟩) = x ⟨i, hiN⟩
      exact Fin.append_left x s ⟨i, hiN⟩
    have hdrop : (List.ofFn (Fin.append x s)).drop N = List.ofFn s := by
      refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn,
        Nat.add_sub_cancel_left]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
      have hir : i < r := by simpa only [List.length_ofFn] using hi₂
      change Fin.append x s (Fin.natAdd N ⟨i, hir⟩) = s ⟨i, hir⟩
      exact Fin.append_right x s ⟨i, hir⟩
    rw [hsplit, htake, hdrop, List.foldlIdx_append, Nat.zero_add, List.length_ofFn]
  by_contra hle
  push Not at hle
  have hS_ne : (univ : Finset S).Nonempty := ⟨st (fun _ => false), mem_univ _⟩
  have hfib_exists : ∃ q : S, (2 : ℝ) ^ k ≤ (#{x : BitString N | st x = q} : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_nat : ∑ q : S, #{x : BitString N | st x = q} = 2 ^ N := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := st) (s := (univ : Finset (BitString N)))
        (t := (univ : Finset S)) (fun _ _ => mem_univ _)
      rw [card_univ, BitString.card] at h1
      exact h1.symm
    have hsum_lt : (∑ q : S, (#{x : BitString N | st x = q} : ℝ)) <
        (Fintype.card S : ℝ) * (2 : ℝ) ^ k := by
      calc ∑ q : S, (#{x : BitString N | st x = q} : ℝ)
          < ∑ _q : S, (2 : ℝ) ^ k := Finset.sum_lt_sum_of_nonempty hS_ne fun q _ => hno q
        _ = (Fintype.card S : ℝ) * (2 : ℝ) ^ k := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hrhs_le : (Fintype.card S : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := by
      calc (Fintype.card S : ℝ) * (2 : ℝ) ^ k
          ≤ (2 : ℝ) ^ ((N : ℝ) - k) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ (N : ℝ) := by rw [← Real.rpow_add two_pos, sub_add_cancel]
        _ = (2 : ℝ) ^ N := Real.rpow_natCast 2 N
    have hsum_real : (∑ q : S, (#{x : BitString N | st x = q} : ℝ)) = (2 : ℝ) ^ N := by
      exact_mod_cast hsum_nat
    linarith
  obtain ⟨q, hq_card⟩ := hfib_exists
  set Fq : Finset (BitString N) := univ.filter fun x => st x = q
  have hFq_pos : 0 < #Fq := by
    have hpos : (0 : ℝ) < (#Fq : ℝ) := lt_of_lt_of_le (by positivity) hq_card
    exact_mod_cast hpos
  have hFq_ne : Fq.Nonempty := Finset.card_pos.mp hFq_pos
  have hk_ent : k ≤ minEntropy (PMF.uniformOfFinset Fq hFq_ne) := by
    rw [minEntropy_uniformOfFinset,
      Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hFq_pos)]
    exact hq_card
  have hdist := hExt (PMF.uniformOfFinset Fq hFq_ne) hk_ent
  have hdet :
      ((PMF.uniformOfFinset Fq hFq_ne).bind fun x =>
        (PMF.uniformOfFintype (BitString r)).map fun s => (s, ext x s)) =
      (PMF.uniformOfFintype (BitString r)).map fun s => (s, g q s) := by
    ext p
    rw [PMF.bind_apply]
    have hcongr : ∀ x : BitString N,
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype (BitString r)).map fun s => (s, ext x s)) p =
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype (BitString r)).map fun s => (s, g q s)) p := fun x => by
      by_cases hx : x ∈ Fq
      · have hst : st x = q := (mem_filter.mp hx).2
        have hfn : (fun s : BitString r => (s, ext x s)) = (fun s : BitString r => (s, g q s)) :=
          funext fun s => by rw [hfac x s, hst]
        rw [hfn]
      · rw [(PMF.apply_eq_zero_iff _ x).mpr (by rwa [PMF.mem_support_uniformOfFinset_iff]),
          zero_mul, zero_mul]
    rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hdet, dist_eq, Fintype.sum_prod_type] at hdist
  have hcard_r : (Fintype.card (BitString r) : ℝ) = (2 : ℝ) ^ r := by
    rw [BitString.card]; push_cast; rfl
  have hcard_rb : (Fintype.card (BitString r × Bool) : ℝ) = 2 * (2 : ℝ) ^ r := by
    rw [Fintype.card_prod, BitString.card, Fintype.card_bool]; push_cast; ring
  have hseed_sum : ∀ s : BitString r,
      ∑ b : Bool,
        |(((PMF.uniformOfFintype (BitString r)).map fun s' => (s', g q s')) (s, b)).toReal -
          ((PMF.uniformOfFintype (BitString r × Bool)) (s, b)).toReal| =
        ((2 : ℝ) ^ r)⁻¹ := fun s => by
    have hmap_val : ∀ b : Bool,
        (((PMF.uniformOfFintype (BitString r)).map fun s' => (s', g q s')) (s, b)).toReal =
        if b = g q s then ((2 : ℝ) ^ r)⁻¹ else 0 := fun b => by
      rw [PMF.map_apply, tsum_eq_single s (fun s' hs' => by
        rw [ite_eq_right (fun h => hs' (congrArg Prod.fst h).symm)])]
      by_cases hb : b = g q s
      · have hpair : (s, b) = (s, g q s) := Prod.ext rfl hb
        rw [ite_eq_left hpair, ite_eq_left hb, PMF.uniformOfFintype_apply,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_r]
      · rw [ite_eq_right (fun h => hb (congrArg Prod.snd h)), ite_eq_right hb, ENNReal.toReal_zero]
    have hu_val : ∀ b : Bool,
        ((PMF.uniformOfFintype (BitString r × Bool)) (s, b)).toReal =
          (2 * (2 : ℝ) ^ r)⁻¹ := fun b => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_rb]
    rw [Fintype.sum_bool, hmap_val true, hmap_val false, hu_val true, hu_val false]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hdiff_nonneg : 0 ≤ ((2 : ℝ) ^ r)⁻¹ - (2 * (2 : ℝ) ^ r)⁻¹ := by
      rw [mul_inv]; linarith [inv_pos.mpr h2r_pos]
    cases g q s <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_sub,
      abs_neg]
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg hdiff_nonneg]
      field_simp; ring
    · rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by positivity)]
      field_simp; ring
  rw [sum_congr rfl fun s _ => hseed_sum s, sum_const, card_univ, nsmul_eq_mul, hcard_r,
    mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ r) ≠ 0)] at hdist
  linarith

end Cslib.Combinatorics.FiniteField
