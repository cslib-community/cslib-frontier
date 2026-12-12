/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.Derivation.Wronskian
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Polynomial.SparseRealRoots
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Koiran–Portier–Tavenas Wronskian–Rolle and Bounded-Factor Real-`τ` Bounds

This module formalizes the Wronskian–Rolle real-root method of Koiran, Portier, and Tavenas
([KoiranPortierTavenas2015]) for univariate real polynomials, motivated by Koiran's real
`τ`-conjecture for sums of products of sparse polynomials ([Koiran2011]):

1. **Nonvanishing polynomial Wronskians (`polyWronskian_ne_zero`, `prefixWronskian_ne_zero`):**
   specializing `Derivation.wronskian_ne_zero`
   (`CslibFrontier.Foundations.RingTheory.Derivation.Wronskian`) to `Polynomial.derivative'` over
   `ℝ[X]` via the fraction-free constant-field property.
2. **Koiran–Portier–Tavenas Wronskian–Rolle bound (`posRootsCard_linearComb_le_of_wronskian`,
   `posRootsCard_linearComb_le_of_linearIndependent`):**
   if every leading prefix Wronskian `W_s = W(F_0, ..., F_s)` of `F : Fin k → ℝ[X]` is nonzero,
   then every nontrivial real linear combination `∑ c_i F_i` has at most
   `k * (1 + ∑ s, posRootsCard (prefixWronskian F s)) - 1` distinct strictly positive real roots.
3. **Coarser distinct-root step for bounded distinct sparse factors
   (`posRootsCard_le_of_boundedDistinctSparseFactors`,
   `realRoots_le_of_boundedDistinctSparseFactors`):**
   combining the Theorem 8 Wronskian–Rolle bound with Leibniz power factoring of the Wronskian and
   Descartes' support bound (from `CslibFrontier.Foundations.Data.Polynomial.SparseRealRoots`)
   yields an unconditional, exponent-independent bound on the number of distinct real roots
   (`roots.toFinset.card`) of any nonzero sum of `k` power products `∑ i, c_i ∏ ν, h_ν ^ α_{i,ν}`
   of `u` distinct `r`-sparse base polynomials (polynomial in `r` for every fixed `(k, u)`). This
   uses Theorem 8 rather than the sharper Theorem 9 / Theorem 12 multiplicity bounds of
   [KoiranPortierTavenas2015] (tracked in #13394).

## Main definitions

* `Polynomial.SPS.posRoots`, `Polynomial.SPS.posRootsCard`, `Polynomial.SPS.realRootsCard`:
  distinct strictly positive and distinct real roots of a polynomial in `ℝ[X]`.
* `Polynomial.SPS.polyWronskian`, `Polynomial.SPS.prefixWronskian`: polynomial Wronskian and
  leading prefix Wronskians of a family `F : Fin k → ℝ[X]`.
* `Polynomial.SPS.boundedFactorPosBound`, `Polynomial.SPS.boundedFactorRealBound`: explicit
  exponent-independent positive and real root bounds for `(k, u, r)`.

## Main results

* `Polynomial.SPS.polyWronskian_ne_zero`, `Polynomial.SPS.prefixWronskian_ne_zero`: nonvanishing
  Wronskians for `ℝ`-linearly independent polynomial families.
* `Polynomial.SPS.posRootsCard_linearComb_le_of_wronskian`,
  `Polynomial.SPS.posRootsCard_linearComb_le_of_linearIndependent`: Koiran–Portier–Tavenas
  Wronskian–Rolle positive-root bound.
* `Polynomial.SPS.posRootsCard_le_of_boundedDistinctSparseFactors`,
  `Polynomial.SPS.realRoots_le_of_boundedDistinctSparseFactors`: unconditional exponent-free
  positive- and real-root bounds for sums of `k` power products of `u` distinct `r`-sparse base
  polynomials.

## References

* [P. Koiran, *Shallow Circuits with High-Powered Inputs*][Koiran2011]
* [P. Koiran, N. Portier, S. Tavenas, *A Wronskian Approach to the Real
  $\tau$-Conjecture*][KoiranPortierTavenas2015]
-/

public section

namespace Polynomial.SPS

open Polynomial Finset Filter Topology

/-! ### Support cardinality arithmetic for univariate polynomials -/

section SupportArithmetic

/-- The constant polynomial `1` has support cardinality at most `1`. -/
private theorem support_one_card_le {R : Type*} [Semiring R] :
    (1 : R[X]).support.card ≤ 1 := by
  have hsub : (1 : R[X]).support ⊆ {0} := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hn
    split_ifs at hn with h0
    · exact Finset.mem_singleton.2 h0
    · exact (hn rfl).elim
  exact (Finset.card_le_card hsub).trans (by simp)

/-- The support of a sum of two polynomials is bounded by the sum of their support sizes. -/
private theorem support_add_card_le {R : Type*} [Semiring R] (p q : R[X]) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  calc
    (p + q).support.card ≤ (p.support ∪ q.support).card :=
      Finset.card_le_card Polynomial.support_add
    _ ≤ p.support.card + q.support.card := Finset.card_union_le _ _

/-- The support of a finite sum of polynomials is bounded by the sum of their support sizes. -/
private theorem support_sum_card_le {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (support_add_card_le _ _).trans (Nat.add_le_add_left ih _)

/-- The support size of a finite product of polynomials is at most the product of their support
sizes. -/
private theorem support_prod_card_le {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) :
    (∏ i ∈ s, f i).support.card ≤ ∏ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact support_one_card_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Polynomial.card_support_mul_le).trans (Nat.mul_le_mul_left _ ih)

/-- The support size of `p ^ n` is at most `p.support.card ^ n`. -/
private theorem support_pow_card_le {R : Type*} [CommSemiring R] (p : R[X]) (n : ℕ) :
    (p ^ n).support.card ≤ p.support.card ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact support_one_card_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Polynomial.card_support_mul_le).trans (Nat.mul_le_mul_right _ ih)

/-- Multiplying by a scalar cannot increase polynomial support cardinality. -/
private theorem support_C_mul_card_le {R : Type*} [Semiring R] (c : R) (p : R[X]) :
    (C c * p).support.card ≤ p.support.card := by
  refine Finset.card_le_card fun n hn => ?_
  rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hn
  exact Polynomial.mem_support_iff.2 (right_ne_zero_of_mul hn)

/-- Differentiating a polynomial cannot increase its support cardinality. -/
private theorem support_derivative_card_le {R : Type*} [Semiring R] (p : R[X]) :
    p.derivative.support.card ≤ p.support.card := by
  have hsub : p.derivative.support.image (· + 1) ⊆ p.support := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
    exact Polynomial.mem_support_iff.2 (left_ne_zero_of_mul hk)
  calc
    p.derivative.support.card = (p.derivative.support.image (· + 1)).card :=
      (Finset.card_image_of_injective _ Nat.succ_injective).symm
    _ ≤ p.support.card := Finset.card_le_card hsub

end SupportArithmetic

/-! ### Positive and real root counters (reusing `SparseRealRoots`) -/

/-- The finite set of distinct strictly positive real roots of `f : ℝ[X]`. -/
noncomputable def posRoots (f : ℝ[X]) : Finset ℝ :=
  f.roots.toFinset.filter (0 < ·)

/-- The number of distinct strictly positive real roots of `f : ℝ[X]`. -/
@[expose] noncomputable def posRootsCard (f : ℝ[X]) : ℕ :=
  (posRoots f).card

/-- The number of distinct real roots of `f : ℝ[X]`. -/
noncomputable def realRootsCard (f : ℝ[X]) : ℕ :=
  f.roots.toFinset.card

/-- Membership characterization for `posRoots f`. -/
theorem mem_posRoots {f : ℝ[X]} (hf : f ≠ 0) {x : ℝ} :
    x ∈ posRoots f ↔ 0 < x ∧ f.eval x = 0 := by
  simp only [posRoots, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf,
    Polynomial.IsRoot.def, and_comm]

/-- Zero polynomial has no positive roots. -/
@[simp] theorem posRootsCard_zero : posRootsCard 0 = 0 := by
  simp [posRootsCard, posRoots]

/-- Distinct positive roots are bounded by `f.support.card - 1`, derived directly from
`Polynomial.signVariations_le_card_support_sub_one` (`SparseRealRoots`) and Mathlib's
`Polynomial.roots_countP_pos_le_signVariations`. -/
private theorem posRootsCard_le_support_card_sub_one (f : ℝ[X]) :
    posRootsCard f ≤ f.support.card - 1 := by
  have h1 : posRootsCard f ≤ f.roots.countP (fun x : ℝ => decide (0 < x)) := by
    rw [posRootsCard, posRoots, Multiset.countP_eq_card_filter]
    have hsub : f.roots.toFinset.filter (0 < ·) =
        (f.roots.filter (fun x : ℝ => decide (0 < x))).toFinset := by
      ext x
      simp [Multiset.mem_toFinset]
    rw [hsub]
    exact Multiset.toFinset_card_le _
  exact h1.trans <| (Polynomial.roots_countP_pos_le_signVariations (P := f)).trans
    (Polynomial.signVariations_le_card_support_sub_one f)

/-- Composing a nonzero polynomial with `-X` remains nonzero. -/
private lemma comp_neg_X_ne_zero {f : ℝ[X]} (hf : f ≠ 0) : f.comp (-X) ≠ 0 := by
  intro h0
  have hcomp : (f.comp (-X)).comp (-X) = f := by rw [Polynomial.comp_assoc]; simp
  rw [h0, Polynomial.zero_comp] at hcomp
  exact hf hcomp.symm

/-- Counting real roots by splitting into positive, negative (via `f(-X)`), and zero. -/
private theorem realRootsCard_le_pos_add_neg_add_one {f : ℝ[X]} (hf : f ≠ 0) :
    realRootsCard f ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 := by
  have hfneg : f.comp (-X) ≠ 0 := comp_neg_X_ne_zero hf
  have hsub : f.roots.toFinset ⊆
      posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x) ∪ {0} := by
    intro x hx
    have hroot : f.eval x = 0 := (Polynomial.mem_roots hf).1 (Multiset.mem_toFinset.1 hx)
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.2 ⟨-x, ?_, neg_neg x⟩
      rw [mem_posRoots hfneg, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        neg_neg]
      exact ⟨neg_pos.2 hxneg, hroot⟩
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      exact (mem_posRoots hf).2 ⟨hxpos, hroot⟩
  have himg_le : ((posRoots (f.comp (-X))).image (fun x => -x)).card ≤
      posRootsCard (f.comp (-X)) := Finset.card_image_le
  calc
    realRootsCard f ≤ (posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x) ∪ {0}).card :=
      Finset.card_le_card hsub
    _ ≤ (posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x)).card + ({0} : Finset ℝ).card :=
      Finset.card_union_le _ _
    _ ≤ (posRoots f).card + ((posRoots (f.comp (-X))).image (fun x => -x)).card + 1 := by
      simpa using Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 := by
      exact Nat.add_le_add_right (Nat.add_le_add_left himg_le _) 1

/-! ### Koiran–Portier–Tavenas Wronskian–Rolle & Bounded-Factor Real-`τ` Bound -/

section WronskianRolle

/-- The polynomial Wronskian of `F : Fin k → ℝ[X]` via `Cslib.ForMathlib.Derivation.wronskian` on
`Polynomial.derivative'`. -/
@[expose] noncomputable def polyWronskian {k : ℕ} (F : Fin k → ℝ[X]) : ℝ[X] :=
  Cslib.ForMathlib.Derivation.wronskian (Polynomial.derivative' (R := ℝ)) F

/-- The `s`-th leading prefix Wronskian `W(F_0, ..., F_s)` of order `s.val + 1`. -/
@[expose] noncomputable def prefixWronskian {k : ℕ} (F : Fin k → ℝ[X]) (s : Fin k) : ℝ[X] :=
  polyWronskian (fun i : Fin (s.val + 1) => F ⟨i.val, by omega⟩)

/-- Fraction-free constant-field characterization for `Polynomial.derivative'` over `ℝ[X]`. -/
private lemma derivative_const_field (a b : ℝ[X]) (hb : b ≠ 0)
    (h : b * Polynomial.derivative' a = a * Polynomial.derivative' b) :
    ∃ c : ℝ, a = c • b := by
  have hderiv : b * a.derivative = a * b.derivative := by
    simpa [Polynomial.derivative'_apply] using h
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb' : b.derivative = 0
  · have ha' : a.derivative = 0 :=
      (mul_eq_zero.1 (by rwa [hb', mul_zero] at hderiv)).resolve_left hb
    have haC := Polynomial.eq_C_of_derivative_eq_zero ha'
    have hbC := Polynomial.eq_C_of_derivative_eq_zero hb'
    have hb0 : b.coeff 0 ≠ 0 := fun h0 => hb (by rw [hbC, h0, map_zero])
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    rw [Polynomial.smul_eq_C_mul]
    calc
      a = C (a.coeff 0) := haC
      _ = C (a.coeff 0 / b.coeff 0 * b.coeff 0) := by rw [div_mul_cancel₀ _ hb0]
      _ = C (a.coeff 0 / b.coeff 0) * C (b.coeff 0) := map_mul _ _ _
      _ = C (a.coeff 0 / b.coeff 0) * b := by rw [← hbC]
  have hdeg_eq : ∀ u : ℝ[X], u ≠ 0 → b * u.derivative = u * b.derivative →
      u.natDegree = b.natDegree := by
    intro u hu hbu
    have hu' : u.derivative ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hbu
      exact mul_ne_zero hu hb' hbu.symm
    have hbu_lc : (b * u.derivative).leadingCoeff = (u * b.derivative).leadingCoeff :=
      congrArg Polynomial.leadingCoeff hbu
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at hbu_lc
    have hu_deg_pos : 0 < u.natDegree := by
      by_contra h0
      have hdeg0 : u.natDegree = 0 := by omega
      exact hu' (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C])
    have hb_deg_pos : 0 < b.natDegree := by
      by_contra h0
      have hdeg0 : b.natDegree = 0 := by omega
      exact hb' (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C])
    have hlc_deriv : ∀ p : ℝ[X], 0 < p.natDegree →
        p.derivative.leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
      intro p hp
      have hp' : p.derivative ≠ 0 := by
        intro h0
        have hC := Polynomial.eq_C_of_derivative_eq_zero h0
        have h0' : p.natDegree = 0 := by rw [hC, Polynomial.natDegree_C]
        omega
      have hnd : p.derivative.natDegree = p.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le p)
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp]
        have hnz1 : p.coeff p.natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.2 (by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hp; exact lt_irrefl 0 hp)
        have hnz2 : (((p.natDegree - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        exact mul_ne_zero hnz1 hnz2
      rw [Polynomial.leadingCoeff, hnd, Polynomial.coeff_derivative, Nat.sub_add_cancel hp,
        Polynomial.leadingCoeff, mul_comm]
      congr 1
      have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp
      exact hcast
    rw [hlc_deriv u hu_deg_pos, hlc_deriv b hb_deg_pos] at hbu_lc
    have hmul_ne : b.leadingCoeff * u.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hb) (Polynomial.leadingCoeff_ne_zero.2 hu)
    have hreal : (u.natDegree : ℝ) = (b.natDegree : ℝ) := by
      have hdiff : (b.leadingCoeff * u.leadingCoeff) *
          ((u.natDegree : ℝ) - (b.natDegree : ℝ)) = 0 := by linarith
      have hsub := (mul_eq_zero.1 hdiff).resolve_left hmul_ne
      linarith
    exact_mod_cast hreal
  have hab_deg : a.natDegree = b.natDegree := hdeg_eq a ha hderiv
  let c : ℝ := a.leadingCoeff / b.leadingCoeff
  let r : ℝ[X] := a - C c * b
  have hr_eq : b * r.derivative = r * b.derivative := by
    simp only [r, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add]
    linear_combination hderiv
  by_cases hr0 : r = 0
  · refine ⟨c, ?_⟩
    rw [Polynomial.smul_eq_C_mul]
    exact sub_eq_zero.1 hr0
  · exfalso
    have hr_deg : r.natDegree = b.natDegree := hdeg_eq r hr0 hr_eq
    have hr_coeff_top : r.coeff b.natDegree = 0 := by
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
      rw [← hab_deg, ← Polynomial.leadingCoeff, hab_deg, ← Polynomial.leadingCoeff,
        div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hb), sub_self]
    have hne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hr0
    rw [hr_deg] at hne
    exact hne hr_coeff_top

/-- Any `ℝ`-linearly independent family of real polynomials has nonzero polynomial Wronskian
(direct specialization of `Derivation.wronskian_ne_zero`). -/
theorem polyWronskian_ne_zero {k : ℕ} {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F) :
    polyWronskian F ≠ 0 :=
  Derivation.wronskian_ne_zero (Polynomial.derivative' (R := ℝ)) derivative_const_field hF

/-- Every leading prefix Wronskian of an `ℝ`-linearly independent family is nonzero. -/
theorem prefixWronskian_ne_zero {k : ℕ} {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F)
    (s : Fin k) :
    prefixWronskian F s ≠ 0 := by
  refine polyWronskian_ne_zero (hF.comp (fun i : Fin (s.val + 1) => ⟨i.val, by omega⟩) ?_)
  intro a b hab
  exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Analytic Wronskian of `k` real functions at `x : ℝ`. -/
private noncomputable def analyticWronskian {k : ℕ} (f : Fin k → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k => iteratedDeriv i.val (f j) x).det

/-- Polynomial evaluation is smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
private lemma polynomial_contDiff (p : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => p.eval t) := by
  have heq : (fun t : ℝ => p.eval t) = fun t => ∑ e ∈ p.support, p.coeff e * t ^ e := by
    ext t; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heq]
  exact ContDiff.sum fun e _ => contDiff_const.mul (contDiff_id.pow e)

/-- Iterated polynomial derivative evaluates to `iteratedDeriv`. -/
private lemma eval_iterate_derivative (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    (((Polynomial.derivative' (R := ℝ))^[n] p)).eval x =
      iteratedDeriv n (fun t => p.eval t) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Polynomial.derivative'_apply, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => p.eval t) =
        fun t => (((Polynomial.derivative' (R := ℝ))^[n] p)).eval t :=
      _root_.funext fun t => (ih t).symm
    rw [hfun, ← Polynomial.deriv]

/-- Evaluating `polyWronskian F` at `x` yields `analyticWronskian` of the evaluated functions. -/
private lemma eval_polyWronskian {k : ℕ} (F : Fin k → ℝ[X]) (x : ℝ) :
    (polyWronskian F).eval x = analyticWronskian (fun j t => (F j).eval t) x := by
  change (Polynomial.evalRingHom x)
      (Cslib.ForMathlib.Derivation.wronskian (Polynomial.derivative' (R := ℝ)) F) = _
  rw [Cslib.ForMathlib.Derivation.wronskian, RingHom.map_det]
  congr 1
  ext i j
  simp [Derivation.wronskianMatrix, eval_iterate_derivative]

/-- Scaling all columns of an analytic Wronskian by a smooth function `u` multiplies the Wronskian
by `(u x) ^ k` (via lower-triangular binomial matrix factorization). -/
private lemma analyticWronskian_mul_left {k : ℕ} {u : ℝ → ℝ} {h : Fin k → ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ k u x) (hh : ∀ j, ContDiffAt ℝ k (h j) x) :
    analyticWronskian (fun j t => u t * h j t) x = (u x) ^ k * analyticWronskian h x := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i m =>
    if m.val ≤ i.val then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) u x else 0
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun m j => iteratedDeriv m.val (h j) x
  have hLM : (Matrix.of fun i j : Fin k => iteratedDeriv i.val (fun t => u t * h j t) x) =
      L * M := by
    ext i j
    have hui : ContDiffAt ℝ i.val u x := hu.of_le (by exact_mod_cast i.isLt.le)
    have hhi : ContDiffAt ℝ i.val (h j) x := (hh j).of_le (by exact_mod_cast i.isLt.le)
    rw [Matrix.of_apply, iteratedDeriv_fun_mul hui hhi, Matrix.mul_apply]
    have hrange : (∑ m ∈ Finset.range (i.val + 1),
        (i.val.choose m : ℝ) * iteratedDeriv m u x * iteratedDeriv (i.val - m) (h j) x) =
        ∑ m ∈ Finset.range (i.val + 1),
        (i.val.choose m : ℝ) * iteratedDeriv (i.val - m) u x * iteratedDeriv m (h j) x := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmi : m ≤ i.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hsub : i.val + 1 - 1 - m = i.val - m := by omega
      rw [hsub, Nat.choose_symm hmi, Nat.sub_sub_self hmi]
    rw [hrange]
    have hfin : (∑ m : Fin k, L i m * M m j) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.val ≤ i.val),
          (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) u x *
            iteratedDeriv m.val (h j) x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin k => m.val ≤ i.val)]
      have hzero : (∑ m ∈ Finset.univ.filter (fun m : Fin k => ¬m.val ≤ i.val), L i m * M m j) =
          0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hnot : ¬m.val ≤ i.val := (Finset.mem_filter.1 hm).2
        dsimp only [L]
        rw [Matrix.of_apply, ite_eq_right hnot, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hle : m.val ≤ i.val := (Finset.mem_filter.1 hm).2
      dsimp only [L, M]
      rw [Matrix.of_apply, Matrix.of_apply, ite_eq_left hle]
    rw [hfin]
    refine Finset.sum_bij (fun m hm => ⟨m, by
        have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm); omega⟩) ?_ ?_ ?_ ?_
    · intro m hm
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)⟩
    · intro m₁ _ m₂ _ hEq
      exact congrArg Fin.val hEq
    · intro m hm
      have hle : m.val ≤ i.val := (Finset.mem_filter.1 hm).2
      exact ⟨m.val, Finset.mem_range.2 (by omega), Fin.ext rfl⟩
    · intro m _; rfl
  have hL_tri : L.IsLowerTriangular := by
    intro i m him
    have hnot : ¬m.val ≤ i.val := not_le.2 him
    dsimp only [L]
    rw [Matrix.of_apply, ite_eq_right hnot]
  have hL_det : L.det = (u x) ^ k := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    have hdiag : ∀ i : Fin k, L i i = u x := fun i => by
      dsimp only [L]
      rw [Matrix.of_apply, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, iteratedDeriv_zero]
    simp [hdiag]
  rw [analyticWronskian, hLM, Matrix.det_mul, hL_det]
  rfl

/-- Prepending the constant function `1` reduces the analytic Wronskian to the Wronskian of
derivatives. -/
private lemma analyticWronskian_cons_one {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    analyticWronskian (Fin.cons (fun _ => (1 : ℝ)) h) x =
      analyticWronskian (fun j => deriv (h j)) x := by
  rw [analyticWronskian, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hcol0 : ∀ i : Fin k,
      (Matrix.of fun i' j' : Fin (k + 1) =>
        iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x)
          i.succ 0 = 0 := fun i => by
    rw [Matrix.of_apply, Fin.cons_zero, Fin.val_succ, iteratedDeriv_succ']
    have h1 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ : ℝ => (0 : ℝ) :=
      _root_.funext fun _ => deriv_const _ _
    rw [h1]
    exact iteratedDeriv_const_zero
  have hrest : (∑ i : Fin k, (-1 : ℝ) ^ i.succ.val *
      (Matrix.of fun i' j' : Fin (k + 1) =>
        iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x)
          i.succ 0 *
      ((Matrix.of fun i' j' : Fin (k + 1) =>
        iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x).submatrix
          i.succ.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hcol0 i, mul_zero, zero_mul]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero, iteratedDeriv_zero,
    Fin.succAbove_zero]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, Fin.cons_succ, iteratedDeriv_succ']

/-- `deriv f` is `ContDiffOn ℝ (⊤ : ℕ∞)` on an open set `J` whenever `f` is. -/
private lemma contDiffOn_deriv_of_isOpen {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) J := by
  have hfderiv : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) J :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hJ).1 hf).2
  have happ : ContDiff ℝ (⊤ : ℕ∞) (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ f x) 1) J :=
    happ.comp_contDiffOn hfderiv
  refine hcomp.congr fun x _ => rfl

/-- Quotient-Wronskian identity on an open set `J` where `f 0` is nonvanishing:
`W(f_0, ..., f_{s+1})(x) = f_0(x)^{s+2} * W((f_1/f_0)', ..., (f_{s+1}/f_0)')(x)`. -/
private lemma analyticWronskian_quotient_reduction {k : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {f : Fin (k + 1) → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J)
    (hf0 : ∀ x ∈ J, f 0 x ≠ 0) (s : Fin k) {x : ℝ} (hx : x ∈ J) :
    analyticWronskian (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x =
      (f 0 x) ^ (s.val + 2) *
        analyticWronskian (fun i : Fin (s.val + 1) =>
          deriv (fun t => f ⟨i.val + 1, by omega⟩ t / f 0 t)) x := by
  let q : Fin (s.val + 2) → ℝ → ℝ := fun i t => f ⟨i.val, by omega⟩ t / f 0 t
  have hnhds : J ∈ 𝓝 x := hJ.mem_nhds hx
  have hq_cd : ∀ i : Fin (s.val + 2), ContDiffAt ℝ (s.val + 2 : ℕ) (q i) x := fun i => by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (q i) J := (hf ⟨i.val, by omega⟩).div (hf 0) hf0
    exact (h1.contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
  have hf0_cd : ContDiffAt ℝ (s.val + 2 : ℕ) (f 0) x :=
    ((hf 0).contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
  have hcongr : analyticWronskian (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x =
      analyticWronskian (fun i : Fin (s.val + 2) => fun t => f 0 t * q i t) x := by
    rw [analyticWronskian, analyticWronskian]
    congr 1
    ext r j
    refine Filter.EventuallyEq.iteratedDeriv_eq r.val ?_
    filter_upwards [hnhds] with t ht
    dsimp [q]
    exact (mul_div_cancel₀ _ (hf0 t ht)).symm
  have hq_cons : analyticWronskian q x =
      analyticWronskian (Fin.cons (fun _ => (1 : ℝ))
        (fun i : Fin (s.val + 1) => fun t => f ⟨i.val + 1, by omega⟩ t / f 0 t)) x := by
    rw [analyticWronskian, analyticWronskian]
    congr 1
    ext r j
    refine Filter.EventuallyEq.iteratedDeriv_eq r.val ?_
    refine Fin.cases ?_ ?_ j
    · filter_upwards [hnhds] with t ht
      simp [q, div_self (hf0 t ht)]
    · intro j'
      filter_upwards [hnhds] with t _
      simp [q]
  rw [hcongr, analyticWronskian_mul_left hf0_cd hq_cd, hq_cons, analyticWronskian_cons_one]

/-- Sorting a finite set of reals produces a strictly increasing list. -/
private lemma sort_pairwise_lt (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

/-- Monotonicity of indexing into `S.sort (· ≤ ·)`. -/
private lemma sort_getElem_le_of_le (S : Finset ℝ) {u v : ℕ}
    (hu : u < (S.sort (· ≤ ·)).length) (hv : v < (S.sort (· ≤ ·)).length) (huv : u ≤ v) :
    (S.sort (· ≤ ·))[u]'hu ≤ (S.sort (· ≤ ·))[v]'hv := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 (sort_pairwise_lt S) u v hu hv hlt).le

/-- Derivative of the quotient `(∑ c_i f_i) / f_0` on an open set where `f_0 ≠ 0`. -/
private lemma deriv_quotient_linearComb {k : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {f : Fin (k + 2) → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J)
    (hf0 : ∀ x ∈ J, f 0 x ≠ 0) (c : Fin (k + 2) → ℝ) {x : ℝ} (hx : x ∈ J) :
    deriv (fun t => (∑ i : Fin (k + 2), c i * f i t) / f 0 t) x =
      ∑ j : Fin (k + 1), c j.succ * deriv (fun t => f j.succ t / f 0 t) x := by
  have hnhds : J ∈ 𝓝 x := hJ.mem_nhds hx
  have hq_eq : (fun t => (∑ i : Fin (k + 2), c i * f i t) / f 0 t) =ᶠ[𝓝 x]
      fun t => c 0 + ∑ j : Fin (k + 1), c j.succ * (f j.succ t / f 0 t) := by
    filter_upwards [hnhds] with t ht
    rw [Fin.sum_univ_succ, add_div, mul_div_cancel_right₀ _ (hf0 t ht)]
    sum_ring
  rw [hq_eq.deriv_eq, deriv_const_add']
  have hdiff (j : Fin (k + 1)) : DifferentiableAt ℝ (fun t => f j.succ t / f 0 t) x :=
    (((hf j.succ).div (hf 0) hf0).differentiableOn (by simp) x hx).differentiableAt hnhds
  have hsum : HasDerivAt
      (fun t => ∑ j : Fin (k + 1), c j.succ * (f j.succ t / f 0 t))
      (∑ j : Fin (k + 1), c j.succ * deriv (fun t => f j.succ t / f 0 t) x) x := by
    have h1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((hdiff j).const_mul (c j.succ)).hasDerivAt
    convert h1 using 1
    exact Finset.sum_congr rfl fun j _ => (deriv_const_mul _ (hdiff j)).symm
  exact hsum.deriv

/-- Pólya–Wronskian–Rolle theorem on an open interval `J`: if all leading prefix Wronskians of
smooth functions `f : Fin k → ℝ → ℝ` are nonvanishing on `J`, then any nontrivial linear
combination `∑ c_i f_i` has at most `k - 1` roots in `J`. -/
private lemma card_zeros_le_of_analyticWronskian_ne_zero :
    ∀ {k : ℕ} {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ (f : Fin k → ℝ → ℝ),
        (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J) →
        (∀ s : Fin k, ∀ x ∈ J,
          analyticWronskian (fun i : Fin (s.val + 1) => f ⟨i.val, by omega⟩) x ≠ 0) →
        ∀ (c : Fin k → ℝ), (∃ i, c i ≠ 0) →
        ∀ Z : Finset ℝ, (∀ z ∈ Z, z ∈ J ∧ ∑ i, c i * f i z = 0) →
          Z.card + 1 ≤ k
  | 0, _, _, _, _, _, _, _, ⟨i, _⟩, _, _ => Fin.elim0 i
  | 1, J, _, _, f, _, hW, c, ⟨i0, hi0⟩, Z, hZ => by
    obtain rfl : i0 = 0 := Subsingleton.elim i0 0
    have hZempty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨hzJ, hzeval⟩ := hZ z hz
      rw [Fin.sum_univ_one] at hzeval
      have hf0 : f 0 z ≠ 0 := by
        simpa [analyticWronskian, Matrix.det_fin_one, Matrix.of_apply] using hW 0 z hzJ
      exact mul_ne_zero hi0 hf0 hzeval
    simp [hZempty]
  | k + 2, J, hJopen, hJconn, f, hf, hW, c, hc, Z, hZ => by
    have hf0 : ∀ x ∈ J, f 0 x ≠ 0 := fun x hx h =>
      hW 0 x hx (by simp [analyticWronskian, h]; rfl)
    by_cases htail : ∃ j : Fin (k + 1), c j.succ ≠ 0
    · by_cases hZsmall : Z.card ≤ 1
      · omega
      let g : Fin (k + 1) → ℝ → ℝ := fun j => deriv (fun t => f j.succ t / f 0 t)
      have hg_cd (j : Fin (k + 1)) : ContDiffOn ℝ (⊤ : ℕ∞) (g j) J :=
        contDiffOn_deriv_of_isOpen hJopen ((hf j.succ).div (hf 0) hf0)
      have hg_W (s : Fin (k + 1)) (x : ℝ) (hx : x ∈ J) :
          analyticWronskian (fun i : Fin (s.val + 1) =>
            g ⟨i.val, lt_of_lt_of_le i.isLt s.isLt⟩) x ≠ 0 := by
        have hWs : analyticWronskian (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x ≠ 0 :=
          hW s.succ x hx
        rw [analyticWronskian_quotient_reduction hJopen hf hf0 s hx] at hWs
        exact right_ne_zero_of_mul hWs
      let q : ℝ → ℝ := fun t => (∑ i : Fin (k + 2), c i * f i t) / f 0 t
      have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q J :=
        (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hf i)).div (hf 0) hf0
      have hL_len : (Z.sort (· ≤ ·)).length = Z.card := Finset.length_sort _
      have hL_mem : ∀ z ∈ Z.sort (· ≤ ·), z ∈ Z := fun z hz => (Finset.mem_sort _).1 hz
      have hrolle (t : Fin (Z.card - 1)) :
          ∃ w ∈ Set.Ioo
              ((Z.sort (· ≤ ·))[t.val]'((t.isLt.trans_le (Nat.sub_le _ _)).trans_eq hL_len.symm))
              ((Z.sort (· ≤ ·))[t.val + 1]'((Nat.add_lt_of_lt_sub t.isLt).trans_eq hL_len.symm)),
            w ∈ J ∧ ∑ j : Fin (k + 1), c j.succ * g j w = 0 := by
        have hlt : (Z.sort (· ≤ ·))[t.val]'(by omega) <
            (Z.sort (· ≤ ·))[t.val + 1]'(by omega) :=
          List.pairwise_iff_getElem.1 (sort_pairwise_lt Z) t.val (t.val + 1)
            (by omega) (by omega) (by omega)
        have h1 := hZ _ (hL_mem _ (List.getElem_mem (n := t.val) (by omega)))
        have h2 := hZ _ (hL_mem _ (List.getElem_mem (n := t.val + 1) (by omega)))
        have hIcc_sub := hJconn.out h1.1 h2.1
        obtain ⟨w, hwIoo, hwderiv⟩ := exists_deriv_eq_zero hlt (hq_cd.continuousOn.mono hIcc_sub)
          (by simp [q, h1.2, h2.2])
        have hwJ : w ∈ J := hIcc_sub (Set.Ioo_subset_Icc_self hwIoo)
        exact ⟨w, hwIoo, hwJ, by rwa [← deriv_quotient_linearComb hJopen hf hf0 c hwJ]⟩
      choose w hwIoo hwJ hwzero using hrolle
      have hw_inj : Function.Injective w := fun t₁ t₂ heq => by
        by_contra hne
        wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
        · exact this t₂ t₁ heq.symm (Ne.symm hne) (by omega)
        have hle : (Z.sort (· ≤ ·))[t₁.val + 1]'(by omega) ≤
            (Z.sort (· ≤ ·))[t₂.val]'(by omega) :=
          sort_getElem_le_of_le Z (by omega) (by omega) (by omega)
        linarith [(hwIoo t₁).2, (hwIoo t₂).1]
      have hih := card_zeros_le_of_analyticWronskian_ne_zero hJopen hJconn g hg_cd hg_W
        (fun j => c j.succ) htail (Finset.univ.image w) (fun z hz => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hz
          exact ⟨hwJ t, hwzero t⟩)
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin] at hih
      omega
    · push Not at htail
      have hc0 : c 0 ≠ 0 := by
        rcases hc with ⟨i, hi⟩
        exact Fin.cases (fun h => h) (fun j h => (h (htail j)).elim) i hi
      have hZempty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz => by
        obtain ⟨hzJ, hzeval⟩ := hZ z hz
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by rw [htail j, zero_mul],
          add_zero] at hzeval
        exact mul_ne_zero hc0 (hf0 z hzJ) hzeval
      simp [hZempty]

/-- The `t`-th element of `S.sort (· ≤ ·)` lies strictly below `x` iff
`t < (S.filter (· < x)).card`. -/
private lemma sort_getElem_lt_iff (S : Finset ℝ) (x : ℝ)
    {t : ℕ} (ht : t < (S.sort (· ≤ ·)).length) :
    (S.sort (· ≤ ·))[t]'ht < x ↔ t < (S.filter (· < x)).card := by
  have hL_len : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hL_mem : ∀ y ∈ S.sort (· ≤ ·), y ∈ S := fun y hy => (Finset.mem_sort _).1 hy
  let f : ℕ → ℝ := fun u => if hu : u < (S.sort (· ≤ ·)).length then (S.sort (· ≤ ·))[u]'hu else 0
  have hinj : Set.InjOn f (Finset.range (S.sort (· ≤ ·)).length) := fun u₁ hu₁ u₂ hu₂ heq => by
    have h1 := Finset.mem_range.1 hu₁; have h2 := Finset.mem_range.1 hu₂
    simp only [f, h1, h2, ↓reduceDIte] at heq
    by_contra hne
    wlog h12 : u₁ < u₂ generalizing u₁ u₂
    · exact this u₂ hu₂ u₁ hu₁ h2 h1 heq.symm (Ne.symm hne) (by omega)
    exact (List.pairwise_iff_getElem.1 (sort_pairwise_lt S) u₁ u₂ h1 h2 h12).ne heq
  constructor
  · intro hlt
    have hsub : (Finset.range (t + 1)).image f ⊆ S.filter (· < x) := fun y hy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      have hut : u ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
      have huL : u < (S.sort (· ≤ ·)).length := by omega
      simp only [f, huL, ↓reduceDIte]
      refine Finset.mem_filter.2 ⟨hL_mem _ (List.getElem_mem _), ?_⟩
      exact lt_of_le_of_lt (sort_getElem_le_of_le S huL ht hut) hlt
    have hcard : t + 1 ≤ (S.filter (· < x)).card := by
      calc t + 1 = (Finset.range (t + 1)).card := by simp
        _ = ((Finset.range (t + 1)).image f).card :=
          (Finset.card_image_of_injOn (hinj.mono (Finset.range_mono (by omega)))).symm
        _ ≤ (S.filter (· < x)).card := Finset.card_le_card hsub
    omega
  · intro htj
    by_contra hge
    have hsub : S.filter (· < x) ⊆ (Finset.range t).image f := fun y hy => by
      obtain ⟨u, hu, rfl⟩ :=
        List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_filter.1 hy).1)
      have hut : u < t := by
        by_contra hnot
        have := sort_getElem_le_of_le S ht hu (not_lt.1 hnot)
        linarith [(Finset.mem_filter.1 hy).2, not_lt.1 hge]
      exact Finset.mem_image.2 ⟨u, Finset.mem_range.2 hut, by simp only [f, hu, ↓reduceDIte]⟩
    have hle := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_range t))
    omega

/-- Splitting `(0, ∞) \ S` into `S.card + 1` open intervals: if a nonzero polynomial `f` has at
most `b` roots in every open interval inside `Set.Ioi 0 \ S`, then
`posRootsCard f ≤ (S.card + 1) * b + S.card`. -/
private lemma posRootsCard_le_of_interval_bound {f : ℝ[X]} (hf : f ≠ 0)
    (S : Finset ℝ) (hSpos : ∀ y ∈ S, 0 < y) (b : ℕ)
    (hb : ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J ⊆ Set.Ioi (0 : ℝ) →
      (∀ y ∈ S, y ∉ J) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, z ∈ J ∧ f.eval z = 0) → Z.card ≤ b) :
    posRootsCard f ≤ (S.card + 1) * b + S.card := by
  have hL_len : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hL_mem : ∀ y ∈ S.sort (· ≤ ·), y ∈ S := fun y hy => (Finset.mem_sort _).1 hy
  let R : Finset ℝ := posRoots f \ S
  let bucket (j : Fin (S.card + 1)) : Finset ℝ :=
    R.filter (fun x => (S.filter (· < x)).card = j.val)
  have hbucket_le (j : Fin (S.card + 1)) : (bucket j).card ≤ b := by
    let lo : ℝ := if h : 0 < j.val then (S.sort (· ≤ ·))[j.val - 1]'(by omega) else 0
    have hlo_nonneg : 0 ≤ lo := by
      dsimp [lo]; split_ifs with h
      · exact (hSpos _ (hL_mem _ (List.getElem_mem _))).le
      · exact le_rfl
    have hlo_lt : ∀ x ∈ bucket j, lo < x ∧ f.eval x = 0 := fun x hx => by
      have hxR := (Finset.mem_filter.1 hx).1
      have hcard := (Finset.mem_filter.1 hx).2
      obtain ⟨hx0, hxeval⟩ := (mem_posRoots hf).1 (Finset.mem_sdiff.1 hxR).1
      refine ⟨?_, hxeval⟩
      dsimp [lo]; split_ifs with hpos
      · exact (sort_getElem_lt_iff S x (by omega)).2 (by omega)
      · exact hx0
    have hlo_ge_lt (u : ℕ) (hu : u < (S.sort (· ≤ ·)).length) (huj : u < j.val) :
        (S.sort (· ≤ ·))[u]'hu ≤ lo := by
      have hpos : 0 < j.val := by omega
      simp only [lo, hpos, ↓reduceDIte]
      exact sort_getElem_le_of_le S hu (by omega) (by omega)
    by_cases hj : j.val < S.card
    · let hi : ℝ := (S.sort (· ≤ ·))[j.val]'(by omega)
      refine hb (Set.Ioo lo hi) isOpen_Ioo Set.ordConnected_Ioo
        (fun x hx => lt_of_le_of_lt hlo_nonneg hx.1) (fun y hyS hyJ => ?_) (bucket j)
        (fun x hx => ?_)
      · obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hyS)
        by_cases huj : u < j.val
        · linarith [hlo_ge_lt u hu huj, hyJ.1]
        · have hle : hi ≤ (S.sort (· ≤ ·))[u]'hu :=
            sort_getElem_le_of_le S (by omega) hu (by omega)
          linarith [hle, hyJ.2]
      · have hxR := (Finset.mem_filter.1 hx).1
        have hnotlt : ¬ hi < x := fun h => by
          have := (sort_getElem_lt_iff S x (by omega)).1 h
          have := (Finset.mem_filter.1 hx).2
          omega
        have hne : x ≠ hi := fun h =>
          (Finset.mem_sdiff.1 hxR).2 (h ▸ hL_mem _ (List.getElem_mem _))
        exact ⟨⟨(hlo_lt x hx).1, lt_of_le_of_ne (not_lt.1 hnotlt) hne⟩, (hlo_lt x hx).2⟩
    · refine hb (Set.Ioi lo) isOpen_Ioi Set.ordConnected_Ioi
        (fun x hx => lt_of_le_of_lt hlo_nonneg hx) (fun y hyS hyJ => ?_) (bucket j) hlo_lt
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 hyS)
      linarith [hlo_ge_lt u hu (by omega), Set.mem_Ioi.1 hyJ]
  have hR_le : R.card ≤ (S.card + 1) * b := by
    calc R.card = (Finset.univ.biUnion bucket).card := by
          congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
          exact ⟨fun hx => ⟨⟨_, Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩,
            hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
      _ = ∑ j : Fin (S.card + 1), (bucket j).card := Finset.card_biUnion fun j₁ _ j₂ _ hne =>
          Finset.disjoint_filter.2 fun x _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
      _ ≤ ∑ _j : Fin (S.card + 1), b := Finset.sum_le_sum fun j _ => hbucket_le j
      _ = (S.card + 1) * b := by simp
  have hsplit : posRoots f ⊆ R ∪ S := fun x hx =>
    if hxS : x ∈ S then Finset.mem_union_right _ hxS
    else Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxS⟩)
  exact ((Finset.card_le_card hsplit).trans (Finset.card_union_le R S)).trans
    (Nat.add_le_add_right hR_le S.card)

/-- Internal form of the KPT Wronskian–Rolle bound parameterized directly by a finite set `S`
covering all positive roots of the prefix Wronskians. -/
private lemma posRootsCard_linearComb_le_of_wronskian_cover {k : ℕ} (hk : 1 ≤ k)
    (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hW : ∀ s : Fin k, prefixWronskian F s ≠ 0)
    (hc : ∃ i, c i ≠ 0)
    (S : Finset ℝ) (hSpos : ∀ y ∈ S, 0 < y)
    (hScover : ∀ s : Fin k, posRoots (prefixWronskian F s) ⊆ S) :
    posRootsCard (∑ i, C (c i) * F i) ≤ k * (1 + S.card) - 1 := by
  let f : ℝ[X] := ∑ i, C (c i) * F i
  by_cases hf : f = 0
  · simp [f, hf]
  have hbound := posRootsCard_le_of_interval_bound hf S hSpos (k - 1) (by
    intro J hJopen hJconn hJpos hJavoid Z hZ
    have hW_ne : ∀ s : Fin k, ∀ x ∈ J,
        analyticWronskian
          (fun i : Fin (s.val + 1) => fun t => (F ⟨i.val, by omega⟩).eval t) x ≠ 0 := by
      intro s x hxJ h0
      rw [← eval_polyWronskian] at h0
      have hxpos : 0 < x := hJpos hxJ
      have hxS : x ∈ S := hScover s ((mem_posRoots (hW s)).2 ⟨hxpos, h0⟩)
      exact hJavoid x hxS hxJ
    have hZ_eval : ∀ z ∈ Z, z ∈ J ∧ ∑ i : Fin k, c i * (F i).eval z = 0 := fun z hz => by
      obtain ⟨hzJ, hzeval⟩ := hZ z hz
      refine ⟨hzJ, ?_⟩
      change (Polynomial.evalRingHom z) f = 0 at hzeval
      simpa only [f, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C] using hzeval
    have hle := card_zeros_le_of_analyticWronskian_ne_zero hJopen hJconn
      (fun j t => (F j).eval t) (fun j => (polynomial_contDiff (F j)).contDiffOn)
      hW_ne c hc Z hZ_eval
    omega)
  have hident : (S.card + 1) * (k - 1) + S.card = k * (1 + S.card) - 1 := by
    cases k with
    | zero => omega
    | succ k' =>
      have : (S.card + 1) * k' + S.card = (k' + 1) * (1 + S.card) - 1 := by
        have h1 : (k' + 1) * (1 + S.card) = (S.card + 1) * k' + S.card + 1 := by ring
        omega
      simpa using this
  exact hbound.trans_eq hident

/-- Koiran–Portier–Tavenas Wronskian–Rolle positive root bound [KoiranPortierTavenas2015]:
if every leading prefix Wronskian `W_s = prefixWronskian F s` is nonzero, then every nontrivial
linear combination `∑ c_i F_i` satisfies
`posRootsCard (∑ i, C (c i) * F i) ≤ k * (1 + ∑ s, posRootsCard (prefixWronskian F s)) - 1`. -/
theorem posRootsCard_linearComb_le_of_wronskian {k : ℕ}
    (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hW : ∀ s : Fin k, prefixWronskian F s ≠ 0)
    (hc : ∃ i, c i ≠ 0) :
    posRootsCard (∑ i, C (c i) * F i) ≤
      k * (1 + ∑ s : Fin k, posRootsCard (prefixWronskian F s)) - 1 := by
  have hk : 1 ≤ k := by
    obtain ⟨i, _⟩ := hc
    exact Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  let S : Finset ℝ := Finset.univ.biUnion fun s : Fin k => posRoots (prefixWronskian F s)
  have hSpos : ∀ y ∈ S, 0 < y := fun y hy => by
    obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.1 hy
    exact ((mem_posRoots (hW s)).1 hys).1
  have hScover : ∀ s : Fin k, posRoots (prefixWronskian F s) ⊆ S :=
    fun s => Finset.subset_biUnion_of_mem (fun s : Fin k => posRoots (prefixWronskian F s))
      (Finset.mem_univ s)
  have hScard : S.card ≤ ∑ s : Fin k, posRootsCard (prefixWronskian F s) :=
    Finset.card_biUnion_le
  have hcore := posRootsCard_linearComb_le_of_wronskian_cover hk F c hW hc S hSpos hScover
  exact hcore.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_left hScard 1)) 1)

/-- Corollary of the KPT Wronskian–Rolle bound [KoiranPortierTavenas2015] for `ℝ`-linearly
independent families, obtaining nonvanishing prefix Wronskians directly from
`Derivation.wronskian_ne_zero`. -/
theorem posRootsCard_linearComb_le_of_linearIndependent {k : ℕ}
    {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F) (c : Fin k → ℝ) (hc : ∃ i, c i ≠ 0) :
    posRootsCard (∑ i, C (c i) * F i) ≤
      k * (1 + ∑ s : Fin k, posRootsCard (prefixWronskian F s)) - 1 :=
  posRootsCard_linearComb_le_of_wronskian F c (prefixWronskian_ne_zero hF) hc

/-! ### Bounded Distinct Sparse Factors Real-`τ` Bound -/

/-- Factoring powers out of the `i`-th derivative of a power product `∏ ν, h ν ^ α ν`,
with explicit exponent-independent support bound `≤ ((u + 1) * r ^ u) ^ i`. -/
private lemma iterate_derivative_prod_pow_factor {u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r) (α : Fin u → ℕ) :
    ∀ i : ℕ, ∃ Q : ℝ[X],
      (Polynomial.derivative' (R := ℝ))^[i] (∏ ν : Fin u, h ν ^ α ν) =
        (∏ ν : Fin u, h ν ^ (α ν - i)) * Q ∧
      Q.support.card ≤ ((u + 1) * r ^ u) ^ i
  | 0 => ⟨1, by simp, by simpa using support_one_card_le⟩
  | i + 1 => by
    obtain ⟨Q, hQ_eq, hQ_supp⟩ := iterate_derivative_prod_pow_factor hr h hh α i
    let e (ν : Fin u) : ℕ := if i < α ν then 1 else 0
    have hpow_split (ν : Fin u) : h ν ^ (α ν - i) = h ν ^ (α ν - (i + 1)) * h ν ^ e ν := by
      rw [← pow_add]
      congr 1
      dsimp [e]
      split_ifs <;> omega
    have hhe_supp (ν : Fin u) : (h ν ^ e ν).support.card ≤ r := by
      dsimp [e]
      split_ifs
      · simpa using hh ν
      · simpa using support_one_card_le.trans hr
    have hprod_split (s : Finset (Fin u)) : (∏ ν ∈ s, h ν ^ (α ν - i)) =
        (∏ ν ∈ s, h ν ^ (α ν - (i + 1))) * (∏ ν ∈ s, h ν ^ e ν) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ν _ => hpow_split ν
    have hprod_supp (s : Finset (Fin u)) : (∏ ν ∈ s, h ν ^ e ν).support.card ≤ r ^ s.card := by
      calc (∏ ν ∈ s, h ν ^ e ν).support.card
          ≤ ∏ ν ∈ s, (h ν ^ e ν).support.card := support_prod_card_le _ _
        _ ≤ ∏ _ν ∈ s, r := Finset.prod_le_prod fun ν _ => hhe_supp ν
        _ = r ^ s.card := by simp
    let Q1 : ℝ[X] := ∑ μ : Fin u,
      C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) * (h μ).derivative * Q
    let Q2 : ℝ[X] := (∏ ν : Fin u, h ν ^ e ν) * Q.derivative
    refine ⟨Q1 + Q2, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Polynomial.derivative'_apply, hQ_eq,
        Polynomial.derivative_mul, mul_add]
      congr 1
      · rw [Polynomial.derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        by_cases hμ : i < α μ
        · rw [Polynomial.derivative_pow, show α μ - i - 1 = α μ - (i + 1) by omega,
            hprod_split (Finset.univ.erase μ),
            ← Finset.mul_prod_erase Finset.univ
              (fun ν => h ν ^ (α ν - (i + 1))) (Finset.mem_univ μ)]
          ring
        · simp [show α μ - i = 0 by omega]
      · rw [hprod_split Finset.univ, mul_assoc]
    · have hQ1_supp : Q1.support.card ≤ u * r ^ u * Q.support.card := by
        calc Q1.support.card
            ≤ ∑ μ : Fin u, (C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) *
                (h μ).derivative * Q).support.card := support_sum_card_le _ _
          _ ≤ ∑ _μ : Fin u, (r ^ u * Q.support.card) := Finset.sum_le_sum fun μ _ => by
              have h3 := hprod_supp (Finset.univ.erase μ)
              rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ,
                Fintype.card_fin] at h3
              have h234 : ((C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν)) *
                  (h μ).derivative).support.card ≤ r ^ u :=
                (Polynomial.card_support_mul_le.trans <| Nat.mul_le_mul
                  ((support_C_mul_card_le _ _).trans h3)
                  ((support_derivative_card_le _).trans (hh μ))).trans_eq <| by
                    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos μ).ne')]
              exact Polynomial.card_support_mul_le.trans (Nat.mul_le_mul_right _ h234)
          _ = u * r ^ u * Q.support.card := by simp [mul_assoc]
      have hQ2_supp : Q2.support.card ≤ r ^ u * Q.support.card :=
        Polynomial.card_support_mul_le.trans <| Nat.mul_le_mul
          (by simpa using hprod_supp Finset.univ) (support_derivative_card_le Q)
      calc (Q1 + Q2).support.card ≤ Q1.support.card + Q2.support.card := support_add_card_le Q1 Q2
        _ ≤ u * r ^ u * Q.support.card + r ^ u * Q.support.card := Nat.add_le_add hQ1_supp hQ2_supp
        _ = (u + 1) * r ^ u * Q.support.card := by ring
        _ ≤ (u + 1) * r ^ u * ((u + 1) * r ^ u) ^ i := Nat.mul_le_mul_left _ hQ_supp
        _ = ((u + 1) * r ^ u) ^ (i + 1) := by rw [pow_succ']

/-- Factoring common base-factor powers out of `polyWronskian` for `s` power products of `u`
distinct `r`-sparse polynomials, leaving a residual factor `R` whose support cardinality is
bounded solely in terms of `(s, u, r)` (independent of all exponents `α`). -/
private lemma polyWronskian_prod_pow_factor {s u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r) (α : Fin s → Fin u → ℕ) :
    ∃ R : ℝ[X],
      polyWronskian (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
        (∏ j : Fin s, ∏ ν : Fin u, h ν ^ (α j ν - (s - 1))) * R ∧
      R.support.card ≤
        s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
  choose Q hQ_eq hQ_supp using fun (i j : Fin s) =>
    iterate_derivative_prod_pow_factor hr h hh (α j) i.val
  let d (i j : Fin s) (ν : Fin u) : ℕ := (α j ν - i.val) - (α j ν - (s - 1))
  let M : Matrix (Fin s) (Fin s) ℝ[X] := Matrix.of fun i j =>
    (∏ ν : Fin u, h ν ^ d i j ν) * Q i j
  let colFac (j : Fin s) : ℝ[X] := ∏ ν : Fin u, h ν ^ (α j ν - (s - 1))
  have hW_eq : polyWronskian (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
      (∏ j : Fin s, colFac j) * M.det := by
    rw [polyWronskian, Cslib.ForMathlib.Derivation.wronskian, ← Matrix.det_mul_row]
    congr 1; refine Matrix.ext fun i j => ?_
    simp only [Derivation.wronskianMatrix, Matrix.of_apply, hQ_eq i j, colFac, M, ← mul_assoc]
    refine congrArg (· * Q i j) ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => by
      rw [← pow_add]; congr 1; dsimp [d]; have := i.isLt; omega
  have hM_entry_supp (i j : Fin s) :
      (M i j).support.card ≤ (u + 1) ^ i.val * r ^ (u * (s - 1)) := by
    have hprod_d : (∏ ν : Fin u, h ν ^ d i j ν).support.card ≤ r ^ (u * ((s - 1) - i.val)) := by
      calc (∏ ν : Fin u, h ν ^ d i j ν).support.card
          ≤ ∏ ν : Fin u, (h ν ^ d i j ν).support.card := support_prod_card_le _ _
        _ ≤ ∏ _ν : Fin u, r ^ ((s - 1) - i.val) := Finset.prod_le_prod fun ν _ =>
            (support_pow_card_le (h ν) _).trans
              ((Nat.pow_le_pow_left (hh ν) _).trans (Nat.pow_le_pow_right hr (by dsimp [d]; omega)))
        _ = r ^ (u * ((s - 1) - i.val)) := by simp [← pow_mul, mul_comm]
    have hQ_s : (Q i j).support.card ≤ (u + 1) ^ i.val * r ^ (u * i.val) := by
      simpa [mul_pow, pow_mul] using hQ_supp i j
    have hadd_exp : u * ((s - 1) - i.val) + u * i.val = u * (s - 1) := by
      have hi : i.val ≤ s - 1 := by omega
      rw [← mul_add, Nat.sub_add_cancel hi]
    calc (M i j).support.card
        ≤ (∏ ν : Fin u, h ν ^ d i j ν).support.card * (Q i j).support.card :=
          Polynomial.card_support_mul_le
      _ ≤ r ^ (u * ((s - 1) - i.val)) * ((u + 1) ^ i.val * r ^ (u * i.val)) :=
          Nat.mul_le_mul hprod_d hQ_s
      _ = (u + 1) ^ i.val * (r ^ (u * ((s - 1) - i.val)) * r ^ (u * i.val)) := by ring
      _ = (u + 1) ^ i.val * r ^ (u * (s - 1)) := by rw [← pow_add, hadd_exp]
  have hsum_fin : (∑ i : Fin s, i.val) = s * (s - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) s, Finset.sum_range_id]
  refine ⟨M.det, hW_eq, ?_⟩
  rw [Matrix.det_apply']
  calc (∑ σ : Equiv.Perm (Fin s),
          (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i)).support.card
      ≤ ∑ σ : Equiv.Perm (Fin s),
          (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i).support.card :=
        support_sum_card_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s),
          ((u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1))) := Finset.sum_le_sum fun σ _ => by
        have hsmul : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i).support.card ≤
            (∏ i : Fin s, M (σ i) i).support.card := by
          rw [show ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) by simp]
          exact support_C_mul_card_le _ _
        refine hsmul.trans <| (support_prod_card_le _ _).trans ?_
        calc ∏ i : Fin s, (M (σ i) i).support.card
            ≤ ∏ i : Fin s, ((u + 1) ^ (σ i).val * r ^ (u * (s - 1))) :=
              Finset.prod_le_prod fun i _ => hM_entry_supp (σ i) i
          _ = (u + 1) ^ (∑ i : Fin s, (σ i).val) * (r ^ (u * (s - 1))) ^ s := by
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
          _ = (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
              rw [Equiv.sum_comp σ (fun i : Fin s => i.val), hsum_fin, ← pow_mul]; congr 2; ring
    _ = s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
        simp [Fintype.card_perm, mul_assoc]

/-- Explicit exponent-independent upper bound on positive roots of a `k`-term linear combination of
power products of `u` distinct `r`-sparse polynomials. -/
@[expose] def boundedFactorPosBound (k u r : ℕ) : ℕ :=
  k * (1 + u * (r - 1) +
    ∑ s ∈ Finset.Icc 1 k,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) - 1

/-- Explicit exponent-independent upper bound on distinct real roots of a `k`-term linear
combination of power products of `u` distinct `r`-sparse polynomials. -/
@[expose] def boundedFactorRealBound (k u r : ℕ) : ℕ :=
  2 * boundedFactorPosBound k u r + 1

/-- `boundedFactorPosBound` is monotone in the top fan-in `k`. -/
theorem boundedFactorPosBound_mono_k {k₁ k₂ u r : ℕ} (hk : k₁ ≤ k₂) :
    boundedFactorPosBound k₁ u r ≤ boundedFactorPosBound k₂ u r := by
  unfold boundedFactorPosBound
  have hsum : (∑ s ∈ Finset.Icc 1 k₁,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) ≤
      ∑ s ∈ Finset.Icc 1 k₂,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hk)
  exact Nat.sub_le_sub_right (Nat.mul_le_mul hk (Nat.add_le_add_left hsum _)) 1

/-- Extracting a minimal (hence `ℝ`-linearly independent) subcollection spanning a nonzero linear
combination `f = ∑ i, C (c i) * F i`. -/
private lemma exists_linearIndependent_subcomb {k : ℕ} (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * F i ≠ 0) :
    ∃ (k' : ℕ) (ι : Fin k' → Fin k) (c' : Fin k' → ℝ),
      1 ≤ k' ∧ k' ≤ k ∧ LinearIndependent ℝ (F ∘ ι) ∧ (∃ j, c' j ≠ 0) ∧
      ∑ i : Fin k, C (c i) * F i = ∑ j : Fin k', C (c' j) * F (ι j) := by
  classical
  let f : ℝ[X] := ∑ i : Fin k, C (c i) * F i
  let P (n : ℕ) : Prop := ∃ S : Finset (Fin k), S.card = n ∧
    ∃ d : Fin k → ℝ, f = ∑ i ∈ S, C (d i) * F i
  have hP : ∃ n, P n := ⟨k, Finset.univ, by simp, c, rfl⟩
  set m : ℕ := Nat.find hP with hm_def
  obtain ⟨S, hScard, d, hfS⟩ := Nat.find_spec hP
  rw [← hm_def] at hScard
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hS0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
    exact hf (hfS.trans (by simp [hS0]))
  have hm_le : m ≤ k := by
    rw [← hScard]
    exact (Finset.card_le_univ S).trans (by simp)
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let ι (j : Fin m) : Fin k := (e j).val
  let c' (j : Fin m) : ℝ := d (ι j)
  have hf_eq : f = ∑ j : Fin m, C (c' j) * F (ι j) := by
    rw [hfS, ← Finset.sum_coe_sort S (fun i => C (d i) * F i)]
    exact (Fintype.sum_equiv e _ (fun x : S => C (d x.val) * F x.val) fun _ => rfl).symm
  have hli : LinearIndependent ℝ (F ∘ ι) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, g j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne hall
    let i₀ : Fin k := ι j₀
    have hS_dep : ∑ i ∈ S, C (if h : i ∈ S then g (e.symm ⟨i, h⟩) else 0) * F i = 0 := by
      rw [← Finset.sum_coe_sort S,
        ← Fintype.sum_equiv e (fun j => C (g j) * F (ι j))
          (fun x : S => C (if h : x.val ∈ S then g (e.symm ⟨x.val, h⟩) else 0) * F x.val)
          (fun j => by simp [ι])]
      simpa only [Function.comp_apply, Polynomial.smul_eq_C_mul] using hg
    let gS (i : Fin k) : ℝ := if h : i ∈ S then g (e.symm ⟨i, h⟩) else 0
    have hgS₀ : gS i₀ = g j₀ := by simp [gS, i₀, ι]
    have hFi₀ : F i₀ = -(∑ i ∈ S.erase i₀, C (gS i / g j₀) * F i) := by
      have hsplit := (Finset.add_sum_erase S (fun i => C (gS i) * F i) (e j₀).property).trans hS_dep
      have h1 : C (g j₀) * F i₀ = -(∑ i ∈ S.erase i₀, C (gS i) * F i) :=
        hgS₀ ▸ eq_neg_of_add_eq_zero_left hsplit
      calc F i₀ = C (g j₀)⁻¹ * (C (g j₀) * F i₀) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hj₀, map_one, one_mul]
        _ = -(∑ i ∈ S.erase i₀, C (gS i / g j₀) * F i) := by
            sum_ring [h1, div_eq_inv_mul, map_mul]
    let d' (i : Fin k) : ℝ := d i - d i₀ * (gS i / g j₀)
    have hf_smaller : f = ∑ i ∈ S.erase i₀, C (d' i) * F i := by
      rw [hfS, ← Finset.add_sum_erase S _ (e j₀).property, hFi₀]
      sum_ring [d', map_sub, map_mul]
    exact Nat.find_min hP (by rw [Finset.card_erase_of_mem (e j₀).property, hScard]; omega)
      ⟨S.erase i₀, rfl, d', hf_smaller⟩
  have hc'_ne : ∃ j, c' j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (hf_eq.trans (Finset.sum_eq_zero fun j _ => by simp [hall j]))
  exact ⟨m, ι, c', hm_pos, hm_le, hli, hc'_ne, hf_eq⟩

/-- Degenerate `r = 0` case: when every base polynomial `h ν = 0`, any linear combination of
power products is a constant polynomial, hence has `0` positive roots. -/
private lemma posRootsCard_eq_zero_of_support_zero {k u : ℕ}
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ 0)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ) :
    posRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) = 0 := by
  have hh0 : ∀ ν, h ν = 0 := fun ν =>
    Polynomial.support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hh ν)))
  have hprod_C : ∀ i : Fin k, ∃ a : ℝ, (∏ ν : Fin u, h ν ^ α i ν) = C a := fun i => by
    by_cases hall : ∀ ν : Fin u, α i ν = 0
    · exact ⟨1, by simp [hall]⟩
    · push Not at hall
      obtain ⟨ν, hν⟩ := hall
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ ν) (by rw [hh0 ν, zero_pow hν])
  choose a ha using hprod_C
  have hf_C : (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) = C (∑ i : Fin k, c i * a i) := by
    simp_rw [ha, ← map_mul, ← map_sum]
  rw [hf_C, posRootsCard, posRoots, Polynomial.roots_C]
  simp

/-- Positive-root covering bound for factored prefix Wronskians `W_s = base_powers * R_s`. -/
private lemma posRoots_prefixWronskian_subset_union {k' u : ℕ}
    (h : Fin u → ℝ[X]) (α' : Fin k' → Fin u → ℕ) (R : Fin k' → ℝ[X])
    (hW_ne : ∀ s : Fin k',
      prefixWronskian (fun j : Fin k' => ∏ ν : Fin u, h ν ^ α' j ν) s ≠ 0)
    (hR_eq : ∀ s : Fin k',
      prefixWronskian (fun j : Fin k' => ∏ ν : Fin u, h ν ^ α' j ν) s =
        (∏ j : Fin (s.val + 1), ∏ ν : Fin u, h ν ^ (α' ⟨j.val, by omega⟩ ν - s.val)) * R s)
    (s : Fin k') :
    posRoots (prefixWronskian (fun j : Fin k' => ∏ ν : Fin u, h ν ^ α' j ν) s) ⊆
      (Finset.univ.biUnion fun ν : Fin u => posRoots (h ν)) ∪
        (Finset.univ.biUnion fun t : Fin k' => posRoots (R t)) := by
  intro x hx
  obtain ⟨hxpos, hxeval⟩ := (mem_posRoots (hW_ne s)).1 hx
  have hRs_ne : R s ≠ 0 := right_ne_zero_of_mul (hR_eq s ▸ hW_ne s)
  rw [hR_eq s, Polynomial.eval_mul, mul_eq_zero] at hxeval
  rcases hxeval with hbase | hR0
  · refine Finset.mem_union_left _ ?_
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hbase
    obtain ⟨j, _, hj0⟩ := hbase
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hj0
    obtain ⟨ν, _, hν0⟩ := hj0
    rw [Polynomial.eval_pow, pow_eq_zero_iff'] at hν0
    have hν_ne : h ν ≠ 0 := fun h0 => hW_ne s <| by
      rw [hR_eq s]
      refine mul_eq_zero_of_left ?_ _
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ ν) ?_
      rw [h0, zero_pow hν0.2]
    exact Finset.mem_biUnion.2 ⟨ν, Finset.mem_univ ν, (mem_posRoots hν_ne).2 ⟨hxpos, hν0.1⟩⟩
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ s, (mem_posRoots hRs_ne).2 ⟨hxpos, hR0⟩⟩)

/-- Coarser distinct-positive-root step toward [KoiranPortierTavenas2015] Theorem 12 (via the
Theorem 8 Wronskian route rather than Theorem 9; the sharper multiplicity bound is tracked in
#13394): any nonzero linear combination `∑_{i=1}^k c_i ∏_{ν=1}^u h_ν^{α_{i,ν}}` with `r`-sparse
base factors `h_ν` has at most `boundedFactorPosBound k u r` distinct positive real roots,
**completely independent of the exponents `α`**. -/
theorem posRootsCard_le_of_boundedDistinctSparseFactors {k u r : ℕ}
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν ≠ 0) :
    posRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) ≤
      boundedFactorPosBound k u r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [posRootsCard_eq_zero_of_support_zero h hh α c]
    exact Nat.zero_le _
  let F : Fin k → ℝ[X] := fun i => ∏ ν : Fin u, h ν ^ α i ν
  obtain ⟨k', ι, c', hk'_pos, hk'_le, hli, hc'_ne, hf_eq⟩ :=
    exists_linearIndependent_subcomb F c hf
  let F' : Fin k' → ℝ[X] := F ∘ ι
  have hW_ne : ∀ s : Fin k', prefixWronskian F' s ≠ 0 := prefixWronskian_ne_zero hli
  have hfac : ∀ s : Fin k', ∃ R : ℝ[X],
      prefixWronskian F' s =
        (∏ j : Fin (s.val + 1), ∏ ν : Fin u, h ν ^ (α (ι ⟨j.val, by omega⟩) ν - s.val)) * R ∧
      R.support.card ≤
        (s.val + 1).factorial * (u + 1) ^ ((s.val + 1) * s.val / 2) *
          r ^ (u * (s.val + 1) * s.val) := fun s => by
    simpa [prefixWronskian, F', F] using
      polyWronskian_prod_pow_factor hr h hh (fun j : Fin (s.val + 1) => α (ι ⟨j.val, by omega⟩))
  choose R hR_eq hR_supp using hfac
  let S_h : Finset ℝ := Finset.univ.biUnion fun ν : Fin u => posRoots (h ν)
  let S_R : Finset ℝ := Finset.univ.biUnion fun s : Fin k' => posRoots (R s)
  let S : Finset ℝ := S_h ∪ S_R
  have hSpos : ∀ y ∈ S, 0 < y := fun y hy => by
    rcases Finset.mem_union.1 hy with hyh | hyR
    · obtain ⟨ν, _, hyν⟩ := Finset.mem_biUnion.1 hyh
      exact (Finset.mem_filter.1 hyν).2
    · obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.1 hyR
      exact (Finset.mem_filter.1 hys).2
  have hScover : ∀ s : Fin k', posRoots (prefixWronskian F' s) ⊆ S :=
    posRoots_prefixWronskian_subset_union h (fun j => α (ι j)) R hW_ne hR_eq
  have hSh_card : S_h.card ≤ u * (r - 1) := by
    calc S_h.card ≤ ∑ ν : Fin u, posRootsCard (h ν) := Finset.card_biUnion_le
      _ ≤ ∑ _ν : Fin u, (r - 1) := Finset.sum_le_sum fun ν _ =>
          (posRootsCard_le_support_card_sub_one (h ν)).trans (Nat.sub_le_sub_right (hh ν) 1)
      _ = u * (r - 1) := by simp
  have hSR_card : S_R.card ≤ ∑ s ∈ Finset.Icc 1 k',
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) := by
    calc S_R.card ≤ ∑ s : Fin k', posRootsCard (R s) := Finset.card_biUnion_le
      _ ≤ ∑ s : Fin k', ((s.val + 1).factorial * (u + 1) ^ ((s.val + 1) * s.val / 2) *
            r ^ (u * (s.val + 1) * s.val) - 1) := Finset.sum_le_sum fun s _ =>
          (posRootsCard_le_support_card_sub_one (R s)).trans (Nat.sub_le_sub_right (hR_supp s) 1)
      _ = ∑ s ∈ Finset.Icc 1 k',
            (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) := by
        refine Finset.sum_bij (fun s _ => s.val + 1) ?_ ?_ ?_ ?_
        · intro s _; simp only [Finset.mem_Icc]; omega
        · intro s₁ _ s₂ _ heq; exact Fin.ext (by omega)
        · intro t ht
          simp only [Finset.mem_Icc] at ht
          exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro s _; simp
  have hS_card : S.card ≤ u * (r - 1) + ∑ s ∈ Finset.Icc 1 k',
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) :=
    (Finset.card_union_le S_h S_R).trans (Nat.add_le_add hSh_card hSR_card)
  have hcore := posRootsCard_linearComb_le_of_wronskian_cover hk'_pos F' c' hW_ne hc'_ne S
    hSpos hScover
  have hle_k' : posRootsCard (∑ i : Fin k, C (c i) * F i) ≤ boundedFactorPosBound k' u r := by
    rw [hf_eq]
    refine hcore.trans ?_
    unfold boundedFactorPosBound
    have hmul : k' * (1 + S.card) ≤ k' * (1 + u * (r - 1) +
        ∑ s ∈ Finset.Icc 1 k',
          (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) := by
      refine Nat.mul_le_mul_left k' ?_
      omega
    exact Nat.sub_le_sub_right hmul 1
  exact hle_k'.trans (boundedFactorPosBound_mono_k hk'_le)

/-- Coarser distinct-real-root step toward [KoiranPortierTavenas2015] Theorem 12 (via the
Theorem 8 Wronskian route, bounding `roots.toFinset.card` rather than roots with multiplicity; the
sharper Theorem 9/12 bounds are tracked in #13394): any nonzero linear combination
`∑_{i=1}^k c_i ∏_{ν=1}^u h_ν^{α_{i,ν}}` with `r`-sparse base factors `h_ν` has at most
`boundedFactorRealBound k u r` distinct real roots, **independent of the exponents `α`**.
For every fixed `(k, u)`, this gives a polynomial-in-`r` distinct-real-root bound independent of
the exponents `α` (dependence on `(k, u)` is superpolynomial). -/
theorem realRoots_le_of_boundedDistinctSparseFactors {k u r : ℕ}
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν ≠ 0) :
    realRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) ≤
      boundedFactorRealBound k u r := by
  let f : ℝ[X] := ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν
  have hfneg : f.comp (-X) ≠ 0 := comp_neg_X_ne_zero hf
  have hcomp_eq : f.comp (-X) =
      ∑ i : Fin k, C (c i) * ∏ ν : Fin u, ((h ν).comp (-X)) ^ α i ν := by
    simp [f, Polynomial.sum_comp, Polynomial.prod_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  have hpos1 : posRootsCard f ≤ boundedFactorPosBound k u r :=
    posRootsCard_le_of_boundedDistinctSparseFactors h hh α c hf
  have hpos2 : posRootsCard (f.comp (-X)) ≤ boundedFactorPosBound k u r := by
    rw [hcomp_eq] at hfneg ⊢
    exact posRootsCard_le_of_boundedDistinctSparseFactors
      (fun ν => (h ν).comp (-X))
      (fun ν => (Polynomial.card_support_comp_neg_X (h ν)).le.trans (hh ν))
      α c hfneg
  have htot : realRootsCard f ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 :=
    realRootsCard_le_pos_add_neg_add_one hf
  change realRootsCard f ≤ boundedFactorRealBound k u r
  unfold boundedFactorRealBound
  omega

end WronskianRolle

end Polynomial.SPS
