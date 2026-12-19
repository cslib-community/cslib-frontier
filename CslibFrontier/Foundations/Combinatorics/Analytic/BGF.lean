/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Analytic.EGF
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Combinatorial Parameters, Bivariate Generating Functions, and Moment Extraction

Combinatorial classes equipped with an integer parameter, bivariate generating functions (BGFs),
horizontal polynomials, and exact factorial moment / expectation / variance extraction following
[FlajoletSedgewick2009, Chapter III, §§III.1–III.4, printed pp. 153–176].

Cited endpoints formalized in this module are Proposition III.2 (moments from BGFs, §III.2.1,
pp. 158–159), the scalar bivariate subset of Theorem III.1 (union, product, sequence, and markers,
§III.3, pp. 165–167), the union and labelled-product rules of Theorem III.2 (§III.4, p. 175), the
symbolic composition BGF of Example III.5 (§III.3, Eq. (21), pp. 166–167), and the exact finite-`n`
moment formulas of Examples III.1–III.4, Example III.6, and the total-summands mean clause of
Proposition III.4 (§§III.1–III.3, pp. 154–160, 167–169). Coefficient, `u = 1` specialization, and
horizontal-polynomial recurrences supply supporting API.

## Main definitions

* `ParamClass`: size-graded finite combinatorial class equipped with a parameter `param`.
* `ParamClass.horizPoly`, `ParamClass.bgf`, `ParamClass.ebgf`: horizontal polynomials, ordinary
  BGFs, and exponential BGFs.
* `ParamClass.factorialMomentParam`, `ParamClass.meanParam`, `ParamClass.varianceParam`: exact
  `r`-th falling factorial moment, expectation, and variance of `param`.
* `ParamClass.empty`, `ParamClass.epsilon`, `ParamClass.atom`, `ParamClass.markedAtom`,
  `ParamClass.mark`, `ParamClass.pos`, `ParamClass.sum`, `ParamClass.prod`, `ParamClass.seq`,
  `ParamClass.lprod`: marked admissible bivariate constructions.
* `ParamClass.binaryStrings`, `ParamClass.permCycles`, `ParamClass.compositions`: classical
  parameterized families.

## Main results

* `ParamClass.horizPoly_eval_one`, `ParamClass.map_eval_one_bgf`, `ParamClass.map_eval_one_ebgf`:
  specialization at `u = 1` recovers univariate counting and EGFs.
* `ParamClass.eval_one_iterate_derivative_horizPoly`, `ParamClass.factorialMomentParam_eq_bgf`,
  `ParamClass.factorialMomentParam_eq_ebgf`, `ParamClass.eval_one_derivative_horizPoly`,
  `ParamClass.eval_one_second_derivative_horizPoly`, `ParamClass.meanParam_eq_bgf`,
  `ParamClass.varianceParam_eq_bgf`: factorial-moment, mean, and variance extraction from BGFs.
* `ParamClass.bgf_markedAtom`, `ParamClass.bgf_mark`, `ParamClass.bgf_pos`, `ParamClass.bgf_sum`,
  `ParamClass.bgf_prod`, `ParamClass.one_sub_mul_bgf_seq`, `ParamClass.ebgf_sum`,
  `ParamClass.ebgf_lprod`, `ParamClass.bgf_seq_atom_sum_markedAtom`,
  `ParamClass.bgf_seq_mark_pos_seq_atom`: bivariate symbolic-method transfer theorems.
* `ParamClass.horizPoly_binaryStrings`, `ParamClass.meanParam_binaryStrings`,
  `ParamClass.varianceParam_binaryStrings`, `ParamClass.horizPoly_permCycles`,
  `ParamClass.meanParam_permCycles`, `ParamClass.varianceParam_permCycles`,
  `ParamClass.horizPoly_compositions`, `ParamClass.meanParam_compositions`,
  `ParamClass.varianceParam_compositions`: exact moments for binary strings, permutation cycles,
  and integer compositions.
-/

public section

namespace Cslib.Combinatorics.Analytic

open scoped BigOperators

/-! ### Core definitions -/

/-- A combinatorial class equipped with an integer parameter `χ : carrier n → ℕ`
([FlajoletSedgewick2009, Definition III.2, §III.2, printed p. 156]). -/
structure ParamClass where
  /-- Combinatorial structures of size `n`. -/
  carrier : ℕ → Type
  /-- Finiteness of structures at each size `n`. -/
  instFintype : ∀ n, Fintype (carrier n)
  /-- Integer combinatorial parameter `χ` on size-`n` structures. -/
  param : ∀ n, carrier n → ℕ

attribute [instance] ParamClass.instFintype

namespace ParamClass

/-- Forget the parameter to view a `ParamClass` as a `LabelledClass`. -/
@[expose] def toLabelledClass (C : ParamClass) : LabelledClass := ⟨C.carrier, C.instFintype⟩

/-- The univariate counting sequence `c_n = |C_n|`. -/
@[expose] def count (C : ParamClass) (n : ℕ) : ℕ := Fintype.card (C.carrier n)

/-- The bivariate counting sequence `c_{n, k} = |{x ∈ C_n : χ(x) = k}|`. -/
@[expose] def countWithParam (C : ParamClass) (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun x : C.carrier n => C.param n x = k).card

/-- The `n`-th horizontal polynomial `C_n(u) = ∑_{x ∈ C_n} u^{χ(x)}`
([FlajoletSedgewick2009, Definition III.1, §III.1, printed pp. 153–154]). -/
@[expose] noncomputable def horizPoly (C : ParamClass) (n : ℕ) (R : Type*) [Semiring R] :
    Polynomial R :=
  ∑ x : C.carrier n, Polynomial.X ^ (C.param n x)

/-- The ordinary bivariate generating function `C(z, u) = ∑_{n ≥ 0} C_n(u) z^n`. -/
@[expose] noncomputable def bgf (C : ParamClass) (R : Type*) [Semiring R] :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n => C.horizPoly n R

/-- The exponential bivariate generating function `Ĉ(z, u) = ∑_{n ≥ 0} (C_n(u) / n!) z^n`. -/
@[expose] noncomputable def ebgf (C : ParamClass) (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n => (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) • C.horizPoly n R

/-- The `n`-th coefficient of `C.bgf R` is the horizontal polynomial `C.horizPoly n R`. -/
@[simp, scoped grind =]
theorem coeff_bgf {R : Type*} [Semiring R] (C : ParamClass) (n : ℕ) :
    PowerSeries.coeff n (C.bgf R) = C.horizPoly n R :=
  PowerSeries.coeff_mk n _

/-- The `n`-th coefficient of `C.ebgf R` is `(n!)⁻¹ • C.horizPoly n R`. -/
@[simp, scoped grind =]
theorem coeff_ebgf {R : Type*} [CommRing R] [Algebra ℚ R] (C : ParamClass) (n : ℕ) :
    PowerSeries.coeff n (C.ebgf R) = (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) • C.horizPoly n R :=
  PowerSeries.coeff_mk n _

/-- The `u^k`-coefficient of `C.horizPoly n R` is `C.countWithParam n k`. -/
@[simp, scoped grind =]
theorem coeff_horizPoly {R : Type*} [Semiring R] (C : ParamClass) (n k : ℕ) :
    (C.horizPoly n R).coeff k = (C.countWithParam n k : R) := by
  rw [horizPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [countWithParam, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all [eq_comm]

/-- Horizontal polynomial expanded by parameter value up to an upper bound `M`. -/
theorem horizPoly_eq_sum_range {R : Type*} [Semiring R] (C : ParamClass) (n M : ℕ)
    (hM : ∀ x : C.carrier n, C.param n x ≤ M) :
    C.horizPoly n R =
      ∑ k ∈ Finset.range (M + 1), Polynomial.C (C.countWithParam n k : R) * Polynomial.X ^ k := by
  rw [horizPoly, ← Finset.sum_fiberwise_of_maps_to (g := C.param n) (t := Finset.range (M + 1))
    fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hM x))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun x hx => congrArg (Polynomial.X ^ ·) (Finset.mem_filter.mp hx).right,
    Finset.sum_const, nsmul_eq_mul, countWithParam, Polynomial.C_eq_natCast]

/-- Evaluating `C.horizPoly n R` at `u = 1` recovers the univariate count `C.count n`. -/
@[simp, scoped grind =]
theorem horizPoly_eval_one {R : Type*} [Semiring R] (C : ParamClass) (n : ℕ) :
    (C.horizPoly n R).eval 1 = (C.count n : R) := by
  rw [horizPoly, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_X_pow, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, count]

/-- Specializing `u = 1` in `C.bgf R` gives the univariate OGF `∑ C.count n * z^n`. -/
theorem map_eval_one_bgf {R : Type*} [CommSemiring R] (C : ParamClass) :
    (C.bgf R).map (Polynomial.evalRingHom 1) = PowerSeries.mk fun n => (C.count n : R) :=
  PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_map, coeff_bgf, Polynomial.coe_evalRingHom, horizPoly_eval_one,
      PowerSeries.coeff_mk]

/-- Specializing `u = 1` in `C.ebgf R` recovers the univariate EGF `C.toLabelledClass.egf R`. -/
theorem map_eval_one_ebgf {R : Type*} [CommRing R] [Algebra ℚ R] (C : ParamClass) :
    (C.ebgf R).map (Polynomial.evalRingHom 1) = C.toLabelledClass.egf R :=
  PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_map, coeff_ebgf, Polynomial.coe_evalRingHom, Polynomial.eval_smul,
      smul_eq_mul, horizPoly_eval_one, LabelledClass.coeff_egf]
    change algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (C.count n : R) =
      algebraMap ℚ R ((C.count n : ℚ) / (n.factorial : ℚ))
    rw [show (C.count n : R) = algebraMap ℚ R (C.count n : ℚ) by simp, ← map_mul,
      inv_mul_eq_div]

/-! ### Factorial moment, expectation, and variance extraction -/

private theorem iterate_derivative_X_pow_eval_one {R : Type*} [Semiring R] (r k : ℕ) :
    ((Polynomial.derivative (R := R))^[r] (Polynomial.X ^ k)).eval 1 = (k.descFactorial r : R) := by
  induction r generalizing k with
  | zero => simp [Polynomial.eval_X_pow]
  | succ r ih =>
    cases k with
    | zero =>
      rw [Function.iterate_succ_apply, pow_zero, Polynomial.derivative_one,
        Polynomial.iterate_derivative_zero, Polynomial.eval_zero, Nat.zero_descFactorial_succ,
        Nat.cast_zero]
    | succ k =>
      rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        Polynomial.iterate_derivative_C_mul, Polynomial.eval_C_mul, ih k, ← Nat.cast_mul,
        ← Nat.succ_descFactorial_succ]

/-- **Higher Factorial Moment Extraction** (unnormalized horizontal-polynomial form of
[FlajoletSedgewick2009, Proposition III.2, §III.2.1, printed pp. 158–159]): evaluating the `r`-th
`u`-derivative of `C.horizPoly n R` at `u = 1` gives `∑_{x ∈ C_n} χ(x)^{<u>_r}`. -/
theorem eval_one_iterate_derivative_horizPoly {R : Type*} [Semiring R] (C : ParamClass)
    (n r : ℕ) :
    ((Polynomial.derivative (R := R))^[r] (C.horizPoly n R)).eval 1 =
      ∑ x : C.carrier n, ((C.param n x).descFactorial r : R) := by
  rw [horizPoly, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun x _ => iterate_derivative_X_pow_eval_one r (C.param n x)

/-- **First Moment (Cumulative Parameter) Extraction**:
`(∂_u C_n)(1) = ∑_{x ∈ C_n} χ(x)`. -/
theorem eval_one_derivative_horizPoly {R : Type*} [Semiring R] (C : ParamClass) (n : ℕ) :
    (Polynomial.derivative (C.horizPoly n R)).eval 1 = ∑ x : C.carrier n, (C.param n x : R) := by
  simpa only [Function.iterate_one, Nat.descFactorial_one] using
    eval_one_iterate_derivative_horizPoly (R := R) C n 1

/-- **Second Factorial Moment Extraction**:
`(∂_u² C_n)(1) = ∑_{x ∈ C_n} χ(x) * (χ(x) - 1)`. -/
theorem eval_one_second_derivative_horizPoly {R : Type*} [Ring R] (C : ParamClass) (n : ℕ) :
    (Polynomial.derivative (Polynomial.derivative (C.horizPoly n R))).eval 1 =
      ∑ x : C.carrier n, (C.param n x : R) * ((C.param n x : R) - 1) := by
  have h := eval_one_iterate_derivative_horizPoly (R := R) C n 2
  rw [Function.iterate_succ_apply, Function.iterate_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hpx : C.param n x with
  | zero => simp
  | succ k =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_add_one,
      add_sub_cancel_right]

/-- Exact `r`-th falling factorial moment
`E_n[χ(χ - 1)⋯(χ - r + 1)] = (∑_{x ∈ C_n} χ(x)^{<u>_r}) / |C_n|` over a field `R`.
Division is totalized to `0` when `(C.count n : R) = 0`. -/
@[expose] def factorialMomentParam (C : ParamClass) (n r : ℕ) (R : Type*) [Field R] : R :=
  (∑ x : C.carrier n, ((C.param n x).descFactorial r : R)) / (C.count n : R)

/-- **Normalized `r`-th Factorial Moment Extraction from Ordinary BGF**
([FlajoletSedgewick2009, Proposition III.2, §III.2.1, printed pp. 158–159]): under the explicit
nonzero cast-cardinality guard `(C.count n : R) ≠ 0` (equivalent to nonemptiness when
`[CharZero R]`), `E_n[χ^{<u>_r}] = ([z^n] ∂_u^r C(z, u)|_{u=1}) / ([z^n] C(z, 1))`. -/
theorem factorialMomentParam_eq_bgf {R : Type*} [Field R] (C : ParamClass) (n r : ℕ)
    (_hC : (C.count n : R) ≠ 0) :
    C.factorialMomentParam n r R =
      ((Polynomial.derivative (R := R))^[r] (PowerSeries.coeff n (C.bgf R))).eval 1 /
        (PowerSeries.coeff n (C.bgf R)).eval 1 := by
  rw [factorialMomentParam, coeff_bgf, eval_one_iterate_derivative_horizPoly, horizPoly_eval_one]

/-- **Normalized `r`-th Factorial Moment Extraction from Exponential BGF**
([FlajoletSedgewick2009, Proposition III.2, §III.2.1, printed pp. 158–159]): over any field `R`
with `[Algebra ℚ R]` (hence `[CharZero R]`), under the nonzero cast-cardinality guard
`(C.count n : R) ≠ 0`, the `(n!)⁻¹` factor cancels and
`E_n[χ^{<u>_r}] = ([z^n] ∂_u^r Ĉ(z, u)|_{u=1}) / ([z^n] Ĉ(z, 1))`. -/
theorem factorialMomentParam_eq_ebgf {R : Type*} [Field R] [Algebra ℚ R] (C : ParamClass)
    (n r : ℕ) (_hC : (C.count n : R) ≠ 0) :
    C.factorialMomentParam n r R =
      ((Polynomial.derivative (R := R))^[r] (PowerSeries.coeff n (C.ebgf R))).eval 1 /
        (PowerSeries.coeff n (C.ebgf R)).eval 1 := by
  have hfac : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (RingHom.injective (algebraMap ℚ R))]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [factorialMomentParam, coeff_ebgf, Polynomial.smul_eq_C_mul,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_C_mul, Polynomial.eval_C_mul,
    mul_div_mul_left _ _ hfac, eval_one_iterate_derivative_horizPoly, horizPoly_eval_one]

/-- Exact mean (expectation) `E_n[χ] = (∑_{x ∈ C_n} χ(x)) / |C_n|` over a field `R`.
Division is totalized to `0` when `(C.count n : R) = 0`. -/
@[expose] def meanParam (C : ParamClass) (n : ℕ) (R : Type*) [Field R] : R :=
  (∑ x : C.carrier n, (C.param n x : R)) / (C.count n : R)

/-- **Mean Extraction from BGF** ([FlajoletSedgewick2009, Proposition III.2, §III.2.1,
printed pp. 158–159]): under the explicit nonzero cast-cardinality guard `(C.count n : R) ≠ 0`
(equivalent to nonemptiness when `[CharZero R]`), `E_n[χ] = (∂_u C_n)(1) / C_n(1)`. -/
theorem meanParam_eq_bgf {R : Type*} [Field R] (C : ParamClass) (n : ℕ)
    (_hC : (C.count n : R) ≠ 0) :
    C.meanParam n R =
      (Polynomial.derivative (C.horizPoly n R)).eval 1 / (C.horizPoly n R).eval 1 := by
  rw [meanParam, eval_one_derivative_horizPoly, horizPoly_eval_one]

/-- Exact variance `Var_n[χ] = (∑_{x ∈ C_n} (χ(x) - E_n[χ])²) / |C_n|` over a field `R`.
Division is totalized to `0` when `(C.count n : R) = 0`. -/
@[expose] def varianceParam (C : ParamClass) (n : ℕ) (R : Type*) [Field R] : R :=
  (∑ x : C.carrier n, ((C.param n x : R) - C.meanParam n R) ^ 2) / (C.count n : R)

/-- **Variance Extraction from BGF** ([FlajoletSedgewick2009, Proposition III.2, §III.2.1,
printed pp. 158–159]): under the explicit nonzero cast-cardinality guard `(C.count n : R) ≠ 0`
(equivalent to nonemptiness when `[CharZero R]`),
`Var_n[χ] = C_n''(1)/C_n(1) + C_n'(1)/C_n(1) - (C_n'(1)/C_n(1))²`. -/
theorem varianceParam_eq_bgf {R : Type*} [Field R] (C : ParamClass) (n : ℕ)
    (hC : (C.count n : R) ≠ 0) :
    C.varianceParam n R =
      (Polynomial.derivative (Polynomial.derivative (C.horizPoly n R))).eval 1 /
          (C.horizPoly n R).eval 1 +
        (Polynomial.derivative (C.horizPoly n R)).eval 1 / (C.horizPoly n R).eval 1 -
        ((Polynomial.derivative (C.horizPoly n R)).eval 1 / (C.horizPoly n R).eval 1) ^ 2 := by
  rw [varianceParam, horizPoly_eval_one, eval_one_derivative_horizPoly,
    eval_one_second_derivative_horizPoly]
  set S₁ : R := ∑ x : C.carrier n, (C.param n x : R)
  set S₂ : R := ∑ x : C.carrier n, (C.param n x : R) * ((C.param n x : R) - 1)
  set μ : R := C.meanParam n R
  have hμ : μ = S₁ / (C.count n : R) := rfl
  have hsum : (∑ x : C.carrier n, ((C.param n x : R) - μ) ^ 2) =
      S₂ + S₁ - 2 * μ * S₁ + (C.count n : R) * μ ^ 2 := by
    have hexp : ∀ x : C.carrier n, ((C.param n x : R) - μ) ^ 2 =
        (C.param n x : R) * ((C.param n x : R) - 1) + (C.param n x : R) -
          2 * μ * (C.param n x : R) + μ ^ 2 := fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count]
    rfl
  rw [hsum, hμ]
  field_simp [hC]
  ring

/-! ### Marked admissible bivariate constructions -/

/-- The empty parameterized class `∅` (`bgf = 0`). -/
@[expose] def empty : ParamClass := ⟨fun _ => Empty, fun _ => inferInstance, fun _ e => e.elim⟩

/-- The neutral parameterized class `ε` with one size-`0` object of parameter `0` (`bgf = 1`). -/
@[expose] def epsilon : ParamClass := ⟨fun n => PLift (n = 0), fun _ => inferInstance, fun _ _ => 0⟩

/-- The unmarked atomic class `Z` with one size-`1` object of parameter `0` (`bgf = z`). -/
@[expose] def atom : ParamClass := ⟨fun n => PLift (n = 1), fun _ => inferInstance, fun _ _ => 0⟩

/-- Mark every structure of `A` by incrementing `χ ↦ χ + 1` (multiplies the BGF by `u`). -/
@[expose] def mark (A : ParamClass) : ParamClass :=
  ⟨A.carrier, A.instFintype, fun n x => A.param n x + 1⟩

/-- The marked atomic class `u Z` with one size-`1` object of parameter `1` (`bgf = u z`). -/
@[expose] def markedAtom : ParamClass := atom.mark

/-- Positive-size restriction `A₊` preserving parameters at sizes `n ≥ 1`. -/
@[expose] def pos (A : ParamClass) : ParamClass where
  carrier | 0 => Empty | n + 1 => A.carrier (n + 1)
  instFintype | 0 => inferInstance | n + 1 => A.instFintype (n + 1)
  param | 0, e => e.elim | n + 1, x => A.param (n + 1) x

/-- Disjoint union `A + B` of two parameterized classes. -/
@[expose] def sum (A B : ParamClass) : ParamClass :=
  ⟨fun n => A.carrier n ⊕ B.carrier n,
    fun n => @instFintypeSum (A.carrier n) (B.carrier n) (A.instFintype n) (B.instFintype n),
    fun n x => Sum.elim (A.param n) (B.param n) x⟩

private theorem horizPoly_plift {R : Type*} [Semiring R] (p : Prop) [Decidable p] (k : ℕ) :
    (∑ _ : PLift p, (Polynomial.X : Polynomial R) ^ k) = if p then Polynomial.X ^ k else 0 := by
  split_ifs with h
  · have : Unique (PLift p) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
    rw [Fintype.sum_unique]
  · have : IsEmpty (PLift p) := ⟨fun ⟨hp⟩ => h hp⟩
    rw [Fintype.sum_empty]

section BasicBGF
variable {R : Type*} [Semiring R]

/-- The empty parameterized class has zero horizontal polynomial at every size `n`. -/
@[simp, scoped grind =]
theorem horizPoly_empty (n : ℕ) : empty.horizPoly n R = 0 := Fintype.sum_empty (ι := Empty) _

/-- The neutral parameterized class has horizontal polynomial `1` at size `0` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem horizPoly_epsilon (n : ℕ) : epsilon.horizPoly n R = if n = 0 then 1 else 0 := by
  dsimp only [horizPoly, epsilon]
  simpa only [pow_zero] using horizPoly_plift (R := R) (n = 0) 0

/-- The unmarked atomic class has horizontal polynomial `1` at size `1` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem horizPoly_atom (n : ℕ) : atom.horizPoly n R = if n = 1 then 1 else 0 := by
  dsimp only [horizPoly, atom]
  simpa only [pow_zero] using horizPoly_plift (R := R) (n = 1) 0

/-- Marking multiplies the `n`-th horizontal polynomial by `u`. -/
@[simp, scoped grind =]
theorem horizPoly_mark (A : ParamClass) (n : ℕ) :
    A.mark.horizPoly n R = Polynomial.X * A.horizPoly n R := by
  rw [horizPoly, horizPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => pow_succ' Polynomial.X (A.param n x)

/-- The marked atomic class has horizontal polynomial `u` at size `1` and `0` elsewhere. -/
@[simp, scoped grind =]
theorem horizPoly_markedAtom (n : ℕ) :
    markedAtom.horizPoly n R = if n = 1 then Polynomial.X else 0 := by
  rw [markedAtom, horizPoly_mark, horizPoly_atom]
  split_ifs <;> simp

/-- The positive-size restriction `A₊` has horizontal polynomial `0` at size `0`. -/
@[simp, scoped grind =]
theorem horizPoly_pos_zero (A : ParamClass) : A.pos.horizPoly 0 R = 0 :=
  Fintype.sum_empty (ι := Empty) _

/-- The positive-size restriction `A₊` preserves horizontal polynomials at sizes `n + 1`. -/
@[simp, scoped grind =]
theorem horizPoly_pos_succ (A : ParamClass) (n : ℕ) :
    A.pos.horizPoly (n + 1) R = A.horizPoly (n + 1) R := rfl

/-- The horizontal polynomial of a disjoint union is the sum of horizontal polynomials. -/
@[simp, scoped grind =]
theorem horizPoly_sum (A B : ParamClass) (n : ℕ) :
    (A.sum B).horizPoly n R = A.horizPoly n R + B.horizPoly n R := by
  change (∑ x : A.carrier n ⊕ B.carrier n,
    (Polynomial.X : Polynomial R) ^ Sum.elim (A.param n) (B.param n) x) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- The empty parameterized class has BGF `0`. -/
@[simp, scoped grind =]
theorem bgf_empty : empty.bgf R = 0 := PowerSeries.ext fun n => by simp

/-- The neutral parameterized class has BGF `1`. -/
@[simp, scoped grind =]
theorem bgf_epsilon : epsilon.bgf R = 1 :=
  PowerSeries.ext fun n => by cases n <;> simp [PowerSeries.coeff_one]

/-- The unmarked atomic class has BGF `z`. -/
@[simp, scoped grind =]
theorem bgf_atom : atom.bgf R = PowerSeries.X :=
  PowerSeries.ext fun n => by rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

/-- **Marking Transfer Theorem** ([FlajoletSedgewick2009, §III.3, "Markers", printed p. 167]):
incrementing `χ` multiplies the BGF by `u`. -/
@[simp, scoped grind =]
theorem bgf_mark (A : ParamClass) : A.mark.bgf R = PowerSeries.C Polynomial.X * A.bgf R :=
  PowerSeries.ext fun n => by simp [PowerSeries.coeff_C_mul]

/-- **Marked Atom BGF**: `markedAtom.bgf R = C u * z`. -/
@[simp, scoped grind =]
theorem bgf_markedAtom : markedAtom.bgf R = PowerSeries.C Polynomial.X * PowerSeries.X := by
  rw [markedAtom, bgf_mark, bgf_atom]

/-- **Disjoint Union BGF Transfer Theorem** (union clause of
[FlajoletSedgewick2009, Theorem III.1, §III.3, printed pp. 165–166]):
`(A + B)(z, u) = A(z, u) + B(z, u)`. -/
@[simp, scoped grind =]
theorem bgf_sum (A B : ParamClass) : (A.sum B).bgf R = A.bgf R + B.bgf R :=
  PowerSeries.ext fun n => by simp

end BasicBGF

/-- **Positive-size BGF**: `A₊(z, u) = A(z, u) - A_0(u)`. -/
theorem bgf_pos {R : Type*} [Ring R] (A : ParamClass) :
    A.pos.bgf R = A.bgf R - PowerSeries.C (A.horizPoly 0 R) :=
  PowerSeries.ext fun n => by
    cases n with
    | zero => simp [-PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n => simp

/-! ### Additive-parameter Cartesian product `A × B` -/

/-- An element of the unlabelled Cartesian product `A × B` of total size `n`. -/
structure ProdElem (A B : ParamClass) (n : ℕ) where
  /-- Size `k ≤ n` allocated to the `A`-component. -/
  fstSize : Fin (n + 1)
  /-- `A`-component of size `fstSize`. -/
  fst : A.carrier fstSize.val
  /-- `B`-component of size `n - fstSize`. -/
  snd : B.carrier (n - fstSize.val)

instance instFintypeProdElem (A B : ParamClass) (n : ℕ) : Fintype (ProdElem A B n) :=
  Fintype.ofEquiv (Σ k : Fin (n + 1), A.carrier k.val × B.carrier (n - k.val))
    ⟨fun ⟨k, a, b⟩ => ⟨k, a, b⟩, fun x => ⟨x.fstSize, x.fst, x.snd⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-- Unlabelled Cartesian product `A × B` with additive parameter `χ(a, b) = χ_A(a) + χ_B(b)`. -/
@[expose] def prod (A B : ParamClass) : ParamClass where
  carrier := ProdElem A B
  instFintype _ := inferInstance
  param n x := A.param x.fstSize.val x.fst + B.param (n - x.fstSize.val) x.snd

/-- Horizontal polynomial of `A × B` is the Cauchy convolution of horizontal polynomials. -/
theorem horizPoly_prod {R : Type*} [Semiring R] (A B : ParamClass) (n : ℕ) :
    (A.prod B).horizPoly n R =
      ∑ k ∈ Finset.range (n + 1), A.horizPoly k R * B.horizPoly (n - k) R := by
  let e : (Σ k : Fin (n + 1), A.carrier k.val × B.carrier (n - k.val)) ≃ ProdElem A B n :=
    ⟨fun p => ⟨p.fst, p.snd.fst, p.snd.snd⟩, fun x => ⟨x.fstSize, x.fst, x.snd⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  conv_lhs => dsimp only [horizPoly, prod]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  simp only [e, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ p : A.carrier k × B.carrier (n - k),
    (Polynomial.X : Polynomial R) ^ (A.param k p.fst + B.param (n - k) p.snd))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, horizPoly, horizPoly, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => pow_add _ _ _

/-- **Cartesian Product BGF Transfer Theorem** (product clause of
[FlajoletSedgewick2009, Theorem III.1, §III.3, printed pp. 165–166]):
`(A.prod B).bgf R = A.bgf R * B.bgf R`. -/
@[simp, scoped grind =]
theorem bgf_prod {R : Type*} [Semiring R] (A B : ParamClass) :
    (A.prod B).bgf R = A.bgf R * B.bgf R :=
  PowerSeries.ext fun n => by
    rw [coeff_bgf, horizPoly_prod, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_bgf]

/-! ### Additive-parameter unlabelled sequence `SEQ(A)` -/

/-- An element of the unlabelled sequence `SEQ(A)` of total size `n`: a composition of `n`
together with an `A`-structure on each block. -/
structure SeqElem (A : ParamClass) (n : ℕ) where
  /-- Composition giving the positive block sizes summing to `n`. -/
  comp : Composition n
  /-- `A`-structure assigned to each block of `comp`. -/
  val : ∀ i : Fin comp.length, A.carrier (comp.blocksFun i)

instance instFintypeSeqElem (A : ParamClass) (n : ℕ) : Fintype (SeqElem A n) :=
  Fintype.ofEquiv (Σ c : Composition n, ∀ i : Fin c.length, A.carrier (c.blocksFun i))
    ⟨fun ⟨c, v⟩ => ⟨c, v⟩, fun x => ⟨x.comp, x.val⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

/-- Unlabelled sequence construction `SEQ(A)` with additive parameter across blocks.
Only positive-size blocks appear in `Composition n`, so size-`0` structures of `A` are ignored
(equivalently, `A.seq` agrees with `A.pos.seq` even when `A.count 0 ≠ 0`). -/
@[expose] def seq (A : ParamClass) : ParamClass where
  carrier := SeqElem A
  instFintype _ := inferInstance
  param _ x := ∑ i : Fin x.comp.length, A.param (x.comp.blocksFun i) (x.val i)

private def compositionSuccEquiv (n : ℕ) :
    Composition (n + 1) ≃ Σ k : Fin (n + 1), Composition (n - k.val) where
  toFun c :=
    match hb : c.blocks with
    | [] => absurd ((c.blocks_eq_nil).mp hb) (Nat.succ_ne_zero n)
    | b :: bs =>
      have hbpos : 0 < b := c.blocks_pos (hb ▸ List.mem_cons_self)
      have hbsum : b + bs.sum = n + 1 := by simpa [hb] using c.blocks_sum
      ⟨⟨b - 1, by omega⟩, ⟨bs, fun hi => c.blocks_pos (hb ▸ List.mem_cons_of_mem _ hi),
        show bs.sum = n - (b - 1) by omega⟩⟩
  invFun p := ⟨(p.fst.val + 1) :: p.snd.blocks,
    fun {i} hi => by
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact Nat.succ_pos _
      · exact p.snd.blocks_pos hmem,
    by rw [List.sum_cons, p.snd.blocks_sum]; omega⟩
  left_inv c := by
    apply Composition.ext
    dsimp only
    split
    next hb => exact absurd ((c.blocks_eq_nil).mp hb) (Nat.succ_ne_zero n)
    next b bs hb =>
      have hbpos : 0 < b := c.blocks_pos (hb ▸ List.mem_cons_self)
      simp [hb, Nat.sub_add_cancel hbpos]
  right_inv p := by
    rcases p with ⟨k, t⟩
    refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Composition.ext (by simp)))

private def seqHeadEquiv (A : ParamClass) {n : ℕ} (k : Fin (n + 1)) (t : Composition (n - k.val)) :
    (A.carrier (k.val + 1) × (∀ j : Fin t.length, A.carrier (t.blocksFun j))) ≃
      (∀ i : Fin ((compositionSuccEquiv n).symm ⟨k, t⟩).length,
        A.carrier (((compositionSuccEquiv n).symm ⟨k, t⟩).blocksFun i)) where
  toFun p i := Fin.cases p.fst p.snd i
  invFun f := (f ⟨0, Nat.succ_pos t.length⟩, fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- At size `0`, the unique empty sequence has parameter `0`, so `A.seq.horizPoly 0 R = 1`. -/
@[simp, scoped grind =]
theorem horizPoly_seq_zero {R : Type*} [Semiring R] (A : ParamClass) :
    A.seq.horizPoly 0 R = 1 := by
  let c₀ : Composition 0 := ⟨[], fun h => absurd h List.not_mem_nil, rfl⟩
  let x₀ : SeqElem A 0 := ⟨c₀, fun i => Fin.elim0 i⟩
  let : Unique (SeqElem A 0) := ⟨⟨x₀⟩, fun ⟨c, v⟩ => by
    obtain rfl : c = c₀ := Composition.ext (by simp [c₀])
    exact congrArg (SeqElem.mk c₀) (funext fun i => Fin.elim0 i)⟩
  conv_lhs => dsimp only [horizPoly, seq]
  rw [Fintype.sum_unique]
  change (Polynomial.X : Polynomial R) ^ (∑ i : Fin 0, _) = 1
  simp

/-- Horizontal polynomial recurrence for `SEQ(A)` at size `n + 1`. -/
theorem horizPoly_seq_succ {R : Type*} [Semiring R] (A : ParamClass) (n : ℕ) :
    A.seq.horizPoly (n + 1) R =
      ∑ k ∈ Finset.range (n + 1), A.horizPoly (k + 1) R * A.seq.horizPoly (n - k) R := by
  let eSeq (m : ℕ) : (Σ c : Composition m, ∀ i : Fin c.length, A.carrier (c.blocksFun i)) ≃
      SeqElem A m :=
    ⟨fun p => ⟨p.fst, p.snd⟩, fun x => ⟨x.comp, x.val⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  conv_lhs => dsimp only [horizPoly, seq]
  rw [← Equiv.sum_comp (eSeq (n + 1)), Fintype.sum_sigma,
    ← Equiv.sum_comp (compositionSuccEquiv n).symm, Fintype.sum_sigma]
  simp only [eSeq, Equiv.coe_fn_mk]
  have houter : ∀ k : Fin (n + 1),
      (∑ t : Composition (n - k.val),
        ∑ v : ∀ i : Fin ((compositionSuccEquiv n).symm ⟨k, t⟩).length,
          A.carrier (((compositionSuccEquiv n).symm ⟨k, t⟩).blocksFun i),
          (Polynomial.X : Polynomial R) ^ (∑ i, A.param _ (v i))) =
      A.horizPoly (k.val + 1) R * A.seq.horizPoly (n - k.val) R := fun k => by
    have hstep : ∀ t : Composition (n - k.val),
        (∑ v : ∀ i : Fin ((compositionSuccEquiv n).symm ⟨k, t⟩).length,
          A.carrier (((compositionSuccEquiv n).symm ⟨k, t⟩).blocksFun i),
            (Polynomial.X : Polynomial R) ^ (∑ i, A.param _ (v i))) =
        A.horizPoly (k.val + 1) R *
          ∑ vt : ∀ j : Fin t.length, A.carrier (t.blocksFun j),
            (Polynomial.X : Polynomial R) ^ (∑ j, A.param (t.blocksFun j) (vt j)) := fun t => by
      rw [← Equiv.sum_comp (seqHeadEquiv A k t), Fintype.sum_prod_type, horizPoly, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [← pow_add]
      refine congrArg (Polynomial.X ^ ·) ?_
      change (∑ i : Fin (t.length + 1), _) = _
      rw [Fin.sum_univ_succ]
      rfl
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    conv_rhs => dsimp only [horizPoly, seq]
    rw [← Equiv.sum_comp (eSeq (n - k.val)), Fintype.sum_sigma]
    simp only [eSeq, Equiv.coe_fn_mk]
  simp_rw [houter]
  exact Fin.sum_univ_eq_sum_range (fun k => A.horizPoly (k + 1) R * A.seq.horizPoly (n - k) R)
    (n + 1)

/-- **Sequence BGF Transfer Theorem** (sequence clause of
[FlajoletSedgewick2009, Theorem III.1, §III.3, printed pp. 165–166]): if `A.count 0 = 0`, then
`(1 - A.bgf R) * A.seq.bgf R = 1`. -/
theorem one_sub_mul_bgf_seq {R : Type*} [Ring R] {A : ParamClass} (h0 : A.count 0 = 0) :
    (1 - A.bgf R) * A.seq.bgf R = 1 := by
  have hA0 : A.horizPoly 0 R = 0 := by
    have : IsEmpty (A.carrier 0) := Fintype.card_eq_zero_iff.mp h0
    exact Fintype.sum_empty (ι := A.carrier 0) _
  have heq : A.seq.bgf R = 1 + A.bgf R * A.seq.bgf R := PowerSeries.ext fun n => by
    cases n with
    | zero =>
      rw [coeff_bgf, horizPoly_seq_zero, map_add, PowerSeries.coeff_one, ite_eq_left rfl,
        PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_bgf, hA0,
        zero_mul, add_zero]
    | succ n =>
      rw [coeff_bgf, horizPoly_seq_succ, map_add, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), zero_add, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [coeff_bgf, hA0, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ => by rw [coeff_bgf, coeff_bgf, Nat.succ_sub_succ]
  rw [sub_mul, one_mul]
  exact sub_eq_iff_eq_add.mpr heq

/-! ### Labelled additive-parameter product `A ⋆ B` -/

/-- Labelled product `A ⋆ B` on parameterized classes with additive parameter
`χ(a, b) = χ_A(a) + χ_B(b)`. -/
@[expose] def lprod (A B : ParamClass) : ParamClass where
  carrier := LabelledClass.LProdElem A.toLabelledClass B.toLabelledClass
  instFintype _ := inferInstance
  param n x := A.param x.labels.card x.fst + B.param (n - x.labels.card) x.snd

/-- Horizontal polynomial of the labelled product `A ⋆ B`: binomial convolution of horizontal
polynomials. -/
theorem horizPoly_lprod {R : Type*} [Semiring R] (A B : ParamClass) (n : ℕ) :
    (A.lprod B).horizPoly n R =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.choose k : R) * A.horizPoly k R * B.horizPoly (n - k) R := by
  let e : (Σ S : Finset (Fin n), A.carrier S.card × B.carrier (n - S.card)) ≃
      LabelledClass.LProdElem A.toLabelledClass B.toLabelledClass n :=
    ⟨fun p => ⟨p.fst, p.snd.fst, p.snd.snd⟩, fun x => ⟨x.labels, x.fst, x.snd⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  conv_lhs => dsimp only [horizPoly, lprod]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  change (∑ S : Finset (Fin n), ∑ p : A.carrier S.card × B.carrier (n - S.card),
    (Polynomial.X : Polynomial R) ^ (A.param S.card p.fst + B.param (n - S.card) p.snd)) = _
  have hinner : ∀ S : Finset (Fin n),
      (∑ p : A.carrier S.card × B.carrier (n - S.card),
        (Polynomial.X : Polynomial R) ^ (A.param S.card p.fst + B.param (n - S.card) p.snd)) =
      A.horizPoly S.card R * B.horizPoly (n - S.card) R := fun S => by
    rw [Fintype.sum_prod_type, horizPoly, horizPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.sum_congr rfl fun b _ =>
        pow_add Polynomial.X (A.param S.card a) (B.param (n - S.card) b)).trans
        (Finset.mul_sum ..).symm
  simp_rw [hinner]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset from
    rfl, Finset.sum_powerset_apply_card (f := fun k => A.horizPoly k R * B.horizPoly (n - k) R),
    Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun k _ => by
    rw [nsmul_eq_mul, Polynomial.C_eq_natCast, mul_assoc]

/-- **Disjoint Union Exponential BGF Transfer Theorem** (union clause of
[FlajoletSedgewick2009, Theorem III.2, §III.4, printed p. 175]):
`(A.sum B).ebgf R = A.ebgf R + B.ebgf R`. -/
@[simp, scoped grind =]
theorem ebgf_sum {R : Type*} [CommRing R] [Algebra ℚ R] (A B : ParamClass) :
    (A.sum B).ebgf R = A.ebgf R + B.ebgf R :=
  PowerSeries.ext fun n => by simp [smul_add]

/-- **Labelled Product Exponential BGF Transfer Theorem** (labelled-product clause of
[FlajoletSedgewick2009, Theorem III.2, §III.4, printed p. 175]):
`(A.lprod B).ebgf R = A.ebgf R * B.ebgf R`. -/
@[simp, scoped grind =]
theorem ebgf_lprod {R : Type*} [CommRing R] [Algebra ℚ R] (A B : ParamClass) :
    (A.lprod B).ebgf R = A.ebgf R * B.ebgf R := PowerSeries.ext fun n => by
  rw [coeff_ebgf, horizPoly_lprod, Finset.smul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hq : (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
      (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
    rw [mul_comm, ← div_eq_mul_inv,
      LabelledClass.choose_div_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hC : Polynomial.C (algebraMap ℚ R (n.factorial : ℚ)⁻¹) * Polynomial.C (n.choose k : R) =
      Polynomial.C (algebraMap ℚ R (k.factorial : ℚ)⁻¹) *
        Polynomial.C (algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, show (n.choose k : R) = algebraMap ℚ R (n.choose k)
      by simp, ← map_mul, ← map_mul, hq]
  rw [coeff_ebgf, coeff_ebgf, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul]
  linear_combination (A.horizPoly k R * B.horizPoly (n - k) R) * hC

/-! ### Classical parameter examples -/

/-- Binary strings of length `n`, parameterized by the number of `true` (`1`) bits. -/
@[expose] def binaryStrings : ParamClass where
  carrier n := Fin n → Bool
  instFintype _ := inferInstance
  param _ f := (Finset.univ.filter fun i => f i = true).card

/-- Horizontal polynomial for `1`-bits in binary strings: `(1 + u)^n`. -/
@[simp, scoped grind =]
theorem horizPoly_binaryStrings {R : Type*} [Semiring R] (n : ℕ) :
    binaryStrings.horizPoly n R = (1 + Polynomial.X) ^ n := by
  induction n with
  | zero =>
    conv_lhs => dsimp only [horizPoly, binaryStrings]
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      ⟨fun p => Fin.cons (α := fun _ => Bool) p.fst p.snd, fun f => (f 0, fun i => f i.succ),
        fun ⟨b, g⟩ => Prod.ext (Fin.cons_zero (α := fun _ => Bool) b g)
          (funext fun i => Fin.cons_succ (α := fun _ => Bool) b g i),
        fun f => funext fun i => Fin.cases (Fin.cons_zero (α := fun _ => Bool) _ _)
          (fun j => Fin.cons_succ (α := fun _ => Bool) _ _ j) i⟩
    conv_lhs => dsimp only [horizPoly, binaryStrings]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ', add_mul, one_mul,
      ← ih, horizPoly, Finset.mul_sum]
    have hcard : ∀ (b : Bool) (g : Fin n → Bool),
        (Finset.univ.filter fun i : Fin (n + 1) =>
            Fin.cons (α := fun _ => Bool) b g i = true).card =
          (if b = true then 1 else 0) + binaryStrings.param n g := fun b g => by
      dsimp only [binaryStrings]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
    simp only [e, Equiv.coe_fn_mk]
    simp_rw [hcard]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_comm 1, pow_succ']
    exact add_comm _ _

/-- Ordinary BGF of `1`-bits in binary strings: `(1 - (1 + u) z) B(z, u) = 1`. -/
theorem one_sub_mul_bgf_binaryStrings {R : Type*} [Ring R] :
    (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) * binaryStrings.bgf R = 1 :=
  PowerSeries.ext fun n => by
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_bgf, coeff_bgf, horizPoly_binaryStrings,
        horizPoly_binaryStrings, pow_succ', sub_self, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n)]

private theorem bgf_binaryStrings_mul_one_sub {R : Type*} [Ring R] :
    binaryStrings.bgf R * (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) = 1 :=
  PowerSeries.ext fun n => by
    rw [mul_sub, mul_one, map_sub, ← mul_assoc]
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, coeff_bgf, coeff_bgf,
        horizPoly_binaryStrings, horizPoly_binaryStrings, pow_succ, sub_self,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]

/-- Symbolic-method agreement: `SEQ(Z + u Z)` has the same ordinary BGF as `binaryStrings`. -/
theorem bgf_seq_atom_sum_markedAtom {R : Type*} [Ring R] :
    (atom.sum markedAtom).seq.bgf R = binaryStrings.bgf R := by
  have h0 : (atom.sum markedAtom).count 0 = 0 := by
    have h := horizPoly_eval_one (R := ℕ) (atom.sum markedAtom) 0
    simpa [horizPoly_sum, horizPoly_atom, horizPoly_markedAtom] using h.symm
  have hB : (atom.sum markedAtom).bgf R = PowerSeries.C (1 + Polynomial.X) * PowerSeries.X := by
    rw [bgf_sum, bgf_atom, bgf_markedAtom, map_add, map_one, add_mul, one_mul]
  have hseq := hB ▸ one_sub_mul_bgf_seq (R := R) h0
  calc (atom.sum markedAtom).seq.bgf R
      = (binaryStrings.bgf R * (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X)) *
          (atom.sum markedAtom).seq.bgf R := by rw [bgf_binaryStrings_mul_one_sub, one_mul]
    _ = binaryStrings.bgf R * ((1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) *
          (atom.sum markedAtom).seq.bgf R) := mul_assoc _ _ _
    _ = binaryStrings.bgf R := by rw [hseq, mul_one]

private theorem derivative_one_add_X_pow {R : Type*} [CommSemiring R] (n : ℕ) :
    Polynomial.derivative ((1 + Polynomial.X : Polynomial R) ^ n) =
      Polynomial.C (n : R) * (1 + Polynomial.X) ^ (n - 1) := by
  rw [Polynomial.derivative_pow, map_add, Polynomial.derivative_one, Polynomial.derivative_X,
    zero_add, mul_one]

private theorem count_binaryStrings_ne_zero {R : Type*} [CommSemiring R] [NeZero (2 : R)]
    [NoZeroDivisors R] (n : ℕ) : (binaryStrings.count n : R) ≠ 0 := by
  rw [← horizPoly_eval_one, horizPoly_binaryStrings]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    one_add_one_eq_two]
  exact pow_ne_zero n (NeZero.ne 2)

/-- Exact mean number of `1`-bits in a uniform binary string of length `n`: `n / 2`
([FlajoletSedgewick2009, Example III.3, §III.2.1, printed pp. 159–160]). -/
theorem meanParam_binaryStrings {R : Type*} [Field R] [NeZero (2 : R)] (n : ℕ) :
    binaryStrings.meanParam n R = (n : R) / 2 := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  rw [meanParam_eq_bgf _ _ (count_binaryStrings_ne_zero (R := R) n), horizPoly_binaryStrings,
    derivative_one_add_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, one_add_one_eq_two]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ]
    have h2n : (2 : R) ^ n ≠ 0 := pow_ne_zero n h2
    field_simp [h2, h2n]

/-- Exact variance of the number of `1`-bits in a uniform binary string of length `n`: `n / 4`
([FlajoletSedgewick2009, Example III.3, §III.2.1, printed p. 160]). -/
theorem varianceParam_binaryStrings {R : Type*} [Field R] [NeZero (2 : R)] (n : ℕ) :
    binaryStrings.varianceParam n R = (n : R) / 4 := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h4 : (4 : R) ≠ 0 := (show (2 : R) * 2 = 4 by ring) ▸ mul_ne_zero h2 h2
  rw [varianceParam_eq_bgf _ _ (count_binaryStrings_ne_zero (R := R) n), horizPoly_binaryStrings,
    derivative_one_add_X_pow, Polynomial.derivative_C_mul, derivative_one_add_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, one_add_one_eq_two]
  rcases n with _ | _ | n
  · simp
  · simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_div, pow_zero,
      mul_one, pow_one, zero_add]
    field_simp [h2, h4]
    ring
  · rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, pow_succ, pow_succ]
    have h2n : (2 : R) ^ n ≠ 0 := pow_ne_zero n h2
    push_cast
    field_simp [h2, h4, h2n]
    ring

/-- Permutations of `Fin n`, parameterized by the number of disjoint cycles (including fixed
points / 1-cycles), i.e., `Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))`. -/
@[expose] noncomputable def permCycles : ParamClass where
  carrier n := Equiv.Perm (Fin n)
  instFintype _ := inferInstance
  param _ σ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

private theorem card_quotient_sameCycle_eq_stirlingCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) =
      StirlingBellBernoulli.stirlingCycleCount σ := by
  have hsame : ∀ v y : Fin n, σ.SameCycle v y ↔ ∃ t : Fin n, (σ ^ t.val) v = y := fun v y => by
    refine ⟨fun h => ?_, fun ⟨t, ht⟩ => ⟨t.val, by simpa using ht⟩⟩
    by_cases hv : v ∈ σ.supportFinset
    · obtain ⟨i, hi, heq⟩ := h.exists_pow_eq_of_mem_supportFinset hv
      exact ⟨⟨i, hi.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩, heq⟩
    · rw [Equiv.Perm.notMem_supportFinset_iff] at hv
      exact ⟨⟨0, v.pos⟩, by simpa using h.eq_of_left hv⟩
  let S := Finset.univ.filter fun v : Fin n => ∀ t : Fin n, v ≤ (σ ^ t.val) v
  have hbij : Function.Bijective
      (fun v : S => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) v.val) := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq => Subtype.ext ?_, fun q => ?_⟩
    · have h12 : σ.SameCycle v₁ v₂ := Quotient.exact heq
      obtain ⟨t₁, ht₁⟩ := (hsame v₁ v₂).mp h12
      obtain ⟨t₂, ht₂⟩ := (hsame v₂ v₁).mp h12.symm
      exact le_antisymm (ht₁ ▸ (Finset.mem_filter.mp hv₁).right t₁)
        (ht₂ ▸ (Finset.mem_filter.mp hv₂).right t₂)
    · refine Quotient.inductionOn q fun x => ?_
      let orb := Finset.univ.filter (σ.SameCycle x)
      have horb : orb.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, .rfl⟩⟩
      let v := orb.min' horb
      have hxv : σ.SameCycle x v := (Finset.mem_filter.mp (Finset.min'_mem orb horb)).right
      refine ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun t => ?_⟩⟩,
        Quotient.sound hxv.symm⟩
      exact Finset.min'_le orb _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hxv.trans (Equiv.Perm.SameCycle.pow_right .rfl)⟩)
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-- Horizontal polynomial for permutation cycle counts (rising factorial / Stirling numbers of
the first kind): `∏_{j=0}^{n-1} (u + j)`. -/
@[simp, scoped grind =]
theorem horizPoly_permCycles {R : Type*} [CommRing R] (n : ℕ) :
    permCycles.horizPoly n R = ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : R)) := by
  have hle : ∀ σ : Equiv.Perm (Fin n), permCycles.param n σ ≤ n := fun σ => by
    dsimp only [permCycles]
    exact (Nat.card_le_card_of_surjective _ Quotient.mk_surjective).trans_eq (Nat.card_fin n)
  rw [horizPoly_eq_sum_range permCycles n n hle]
  have hcnt : ∀ k, permCycles.countWithParam n k = Nat.stirlingFirst n k := fun k => by
    rw [← StirlingBellBernoulli.card_perm_cycleCount_eq_stirlingFirst n k]
    dsimp only [countWithParam, permCycles]
    exact congrArg Finset.card <| Finset.filter_congr fun σ _ => by
      rw [card_quotient_sameCycle_eq_stirlingCycleCount]
  simp_rw [hcnt]
  rw [← (StirlingBellBernoulli.stirling_pochhammer_expansions R n).left]
  clear hle hcnt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, Polynomial.C_eq_natCast]

private theorem permCycles_moments_ind {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    let P := ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : R))
    P.eval 1 ≠ 0 ∧
      (Polynomial.derivative P).eval 1 / P.eval 1 = (harmonic n : R) ∧
      (Polynomial.derivative (Polynomial.derivative P)).eval 1 / P.eval 1 +
          (Polynomial.derivative P).eval 1 / P.eval 1 -
          ((Polynomial.derivative P).eval 1 / P.eval 1) ^ 2 =
        (harmonic n : R) - ∑ k ∈ Finset.range n, (((k : R) + 1) ^ 2)⁻¹ := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    obtain ⟨hP0, hmean, hvar⟩ := ih
    set P : Polynomial R := ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : R))
    set Q : Polynomial R := Polynomial.X + Polynomial.C (n : R)
    have hPQ : (∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (j : R))) = P * Q :=
      Finset.prod_range_succ _ n
    have hQ1 : Q.eval 1 = (n : R) + 1 := by simp [Q, add_comm]
    have hQ1ne : Q.eval 1 ≠ 0 := by
      rw [hQ1]
      exact Nat.cast_add_one_ne_zero n
    have hdQ : Polynomial.derivative Q = 1 := by simp [Q]
    have hdPQ : Polynomial.derivative (P * Q) = Polynomial.derivative P * Q + P := by
      rw [Polynomial.derivative_mul, hdQ, mul_one]
    have hddPQ : Polynomial.derivative (Polynomial.derivative (P * Q)) =
        Polynomial.derivative (Polynomial.derivative P) * Q + 2 * Polynomial.derivative P := by
      rw [hdPQ, map_add, Polynomial.derivative_mul, hdQ, mul_one]
      ring
    have hPQ0 : (P * Q).eval 1 ≠ 0 := by
      rw [Polynomial.eval_mul]
      exact mul_ne_zero hP0 hQ1ne
    have hharm : (harmonic (n + 1) : R) = (harmonic n : R) + ((n : R) + 1)⁻¹ := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
    have hn1 : (n : R) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    refine ⟨hPQ ▸ hPQ0, ?_, ?_⟩
    · rw [hPQ, hdPQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hharm, ← hmean,
        hQ1]
      field_simp
    · have hsum : (∑ k ∈ Finset.range n, (((k : R) + 1) ^ 2)⁻¹) =
          (harmonic n : R) -
            ((Polynomial.derivative (Polynomial.derivative P)).eval 1 / P.eval 1 +
              (Polynomial.derivative P).eval 1 / P.eval 1 -
              ((Polynomial.derivative P).eval 1 / P.eval 1) ^ 2) := by
        linear_combination hvar
      rw [hPQ, hddPQ, hdPQ, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Finset.sum_range_succ, hharm, hsum, ← hmean, hQ1]
      field_simp
      ring

/-- **Mean Cycles in a Random Permutation**
([FlajoletSedgewick2009, Example III.4, §III.2.1, Eq. (11), printed p. 160]; also
[FlajoletSedgewick2009, Example II.12, §II.4, printed p. 122]): `E_n[cycles] = H_n`,
the `n`-th harmonic number. -/
theorem meanParam_permCycles {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    permCycles.meanParam n R = (harmonic n : R) := by
  have hC : (permCycles.count n : R) ≠ 0 :=
    (horizPoly_eval_one (R := R) permCycles n).symm ▸ (horizPoly_permCycles (R := R) n).symm ▸
      (permCycles_moments_ind (R := R) n).left
  rw [meanParam_eq_bgf _ _ hC, horizPoly_permCycles]
  exact (permCycles_moments_ind (R := R) n).right.left

/-- **Variance of Cycles in a Random Permutation**
([FlajoletSedgewick2009, Example III.4, §III.2.1, Eq. (13), printed p. 160]):
`Var_n[cycles] = H_n - ∑_{k=1}^n 1 / k²`. -/
theorem varianceParam_permCycles {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    permCycles.varianceParam n R =
      (harmonic n : R) - ∑ k ∈ Finset.range n, (((k : R) + 1) ^ 2)⁻¹ := by
  have hC : (permCycles.count n : R) ≠ 0 :=
    (horizPoly_eval_one (R := R) permCycles n).symm ▸ (horizPoly_permCycles (R := R) n).symm ▸
      (permCycles_moments_ind (R := R) n).left
  rw [varianceParam_eq_bgf _ _ hC, horizPoly_permCycles]
  exact (permCycles_moments_ind (R := R) n).right.right

/-- Integer compositions of `n`, parameterized by the number of summands (`Composition.length`). -/
@[expose] def compositions : ParamClass where
  carrier n := Composition n
  instFintype _ := inferInstance
  param _ c := c.length

/-- At size `0`, the unique empty composition has `0` summands, so `horizPoly 0 = 1`. -/
@[simp, scoped grind =]
theorem horizPoly_compositions_zero {R : Type*} [Semiring R] :
    compositions.horizPoly 0 R = 1 := by
  let : Unique (Composition 0) :=
    ⟨⟨⟨[], fun h => absurd h List.not_mem_nil, rfl⟩⟩, fun _ => Composition.ext (by simp)⟩
  conv_lhs => dsimp only [horizPoly, compositions]
  rw [Fintype.sum_unique]
  exact pow_zero _

private theorem horizPoly_compositions_rec {R : Type*} [Semiring R] (n : ℕ) :
    compositions.horizPoly (n + 1) R =
      ∑ k ∈ Finset.range (n + 1), Polynomial.X * compositions.horizPoly (n - k) R := by
  conv_lhs => dsimp only [horizPoly, compositions]
  rw [← Equiv.sum_comp (compositionSuccEquiv n).symm, Fintype.sum_sigma]
  have hlen : ∀ (k : Fin (n + 1)) (c : Composition (n - k.val)),
      ((compositionSuccEquiv n).symm ⟨k, c⟩).length = c.length + 1 := fun _ _ => rfl
  simp_rw [hlen]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ c : Composition (n - k),
    (Polynomial.X : Polynomial R) ^ (c.length + 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [horizPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => pow_succ' _ _

/-- Horizontal polynomial for the number of summands in integer compositions of `n ≥ 1`:
`u (1 + u)^{n - 1}`. -/
theorem horizPoly_compositions {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    compositions.horizPoly n R = Polynomial.X * (1 + Polynomial.X) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.succ_sub_one]
  induction m with
  | zero => simp [horizPoly_compositions_rec]
  | succ m ih =>
    rw [horizPoly_compositions_rec (m + 1), Finset.sum_range_succ', Nat.sub_zero]
    have htail : (∑ k ∈ Finset.range (m + 1),
        Polynomial.X * compositions.horizPoly (m + 1 - (k + 1)) R) =
        compositions.horizPoly (m + 1) R := by
      rw [horizPoly_compositions_rec m]
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ]
    rw [htail, ih, pow_succ', add_mul, one_mul, mul_add]

/-- Symbolic-method agreement ([FlajoletSedgewick2009, Example III.5, §III.3, Eq. (21),
printed pp. 166–167]): `SEQ(u SEQ_{≥1}(Z))` has the same ordinary BGF as `compositions`,
namely `(1 - z) / (1 - (1 + u) z)`. -/
theorem bgf_seq_mark_pos_seq_atom {R : Type*} [Ring R] :
    atom.seq.pos.mark.seq.bgf R = compositions.bgf R := by
  have h0a : atom.count 0 = 0 := by
    have h := horizPoly_eval_one (R := ℕ) atom 0
    simpa [horizPoly_atom] using h.symm
  have h0m : atom.seq.pos.mark.count 0 = 0 := by
    have h := horizPoly_eval_one (R := ℕ) atom.seq.pos.mark 0
    simpa [horizPoly_mark, horizPoly_pos_zero] using h.symm
  have hS : (1 - PowerSeries.X) * atom.seq.bgf R = 1 := by
    simpa only [bgf_atom] using one_sub_mul_bgf_seq (R := R) h0a
  have hM : atom.seq.pos.mark.bgf R = PowerSeries.C Polynomial.X * (atom.seq.bgf R - 1) := by
    rw [bgf_mark, bgf_pos, horizPoly_seq_zero, map_one]
  have hrel : (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) *
      atom.seq.pos.mark.seq.bgf R = 1 - PowerSeries.X := by
    have hfactor : (1 - PowerSeries.X) * (1 - atom.seq.pos.mark.bgf R) =
        1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X := by
      rw [hM, mul_sub, mul_one, ← mul_assoc,
        show (1 - PowerSeries.X) * PowerSeries.C (Polynomial.X : Polynomial R) =
            PowerSeries.C Polynomial.X * (1 - PowerSeries.X) by
          rw [sub_mul, one_mul, mul_sub, mul_one,
            (PowerSeries.commute_X (PowerSeries.C (Polynomial.X : Polynomial R))).symm.eq],
        mul_assoc, mul_sub, mul_one, hS, sub_sub_cancel, map_add, map_one, add_mul, one_mul]
      abel
    rw [← hfactor, mul_assoc, one_sub_mul_bgf_seq (R := R) h0m, mul_one]
  have hcomp : binaryStrings.bgf R * (1 - PowerSeries.X) = compositions.bgf R :=
    PowerSeries.ext fun n => by
      rw [mul_sub, mul_one, map_sub]
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_succ_mul_X, coeff_bgf, coeff_bgf, coeff_bgf,
          horizPoly_binaryStrings, horizPoly_binaryStrings,
          horizPoly_compositions (Nat.succ_pos n), Nat.succ_sub_one, pow_succ', add_mul,
          one_mul, add_sub_cancel_left]
  calc atom.seq.pos.mark.seq.bgf R
      = (binaryStrings.bgf R * (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X)) *
          atom.seq.pos.mark.seq.bgf R := by rw [bgf_binaryStrings_mul_one_sub, one_mul]
    _ = binaryStrings.bgf R * ((1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) *
          atom.seq.pos.mark.seq.bgf R) := mul_assoc _ _ _
    _ = compositions.bgf R := by rw [hrel, hcomp]

private theorem count_compositions_succ_ne_zero {R : Type*} [CommSemiring R] [NeZero (2 : R)]
    [NoZeroDivisors R] (m : ℕ) : (compositions.count (m + 1) : R) ≠ 0 := by
  rw [← horizPoly_eval_one, horizPoly_compositions (Nat.succ_pos m), Nat.succ_sub_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, one_mul, one_add_one_eq_two]
  exact pow_ne_zero m (NeZero.ne 2)

/-- **Mean Number of Summands in Integer Compositions** (`n ≥ 1`; total-summands mean clause of
[FlajoletSedgewick2009, Example III.6 and Proposition III.4, §III.3, printed pp. 167–169,
specifically p. 168]): `E_n[length] = (n + 1) / 2`. -/
theorem meanParam_compositions {R : Type*} [Field R] [NeZero (2 : R)] {n : ℕ} (hn : 1 ≤ n) :
    compositions.meanParam n R = ((n : R) + 1) / 2 := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [meanParam_eq_bgf _ _ (count_compositions_succ_ne_zero (R := R) m),
    horizPoly_compositions (Nat.succ_pos m), Nat.succ_sub_one, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, derivative_one_add_X_pow]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_X, one_add_one_eq_two, one_mul]
  cases m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, div_one, Nat.cast_one]
    field_simp [h2]
    ring
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ]
    have h2m : (2 : R) ^ m ≠ 0 := pow_ne_zero m h2
    push_cast
    field_simp [h2, h2m]
    ring

/-- **Variance of Summands in Integer Compositions** (`n ≥ 1`; exact standard deviation
`½ √(n - 1)` in [FlajoletSedgewick2009, Example III.6, §III.3, printed pp. 167–169, specifically
p. 168]): `Var_n[length] = (n - 1) / 4`. -/
theorem varianceParam_compositions {R : Type*} [Field R] [NeZero (2 : R)] {n : ℕ} (hn : 1 ≤ n) :
    compositions.varianceParam n R = ((n : R) - 1) / 4 := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h4 : (4 : R) ≠ 0 := (show (2 : R) * 2 = 4 by ring) ▸ mul_ne_zero h2 h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [varianceParam_eq_bgf _ _ (count_compositions_succ_ne_zero (R := R) m),
    horizPoly_compositions (Nat.succ_pos m), Nat.succ_sub_one, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, derivative_one_add_X_pow, map_add, derivative_one_add_X_pow,
    Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul,
    derivative_one_add_X_pow]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_X, one_add_one_eq_two, one_mul]
  rcases m with _ | _ | m
  · simp
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, Nat.cast_add]
    field_simp [h2, h4]
    ring
  · rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, pow_succ, pow_succ]
    have h2m : (2 : R) ^ m ≠ 0 := pow_ne_zero m h2
    push_cast
    field_simp [h2, h4, h2m]
    ring

/-! ### Inline numerical boundary checks -/

private example :
    compositions.meanParam 0 ℚ = 0 ∧
    empty.meanParam 0 ℚ = 0 ∧
    binaryStrings.meanParam 2 ℚ = 1 ∧
    binaryStrings.varianceParam 2 ℚ = 1 / 2 ∧
    binaryStrings.factorialMomentParam 2 2 ℚ = 1 / 2 ∧
    (atom.sum markedAtom).horizPoly 1 ℚ = 1 + Polynomial.X := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun p => ![p.fst, p.snd], fun f => (f 0, f 1), fun ⟨_, _⟩ => rfl,
      fun f => funext fun i => by fin_cases i <;> rfl⟩
  have hcard : (binaryStrings.count 2 : ℚ) = 4 := by
    dsimp only [count, binaryStrings]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hmean2 : binaryStrings.meanParam 2 ℚ = 1 := by
    rw [meanParam, hcard]
    change (∑ x : Fin 2 → Bool, ((Finset.univ.filter fun i : Fin 2 => x i = true).card : ℚ)) / 4 = 1
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, Finset.card_filter, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨?_, ?_, hmean2, ?_, ?_, ?_⟩
  · have hC : (compositions.count 0 : ℚ) ≠ 0 := by
      rw [← horizPoly_eval_one, horizPoly_compositions_zero, Polynomial.eval_one]
      norm_num
    rw [meanParam_eq_bgf _ _ hC, horizPoly_compositions_zero, Polynomial.derivative_one,
      Polynomial.eval_zero, zero_div]
  · rw [meanParam, count, div_eq_zero_iff]
    exact Or.inr (Nat.cast_eq_zero.mpr Fintype.card_empty)
  · rw [varianceParam, hcard, hmean2]
    change (∑ x : Fin 2 → Bool,
      (((Finset.univ.filter fun i : Fin 2 => x i = true).card : ℚ) - 1) ^ 2) / 4 = 1 / 2
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, Finset.card_filter, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · have hC : (binaryStrings.count 2 : ℚ) ≠ 0 := by rw [hcard]; norm_num
    rw [factorialMomentParam_eq_ebgf _ _ _ hC, coeff_ebgf, Polynomial.smul_eq_C_mul,
      Polynomial.iterate_derivative_C_mul, Polynomial.eval_C_mul, Polynomial.eval_C_mul,
      horizPoly_binaryStrings, Function.iterate_succ_apply, Function.iterate_one,
      derivative_one_add_X_pow, Polynomial.derivative_C_mul, derivative_one_add_X_pow]
    norm_num
  · simp [horizPoly_sum, horizPoly_atom, horizPoly_markedAtom]

end ParamClass

end Cslib.Combinatorics.Analytic
