/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Chebotarev's prime-DFT minor dichotomy, DFT rigidity pincer, and Tao–Meshulam uncertainty

Purely algebraic formalization (without `Real` or `Complex`) of Chebotarev's prime-order discrete
Fourier transform minor theorem, positive-characteristic minor dichotomies, prime/composite DFT
matrix rigidity bounds with `{-1, 0, 1}` rational cyclotomic descent, and the finite-abelian-group
Fourier uncertainty principles of Tao and Meshulam:

1. **Chebotarev's theorem and characteristic dichotomies:** Using Frenkel's shifted-Taylor
   generalized Vandermonde valuation of `det ((1 + X) ^ (u_a * v_b))` in `ℤ[X]` together with
   Eisenstein irreducibility of `((1 + X) ^ p - 1) / X`, `rootDFTMatrix K n ζ` over a
   characteristic-zero field `K` and primitive `n`-th root of unity `ζ` is totally regular if and
   only if `n = 1 ∨ n.Prime`. Over arbitrary fields `K`, border minors (`k ≤ 2` or `p - 2 ≤ k`) of
   prime `rootDFTMatrix K p ζ` are unconditionally nonsingular, total regularity holds over every
   field for `n ∈ {1, 2, 3, 5}`, fails for every composite `n`, and at `n = 7` holds if and only if
   `ringChar K ≠ 2` (with an explicit counterexample over `𝔽_8` of support sizes `3 + 4 = 7 < 8`).
2. **Prime/composite DFT rigidity pincer and `{-1, 0, 1}` rational descent:** Discrete Reiman pair
   counting gives a rank-`1` rigidity lower bound for totally regular matrices, complemented by a
   universal `C_6`-spike rank-`1` upper bound `rigidity 1 ≤ n ^ 2 - 3 * n + 3 < (n - 1) ^ 2` for
   all `n ≥ 3`. Together these pin exact all-field rank-`1` rigidities at `n ∈ {2, 3, 4, 5}`,
   separate composite `n ∈ {4, 6}` strictly below the universal Reiman threshold for totally regular
   matrices, bound composite rank-`a` rigidity via Pillai periodic row-folding, establish the
   all-rank Shokrollahi–Spielman–Stemann convex-binomial lower bound for prime `rootDFTMatrix`, and
   descend it to the explicit parameter-free `{-1, 0, 1}` matrix `cyclotomicPrimeDFTSquare ℚ p`.
   Linear-rank (`r = Θ(p)`) Valiant rigidity for prime `DFT_p` remains open.
3. **Tao's prime uncertainty principle and Meshulam's finite-abelian-group uncertainty theorem:**
   Over characteristic-zero fields, nonzero functions on `ZMod p` satisfy
   `p + 1 ≤ |supp(f)| + |supp(zmodDFT ζ f)|` with exact bijective support attainment and
   one-dimensional scalar uniqueness on every pair of nonempty subsets of cardinalities summing to
   `p + 1`. On arbitrary finite abelian products `∀ t : Fin r, ZMod (ns t)` of order
   `n = ∏ t, ns t`, every nonzero `f` with `|supp(f)| ≤ k` satisfies
   `meshulamBound n k ≤ |supp(abelianDFT ζ f)|`, with exact equality attained for every
   `1 ≤ k ≤ n`.

## Main definitions

* `Matrix.rootDFTMatrix`: the `n × n` discrete Fourier transform matrix
  `(i, j) ↦ ζ ^ (i.val * j.val)`.
* `Matrix.cyclotomicPrimeDFT`: computable `{-1, 0, 1}` Galois power-basis expansion of prime
  `DFT_p`.
* `Matrix.cyclotomicPrimeDFTSquare`: square `((p - 1) * p) × ((p - 1) * p)` `{-1, 0, 1}` matrix
  tiling `p - 1` horizontal copies of `cyclotomicPrimeDFT`.
* `Matrix.zmodDFT`: discrete Fourier transform on `ZMod n` associated with `ζ`.
* `Matrix.abelianDFT`: discrete Fourier transform on a finite abelian product
  `∀ t : Fin r, ZMod (ns t)`.
* `Matrix.meshulamBound`: Meshulam's exact finite-abelian-group uncertainty bound function.

## Main results

* `Matrix.ringChar_ne_of_isPrimitiveRoot_prime`: a field with a primitive `p`-th root of unity for
  prime `p` has characteristic distinct from `p`.
* `Matrix.chebotarev_shifted_det_valuation`: shifted-Taylor generalized Vandermonde valuation of
  `det ((1 + X) ^ (u_a * v_b))` in `ℤ[X]`.
* `Matrix.isTotallyRegular_rootDFTMatrix_of_prime`,
  `Matrix.not_isTotallyRegular_rootDFTMatrix_of_mul`,
  `Matrix.isTotallyRegular_rootDFTMatrix_iff`: Chebotarev's theorem and the characteristic-zero
  total-regularity dichotomy.
* `Matrix.det_submatrix_rootDFTMatrix_prime_ne_zero_of_border`,
  `Matrix.isTotallyRegular_rootDFTMatrix_small`,
  `Matrix.isTotallyRegular_rootDFTMatrix_seven_iff`,
  `Matrix.exists_charTwo_rootDFTMatrix_seven_counterexample`: all-characteristic border minors,
  unconditional total regularity for `n ∈ {1, 2, 3, 5}`, and the `n = 7` characteristic-`2`
  dichotomy with an explicit `𝔽_8` counterexample.
* `Matrix.IsTotallyRegular.choose_two_sub_rigidity_one_le`,
  `Matrix.rigidity_one_rootDFTMatrix_le_spike`: discrete Reiman rank-`1` lower bound for totally
  regular matrices and universal `C_6`-spike rank-`1` upper bound for `rootDFTMatrix`.
* `Matrix.rigidity_one_rootDFTMatrix_two`, `Matrix.rigidity_one_rootDFTMatrix_three`,
  `Matrix.rigidity_one_rootDFTMatrix_five`,
  `Matrix.rigidity_one_rootDFTMatrix_four_lt_totallyRegular`,
  `Matrix.rigidity_one_rootDFTMatrix_six_lt_totallyRegular`: exact rank-`1` rigidities at
  `n ∈ {2, 3, 4, 5}` and strict sub-Reiman composite separation at `n ∈ {4, 6}`.
* `Matrix.rigidity_rootDFTMatrix_mul_le_pillai`,
  `Matrix.rootDFTMatrix_prime_choose_rigidity_lb`,
  `Matrix.cyclotomicPrimeDFTSquare_choose_rigidity_lb`: Pillai composite periodic row-folding,
  all-rank Shokrollahi–Spielman–Stemann prime-DFT rigidity lower bound, and `{-1, 0, 1}` rational
  cyclotomic descent.
* `Matrix.tao_prime_uncertainty`, `Matrix.tao_exists_exact_support_and_unique`: Tao's `p + 1`
  prime-order uncertainty inequality, bijective support attainment, and scalar uniqueness.
* `Matrix.meshulamBound_prime`, `Matrix.meshulamBound_dvd`, `Matrix.le_mul_meshulamBound`,
  `Matrix.abelianDFT_support_ge_meshulamBound`,
  `Matrix.exists_abelianDFT_support_eq_meshulamBound`, `Matrix.zmodDFT_meshulam_pincer`:
  Meshulam's finite-abelian-group uncertainty inequality, exact attainment across all `1 ≤ k ≤ n`,
  and cyclic specialization.

## References

* N. G. Chebotarev, 1926 (exact locator not verified offline).
* P. E. Frenkel, *Simple proof of Chebotarev's theorem on roots of unity*, Proc. Amer. Math. Soc.
  132(1):33–35, 2004 (exact locator not verified offline).
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121–127, 2005 (exact locator not verified offline).
* R. Meshulam, *An uncertainty inequality for finite abelian groups*, European J. Combin.
  27(1):63–67, 2006 (exact locator not verified offline).
* M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix rigidity*, Inform.
  Process. Lett. 64(6):283–285, 1997 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

/-! ### 1. DFT matrix & Chebotarev's prime-DFT minor theorem across all characteristics -/

/-- The `n × n` discrete Fourier transform matrix `(i, j) ↦ ζ ^ (i.val * j.val)` over `R`. -/
@[expose] def rootDFTMatrix (R : Type*) [CommRing R] (n : ℕ) (ζ : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ζ ^ (i.val * j.val)

/-- Entry of `rootDFTMatrix` at `(i, j)`. -/
@[simp] theorem rootDFTMatrix_apply {R : Type*} [CommRing R] (n : ℕ) (ζ : R) (i j : Fin n) :
    rootDFTMatrix R n ζ i j = ζ ^ (i.val * j.val) := rfl

/-- Any field containing a primitive `p`-th root of unity for prime `p` has characteristic
different from `p`. -/
theorem ringChar_ne_of_isPrimitiveRoot_prime {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) : ringChar K ≠ p := by
  intro hc
  have hp0 : (p : K) = 0 := by
    have hchar : CharP K (ringChar K) := ringChar.charP K
    rw [hc] at hchar
    exact @CharP.cast_eq_zero K _ p hchar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hexp : ζ ^ (m + 1) = (ζ - 1) ^ (m + 1) + 1 := by
    have h1 : (ζ - 1) + 1 = ζ := sub_add_cancel ζ 1
    rw [← h1, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m,
        (ζ - 1) ^ (k + 1) * (1 : K) ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : K) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
      obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hklt
      rw [hq, Nat.cast_mul, hp0, zero_mul, mul_zero]
    rw [hmid, zero_add]
    simp only [Nat.sub_self, Nat.sub_zero, pow_zero, one_pow, mul_one,
      Nat.choose_self, Nat.choose_zero_right, Nat.cast_one]
    ring
  rw [hζ.pow_eq_one] at hexp
  have hsub0 : (ζ - 1) ^ (m + 1) = 0 := by linear_combination -hexp
  exact hζ.sub_one_ne_zero hp.one_lt (eq_zero_of_pow_eq_zero hsub0)

private theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_one_add_X_pow (N r : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ N).coeff r = (N.choose r : ℤ) := by
  rw [add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow, poly_sum_coeff]
  have hterm : ∀ b : ℕ, (Polynomial.X ^ b * (1 : Polynomial ℤ) ^ (N - b) *
      (N.choose b : Polynomial ℤ)).coeff r =
      (N.choose b : ℤ) * (if r = b then 1 else 0) := fun b => by
    rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
  simp_rw [hterm]
  by_cases hr : r ≤ N
  · rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, mul_one]
    · intro b _ hbr
      simp only [hbr.symm, ↓reduceIte, mul_zero]
    · intro hr'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hr'
  · push Not at hr
    rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : r ≠ b := by
      have hbn : b < N + 1 := Finset.mem_range.mp hb
      omega
    simp only [hbr, ↓reduceIte, mul_zero]

private theorem coeff_prod_fin {k : ℕ} (g : Fin k → Polynomial ℤ) (m : ℕ) :
    (∏ a : Fin k, g a).coeff m =
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
        (fun r => ∑ a : Fin k, r a = m), ∏ a : Fin k, (g a).coeff (r a) := by
  induction k generalizing m with
  | zero =>
    by_cases hm : m = 0
    · subst hm
      have huniq : ((Fintype.piFinset fun _ : Fin 0 => Finset.range 1).filter
          (fun r : Fin 0 → ℕ => ∑ a : Fin 0, r a = 0)) = {Fin.elim0} := by
        ext r
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton]
        exact ⟨fun _ => funext fun a => Fin.elim0 a,
          fun _ => ⟨fun a => Fin.elim0 a, by simp only [Finset.univ_eq_empty, Finset.sum_empty]⟩⟩
      rw [Nat.zero_add, huniq, Finset.sum_singleton]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one, ↓reduceIte]
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one, hm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      have hsum : ∑ a : Fin 0, r a = m := (Finset.mem_filter.mp hr).right
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact absurd hsum.symm hm
  | succ k ih =>
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
    simp_rw [ih (fun i => g i.succ), Finset.mul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine (Finset.sum_fiberwise_of_maps_to (g := fun r => r 0)
      (t := Finset.range (m + 1)) (fun r hr => (Fintype.mem_piFinset.mp
        (Finset.mem_filter.mp hr).left) 0) _).symm.trans ?_
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    dsimp only
    have hr0_le : r0 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)
    refine Finset.sum_bij
      (fun r _ => fun i => r i.succ)
      (fun r hr => ?_)
      (fun r₁ hr₁ r₂ hr₂ h => ?_)
      (fun t ht => ?_)
      (fun r hr => by
        rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hr).right])
    · rcases Finset.mem_filter.mp hr with ⟨hr_in, hr_eq⟩
      rcases Finset.mem_filter.mp hr_in with ⟨_, hr_sum⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · rw [Fin.sum_univ_succ, hr_eq] at hr_sum
        exact Finset.mem_range.mpr (by
          have hle : r i.succ ≤ ∑ j : Fin k, r j.succ :=
            Finset.single_le_sum (f := fun j : Fin k => r j.succ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega)
      · rw [Fin.sum_univ_succ, hr_eq] at hr_sum
        dsimp only
        omega
    · rcases Finset.mem_filter.mp hr₁ with ⟨_, hr1_0⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨_, hr2_0⟩
      ext a
      refine Fin.cases ?_ (fun i => congrFun h i) a
      exact hr1_0.trans hr2_0.symm
    · rcases Finset.mem_filter.mp ht with ⟨ht_pi, ht_sum⟩
      refine ⟨Fin.cons r0 t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩,
        funext fun _ => rfl⟩
      · refine Fintype.mem_piFinset.mpr fun a => Fin.cases hr0 (fun i => ?_) a
        have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp ht_pi i)
        simp only [Fin.cons_succ]
        exact Finset.mem_range.mpr (by omega)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega

private noncomputable def descPoly (d : ℕ) : Polynomial ℤ :=
  ∏ t ∈ Finset.range d, (Polynomial.X - Polynomial.C (t : ℤ))

private theorem descPoly_monic (d : ℕ) : (descPoly d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (t : ℤ)

private theorem descPoly_natDegree (d : ℕ) : (descPoly d).natDegree = d := by
  induction d with
  | zero => simp only [descPoly, Finset.range_zero, Finset.prod_empty, Polynomial.natDegree_one]
  | succ d ih =>
    rw [descPoly, Finset.prod_range_succ, ← descPoly,
      (descPoly_monic d).natDegree_mul (Polynomial.monic_X_sub_C (d : ℤ)),
      ih, Polynomial.natDegree_X_sub_C]

private theorem descPoly_eval_nat (d N : ℕ) :
    (descPoly d).eval (N : ℤ) = (d.factorial : ℤ) * (N.choose d : ℤ) := by
  induction d with
  | zero =>
    simp only [descPoly, Finset.range_zero, Finset.prod_empty, Polynomial.eval_one,
      Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right, mul_one]
  | succ d ih =>
    rw [descPoly, Finset.prod_range_succ, Polynomial.eval_mul, ← descPoly, ih,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hN : d ≤ N
    · have hdesc1 := Nat.descFactorial_eq_factorial_mul_choose N d
      have hdesc2 := Nat.descFactorial_eq_factorial_mul_choose N (d + 1)
      have hsucc := Nat.descFactorial_succ N d
      have hcast : (N : ℤ) - (d : ℤ) = ((N - d : ℕ) : ℤ) := (Int.ofNat_sub hN).symm
      rw [hcast]
      have hnat : (d + 1).factorial * N.choose (d + 1) = (N - d) * (d.factorial * N.choose d) := by
        rw [← hdesc2, ← hdesc1, hsucc]
      exact_mod_cast (by rw [hnat]; ring :
        d.factorial * N.choose d * (N - d) = (d + 1).factorial * N.choose (d + 1))
    · push Not at hN
      have hc1 : N.choose d = 0 := Nat.choose_eq_zero_of_lt hN
      have hc2 : N.choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hc1, hc2]
      simp only [Nat.cast_zero, mul_zero, zero_mul]

private theorem prod_fin_sum {k : ℕ} (t : Fin k → Finset ℕ) (c : Fin k → ℕ → ℤ) :
    (∏ b : Fin k, ∑ s ∈ t b, c b s) =
      ∑ s ∈ Fintype.piFinset t, ∏ a : Fin k, c a (s a) := by
  induction k with
  | zero =>
    have huniq : Fintype.piFinset t = {Fin.elim0} := by
      ext r
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩
    rw [huniq, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih (fun i => t i.succ) (fun i => c i.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    refine (Finset.sum_fiberwise_of_maps_to (g := fun s => s 0) (t := t 0)
      (fun s hs => Fintype.mem_piFinset.mp hs 0) _).symm.trans ?_
    refine Finset.sum_congr rfl fun s0 hs0 => ?_
    refine Finset.sum_bij
      (fun s _ => fun i => s i.succ)
      (fun s hs => Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp hs).left i.succ)
      (fun s₁ hs₁ s₂ hs₂ h => ?_)
      (fun r hr => ⟨Fin.cons s0 r, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
        Fin.cases hs0 (fun i => Fintype.mem_piFinset.mp hr i) a, rfl⟩, funext fun _ => rfl⟩)
      (fun s hs => by
        rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hs).right])
    rcases Finset.mem_filter.mp hs₁ with ⟨_, hs1_0⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨_, hs2_0⟩
    ext a
    exact Fin.cases (hs1_0.trans hs2_0.symm) (fun i => congrFun h i) a

private theorem det_sum_rows {k : ℕ} (t : Fin k → Finset ℕ) (c : Fin k → ℕ → Fin k → ℤ) :
    (Matrix.of fun a b : Fin k => ∑ s ∈ t a, c a s b).det =
      ∑ s ∈ Fintype.piFinset t, (Matrix.of fun a b : Fin k => c a (s a) b).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hrow : ∀ σ : Equiv.Perm (Fin k),
      (∏ b : Fin k, (Matrix.of fun a b' : Fin k => ∑ s ∈ t a, c a s b')ᵀ (σ b) b) =
        ∑ s ∈ Fintype.piFinset t, ∏ a : Fin k, c a (s a) (σ a) := fun σ => by
    simpa only [Matrix.transpose_apply, Matrix.of_apply] using
      prod_fin_sum t (fun b s => c b s (σ b))
  simp_rw [hrow, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k => c a (s a) b), Matrix.det_apply]
  rfl

private theorem sum_fin_val (k : ℕ) : ∑ t : Fin k, t.val = k.choose 2 := by
  induction k with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_zero_succ]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      change (k + 1).choose (1 + 1) = k + k.choose (1 + 1)
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    omega

private theorem strictMono_fin_le {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) :
    ∀ t : Fin k, t.val ≤ f t := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hprev : n ≤ f ⟨n, Nat.lt_of_succ_lt hn⟩ := ih (Nat.lt_of_succ_lt hn)
    have hlt : f ⟨n, Nat.lt_of_succ_lt hn⟩ < f ⟨n + 1, hn⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)

private theorem choose_two_le_sum_of_injective {k : ℕ} {s : Fin k → ℕ}
    (hs : Function.Injective s) :
    k.choose 2 ≤ ∑ a : Fin k, s a ∧
      (∑ a : Fin k, s a = k.choose 2 →
        ∃ π : Equiv.Perm (Fin k), ∀ a : Fin k, s a = (π a).val) := by
  let τ : Equiv.Perm (Fin k) := Tuple.sort s
  have hmono : Monotone (s ∘ τ) := Tuple.monotone_sort s
  have hinj : Function.Injective (s ∘ τ) := hs.comp τ.injective
  have hstrict : StrictMono (s ∘ τ) := hmono.strictMono_of_injective hinj
  have hpt : ∀ t : Fin k, t.val ≤ s (τ t) := strictMono_fin_le hstrict
  have hsum_eq : ∑ t : Fin k, s (τ t) = ∑ a : Fin k, s a := Equiv.sum_comp τ s
  have hle : k.choose 2 ≤ ∑ a : Fin k, s a := by
    rw [← sum_fin_val k, ← hsum_eq]
    exact Finset.sum_le_sum fun t _ => hpt t
  refine ⟨hle, fun heq => ⟨τ.symm, fun a => ?_⟩⟩
  have hall : ∀ t ∈ (Finset.univ : Finset (Fin k)), t.val = s (τ t) :=
    (Finset.sum_eq_sum_iff_of_le fun t _ => hpt t).mp
      ((sum_fin_val k).trans (heq.symm.trans hsum_eq.symm))
  have hτ : (τ.symm a).val = s (τ (τ.symm a)) := hall (τ.symm a) (Finset.mem_univ _)
  rw [Equiv.apply_symm_apply] at hτ
  exact hτ.symm

private theorem factorial_mul_det_choose_eq {k : ℕ} (u v r : Fin k → ℕ) :
    (∏ a : Fin k, ((r a).factorial : ℤ)) *
        (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det =
      ∑ s ∈ Fintype.piFinset (fun a : Fin k => Finset.range (r a + 1)),
        (∏ a : Fin k, (descPoly (r a)).coeff (s a) * (u a : ℤ) ^ (s a)) *
          (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a)).det := by
  have hcol := Matrix.det_mul_column (fun a : Fin k => ((r a).factorial : ℤ))
    (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ))
  rw [← hcol]
  have hentry : (Matrix.of fun a b : Fin k =>
      ((r a).factorial : ℤ) * (Matrix.of fun a' b' : Fin k =>
        (((u a' * v b').choose (r a') : ℕ) : ℤ)) a b) =
      Matrix.of fun a b : Fin k => ∑ s ∈ Finset.range (r a + 1),
        ((descPoly (r a)).coeff s * (u a : ℤ) ^ s) * (v b : ℤ) ^ s := by
    ext a b
    simp only [Matrix.of_apply, ← descPoly_eval_nat (r a) (u a * v b)]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (descPoly_natDegree (r a)).le)]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast
    ring
  rw [hentry, det_sum_rows]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcol2 := Matrix.det_mul_column
    (fun a : Fin k => (descPoly (r a)).coeff (s a) * (u a : ℤ) ^ (s a))
    (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a))
  exact hcol2

private theorem det_pow_eq_zero_of_le_choose_two {k : ℕ} (v : Fin k → ℕ) {r s : Fin k → ℕ}
    (hs : s ∈ Fintype.piFinset fun a : Fin k => Finset.range (r a + 1))
    (hr : ∑ a : Fin k, r a ≤ k.choose 2)
    (hne : ¬ (s = r ∧ ∃ π : Equiv.Perm (Fin k), r = fun a => (π a).val)) :
    (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (s a)).det = 0 := by
  by_cases hinj : Function.Injective s
  · exfalso
    have hs_pt : ∀ a ∈ (Finset.univ : Finset (Fin k)), s a ≤ r a := fun a _ =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hs a))
    obtain ⟨hch, hperm⟩ := choose_two_le_sum_of_injective hinj
    have hs_le : ∑ a : Fin k, s a ≤ ∑ a : Fin k, r a := Finset.sum_le_sum hs_pt
    have hs_sum : ∑ a : Fin k, s a = k.choose 2 := le_antisymm (hs_le.trans hr) hch
    have hsr : ∀ a ∈ (Finset.univ : Finset (Fin k)), s a = r a :=
      (Finset.sum_eq_sum_iff_of_le hs_pt).mp (hs_sum.trans (le_antisymm hr (hch.trans hs_le)).symm)
    obtain ⟨π, hπ⟩ := hperm hs_sum
    exact hne ⟨funext fun a => hsr a (Finset.mem_univ a),
      π, funext fun a => (hsr a (Finset.mem_univ a)).symm.trans (hπ a)⟩
  · obtain ⟨a₁, a₂, heq, hne_a⟩ : ∃ a₁ a₂ : Fin k, s a₁ = s a₂ ∧ a₁ ≠ a₂ := by
      by_contra hall
      exact hinj fun a₁ a₂ h => by_contra fun hne' => hall ⟨a₁, a₂, h, hne'⟩
    exact Matrix.det_zero_of_row_eq hne_a (funext fun b => by simp only [Matrix.of_apply, heq])

private theorem det_choose_eq_zero_of_not_perm {k : ℕ} (u v r : Fin k → ℕ)
    (hr : ∑ a : Fin k, r a ≤ k.choose 2)
    (hnot : ¬ ∃ π : Equiv.Perm (Fin k), r = fun a => (π a).val) :
    (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det = 0 := by
  have hfac_ne : (∏ a : Fin k, ((r a).factorial : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ =>
      Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero (r a))
  have hmul0 : (∏ a : Fin k, ((r a).factorial : ℤ)) *
      (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det = 0 := by
    rw [factorial_mul_det_choose_eq]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [det_pow_eq_zero_of_le_choose_two v hs hr (fun h => hnot h.right), mul_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne

/-- Shifted-Taylor generalized Vandermonde valuation of `det ((1 + X) ^ (u_a * v_b))` in `ℤ[X]`
(after Frenkel, 2004; exact locator not verified offline). -/
theorem chebotarev_shifted_det_valuation {k : ℕ} (u v : Fin k → ℕ) :
    let F : Polynomial ℤ :=
      (Matrix.of fun a b : Fin k =>
        (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b)).det
    (∀ m < k.choose 2, F.coeff m = 0) ∧
      (∏ t : Fin k, (t.val.factorial : ℤ)) * F.coeff (k.choose 2) =
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((u b : ℤ) - (u a : ℤ))) *
          (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((v b : ℤ) - (v a : ℤ))) := by
  intro F
  have hF_coeff : ∀ m : ℕ, F.coeff m =
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
        (fun r => ∑ a : Fin k, r a = m),
        (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det := by
    intro m
    have hFt : F = (Matrix.of fun a b : Fin k =>
        (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b))ᵀ.det := (Matrix.det_transpose _).symm
    rw [hFt, Matrix.det_apply, poly_sum_coeff]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ • ∏ b : Fin k,
          (Matrix.of fun a b' : Fin k =>
            (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b'))ᵀ (σ b) b).coeff m =
          ∑ r ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (m + 1)).filter
            (fun r => ∑ a : Fin k, r a = m),
            Equiv.Perm.sign σ • ∏ a : Fin k, (((u a * v (σ a)).choose (r a) : ℕ) : ℤ) := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
        coeff_prod_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      simp only [Matrix.transpose_apply, Matrix.of_apply, coeff_one_add_X_pow]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.det_transpose (Matrix.of fun a b : Fin k =>
      (((u a * v b).choose (r a) : ℕ) : ℤ)), Matrix.det_apply]
    rfl
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hF_coeff m]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr_sum : ∑ a : Fin k, r a = m := (Finset.mem_filter.mp hr).right
    exact det_choose_eq_zero_of_not_perm u v r (hr_sum ▸ hm.le) fun ⟨π, hπ⟩ => by
      have hsum_eq : ∑ a : Fin k, r a = k.choose 2 := by
        rw [hπ]; exact (Equiv.sum_comp π Fin.val).trans (sum_fin_val k)
      omega
  · rw [hF_coeff (k.choose 2), Finset.mul_sum]
    let R := ((Fintype.piFinset fun _ : Fin k => Finset.range (k.choose 2 + 1)).filter
      fun r => ∑ a : Fin k, r a = k.choose 2)
    have hval_lt : ∀ t : Fin k, t.val < k.choose 2 + 1 := by
      intro ⟨t, ht⟩
      rcases k with _ | _ | k'
      · exact Fin.elim0 ⟨t, ht⟩
      · simp only at ht ⊢; omega
      · simp only at ht ⊢
        have hc2 : (k' + 1 + 1).choose 2 = (k' + 1) + (k' + 1).choose 2 := by
          change (k' + 1 + 1).choose (1 + 1) = (k' + 1) + (k' + 1).choose (1 + 1)
          rw [Nat.choose_succ_succ (k' + 1) 1, Nat.choose_one_right]
        rw [show k' + 2 = k' + 1 + 1 from rfl] at ht ⊢
        omega
    let emb : Equiv.Perm (Fin k) → Fin k → ℕ := fun π a => (π a).val
    have hemb_inj : Function.Injective emb := fun π₁ π₂ h =>
      Equiv.ext fun a => Fin.ext (congrFun h a)
    have hemb_mem : ∀ π : Equiv.Perm (Fin k), emb π ∈ R := fun π =>
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a =>
        Finset.mem_range.mpr (hval_lt (π a)),
        (Equiv.sum_comp π Fin.val).trans (sum_fin_val k)⟩
    have hsum_img : ∑ r ∈ R, (∏ t : Fin k, (t.val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (r a) : ℕ) : ℤ)).det =
        ∑ π : Equiv.Perm (Fin k), (∏ a : Fin k, ((π a).val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (π a).val : ℕ) : ℤ)).det := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image emb)
        (fun r hr => by
          obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hr
          exact hemb_mem π)
        (fun r hr hnot => by
          rw [det_choose_eq_zero_of_not_perm u v r (Finset.mem_filter.mp hr).right.le
            (fun ⟨π, hπ⟩ => hnot (Finset.mem_image.mpr
              ⟨π, Finset.mem_univ π, hπ.symm⟩)), mul_zero]),
        Finset.sum_image fun π₁ _ π₂ _ h => hemb_inj h]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Equiv.prod_comp π fun t : Fin k => (t.val.factorial : ℤ)]
    rw [hsum_img]
    have hπ_term : ∀ π : Equiv.Perm (Fin k),
        (∏ a : Fin k, ((π a).val.factorial : ℤ)) *
          (Matrix.of fun a b : Fin k => (((u a * v b).choose (π a).val : ℕ) : ℤ)).det =
        (Equiv.Perm.sign π • ∏ a : Fin k, (u a : ℤ) ^ (π a).val) *
          (Matrix.vandermonde fun b : Fin k => (v b : ℤ)).det := by
      intro π
      rw [factorial_mul_det_choose_eq u v (emb π), Finset.sum_eq_single (emb π)]
      · have hmon : ∀ a : Fin k, (descPoly (π a).val).coeff (π a).val = 1 := fun a => by
          have hd := descPoly_natDegree (π a).val
          have hm : (descPoly (π a).val).leadingCoeff = 1 := descPoly_monic (π a).val
          rwa [Polynomial.leadingCoeff, hd] at hm
        have hmat : (Matrix.of fun a b : Fin k => (v b : ℤ) ^ (π a).val) =
            ((Matrix.vandermonde fun b : Fin k => (v b : ℤ))ᵀ).submatrix π id := by
          ext a b
          rfl
        rw [hmat, Matrix.det_permute, Matrix.det_transpose]
        simp only [emb, hmon, one_mul, Units.smul_def, zsmul_eq_mul]
        ring
      · intro s hs hs_ne
        have hπ_sum : ∑ a : Fin k, emb π a = k.choose 2 :=
          (Equiv.sum_comp π Fin.val).trans (sum_fin_val k)
        rw [det_pow_eq_zero_of_le_choose_two v hs hπ_sum.le (fun h => hs_ne h.left), mul_zero]
      · intro hnot
        exact absurd (Fintype.mem_piFinset.mpr fun a =>
          Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    simp_rw [hπ_term, ← Finset.sum_mul]
    rw [← Matrix.det_vandermonde (fun a : Fin k => (u a : ℤ)),
      ← Matrix.det_vandermonde (fun b : Fin k => (v b : ℤ))]
    congr 1
    rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.vandermonde_apply]
    congr 1
    have hpcomp := Equiv.prod_comp σ.symm (fun t : Fin k => (u (σ t) : ℤ) ^ t.val)
    exact (Finset.prod_congr rfl fun a _ => by
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]).trans hpcomp

private noncomputable def shiftedCyclotomicInt (p : ℕ) : Polynomial ℤ :=
  ∑ s ∈ Finset.range p, Polynomial.C ((p.choose (s + 1) : ℕ) : ℤ) * Polynomial.X ^ s

private theorem X_mul_shiftedCyclotomicInt (p : ℕ) :
    Polynomial.X * shiftedCyclotomicInt p = (1 + Polynomial.X : Polynomial ℤ) ^ p - 1 := by
  rw [add_comm (1 : Polynomial ℤ) Polynomial.X, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
    shiftedCyclotomicInt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.C_eq_natCast, pow_succ']
  ring

private theorem shiftedCyclotomicInt_coeff {p : ℕ} (s : ℕ) :
    (shiftedCyclotomicInt p).coeff s = if s < p then ((p.choose (s + 1) : ℕ) : ℤ) else 0 := by
  rw [shiftedCyclotomicInt, poly_sum_coeff]
  have hterm : ∀ b : ℕ,
      (Polynomial.C ((p.choose (b + 1) : ℕ) : ℤ) * Polynomial.X ^ b).coeff s =
        if s = b then ((p.choose (b + 1) : ℕ) : ℤ) else 0 := fun b => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hs : s < p
  · rw [Finset.sum_eq_single s]
    · simp only [hs, ↓reduceIte]
    · intro b _ hbs
      simp only [hbs.symm, ↓reduceIte]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hs) hnot
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbs : s ≠ b := by
      have hbp : b < p := Finset.mem_range.mp hb
      omega
    simp only [hbs, ↓reduceIte]

private theorem shiftedCyclotomicInt_monic_and_deg {p : ℕ} (hp : 2 ≤ p) :
    (shiftedCyclotomicInt p).Monic ∧ (shiftedCyclotomicInt p).natDegree = p - 1 := by
  have hdeg_le : (shiftedCyclotomicInt p).natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rw [shiftedCyclotomicInt_coeff]
    have hNp : ¬ N < p := by omega
    simp only [hNp, ↓reduceIte]
  have htop : (shiftedCyclotomicInt p).coeff (p - 1) = 1 := by
    rw [shiftedCyclotomicInt_coeff]
    have hlt : p - 1 < p := by omega
    have h1 : p - 1 + 1 = p := by omega
    simp only [hlt, ↓reduceIte, h1, Nat.choose_self, Nat.cast_one]
  have hdeg : (shiftedCyclotomicInt p).natDegree = p - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private theorem irreducible_of_monic_no_nontrivial_factor {R : Type*} [CommRing R] [IsDomain R]
    {P : Polynomial R} (hmon : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hfac : ∀ A B : Polynomial R, P = A * B →
      A.leadingCoeff * B.leadingCoeff = 1 →
      1 ≤ A.natDegree → 1 ≤ B.natDegree → A.natDegree + B.natDegree = P.natDegree → False) :
    Irreducible P := by
  refine Irreducible.mk ?_ fun A B hAB => ?_
  · intro hu
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hAu, hBu⟩
    have hA0 : A ≠ 0 := fun h => by rw [h, zero_mul] at hAB; exact hmon.ne_zero hAB
    have hB0 : B ≠ 0 := fun h => by rw [h, mul_zero] at hAB; exact hmon.ne_zero hAB
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      have h1 : (A * B).leadingCoeff = 1 := hAB ▸ hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff_mul] at h1
    have hdeg_ge : ∀ X Y : Polynomial R, ¬ IsUnit X → X.leadingCoeff * Y.leadingCoeff = 1 →
        1 ≤ X.natDegree := fun X Y hXu hXY => by
      by_contra h0
      have hd : X.natDegree = 0 := by omega
      have hXC : X = Polynomial.C (X.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hlX : X.leadingCoeff = X.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
      refine hXu (isUnit_iff_exists_inv.mpr ⟨Polynomial.C Y.leadingCoeff, ?_⟩)
      rw [hXC, ← Polynomial.C.map_mul, ← hlX, hXY, Polynomial.C.map_one]
    have hsum_deg : A.natDegree + B.natDegree = P.natDegree := by
      have hd := congrArg Polynomial.natDegree hAB
      rw [Polynomial.natDegree_mul hA0 hB0] at hd
      exact hd.symm
    exact hfac A B hAB hlc (hdeg_ge A B hAu hlc)
      (hdeg_ge B A hBu (mul_comm A.leadingCoeff B.leadingCoeff ▸ hlc)) hsum_deg

private theorem coeff_zero_eq_zero_of_mul_eq_X_pow {R : Type*} [CommRing R] [IsDomain R]
    {P Q : Polynomial R} {n : ℕ} (hPQ : P * Q = Polynomial.X ^ n) (hQpos : 1 ≤ Q.natDegree)
    (hQlt : Q.natDegree < n) : P.coeff 0 = 0 := by
  classical
  by_contra hP0_ne
  have hQ_ex : ∃ t ≤ Q.natDegree, Q.coeff t ≠ 0 :=
    ⟨Q.natDegree, le_rfl, fun h => by
      have hq0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp h
      rw [hq0, Polynomial.natDegree_zero] at hQpos
      omega⟩
  let t := Nat.find hQ_ex
  have ht_spec := Nat.find_spec hQ_ex
  have ht_min : ∀ j < t, Q.coeff j = 0 := fun j hj => by
    by_contra hne
    exact Nat.find_min hQ_ex hj ⟨hj.le.trans ht_spec.left, hne⟩
  have hcoeff_t : (P * Q).coeff t = P.coeff 0 * Q.coeff t := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero]
    · intro i hi hi0
      have hlt : t - i < t := by
        have hle : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega
      rw [ht_min (t - i) hlt, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ t)) h0
  have hne_t : (P * Q).coeff t ≠ 0 := by
    rw [hcoeff_t]
    exact mul_ne_zero hP0_ne ht_spec.right
  rw [hPQ, Polynomial.coeff_X_pow] at hne_t
  have htn : t = n := by
    by_contra hne; simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false] at hne_t
  omega

private theorem irreducible_shiftedCyclotomicRat {p : ℕ} (hp : p.Prime) :
    Irreducible ((shiftedCyclotomicInt p).map (Int.castRingHom ℚ)) := by
  obtain ⟨hmon, hdeg⟩ := shiftedCyclotomicInt_monic_and_deg hp.two_le
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  refine irreducible_of_monic_no_nontrivial_factor hmon (by have := hp.two_le; omega)
    fun A B hAB hlc hAdeg hBdeg hsum_deg => ?_
  rw [hdeg] at hsum_deg
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hEp_mod : (shiftedCyclotomicInt p).map φ = Polynomial.X ^ (p - 1) := by
    ext s
    rw [Polynomial.coeff_map, shiftedCyclotomicInt_coeff, Polynomial.coeff_X_pow]
    by_cases hs : s = p - 1
    · subst hs
      have hlt : p - 1 < p := by have := hp.two_le; omega
      have h1 : p - 1 + 1 = p := by have := hp.two_le; omega
      simp only [hlt, ↓reduceIte, h1, Nat.choose_self, Nat.cast_one, map_one]
    · by_cases hslt : s < p
      · have hslt' : s + 1 < p := by omega
        obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero s) hslt'
        simp only [hslt, hs, ↓reduceIte, hq, Nat.cast_mul, map_mul]
        simp only [φ, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      · simp only [hslt, hs, ↓reduceIte, map_zero]
  let Abar : Polynomial (ZMod p) := A.map φ
  let Bbar : Polynomial (ZMod p) := B.map φ
  have hprod_bar : Abar * Bbar = Polynomial.X ^ (p - 1) := by
    dsimp only [Abar, Bbar]
    rw [← Polynomial.map_mul, ← hAB, hEp_mod]
  have hlc_mod : φ A.leadingCoeff * φ B.leadingCoeff = 1 := by
    rw [← map_mul, hlc, map_one]
  have hAbar_deg : Abar.natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
      (left_ne_zero_of_mul_eq_one hlc_mod)
  have hBbar_deg : Bbar.natDegree = B.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
      (right_ne_zero_of_mul_eq_one hlc_mod)
  have hAbar0 : Abar.coeff 0 = 0 :=
    coeff_zero_eq_zero_of_mul_eq_X_pow hprod_bar (hBbar_deg ▸ hBdeg) (by omega)
  have hBbar0 : Bbar.coeff 0 = 0 :=
    coeff_zero_eq_zero_of_mul_eq_X_pow (mul_comm Abar Bbar ▸ hprod_bar) (hAbar_deg ▸ hAdeg)
      (by omega)
  have hpA : (p : ℤ) ∣ A.coeff 0 := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom] at hAbar0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A.coeff 0) p).mp hAbar0
  have hpB : (p : ℤ) ∣ B.coeff 0 := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom] at hBbar0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (B.coeff 0) p).mp hBbar0
  obtain ⟨cA, hcA⟩ := hpA
  obtain ⟨cB, hcB⟩ := hpB
  have hE0 : (shiftedCyclotomicInt p).coeff 0 = (p : ℤ) := by
    rw [shiftedCyclotomicInt_coeff]
    simp only [hp.pos, ↓reduceIte, Nat.zero_add, Nat.choose_one_right]
  have hprod0 : (shiftedCyclotomicInt p).coeff 0 = A.coeff 0 * B.coeff 0 := by
    rw [hAB, Polynomial.mul_coeff_zero]
  rw [hE0, hcA, hcB] at hprod0
  have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
  have h1 : (p : ℤ) * (1 - (p : ℤ) * (cA * cB)) = 0 := by linear_combination hprod0
  have h2 : (p : ℤ) * (cA * cB) = 1 := by
    have hsub0 : 1 - (p : ℤ) * (cA * cB) = 0 := (mul_eq_zero.mp h1).resolve_left (by omega)
    omega
  rcases lt_trichotomy (cA * cB) 0 with hneg | hzero | hpos
  · nlinarith only [hp2, h2, hneg]
  · rw [hzero, mul_zero] at h2
    exact zero_ne_one h2
  · nlinarith only [hp2, h2, hpos]

private theorem fin_eq_of_dvd_sub {p : ℕ} {a b : Fin p}
    (h : (p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) : a = b := by
  obtain ⟨q, hq⟩ := h
  have ha : (a.val : ℤ) < p := Int.ofNat_lt.mpr a.isLt
  have hb : (b.val : ℤ) < p := Int.ofNat_lt.mpr b.isLt
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  refine Fin.ext ?_
  rcases lt_trichotomy q 0 with hqn | rfl | hqp
  · have hmul : (p : ℤ) * q ≤ (p : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hp0
    omega
  · omega
  · have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * q := mul_le_mul_of_nonneg_left (by omega) hp0
    omega

private theorem intCast_vandermonde_ne_zero_zmod {p k : ℕ} [Fact p.Prime]
    {f : Fin k → Fin p} (hf : Function.Injective f) :
    (Int.castRingHom (ZMod p))
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (((f b).val : ℤ) - ((f a).val : ℤ))) ≠ 0 := by
  intro h0
  rw [map_prod] at h0
  obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp h0
  rw [map_prod] at ha
  obtain ⟨b, hb, hab⟩ := Finset.prod_eq_zero_iff.mp ha
  have hdvd : (p : ℤ) ∣ (((f b).val : ℤ) - ((f a).val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hab
  exact (Finset.mem_Ioi.mp hb).ne' (hf (fin_eq_of_dvd_sub hdvd))

/-- **Chebotarev's theorem** (Chebotarev, 1926; Frenkel, 2004; Tao, 2005; exact locators not
verified offline): over every characteristic-zero field `K`, `rootDFTMatrix K p ζ` is totally
regular for every prime `p` and primitive `p`-th root of unity `ζ`. -/
theorem isTotallyRegular_rootDFTMatrix_of_prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (rootDFTMatrix K p ζ).IsTotallyRegular := by
  intro k f g hf hg hdet
  let u : Fin k → ℕ := fun a => (f a).val
  let v : Fin k → ℕ := fun b => (g b).val
  let Mpoly : Matrix (Fin k) (Fin k) (Polynomial ℤ) :=
    Matrix.of fun a b : Fin k => (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b)
  have hval := chebotarev_shifted_det_valuation u v
  dsimp only at hval
  obtain ⟨hvan, hlead⟩ := hval
  obtain ⟨Q, hFQ⟩ := Polynomial.X_pow_dvd_iff.mpr hvan
  have hQ0 : Q.coeff 0 = Mpoly.det.coeff (k.choose 2) := by
    have hc := Polynomial.coeff_X_pow_mul Q (k.choose 2) 0
    rw [zero_add, ← hFQ] at hc
    exact hc.symm
  let τ : K := ζ - 1
  have hτ0 : τ ≠ 0 := hζ.sub_one_ne_zero hp.one_lt
  let evZ : Polynomial ℤ →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) τ
  have hevF : evZ Mpoly.det = ((rootDFTMatrix K p ζ).submatrix f g).det := by
    rw [evZ.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply, evZ,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, τ, add_sub_cancel, Matrix.submatrix_apply,
      rootDFTMatrix_apply, u, v]
  have hQτ : evZ Q = 0 := by
    rw [hdet] at hevF
    change evZ ((Matrix.of fun a b : Fin k =>
      (1 + Polynomial.X : Polynomial ℤ) ^ (u a * v b)).det) = 0 at hevF
    rw [hFQ, map_mul, map_pow] at hevF
    have hX : evZ Polynomial.X = τ := Polynomial.eval₂_X (Int.castRingHom K) τ
    rw [hX] at hevF
    exact (mul_eq_zero.mp hevF).resolve_left (pow_ne_zero _ hτ0)
  have hEτ : evZ (shiftedCyclotomicInt p) = 0 := by
    have hmul := congrArg evZ (X_mul_shiftedCyclotomicInt p)
    rw [map_mul, map_sub, map_pow, map_add, map_one] at hmul
    have hX : evZ Polynomial.X = τ := Polynomial.eval₂_X (Int.castRingHom K) τ
    rw [hX] at hmul
    have h1τ : (1 : K) + τ = ζ := add_sub_cancel 1 ζ
    rw [h1τ, hζ.pow_eq_one, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hτ0
  let EQ : Polynomial ℚ := (shiftedCyclotomicInt p).map (Int.castRingHom ℚ)
  let QQ : Polynomial ℚ := Q.map (Int.castRingHom ℚ)
  have hirr : Irreducible EQ := irreducible_shiftedCyclotomicRat hp
  have hdvdQ : EQ ∣ QQ := by
    by_contra hndvd
    obtain ⟨S, T, hST⟩ := hirr.coprime_iff_not_dvd.mpr hndvd
    let evQ : Polynomial ℚ →+* K := Polynomial.eval₂RingHom (Rat.castHom K) τ
    have hcomp : evQ.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) = evZ := by
      apply Polynomial.ringHom_ext'
      · ext n; simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
          evQ, evZ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Int.coe_castRingHom,
          Rat.coe_castHom, Rat.cast_intCast]
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, evQ, evZ,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hevEQ : evQ EQ = 0 := by
      have hc := RingHom.congr_fun hcomp (shiftedCyclotomicInt p)
      simpa only [RingHom.comp_apply, Polynomial.coe_mapRingHom, EQ, hEτ] using hc
    have hevQQ : evQ QQ = 0 := by
      have hc := RingHom.congr_fun hcomp Q
      simpa only [RingHom.comp_apply, Polynomial.coe_mapRingHom, QQ, hQτ] using hc
    have h1 := congrArg evQ hST
    rw [map_add, map_mul, map_mul, map_one, hevEQ, hevQQ, mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  obtain ⟨hmon, _⟩ := shiftedCyclotomicInt_monic_and_deg hp.two_le
  have hmodQ : (Q %ₘ shiftedCyclotomicInt p).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic _ hmon]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map (Int.castRingHom ℚ))).mpr hdvdQ
  have hmodZ : Q %ₘ shiftedCyclotomicInt p = 0 := by
    ext s
    have hs := congrArg (fun P => P.coeff s) hmodQ
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hs
    exact Int.cast_injective hs
  obtain ⟨R, hQR⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp hmodZ
  have hp_dvd : (p : ℤ) ∣ Mpoly.det.coeff (k.choose 2) := by
    rw [← hQ0, hQR, Polynomial.mul_coeff_zero, shiftedCyclotomicInt_coeff]
    simp only [hp.pos, ↓reduceIte, Nat.zero_add, Nat.choose_one_right]
    exact dvd_mul_right (p : ℤ) (R.coeff 0)
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hzero_mod : φ ((∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((u b : ℤ) - (u a : ℤ))) *
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((v b : ℤ) - (v a : ℤ)))) = 0 := by
    rw [← hlead, map_mul]
    obtain ⟨c, hc⟩ := hp_dvd
    have hc_mod : φ (Mpoly.det.coeff (k.choose 2)) = 0 := by
      rw [hc, map_mul]
      simp only [φ, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    change _ * φ (Mpoly.det.coeff (k.choose 2)) = 0
    rw [hc_mod, mul_zero]
  rw [map_mul] at hzero_mod
  exact mul_ne_zero (intCast_vandermonde_ne_zero_zmod hf)
    (intCast_vandermonde_ne_zero_zmod hg) hzero_mod

private theorem injective_fin_two {α : Type*} {x y : α} (h : x ≠ y) :
    Function.Injective ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

/-- Over any commutative ring, `rootDFTMatrix R (a * b) ζ` (`2 ≤ a, b`, `ζ ^ (a * b) = 1`) has an
explicit singular `2 × 2` minor on rows `{0, a}` and columns `{0, b}`. -/
theorem not_isTotallyRegular_rootDFTMatrix_of_mul {R : Type*} [CommRing R]
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {ζ : R} (hζ : ζ ^ (a * b) = 1) :
    ¬ (rootDFTMatrix R (a * b) ζ).IsTotallyRegular := by
  intro hreg
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  have ha_lt : a < a * b := by nlinarith only [ha, hb]
  have hb_lt : b < a * b := by nlinarith only [ha, hb]
  let f : Fin 2 → Fin (a * b) := ![⟨0, hab_pos⟩, ⟨a, ha_lt⟩]
  let g : Fin 2 → Fin (a * b) := ![⟨0, hab_pos⟩, ⟨b, hb_lt⟩]
  have hf : Function.Injective f := injective_fin_two (fun h => by
    have hv : 0 = a := congrArg Fin.val h; omega)
  have hg : Function.Injective g := injective_fin_two (fun h => by
    have hv : 0 = b := congrArg Fin.val h; omega)
  refine hreg 2 f g hf hg ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, rootDFTMatrix_apply, f, g, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero, pow_zero, hζ, one_mul,
    sub_self]

private theorem isTotallyRegular_rootDFTMatrix_one {R : Type*} [CommRing R] [Nontrivial R]
    (ζ : R) : (rootDFTMatrix R 1 ζ).IsTotallyRegular := by
  intro k f g hf _
  have hk : k ≤ 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [Matrix.det_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [Matrix.det_unique]
    simp only [Fin.default_eq_zero, Matrix.submatrix_apply, rootDFTMatrix_apply,
      Fin.eq_zero (f 0), Fin.eq_zero (g 0), Fin.val_zero, mul_zero, pow_zero, ne_eq, one_ne_zero,
      not_false_eq_true]

/-- **Characteristic-zero total-regularity dichotomy for `rootDFTMatrix`:** for `1 ≤ n` and
`IsPrimitiveRoot ζ n` in `[Field K] [CharZero K]`, `rootDFTMatrix K n ζ` is totally regular if and
only if `n = 1 ∨ n.Prime`. -/
theorem isTotallyRegular_rootDFTMatrix_iff {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).IsTotallyRegular ↔ n = 1 ∨ n.Prime := by
  refine ⟨fun hreg => ?_, fun h => ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne1, hnprime⟩
    have hn2 : 2 ≤ n := by omega
    let a := n.minFac
    have ha_prime : a.Prime := Nat.minFac_prime hne1
    have ha_dvd : a ∣ n := Nat.minFac_dvd n
    let b := n / a
    have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
    have ha2 : 2 ≤ a := ha_prime.two_le
    have hb2 : 2 ≤ b := by
      rcases b with _ | _ | b'
      · omega
      · have han : a = n := by omega
        exact absurd (han ▸ ha_prime) hnprime
      · omega
    exact not_isTotallyRegular_rootDFTMatrix_of_mul ha2 hb2 (hab.symm ▸ hζ.pow_eq_one)
      (hab.symm ▸ hreg)
  · rcases h with rfl | hp
    · exact isTotallyRegular_rootDFTMatrix_one ζ
    · exact isTotallyRegular_rootDFTMatrix_of_prime hp hζ

private theorem isPrimitiveRoot_of_prime_pow_eq_one {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    {ω : K} (h1 : ω ^ p = 1) (hne : ω ≠ 1) : IsPrimitiveRoot ω p := by
  refine ⟨h1, fun l hl => ?_⟩
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd p l) (Nat.gcd_dvd_left p l) with hg1 | hgp
  · exfalso
    have hω0 : ω ≠ 0 := fun h0 => by
      rw [h0, zero_pow hp.ne_zero] at h1
      exact zero_ne_one h1
    have hbez := Nat.gcd_eq_gcd_ab p l
    rw [hg1, Nat.cast_one] at hbez
    have hz : ω ^ (1 : ℤ) = 1 := by
      rw [hbez, zpow_add₀ hω0, zpow_mul ω (p : ℤ), zpow_natCast, h1, one_zpow,
        zpow_mul ω (l : ℤ), zpow_natCast, hl, one_zpow, mul_one]
    rw [zpow_one] at hz
    exact hne hz
  · exact hgp ▸ Nat.gcd_dvd_right p l

private theorem sub_one_mul_geom_sum {R : Type*} [CommRing R] (ω : R) (m : ℕ) :
    (ω - 1) * ∑ s ∈ Finset.range m, ω ^ s = ω ^ m - 1 := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
  | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]; ring

private theorem geom_sum_eq_zero_of_pow_eq_one {K : Type*} [Field K] {N : ℕ} {ω : K}
    (h1 : ω ^ N = 1) (hne : ω ≠ 1) : ∑ m ∈ Finset.range N, ω ^ m = 0 := by
  have hmul0 : (ω - 1) * ∑ s ∈ Finset.range N, ω ^ s = 0 := by
    rw [sub_one_mul_geom_sum, h1, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

private theorem pow_eq_pow_mod {R : Type*} [CommRing R] {n : ℕ} {ζ : R} (hζ : ζ ^ n = 1)
    (m : ℕ) : ζ ^ m = ζ ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun := fun i => (i.val : ZMod n)
  invFun := fun x => ⟨x.val, x.val_lt⟩
  left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv := fun x => ZMod.natCast_zmod_val x

private theorem isPrimitiveRoot_pow_inj {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ω : K}
    (hω : IsPrimitiveRoot ω n) {a b : ℕ} (ha : a < n) (hb : b < n) (h : ω ^ a = ω ^ b) :
    a = b := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hlt : ∀ x y : ℕ, x < y → y < n → ω ^ x = ω ^ y → False := fun x y hxy hy heq => by
    have hd : ω ^ (y - x) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero x hω0)
      rw [← pow_add, Nat.sub_add_cancel hxy.le, one_mul, heq.symm]
    exact hω.pow_ne_one_of_pos_of_lt (by omega) (by omega) hd
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (hlt a b hab hb h).elim
  · exact hab
  · exact (hlt b a hba ha h.symm).elim

private theorem ringChar_eq_of_natCast_eq_zero_prime {K : Type*} [Field K] {p : ℕ} (hp : p.Prime)
    (h0 : (p : K) = 0) : ringChar K = p :=
  (Nat.dvd_prime hp).mp (ringChar.dvd h0) |>.resolve_left fun h1 =>
    one_ne_zero (α := K) (by
      have hc1 := ringChar.Nat.cast_ringChar (R := K)
      rwa [h1, Nat.cast_one] at hc1)

private theorem sum_pow_inv_mul_pow_eq {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {ω : K}
    (hω : IsPrimitiveRoot ω m) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ j : Fin m, (ω⁻¹) ^ (a * j.val) * ω ^ (b * j.val) = if a = b then (m : K) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin m, (ω⁻¹) ^ (a * j.val) * ω ^ (a * j.val) = 1 := fun j => by
      rw [← mul_pow, inv_mul_cancel₀ hω0, one_pow]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hab, ↓reduceIte]
    let η : K := (ω⁻¹) ^ a * ω ^ b
    have hrewrite : ∀ j : Fin m, (ω⁻¹) ^ (a * j.val) * ω ^ (b * j.val) = η ^ j.val :=
      fun j => by dsimp only [η]; rw [mul_pow, ← pow_mul, ← pow_mul]
    simp_rw [hrewrite]
    have hηm : η ^ m = 1 := by
      dsimp only [η]
      rw [mul_pow, ← pow_mul, mul_comm a m, pow_mul, inv_pow, hω.pow_eq_one, inv_one,
        one_pow, one_mul, ← pow_mul, mul_comm b m, pow_mul, hω.pow_eq_one, one_pow]
    have hη_ne1 : η ≠ 1 := fun h1 => by
      have heq : ω ^ b = ω ^ a := by
        calc ω ^ b = ω ^ a * η := by
              dsimp only [η]
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, one_mul]
          _ = ω ^ a := by rw [h1, mul_one]
      exact hab (isPrimitiveRoot_pow_inj hm hω hb ha heq).symm
    rw [Fin.sum_univ_eq_sum_range (fun s => η ^ s) m]
    exact geom_sum_eq_zero_of_pow_eq_one hηm hη_ne1

private theorem rootDFTMatrix_inv_mul {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) :
    rootDFTMatrix K p ζ⁻¹ * rootDFTMatrix K p ζ = (p : K) • (1 : Matrix (Fin p) (Fin p) K) := by
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin p, rootDFTMatrix K p ζ⁻¹ i j * rootDFTMatrix K p ζ j l =
      ∑ j : Fin p, (ζ⁻¹) ^ (i.val * j.val) * ζ ^ (l.val * j.val) :=
    Finset.sum_congr rfl fun j _ => by simp only [rootDFTMatrix_apply, mul_comm j.val l.val]
  rw [hsum, sum_pow_inv_mul_pow_eq hp.pos hζ i.isLt l.isLt]
  by_cases hil : i = l
  · subst hil; simp only [Matrix.one_apply_eq, mul_one, ↓reduceIte]
  · have hval : i.val ≠ l.val := fun h => hil (Fin.ext h)
    simp only [Matrix.one_apply_ne hil, mul_zero, hval, ↓reduceIte]

private theorem det_submatrix_rootDFTMatrix_of_compl {K : Type*} [Field K] {p k : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hcompl : ∀ (f' g' : Fin (p - k) → Fin p), Function.Injective f' → Function.Injective g' →
      ((rootDFTMatrix K p ζ⁻¹).submatrix f' g').det ≠ 0)
    {f g : Fin k → Fin p} (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ζ).submatrix f g).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let I : Finset (Fin p) := Finset.univ.image f
  let J : Finset (Fin p) := Finset.univ.image g
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hJ_card : J.card = k := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  let v : Fin p → K := fun j => ∑ b : Fin k, if g b = j then y b else 0
  have hv_g : ∀ b : Fin k, v (g b) = y b := fun b => by
    dsimp only [v]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]
    · intro b' _ hb'; simp only [hg.ne hb', ↓reduceIte]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hv_out : ∀ j ∉ J, v j = 0 := fun j hj => by
    dsimp only [v]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hgb : g b ≠ j := fun h => hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h⟩)
    simp only [hgb, ↓reduceIte]
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    refine hy0 (funext fun b => ?_)
    rw [← hv_g b, hv0]
    rfl
  let w : Fin p → K := rootDFTMatrix K p ζ *ᵥ v
  have hw_I : ∀ a : Fin k, w (f a) = 0 := fun a => by
    have hya := congrFun hy a
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hya
    dsimp only [w]
    rw [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by rw [hv_out j hj, mul_zero]]
    dsimp only [J]
    rw [Finset.sum_image fun b₁ _ b₂ _ h => hg h]
    simpa only [Matrix.submatrix_apply, hv_g] using hya
  have hinv_w : rootDFTMatrix K p ζ⁻¹ *ᵥ w = (p : K) • v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, rootDFTMatrix_inv_mul hp hζ, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hp_ne0 : (p : K) ≠ 0 := fun hp0 =>
    ringChar_ne_of_isPrimitiveRoot_prime hp hζ (ringChar_eq_of_natCast_eq_zero_prime hp hp0)
  have hw_ne0 : w ≠ 0 := fun hw0 => by
    rw [hw0, Matrix.mulVec_zero] at hinv_w
    exact smul_ne_zero hp_ne0 hv_ne0 hinv_w.symm
  have hIc_card : Fintype.card {i : Fin p // i ∉ I} = p - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI_card]
  have hJc_card : Fintype.card {j : Fin p // j ∉ J} = p - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJ_card]
  let eI : Fin (p - k) ≃ {i : Fin p // i ∉ I} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hIc_card]))
  let eJ : Fin (p - k) ≃ {j : Fin p // j ∉ J} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hJc_card]))
  let f' : Fin (p - k) → Fin p := fun r => (eJ r).val
  let g' : Fin (p - k) → Fin p := fun c => (eI c).val
  have hf' : Function.Injective f' := Subtype.val_injective.comp eJ.injective
  have hg' : Function.Injective g' := Subtype.val_injective.comp eI.injective
  let w' : Fin (p - k) → K := fun c => w (g' c)
  have hw'_ne0 : w' ≠ 0 := by
    intro hw'0
    refine hw_ne0 (funext fun i => ?_)
    by_cases hi : i ∈ I
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact hw_I a
    · have hc := congrFun hw'0 (eI.symm ⟨i, hi⟩)
      dsimp only [w', g'] at hc
      rwa [Equiv.apply_symm_apply] at hc
  have hsub_zero : ((rootDFTMatrix K p ζ⁻¹).submatrix f' g') *ᵥ w' = 0 := by
    ext r
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hrow := congrFun hinv_w (f' r)
    rw [Pi.smul_apply, hv_out (f' r) (eJ r).property, smul_zero, Matrix.mulVec, dotProduct] at hrow
    rw [← hrow]
    have hsupp : ∀ i : Fin p, i ∈ I → rootDFTMatrix K p ζ⁻¹ (f' r) i * w i = 0 := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      rw [hw_I a, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ Iᶜ) fun i _ hi =>
      hsupp i (by_contra fun hni => hi (Finset.mem_compl.mpr hni))]
    have himg : Iᶜ = Finset.univ.image g' := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi => ⟨eI.symm ⟨i, hi⟩, by dsimp only [g']; rw [Equiv.apply_symm_apply]⟩,
        fun ⟨c, hc⟩ => hc ▸ (eI c).property⟩
    rw [himg, Finset.sum_image fun c₁ _ c₂ _ h => hg' h]
    rfl
  exact hcompl f' g' hf' hg' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w', hw'_ne0, hsub_zero⟩)

private theorem det_submatrix_rootDFTMatrix_prime_le_two {K : Type*} [Field K] {p k : ℕ}
    (hp : p.Prime) {ω : K} (hω : IsPrimitiveRoot ω p) (hk : k ≤ 2) {f g : Fin k → Fin p}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ω).submatrix f g).det ≠ 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.ne_zero
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp only [Matrix.det_isEmpty, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [Matrix.det_unique]
    exact pow_ne_zero _ hω0
  · rw [Matrix.det_fin_two]
    intro h0
    simp only [Matrix.submatrix_apply, rootDFTMatrix_apply] at h0
    have heq : ω ^ ((f 0).val * (g 0).val + (f 1).val * (g 1).val) =
        ω ^ ((f 0).val * (g 1).val + (f 1).val * (g 0).val) := by
      rw [pow_add, pow_add]
      exact sub_eq_zero.mp h0
    have hz : ω ^ ((((f 1).val : ℤ) - ((f 0).val : ℤ)) *
        (((g 1).val : ℤ) - ((g 0).val : ℤ))) = 1 := by
      have hexp : (((f 1).val : ℤ) - ((f 0).val : ℤ)) *
          (((g 1).val : ℤ) - ((g 0).val : ℤ)) =
          (((f 0).val * (g 0).val + (f 1).val * (g 1).val : ℕ) : ℤ) -
            (((f 0).val * (g 1).val + (f 1).val * (g 0).val : ℕ) : ℤ) := by
        push_cast; ring
      rw [hexp, zpow_sub₀ hω0, zpow_natCast, zpow_natCast, heq,
        div_self (pow_ne_zero _ hω0)]
    have hdvd_z : (p : ℤ) ∣ ((((f 1).val : ℤ) - ((f 0).val : ℤ)) *
        (((g 1).val : ℤ) - ((g 0).val : ℤ))) := (hω.zpow_eq_one_iff_dvd _).mp hz
    have hdvd_nat : p ∣ (((f 1).val : ℤ) - ((f 0).val : ℤ)).natAbs *
        (((g 1).val : ℤ) - ((g 0).val : ℤ)).natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hdvd_z
    rcases hp.dvd_or_dvd hdvd_nat with hfd | hgd
    · exact one_ne_zero (hf (fin_eq_of_dvd_sub (Int.natCast_dvd.mpr hfd)))
    · exact one_ne_zero (hg (fin_eq_of_dvd_sub (Int.natCast_dvd.mpr hgd)))

/-- Border minors (`k ≤ 2` or `p - 2 ≤ k`) of prime `rootDFTMatrix K p ζ` are nonsingular over
every field `K` of arbitrary characteristic. -/
theorem det_submatrix_rootDFTMatrix_prime_ne_zero_of_border {K : Type*} [Field K]
    {p k : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hkp : k ≤ p)
    (hk : k ≤ 2 ∨ p - 2 ≤ k) {f g : Fin k → Fin p}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ζ).submatrix f g).det ≠ 0 := by
  rcases hk with hk2 | hk_hi
  · exact det_submatrix_rootDFTMatrix_prime_le_two hp hζ hk2 hf hg
  · exact det_submatrix_rootDFTMatrix_of_compl hp hζ
      (fun f' g' hf' hg' =>
        det_submatrix_rootDFTMatrix_prime_le_two hp hζ.inv (by omega) hf' hg')
      hf hg

/-- Over every field `K` of arbitrary characteristic, `rootDFTMatrix K n ζ` is totally regular for
every `n ∈ {1, 2, 3, 5}` and every primitive `n`-th root of unity `ζ : K`. -/
theorem isTotallyRegular_rootDFTMatrix_small {K : Type*} [Field K] {n : ℕ}
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).IsTotallyRegular := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact isTotallyRegular_rootDFTMatrix_one ζ
  · intro k f g hf hg
    have hk : k ≤ 2 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_two hζ hk (Or.inl hk) hf hg
  · intro k f g hf hg
    have hk : k ≤ 3 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_three hζ hk
      (by omega) hf hg
  · intro k f g hf hg
    have hk : k ≤ 5 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    have hp5 : Nat.Prime 5 := by decide
    exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border hp5 hζ hk (by omega) hf hg

private def powModSeven {R : Type*} [CommRing R] (ω : R) (x : ZMod 7) : R :=
  ω ^ x.val

private theorem powModSeven_eq_pow {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1) (m : ℕ) :
    ω ^ m = powModSeven ω (m : ZMod 7) := by
  dsimp only [powModSeven]
  rw [ZMod.val_natCast]
  exact pow_eq_pow_mod hω m

private theorem powModSeven_add {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1)
    (x y : ZMod 7) : powModSeven ω (x + y) = powModSeven ω x * powModSeven ω y := by
  have hx := powModSeven_eq_pow hω x.val
  have hy := powModSeven_eq_pow hω y.val
  rw [ZMod.natCast_zmod_val] at hx hy
  rw [← hx, ← hy, ← pow_add, powModSeven_eq_pow hω (x.val + y.val)]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]

private theorem geom_sum_seven_eq_zero {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 7) :
    1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5 + ω ^ 6 = 0 := by
  have hg := hω.geom_sum_eq_zero (by omega : 1 < 7)
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] using hg

private theorem zmod7_cases :
    ∀ z : ZMod 7, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by
  decide

private theorem classify_inj_fin3_zmod7 (x : Fin 3 → ZMod 7) (hx : Function.Injective x) :
    (∃ (a d : ZMod 7) (σ : Equiv.Perm (Fin 3)),
      d ≠ 0 ∧ ∀ r : Fin 3, x (σ r) = a + (r.val : ZMod 7) * d) ∨
    (∃ (a s : ZMod 7) (σ : Equiv.Perm (Fin 3)),
      s ≠ 0 ∧ ∀ r : Fin 3, x (σ r) = a + (![1, 2, 4] r : ZMod 7) * s) := by
  have h4_ne0 : (4 : ZMod 7) ≠ 0 := by decide
  have h8 : (2 * 4 : ZMod 7) = 1 := by decide
  have h5 : (2 - 4 : ZMod 7) = 5 := by decide
  have h6 : (6 : ZMod 7) = -1 := by decide
  have hr_cases : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := fun r => by fin_cases r <;> decide
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  set u : ZMod 7 := x 1 - x 0 with hu_def
  have hu0 : u ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide +revert))
  have hx1 : x 1 = x 0 + u := by rw [hu_def]; ring
  set t : ZMod 7 := (x 2 - x 0) * u⁻¹ with ht_def
  have hx2 : x 2 = x 0 + t * u := by
    rw [ht_def, mul_assoc, inv_mul_cancel₀ hu0, mul_one, add_sub_cancel]
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, zero_mul, add_zero] at hx2; exact hx.ne (by decide +revert) hx2
  have ht1 : t ≠ 1 := by
    intro h1; rw [h1, one_mul, ← hx1] at hx2; exact hx.ne (by decide +revert) hx2
  clear_value u t
  rcases zmod7_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ht0
  · exact absurd rfl ht1
  · left
    refine ⟨x 0, u, Equiv.refl (Fin 3), hu0, fun r => ?_⟩
    rcases hr_cases r with rfl | rfl | rfl
    · simp only [Equiv.refl_apply, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    · simp only [Equiv.refl_apply, Fin.val_one, Nat.cast_one, one_mul, hx1]
    · simp only [Equiv.refl_apply, Fin.val_two, Nat.cast_ofNat, hx2]
  · right
    refine ⟨x 0 - u, u, Equiv.refl (Fin 3), hu0, fun r => ?_⟩
    rcases hr_cases r with rfl | rfl | rfl
    · simp only [Equiv.refl_apply, Matrix.cons_val_zero]; ring
    · simp only [Equiv.refl_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hx1]; ring
    · rw [Equiv.refl_apply, show (![1, 2, 4] (2 : Fin 3) : ZMod 7) = 4 from rfl, hx2]; ring
  · left
    refine ⟨x 0, 4 * u, Equiv.swap 1 2, mul_ne_zero h4_ne0 hu0, fun r => ?_⟩
    rcases hr_cases r with rfl | rfl | rfl
    · rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide +revert]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    · rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide +revert]
      simp only [Fin.val_one, Nat.cast_one, one_mul, hx2]
    · rw [show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide +revert]
      simp only [Fin.val_two, Nat.cast_ofNat, hx1]
      linear_combination congrArg (fun c : ZMod 7 => c * u) h8.symm
  · right
    refine ⟨x 0 + 2 * u, -u, Equiv.swap 0 1, neg_ne_zero.mpr hu0, fun r => ?_⟩
    rcases hr_cases r with rfl | rfl | rfl
    · rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide +revert]
      simp only [Matrix.cons_val_zero, hx1]; ring
    · rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide +revert]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    · rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide +revert,
        show (![1, 2, 4] (2 : Fin 3) : ZMod 7) = 4 from rfl, hx2]
      linear_combination congrArg (fun c : ZMod 7 => c * u) h5.symm
  · left
    let σ6 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    refine ⟨x 0 - u, u, σ6, hu0, fun r => ?_⟩
    rcases hr_cases r with rfl | rfl | rfl
    · rw [show σ6 0 = 2 by decide +revert]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, hx2]
      linear_combination congrArg (fun c : ZMod 7 => c * u) h6
    · rw [show σ6 1 = 0 by decide +revert]
      simp only [Fin.val_one, Nat.cast_one, one_mul]; ring
    · rw [show σ6 2 = 1 by decide +revert]
      simp only [Fin.val_two, Nat.cast_ofNat, hx1]; ring

private theorem det_fano_ne_zero {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 7)
    (hchar2 : ringChar K ≠ 2) :
    (Matrix.of fun r c : Fin 3 =>
      powModSeven ω ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))).det ≠ 0 := by
  have hchar7 : ringChar K ≠ 7 := ringChar_ne_of_isPrimitiveRoot_prime Nat.prime_seven hω
  have h2_ne0 : (2 : K) ≠ 0 := fun h0 =>
    hchar2 (ringChar_eq_of_natCast_eq_zero_prime Nat.prime_two h0)
  have h7_ne0 : (7 : K) ≠ 0 := fun h0 =>
    hchar7 (ringChar_eq_of_natCast_eq_zero_prime Nat.prime_seven h0)
  have hω7 : ω ^ 7 = 1 := hω.pow_eq_one
  have hgeom : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5 + ω ^ 6 = 0 := geom_sum_seven_eq_zero hω
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun r c : Fin 3 =>
      powModSeven ω ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))
  have hM_det : M.det = 3 - (ω ^ 3 + ω ^ 5 + ω ^ 6) := by
    rw [Matrix.det_fin_three]
    have h00 : M 0 0 = ω ^ 1 := rfl
    have h01 : M 0 1 = ω ^ 2 := rfl
    have h02 : M 0 2 = ω ^ 4 := rfl
    have h10 : M 1 0 = ω ^ 2 := rfl
    have h11 : M 1 1 = ω ^ 4 := rfl
    have h12 : M 1 2 = ω ^ 1 := rfl
    have h20 : M 2 0 = ω ^ 4 := rfl
    have h21 : M 2 1 = ω ^ 1 := rfl
    have h22 : M 2 2 = ω ^ 2 := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    linear_combination (3 - ω ^ 5) * hω7
  have hnorm : M.det * (3 - (ω + ω ^ 2 + ω ^ 4)) = (2 : K) * (7 : K) := by
    rw [hM_det]
    linear_combination (3 + ω + ω ^ 2 + ω ^ 3) * hω7 - 2 * hgeom
  intro hdet0
  rw [hdet0, zero_mul] at hnorm
  exact mul_ne_zero h2_ne0 h7_ne0 hnorm.symm

private theorem det_submatrix_seven_three_of_ap {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 7) {x y : Fin 3 → ZMod 7} (hy : Function.Injective y)
    {a d : ZMod 7} (hd : d ≠ 0) (σ : Equiv.Perm (Fin 3))
    (hx : ∀ r : Fin 3, x (σ r) = a + (r.val : ZMod 7) * d) :
    (Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)).det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hω0 : ω ≠ 0 := hω.ne_zero Nat.prime_seven.ne_zero
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)
  have hperm : (A.submatrix σ id).det = Equiv.Perm.sign σ * A.det := Matrix.det_permute σ A
  have hsub : A.submatrix σ id = Matrix.of fun r c : Fin 3 =>
      powModSeven ω (a * y c) *
        (Matrix.of fun r' c' : Fin 3 => (powModSeven ω (d * y c')) ^ r'.val) r c := by
    ext r c
    simp only [A, Matrix.submatrix_apply, id_eq, Matrix.of_apply, hx r]
    have hd_pow : ω ^ (d * y c).val = powModSeven ω (d * y c) := rfl
    rw [add_mul, powModSeven_add hω.pow_eq_one, ← hd_pow, ← pow_mul,
      powModSeven_eq_pow hω.pow_eq_one ((d * y c).val * r.val)]
    congr 2
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hdet_sub : (A.submatrix σ id).det ≠ 0 := by
    rw [hsub, Matrix.det_mul_row (fun c : Fin 3 => powModSeven ω (a * y c))
      (Matrix.of fun r' c' : Fin 3 => (powModSeven ω (d * y c')) ^ r'.val)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => pow_ne_zero _ hω0) ?_
    have hvand : (Matrix.of fun r c : Fin 3 => (powModSeven ω (d * y c)) ^ r.val) =
        (Matrix.vandermonde fun c : Fin 3 => powModSeven ω (d * y c))ᵀ := rfl
    rw [hvand, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro c₁ c₂ heq
    have hval := isPrimitiveRoot_pow_inj Nat.prime_seven.pos hω
      (d * y c₁).val_lt (d * y c₂).val_lt heq
    exact hy (mul_left_cancel₀ hd (ZMod.val_injective 7 hval))
  intro hA0
  rw [hA0, mul_zero] at hperm
  exact hdet_sub hperm

private theorem det_submatrix_seven_three_ne_zero {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 7) (hchar2 : ringChar K ≠ 2) {f g : Fin 3 → Fin 7}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K 7 ω).submatrix f g).det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hω0 : ω ≠ 0 := hω.ne_zero Nat.prime_seven.ne_zero
  let x : Fin 3 → ZMod 7 := fun r => finEquivZMod 7 (f r)
  let y : Fin 3 → ZMod 7 := fun c => finEquivZMod 7 (g c)
  have hx : Function.Injective x := (finEquivZMod 7).injective.comp hf
  have hy : Function.Injective y := (finEquivZMod 7).injective.comp hg
  have hmat : (rootDFTMatrix K 7 ω).submatrix f g =
      Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c) := by
    ext r c
    simp only [Matrix.submatrix_apply, rootDFTMatrix_apply, Matrix.of_apply,
      powModSeven_eq_pow hω.pow_eq_one ((f r).val * (g c).val), Nat.cast_mul, x, y, finEquivZMod,
      Equiv.coe_fn_mk]
  rw [hmat]
  rcases classify_inj_fin3_zmod7 x hx with ⟨a, d, σ, hd, hxσ⟩ | ⟨a, s, σ₁, hs, hxσ⟩
  · exact det_submatrix_seven_three_of_ap hω hy hd σ hxσ
  · rcases classify_inj_fin3_zmod7 y hy with ⟨b, d, τ, hd, hyτ⟩ | ⟨b, t, σ₂, ht, hyσ⟩
    · rw [← Matrix.det_transpose]
      have htr : (Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c))ᵀ =
          Matrix.of fun c r : Fin 3 => powModSeven ω (y c * x r) := by
        ext c r
        simp only [Matrix.transpose_apply, Matrix.of_apply, mul_comm]
      rw [htr]
      exact det_submatrix_seven_three_of_ap hω hx hd τ hyτ
    · let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)
      have hperm : (A.submatrix σ₁ σ₂).det =
          Equiv.Perm.sign σ₁ * (Equiv.Perm.sign σ₂ * A.det) := by
        calc (A.submatrix σ₁ σ₂).det = ((A.submatrix id σ₂).submatrix σ₁ id).det := rfl
          _ = Equiv.Perm.sign σ₁ * (A.submatrix id σ₂).det := Matrix.det_permute σ₁ _
          _ = Equiv.Perm.sign σ₁ * (Equiv.Perm.sign σ₂ * A.det) := by
              rw [Matrix.det_permute' σ₂ A]
      let ω' : K := powModSeven ω (s * t)
      have hst0 : s * t ≠ 0 := mul_ne_zero hs ht
      have hst_cop : Nat.Coprime (s * t).val 7 := by
        rw [Nat.coprime_comm]
        refine Nat.prime_seven.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hlt := (s * t).val_lt
        have hpos : 0 < (s * t).val := Nat.pos_of_ne_zero fun h0 =>
          hst0 ((ZMod.val_eq_zero (s * t)).mp h0)
        obtain ⟨q, hq⟩ := hdvd
        omega
      have hω' : IsPrimitiveRoot ω' 7 := hω.pow_of_coprime (s * t).val hst_cop
      let Mfano : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 =>
        powModSeven ω' ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))
      let Mcol : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 =>
        powModSeven ω (a * ((![1, 2, 4] c : ZMod 7) * t)) * Mfano r c
      have hsub : A.submatrix σ₁ σ₂ = Matrix.of fun r c : Fin 3 =>
          powModSeven ω ((a + (![1, 2, 4] r : ZMod 7) * s) * b) * Mcol r c := by
        ext r c
        simp only [A, Mcol, Mfano, Matrix.submatrix_apply, Matrix.of_apply, hxσ r, hyσ c]
        have hexp : (a + (![1, 2, 4] r : ZMod 7) * s) * (b + (![1, 2, 4] c : ZMod 7) * t) =
            (a + (![1, 2, 4] r : ZMod 7) * s) * b +
              (a * ((![1, 2, 4] c : ZMod 7) * t) +
                (s * t) * ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))) := by ring
        rw [hexp, powModSeven_add hω.pow_eq_one, powModSeven_add hω.pow_eq_one]
        congr 2
        dsimp only [ω', powModSeven]
        rw [← pow_mul, powModSeven_eq_pow hω.pow_eq_one
          ((s * t).val * ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7)).val)]
        dsimp only [powModSeven]
        simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
      have hdet_sub : (A.submatrix σ₁ σ₂).det ≠ 0 := by
        rw [hsub, Matrix.det_mul_column
          (fun r : Fin 3 => powModSeven ω ((a + (![1, 2, 4] r : ZMod 7) * s) * b)) Mcol]
        have hMcol : Mcol.det =
            (∏ c : Fin 3, powModSeven ω (a * ((![1, 2, 4] c : ZMod 7) * t))) * Mfano.det :=
          Matrix.det_mul_row
            (fun c : Fin 3 => powModSeven ω (a * ((![1, 2, 4] c : ZMod 7) * t))) Mfano
        rw [hMcol]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ hω0)
          (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => pow_ne_zero _ hω0)
            (det_fano_ne_zero hω' hchar2))
      intro hA0
      rw [hA0, mul_zero, mul_zero] at hperm
      exact hdet_sub hperm

private theorem not_isTotallyRegular_seven_of_cubic_sum_zero {K : Type*} [Field K] {ζ : K}
    (hζ7 : ζ ^ 7 = 1) (c : Fin 7)
    (hg : Function.Injective fun j : Fin 3 =>
      (⟨(c.val * (![1, 2, 4] j : Fin 7).val) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7))
    (hsum : ζ ^ c.val + (ζ ^ c.val) ^ 2 + (ζ ^ c.val) ^ 4 = 0) :
    ¬ (rootDFTMatrix K 7 ζ).IsTotallyRegular := by
  intro hreg
  let f : Fin 3 → Fin 7 := ![1, 2, 4]
  let g : Fin 3 → Fin 7 := fun j => ⟨(c.val * (f j).val) % 7, Nat.mod_lt _ (by decide)⟩
  have hf : Function.Injective f := by decide
  refine hreg 3 f g hf hg (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, ?_, ?_⟩)
  · intro h0; exact one_ne_zero (congrFun h0 0)
  · ext r
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.submatrix_apply, rootDFTMatrix_apply, mul_one]
    have hterm : ∀ j : Fin 3, ζ ^ ((f r).val * (g j).val) =
        (ζ ^ c.val) ^ (((f r).val * (f j).val) % 7) := fun j => by
      conv_lhs => rw [pow_eq_pow_mod hζ7]
      conv_rhs => rw [← pow_mul, pow_eq_pow_mod hζ7]
      congr 1
      dsimp only [g]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_left_comm]
      simp only [Nat.mul_mod, Nat.mod_mod]
    simp_rw [hterm]
    have h0 : (f 0).val = 1 := by decide
    have h1 : (f 1).val = 2 := by decide
    have h2 : (f 2).val = 4 := by decide
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
    rcases hr_cases with rfl | rfl | rfl <;> simp only [h0, h1, h2] <;> linear_combination hsum

/-- **All-field `p = 7` characteristic dichotomy:** for every field `K` and primitive `7`-th root
of unity `ζ : K`, `rootDFTMatrix K 7 ζ` is totally regular if and only if `ringChar K ≠ 2`. -/
theorem isTotallyRegular_rootDFTMatrix_seven_iff {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 7) :
    (rootDFTMatrix K 7 ζ).IsTotallyRegular ↔ ringChar K ≠ 2 := by
  refine ⟨fun hreg hc2 => ?_, fun hchar2 k f g hf hg => ?_⟩
  · have h2 : (2 : K) = 0 := by
      have hchar : CharP K (ringChar K) := ringChar.charP K
      rw [hc2] at hchar
      exact @CharP.cast_eq_zero K _ 2 hchar
    have hζ7 : ζ ^ 7 = 1 := hζ.pow_eq_one
    have hgeom : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := geom_sum_seven_eq_zero hζ
    let η : K := ζ + ζ ^ 2 + ζ ^ 4
    let η' : K := ζ ^ 3 + ζ ^ 5 + ζ ^ 6
    have hprod : η * η' = 0 := by
      have hid : η * η' = (2 : K) := by
        dsimp only [η, η']
        linear_combination (ζ ^ 3 + ζ ^ 2 + ζ + 3) * hζ7 + hgeom
      rw [hid, h2]
    rcases mul_eq_zero.mp hprod with hη0 | hη'0
    · exact not_isTotallyRegular_seven_of_cubic_sum_zero hζ7 1 (by decide)
        (by
          change ζ ^ 1 + (ζ ^ 1) ^ 2 + (ζ ^ 1) ^ 4 = 0
          dsimp only [η] at hη0; linear_combination hη0)
        hreg
    · exact not_isTotallyRegular_seven_of_cubic_sum_zero hζ7 3 (by decide)
        (by
          change ζ ^ 3 + (ζ ^ 3) ^ 2 + (ζ ^ 3) ^ 4 = 0
          dsimp only [η'] at hη'0; linear_combination hη'0 + ζ ^ 5 * hζ7)
        hreg
  · have hkp : k ≤ 7 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    by_cases hk_border : k ≤ 2 ∨ 7 - 2 ≤ k
    · exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_seven hζ hkp
        hk_border hf hg
    · have hk34 : k = 3 ∨ k = 4 := by omega
      rcases hk34 with rfl | rfl
      · exact det_submatrix_seven_three_ne_zero hζ hchar2 hf hg
      · exact det_submatrix_rootDFTMatrix_of_compl (k := 4) Nat.prime_seven hζ
          (fun f' g' hf' hg' => det_submatrix_seven_three_ne_zero hζ.inv hchar2 hf' hg')
          hf hg

/-! ### 2. Zero-`Real` rank-`1` & all-rank DFT rigidity pincer + `{-1, 0, 1}` rational descent -/

private theorem choose_succ_supporting_line (x q r : ℕ) :
    ((q.choose (r + 1) : ℕ) : ℤ) + ((x : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ) ≤
      ((x.choose (r + 1) : ℕ) : ℤ) := by
  have hbounds : ∀ a d : ℕ,
      (d : ℤ) * ((a.choose r : ℕ) : ℤ) ≤
        (((a + d).choose (r + 1) : ℕ) : ℤ) - ((a.choose (r + 1) : ℕ) : ℤ) ∧
      (((a + d).choose (r + 1) : ℕ) : ℤ) - ((a.choose (r + 1) : ℕ) : ℤ) ≤
        (d : ℤ) * (((a + d).choose r : ℕ) : ℤ) := fun a d => by
    induction d with
    | zero => simp only [add_zero, Nat.cast_zero, zero_mul, sub_self, le_refl, and_self]
    | succ d ih =>
      rw [← add_assoc]
      have hstep : (((a + d + 1).choose (r + 1) : ℕ) : ℤ) =
          (((a + d).choose (r + 1) : ℕ) : ℤ) + (((a + d).choose r : ℕ) : ℤ) := by
        rw [Nat.choose_succ_succ (a + d) r]; push_cast; ring
      have hlo : ((a.choose r : ℕ) : ℤ) ≤ (((a + d).choose r : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.choose_le_choose r (Nat.le_add_right a d))
      have hhi : (((a + d).choose r : ℕ) : ℤ) ≤ (((a + d + 1).choose r : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.choose_le_choose r (Nat.le_succ (a + d)))
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
      have hmul_hi : (d : ℤ) * (((a + d).choose r : ℕ) : ℤ) ≤
          (d : ℤ) * (((a + d + 1).choose r : ℕ) : ℤ) := mul_le_mul_of_nonneg_left hhi hd0
      rw [hstep, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith only [ih.left, hlo], by linarith only [ih.right, hhi, hmul_hi]⟩
  rcases le_total q x with hqx | hxq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqx
    have h := (hbounds q d).left
    push_cast at h ⊢
    linarith only [h]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxq
    have h := (hbounds x d).right
    push_cast at h ⊢
    linarith only [h]

private theorem convex_sum_choose_succ_lb {N : ℕ} (c : Fin N → ℕ) (r : ℕ) :
    let U := ∑ i : Fin N, c i
    (N - U % N) * (U / N).choose (r + 1) + (U % N) * (U / N + 1).choose (r + 1) ≤
      ∑ i : Fin N, (c i).choose (r + 1) := by
  intro U
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hU0 : U = 0 := by simp only [U, Finset.univ_eq_empty, Finset.sum_empty]
    rw [hU0]
    simp only [Nat.mod_zero, Nat.sub_self, zero_mul, add_zero]
    exact Nat.zero_le _
  · let q := U / N
    have hrem_le : U % N ≤ N := (Nat.mod_lt U hNpos).le
    have hdiv : N * q + U % N = U := Nat.div_add_mod U N
    have hsum_z : ∑ i : Fin N,
        (((q.choose (r + 1) : ℕ) : ℤ) + ((c i : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ)) ≤
        ∑ i : Fin N, (((c i).choose (r + 1) : ℕ) : ℤ) :=
      Finset.sum_le_sum fun i _ => choose_succ_supporting_line (c i) q r
    have hlhs : ∑ i : Fin N,
        (((q.choose (r + 1) : ℕ) : ℤ) + ((c i : ℤ) - (q : ℤ)) * ((q.choose r : ℕ) : ℤ)) =
        (((N - U % N) * q.choose (r + 1) + (U % N) * (q + 1).choose (r + 1) : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.choose_succ_succ q r]
      have hU_eq : ∑ i : Fin N, (c i : ℤ) = (U : ℤ) := (Nat.cast_sum Finset.univ c).symm
      rw [hU_eq]
      have hdiv_z : (N : ℤ) * (q : ℤ) + ((U % N : ℕ) : ℤ) = (U : ℤ) := by exact_mod_cast hdiv
      have hsub_z : (((N - U % N : ℕ) : ℤ)) = (N : ℤ) - ((U % N : ℕ) : ℤ) :=
        Int.ofNat_sub hrem_le
      rw [Nat.cast_add, Nat.cast_mul, hsub_z, Nat.cast_mul, Nat.cast_add]
      linear_combination (q.choose r : ℤ) * hdiv_z.symm
    rw [hlhs, ← Nat.cast_sum] at hsum_z
    exact Int.ofNat_le.mp hsum_z

private theorem sum_clean_choose_le_of_isTotallyRegular {K : Type*} [Field K] [DecidableEq K]
    {m n r : ℕ} {A B : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) (hB : B.rank ≤ r) :
    (∑ i : Fin m, ((Finset.univ.filter fun j : Fin n => A i j = B i j).card).choose (r + 1)) ≤
      r * n.choose (r + 1) := by
  classical
  have hrow : ∀ i : Fin m,
      ((Finset.univ.filter fun j : Fin n => A i j = B i j).card).choose (r + 1) =
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
          if ∀ j ∈ J, A i j = B i j then 1 else 0 := fun i => by
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext J
    simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol_bound : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
      (∑ i : Fin m, if ∀ j ∈ J, A i j = B i j then 1 else 0) ≤ r := by
    intro J hJ
    have hsum_card : (Finset.univ.filter fun i : Fin m => ∀ j ∈ J, A i j = B i j).card =
        ∑ i : Fin m, if ∀ j ∈ J, A i j = B i j then 1 else 0 := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : ∀ j ∈ J, A i j = B i j
      · simp only [eq_true h, ↓reduceIte]
      · simp only [eq_false h, ↓reduceIte]
    rw [← hsum_card]
    by_contra hgt
    push Not at hgt
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hgt
    have hJ_card : J.card = r + 1 := (Finset.mem_powersetCard.mp hJ).right
    let eI : Fin (r + 1) ≃ {i : Fin m // i ∈ I} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI_card])
    let eJ : Fin (r + 1) ≃ {j : Fin n // j ∈ J} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hJ_card])
    let f : Fin (r + 1) → Fin m := fun a => (eI a).val
    let g : Fin (r + 1) → Fin n := fun b => (eJ b).val
    have hf : Function.Injective f := Subtype.val_injective.comp eI.injective
    have hg : Function.Injective g := Subtype.val_injective.comp eJ.injective
    have hsub_eq : B.submatrix f g = A.submatrix f g := by
      ext a b
      have hi := (Finset.mem_filter.mp (hI_sub (eI a).property)).right
      exact (hi (g b) (eJ b).property).symm
    have hdet : (B.submatrix f g).det ≠ 0 := by
      rw [hsub_eq]
      exact hA (r + 1) f g hf hg
    have hrk_eq : (B.submatrix f g).rank = r + 1 :=
      (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin (r + 1))
    have hrk_le : (B.submatrix f g).rank ≤ r := (Matrix.rank_submatrix_le B f g).trans hB
    omega
  calc ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1),
        ∑ i : Fin m, (if ∀ j ∈ J, A i j = B i j then 1 else 0)
      ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard (r + 1), r :=
        Finset.sum_le_sum hcol_bound
    _ = r * n.choose (r + 1) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]

private theorem sum_clean_add_diffCount {α : Type*} [DecidableEq α] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) α) :
    (∑ i : Fin m, (Finset.univ.filter fun j : Fin n => A i j = B i j).card) + diffCount A B =
      m * n := by
  rw [diffCount_eq_sum, ← Finset.sum_add_distrib]
  have hrow : ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin n => A i j = B i j).card +
        (Finset.univ.filter fun j : Fin n => A i j ≠ B i j).card = n := fun i => by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin n,
        (if A i j = B i j then 1 else 0) + (if A i j ≠ B i j then 1 else 0) = 1 := fun j => by
      by_cases h : A i j = B i j <;>
        simp only [h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem two_mul_choose_two (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  induction x with
  | zero => rfl
  | succ y ihy =>
    have hc : (y + 1).choose 2 = y + y.choose 2 := by
      change (y + 1).choose (1 + 1) = y + y.choose (1 + 1)
      rw [Nat.choose_succ_succ y 1, Nat.choose_one_right]
    rw [hc, Nat.add_sub_cancel]
    rcases y with _ | z
    · rfl
    · rw [Nat.add_sub_cancel] at ihy
      linarith

/-- Discrete Reiman pair bound and quadratic rank-`1` rigidity bound for every totally regular
`m × n` matrix over any field `K`. -/
theorem IsTotallyRegular.choose_two_sub_rigidity_one_le {K : Type*} [Field K] {m n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin m) (Fin n) K} (hA : A.IsTotallyRegular) :
    let u := m * n - A.rigidity 1
    ((n - u % n) * (u / n).choose 2 + (u % n) * (u / n + 1).choose 2 ≤ m.choose 2) ∧
      u * (u - n) ≤ n * m * (m - 1) := by
  classical
  intro u
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq A 1
  have hBt_rank : Bᵀ.rank ≤ 1 := (Matrix.rank_transpose B).trans_le hBrank
  have hdiff_t : diffCount Aᵀ Bᵀ = A.rigidity 1 := by
    rw [← hBdiff, diffCount_eq_card_filter, diffCount_eq_card_filter]
    refine Finset.card_bij (fun p _ => (p.snd, p.fst))
      (fun p hp => by
        have hne := (Finset.mem_filter.mp hp).right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.snd, p.fst), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).right⟩, rfl⟩)
  let c : Fin n → ℕ := fun j => (Finset.univ.filter fun i : Fin m => Aᵀ j i = Bᵀ j i).card
  have hU_eq : ∑ j : Fin n, c j = u := by
    have hsum := sum_clean_add_diffCount Aᵀ Bᵀ
    rw [hdiff_t, mul_comm n m] at hsum
    dsimp only [u, c]
    omega
  have hreiman : (n - u % n) * (u / n).choose 2 + (u % n) * (u / n + 1).choose 2 ≤ m.choose 2 := by
    have h1 := convex_sum_choose_succ_lb c 1
    dsimp only at h1
    rw [hU_eq] at h1
    exact h1.trans ((sum_clean_choose_le_of_isTotallyRegular hA.transpose hBt_rank).trans_eq
      (one_mul _))
  refine ⟨hreiman, ?_⟩
  by_cases hun : u < n
  · rw [Nat.sub_eq_zero_of_le hun.le, mul_zero]
    exact Nat.zero_le _
  · push Not at hun
    have hmul : 2 * n * ((n - u % n) * (u / n).choose 2 + (u % n) * (u / n + 1).choose 2) ≤
        2 * n * m.choose 2 := Nat.mul_le_mul_left (2 * n) hreiman
    have hrhs : 2 * n * m.choose 2 = n * m * (m - 1) := by
      calc 2 * n * m.choose 2 = n * (2 * m.choose 2) := by ring
        _ = n * (m * (m - 1)) := by rw [two_mul_choose_two m]
        _ = n * m * (m - 1) := by ring
    rw [hrhs] at hmul
    let q := u / n
    let rem := u % n
    have hq1 : 1 ≤ q := Nat.div_pos hun hn
    have hrem_le : rem ≤ n := (Nat.mod_lt u hn).le
    have hdiv : n * q + rem = u := Nat.div_add_mod u n
    have hlhs_eq : 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2) =
        n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) := by
      calc 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2)
          = n * ((n - rem) * (2 * q.choose 2) + rem * (2 * (q + 1).choose 2)) := by ring
        _ = n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) := by
            rw [two_mul_choose_two q, two_mul_choose_two (q + 1), Nat.add_sub_cancel]
    change 2 * n * ((n - rem) * q.choose 2 + rem * (q + 1).choose 2) ≤ n * m * (m - 1) at hmul
    rw [hlhs_eq] at hmul
    have hz_le : ((u * (u - n) : ℕ) : ℤ) ≤
        ((n * ((n - rem) * (q * (q - 1)) + rem * ((q + 1) * q)) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.ofNat_sub hun, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        Int.ofNat_sub hrem_le, Nat.cast_mul, Int.ofNat_sub hq1]
      push_cast
      have hdiv_z : (n : ℤ) * (q : ℤ) + (rem : ℤ) = (u : ℤ) := by exact_mod_cast hdiv
      have hrem0 : (0 : ℤ) ≤ rem := Int.natCast_nonneg rem
      have hnrem : (0 : ℤ) ≤ (n : ℤ) - (rem : ℤ) := sub_nonneg.mpr (Int.ofNat_le.mpr hrem_le)
      have hid : (n : ℤ) * (((n : ℤ) - rem) * (q * ((q : ℤ) - 1)) + rem * ((q + 1) * q)) -
          (u : ℤ) * ((u : ℤ) - n) = (rem : ℤ) * ((n : ℤ) - rem) := by
        rw [← hdiv_z]
        ring
      exact sub_nonneg.mp (hid ▸ mul_nonneg hrem0 hnrem)
    exact (Int.ofNat_le.mp hz_le).trans hmul

private theorem rank_vecMulVec_le_one {K : Type*} [Field K] {m n : ℕ}
    (u : Fin m → K) (v : Fin n → K) : (Matrix.vecMulVec u v).rank ≤ 1 := by
  rw [Matrix.vecMulVec_eq (Fin 1)]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))

private theorem le_rigidity_one_of_reiman {K : Type*} [Field K] {n c : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsTotallyRegular)
    (hc : n * n * (n - 1) < (n * n - (c - 1)) * (n * n - (c - 1) - n)) :
    c ≤ A.rigidity 1 := by
  have hlb := (hA.choose_two_sub_rigidity_one_le hn).right
  by_contra hlt
  have hle : n * n - (c - 1) ≤ n * n - A.rigidity 1 := by omega
  have hprod : (n * n - (c - 1)) * (n * n - (c - 1) - n) ≤
      (n * n - A.rigidity 1) * (n * n - A.rigidity 1 - n) :=
    Nat.mul_le_mul hle (by omega)
  omega

/-- Universal `C_6`-spike rank-`1` rigidity upper bound for `rootDFTMatrix K n ζ` for every `3 ≤ n`
(strictly below `(n - 1) ^ 2`). -/
theorem rigidity_one_rootDFTMatrix_le_spike {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).rigidity 1 ≤
      n ^ 2 - ((n - 1) + ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n)) ∧
    (rootDFTMatrix K n ζ).rigidity 1 ≤ n ^ 2 - 3 * n + 3 := by
  classical
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  let u : Fin n → K := fun i => if i.val = n - 1 then ζ else 1
  let v : Fin n → K := fun j =>
    if j.val = 0 ∨ 1 < Nat.gcd j.val n then 1 else ζ ^ ((n - 1) * j.val + (n - 1))
  let B : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec u v
  have hBrank : B.rank ≤ 1 := rank_vecMulVec_le_one u v
  let A := rootDFTMatrix K n ζ
  have hcol0 : n - 1 ≤
      (Finset.univ.filter fun i : Fin n => A i ⟨0, by omega⟩ = B i ⟨0, by omega⟩).card := by
    let emb0 : ℕ → Fin n := fun s => if hs : s < n then ⟨s, hs⟩ else ⟨0, by omega⟩
    have hsub : (Finset.range (n - 1)).image emb0 ⊆
        Finset.univ.filter fun i : Fin n => A i ⟨0, by omega⟩ = B i ⟨0, by omega⟩ := by
      intro i hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      have hs_lt : s < n - 1 := Finset.mem_range.mp hs
      have hsn : s < n := by omega
      have hs_ne : s ≠ n - 1 := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, rootDFTMatrix_apply, mul_zero,
        pow_zero, B, Matrix.vecMulVec_apply, u, v, emb0, hsn, ↓reduceDIte, hs_ne, true_or,
        ↓reduceIte, mul_one]
    have hinj : Set.InjOn emb0 (Finset.range (n - 1)) := fun s₁ hs₁ s₂ hs₂ h => by
      have h1 : s₁ < n := by have := Finset.mem_range.mp hs₁; omega
      have h2 : s₂ < n := by have := Finset.mem_range.mp hs₂; omega
      simpa only [emb0, h1, h2, ↓reduceDIte, Fin.mk.injEq] using h
    calc n - 1 = (Finset.range (n - 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (n - 1)).image emb0).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcol_pos : ∀ j : Fin n, 1 ≤ j.val →
      max 2 (Nat.gcd j.val n) ≤ (Finset.univ.filter fun i : Fin n => A i j = B i j).card := by
    intro j hj1
    have hj0 : j.val ≠ 0 := by omega
    by_cases hgcd : 1 < Nat.gcd j.val n
    · let d := Nat.gcd j.val n
      have hmax : max 2 d = d := Nat.max_eq_right (by omega)
      rw [hmax]
      let t := n / d
      have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right j.val n
      have hd_dvd_j : d ∣ j.val := Nat.gcd_dvd_left j.val n
      have hdt : d * t = n := Nat.mul_div_cancel' hd_dvd_n
      have ht_pos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with ht0 | hpos
        · exfalso
          change t = 0 at ht0
          rw [ht0, mul_zero] at hdt
          omega
        · exact hpos
      have ht2 : 2 ≤ t := by
        rcases t with _ | _ | t'
        · omega
        · have hd_le : d ≤ j.val := Nat.le_of_dvd (by omega) hd_dvd_j
          have hjn := j.isLt
          omega
        · omega
      let embd : ℕ → Fin n := fun s => if hs : s * t < n then ⟨s * t, hs⟩ else ⟨0, by omega⟩
      have hs_bound : ∀ s < d, s * t < n - 1 := fun s hs => by
        have hle : s * t ≤ (d - 1) * t := Nat.mul_le_mul_right t (by omega)
        have hsub_t : (d - 1) * t + t = n := by
          calc (d - 1) * t + t = (d - 1 + 1) * t := by ring
            _ = d * t := by rw [Nat.sub_add_cancel (by omega)]
            _ = n := hdt
        omega
      have hsub : (Finset.range d).image embd ⊆
          Finset.univ.filter fun i : Fin n => A i j = B i j := by
        intro i hi
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
        have hs_lt_d : s < d := Finset.mem_range.mp hs
        have hst_lt1 : s * t < n - 1 := hs_bound s hs_lt_d
        have hst_lt : s * t < n := by omega
        have hst_ne : s * t ≠ n - 1 := by omega
        obtain ⟨qj, hqj⟩ := hd_dvd_j
        have hpow1 : ζ ^ ((s * t) * j.val) = 1 := by
          have hmul_n : (s * t) * j.val = n * (s * qj) := by
            rw [hqj, ← hdt]; ring
          rw [hmul_n, pow_mul, hζn, one_pow]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, rootDFTMatrix_apply,
          B, Matrix.vecMulVec_apply, u, v, embd, hst_lt, ↓reduceDIte, hst_ne, hgcd, or_true,
          ↓reduceIte, mul_one, hpow1]
      have hinj : Set.InjOn embd (Finset.range d) := fun s₁ hs₁ s₂ hs₂ h => by
        have h1 : s₁ * t < n := by have := hs_bound s₁ (Finset.mem_range.mp hs₁); omega
        have h2 : s₂ * t < n := by have := hs_bound s₂ (Finset.mem_range.mp hs₂); omega
        have hmul_eq : s₁ * t = s₂ * t := by
          simpa only [embd, h1, h2, ↓reduceDIte, Fin.mk.injEq] using h
        exact Nat.mul_right_cancel ht_pos hmul_eq
      calc d = (Finset.range d).card := (Finset.card_range d).symm
        _ = ((Finset.range d).image embd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    · have hgcd1 : Nat.gcd j.val n = 1 := by
        have hpos : 0 < Nat.gcd j.val n := Nat.gcd_pos_of_pos_right j.val (by omega)
        omega
      have hmax : max 2 (Nat.gcd j.val n) = 2 := by rw [hgcd1]; decide
      rw [hmax]
      let i₁ : Fin n := ⟨n - 1, by omega⟩
      let target : ℕ := (n - 1) * j.val + (n - 1)
      let x_int : ℤ := (target : ℤ) * Nat.gcdA j.val n
      let x_nat : ℕ := (x_int % (n : ℤ)).toNat
      have hn_zpos : (0 : ℤ) < n := Int.natCast_pos.mpr (by omega)
      have hx_nonneg : 0 ≤ x_int % (n : ℤ) := Int.emod_nonneg x_int (ne_of_gt hn_zpos)
      have hx_lt_z : x_int % (n : ℤ) < n := Int.emod_lt_of_pos x_int hn_zpos
      have hx_cast : (x_nat : ℤ) = x_int % (n : ℤ) := Int.toNat_of_nonneg hx_nonneg
      have hx_lt : x_nat < n := Int.ofNat_lt.mp (hx_cast ▸ hx_lt_z)
      let i₂ : Fin n := ⟨x_nat, hx_lt⟩
      have hcong_z : (n : ℤ) ∣ ((x_nat * j.val : ℕ) : ℤ) - (target : ℤ) := by
        have hbez := Nat.gcd_eq_gcd_ab j.val n
        rw [hgcd1, Nat.cast_one] at hbez
        have hdiv_x := Int.emod_add_mul_ediv x_int (n : ℤ)
        rw [← hx_cast] at hdiv_x
        refine ⟨-(x_int / (n : ℤ)) * (j.val : ℤ) - (target : ℤ) * Nat.gcdB j.val n, ?_⟩
        push_cast
        dsimp only [x_int] at hdiv_x ⊢
        linear_combination (j.val : ℤ) * hdiv_x - (target : ℤ) * hbez
      have hi₂_ne : x_nat ≠ n - 1 := by
        intro heq
        rw [heq] at hcong_z
        obtain ⟨q, hq⟩ := hcong_z
        have ht_eq : (((n - 1) * j.val : ℕ) : ℤ) + ((n - 1 : ℕ) : ℤ) = (target : ℤ) := by
          dsimp only [target]
          exact_mod_cast rfl
        have hdvd_n1 : (n : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := ⟨-q, by linear_combination ht_eq - hq⟩
        have hn1_pos : 0 < n - 1 := by omega
        have hle_n : n ≤ n - 1 :=
          Nat.le_of_dvd hn1_pos (Int.ofNat_dvd.mp hdvd_n1)
        omega
      have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h => hi₂_ne (congrArg Fin.val h.symm)
      have hmod_eq : (x_nat * j.val) % n = target % n := by
        have hz_mod : (((x_nat * j.val : ℕ) : ℤ)) % (n : ℤ) = (target : ℤ) % (n : ℤ) := by
          obtain ⟨q, hq⟩ := hcong_z
          have h1 : (((x_nat * j.val : ℕ) : ℤ)) = (target : ℤ) + (n : ℤ) * q := by
            linear_combination hq
          rw [h1, Int.add_mul_emod_self_left]
        exact Int.ofNat_inj.mp (by rw [Int.natCast_emod, Int.natCast_emod]; exact hz_mod)
      have hi₁_clean : A i₁ j = B i₁ j := by
        simp only [A, rootDFTMatrix_apply, B, Matrix.vecMulVec_apply, u, v, i₁, ↓reduceIte,
          hj0, hgcd, or_self]
        rw [← pow_succ', show (n - 1) * j.val + (n - 1) + 1 = (n - 1) * j.val + n by omega,
          pow_add, hζn, mul_one]
      have hi₂_clean : A i₂ j = B i₂ j := by
        simp only [A, rootDFTMatrix_apply, B, Matrix.vecMulVec_apply, u, v, i₂, hi₂_ne,
          ↓reduceIte, hj0, hgcd, or_self, one_mul]
        rw [pow_eq_pow_mod hζn (x_nat * j.val), hmod_eq, ← pow_eq_pow_mod hζn target]
      have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆
          Finset.univ.filter fun i : Fin n => A i j = B i j := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_clean⟩
        · rw [Finset.mem_singleton.mp hi2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂_clean⟩
      calc 2 = ({i₁, i₂} : Finset (Fin n)).card := (Finset.card_pair hi₁_ne_i₂).symm
        _ ≤ _ := Finset.card_le_card hsub
  have hclean_sum : (n - 1) + ∑ m ∈ Finset.Ico 1 n, max 2 (Nat.gcd m n) ≤
      ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card := by
    let colClean : ℕ → ℕ := fun m =>
      if hm : m < n then
        (Finset.univ.filter fun i : Fin n => A i ⟨m, hm⟩ = B i ⟨m, hm⟩).card
      else 0
    have hcol_eq : ∀ j : Fin n,
        (Finset.univ.filter fun i : Fin n => A i j = B i j).card = colClean j.val := fun j => by
      simp only [colClean, j.isLt, ↓reduceDIte]
    simp_rw [hcol_eq]
    rw [Fin.sum_univ_eq_sum_range colClean n]
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    have h0_lt : 0 < n := by omega
    dsimp only [colClean]
    simp only [h0_lt, ↓reduceDIte]
    refine Nat.add_le_add hcol0 (Finset.sum_le_sum fun m hm => ?_)
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
    simp only [hmn, ↓reduceDIte]
    exact hcol_pos ⟨m, hmn⟩ hm1
  have hclean_row_col :
      (∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card) + diffCount A B =
        n ^ 2 := by
    have htr : ∑ j : Fin n, (Finset.univ.filter fun i : Fin n => A i j = B i j).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => A i j = B i j).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [htr, sq]
    exact sum_clean_add_diffCount A B
  have hfirst : A.rigidity 1 ≤
      n ^ 2 - ((n - 1) + ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n)) := by
    refine (rigidity_le hBrank).trans ?_
    omega
  have hsum_ge : 2 * (n - 1) ≤ ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n) := by
    calc 2 * (n - 1) = ∑ _ ∈ Finset.Ico 1 n, 2 := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.Ico 1 n, max 2 (Nat.gcd j n) :=
          Finset.sum_le_sum fun j _ => le_max_left 2 (Nat.gcd j n)
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hn2 : 3 * n ≤ n ^ 2 + 3 := by nlinarith only [hn]
  omega

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 2 ζ`. -/
theorem rigidity_one_rootDFTMatrix_two {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 2) :
    (rootDFTMatrix K 2 ζ).rigidity 1 = 1 := by
  have hub : (rootDFTMatrix K 2 ζ).rigidity 1 ≤ 1 := by
    have h1 := rigidity_le_sq_sub (rootDFTMatrix K 2 ζ) 1
    rw [Fintype.card_fin] at h1
    exact h1.trans (by decide)
  have hreg : (rootDFTMatrix K 2 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inl rfl)) hζ
  exact le_antisymm hub (le_rigidity_one_of_reiman (by omega) hreg (by decide))

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 3 ζ`. -/
theorem rigidity_one_rootDFTMatrix_three {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    (rootDFTMatrix K 3 ζ).rigidity 1 = 3 := by
  have hub : (rootDFTMatrix K 3 ζ).rigidity 1 ≤ 3 :=
    (rigidity_one_rootDFTMatrix_le_spike (by omega) hζ).right
  have hreg : (rootDFTMatrix K 3 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inl rfl))) hζ
  exact le_antisymm hub (le_rigidity_one_of_reiman (by omega) hreg (by decide))

/-- Exact all-field rank-`1` rigidity of `rootDFTMatrix K 5 ζ`. -/
theorem rigidity_one_rootDFTMatrix_five {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    (rootDFTMatrix K 5 ζ).rigidity 1 = 13 := by
  have hub0 := (rigidity_one_rootDFTMatrix_le_spike (by omega) hζ).left
  have hval : 5 ^ 2 - ((5 - 1) + ∑ j ∈ Finset.Ico 1 5, max 2 (Nat.gcd j 5)) = 13 := by decide
  rw [hval] at hub0
  have hreg : (rootDFTMatrix K 5 ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inr rfl))) hζ
  exact le_antisymm hub0 (le_rigidity_one_of_reiman (by omega) hreg (by decide))

private theorem rigidity_one_rootDFTMatrix_le_of_exp {K : Type*} [Field K] {n : ℕ} {ζ : K}
    (hζ : ζ ^ n = 1) (u_exp v_exp : Fin n → ℕ) :
    (rootDFTMatrix K n ζ).rigidity 1 ≤
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (u_exp p.fst + v_exp p.snd) % n ≠ (p.fst.val * p.snd.val) % n).card := by
  classical
  let u : Fin n → K := fun i => ζ ^ (u_exp i)
  let v : Fin n → K := fun j => ζ ^ (v_exp j)
  let B : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec u v
  have hBrank : B.rank ≤ 1 := rank_vecMulVec_le_one u v
  refine (rigidity_le hBrank).trans ?_
  rw [diffCount_eq_card_filter]
  refine Finset.card_le_card fun p hp => ?_
  have hne : rootDFTMatrix K n ζ p.fst p.snd ≠ B p.fst p.snd := (Finset.mem_filter.mp hp).right
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun hmod => hne ?_⟩
  simp only [rootDFTMatrix_apply, B, Matrix.vecMulVec_apply, u, v, ← pow_add]
  rw [pow_eq_pow_mod hζ (p.fst.val * p.snd.val), ← hmod,
    ← pow_eq_pow_mod hζ (u_exp p.fst + v_exp p.snd)]

/-- Exact rank-`1` rigidity `6` of composite `rootDFTMatrix K 4 ζ`, strictly below the universal
threshold `7` of every `4 × 4` totally regular matrix. -/
theorem rigidity_one_rootDFTMatrix_four_lt_totallyRegular {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 4) :
    (rootDFTMatrix K 4 ζ).rigidity 1 = 6 ∧
      ∀ A : Matrix (Fin 4) (Fin 4) K, A.IsTotallyRegular → 7 ≤ A.rigidity 1 := by
  classical
  refine ⟨le_antisymm ?_ ?_, fun A hA => le_rigidity_one_of_reiman (by omega) hA (by decide)⟩
  · have hub := rigidity_one_rootDFTMatrix_le_of_exp hζ.pow_eq_one ![0, 0, 0, 2] ![0, 1, 0, 3]
    have hc : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        ((![0, 0, 0, 2] : Fin 4 → ℕ) p.fst + (![0, 1, 0, 3] : Fin 4 → ℕ) p.snd) % 4 ≠
          (p.fst.val * p.snd.val) % 4).card = 6 := by decide
    exact hub.trans_eq hc
  · rw [le_rigidity_iff]
    intro B hBrank
    let D := rootDFTMatrix K 4 ζ
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hpow_inj : Function.Injective (fun i : Fin 4 => ζ ^ i.val) := fun i₁ i₂ heq =>
      Fin.ext (isPrimitiveRoot_pow_inj (by omega) hζ i₁.isLt i₂.isLt heq)
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin 4 → K, ∀ i j : Fin 4, B i j = u i * v j := by
      rcases Nat.eq_zero_or_pos B.rank with hr0 | hrpos
      · have hB0 : B = 0 := Matrix.rank_eq_zero_iff.mp hr0
        exact ⟨0, 0, fun i j => by simp only [hB0, Matrix.zero_apply, Pi.zero_apply, zero_mul]⟩
      · have hr1 : B.rank = 1 := by omega
        obtain ⟨C, M, hCM⟩ := B.exists_eq_mul_rank
        let z0 : Fin B.rank := ⟨0, hrpos⟩
        refine ⟨fun i => C i z0, fun j => M z0 j, fun i j => ?_⟩
        rw [hCM, Matrix.mul_apply, Finset.sum_eq_single z0]
        · intro t _ htz
          exfalso
          have htlt : t.val < 1 := lt_of_lt_of_eq t.isLt hr1
          have hz0 : z0.val = 0 := rfl
          exact htz (Fin.ext (by omega))
        · intro hz; exact absurd (Finset.mem_univ z0) hz
    let S : Fin 4 → Finset (Fin 4) := fun j =>
      Finset.univ.filter fun i : Fin 4 => D i j = B i j
    have hpair_le_five : ∀ (j : Fin 4) (hjlt : j.val + 1 < 4),
        (S j).card + (S ⟨j.val + 1, hjlt⟩).card ≤ 5 := by
      intro j hjlt
      let j' : Fin 4 := ⟨j.val + 1, hjlt⟩
      have hinter : (S j ∩ S j').card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
        have h1j : D i₁ j = u i₁ * v j := by
          rw [← huv]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).left).right
        have h1j' : D i₁ j' = u i₁ * v j' := by
          rw [← huv]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₁).right).right
        have h2j : D i₂ j = u i₂ * v j := by
          rw [← huv]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).left).right
        have h2j' : D i₂ j' = u i₂ * v j' := by
          rw [← huv]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi₂).right).right
        have hcross : D i₁ j' * D i₂ j = D i₁ j * D i₂ j' := by
          rw [h1j', h2j, h1j, h2j']; ring
        simp only [D, rootDFTMatrix_apply, j', ← pow_add] at hcross
        have hexp1 : i₁.val * (j.val + 1) + i₂.val * j.val =
            (i₁.val + i₂.val) * j.val + i₁.val := by ring
        have hexp2 : i₁.val * j.val + i₂.val * (j.val + 1) =
            (i₁.val + i₂.val) * j.val + i₂.val := by ring
        rw [hexp1, hexp2, pow_add, pow_add] at hcross
        exact hpow_inj (mul_left_cancel₀ (pow_ne_zero _ hζ0) hcross)
      have hunion : (S j ∪ S j').card ≤ 4 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
      have hcard_iu := Finset.card_union_add_card_inter (S j) (S j')
      change (S j).card + (S j').card ≤ 5
      omega
    have h01 := hpair_le_five 0 (by decide)
    have h23 := hpair_le_five 2 (by decide)
    have hsum_clean : (∑ j : Fin 4, (S j).card) ≤ 10 := by
      rw [Fin.sum_univ_four]
      change (S 0).card + (S 1).card ≤ 5 at h01
      change (S 2).card + (S 3).card ≤ 5 at h23
      omega
    have htotal : (∑ j : Fin 4, (S j).card) + diffCount D B = 16 := by
      have htr : ∑ j : Fin 4, (S j).card =
          ∑ i : Fin 4, (Finset.univ.filter fun j : Fin 4 => D i j = B i j).card := by
        dsimp only [S]
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [htr]
      exact sum_clean_add_diffCount D B
    change 6 ≤ diffCount D B
    omega

/-- Rank-`1` rigidity at most `18` of composite `rootDFTMatrix K 6 ζ`, strictly below the universal
threshold `20` of every `6 × 6` totally regular matrix. -/
theorem rigidity_one_rootDFTMatrix_six_lt_totallyRegular {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 6) :
    (rootDFTMatrix K 6 ζ).rigidity 1 ≤ 18 ∧
      ∀ A : Matrix (Fin 6) (Fin 6) K, A.IsTotallyRegular → 20 ≤ A.rigidity 1 := by
  refine ⟨?_, fun A hA => le_rigidity_one_of_reiman (by omega) hA (by decide)⟩
  · have hub := rigidity_one_rootDFTMatrix_le_of_exp hζ.pow_eq_one
      ![0, 0, 0, 0, 0, 2] ![0, 3, 2, 0, 0, 5]
    have hc : (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
        ((![0, 0, 0, 0, 0, 2] : Fin 6 → ℕ) p.fst +
          (![0, 3, 2, 0, 0, 5] : Fin 6 → ℕ) p.snd) % 6 ≠
          (p.fst.val * p.snd.val) % 6).card = 18 := by decide
    exact hub.trans_eq hc

/-- Composite periodic-row folding upper bound on rank-`a` rigidity of `rootDFTMatrix K (a * b) ζ`.
-/
theorem rigidity_rootDFTMatrix_mul_le_pillai {K : Type*} [Field K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) {ζ : K} (hζ : IsPrimitiveRoot ζ (a * b)) :
    (rootDFTMatrix K (a * b) ζ).rigidity a ≤
      (a * b) ^ 2 - a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b := by
  classical
  have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  let P : Matrix (Fin (a * b)) (Fin a) K :=
    Matrix.of fun i r => if i.val % a = r.val then 1 else 0
  let Q : Matrix (Fin a) (Fin (a * b)) K :=
    Matrix.of fun r j => ζ ^ (r.val * j.val)
  let B : Matrix (Fin (a * b)) (Fin (a * b)) K := P * Q
  have hBrank : B.rank ≤ a :=
    (Matrix.rank_mul_le_left P Q).trans
      ((Matrix.rank_le_card_width P).trans_eq (Fintype.card_fin a))
  have hB_apply : ∀ i j : Fin (a * b), B i j = ζ ^ ((i.val % a) * j.val) := fun i j => by
    dsimp only [B]
    rw [Matrix.mul_apply]
    let r0 : Fin a := ⟨i.val % a, Nat.mod_lt i.val ha⟩
    rw [Finset.sum_eq_single r0]
    · simp only [P, Q, Matrix.of_apply, r0, ↓reduceIte, one_mul]
    · intro r _ hr
      have hne : i.val % a ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp only [P, Matrix.of_apply, hne, ↓reduceIte, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r0) hr
  let A := rootDFTMatrix K (a * b) ζ
  have hrow_clean : ∀ i : Fin (a * b),
      a * Nat.gcd (i.val / a) b ≤
        (Finset.univ.filter fun j : Fin (a * b) => A i j = B i j).card := by
    intro i
    let q := i.val / a
    let g := Nat.gcd q b
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right q b
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left q b
    let d := b / g
    have hdg : d * g = b := Nat.div_mul_cancel hg_dvd_b
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · exfalso
        change d = 0 at hd0
        rw [hd0, zero_mul] at hdg
        omega
      · exact hpos
    let emb : ℕ → Fin (a * b) := fun m =>
      if hm : d * m < a * b then ⟨d * m, hm⟩ else ⟨0, hab_pos⟩
    have hm_bound : ∀ m < a * g, d * m < a * b := fun m hm => by
      calc d * m < d * (a * g) := Nat.mul_lt_mul_of_pos_left hm hd_pos
        _ = a * (d * g) := by ring
        _ = a * b := by rw [hdg]
    have hsub : (Finset.range (a * g)).image emb ⊆
        Finset.univ.filter fun j : Fin (a * b) => A i j = B i j := by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
      have hmlt : d * m < a * b := hm_bound m (Finset.mem_range.mp hm)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hB_apply]
      simp only [A, rootDFTMatrix_apply, emb, hmlt, ↓reduceDIte]
      obtain ⟨qq, hqq⟩ := hg_dvd_q
      let r_rem := i.val % a
      have hdiv_i : i.val = a * q + r_rem := (Nat.div_add_mod i.val a).symm
      have hexp : (a * (g * qq) + r_rem) * (d * m) =
          (a * b) * (qq * m) + r_rem * (d * m) := by
        rw [← hdg]
        ring
      have hexp' : i.val * (d * m) = (a * b) * (qq * m) + (i.val % a) * (d * m) := by
        conv_lhs => rw [hdiv_i, hqq]
        exact hexp
      rw [hexp', pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hinj : Set.InjOn emb (Finset.range (a * g)) := fun m₁ hm₁ m₂ hm₂ h => by
      have h1 := hm_bound m₁ (Finset.mem_range.mp hm₁)
      have h2 := hm_bound m₂ (Finset.mem_range.mp hm₂)
      have hdm : d * m₁ = d * m₂ := by
        simpa only [emb, h1, h2, ↓reduceDIte, Fin.mk.injEq] using h
      exact Nat.mul_left_cancel hd_pos hdm
    calc a * g = (Finset.range (a * g)).card := (Finset.card_range _).symm
      _ = ((Finset.range (a * g)).image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum_rows : a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b =
      ∑ i : Fin (a * b), a * Nat.gcd (i.val / a) b := by
    let e_qr : Fin b × Fin a ≃ Fin (a * b) :=
      { toFun := fun qr => ⟨a * qr.fst.val + qr.snd.val, by
          have hq := qr.fst.isLt
          have hr := qr.snd.isLt
          have h1 : a * qr.fst.val + qr.snd.val < a * (qr.fst.val + 1) := by ring_nf; omega
          have h2 : a * (qr.fst.val + 1) ≤ a * b := Nat.mul_le_mul_left a (by omega)
          omega⟩
        invFun := fun i => (⟨i.val / a, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % a, Nat.mod_lt _ ha⟩)
        left_inv := fun qr => by
          have hr := qr.snd.isLt
          ext
          · dsimp only
            rw [Nat.mul_add_div ha, Nat.div_eq_zero_iff.mpr (Or.inr hr), add_zero]
          · dsimp only
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        right_inv := fun i => Fin.ext (Nat.div_add_mod i.val a) }
    rw [← Equiv.sum_comp e_qr]
    have hdiv_qr : ∀ qr : Fin b × Fin a, (e_qr qr).val / a = qr.fst.val := fun qr => by
      simp only [e_qr, Equiv.coe_fn_mk]
      rw [Nat.mul_add_div ha, Nat.div_eq_zero_iff.mpr (Or.inr qr.snd.isLt), add_zero]
    simp_rw [hdiv_qr]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Fin b, (∑ _ : Fin a, a * Nat.gcd q.val b) = a ^ 2 * Nat.gcd q.val b :=
      fun q => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun q => Nat.gcd q b) b]
  have hclean_total : a ^ 2 * ∑ q ∈ Finset.range b, Nat.gcd q b ≤
      ∑ i : Fin (a * b), (Finset.univ.filter fun j : Fin (a * b) => A i j = B i j).card := by
    rw [hsum_rows]
    exact Finset.sum_le_sum fun i _ => hrow_clean i
  have hadd := sum_clean_add_diffCount A B
  rw [← sq] at hadd
  refine (rigidity_le hBrank).trans ?_
  dsimp only [A] at hadd hclean_total
  omega

/-- All-rank Shokrollahi–Spielman–Stemann convex-binomial rigidity lower bound for prime
`rootDFTMatrix K p ζ` across all `r < p` over any characteristic-zero field `K`
(after Shokrollahi, Spielman, and Stemann, 1997; exact locator not verified offline). -/
theorem rootDFTMatrix_prime_choose_rigidity_lb {K : Type*} [Field K] [CharZero K]
    {p r : ℕ} (hp : p.Prime) (hrp : r < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    let s := (rootDFTMatrix K p ζ).rigidity r
    (p - s % p) * (p - s / p).choose (r + 1) + (s % p) * (p - s / p - 1).choose (r + 1) ≤
      r * p.choose (r + 1) := by
  classical
  intro s
  have _ : r < p := hrp
  have hreg : (rootDFTMatrix K p ζ).IsTotallyRegular :=
    isTotallyRegular_rootDFTMatrix_of_prime hp hζ
  obtain ⟨B, hBrank, hBdiff⟩ := exists_rigidity_eq (rootDFTMatrix K p ζ) r
  let c : Fin p → ℕ := fun i =>
    (Finset.univ.filter fun j : Fin p => rootDFTMatrix K p ζ i j = B i j).card
  have hs_le : s ≤ p * p := by
    simpa only [Fintype.card_fin] using rigidity_le_card (rootDFTMatrix K p ζ) r
  have hU_eq : ∑ i : Fin p, c i = p * p - s := by
    have hsum := sum_clean_add_diffCount (rootDFTMatrix K p ζ) B
    rw [hBdiff] at hsum
    dsimp only [c, s] at hsum ⊢
    omega
  have hconv := convex_sum_choose_succ_lb c r
  dsimp only at hconv
  have hub := sum_clean_choose_le_of_isTotallyRegular hreg hBrank
  have hchain : (p - (p * p - s) % p) * ((p * p - s) / p).choose (r + 1) +
      ((p * p - s) % p) * ((p * p - s) / p + 1).choose (r + 1) ≤ r * p.choose (r + 1) := by
    rw [← hU_eq]; exact hconv.trans hub
  have hp_pos : 0 < p := hp.pos
  have hs_div := Nat.div_add_mod s p
  by_cases hrem0 : s % p = 0
  · have hU_val : p * p - s = (p - s / p) * p := by
      have hs_eq : s = s / p * p := by
        rw [mul_comm, ← Nat.add_zero (p * (s / p)), ← hrem0, hs_div]
      conv_lhs => rw [hs_eq]
      rw [Nat.sub_mul]
    rw [hU_val, Nat.mul_mod_left, Nat.mul_div_left _ hp_pos] at hchain
    change (p - s % p) * (p - s / p).choose (r + 1) +
      (s % p) * (p - s / p - 1).choose (r + 1) ≤ r * p.choose (r + 1)
    rw [hrem0]
    simpa only [Nat.sub_zero, zero_mul, add_zero] using hchain
  · have hrem_lt : s % p < p := Nat.mod_lt s hp_pos
    have hqp_lt : s / p < p := Nat.div_lt_of_lt_mul
      (lt_of_le_of_ne hs_le fun heq => hrem0 (by rw [heq, Nat.mul_mod_right]))
    have hU_val : (p - s % p) + p * (p - s / p - 1) = p * p - s := by
      have h1 : p * (p - s / p - 1) + p * (s / p) + p = p * p := by
        calc p * (p - s / p - 1) + p * (s / p) + p =
              p * ((p - s / p - 1) + (s / p) + 1) := by ring
          _ = p * p := by rw [show (p - s / p - 1) + (s / p) + 1 = p by omega]
      omega
    have hpm_lt : p - s % p < p := by omega
    have hU_mod : (p * p - s) % p = p - s % p := by
      rw [← hU_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpm_lt]
    have hU_div : (p * p - s) / p = p - s / p - 1 := by
      rw [← hU_val, Nat.add_mul_div_left _ _ hp_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hpm_lt), zero_add]
    rw [hU_mod, hU_div, Nat.sub_sub_self hrem_lt.le,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hqp_lt), add_comm] at hchain
    exact hchain

/-- Computable `{-1, 0, 1}`-entry Galois power-basis expansion of prime `DFT_p` over any ring `R`,
representing `(i, j) ↦ ζ ^ ((i * j) % p)` in the basis `1, ζ, …, ζ ^ (p - 2)` modulo `Φ_p`. -/
@[expose] def cyclotomicPrimeDFT (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin (p - 1) × Fin p) (Fin p) R :=
  Matrix.of fun si j =>
    let e := (si.snd.val * j.val) % p
    if e = p - 1 then -1 else if e = si.fst.val then 1 else 0

/-- Square `((p - 1) * p) × ((p - 1) * p)` `{-1, 0, 1}` matrix tiling `p - 1` horizontal copies of
`cyclotomicPrimeDFT R p`. -/
@[expose] def cyclotomicPrimeDFTSquare (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin ((p - 1) * p)) (Fin ((p - 1) * p)) R :=
  Matrix.of fun row col =>
    let e := ((row.val % p) * (col.val % p)) % p
    if e = p - 1 then -1 else if e = row.val / p then 1 else 0

private noncomputable def primeCyclotomicRat (p : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range p, Polynomial.X ^ s

private theorem mul_sub_one_primeCyclotomicRat (p : ℕ) :
    (Polynomial.X - 1) * primeCyclotomicRat p = Polynomial.X ^ p - 1 :=
  sub_one_mul_geom_sum Polynomial.X p

private theorem primeCyclotomicRat_comp_one_add_X (p : ℕ) :
    (primeCyclotomicRat p).comp (1 + Polynomial.X) =
      (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) := by
  have hmul1 : Polynomial.X * (primeCyclotomicRat p).comp (1 + Polynomial.X) =
      (1 + Polynomial.X : Polynomial ℚ) ^ p - 1 := by
    have h := congrArg (fun P : Polynomial ℚ => P.comp (1 + Polynomial.X))
      (mul_sub_one_primeCyclotomicRat p)
    simpa only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.pow_comp, add_sub_cancel_left] using h
  have hmul2 : Polynomial.X * (shiftedCyclotomicInt p).map (Int.castRingHom ℚ) =
      (1 + Polynomial.X : Polynomial ℚ) ^ p - 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) (X_mul_shiftedCyclotomicInt p)
    simpa only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one] using h
  exact mul_left_cancel₀ Polynomial.X_ne_zero (hmul1.trans hmul2.symm)

private theorem irreducible_primeCyclotomicRat {p : ℕ} (hp : p.Prime) :
    Irreducible (primeCyclotomicRat p) := by
  have hirr_shift := irreducible_shiftedCyclotomicRat hp
  rw [← primeCyclotomicRat_comp_one_add_X p] at hirr_shift
  have hinv_comp : ∀ P : Polynomial ℚ, (P.comp (1 + Polynomial.X)).comp (Polynomial.X - 1) = P :=
    fun P => by
      rw [Polynomial.comp_assoc]
      have hid : (1 + Polynomial.X : Polynomial ℚ).comp (Polynomial.X - 1) = Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
        ring
      rw [hid, Polynomial.comp_X]
  have hunit_of_comp : ∀ P : Polynomial ℚ, IsUnit (P.comp (1 + Polynomial.X)) → IsUnit P := by
    intro P hu
    have hdeg0 : (P.comp (1 + Polynomial.X)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    let c := (P.comp (1 + Polynomial.X)).coeff 0
    have hC : P.comp (1 + Polynomial.X) = Polynomial.C c :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : c ≠ 0 := fun h0 => by
      have h0p : P.comp (1 + Polynomial.X) = 0 := by rw [hC, h0, map_zero]
      exact not_isUnit_zero (h0p ▸ hu)
    have hPC : P = Polynomial.C c := by
      rw [← hinv_comp P, hC, Polynomial.C_comp]
    refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹, ?_⟩
    rw [hPC, ← Polynomial.C.map_mul, mul_inv_cancel₀ hc0, Polynomial.C.map_one]
  refine Irreducible.mk (fun hu => hirr_shift.not_isUnit ?_) fun A B hAB => ?_
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    let c := (primeCyclotomicRat p).coeff 0
    have hC : primeCyclotomicRat p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : c ≠ 0 := fun h0 => by
      have h0p : primeCyclotomicRat p = 0 := by rw [hC, h0, map_zero]
      exact not_isUnit_zero (h0p ▸ hu)
    rw [hC, Polynomial.C_comp]
    refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹, ?_⟩
    rw [← Polynomial.C.map_mul, mul_inv_cancel₀ hc0, Polynomial.C.map_one]
  · have hcomp_AB : (primeCyclotomicRat p).comp (1 + Polynomial.X) =
        A.comp (1 + Polynomial.X) * B.comp (1 + Polynomial.X) := by
      rw [hAB, Polynomial.mul_comp]
    rcases hirr_shift.isUnit_or_isUnit hcomp_AB with hAu | hBu
    · exact Or.inl (hunit_of_comp A hAu)
    · exact Or.inr (hunit_of_comp B hBu)

/-- Unconditional all-rank rigidity lower bound for the explicit `{-1, 0, 1}` rational matrix
`cyclotomicPrimeDFTSquare ℚ p` via Chebotarev descent from `ℚ(ζ_p)`. -/
theorem cyclotomicPrimeDFTSquare_choose_rigidity_lb {p r : ℕ} (hp : p.Prime) (hrp : r < p) :
    ∃ s₀ : ℕ, s₀ ≤ p ^ 2 ∧
      (p - 1) * s₀ ≤ (cyclotomicPrimeDFTSquare ℚ p).rigidity r ∧
      (p - s₀ % p) * (p - s₀ / p).choose (r + 1) +
        (s₀ % p) * (p - s₀ / p - 1).choose (r + 1) ≤ r * p.choose (r + 1) := by
  classical
  have : Fact (Irreducible (primeCyclotomicRat p)) := ⟨irreducible_primeCyclotomicRat hp⟩
  let L := AdjoinRoot (primeCyclotomicRat p)
  have hchar0 : CharZero L :=
    ⟨fun a b hab => by
      have hinj := (AdjoinRoot.of (primeCyclotomicRat p)).injective
      have hq : (a : ℚ) = (b : ℚ) := hinj (by
        simpa only [map_natCast] using hab)
      exact Nat.cast_injective hq⟩
  let ζ : L := AdjoinRoot.root (primeCyclotomicRat p)
  have hgeom0 : ∑ s ∈ Finset.range p, ζ ^ s = 0 := by
    have hr : Polynomial.eval₂ (AdjoinRoot.of (primeCyclotomicRat p)) ζ
        (primeCyclotomicRat p) = 0 := AdjoinRoot.eval₂_root (primeCyclotomicRat p)
    conv at hr => lhs; arg 3; unfold primeCyclotomicRat
    have hev : ∀ m : ℕ,
        Polynomial.eval₂ (AdjoinRoot.of (primeCyclotomicRat p)) ζ
          (∑ s ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ s) =
          ∑ s ∈ Finset.range m, ζ ^ s := fun m => by
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Polynomial.eval₂_zero]
      | succ m ihm =>
        rw [Finset.sum_range_succ, Polynomial.eval₂_add, ihm, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Finset.sum_range_succ]
    rwa [hev p] at hr
  have hζp : ζ ^ p = 1 := by
    have h0 := sub_one_mul_geom_sum ζ p
    rw [hgeom0, mul_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hζ_ne1 : ζ ≠ 1 := fun h1 => by
    rw [h1] at hgeom0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hgeom0
    exact Nat.cast_ne_zero.mpr hp.ne_zero hgeom0
  have hζ_prim : IsPrimitiveRoot ζ p := isPrimitiveRoot_of_prime_pow_eq_one hp hζp hζ_ne1
  let s₀ := (rootDFTMatrix L p ζ).rigidity r
  have hs₀_le : s₀ ≤ p ^ 2 := by
    rw [sq]
    simpa only [Fintype.card_fin] using rigidity_le_card (rootDFTMatrix L p ζ) r
  have hs₀_sss := rootDFTMatrix_prime_choose_rigidity_lb hp hrp hζ_prim
  dsimp only at hs₀_sss
  have hexpand : ∀ i j : Fin p,
      ∑ s : Fin (p - 1), (cyclotomicPrimeDFT ℚ p (s, i) j : L) * ζ ^ s.val =
        rootDFTMatrix L p ζ i j := by
    intro i j
    rw [rootDFTMatrix_apply, pow_eq_pow_mod hζp (i.val * j.val)]
    set e := (i.val * j.val) % p with he_def
    have he_lt : e < p := Nat.mod_lt _ hp.pos
    by_cases hep : e = p - 1
    · have hterm : ∀ s : Fin (p - 1),
          (cyclotomicPrimeDFT ℚ p (s, i) j : L) * ζ ^ s.val = -(ζ ^ s.val) := fun s => by
        simp only [cyclotomicPrimeDFT, Matrix.of_apply, ← he_def, hep, ↓reduceIte, Rat.cast_neg,
          Rat.cast_one, neg_one_mul]
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib, Fin.sum_univ_eq_sum_range (fun s => ζ ^ s) (p - 1)]
      have hsplit_gen : ∀ m : ℕ, 1 ≤ m → ∑ s ∈ Finset.range m, ζ ^ s =
          (∑ s ∈ Finset.range (m - 1), ζ ^ s) + ζ ^ (m - 1) := fun m hm => by
        rcases m with _ | m'
        · omega
        · simp only [Nat.add_sub_cancel, Finset.sum_range_succ]
      have hsplit := hsplit_gen p hp.pos
      rw [hgeom0] at hsplit
      rw [hep]
      linear_combination hsplit
    · have he_lt1 : e < p - 1 := by omega
      let s0 : Fin (p - 1) := ⟨e, he_lt1⟩
      rw [Finset.sum_eq_single s0]
      · simp only [cyclotomicPrimeDFT, Matrix.of_apply, s0, ← he_def, hep, ↓reduceIte,
          Rat.cast_one, one_mul]
      · intro s _ hs0
        have hes : e ≠ s.val := fun h => hs0 (Fin.ext h.symm)
        simp only [cyclotomicPrimeDFT, Matrix.of_apply, ← he_def, hep, hes, ↓reduceIte,
          Rat.cast_zero, zero_mul]
      · intro hs0; exact absurd (Finset.mem_univ s0) hs0
  have hrect_lb : ∀ B : Matrix (Fin (p - 1) × Fin p) (Fin p) ℚ, B.rank ≤ r →
      s₀ ≤ diffCount (cyclotomicPrimeDFT ℚ p) B := by
    intro B hBrank
    obtain ⟨C, M, hCM⟩ := B.exists_eq_mul_rank
    let C' : Matrix (Fin p) (Fin B.rank) L :=
      Matrix.of fun i t => ∑ s : Fin (p - 1), (C (s, i) t : L) * ζ ^ s.val
    let M' : Matrix (Fin B.rank) (Fin p) L := M.map (Rat.castHom L)
    let B' : Matrix (Fin p) (Fin p) L := C' * M'
    have hB'_rank : B'.rank ≤ r :=
      ((Matrix.rank_mul_le_left C' M').trans
        ((Matrix.rank_le_card_width C').trans_eq (Fintype.card_fin B.rank))).trans hBrank
    have hB'_apply : ∀ i j : Fin p, B' i j = ∑ s : Fin (p - 1), (B (s, i) j : L) * ζ ^ s.val :=
      fun i j => by
        dsimp only [B', C', M']
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply, Matrix.map_apply, Rat.coe_castHom, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hbij : B (s, i) j = ∑ t : Fin B.rank, C (s, i) t * M t j := by
          conv_lhs => rw [hCM]
          rw [Matrix.mul_apply]
        rw [hbij, Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Rat.cast_mul, mul_right_comm]
    have hs₀_le_B' : s₀ ≤ diffCount (rootDFTMatrix L p ζ) B' := rigidity_le hB'_rank
    rw [diffCount_eq_card_filter] at hs₀_le_B' ⊢
    have hdirty_fiber :
        (Finset.univ.filter fun ij : Fin p × Fin p =>
          rootDFTMatrix L p ζ ij.fst ij.snd ≠ B' ij.fst ij.snd).card ≤
        ∑ ij : Fin p × Fin p,
          (Finset.univ.filter fun s : Fin (p - 1) =>
            cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd ≠ B (s, ij.fst) ij.snd).card := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun ij _ => ?_
      by_cases heq : rootDFTMatrix L p ζ ij.fst ij.snd = B' ij.fst ij.snd
      · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, Nat.zero_le]
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
        refine Finset.card_pos.mpr ?_
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        refine heq ?_
        rw [← hexpand ij.fst ij.snd, hB'_apply ij.fst ij.snd]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hclean : cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd = B (s, ij.fst) ij.snd := by
          by_contra hds
          have hmem : s ∈ Finset.univ.filter (fun s' : Fin (p - 1) =>
              cyclotomicPrimeDFT ℚ p (s', ij.fst) ij.snd ≠ B (s', ij.fst) ij.snd) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty s hmem
        rw [hclean]
    have hsum_eq :
        (∑ ij : Fin p × Fin p,
          (Finset.univ.filter fun s : Fin (p - 1) =>
            cyclotomicPrimeDFT ℚ p (s, ij.fst) ij.snd ≠ B (s, ij.fst) ij.snd).card) =
        (Finset.univ.filter fun sij : (Fin (p - 1) × Fin p) × Fin p =>
          cyclotomicPrimeDFT ℚ p sij.fst sij.snd ≠ B sij.fst sij.snd).card := by
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
      symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    exact hs₀_le_B'.trans (hdirty_fiber.trans_eq hsum_eq)
  refine ⟨s₀, hs₀_le, le_rigidity_iff.mpr fun Bsq hBsq => ?_, hs₀_sss⟩
  let e_sp : Fin (p - 1) × Fin p ≃ Fin ((p - 1) * p) :=
    { toFun := fun si => ⟨si.fst.val * p + si.snd.val, by
        have hs := si.fst.isLt
        have hi := si.snd.isLt
        have h1 : si.fst.val * p + si.snd.val < (si.fst.val + 1) * p := by ring_nf; omega
        have h2 : (si.fst.val + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
        omega⟩
      invFun := fun x =>
        (⟨x.val / p, Nat.div_lt_of_lt_mul (by have hx := x.isLt; ring_nf at hx ⊢; exact hx)⟩,
         ⟨x.val % p, Nat.mod_lt _ hp.pos⟩)
      left_inv := fun si => by
        have hi := si.snd.isLt
        ext
        · dsimp only
          rw [mul_comm si.fst.val p, Nat.mul_add_div hp.pos,
            Nat.div_eq_zero_iff.mpr (Or.inr hi), add_zero]
        · dsimp only
          rw [mul_comm si.fst.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      right_inv := fun x => Fin.ext (by
        dsimp only; rw [mul_comm _ p]; exact Nat.div_add_mod x.val p) }
  have hsub_block : ∀ t : Fin (p - 1),
      (cyclotomicPrimeDFTSquare ℚ p).submatrix e_sp (fun j : Fin p => e_sp (t, j)) =
        cyclotomicPrimeDFT ℚ p := fun t => by
    ext si j
    simp only [Matrix.submatrix_apply, cyclotomicPrimeDFTSquare, cyclotomicPrimeDFT,
      Matrix.of_apply, e_sp, Equiv.coe_fn_mk]
    have hmod_r : (si.fst.val * p + si.snd.val) % p = si.snd.val := by
      rw [mul_comm si.fst.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt si.snd.isLt]
    have hdiv_r : (si.fst.val * p + si.snd.val) / p = si.fst.val := by
      rw [mul_comm si.fst.val p, Nat.mul_add_div hp.pos,
        Nat.div_eq_zero_iff.mpr (Or.inr si.snd.isLt), add_zero]
    have hmod_c : (t.val * p + j.val) % p = j.val := by
      rw [mul_comm t.val p, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hmod_r, hdiv_r, hmod_c]
  have hblock_lb : ∀ t : Fin (p - 1),
      s₀ ≤ diffCount (cyclotomicPrimeDFT ℚ p)
        (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) := fun t =>
    hrect_lb _ ((Matrix.rank_submatrix_le Bsq _ _).trans hBsq)
  rw [diffCount_eq_card_filter]
  have hsum_blocks :
      (Finset.univ.filter fun rc : Fin ((p - 1) * p) × Fin ((p - 1) * p) =>
        cyclotomicPrimeDFTSquare ℚ p rc.fst rc.snd ≠ Bsq rc.fst rc.snd).card =
      ∑ t : Fin (p - 1), diffCount (cyclotomicPrimeDFT ℚ p)
        (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) := by
    simp_rw [diffCount_eq_card_filter, Finset.card_filter]
    let e_all : (Fin (p - 1) × ((Fin (p - 1) × Fin p) × Fin p)) ≃
        (Fin ((p - 1) * p) × Fin ((p - 1) * p)) :=
      { toFun := fun x => (e_sp x.snd.fst, e_sp (x.fst, x.snd.snd))
        invFun := fun rc => ((e_sp.symm rc.snd).fst, (e_sp.symm rc.fst, (e_sp.symm rc.snd).snd))
        left_inv := fun x => by simp only [Equiv.symm_apply_apply]
        right_inv := fun rc => by simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
    rw [← Equiv.sum_comp e_all, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun sij _ => ?_
    have hcell := congr_fun₂ (hsub_block t) sij.fst sij.snd
    simp only [e_all, Equiv.coe_fn_mk, Matrix.submatrix_apply] at hcell ⊢
    exact ite_congr
      (propext ⟨fun h1 heq => h1 (hcell.trans heq), fun h2 heq => h2 (hcell.symm.trans heq)⟩)
      (fun _ => rfl) (fun _ => rfl)
  rw [hsum_blocks]
  calc (p - 1) * s₀ = ∑ _ : Fin (p - 1), s₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ t : Fin (p - 1), diffCount (cyclotomicPrimeDFT ℚ p)
          (Bsq.submatrix e_sp (fun j : Fin p => e_sp (t, j))) :=
        Finset.sum_le_sum fun t _ => hblock_lb t

/-! ### 3. Tao (2005) bijective prime uncertainty & Meshulam (2006) exact abelian uncertainty -/

/-- Discrete Fourier transform on `ZMod n` associated with `ζ : R`. -/
@[expose] def zmodDFT {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (ζ : R)
    (f : ZMod n → R) (j : ZMod n) : R :=
  ∑ i : ZMod n, f i * ζ ^ (i.val * j.val)

/-- Discrete Fourier transform on a finite abelian product `∀ t : Fin r, ZMod (ns t)`. -/
@[expose] def abelianDFT {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {R : Type*} [CommRing R]
    (ζ : Fin r → R) (f : (∀ t : Fin r, ZMod (ns t)) → R)
    (ξ : ∀ t : Fin r, ZMod (ns t)) : R :=
  ∑ x : (∀ t : Fin r, ZMod (ns t)), f x * ∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)

/-- **Tao's uncertainty principle for cyclic groups of prime order** (Tao, 2005; exact locator not
verified offline): for every prime `p`, `[Field K] [CharZero K]`, `IsPrimitiveRoot ζ p`, and
nonzero `f : ZMod p → K`, `p + 1 ≤ |supp(f)| + |supp(zmodDFT ζ f)|`. -/
theorem tao_prime_uncertainty {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {f : ZMod p → K} (hf : f ≠ 0) :
    p + 1 ≤ {i : ZMod p | f i ≠ 0}.ncard + {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard := by
  classical
  have hp : p.Prime := Fact.out
  let A : Finset (ZMod p) := Finset.univ.filter fun i => f i ≠ 0
  let B : Finset (ZMod p) := Finset.univ.filter fun j => zmodDFT ζ f j ≠ 0
  have hncard_A : {i : ZMod p | f i ≠ 0}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
  have hncard_B : {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard = B.card := by
    rw [← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hncard_A, hncard_B]
  by_contra hlt
  have hsum_le : A.card + B.card ≤ p := by omega
  let Z : Finset (ZMod p) := Bᶜ
  have hBZ : B.card + Z.card = p := by
    dsimp only [Z]
    rw [Finset.card_compl, ZMod.card]
    have hle : B.card ≤ p := (Finset.card_le_univ B).trans_eq (ZMod.card p)
    omega
  have hAZ : A.card ≤ Z.card := by omega
  let e : Fin p ≃ ZMod p := finEquivZMod p
  let cols : Finset (Fin p) := A.image e.symm
  let rows : Finset (Fin p) := Z.image e.symm
  have hcard_cr : cols.card ≤ rows.card := by
    dsimp only [cols, rows]
    rw [Finset.card_image_of_injective _ e.symm.injective,
      Finset.card_image_of_injective _ e.symm.injective]
    exact hAZ
  let v : Fin p → K := fun j => f (e j)
  have hv_supp : ∀ j ∉ cols, v j = 0 := fun j hj => by
    by_contra hne
    exact hj (Finset.mem_image.mpr ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      e.symm_apply_apply j⟩)
  have hAv_zero : ∀ i ∈ rows, (rootDFTMatrix K p ζ *ᵥ v) i = 0 := by
    intro i hi
    obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hi
    have hzB : z ∉ B := Finset.mem_compl.mp hzZ
    have hdft0 : zmodDFT ζ f z = 0 := by
      by_contra hne
      exact hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
    rw [← hdft0, Matrix.mulVec, dotProduct]
    dsimp only [zmodDFT, v, e]
    rw [← Equiv.sum_comp (finEquivZMod p)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [finEquivZMod, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [rootDFTMatrix_apply, ZMod.val_natCast_of_lt j.isLt, mul_comm z.val j.val, mul_comm (f _)]
  have hv0 : v = 0 :=
    (isTotallyRegular_rootDFTMatrix_of_prime hp hζ).eq_zero_of_mulVec_eq_zero hcard_cr
      hv_supp hAv_zero
  refine hf (funext fun x => ?_)
  have hx := congrFun hv0 (e.symm x)
  dsimp only [v] at hx
  rwa [e.apply_symm_apply] at hx

/-- **Tao's converse bijective attainment and scalar uniqueness** (Tao, 2005; exact locator not
verified offline): for every pair of nonempty `A, B : Finset (ZMod p)` with
`A.card + B.card = p + 1`, there exists `f : ZMod p → K` with exact `supp(f) = A` and exact
`supp(zmodDFT ζ f) = B`, unique up to `K`-scalar multiplication. -/
theorem tao_exists_exact_support_and_unique {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hcard : A.card + B.card = p + 1) :
    ∃ f : ZMod p → K,
      (∀ i : ZMod p, f i ≠ 0 ↔ i ∈ A) ∧
      (∀ j : ZMod p, zmodDFT ζ f j ≠ 0 ↔ j ∈ B) ∧
      ∀ g : ZMod p → K, (∀ i ∉ A, g i = 0) → (∀ j ∉ B, zmodDFT ζ g j = 0) →
        ∃ c : K, g = c • f := by
  classical
  let k := A.card
  have hk1 : 1 ≤ k := Finset.Nonempty.card_pos hA
  have hB1 : 1 ≤ B.card := Finset.Nonempty.card_pos hB
  let Z : Finset (ZMod p) := Bᶜ
  have hZ_card : Z.card = k - 1 := by
    dsimp only [Z]
    rw [Finset.card_compl, ZMod.card]
    have hBle : B.card ≤ p := (Finset.card_le_univ B).trans_eq (ZMod.card p)
    omega
  let eA : Fin k ≃ {i : ZMod p // i ∈ A} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
  let eZ : Fin (k - 1) ≃ {j : ZMod p // j ∈ Z} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hZ_card])
  let M_sq : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun r c =>
      if hr : r.val < k - 1 then
        ζ ^ ((eA c).val.val * (eZ ⟨r.val, hr⟩).val.val)
      else 0
  have hM_det0 : M_sq.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    let last_r : Fin k := ⟨k - 1, by omega⟩
    have hprod0 : (∏ c : Fin k, M_sq (σ c) c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm last_r)) (by
        simp only [Equiv.apply_symm_apply, M_sq, Matrix.of_apply, last_r, lt_self_iff_false,
          ↓reduceDIte])
    rw [hprod0, smul_zero]
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM_det0
  let f : ZMod p → K := fun i => if hi : i ∈ A then v₀ (eA.symm ⟨i, hi⟩) else 0
  have hf_ne0 : f ≠ 0 := by
    intro hf0
    refine hv₀_ne (funext fun c => ?_)
    have hc := congrFun hf0 (eA c).val
    dsimp only [f] at hc
    simp only [(eA c).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
      Pi.zero_apply] at hc
    exact hc
  have hf_out_A : ∀ i ∉ A, f i = 0 := fun i hi => by simp only [f, hi, ↓reduceDIte]
  have hf_dft_Z : ∀ j ∈ Z, zmodDFT ζ f j = 0 := by
    intro j hj
    let r0 : Fin (k - 1) := eZ.symm ⟨j, hj⟩
    have hr0_lt : r0.val < k - 1 := r0.isLt
    have hrow := congrFun hv₀_ker ⟨r0.val, by omega⟩
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
    simp only [M_sq, Matrix.of_apply, hr0_lt, ↓reduceDIte] at hrow
    have heZ_r0 : (eZ r0).val = j := by
      dsimp only [r0]; rw [Equiv.apply_symm_apply]
    simp only [Fin.eta, heZ_r0] at hrow
    dsimp only [zmodDFT]
    rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by rw [hf_out_A i hi, zero_mul]]
    have himgA : A = Finset.univ.image (fun c : Fin k => (eA c).val) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi => ⟨eA.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply]⟩,
        fun ⟨c, hc⟩ => hc ▸ (eA c).property⟩
    rw [himgA, Finset.sum_image (fun c₁ _ c₂ _ h => eA.injective (Subtype.ext h))]
    have hterm_eq : ∀ c : Fin k,
        f (eA c).val * ζ ^ ((eA c).val.val * j.val) =
          ζ ^ ((eA c).val.val * j.val) * v₀ c := fun c => by
      dsimp only [f]
      simp only [(eA c).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      ring
    simp_rw [hterm_eq]
    exact hrow
  have hsupp_f_sub : {i : ZMod p | f i ≠ 0} ⊆ (A : Set (ZMod p)) := fun i hi => by
    by_contra hni
    exact hi (hf_out_A i hni)
  have hsupp_dft_sub : {j : ZMod p | zmodDFT ζ f j ≠ 0} ⊆ (B : Set (ZMod p)) := fun j hj => by
    by_contra hnj
    exact hj (hf_dft_Z j (Finset.mem_compl.mpr hnj))
  have hncard_f_le : {i : ZMod p | f i ≠ 0}.ncard ≤ A.card :=
    (Set.ncard_le_ncard hsupp_f_sub A.finite_toSet).trans_eq (Set.ncard_coe_finset A)
  have hncard_dft_le : {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard ≤ B.card :=
    (Set.ncard_le_ncard hsupp_dft_sub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
  have htao := tao_prime_uncertainty hζ hf_ne0
  have hncard_f_eq : {i : ZMod p | f i ≠ 0}.ncard = A.card := by omega
  have hncard_dft_eq : {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard = B.card := by omega
  have hsupp_f_eq : {i : ZMod p | f i ≠ 0} = (A : Set (ZMod p)) :=
    Set.eq_of_subset_of_ncard_le hsupp_f_sub
      ((Set.ncard_coe_finset A).trans hncard_f_eq.symm).le A.finite_toSet
  have hsupp_dft_eq : {j : ZMod p | zmodDFT ζ f j ≠ 0} = (B : Set (ZMod p)) :=
    Set.eq_of_subset_of_ncard_le hsupp_dft_sub
      ((Set.ncard_coe_finset B).trans hncard_dft_eq.symm).le B.finite_toSet
  have hf_iff : ∀ i : ZMod p, f i ≠ 0 ↔ i ∈ A := fun i => by
    have hm := Set.ext_iff.mp hsupp_f_eq i
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe] using hm
  have hdft_iff : ∀ j : ZMod p, zmodDFT ζ f j ≠ 0 ↔ j ∈ B := fun j => by
    have hm := Set.ext_iff.mp hsupp_dft_eq j
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe] using hm
  refine ⟨f, hf_iff, hdft_iff, fun g hgA hgB => ?_⟩
  obtain ⟨a₀, ha₀⟩ := hA
  have hfa₀ : f a₀ ≠ 0 := (hf_iff a₀).mpr ha₀
  let c : K := g a₀ * (f a₀)⁻¹
  refine ⟨c, ?_⟩
  let d : ZMod p → K := g - c • f
  suffices hd0 : d = 0 by
    funext i
    have hi := congrFun hd0 i
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  by_contra hd_ne
  have hda₀ : d a₀ = 0 := by
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [mul_assoc, inv_mul_cancel₀ hfa₀, mul_one, sub_self]
  have hd_sub : {i : ZMod p | d i ≠ 0} ⊆ ((A.erase a₀ : Finset (ZMod p)) : Set (ZMod p)) := by
    intro i hi
    rw [Set.mem_ofPred_eq] at hi
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun hia => hi (hia ▸ hda₀), ?_⟩
    by_contra hni
    apply hi
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgA i hni, hf_out_A i hni,
      mul_zero, sub_self]
  have hdft_d : ∀ j : ZMod p, zmodDFT ζ d j = zmodDFT ζ g j - c * zmodDFT ζ f j := fun j => by
    dsimp only [zmodDFT, d]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd_dft_sub : {j : ZMod p | zmodDFT ζ d j ≠ 0} ⊆ (B : Set (ZMod p)) := by
    intro j hj
    rw [Set.mem_ofPred_eq, hdft_d j] at hj
    rw [Finset.mem_coe]
    by_contra hnj
    apply hj
    have hfj0 : zmodDFT ζ f j = 0 := by
      by_contra hne; exact hnj ((hdft_iff j).mp hne)
    rw [hgB j hnj, hfj0, mul_zero, sub_self]
  have hd_card1 : {i : ZMod p | d i ≠ 0}.ncard ≤ k - 1 := by
    calc {i : ZMod p | d i ≠ 0}.ncard
        ≤ ((A.erase a₀ : Finset (ZMod p)) : Set (ZMod p)).ncard :=
          Set.ncard_le_ncard hd_sub (A.erase a₀).finite_toSet
      _ = (A.erase a₀).card := Set.ncard_coe_finset _
      _ = k - 1 := Finset.card_erase_of_mem ha₀
  have hd_card2 : {j : ZMod p | zmodDFT ζ d j ≠ 0}.ncard ≤ B.card :=
    (Set.ncard_le_ncard hd_dft_sub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
  have htao_d := tao_prime_uncertainty hζ hd_ne
  omega

/-- Explicit positive-characteristic failure of Chebotarev's theorem and Tao's `p + 1` uncertainty
bound at `p = 7` in characteristic `2` (over `𝔽_8`), achieving `|supp(f)| = 3` and
`|supp(zmodDFT ζ f)| = 4` (`3 + 4 = 7 < 8`). -/
theorem exists_charTwo_rootDFTMatrix_seven_counterexample :
    ∃ (K : Type) (hF : Field K) (hfin : Fintype K),
      letI := hF; letI := hfin;
      CharP K 2 ∧ Fintype.card K = 8 ∧
      ∃ (ζ : K) (f : ZMod 7 → K),
        IsPrimitiveRoot ζ 7 ∧ ¬ (rootDFTMatrix K 7 ζ).IsTotallyRegular ∧ f ≠ 0 ∧
        {i : ZMod 7 | f i ≠ 0}.ncard = 3 ∧
        {j : ZMod 7 | zmodDFT ζ f j ≠ 0}.ncard = 4 := by
  have h13_eq : ((1 : ZMod 2) + if (1 : ℕ) = 3 then 1 else 0) = 1 := by decide
  have hc_z2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c => by
    have hlt := c.val_lt
    rcases (by omega : c.val = 0 ∨ c.val = 1) with h0 | h1
    · exact Or.inl (ZMod.val_injective 2 h0)
    · exact Or.inr (ZMod.val_injective 2 h1)
  have hev0_z2 : (0 : ZMod 2) ^ 3 + 0 + 1 ≠ 0 := by decide
  have hev1_z2 : (1 : ZMod 2) ^ 3 + 1 + 1 ≠ 0 := by decide
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  let S : Finset (ZMod 7) := {1, 2, 4}
  let T : Finset (ZMod 7) := {0, 3, 5, 6}
  have hS_card : S.card = 3 := by decide
  have hT_card : T.card = 4 := by decide
  have ht0_mem : (0 : ZMod 7) ∈ T := by decide
  have ht1_nmem : (1 : ZMod 7) ∉ T := by decide
  have ht2_nmem : (2 : ZMod 7) ∉ T := by decide
  have ht3_mem : (3 : ZMod 7) ∈ T := by decide
  have ht4_nmem : (4 : ZMod 7) ∉ T := by decide
  have ht5_mem : (5 : ZMod 7) ∈ T := by decide
  have ht6_mem : (6 : ZMod 7) ∈ T := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  have hP_coeff3 : P.coeff 3 = 1 := by
    dsimp only [P]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one, ↓reduceIte, OfNat.ofNat_ne_zero, add_zero]
    exact h13_eq
  have hP_deg : P.natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff3]; exact one_ne_zero))
    dsimp only [P]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    have hn3 : n ≠ 3 := by omega
    have hn1 : 1 ≠ n := by omega
    have hn0 : n ≠ 0 := by omega
    simp only [hn3, hn1, hn0, ↓reduceIte, add_zero]
  have hP_monic : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff3]
  have hP_eval : ∀ c : ZMod 2, P.eval c ≠ 0 := by
    intro c
    rcases hc_z2 c with rfl | rfl <;>
      simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
    · exact hev0_z2
    · exact hev1_z2
  have hP_irr : Irreducible P := by
    refine irreducible_of_monic_no_nontrivial_factor hP_monic (by omega)
      fun A B hAB _ hAdeg hBdeg hsum => ?_
    rw [hP_deg] at hsum
    have h1deg : A.natDegree = 1 ∨ B.natDegree = 1 := by omega
    have hroot_of_deg1 : ∀ Q : Polynomial (ZMod 2), Q.natDegree = 1 →
        ∃ c : ZMod 2, Q.eval c = 0 := fun Q hQ1 => by
      let q1 := Q.coeff 1
      let q0 := Q.coeff 0
      have hQ_eq : Q = Polynomial.C q1 * Polynomial.X + Polynomial.C q0 := by
        ext n
        rcases n with _ | _ | n'
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            one_ne_zero, ↓reduceIte, mul_zero, zero_add, Polynomial.coeff_C_zero, q0]
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            ↓reduceIte, mul_one, Polynomial.coeff_C_succ, add_zero, q1]
        · have hgt : Q.natDegree < n' + 2 := by omega
          have hne1 : ¬ (1 = n' + 2) := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            hne1, ↓reduceIte, mul_zero, zero_add, Polynomial.coeff_C_succ]
      have hlc : q1 ≠ 0 := by
        have h0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h => by
          rw [h, Polynomial.natDegree_zero] at hQ1; omega
        rwa [Polynomial.leadingCoeff, hQ1] at h0
      refine ⟨-q1⁻¹ * q0, ?_⟩
      rw [hQ_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hlc, neg_one_mul, neg_add_cancel]
    rcases h1deg with hA1 | hB1
    · obtain ⟨c, hc⟩ := hroot_of_deg1 A hA1
      exact hP_eval c (by rw [hAB, Polynomial.eval_mul, hc, zero_mul])
    · obtain ⟨c, hc⟩ := hroot_of_deg1 B hB1
      exact hP_eval c (by rw [hAB, Polynomial.eval_mul, hc, mul_zero])
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  let L : Type := AdjoinRoot P
  let hF : Field L := inferInstance
  let eL : L ≃ (Fin P.natDegree → ZMod 2) :=
    (AdjoinRoot.powerBasisAux' hP_monic).equivFun.toEquiv
  let hfin : Fintype L := Fintype.ofEquiv (Fin P.natDegree → ZMod 2) eL.symm
  have h2L : (2 : L) = 0 := by
    have hm := map_natCast (AdjoinRoot.of P) 2
    rw [h2z, map_zero] at hm
    exact hm.symm
  have hrchar : ringChar L = 2 := ringChar_eq_of_natCast_eq_zero_prime Nat.prime_two h2L
  have hcharL : CharP L 2 := hrchar ▸ ringChar.charP L
  have hcardL : @Fintype.card L hfin = 8 := by
    rw [Fintype.ofEquiv_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hP_deg]
    rfl
  let ζ : L := AdjoinRoot.root P
  have hroot : ζ ^ 3 + ζ + 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root P
    dsimp only [P, ζ] at hr ⊢
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using hr
  have h2mul : ∀ x : L, x + x = 0 := fun x => by
    calc x + x = (2 : L) * x := (two_mul x).symm
      _ = 0 := by rw [h2L, zero_mul]
  have hζ3 : ζ ^ 3 = ζ + 1 := by
    calc ζ ^ 3 = (ζ ^ 3 + ζ + 1) + (ζ + 1) := by
          have h := h2mul (ζ + 1)
          linear_combination -h
      _ = ζ + 1 := by rw [hroot, zero_add]
  have hζ7 : ζ ^ 7 = 1 := by
    calc ζ ^ 7 = ζ * (ζ ^ 3) * (ζ ^ 3) := by ring
      _ = ζ * (ζ + 1) * (ζ + 1) := by rw [hζ3]
      _ = ζ ^ 3 + (ζ ^ 2 + ζ ^ 2) + ζ := by ring
      _ = (ζ + 1) + 0 + ζ := by rw [hζ3, h2mul (ζ ^ 2)]
      _ = (ζ + ζ) + 1 := by ring
      _ = 1 := by rw [h2mul ζ, zero_add]
  have hζ_ne1 : ζ ≠ 1 := fun h1 => by
    rw [h1, one_pow] at hζ3
    have h01 : (1 : L) = 0 := by rw [hζ3, h2mul 1]
    exact one_ne_zero h01
  have hζ_prim : IsPrimitiveRoot ζ 7 :=
    isPrimitiveRoot_of_prime_pow_eq_one Nat.prime_seven hζ7 hζ_ne1
  have hnot_reg : ¬ (rootDFTMatrix L 7 ζ).IsTotallyRegular := fun hreg =>
    (isTotallyRegular_rootDFTMatrix_seven_iff hζ_prim).mp hreg hrchar
  let f : ZMod 7 → L := fun i => if i ∈ S then 1 else 0
  have hf_ne0 : f ≠ 0 := fun h0 => by
    have h1 := congrFun h0 1
    have hm : (1 : ZMod 7) ∈ S := by decide
    simp only [f, hm, ↓reduceIte, Pi.zero_apply, one_ne_zero] at h1
  have hsupp_f : {i : ZMod 7 | f i ≠ 0} = (S : Set (ZMod 7)) := by
    ext i
    simp only [Set.mem_ofPred_eq, f, Finset.mem_coe]
    by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
      not_true_eq_false]
  have hncard_f : {i : ZMod 7 | f i ≠ 0}.ncard = 3 := by
    rw [hsupp_f, Set.ncard_coe_finset, hS_card]
  have hη0 : ζ + ζ ^ 2 + ζ ^ 4 = 0 := by
    have hζ4 : ζ ^ 4 = ζ ^ 2 + ζ := by
      calc ζ ^ 4 = ζ * ζ ^ 3 := by ring
        _ = ζ * (ζ + 1) := by rw [hζ3]
        _ = ζ ^ 2 + ζ := by ring
    rw [hζ4]
    calc ζ + ζ ^ 2 + (ζ ^ 2 + ζ) = (ζ + ζ) + (ζ ^ 2 + ζ ^ 2) := by ring
      _ = 0 := by rw [h2mul ζ, h2mul (ζ ^ 2), add_zero]
  have hη'1 : ζ ^ 3 + ζ ^ 5 + ζ ^ 6 = 1 := by
    have hζ5 : ζ ^ 5 = ζ ^ 2 + ζ + 1 := by
      calc ζ ^ 5 = ζ ^ 2 * ζ ^ 3 := by ring
        _ = ζ ^ 2 * (ζ + 1) := by rw [hζ3]
        _ = ζ ^ 3 + ζ ^ 2 := by ring
        _ = ζ ^ 2 + ζ + 1 := by rw [hζ3]; ring
    have hζ6 : ζ ^ 6 = ζ ^ 2 + 1 := by
      calc ζ ^ 6 = ζ ^ 3 * ζ ^ 3 := by ring
        _ = (ζ + 1) * (ζ + 1) := by rw [hζ3]
        _ = ζ ^ 2 + (ζ + ζ) + 1 := by ring
        _ = ζ ^ 2 + 1 := by rw [h2mul ζ, add_zero]
    rw [hζ3, hζ5, hζ6]
    calc (ζ + 1) + (ζ ^ 2 + ζ + 1) + (ζ ^ 2 + 1) =
          (ζ + ζ) + (ζ ^ 2 + ζ ^ 2) + (1 + 1) + 1 := by ring
      _ = 1 := by rw [h2mul ζ, h2mul (ζ ^ 2), h2mul 1]; ring
  have hdft_eval : ∀ j : ZMod 7, zmodDFT ζ f j = if j ∈ T then 1 else 0 := by
    intro j
    have hsum : zmodDFT ζ f j =
        ζ ^ (1 * j.val) + ζ ^ (2 * j.val) + ζ ^ (4 * j.val) := by
      dsimp only [zmodDFT]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        simp only [f, hi, ↓reduceIte, zero_mul]]
      have hS_eq : S = ({1, 2, 4} : Finset (ZMod 7)) := rfl
      rw [hS_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have hm1 : (1 : ZMod 7) ∈ S := by decide
      have hm2 : (2 : ZMod 7) ∈ S := by decide
      have hm4 : (4 : ZMod 7) ∈ S := by decide
      simp only [f, hm1, hm2, hm4, ↓reduceIte, one_mul,
        show (1 : ZMod 7).val = 1 from rfl, show (2 : ZMod 7).val = 2 from rfl,
        show (4 : ZMod 7).val = 4 from rfl]
      ring
    rw [hsum]
    rcases zmod7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [ht0_mem, ↓reduceIte, ZMod.val_zero, mul_zero, pow_zero]
      calc (1 : L) + 1 + 1 = (1 + 1) + 1 := by ring
        _ = 1 := by rw [h2mul 1, zero_add]
    · simp only [ht1_nmem, ↓reduceIte, show (1 : ZMod 7).val = 1 from rfl, mul_one, pow_one]
      exact hη0
    · simp only [ht2_nmem, ↓reduceIte, show (2 : ZMod 7).val = 2 from rfl]
      linear_combination hη0 + ζ * hζ7
    · simp only [ht3_mem, ↓reduceIte, show (3 : ZMod 7).val = 3 from rfl]
      linear_combination hη'1 + ζ ^ 5 * hζ7
    · simp only [ht4_nmem, ↓reduceIte, show (4 : ZMod 7).val = 4 from rfl]
      linear_combination hη0 + (ζ + ζ ^ 2 + ζ ^ 9) * hζ7
    · simp only [ht5_mem, ↓reduceIte, show (5 : ZMod 7).val = 5 from rfl]
      linear_combination hη'1 + (ζ ^ 3 + ζ ^ 6 + ζ ^ 13) * hζ7
    · simp only [ht6_mem, ↓reduceIte, show (6 : ZMod 7).val = 6 from rfl]
      linear_combination hη'1 + (ζ ^ 3 + ζ ^ 5 + ζ ^ 10 + ζ ^ 17) * hζ7
  have hsupp_dft : {j : ZMod 7 | zmodDFT ζ f j ≠ 0} = (T : Set (ZMod 7)) := by
    ext j
    simp only [Set.mem_ofPred_eq, hdft_eval j, Finset.mem_coe]
    by_cases hj : j ∈ T <;> simp only [hj, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
      not_true_eq_false]
  have hncard_dft : {j : ZMod 7 | zmodDFT ζ f j ≠ 0}.ncard = 4 := by
    rw [hsupp_dft, Set.ncard_coe_finset, hT_card]
  exact ⟨L, hF, hfin, hcharL, hcardL, ζ, f, hζ_prim, hnot_reg, hf_ne0, hncard_f, hncard_dft⟩

/-- **Meshulam's finite-abelian-group uncertainty bound** (Meshulam, 2006; exact locator not
verified offline):
`min { (n / d₂) * (d₂ / d₁ + 1 - k / d₁) | 1 ≤ d₁ ≤ k ≤ d₂ ≤ n, d₁ ∣ d₂, d₂ ∣ n }`. -/
@[expose] def meshulamBound (n k : ℕ) : ℕ :=
  if n = 0 ∨ k = 0 then 0
  else if n ≤ k then 1
  else
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun d =>
      1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n).fold
        min n fun d => (n / d.snd) * (d.snd / d.fst + 1 - k / d.fst)

private def meshulamSet (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun d =>
    1 ≤ d.fst ∧ d.fst ≤ k ∧ k ≤ d.snd ∧ d.fst ∣ d.snd ∧ d.snd ∣ n

private def meshulamVal (n k : ℕ) (d : ℕ × ℕ) : ℕ :=
  (n / d.snd) * (d.snd / d.fst + 1 - k / d.fst)

private theorem fold_min_le_of_mem {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℕ) {x : α}
    (hx : x ∈ s) : s.fold min b f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hxs)

private theorem le_fold_min_iff {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℕ) (m : ℕ) :
    m ≤ s.fold min b f ↔ m ≤ b ∧ ∀ x ∈ s, m ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true]
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, le_min_iff, ih]
    exact ⟨fun ⟨hma, hmb, hall⟩ => ⟨hmb, fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ hma) (hall x)⟩,
      fun ⟨hmb, hall⟩ => ⟨hall a (Finset.mem_insert_self a s), hmb,
        fun x hx => hall x (Finset.mem_insert_of_mem hx)⟩⟩

private theorem fold_min_eq_init_or_exists_mem {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℕ) :
    s.fold min b f = b ∨ ∃ x ∈ s, s.fold min b f = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.fold_empty
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases le_total (f a) (s.fold min b f) with hle | hge
    · exact Or.inr ⟨a, Finset.mem_insert_self a s, min_eq_left hle⟩
    · rw [min_eq_right hge]
      rcases ih with hb | ⟨x, hxs, hfx⟩
      · exact Or.inl hb
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hxs, hfx⟩

private theorem meshulamBound_eq_fold {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    meshulamBound n k = (meshulamSet n k).fold min n (meshulamVal n k) := by
  have h0 : ¬ (n = 0 ∨ k = 0) := by omega
  have hle : ¬ (n ≤ k) := by omega
  simp only [meshulamBound, h0, hle, ↓reduceIte]
  rfl

private theorem mem_meshulamSet_of_dvd {n k d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d₁)
    (hdk : d₁ ≤ k) (hkd2 : k ≤ d₂) (hd12 : d₁ ∣ d₂) (hd2n : d₂ ∣ n) :
    (d₁, d₂) ∈ meshulamSet n k := by
  have hd2_le : d₂ ≤ n := Nat.le_of_dvd hn hd2n
  have hd1_le : d₁ ≤ d₂ := hdk.trans hkd2
  simp only [meshulamSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, hd1, hdk, hkd2, hd12, hd2n⟩

private theorem one_pair_mem_meshulamSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1, n) ∈ meshulamSet n k :=
  mem_meshulamSet_of_dvd (hk1.trans hkn) le_rfl hk1 hkn (one_dvd n) (dvd_refl n)

private theorem meshulamBound_attained_in_set {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ d ∈ meshulamSet n k, meshulamBound n k = meshulamVal n k d := by
  rw [meshulamBound_eq_fold hk1 hkn]
  have hmem := one_pair_mem_meshulamSet hk1 hkn.le
  rcases fold_min_eq_init_or_exists_mem (meshulamSet n k) n (meshulamVal n k) with hinit | hex
  · refine ⟨(1, n), hmem, hinit.trans ?_⟩
    have hval_ge : n ≤ meshulamVal n k (1, n) := by
      have h := fold_min_le_of_mem (meshulamSet n k) n (meshulamVal n k) hmem
      rwa [hinit] at h
    have hval_le : meshulamVal n k (1, n) ≤ n := by
      simp only [meshulamVal, Nat.div_self (by omega : 0 < n), Nat.div_one, one_mul]
      omega
    omega
  · exact hex

private theorem le_mul_meshulamVal {n k : ℕ} {d : ℕ × ℕ} (hd : d ∈ meshulamSet n k) :
    n ≤ k * meshulamVal n k d := by
  rcases Finset.mem_filter.mp hd with ⟨_, hd1, hdk, hkd2, hd12, hd2n⟩
  let A := d.snd / d.fst
  let q := n / d.snd
  let c := k / d.fst
  have hA_eq : d.fst * A = d.snd := Nat.mul_div_cancel' hd12
  have hq_eq : d.snd * q = n := Nat.mul_div_cancel' hd2n
  have hc1 : 1 ≤ c := Nat.div_pos hdk hd1
  have hcA : c ≤ A := Nat.div_le_div_right hkd2
  have hdc_le : d.fst * c ≤ k := Nat.mul_div_le k d.fst
  have hquad : A ≤ c * (A + 1 - c) := by
    have hz : (A : ℤ) ≤ (c : ℤ) * ((A : ℤ) + 1 - (c : ℤ)) := by
      have hc1z : (1 : ℤ) ≤ c := Int.ofNat_le.mpr hc1
      have hcAz : (c : ℤ) ≤ A := Int.ofNat_le.mpr hcA
      have hid : (c : ℤ) * ((A : ℤ) + 1 - (c : ℤ)) - (A : ℤ) =
          ((c : ℤ) - 1) * ((A : ℤ) - (c : ℤ)) := by ring
      exact sub_nonneg.mp (hid ▸ mul_nonneg (sub_nonneg.mpr hc1z) (sub_nonneg.mpr hcAz))
    have hcast : (((c * (A + 1 - c) : ℕ) : ℤ)) = (c : ℤ) * ((A : ℤ) + 1 - (c : ℤ)) := by
      rw [Nat.cast_mul, Int.ofNat_sub (by omega : c ≤ A + 1), Nat.cast_add, Nat.cast_one]
    exact Int.ofNat_le.mp (hcast ▸ hz)
  dsimp only [meshulamVal]
  change n ≤ k * (q * (A + 1 - c))
  calc n = q * (d.fst * A) := by rw [hA_eq, mul_comm q, hq_eq]
    _ ≤ q * (d.fst * (c * (A + 1 - c))) :=
        Nat.mul_le_mul_left q (Nat.mul_le_mul_left d.fst hquad)
    _ = (d.fst * c) * (q * (A + 1 - c)) := by ring
    _ ≤ k * (q * (A + 1 - c)) := Nat.mul_le_mul_right _ hdc_le

private theorem le_mul_meshulamBound_aux {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n ≤ k * meshulamBound n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have h0 : ¬ (k = 0 ∨ k = 0) := by omega
    simp only [meshulamBound, h0, le_refl, ↓reduceIte, mul_one]
  · obtain ⟨d, hd_mem, hd_eq⟩ := meshulamBound_attained_in_set hk1 hlt
    rw [hd_eq]
    exact le_mul_meshulamVal hd_mem

/-- For prime `p` and `1 ≤ k ≤ p`, `meshulamBound p k = p + 1 - k`. -/
theorem meshulamBound_prime {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    meshulamBound p k = p + 1 - k := by
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · have h0 : ¬ (k = 0 ∨ k = 0) := by omega
    simp only [meshulamBound, h0, le_refl, ↓reduceIte]
    omega
  · rw [meshulamBound_eq_fold hk1 hlt]
    refine le_antisymm ?_ ?_
    · refine (fold_min_le_of_mem _ _ _ (one_pair_mem_meshulamSet hk1 hlt.le)).trans ?_
      simp only [meshulamVal, Nat.div_self hp.pos, Nat.div_one, one_mul, le_refl]
    · rw [le_fold_min_iff]
      refine ⟨by omega, fun d hd => ?_⟩
      rcases Finset.mem_filter.mp hd with ⟨_, hd1, hdk, hkd2, hd12, hd2p⟩
      rcases hp.eq_one_or_self_of_dvd d.snd hd2p with hd2_1 | hd2_p
      · have hk_eq1 : k = 1 := by omega
        have hd1_eq1 : d.fst = 1 := by omega
        simp only [meshulamVal, hd2_1, hd1_eq1, hk_eq1, Nat.div_one]
        omega
      · rcases hp.eq_one_or_self_of_dvd d.fst (hd2_p ▸ hd12) with hd1_1 | hd1_p
        · simp only [meshulamVal, hd2_p, hd1_1, Nat.div_self hp.pos, Nat.div_one, one_mul, le_refl]
        · omega

/-- When `1 ≤ d` and `d ∣ n`, `meshulamBound n d = n / d`. -/
theorem meshulamBound_dvd {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ∣ n) :
    meshulamBound n d = n / d := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [meshulamBound, true_or, ↓reduceIte, Nat.zero_div]
  · have hdn_le : d ≤ n := Nat.le_of_dvd hnpos hdn
    rcases eq_or_lt_of_le hdn_le with rfl | hlt
    · have h0 : ¬ (d = 0 ∨ d = 0) := by omega
      simp only [meshulamBound, h0, le_refl, ↓reduceIte, Nat.div_self hnpos]
    · refine le_antisymm ?_ ?_
      · rw [meshulamBound_eq_fold hd1 hlt]
        have hmem := mem_meshulamSet_of_dvd hnpos hd1 le_rfl le_rfl (dvd_refl d) hdn
        refine (fold_min_le_of_mem _ _ _ hmem).trans ?_
        simp only [meshulamVal, Nat.div_self hd1]
        omega
      · let mb := meshulamBound n d
        have hmul : n ≤ d * mb := le_mul_meshulamBound_aux hd1 hlt.le
        have hnd : d * (n / d) = n := Nat.mul_div_cancel' hdn
        rw [← hnd] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hd1

/-- Donoho–Stark product lower bound `n ≤ k * meshulamBound n k` for `1 ≤ k ≤ n`. -/
theorem le_mul_meshulamBound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n ≤ k * meshulamBound n k :=
  le_mul_meshulamBound_aux hk1 hkn

private theorem meshulam_quad {p Q A B c m : ℕ} (hA : A + c = Q + 1) (hB : B + m = p + 1)
    (hA1 : 1 ≤ A) (hBQ : p + 1 ≤ B * (Q + 1)) (hAB : A * B ≤ p + 1) :
    (p + 1 - A * B) * Q ≤ c * m := by
  have hz : (((p + 1 - A * B) * Q : ℕ) : ℤ) ≤ ((c * m : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.ofNat_sub hAB, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
    have hAz : (A : ℤ) + c = Q + 1 := by exact_mod_cast hA
    have hBz : (B : ℤ) + m = p + 1 := by exact_mod_cast hB
    have hc_z : (c : ℤ) = (Q : ℤ) + 1 - A := by linarith only [hAz]
    have hm_z : (m : ℤ) = (p : ℤ) + 1 - B := by linarith only [hBz]
    have hA1z : (0 : ℤ) ≤ (A : ℤ) - 1 := sub_nonneg.mpr (Int.ofNat_le.mpr hA1)
    have hBQz : (0 : ℤ) ≤ (B : ℤ) * ((Q : ℤ) + 1) - ((p : ℤ) + 1) :=
      sub_nonneg.mpr (by exact_mod_cast hBQ)
    have hid : (c : ℤ) * m - ((p : ℤ) + 1 - (A : ℤ) * B) * Q =
        ((A : ℤ) - 1) * ((B : ℤ) * ((Q : ℤ) + 1) - ((p : ℤ) + 1)) := by
      rw [hc_z, hm_z]; ring
    exact sub_nonneg.mp (hid ▸ mul_nonneg hA1z hBQz)
  exact Int.ofNat_le.mp hz

private theorem meshulam_win_bound {p Q A B c m e₁ d' k : ℕ}
    (hA : A + c = Q + 1) (hB : B + m = p + 1) (hA1 : 1 ≤ A)
    (hBQ : p + 1 ≤ B * (Q + 1)) (hd'_pos : 0 < d') (hd'k : d' ≤ k)
    (hdiv : e₁ * Q = d') (hcm : e₁ * (c * m) ≤ k) :
    p + 1 - k / d' ≤ A * B := by
  by_cases hpAB : p + 1 ≤ A * B
  · have hk1_div : 1 ≤ k / d' := Nat.div_pos hd'k hd'_pos
    omega
  · have hmul_le := meshulam_quad hA hB hA1 hBQ (by omega)
    have hkd' : p + 1 - A * B ≤ k / d' :=
      (Nat.le_div_iff_mul_le hd'_pos).mpr (by
        calc (p + 1 - A * B) * d' = e₁ * ((p + 1 - A * B) * Q) := by rw [← hdiv]; ring
          _ ≤ e₁ * (c * m) := Nat.mul_le_mul_left e₁ hmul_le
          _ ≤ k := hcm)
    omega

private theorem meshulam_mul_compl_ge {p Q B m : ℕ} (hB : B + m = p + 1) (hQ : 1 ≤ Q)
    (hlt : ¬ p + 1 ≤ B * (Q + 1)) : p + 1 ≤ m * (Q + 1) := by
  have h1 : B * (Q + 1) + m * (Q + 1) = (p + 1) * (Q + 1) := by rw [← add_mul, hB]
  have h2 : (p + 1) * 2 ≤ (p + 1) * (Q + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem meshulam_quad_step {p Q A B c m t : ℕ}
    (hA : A + c = Q + 1) (hB : B + m = p + 1) (hc1 : 1 ≤ c)
    (hmQ : p + 1 ≤ m * (Q + 1)) (hcmt : c * m ≤ t) :
    Q * (p + 1 - t) ≤ A * B := by
  by_cases hcmp : p + 1 ≤ c * m
  · have h0 : p + 1 - t = 0 := by omega
    rw [h0, mul_zero]; exact Nat.zero_le _
  · have hle := meshulam_quad (add_comm A c ▸ hA) (add_comm B m ▸ hB) hc1 hmQ (by omega)
    rw [mul_comm _ Q] at hle
    exact (Nat.mul_le_mul_left Q (by omega : p + 1 - t ≤ p + 1 - c * m)).trans hle

private theorem meshulamBound_step_le {p d k m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hk1 : 1 ≤ k)
    (hk_le : k ≤ p * d) (hm1 : 1 ≤ m) (hmp : m ≤ p) (hmk : m ≤ k) :
    meshulamBound (p * d) k ≤ meshulamBound d (min d (k / m)) * (p + 1 - m) := by
  have hpd_pos : 1 ≤ p * d := Nat.mul_pos (by omega) hd
  let s := min d (k / m)
  have hs1 : 1 ≤ s := le_min hd (Nat.div_pos hmk hm1)
  have hsd : s ≤ d := min_le_left d (k / m)
  rcases eq_or_lt_of_le hk_le with rfl | hk_lt
  · have h0 : ¬ (p * d = 0 ∨ p * d = 0) := by omega
    have hmb1 : meshulamBound (p * d) (p * d) = 1 := by
      simp only [meshulamBound, h0, le_refl, ↓reduceIte]
    rw [hmb1]
    have hds_pos : 1 ≤ meshulamBound d s := by
      have hm_ds := le_mul_meshulamBound hs1 hsd
      rcases Nat.eq_zero_or_pos (meshulamBound d s) with hz | hp_ds
      · rw [hz, mul_zero] at hm_ds; omega
      · exact hp_ds
    have hB_pos : 1 ≤ p + 1 - m := by omega
    exact Nat.mul_pos hds_pos hB_pos
  · rcases eq_or_lt_of_le hsd with hs_eq_d | hs_lt_d
    · have hmb_d : meshulamBound d s = 1 := by
        rw [hs_eq_d]
        have h0 : ¬ (d = 0 ∨ d = 0) := by omega
        simp only [meshulamBound, h0, le_refl, ↓reduceIte]
      rw [hmb_d, one_mul, meshulamBound_eq_fold hk1 hk_lt]
      have hdk : d ≤ k / m := hs_eq_d ▸ min_le_right d (k / m)
      have hdm_le : d * m ≤ k := (Nat.le_div_iff_mul_le hm1).mp hdk
      have hd_le_k : d ≤ k := (Nat.le_mul_of_pos_right d hm1).trans hdm_le
      have hm_le_kd : m ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hdm_le)
      have hmem := mem_meshulamSet_of_dvd hpd_pos hd hd_le_k hk_lt.le (dvd_mul_left d p)
        (dvd_refl _)
      refine (fold_min_le_of_mem _ _ _ hmem).trans ?_
      simp only [meshulamVal, Nat.div_self hpd_pos, Nat.mul_div_cancel _ hd, one_mul]
      omega
    · obtain ⟨e, he_mem, he_eq⟩ := meshulamBound_attained_in_set hs1 hs_lt_d
      rw [he_eq, meshulamBound_eq_fold hk1 hk_lt]
      rcases Finset.mem_filter.mp he_mem with ⟨_, he1, hes, hse2, he12, he2d⟩
      have hs_val : s = k / m := min_eq_right_of_lt (by dsimp only [s] at hs_lt_d; omega)
      set qd := d / e.snd
      set Q := e.snd / e.fst
      set c := s / e.fst
      set A := Q + 1 - c
      set B := p + 1 - m
      set t := k / e.fst
      have he2_pos : 1 ≤ e.snd := by omega
      have hqd_eq : e.snd * qd = d := Nat.mul_div_cancel' he2d
      have hQ_eq : e.fst * Q = e.snd := Nat.mul_div_cancel' he12
      have hc1 : 1 ≤ c := Nat.div_pos hes he1
      have hcQ : c ≤ Q := Nat.div_le_div_right hse2
      have hQ1 : 1 ≤ Q := hc1.trans hcQ
      have hA1 : 1 ≤ A := by dsimp only [A]; omega
      have hB1 : 1 ≤ B := by dsimp only [B]; omega
      have hcm_e1 : e.fst * (c * m) ≤ k := by
        have h1 : e.fst * c ≤ s := Nat.mul_div_le s e.fst
        have h2 : s * m ≤ k := hs_val ▸ Nat.div_mul_le_self k m
        calc e.fst * (c * m) = (e.fst * c) * m := by ring
          _ ≤ s * m := Nat.mul_le_mul_right m h1
          _ ≤ k := h2
      have hcm_le_t : c * m ≤ t := (Nat.le_div_iff_mul_le he1).mpr (by rw [mul_comm]; exact hcm_e1)
      have he1_le_k : e.fst ≤ k := hes.trans (hs_val ▸ Nat.div_le_self k m)
      have hpe2_pos : 1 ≤ p * e.snd := Nat.mul_pos (by omega) he2_pos
      have hpe1_pos : 1 ≤ p * e.fst := Nat.mul_pos (by omega) he1
      change (meshulamSet (p * d) k).fold min (p * d) (meshulamVal (p * d) k) ≤ (qd * A) * B
      by_cases hpe2 : p * e.snd ≤ k
      · have hmem5 := mem_meshulamSet_of_dvd hpd_pos hpe2_pos hpe2 hk_lt.le
          (mul_dvd_mul_left p he2d) (dvd_refl _)
        refine (fold_min_le_of_mem _ _ _ hmem5).trans ?_
        have hdiv1 : (p * d) / (p * d) = 1 := Nat.div_self hpd_pos
        have hdiv2 : (p * d) / (p * e.snd) = qd := by
          rw [← hqd_eq, ← mul_assoc, Nat.mul_div_right _ hpe2_pos]
        let kp2 := k / (p * e.snd)
        have hkdiv1 : 1 ≤ kp2 := Nat.div_pos hpe2 hpe2_pos
        simp only [meshulamVal, hdiv1, hdiv2, one_mul]
        change qd + 1 - kp2 ≤ (qd * A) * B
        have hAB1 : 1 ≤ A * B := Nat.mul_pos hA1 hB1
        calc qd + 1 - kp2 ≤ qd * 1 := by omega
          _ ≤ qd * (A * B) := Nat.mul_le_mul_left qd hAB1
          _ = (qd * A) * B := by ring
      · push Not at hpe2
        set F_lhs := (meshulamSet (p * d) k).fold min (p * d) (meshulamVal (p * d) k)
        have hW3 : e.snd ≤ k → p + 1 - k / e.snd ≤ A * B → F_lhs ≤ (qd * A) * B := by
          intro he2k hfac
          have hmem3 := mem_meshulamSet_of_dvd hpd_pos he2_pos he2k hpe2.le
            (dvd_mul_left e.snd p) (mul_dvd_mul_left p he2d)
          refine (fold_min_le_of_mem _ _ _ hmem3).trans ?_
          have hdiv1 : (p * d) / (p * e.snd) = qd := by
            rw [← hqd_eq, ← mul_assoc, Nat.mul_div_right _ hpe2_pos]
          have hdiv2 : (p * e.snd) / e.snd = p := Nat.mul_div_left p he2_pos
          simp only [meshulamVal, hdiv1, hdiv2]
          calc qd * (p + 1 - k / e.snd) ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
            _ = (qd * A) * B := by ring
        have hW4 : p * e.fst ≤ k → Q + 1 - k / (p * e.fst) ≤ A * B → F_lhs ≤ (qd * A) * B := by
          intro hpe1k hfac
          have hmem4 := mem_meshulamSet_of_dvd hpd_pos hpe1_pos hpe1k hpe2.le
            (mul_dvd_mul_left p he12) (mul_dvd_mul_left p he2d)
          refine (fold_min_le_of_mem _ _ _ hmem4).trans ?_
          have hdiv1 : (p * d) / (p * e.snd) = qd := by
            rw [← hqd_eq, ← mul_assoc, Nat.mul_div_right _ hpe2_pos]
          have hdiv2 : (p * e.snd) / (p * e.fst) = Q := by
            rw [← hQ_eq, ← mul_assoc, Nat.mul_div_right _ hpe1_pos]
          simp only [meshulamVal, hdiv1, hdiv2]
          calc qd * (Q + 1 - k / (p * e.fst)) ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
            _ = (qd * A) * B := by ring
        have hW2 : k ≤ p * e.fst → Q * (p + 1 - t) ≤ A * B → F_lhs ≤ (qd * A) * B := by
          intro hk_pe1 hfac
          have hmem2 := mem_meshulamSet_of_dvd hpd_pos he1 he1_le_k hk_pe1
            (dvd_mul_left e.fst p) (mul_dvd_mul_left p (dvd_trans he12 he2d))
          refine (fold_min_le_of_mem _ _ _ hmem2).trans ?_
          have hdiv1 : (p * d) / (p * e.fst) = qd * Q := by
            have heq_pd : p * d = (p * e.fst) * (qd * Q) := by
              rw [← hqd_eq, ← hQ_eq]; ring
            rw [heq_pd, Nat.mul_div_right _ hpe1_pos]
          have hdiv2 : (p * e.fst) / e.fst = p := Nat.mul_div_left p he1
          simp only [meshulamVal, hdiv1, hdiv2]
          calc (qd * Q) * (p + 1 - t) = qd * (Q * (p + 1 - t)) := by ring
            _ ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
            _ = (qd * A) * B := by ring
        have hW1 : k ≤ e.snd → p * (Q + 1 - t) ≤ A * B → F_lhs ≤ (qd * A) * B := by
          intro hk_e2 hfac
          have hmem1 := mem_meshulamSet_of_dvd hpd_pos he1 he1_le_k hk_e2 he12
            (dvd_trans he2d (dvd_mul_left d p))
          refine (fold_min_le_of_mem _ _ _ hmem1).trans ?_
          have hdiv1 : (p * d) / e.snd = qd * p := by
            have heq_pd : p * d = e.snd * (qd * p) := by rw [← hqd_eq]; ring
            rw [heq_pd, Nat.mul_div_right _ he2_pos]
          simp only [meshulamVal, hdiv1]
          calc (qd * p) * (Q + 1 - t) = qd * (p * (Q + 1 - t)) := by ring
            _ ≤ qd * (A * B) := Nat.mul_le_mul_left qd hfac
            _ = (qd * A) * B := by ring
        clear_value F_lhs
        have hA_id : A + c = Q + 1 := Nat.sub_add_cancel (hcQ.trans (Nat.le_succ Q))
        have hB_id : B + m = p + 1 := Nat.sub_add_cancel (hmp.trans (Nat.le_succ p))
        have hW3_win : e.snd ≤ k → p + 1 ≤ B * (Q + 1) → p + 1 - k / e.snd ≤ A * B :=
          fun he2k hBQ => meshulam_win_bound hA_id hB_id hA1 hBQ he2_pos he2k hQ_eq hcm_e1
        have hW4_win : p * e.fst ≤ k → Q + 1 ≤ A * (p + 1) → Q + 1 - k / (p * e.fst) ≤ A * B :=
          fun hpe1k hAp => mul_comm B A ▸
            meshulam_win_bound hB_id hA_id hB1 hAp hpe1_pos hpe1k (mul_comm e.fst p)
              (mul_comm c m ▸ hcm_e1)
        clear_value qd Q c A B t
        by_cases he2k : e.snd ≤ k
        · by_cases hpe1k : p * e.fst ≤ k
          · rcases le_total p Q with hpQ | hQp
            · exact hW3 he2k (hW3_win he2k
                ((by omega : p + 1 ≤ Q + 1).trans (Nat.le_mul_of_pos_left _ hB1)))
            · exact hW4 hpe1k (hW4_win hpe1k
                ((by omega : Q + 1 ≤ p + 1).trans (Nat.le_mul_of_pos_left _ hA1)))
          · push Not at hpe1k
            by_cases hBQ : p + 1 ≤ B * (Q + 1)
            · exact hW3 he2k (hW3_win he2k hBQ)
            · exact hW2 hpe1k.le (meshulam_quad_step hA_id hB_id hc1
                (meshulam_mul_compl_ge hB_id hQ1 hBQ) hcm_le_t)
        · push Not at he2k
          by_cases hpe1k : p * e.fst ≤ k
          · by_cases hAp : Q + 1 ≤ A * (p + 1)
            · exact hW4 hpe1k (hW4_win hpe1k hAp)
            · exact hW1 he2k.le (mul_comm B A ▸ meshulam_quad_step hB_id hA_id hm1
                (meshulam_mul_compl_ge hA_id (by omega) hAp) (mul_comm c m ▸ hcm_le_t))
          · push Not at hpe1k
            by_cases hpcQ : Q + 1 ≤ c * (p + 1)
            · exact hW1 he2k.le (mul_comm B A ▸ meshulam_quad_step hB_id hA_id hm1 hpcQ
                (mul_comm c m ▸ hcm_le_t))
            · have hmQ : p + 1 ≤ m * (Q + 1) :=
                calc p + 1 ≤ c * (p + 1) := Nat.le_mul_of_pos_left _ hc1
                  _ ≤ Q + 1 := by omega
                  _ ≤ m * (Q + 1) := Nat.le_mul_of_pos_left _ hm1
              exact hW2 hpe1k.le (meshulam_quad_step hA_id hB_id hc1 hmQ hcm_le_t)

private theorem zmod_sum_char_orthog {K : Type*} [Field K] {m : ℕ} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (a b : ZMod m) :
    ∑ x : ZMod m, ω ^ (a.val * x.val) * (ω⁻¹) ^ (b.val * x.val) =
      if a = b then (m : K) else 0 := by
  rw [← Equiv.sum_comp (finEquivZMod m)]
  have hsum : ∑ i : Fin m, ω ^ (a.val * (finEquivZMod m i).val) *
        (ω⁻¹) ^ (b.val * (finEquivZMod m i).val) =
      ∑ i : Fin m, (ω⁻¹) ^ (b.val * i.val) * ω ^ (a.val * i.val) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [finEquivZMod, Equiv.coe_fn_mk, ZMod.val_natCast_of_lt i.isLt, mul_comm]
  rw [hsum, sum_pow_inv_mul_pow_eq (NeZero.pos m) hω b.val_lt a.val_lt]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
  · have hval : b.val ≠ a.val := fun h => hab (ZMod.val_injective m h.symm)
    simp only [hab, hval, ↓reduceIte]

private theorem prod_sum_zmod_group {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (ms : Fin k → ℕ) [∀ t, NeZero (ms t)] (g : ∀ t : Fin k, ZMod (ms t) → R),
      (∑ ξ : ∀ t : Fin k, ZMod (ms t), ∏ t : Fin k, g t (ξ t)) =
        ∏ t : Fin k, ∑ z : ZMod (ms t), g t z := by
  intro k
  induction k with
  | zero =>
    intro ms _ g
    let z0 : ∀ t : Fin 0, ZMod (ms t) := fun t => Fin.elim0 t
    have huniq : (Finset.univ : Finset (∀ t : Fin 0, ZMod (ms t))) = {z0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun t => Fin.elim0 t
    rw [huniq, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    intro ms hms g
    let e_cons : ZMod (ms 0) × (∀ i : Fin k, ZMod (ms i.succ)) ≃
        (∀ t : Fin (k + 1), ZMod (ms t)) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨a, b⟩ => by
          apply Prod.ext
          · simp only [Fin.cons_zero]
          · funext i; simp only [Fin.cons_succ]
        right_inv := fun x => funext fun t => Fin.cases rfl (fun _ => rfl) t }
    rw [← Equiv.sum_comp e_cons, Fintype.sum_prod_type]
    have hsplit : ∀ a : ZMod (ms 0),
        (∑ b : ∀ i : Fin k, ZMod (ms i.succ), ∏ t : Fin (k + 1), g t (e_cons (a, b) t)) =
          g 0 a * ∏ i : Fin k, ∑ z : ZMod (ms i.succ), g i.succ z := fun a => by
      have hterm : ∀ b : ∀ i : Fin k, ZMod (ms i.succ),
          (∏ t : Fin (k + 1), g t (e_cons (a, b) t)) =
            g 0 a * ∏ i : Fin k, g i.succ (b i) := fun b => by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hterm, ← Finset.mul_sum]
      rw [ih (fun i => ms i.succ) (fun i => g i.succ)]
    simp_rw [hsplit, ← Finset.sum_mul]
    rw [Fin.prod_univ_succ]

private theorem abelianDFT_ne_zero_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t))
    {f : (∀ t : Fin r, ZMod (ns t)) → K} (hf : f ≠ 0) :
    ∃ ξ : ∀ t : Fin r, ZMod (ns t), abelianDFT ζ f ξ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hy_ex : ∃ y : ∀ t : Fin r, ZMod (ns t), f y ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (funext h0)
  obtain ⟨y, hy⟩ := hy_ex
  have hinv_zero : (∑ ξ : ∀ t : Fin r, ZMod (ns t),
      abelianDFT ζ f ξ * ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) = 0 :=
    Finset.sum_eq_zero fun ξ _ => by rw [hall ξ, zero_mul]
  have hinv_eval : (∑ ξ : ∀ t : Fin r, ZMod (ns t),
      abelianDFT ζ f ξ * ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
      f y * ∏ t : Fin r, (ns t : K) := by
    dsimp only [abelianDFT]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow : ∀ x : ∀ t : Fin r, ZMod (ns t),
        (∑ ξ : ∀ t : Fin r, ZMod (ns t),
          f x * (∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)) *
            ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
        if x = y then f y * ∏ t : Fin r, (ns t : K) else 0 := fun x => by
      have hmerge : ∀ ξ : ∀ t : Fin r, ZMod (ns t),
          f x * (∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)) *
              (∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
            f x * ∏ t : Fin r,
              (ζ t ^ ((x t).val * (ξ t).val) * ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) := fun ξ => by
        rw [mul_assoc, Finset.prod_mul_distrib]
      simp_rw [hmerge, ← Finset.mul_sum]
      rw [prod_sum_zmod_group r ns
        (fun t z => ζ t ^ ((x t).val * z.val) * ((ζ t)⁻¹) ^ ((y t).val * z.val))]
      simp_rw [zmod_sum_char_orthog (hζ _) _ _]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
      · simp only [hxy, ↓reduceIte]
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, x t₀ ≠ y t₀ := by
          by_contra hall_eq; push Not at hall_eq; exact hxy (funext hall_eq)
        rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp only [ht₀, ↓reduceIte]), mul_zero]
    simp_rw [hrow]
    rw [Finset.sum_eq_single y (fun x _ hxy => by simp only [hxy, ↓reduceIte])
      (fun hy' => absurd (Finset.mem_univ y) hy')]
    simp only [↓reduceIte]
  rw [hinv_eval] at hinv_zero
  have hns_ne0 : (∏ t : Fin r, (ns t : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (NeZero.ne (ns t))
  exact mul_ne_zero hy hns_ne0 hinv_zero

private def zmodCast {a b : ℕ} (h : a = b) (z : ZMod a) : ZMod b :=
  Eq.mp (congrArg ZMod h) z

@[simp] private theorem zmodCast_val {a b : ℕ} (h : a = b) (z : ZMod a) :
    (zmodCast h z).val = z.val := by
  subst h; rfl

@[simp] private theorem zmodCast_zmodCast {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : ZMod a) :
    zmodCast h2 (zmodCast h1 z) = zmodCast (h1.trans h2) z := by
  subst h1; subst h2; rfl

@[simp] private theorem zmodCast_rfl {a : ℕ} (z : ZMod a) : zmodCast rfl z = z := rfl

private def zmodProdEquiv (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hab : a * b = N) :
    ZMod a × ZMod b ≃ ZMod N where
  toFun := fun xy => ((b * xy.fst.val + xy.snd.val : ℕ) : ZMod N)
  invFun := fun z => (((z.val / b : ℕ) : ZMod a), ((z.val % b : ℕ) : ZMod b))
  left_inv := fun xy => by
    have hb_pos : 0 < b := NeZero.pos b
    have hx_lt : xy.fst.val < a := xy.fst.val_lt
    have hy_lt : xy.snd.val < b := xy.snd.val_lt
    have hval_lt : b * xy.fst.val + xy.snd.val < N := by
      calc b * xy.fst.val + xy.snd.val < b * (xy.fst.val + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ b * a := Nat.mul_le_mul_left b (by omega)
        _ = N := mul_comm b a ▸ hab
    apply Prod.ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hval_lt, Nat.mul_add_div hb_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hy_lt), add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hval_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt,
        ZMod.natCast_zmod_val]
  right_inv := fun z => by
    have hb_pos : 0 < b := NeZero.pos b
    have hlt_a : z.val / b < a := Nat.div_lt_of_lt_mul (mul_comm a b ▸ hab ▸ z.val_lt)
    have hlt_b : z.val % b < b := Nat.mod_lt _ hb_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b, Nat.div_add_mod,
      ZMod.natCast_zmod_val]

private theorem zmodProdEquiv_val {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N] (hab : a * b = N)
    (x : ZMod a) (y : ZMod b) :
    (zmodProdEquiv a b N hab (x, y)).val = b * x.val + y.val := by
  have hx_lt : x.val < a := x.val_lt
  have hy_lt : y.val < b := y.val_lt
  have hval_lt : b * x.val + y.val < N := by
    calc b * x.val + y.val < b * (x.val + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ b * a := Nat.mul_le_mul_left b (by omega)
      _ = N := mul_comm b a ▸ hab
  exact ZMod.val_natCast_of_lt hval_lt

private def piUpdateZModEquiv {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    (ns' : Fin r → ℕ) (hns'_t₀ : ns' t₀ = q₀) (hns'_ne : ∀ {t : Fin r}, t ≠ t₀ → ns' t = ns t)
    (e₀ : ZMod p × ZMod q₀ ≃ ZMod (ns t₀)) :
    ZMod p × (∀ t : Fin r, ZMod (ns' t)) ≃ (∀ t : Fin r, ZMod (ns t)) where
  toFun := fun uy t =>
    if ht : t = t₀ then
      zmodCast (congrArg ns ht.symm) (e₀ (uy.fst, zmodCast hns'_t₀ (uy.snd t₀)))
    else
      zmodCast (hns'_ne ht) (uy.snd t)
  invFun := fun x =>
    ((e₀.symm (x t₀)).fst,
     fun t => if ht : t = t₀ then
       zmodCast ((congrArg ns' ht).trans hns'_t₀).symm (e₀.symm (x t₀)).snd
     else
       zmodCast (hns'_ne ht).symm (x t))
  left_inv := fun uy => by
    apply Prod.ext
    · dsimp only
      simp only [↓reduceDIte, zmodCast_rfl, e₀.symm_apply_apply]
    · funext t
      by_cases ht : t = t₀
      · subst ht
        dsimp only
        simp only [↓reduceDIte, zmodCast_rfl, e₀.symm_apply_apply, zmodCast_zmodCast]
      · dsimp only
        simp only [ht, ↓reduceDIte, zmodCast_zmodCast, zmodCast_rfl]
  right_inv := fun x => by
    funext t
    by_cases ht : t = t₀
    · subst ht
      dsimp only
      simp only [↓reduceDIte, zmodCast_rfl, zmodCast_zmodCast, Prod.mk.eta, e₀.apply_symm_apply]
    · dsimp only
      simp only [ht, ↓reduceDIte, zmodCast_zmodCast, zmodCast_rfl]

private theorem abelianDFT_support_ge_meshulamBound_aux {K : Type*} [Field K] [CharZero K]
    (n : ℕ) :
    ∀ (r : ℕ) (ns : Fin r → ℕ) [∀ t, NeZero (ns t)] (ζ : Fin r → K),
      (∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t)) →
      ∀ (f : (∀ t : Fin r, ZMod (ns t)) → K), f ≠ 0 →
      ∀ (k : ℕ), {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k →
      ∏ t : Fin r, ns t = n →
      meshulamBound n k ≤ {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard := by
  classical
  refine Nat.strongRecOn n fun n ih => ?_
  intro r ns hne_ns ζ hζ f hf k hk hn_eq
  have hn_pos : 0 < n := hn_eq ▸ Finset.prod_pos fun t _ => NeZero.pos (ns t)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exfalso
    have hemp : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hk)
    refine hf (funext fun x => ?_)
    by_contra hfx
    exact Set.eq_empty_iff_forall_notMem.mp hemp x hfx
  · by_cases hnk : n ≤ k
    · have h0 : ¬ (n = 0 ∨ k = 0) := by omega
      have hmb1 : meshulamBound n k = 1 := by simp only [meshulamBound, h0, hnk, ↓reduceIte]
      rw [hmb1]
      obtain ⟨ξ₀, hξ₀⟩ := abelianDFT_ne_zero_of_ne_zero hζ hf
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨ξ₀, hξ₀⟩
    · exact (by
        push Not at hnk
        have hn2 : 2 ≤ n := by omega
        have ht₀_ex : ∃ t₀ : Fin r, 2 ≤ ns t₀ := by
          by_contra hall1
          push Not at hall1
          have hprod1 : ∏ t : Fin r, ns t = 1 :=
            Finset.prod_eq_one fun t _ => by
              have hpos := NeZero.pos (ns t)
              have hle := hall1 t
              omega
          omega
        obtain ⟨t₀, ht₀⟩ := ht₀_ex
        let p := (ns t₀).minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ ns t₀ := Nat.minFac_dvd (ns t₀)
        let q₀ := ns t₀ / p
        have hpq₀ : p * q₀ = ns t₀ := Nat.mul_div_cancel' hp_dvd
        have hq₀_pos : 0 < q₀ := by
          rcases Nat.eq_zero_or_pos q₀ with h0 | hp0
          · exfalso; change q₀ = 0 at h0; rw [h0, mul_zero] at hpq₀; omega
          · exact hp0
        let ns' : Fin r → ℕ := Function.update ns t₀ q₀
        have hns'_ne : ∀ t : Fin r, NeZero (ns' t) := fun t =>
          ⟨by
            by_cases ht : t = t₀
            · subst ht; simp only [ns', Function.update_self]; omega
            · simp only [ns', Function.update_of_ne ht]; exact NeZero.ne (ns t)⟩
        have hprod_ns' : p * (∏ t : Fin r, ns' t) = n := by
          have h1 := Finset.mul_prod_erase Finset.univ ns (Finset.mem_univ t₀)
          have h2 := Finset.mul_prod_erase Finset.univ ns' (Finset.mem_univ t₀)
          have herase : ∏ t ∈ Finset.univ.erase t₀, ns' t =
              ∏ t ∈ Finset.univ.erase t₀, ns t :=
            Finset.prod_congr rfl fun t ht => by
              simp only [ns', Function.update_of_ne (Finset.ne_of_mem_erase ht)]
          simp only [ns', Function.update_self] at h2
          calc p * ∏ t : Fin r, ns' t
              = p * (q₀ * ∏ t ∈ Finset.univ.erase t₀, ns' t) := by rw [← h2]
            _ = ns t₀ * ∏ t ∈ Finset.univ.erase t₀, ns t := by rw [herase, ← mul_assoc, hpq₀]
            _ = n := h1.trans hn_eq
        let : ∀ t : Fin r, NeZero (ns' t) := hns'_ne
        let d := ∏ t : Fin r, ns' t
        have hd_pos : 0 < d := Finset.prod_pos fun t _ => NeZero.pos (ns' t)
        have hd_lt : d < n := hprod_ns' ▸ lt_mul_of_one_lt_left hd_pos hp.one_lt
        let ζ' : Fin r → K := Function.update ζ t₀ (ζ t₀ ^ p)
        have hζ' : ∀ t : Fin r, IsPrimitiveRoot (ζ' t) (ns' t) := fun t => by
          by_cases ht : t = t₀
          · subst ht
            simp only [ζ', ns', Function.update_self]
            exact (hζ t).pow (NeZero.pos (ns t)) hpq₀.symm
          · simp only [ζ', ns', Function.update_of_ne ht]
            exact hζ t
        let ω : K := ζ t₀ ^ q₀
        have hω : IsPrimitiveRoot ω p :=
          (hζ t₀).pow (NeZero.pos (ns t₀)) (mul_comm p q₀ ▸ hpq₀.symm)
        have : Fact p.Prime := ⟨hp⟩
        have : NeZero q₀ := ⟨by omega⟩
        have hns'_t₀ : ns' t₀ = q₀ := Function.update_self t₀ q₀ ns
        have hns'_ne_t₀ : ∀ {t : Fin r}, t ≠ t₀ → ns' t = ns t := fun ht =>
          Function.update_of_ne ht q₀ ns
        let e_time : ZMod p × (∀ t : Fin r, ZMod (ns' t)) ≃ (∀ t : Fin r, ZMod (ns t)) :=
          piUpdateZModEquiv ns t₀ p q₀ ns' hns'_t₀ hns'_ne_t₀
            ((Equiv.prodComm (ZMod p) (ZMod q₀)).trans
              (zmodProdEquiv q₀ p (ns t₀) (mul_comm p q₀ ▸ hpq₀)))
        let e_freq : ZMod p × (∀ t : Fin r, ZMod (ns' t)) ≃ (∀ t : Fin r, ZMod (ns t)) :=
          piUpdateZModEquiv ns t₀ p q₀ ns' hns'_t₀ hns'_ne_t₀
            (zmodProdEquiv p q₀ (ns t₀) hpq₀)
        let fu : ZMod p → (∀ t : Fin r, ZMod (ns' t)) → K := fun u y => f (e_time (u, y))
        have hdft_factor : ∀ (v : ZMod p) (ψ : ∀ t : Fin r, ZMod (ns' t)),
            abelianDFT ζ f (e_freq (v, ψ)) =
              zmodDFT ω (fun u => ζ t₀ ^ (u.val * (ψ t₀).val) *
                abelianDFT ζ' (fu u) ψ) v := by
          intro v ψ
          dsimp only [abelianDFT, zmodDFT]
          rw [← Equiv.sum_comp e_time, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hinner :
              f (e_time (u, y)) * (∏ t : Fin r,
                ζ t ^ ((e_time (u, y) t).val * (e_freq (v, ψ) t).val)) =
              f (e_time (u, y)) * (∏ t : Fin r, ζ' t ^ ((y t).val * (ψ t).val)) *
                ζ t₀ ^ (u.val * (ψ t₀).val) * ω ^ (u.val * v.val) := by
            rw [mul_assoc, mul_assoc]
            congr 1
            have h1 := (Finset.mul_prod_erase Finset.univ
              (fun t => ζ t ^ ((e_time (u, y) t).val * (e_freq (v, ψ) t).val))
              (Finset.mem_univ t₀)).symm
            have h2 := (Finset.mul_prod_erase Finset.univ
              (fun t => ζ' t ^ ((y t).val * (ψ t).val)) (Finset.mem_univ t₀)).symm
            rw [h1, h2]
            have herase : (∏ t ∈ Finset.univ.erase t₀,
                  ζ t ^ ((e_time (u, y) t).val * (e_freq (v, ψ) t).val)) =
                ∏ t ∈ Finset.univ.erase t₀, ζ' t ^ ((y t).val * (ψ t).val) :=
              Finset.prod_congr rfl fun t ht => by
                have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
                have h1v : (e_time (u, y) t).val = (y t).val := by
                  simp only [e_time, piUpdateZModEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte,
                    zmodCast_val]
                have h2v : (e_freq (v, ψ) t).val = (ψ t).val := by
                  simp only [e_freq, piUpdateZModEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte,
                    zmodCast_val]
                simp only [h1v, h2v, ζ', Function.update_of_ne hne]
            rw [herase]
            have hxt0 : (e_time (u, y) t₀).val = p * (y t₀).val + u.val := by
              simp only [e_time, piUpdateZModEquiv, Equiv.coe_fn_mk, Equiv.trans_apply,
                Equiv.prodComm_apply, Prod.swap_prod_mk, ↓reduceDIte, zmodCast_rfl,
                zmodProdEquiv_val, zmodCast_val]
            have hξt0 : (e_freq (v, ψ) t₀).val = q₀ * v.val + (ψ t₀).val := by
              simp only [e_freq, piUpdateZModEquiv, Equiv.coe_fn_mk, ↓reduceDIte, zmodCast_rfl,
                zmodProdEquiv_val, zmodCast_val]
            rw [hxt0, hξt0]
            simp only [ζ', Function.update_self, ω]
            have hexp : (p * (y t₀).val + u.val) * (q₀ * v.val + (ψ t₀).val) =
                (ns t₀) * ((y t₀).val * v.val) + p * ((y t₀).val * (ψ t₀).val) +
                  u.val * (ψ t₀).val + q₀ * (u.val * v.val) := by
              rw [← hpq₀]; ring
            rw [hexp, pow_add, pow_add, pow_add, pow_mul, (hζ t₀).pow_eq_one, one_pow, one_mul,
              pow_mul, pow_mul]
            ring
          dsimp only [fu]
          rw [hinner]
          ring
        let M : Finset (ZMod p) := Finset.univ.filter fun u => fu u ≠ 0
        have hM_nonempty : M.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          refine hf (funext fun x => ?_)
          obtain ⟨⟨u, y⟩, rfl⟩ := e_time.surjective x
          have hu_zero : fu u = 0 := by
            by_contra hne
            exact Finset.notMem_empty u (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
          exact congrFun hu_zero y
        let m := M.card
        have hm1 : 1 ≤ m := Finset.Nonempty.card_pos hM_nonempty
        have hmp : m ≤ p := (Finset.card_le_univ M).trans_eq (ZMod.card p)
        let supp_u : ZMod p → ℕ := fun u =>
          (Finset.univ.filter fun y : ∀ t : Fin r, ZMod (ns' t) => fu u y ≠ 0).card
        have hsum_supp : ∑ u ∈ M, supp_u u ≤ k := by
          have htot : (∑ u : ZMod p, supp_u u) =
              {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard := by
            have hset : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0} =
                ((Finset.univ.filter fun x => f x ≠ 0 : Finset _) : Set _) := by
              ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_univ, true_and]
            rw [hset, Set.ncard_coe_finset, Finset.card_filter, ← Equiv.sum_comp e_time,
              Fintype.sum_prod_type]
            refine (Finset.sum_congr rfl fun u _ => ?_).symm
            dsimp only [supp_u, fu]
            rw [Finset.card_filter]
          have hsub_M : ∑ u ∈ M, supp_u u ≤ ∑ u : ZMod p, supp_u u :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ M)
          omega
        have hm_pos_u : ∀ u ∈ M, 1 ≤ supp_u u := fun u hu => by
          have hne : fu u ≠ 0 := (Finset.mem_filter.mp hu).right
          have hex : ∃ y, fu u y ≠ 0 := by
            by_contra h0; push Not at h0; exact hne (funext h0)
          obtain ⟨y, hy⟩ := hex
          exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
        have hmk : m ≤ k := by
          calc m = ∑ _ ∈ M, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ u ∈ M, supp_u u := Finset.sum_le_sum hm_pos_u
            _ ≤ k := hsum_supp
        have hu₀_ex : ∃ u₀ ∈ M, supp_u u₀ ≤ k / m := by
          by_contra hall_gt
          push Not at hall_gt
          have hge : m * (k / m + 1) ≤ ∑ u ∈ M, supp_u u := by
            calc m * (k / m + 1) = ∑ _ ∈ M, (k / m + 1) := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ u ∈ M, supp_u u := Finset.sum_le_sum fun u hu => hall_gt u hu
          have hlt_div : k < m * (k / m + 1) := by
            rw [mul_add, mul_one]
            linarith only [Nat.div_add_mod k m, Nat.mod_lt k hm1]
          omega
        obtain ⟨u₀, hu₀M, hu₀_le⟩ := hu₀_ex
        have hfu₀_ne : fu u₀ ≠ 0 := (Finset.mem_filter.mp hu₀M).right
        have hu₀_le_d : supp_u u₀ ≤ d := by
          calc supp_u u₀ ≤ Fintype.card (∀ t : Fin r, ZMod (ns' t)) := Finset.card_le_univ _
            _ = d := by simp only [Fintype.card_pi, ZMod.card, d]
        have hncard_u₀ : {y : ∀ t : Fin r, ZMod (ns' t) | fu u₀ y ≠ 0}.ncard ≤ min d (k / m) := by
          have heq_c : {y : ∀ t : Fin r, ZMod (ns' t) | fu u₀ y ≠ 0}.ncard = supp_u u₀ := by
            have hs : {y : ∀ t : Fin r, ZMod (ns' t) | fu u₀ y ≠ 0} =
                ((Finset.univ.filter fun y => fu u₀ y ≠ 0 : Finset _) : Set _) := by
              ext y; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_univ, true_and]
            rw [hs, Set.ncard_coe_finset]
          rw [heq_c]
          exact le_min hu₀_le_d hu₀_le
        have hih := ih d hd_lt r ns' ζ' hζ' (fu u₀) hfu₀_ne (min d (k / m)) hncard_u₀ rfl
        let Ψ : Finset (∀ t : Fin r, ZMod (ns' t)) :=
          Finset.univ.filter fun ψ => abelianDFT ζ' (fu u₀) ψ ≠ 0
        have hΨ_card : meshulamBound d (min d (k / m)) ≤ Ψ.card := by
          have heq_Ψ : {ψ : ∀ t : Fin r, ZMod (ns' t) | abelianDFT ζ' (fu u₀) ψ ≠ 0}.ncard =
              Ψ.card := by
            have hs : {ψ : ∀ t : Fin r, ZMod (ns' t) | abelianDFT ζ' (fu u₀) ψ ≠ 0} =
                (Ψ : Set _) := by
              ext ψ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Ψ, Finset.mem_filter,
                Finset.mem_univ, true_and]
            rw [hs, Set.ncard_coe_finset]
          rwa [← heq_Ψ]
        have hfiber_lb : ∀ ψ ∈ Ψ,
            p + 1 - m ≤
              (Finset.univ.filter fun v : ZMod p => abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := by
          intro ψ hψ
          let gψ : ZMod p → K := fun u =>
            ζ t₀ ^ (u.val * (ψ t₀).val) * abelianDFT ζ' (fu u) ψ
          have hgψ_ne : gψ ≠ 0 := by
            intro hg0
            have hu0 := congrFun hg0 u₀
            dsimp only [gψ] at hu0
            have hζ_ne0 : ζ t₀ ^ (u₀.val * (ψ t₀).val) ≠ 0 :=
              pow_ne_zero _ ((hζ t₀).ne_zero (NeZero.ne (ns t₀)))
            exact (Finset.mem_filter.mp hψ).right ((mul_eq_zero.mp hu0).resolve_left hζ_ne0)
          have hgψ_supp : {u : ZMod p | gψ u ≠ 0}.ncard ≤ m := by
            have hsub : {u : ZMod p | gψ u ≠ 0} ⊆ (M : Set (ZMod p)) := fun u hu => by
              rw [Finset.mem_coe]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hfu0 => hu ?_⟩
              dsimp only [gψ, abelianDFT]
              rw [hfu0]
              simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
            exact (Set.ncard_le_ncard hsub M.finite_toSet).trans_eq (Set.ncard_coe_finset M)
          have htao_ψ := tao_prime_uncertainty hω hgψ_ne
          have hdft_eq_card : {v : ZMod p | zmodDFT ω gψ v ≠ 0}.ncard =
              (Finset.univ.filter fun v : ZMod p => abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := by
            have hs : {v : ZMod p | zmodDFT ω gψ v ≠ 0} =
                ((Finset.univ.filter fun v =>
                  abelianDFT ζ f (e_freq (v, ψ)) ≠ 0 : Finset _) : Set _) := by
              ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_univ, true_and, hdft_factor v ψ, gψ]
            rw [hs, Set.ncard_coe_finset]
          omega
        have htot_dft :
            Ψ.card * (p + 1 - m) ≤
              {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard := by
          have heq_tot : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
              ∑ ψ : ∀ t : Fin r, ZMod (ns' t),
                (Finset.univ.filter fun v : ZMod p =>
                  abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := by
            have hs : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0} =
                ((Finset.univ.filter fun ξ => abelianDFT ζ f ξ ≠ 0 : Finset _) : Set _) := by
              ext ξ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_univ, true_and]
            rw [hs, Set.ncard_coe_finset, Finset.card_filter, ← Equiv.sum_comp e_freq,
              Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [Finset.card_filter]
          rw [heq_tot]
          calc Ψ.card * (p + 1 - m) = ∑ _ ∈ Ψ, (p + 1 - m) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ ψ ∈ Ψ, (Finset.univ.filter fun v : ZMod p =>
                  abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card := Finset.sum_le_sum hfiber_lb
            _ ≤ ∑ ψ : ∀ t : Fin r, ZMod (ns' t),
                  (Finset.univ.filter fun v : ZMod p =>
                    abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ Ψ)
        have hstep := meshulamBound_step_le hp.two_le hd_pos hk1 (hprod_ns'.symm ▸ hnk.le)
          hm1 hmp hmk
        rw [hprod_ns'] at hstep
        exact hstep.trans ((Nat.mul_le_mul_right (p + 1 - m) hΨ_card).trans htot_dft))

/-- **Meshulam's uncertainty theorem — lower bound** (Meshulam, 2006; exact locator not verified
offline): for every finite abelian product `G = ∀ t : Fin r, ZMod (ns t)` of order `n = ∏ t, ns t`,
every `[Field K] [CharZero K]` with primitive `ns t`-th roots `ζ t`, and every nonzero `f : G → K`
with `|supp(f)| ≤ k`, `meshulamBound n k ≤ |supp(abelianDFT ζ f)|`. -/
theorem abelianDFT_support_ge_meshulamBound {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t))
    {f : (∀ t : Fin r, ZMod (ns t)) → K} (hf : f ≠ 0) {k : ℕ}
    (hk : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k) :
    meshulamBound (∏ t : Fin r, ns t) k ≤
      {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard :=
  abelianDFT_support_ge_meshulamBound_aux (∏ t : Fin r, ns t) r ns ζ hζ f hf k hk rfl

private theorem exists_min_image_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) : ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_insert_self a ∅, fun y hy => by
        rw [Finset.mem_singleton.mp hy]⟩
    · obtain ⟨x, hxs, hxmin⟩ := ih hne
      rcases le_total (f a) (f x) with hax | hxa
      · exact ⟨a, Finset.mem_insert_self a s, fun y hy =>
          (Finset.mem_insert.mp hy).elim (fun h => h ▸ le_rfl) (fun hys => hax.trans (hxmin y hys))⟩
      · exact ⟨x, Finset.mem_insert_of_mem hxs, fun y hy =>
          (Finset.mem_insert.mp hy).elim (fun h => h ▸ hxa) (hxmin y)⟩

private theorem exists_prime_step_minimizer {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ (d₁ p : ℕ), p.Prime ∧ 1 ≤ d₁ ∧ d₁ ≤ k ∧ k < p * d₁ ∧ p * d₁ ∣ n ∧
      meshulamBound n k = (n / (p * d₁)) * (p + 1 - k / d₁) := by
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := meshulamBound_attained_in_set hk1 hkn
  let S_strict : Finset (ℕ × ℕ) :=
    (meshulamSet n k).filter fun d => k < d.snd ∧ meshulamVal n k d = meshulamBound n k
  have hS_nonempty : S_strict.Nonempty := by
    rcases Finset.mem_filter.mp hd₀_mem with ⟨_, hd01, hd0k, hkd02, hd012, hd02n⟩
    rcases eq_or_lt_of_le hkd02 with hkd_eq | hkd_lt
    · have hk_dvd_n : k ∣ n := hkd_eq ▸ hd02n
      let q := n / k
      have hkq : k * q = n := Nat.mul_div_cancel' hk_dvd_n
      have hq2 : 2 ≤ q := by rcases q with _ | _ | q' <;> omega
      let p₀ := q.minFac
      have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
      have hp₀_dvd : p₀ ∣ q := Nat.minFac_dvd q
      have hp₀k_dvd : p₀ * k ∣ n := by
        obtain ⟨r, hr⟩ := hp₀_dvd
        exact ⟨r, by rw [← hkq, hr]; ring⟩
      have hkp₀k : k < p₀ * k := lt_mul_of_one_lt_left hk1 hp₀.one_lt
      have hmem_new := mem_meshulamSet_of_dvd (by omega) hk1 le_rfl hkp₀k.le
        (dvd_mul_left k p₀) hp₀k_dvd
      have hval_new : meshulamVal n k (k, p₀ * k) = meshulamBound n k := by
        rw [meshulamBound_dvd hk1 hk_dvd_n]
        dsimp only [meshulamVal]
        rw [Nat.mul_div_left p₀ hk1, Nat.div_self hk1, Nat.add_sub_cancel]
        obtain ⟨r, hr⟩ := hp₀_dvd
        have hn_eq : n = (p₀ * k) * r := by rw [← hkq, hr]; ring
        have hnk_eq : n / k = p₀ * r := by rw [← hkq, Nat.mul_div_right _ hk1, hr]
        conv_lhs => rw [hn_eq, Nat.mul_div_right _ (Nat.mul_pos hp₀.pos hk1)]
        rw [hnk_eq, mul_comm]
      exact ⟨(k, p₀ * k), Finset.mem_filter.mpr ⟨hmem_new, hkp₀k, hval_new⟩⟩
    · exact ⟨d₀, Finset.mem_filter.mpr ⟨hd₀_mem, hkd_lt, hd₀_eq.symm⟩⟩
  obtain ⟨d, hd_S, hd_min⟩ :=
    exists_min_image_finset S_strict hS_nonempty (fun x => x.snd / x.fst)
  rcases Finset.mem_filter.mp hd_S with ⟨hd_mem, hkd2, hd_val⟩
  rcases Finset.mem_filter.mp hd_mem with ⟨_, hd1, hdk, _, hd12, hd2n⟩
  let p := d.snd / d.fst
  have hp_mul : p * d.fst = d.snd := by rw [mul_comm]; exact Nat.mul_div_cancel' hd12
  have hp2 : 2 ≤ p := by
    have hlt : d.fst < p * d.fst := hp_mul.symm ▸ (hdk.trans_lt hkd2)
    rcases p with _ | _ | p' <;> omega
  have hp_prime : p.Prime := by
    by_contra hnp
    let a := p.minFac
    have ha_prime : a.Prime := Nat.minFac_prime (by omega)
    have ha_dvd : a ∣ p := Nat.minFac_dvd p
    let b := p / a
    have hab : a * b = p := Nat.mul_div_cancel' ha_dvd
    have ha2 : 2 ≤ a := ha_prime.two_le
    have hb2 : 2 ≤ b := by
      rcases b with _ | _ | b'
      · omega
      · exact absurd ((by omega : a = p) ▸ ha_prime) hnp
      · omega
    let d' := a * d.fst
    have hd'_pos : 0 < d' := Nat.mul_pos ha_prime.pos hd1
    have hd2_eq : d.snd = d' * b := by dsimp only [d']; rw [← hp_mul, ← hab]; ring
    have hd'_dvd_d2 : d' ∣ d.snd := ⟨b, hd2_eq⟩
    have hd'_dvd_n : d' ∣ n := dvd_trans hd'_dvd_d2 hd2n
    have hcontra_min : ∀ x ∈ meshulamSet n k, k < x.snd →
        meshulamVal n k x ≤ meshulamVal n k d → x.snd / x.fst < p → False := by
      intro x hx_mem hkx hval_le hquot_lt
      have hval_eq : meshulamVal n k x = meshulamBound n k :=
        le_antisymm (hval_le.trans_eq hd_val)
          (by rw [meshulamBound_eq_fold hk1 hkn]; exact fold_min_le_of_mem _ _ _ hx_mem)
      have hmin_le : p ≤ x.snd / x.fst := hd_min x (Finset.mem_filter.mpr ⟨hx_mem, hkx, hval_eq⟩)
      omega
    by_cases hkd' : k < d'
    · have hmem' := mem_meshulamSet_of_dvd (by omega) hd1 hdk hkd'.le
        (dvd_mul_left d.fst a) hd'_dvd_n
      have hval_le : meshulamVal n k (d.fst, d') ≤ meshulamVal n k d := by
        dsimp only [meshulamVal]
        have hnd' : n / d' = (n / d.snd) * b := by
          have hdu : d.snd * (n / d.snd) = n := Nat.mul_div_cancel' hd2n
          have hn_eq : n = d' * ((n / d.snd) * b) := by
            conv_lhs => rw [← hdu]
            conv_lhs => arg 1; rw [hd2_eq]
            ring
          conv_lhs => rw [hn_eq]
          exact Nat.mul_div_right _ hd'_pos
        rw [hnd', Nat.mul_div_left a hd1, mul_assoc]
        refine Nat.mul_le_mul_left (n / d.snd) ?_
        let qk := k / d.fst
        have hqk1 : 1 ≤ qk := Nat.div_pos hdk hd1
        have hqka : qk < a :=
          Nat.div_lt_of_lt_mul (by dsimp only [d'] at hkd'; rw [mul_comm]; exact hkd')
        have hap : a ≤ p := Nat.le_of_dvd (by omega) ha_dvd
        have hz : (((b * (a + 1 - qk) : ℕ) : ℤ)) ≤ (((p + 1 - qk : ℕ) : ℤ)) := by
          rw [Nat.cast_mul, Int.ofNat_sub (by omega : qk ≤ a + 1),
            Int.ofNat_sub (by omega : qk ≤ p + 1)]
          push_cast
          have hab_z : (a : ℤ) * b = p := by exact_mod_cast hab
          have hid : ((p : ℤ) + 1 - qk) - (b : ℤ) * ((a : ℤ) + 1 - qk) =
              ((b : ℤ) - 1) * ((qk : ℤ) - 1) := by rw [← hab_z]; ring
          exact sub_nonneg.mp (hid ▸ mul_nonneg (by omega) (by omega))
        exact Int.ofNat_le.mp hz
      exact hcontra_min (d.fst, d') hmem' hkd' hval_le (by
        dsimp only; rw [Nat.mul_div_left a hd1]
        exact hab ▸ lt_mul_of_one_lt_right ha_prime.pos (by omega : 1 < b))
    · push Not at hkd'
      have hmem' := mem_meshulamSet_of_dvd (by omega) hd'_pos hkd' hkd2.le hd'_dvd_d2 hd2n
      have hd2_d' : d.snd / d' = b := by rw [hd2_eq, Nat.mul_div_right _ hd'_pos]
      have hval_le : meshulamVal n k (d', d.snd) ≤ meshulamVal n k d := by
        dsimp only [meshulamVal]
        rw [hd2_d']
        refine Nat.mul_le_mul_left (n / d.snd) ?_
        let qk := k / d.fst
        let q' := k / d'
        have hq'_eq : q' = qk / a := by
          dsimp only [q', qk, d']; rw [Nat.div_div_eq_div_mul, mul_comm d.fst a]
        let ρ := qk % a
        have hdiv_qk : a * q' + ρ = qk := hq'_eq ▸ Nat.div_add_mod qk a
        have hρ_lt : ρ < a := Nat.mod_lt qk ha_prime.pos
        have hq'_lt_b : q' < b := Nat.div_lt_of_lt_mul (by rw [← hd2_eq]; exact hkd2)
        have hqk_lt_p : qk < p := Nat.div_lt_of_lt_mul (by rw [mul_comm, hp_mul]; exact hkd2)
        have hz : (((b + 1 - q' : ℕ) : ℤ)) ≤ (((p + 1 - qk : ℕ) : ℤ)) := by
          rw [Int.ofNat_sub (by omega : q' ≤ b + 1), Int.ofNat_sub (by omega : qk ≤ p + 1)]
          push_cast
          have hab_z : (a : ℤ) * b = p := by exact_mod_cast hab
          have hdiv_z : (a : ℤ) * q' + ρ = qk := by exact_mod_cast hdiv_qk
          have hprod : ((a : ℤ) - 1) * 1 ≤ ((a : ℤ) - 1) * ((b : ℤ) - q') :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          have hid : ((p : ℤ) + 1 - qk) - ((b : ℤ) + 1 - q') =
              ((a : ℤ) - 1) * ((b : ℤ) - q') - ρ := by rw [← hab_z, ← hdiv_z]; ring
          linarith only [hid, hprod, (by omega : (ρ : ℤ) ≤ (a : ℤ) - 1)]
        exact Int.ofNat_le.mp hz
      exact hcontra_min (d', d.snd) hmem' hkd2 hval_le (by
        dsimp only; rw [hd2_d']
        exact hab ▸ lt_mul_of_one_lt_left (by omega : 0 < b) ha_prime.one_lt)
  refine ⟨d.fst, p, hp_prime, hd1, hdk, hp_mul.symm ▸ hkd2, hp_mul.symm ▸ hd2n,
    hd_val.symm.trans ?_⟩
  dsimp only [meshulamVal]
  rw [← hp_mul, Nat.mul_div_left p hd1]

private theorem peel_dvd_prod {r : ℕ} (ms : Fin r → ℕ) (hms : ∀ t, 0 < ms t) {m : ℕ}
    (hm_pos : 0 < m) (hdvd : m ∣ ∏ t : Fin r, ms t) :
    ∃ ds : Fin r → ℕ, (∀ t, 1 ≤ ds t ∧ ds t ∣ ms t) ∧ ∏ t : Fin r, ds t = m := by
  induction r generalizing m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hdvd
    exact ⟨Fin.elim0, fun t => Fin.elim0 t, by rw [Finset.univ_eq_empty, Finset.prod_empty, hm1]⟩
  | succ r ih =>
    rw [Fin.prod_univ_succ] at hdvd
    let g := Nat.gcd m (ms 0)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (ms 0) hm_pos
    have hg_m : g ∣ m := Nat.gcd_dvd_left m (ms 0)
    have hg_ms0 : g ∣ ms 0 := Nat.gcd_dvd_right m (ms 0)
    let m' := m / g
    have hgm' : g * m' = m := Nat.mul_div_cancel' hg_m
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | hp0
      · exfalso; change m' = 0 at h0; rw [h0, mul_zero] at hgm'; omega
      · exact hp0
    have hcop : Nat.Coprime m' (ms 0 / g) := by
      have hc := Nat.coprime_div_gcd_div_gcd hg_pos
      exact hc
    have hm'_dvd : m' ∣ ∏ i : Fin r, ms i.succ := by
      obtain ⟨c, hc⟩ := hdvd
      have hms0_eq : g * (ms 0 / g) = ms 0 := Nat.mul_div_cancel' hg_ms0
      have hmul_eq : g * ((ms 0 / g) * ∏ i : Fin r, ms i.succ) = g * (m' * c) := by
        calc g * ((ms 0 / g) * ∏ i : Fin r, ms i.succ)
            = (g * (ms 0 / g)) * ∏ i : Fin r, ms i.succ := by ring
          _ = ms 0 * ∏ i : Fin r, ms i.succ := by rw [hms0_eq]
          _ = m * c := hc
          _ = (g * m') * c := by rw [hgm']
          _ = g * (m' * c) := by ring
      have hdvd_prod : m' ∣ (ms 0 / g) * ∏ i : Fin r, ms i.succ :=
        ⟨c, Nat.mul_left_cancel hg_pos hmul_eq⟩
      exact hcop.dvd_of_dvd_mul_left hdvd_prod
    obtain ⟨ds', hds', hprod'⟩ := ih (fun i => ms i.succ) (fun i => hms i.succ) hm'_pos hm'_dvd
    refine ⟨Fin.cons g ds', fun t => Fin.cases ⟨hg_pos, hg_ms0⟩ hds' t, ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hprod', hgm']

private theorem peel_prime_step_prod {r : ℕ} (ns : Fin r → ℕ) (hns : ∀ t, 0 < ns t)
    {p d₁ : ℕ} (hp : p.Prime) (hd₁ : 1 ≤ d₁) (hdvd : p * d₁ ∣ ∏ t : Fin r, ns t) :
    ∃ (t₀ : Fin r) (ds : Fin r → ℕ),
      (∀ t, 1 ≤ ds t ∧ ds t ∣ ns t) ∧ (∏ t : Fin r, ds t = d₁) ∧ p * ds t₀ ∣ ns t₀ := by
  induction r generalizing d₁ with
  | zero =>
    exfalso
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hdvd
    have h1 : p * d₁ ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    have hp2 := hp.two_le
    nlinarith
  | succ r ih =>
    rw [Fin.prod_univ_succ] at hdvd
    let g₂ := Nat.gcd (p * d₁) (ns 0)
    let g₁ := Nat.gcd d₁ (ns 0)
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left (ns 0) hd₁
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_right (p * d₁) (hns 0)
    have hg₁_dvd_d₁ : g₁ ∣ d₁ := Nat.gcd_dvd_left d₁ (ns 0)
    have hg₁_dvd_ns0 : g₁ ∣ ns 0 := Nat.gcd_dvd_right d₁ (ns 0)
    have hg₁_dvd_g₂ : g₁ ∣ g₂ :=
      Nat.dvd_gcd (dvd_trans hg₁_dvd_d₁ (dvd_mul_left d₁ p)) hg₁_dvd_ns0
    have hg₂_dvd_pg₁ : g₂ ∣ p * g₁ := by
      have h1 : g₂ ∣ p * d₁ := Nat.gcd_dvd_left (p * d₁) (ns 0)
      have h2 : g₂ ∣ p * ns 0 :=
        dvd_trans (Nat.gcd_dvd_right (p * d₁) (ns 0)) (dvd_mul_left (ns 0) p)
      have h3 := Nat.dvd_gcd h1 h2
      rwa [Nat.gcd_mul_left] at h3
    have hq_dvd_p : g₂ / g₁ ∣ p := by
      obtain ⟨c, hc⟩ := hg₂_dvd_pg₁
      let q12 := g₂ / g₁
      have hg₁₂ : g₁ * q12 = g₂ := Nat.mul_div_cancel' hg₁_dvd_g₂
      refine ⟨c, ?_⟩
      apply Nat.mul_left_cancel hg₁_pos
      change g₁ * p = g₁ * (q12 * c)
      calc g₁ * p = p * g₁ := mul_comm g₁ p
        _ = g₂ * c := hc
        _ = g₁ * (q12 * c) := by rw [← hg₁₂]; ring
    have hcop₂ : Nat.Coprime ((p * d₁) / g₂) (ns 0 / g₂) :=
      Nat.coprime_div_gcd_div_gcd hg₂_pos
    have htail_dvd₂ : (p * d₁) / g₂ ∣ ∏ i : Fin r, ns i.succ := by
      obtain ⟨c, hc⟩ := hdvd
      let qpd := (p * d₁) / g₂
      have hpd_eq : g₂ * qpd = p * d₁ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left (p * d₁) (ns 0))
      have hns0_eq : g₂ * (ns 0 / g₂) = ns 0 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right (p * d₁) (ns 0))
      have hmul_eq : g₂ * ((ns 0 / g₂) * ∏ i : Fin r, ns i.succ) =
          g₂ * (qpd * c) := by
        calc g₂ * ((ns 0 / g₂) * ∏ i : Fin r, ns i.succ)
            = ns 0 * ∏ i : Fin r, ns i.succ := by rw [← mul_assoc, hns0_eq]
          _ = (p * d₁) * c := hc
          _ = g₂ * (qpd * c) := by rw [← hpd_eq]; ring
      exact hcop₂.dvd_of_dvd_mul_left ⟨c, Nat.mul_left_cancel hg₂_pos hmul_eq⟩
    rcases hp.eq_one_or_self_of_dvd (g₂ / g₁) hq_dvd_p with hq1 | hqp
    · have hg₂_eq : g₂ = g₁ := by
        have h1 := Nat.mul_div_cancel' hg₁_dvd_g₂
        rw [hq1, mul_one] at h1
        exact h1.symm
      let d₁' := d₁ / g₁
      have hd₁'_eq : g₁ * d₁' = d₁ := Nat.mul_div_cancel' hg₁_dvd_d₁
      have hd₁'_pos : 1 ≤ d₁' := by
        rcases Nat.eq_zero_or_pos d₁' with h0 | hp0
        · exfalso; change d₁' = 0 at h0; rw [h0, mul_zero] at hd₁'_eq; omega
        · exact hp0
      have hdiv_eq : (p * d₁) / g₂ = p * d₁' := by
        rw [hg₂_eq]
        have h1 : p * d₁ = g₁ * (p * d₁') := by rw [← hd₁'_eq]; ring
        rw [h1, Nat.mul_div_right _ hg₁_pos]
      rw [hdiv_eq] at htail_dvd₂
      obtain ⟨t₀', ds', hds', hprod', hpt₀'⟩ :=
        ih (fun i => ns i.succ) (fun i => hns i.succ) hd₁'_pos htail_dvd₂
      refine ⟨t₀'.succ, Fin.cons g₁ ds', fun t => Fin.cases ⟨hg₁_pos, hg₁_dvd_ns0⟩ hds' t,
        ?_, by simpa only [Fin.cons_succ] using hpt₀'⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hprod', hd₁'_eq]
    · have hg₂_eq : g₂ = p * g₁ := by
        have h1 := Nat.mul_div_cancel' hg₁_dvd_g₂
        rw [hqp, mul_comm] at h1
        exact h1.symm
      let d₁' := d₁ / g₁
      have hd₁'_eq : g₁ * d₁' = d₁ := Nat.mul_div_cancel' hg₁_dvd_d₁
      have hd₁'_pos : 0 < d₁' := by
        rcases Nat.eq_zero_or_pos d₁' with h0 | hp0
        · exfalso; change d₁' = 0 at h0; rw [h0, mul_zero] at hd₁'_eq; omega
        · exact hp0
      have hdiv_eq : (p * d₁) / g₂ = d₁' := by
        rw [hg₂_eq]
        have h1 : p * d₁ = (p * g₁) * d₁' := by rw [← hd₁'_eq]; ring
        rw [h1, Nat.mul_div_right _ (Nat.mul_pos hp.pos hg₁_pos)]
      rw [hdiv_eq] at htail_dvd₂
      obtain ⟨ds', hds', hprod'⟩ :=
        peel_dvd_prod (fun i => ns i.succ) (fun i => hns i.succ) hd₁'_pos htail_dvd₂
      refine ⟨0, Fin.cons g₁ ds', fun t => Fin.cases ⟨hg₁_pos, hg₁_dvd_ns0⟩ hds' t, ?_, ?_⟩
      · rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hprod', hd₁'_eq]
      · simp only [Fin.cons_zero, ← hg₂_eq]
        exact Nat.gcd_dvd_right (p * d₁) (ns 0)

private theorem card_image_range_zmod {p m : ℕ} (hm : m ≤ p) :
    ((Finset.range m).image (Nat.cast : ℕ → ZMod p)).card = m := by
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
    have ha' : a < p := (Finset.mem_range.mp ha).trans_le hm
    have hb' : b < p := (Finset.mem_range.mp hb).trans_le hm
    simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using
      congrArg ZMod.val hab), Finset.card_range]

private theorem mem_image_range_zmod_iff {p m : ℕ} [NeZero p] (hm : m ≤ p) (q : ℕ) :
    (q : ZMod p) ∈ (Finset.range m).image (Nat.cast : ℕ → ZMod p) ↔ q % p < m := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨a, ham, haq⟩ => ?_, fun hlt => ⟨q % p, hlt, ?_⟩⟩
  · have hap : a < p := ham.trans_le hm
    have hv := congrArg ZMod.val haq
    rw [ZMod.val_natCast_of_lt hap, ZMod.val_natCast] at hv
    omega
  · apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt (hlt.trans_le hm), ZMod.val_natCast]

private theorem zmod_filter_dvd_eq_image {N s m : ℕ} [NeZero N] (hs : 0 < s) (hsm : s * m = N) :
    let emb : Fin m → ZMod N := fun q => ((s * q.val : ℕ) : ZMod N)
    (∀ q : Fin m, s * q.val < N) ∧
    Function.Injective emb ∧
    (Finset.univ.filter fun z : ZMod N => s ∣ z.val) = Finset.univ.image emb := by
  intro emb
  have hlt : ∀ q : Fin m, s * q.val < N := fun q =>
    hsm ▸ Nat.mul_lt_mul_of_pos_left q.isLt hs
  have hinj : Function.Injective emb := fun q₁ q₂ heq => by
    have hv := congrArg ZMod.val heq
    dsimp only [emb] at hv
    rw [ZMod.val_natCast_of_lt (hlt q₁), ZMod.val_natCast_of_lt (hlt q₂)] at hv
    exact Fin.ext (Nat.mul_left_cancel hs hv)
  refine ⟨hlt, hinj, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
  · have hq_lt : q < m := Nat.lt_of_mul_lt_mul_left (by rw [← hq, hsm]; exact z.val_lt)
    exact ⟨⟨q, hq_lt⟩, by dsimp only [emb]; rw [← hq, ZMod.natCast_zmod_val]⟩
  · rw [← hq]; dsimp only [emb]
    rw [ZMod.val_natCast_of_lt (hlt q)]
    exact dvd_mul_right s q.val

private theorem zmod_filter_dvd_mod_eq_image {N s p u_max v_max : ℕ} [NeZero N]
    (hs : 0 < s) (hp : 0 < p) (hv : v_max ≤ p) (hN : s * (p * u_max) = N) :
    let emb : Fin u_max × Fin v_max → ZMod N :=
      fun uv => ((s * (p * uv.fst.val + uv.snd.val) : ℕ) : ZMod N)
    (∀ uv : Fin u_max × Fin v_max, s * (p * uv.fst.val + uv.snd.val) < N) ∧
    Function.Injective emb ∧
    (Finset.univ.filter fun z : ZMod N => s ∣ z.val ∧ (z.val / s) % p < v_max) =
      Finset.univ.image emb := by
  intro emb
  have hlt : ∀ uv : Fin u_max × Fin v_max, s * (p * uv.fst.val + uv.snd.val) < N := fun uv => by
    have hv_p : uv.snd.val < p := uv.snd.isLt.trans_le hv
    have h1 : p * uv.fst.val + uv.snd.val < p * u_max := by
      calc p * uv.fst.val + uv.snd.val < p * (uv.fst.val + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ p * u_max := Nat.mul_le_mul_left p uv.fst.isLt
    exact hN ▸ Nat.mul_lt_mul_of_pos_left h1 hs
  have hinj : Function.Injective emb := fun uv₁ uv₂ heq => by
    have hv' := congrArg ZMod.val heq
    dsimp only [emb] at hv'
    rw [ZMod.val_natCast_of_lt (hlt uv₁), ZMod.val_natCast_of_lt (hlt uv₂)] at hv'
    have hp_eq := Nat.mul_left_cancel hs hv'
    have hv1 : uv₁.snd.val < p := uv₁.snd.isLt.trans_le hv
    have hv2 : uv₂.snd.val < p := uv₂.snd.isLt.trans_le hv
    have hdiv := congrArg (· / p) hp_eq
    rw [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hv1), add_zero,
      Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr hv2), add_zero] at hdiv
    have hmod := congrArg (· % p) hp_eq
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mul_add_mod, Nat.mod_eq_of_lt hv2] at hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  refine ⟨hlt, hinj, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨⟨q, hq⟩, hmod⟩ => ?_, fun ⟨uv, huv⟩ => ?_⟩
  · have hq_div : z.val / s = q := by rw [hq, Nat.mul_div_right _ hs]
    rw [hq_div] at hmod
    have hq_lt : q < p * u_max := Nat.lt_of_mul_lt_mul_left (by rw [← hq, hN]; exact z.val_lt)
    have hu_lt : q / p < u_max := Nat.div_lt_of_lt_mul (mul_comm p u_max ▸ hq_lt)
    refine ⟨(⟨q / p, hu_lt⟩, ⟨q % p, hmod⟩), ?_⟩
    dsimp only [emb]
    rw [Nat.div_add_mod, ← hq, ZMod.natCast_zmod_val]
  · rw [← huv]; dsimp only [emb]
    rw [ZMod.val_natCast_of_lt (hlt uv)]
    refine ⟨dvd_mul_right s _, ?_⟩
    rw [Nat.mul_div_right _ hs, Nat.mul_add_mod, Nat.mod_eq_of_lt (uv.snd.isLt.trans_le hv)]
    exact uv.snd.isLt

private theorem ncard_prod_ne_zero_of_dvd {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)]
    {K : Type*} [Field K] [DecidableEq K] (t₀ : Fin r) (g : ∀ t : Fin r, ZMod (ns t) → K)
    (s m : Fin r → ℕ)
    (hother : ∀ t ≠ t₀, ∀ z : ZMod (ns t), g t z ≠ 0 ↔ s t ∣ z.val)
    (hs_pos : ∀ t ≠ t₀, 0 < s t) (hsm : ∀ t ≠ t₀, s t * m t = ns t) :
    {x : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, g t (x t)) ≠ 0}.ncard =
      (Finset.univ.filter fun z : ZMod (ns t₀) => g t₀ z ≠ 0).card *
        ∏ t ∈ Finset.univ.erase t₀, m t := by
  have hs : {x : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, g t (x t)) ≠ 0} =
      ((Finset.univ.filter fun x : ∀ t : Fin r, ZMod (ns t) =>
        (∏ t : Fin r, g t (x t)) ≠ 0 : Finset _) : Set _) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [hs, Set.ncard_coe_finset]
  have hpi : (Finset.univ.filter fun x : ∀ t : Fin r, ZMod (ns t) =>
        (∏ t : Fin r, g t (x t)) ≠ 0) =
      Fintype.piFinset fun t => Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.prod_ne_zero_iff, true_imp_iff]
  rw [hpi, Fintype.card_piFinset, (Finset.mul_prod_erase Finset.univ
    (fun t => (Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0).card)
    (Finset.mem_univ t₀)).symm]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
  have hiff : (Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0) =
      Finset.univ.filter fun z : ZMod (ns t) => s t ∣ z.val := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hother t hne z]
  obtain ⟨_, hinj, himg⟩ := zmod_filter_dvd_eq_image (N := ns t) (hs_pos t hne) (hsm t hne)
  rw [hiff, himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- **Meshulam's uncertainty theorem — exact attainment** (Meshulam, 2006; exact locator not
verified offline): for every finite abelian product `G = ∀ t : Fin r, ZMod (ns t)` of order
`n = ∏ t, ns t` and every `1 ≤ k ≤ n`, there exists a nonzero `f : G → K` with `|supp(f)| ≤ k` and
exact equality `|supp(abelianDFT ζ f)| = meshulamBound n k`. -/
theorem exists_abelianDFT_support_eq_meshulamBound {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ ∏ t : Fin r, ns t) :
    ∃ f : (∀ t : Fin r, ZMod (ns t)) → K,
      f ≠ 0 ∧ {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k ∧
      {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
        meshulamBound (∏ t : Fin r, ns t) k := by
  classical
  let n := ∏ t : Fin r, ns t
  rcases eq_or_lt_of_le hkn with hk_eq | hlt
  · let f : (∀ t : Fin r, ZMod (ns t)) → K := fun _ => 1
    have hf_ne : f ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
    have hsupp_le : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k := by
      calc {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard
          ≤ Nat.card (∀ t : Fin r, ZMod (ns t)) := Set.ncard_le_card _
        _ = Fintype.card (∀ t : Fin r, ZMod (ns t)) := Nat.card_eq_fintype_card
        _ = n := by simp only [Fintype.card_pi, ZMod.card, n]
        _ = k := hk_eq.symm
    have hmb1 : meshulamBound n k = 1 := by
      dsimp only [n]
      rw [← hk_eq]
      have h0 : ¬ (k = 0 ∨ k = 0) := by omega
      simp only [meshulamBound, h0, le_refl, ↓reduceIte]
    have hdft_f : ∀ ξ : ∀ t : Fin r, ZMod (ns t), abelianDFT ζ f ξ ≠ 0 ↔ ξ = 0 := fun ξ => by
      have heval : abelianDFT ζ f ξ =
          ∏ t : Fin r, ∑ z : ZMod (ns t), (ζ t ^ (ξ t).val) ^ z.val := by
        dsimp only [abelianDFT, f]
        simp_rw [one_mul]
        rw [← prod_sum_zmod_group r ns]
        refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun t _ => ?_
        rw [← pow_mul, mul_comm (ξ t).val (x t).val]
      rw [heval]
      by_cases hξ0 : ξ = 0
      · subst hξ0
        simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, one_pow, Finset.sum_const,
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, iff_true]
        exact Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (NeZero.ne (ns t))
      · simp only [hξ0, iff_false, not_not]
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, ξ t₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hξ0 (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
        rw [← Equiv.sum_comp (finEquivZMod (ns t₀))]
        have hval : ∀ i : Fin (ns t₀),
            (ζ t₀ ^ (ξ t₀).val) ^ (finEquivZMod (ns t₀) i).val =
              (ζ t₀ ^ (ξ t₀).val) ^ i.val := fun i => by
          simp only [finEquivZMod, Equiv.coe_fn_mk, ZMod.val_natCast_of_lt i.isLt]
        simp_rw [hval]
        rw [Fin.sum_univ_eq_sum_range (fun s => (ζ t₀ ^ (ξ t₀).val) ^ s) (ns t₀)]
        refine geom_sum_eq_zero_of_pow_eq_one ?_ ?_
        · rw [← pow_mul, mul_comm, pow_mul, (hζ t₀).pow_eq_one, one_pow]
        · have hpos : (ξ t₀).val ≠ 0 := fun hv0 => ht₀ ((ZMod.val_eq_zero (ξ t₀)).mp hv0)
          exact (hζ t₀).pow_ne_one_of_pos_of_lt hpos (ξ t₀).val_lt
    have hsupp_dft : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0} = {0} := by
      ext ξ; simp only [Set.mem_ofPred_eq, hdft_f ξ, Set.mem_singleton_iff]
    refine ⟨f, hf_ne, hsupp_le, ?_⟩
    rw [hsupp_dft, Set.ncard_singleton, hmb1]
  · obtain ⟨d₁, p, hp, hd₁, hd₁k, hkp_d₁, hpd₁_dvd, hmb_eq⟩ :=
      exists_prime_step_minimizer hk1 hlt
    obtain ⟨t₀, ds, hds, hds_prod, hpt₀_dvd⟩ :=
      peel_prime_step_prod ns (fun t => NeZero.pos (ns t)) hp hd₁ hpd₁_dvd
    have : Fact p.Prime := ⟨hp⟩
    let c := k / d₁
    have hc1 : 1 ≤ c := Nat.div_pos hd₁k hd₁
    have hcp : c < p := Nat.div_lt_of_lt_mul (mul_comm p d₁ ▸ hkp_d₁)
    let A : Finset (ZMod p) := (Finset.range c).image Nat.cast
    let B : Finset (ZMod p) := (Finset.range (p + 1 - c)).image Nat.cast
    have hA_card : A.card = c := card_image_range_zmod hcp.le
    have hB_card : B.card = p + 1 - c := card_image_range_zmod (by omega)
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hAB_card : A.card + B.card = p + 1 := by omega
    let a₀ := ns t₀ / (p * ds t₀)
    have ha₀_mul : (p * ds t₀) * a₀ = ns t₀ := Nat.mul_div_cancel' hpt₀_dvd
    have ha₀_pos : 0 < a₀ := by
      rcases Nat.eq_zero_or_pos a₀ with h0 | hp0
      · exfalso; change a₀ = 0 at h0; rw [h0, mul_zero] at ha₀_mul
        exact NeZero.ne (ns t₀) ha₀_mul.symm
      · exact hp0
    let ω : K := ζ t₀ ^ (ds t₀ * a₀)
    have hω_prim : IsPrimitiveRoot ω p :=
      (hζ t₀).pow (NeZero.pos (ns t₀)) (by rw [← ha₀_mul]; ring)
    obtain ⟨h, hhA, hhB, _⟩ :=
      tao_exists_exact_support_and_unique hω_prim hA_ne hB_ne hAB_card
    let step : Fin r → ℕ := fun t => ns t / ds t
    have hstep_mul : ∀ t : Fin r, step t * ds t = ns t := fun t =>
      Nat.div_mul_cancel (hds t).right
    have hstep_pos : ∀ t : Fin r, 0 < step t := fun t => by
      rcases Nat.eq_zero_or_pos (step t) with h0 | hp0
      · exfalso; have hm := hstep_mul t; rw [h0, zero_mul] at hm; exact NeZero.ne (ns t) hm.symm
      · exact hp0
    let factor_t : ∀ t : Fin r, ZMod (ns t) → K := fun t z =>
      if t = t₀ then
        if a₀ ∣ z.val then h (((z.val / a₀ : ℕ) : ZMod p)) else 0
      else
        if step t ∣ z.val then 1 else 0
    let f : (∀ t : Fin r, ZMod (ns t)) → K := fun x => ∏ t : Fin r, factor_t t (x t)
    have hcard_t₀_supp :
        (Finset.univ.filter fun z : ZMod (ns t₀) => factor_t t₀ z ≠ 0).card = ds t₀ * c := by
      obtain ⟨_, hinj₀, himg₀⟩ := zmod_filter_dvd_mod_eq_image (N := ns t₀) ha₀_pos hp.pos hcp.le
        (mul_comm _ a₀ ▸ ha₀_mul)
      have hfil : (Finset.univ.filter fun z : ZMod (ns t₀) => factor_t t₀ z ≠ 0) =
          Finset.univ.filter fun z : ZMod (ns t₀) => a₀ ∣ z.val ∧ (z.val / a₀) % p < c := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, factor_t, ↓reduceIte]
        by_cases ha : a₀ ∣ z.val
        · simp only [ha, ↓reduceIte, true_and, hhA, A, mem_image_range_zmod_iff hcp.le]
        · simp only [ha, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      rw [hfil, himg₀, Finset.card_image_of_injective _ hinj₀, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hsupp_f_card : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard = c * d₁ := by
      have hother_f : ∀ t ≠ t₀, ∀ z : ZMod (ns t), factor_t t z ≠ 0 ↔ step t ∣ z.val :=
        fun t hne z => by
          simp only [factor_t, hne, ↓reduceIte]
          by_cases hd : step t ∣ z.val <;>
            simp only [hd, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
      rw [show {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0} =
          {x : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, factor_t t (x t)) ≠ 0} from rfl,
        ncard_prod_ne_zero_of_dvd t₀ factor_t step ds hother_f (fun t _ => hstep_pos t)
          (fun t _ => hstep_mul t), hcard_t₀_supp]
      have hprod_ds := Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ t₀)
      calc (ds t₀ * c) * ∏ t ∈ Finset.univ.erase t₀, ds t
          = c * (ds t₀ * ∏ t ∈ Finset.univ.erase t₀, ds t) := by ring
        _ = c * d₁ := by rw [hprod_ds, hds_prod]
    have hf_ne : f ≠ 0 := by
      intro hf0
      have hc0 : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard = 0 := by
        simp only [hf0, Pi.zero_apply, ne_eq, not_true_eq_false, Set.ofPred_false, Set.ncard_empty]
      have hcd_pos : 0 < c * d₁ := Nat.mul_pos hc1 hd₁
      omega
    have hcd_le_k : c * d₁ ≤ k := by rw [mul_comm]; exact Nat.mul_div_le k d₁
    let dft_coord : ∀ t : Fin r, ZMod (ns t) → K := fun t ξt =>
      ∑ z : ZMod (ns t), factor_t t z * ζ t ^ (z.val * ξt.val)
    have hdft_prod : ∀ ξ : ∀ t : Fin r, ZMod (ns t),
        abelianDFT ζ f ξ = ∏ t : Fin r, dft_coord t (ξ t) := fun ξ => by
      dsimp only [abelianDFT, f, dft_coord]
      simp_rw [← Finset.prod_mul_distrib]
      exact prod_sum_zmod_group r ns (fun t z => factor_t t z * ζ t ^ (z.val * (ξ t).val))
    have hdft_other_iff : ∀ t : Fin r, t ≠ t₀ → ∀ ξt : ZMod (ns t),
        dft_coord t ξt ≠ 0 ↔ ds t ∣ ξt.val := by
      intro t hne ξt
      dsimp only [dft_coord]
      have hfac_ne : ∀ z : ZMod (ns t), factor_t t z = if step t ∣ z.val then 1 else 0 :=
        fun z => by simp only [factor_t, hne, ↓reduceIte]
      simp_rw [hfac_ne]
      obtain ⟨hlt_s, hinj_s, himg_s⟩ :=
        zmod_filter_dvd_eq_image (N := ns t) (hstep_pos t) (hstep_mul t)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z => step t ∣ z.val))
        (fun z _ hz => by
          have hnd : ¬ (step t ∣ z.val) :=
            fun hd => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd⟩)
          simp only [hnd, ↓reduceIte, zero_mul])]
      rw [himg_s, Finset.sum_image fun q₁ _ q₂ _ h => hinj_s h]
      let μ : K := (ζ t ^ step t) ^ ξt.val
      have hμ_prim : IsPrimitiveRoot (ζ t ^ step t) (ds t) :=
        (hζ t).pow (NeZero.pos (ns t)) (mul_comm (step t) (ds t) ▸ (hstep_mul t).symm)
      have hterm_s : ∀ q : Fin (ds t),
          (if step t ∣ (((step t * q.val : ℕ) : ZMod (ns t))).val then (1 : K) else 0) *
            ζ t ^ ((((step t * q.val : ℕ) : ZMod (ns t))).val * ξt.val) = μ ^ q.val := fun q => by
        dsimp only [μ]
        rw [ZMod.val_natCast_of_lt (hlt_s q)]
        simp only [dvd_mul_right (step t) q.val, ↓reduceIte, one_mul]
        rw [← pow_mul, ← pow_mul, mul_assoc, mul_comm q.val ξt.val]
      simp_rw [hterm_s]
      rw [Fin.sum_univ_eq_sum_range (fun q => μ ^ q) (ds t)]
      by_cases hdvd_ξ : ds t ∣ ξt.val
      · simp only [hdvd_ξ, iff_true]
        have hμ1 : μ = 1 := (hμ_prim.pow_eq_one_iff_dvd ξt.val).mpr hdvd_ξ
        simp only [hμ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact Nat.cast_ne_zero.mpr (by have := (hds t).left; omega)
      · simp only [hdvd_ξ, iff_false, not_not]
        have hμ_ne1 : μ ≠ 1 := fun h1 => hdvd_ξ ((hμ_prim.pow_eq_one_iff_dvd ξt.val).mp h1)
        have hμ_pow : μ ^ ds t = 1 := by
          dsimp only [μ]; rw [← pow_mul, mul_comm, pow_mul, hμ_prim.pow_eq_one, one_pow]
        exact geom_sum_eq_zero_of_pow_eq_one hμ_pow hμ_ne1
    have hcard_t₀_dft :
        (Finset.univ.filter fun ξt : ZMod (ns t₀) => dft_coord t₀ ξt ≠ 0).card =
          a₀ * (p + 1 - c) := by
      have hdft_t₀_eval : ∀ ξt : ZMod (ns t₀),
          dft_coord t₀ ξt =
            if ds t₀ ∣ ξt.val then
              (ds t₀ : K) * zmodDFT ω h (((ξt.val / ds t₀ : ℕ) : ZMod p))
            else 0 := by
        intro ξt
        dsimp only [dft_coord, factor_t]
        simp only [↓reduceIte]
        obtain ⟨hlt_uv, hinj_uv, himg_uv⟩ :=
          zmod_filter_dvd_mod_eq_image (N := ns t₀) ha₀_pos hp.pos le_rfl
            (mul_comm _ a₀ ▸ ha₀_mul)
        have himg_a₀ : (Finset.univ.filter fun z : ZMod (ns t₀) => a₀ ∣ z.val) =
            Finset.univ.image fun uv : Fin (ds t₀) × Fin p =>
              ((a₀ * (p * uv.fst.val + uv.snd.val) : ℕ) : ZMod (ns t₀)) := by
          rw [← himg_uv]
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_lt _ hp.pos, and_true]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z => a₀ ∣ z.val))
          (fun z _ hz => by
            have hnd : ¬ (a₀ ∣ z.val) :=
              fun hd => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd⟩)
            simp only [hnd, ↓reduceIte, zero_mul])]
        rw [himg_a₀, Finset.sum_image (fun uv₁ _ uv₂ _ heq => hinj_uv heq), Fintype.sum_prod_type]
        let μ₀ : K := (ζ t₀ ^ (a₀ * p)) ^ ξt.val
        have hμ₀_prim : IsPrimitiveRoot (ζ t₀ ^ (a₀ * p)) (ds t₀) :=
          (hζ t₀).pow (NeZero.pos (ns t₀)) (by rw [← ha₀_mul]; ring)
        have hsplit_uv : ∀ u : Fin (ds t₀),
            (∑ v : Fin p,
              (if a₀ ∣ (((a₀ * (p * u.val + v.val) : ℕ) : ZMod (ns t₀))).val then
                h (((((a₀ * (p * u.val + v.val) : ℕ) : ZMod (ns t₀))).val / a₀ : ℕ) : ZMod p)
               else 0) *
                ζ t₀ ^ ((((a₀ * (p * u.val + v.val) : ℕ) : ZMod (ns t₀))).val * ξt.val)) =
            μ₀ ^ u.val * ∑ v : Fin p, h (v.val : ZMod p) * ζ t₀ ^ (a₀ * v.val * ξt.val) :=
          fun u => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            dsimp only [μ₀]
            rw [ZMod.val_natCast_of_lt (hlt_uv (u, v))]
            simp only [dvd_mul_right a₀ _, ↓reduceIte, Nat.mul_div_right _ ha₀_pos]
            have hz_mod : (((p * u.val + v.val : ℕ) : ZMod p)) = (v.val : ZMod p) := by
              push_cast; simp only [ZMod.natCast_self, zero_mul, zero_add]
            rw [hz_mod]
            have hexp : a₀ * (p * u.val + v.val) * ξt.val =
                (a₀ * p) * ξt.val * u.val + a₀ * v.val * ξt.val := by ring
            rw [hexp, pow_add, ← pow_mul, ← pow_mul]
            ring
        simp_rw [hsplit_uv, ← Finset.sum_mul]
        rw [Fin.sum_univ_eq_sum_range (fun u => μ₀ ^ u) (ds t₀)]
        by_cases hdvd_ξ : ds t₀ ∣ ξt.val
        · simp only [hdvd_ξ, ↓reduceIte]
          have hμ₀_1 : μ₀ = 1 := (hμ₀_prim.pow_eq_one_iff_dvd ξt.val).mpr hdvd_ξ
          simp only [hμ₀_1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          congr 1
          let qξ := ξt.val / ds t₀
          have hqξ : ds t₀ * qξ = ξt.val := Nat.mul_div_cancel' hdvd_ξ
          dsimp only [zmodDFT]
          rw [← Equiv.sum_comp (finEquivZMod p)]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [finEquivZMod, Equiv.coe_fn_mk]
          have hdiv_qξ : ξt.val / ds t₀ = qξ := rfl
          rw [hdiv_qξ, ZMod.val_natCast_of_lt v.isLt, ← hqξ]
          congr 1
          have hexp1 : a₀ * v.val * (ds t₀ * qξ) = (ds t₀ * a₀) * (v.val * qξ) := by ring
          rw [hexp1, pow_mul, show ζ t₀ ^ (ds t₀ * a₀) = ω from rfl,
            pow_eq_pow_mod hω_prim.pow_eq_one (v.val * qξ),
            pow_eq_pow_mod hω_prim.pow_eq_one (v.val * (qξ : ZMod p).val)]
          congr 1
          rw [ZMod.val_natCast, Nat.mul_mod, Nat.mod_eq_of_lt v.isLt]
        · simp only [hdvd_ξ, ↓reduceIte]
          have hμ₀_ne1 : μ₀ ≠ 1 :=
            fun h1 => hdvd_ξ ((hμ₀_prim.pow_eq_one_iff_dvd ξt.val).mp h1)
          have hμ₀_pow : μ₀ ^ ds t₀ = 1 := by
            dsimp only [μ₀]
            rw [← pow_mul, mul_comm ξt.val (ds t₀), pow_mul, hμ₀_prim.pow_eq_one, one_pow]
          rw [geom_sum_eq_zero_of_pow_eq_one hμ₀_pow hμ₀_ne1, zero_mul]
      obtain ⟨_, hinj_ξ, himg_ξ⟩ := zmod_filter_dvd_mod_eq_image (N := ns t₀) (u_max := a₀)
        (hds t₀).left hp.pos (by omega : p + 1 - c ≤ p) (by rw [← ha₀_mul]; ring)
      have hfil_ξ : (Finset.univ.filter fun ξt : ZMod (ns t₀) => dft_coord t₀ ξt ≠ 0) =
          Finset.univ.filter fun ξt : ZMod (ns t₀) =>
            ds t₀ ∣ ξt.val ∧ (ξt.val / ds t₀) % p < p + 1 - c := by
        have hds0_ne : (ds t₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hds t₀).left; omega)
        ext ξt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdft_t₀_eval ξt]
        by_cases hdvd_ξ : ds t₀ ∣ ξt.val
        · simp only [hdvd_ξ, ↓reduceIte, mul_ne_zero_iff, hhB, B,
            mem_image_range_zmod_iff (by omega : p + 1 - c ≤ p), true_and]
          exact and_iff_right hds0_ne
        · simp only [hdvd_ξ, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      rw [hfil_ξ, himg_ξ, Finset.card_image_of_injective _ hinj_ξ, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hsupp_dft_card :
        {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
          (n / (p * d₁)) * (p + 1 - c) := by
      have hset_eq : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0} =
          {ξ : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, dft_coord t (ξ t)) ≠ 0} := by
        ext ξ; simp only [Set.mem_ofPred_eq, hdft_prod ξ]
      rw [hset_eq, ncard_prod_ne_zero_of_dvd t₀ dft_coord ds step hdft_other_iff
        (fun t _ => (hds t).left) (fun t _ => mul_comm (ds t) (step t) ▸ hstep_mul t), hcard_t₀_dft]
      have hquot_eq : a₀ * ∏ t ∈ Finset.univ.erase t₀, step t = n / (p * d₁) := by
        have hns_prod := Finset.mul_prod_erase Finset.univ ns (Finset.mem_univ t₀)
        have hds_erase := Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ t₀)
        have hmul_er : (∏ t ∈ Finset.univ.erase t₀, step t) *
              (∏ t ∈ Finset.univ.erase t₀, ds t) =
            ∏ t ∈ Finset.univ.erase t₀, ns t := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun t _ => hstep_mul t
        have hn_eq_prod : (p * d₁) * (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) = n := by
          calc (p * d₁) * (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t)
              = (p * (ds t₀ * ∏ t ∈ Finset.univ.erase t₀, ds t)) *
                  (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) := by rw [hds_erase, hds_prod]
            _ = ((p * ds t₀) * a₀) *
                  ((∏ t ∈ Finset.univ.erase t₀, step t) *
                    (∏ t ∈ Finset.univ.erase t₀, ds t)) := by ring
            _ = ns t₀ * ∏ t ∈ Finset.univ.erase t₀, ns t := by rw [ha₀_mul, hmul_er]
            _ = n := hns_prod
        rw [← hn_eq_prod, Nat.mul_div_right _ (Nat.mul_pos hp.pos hd₁)]
      calc (a₀ * (p + 1 - c)) * ∏ t ∈ Finset.univ.erase t₀, step t
          = (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) * (p + 1 - c) := by ring
        _ = (n / (p * d₁)) * (p + 1 - c) := by rw [hquot_eq]
    refine ⟨f, hf_ne, hsupp_f_card ▸ hcd_le_k, hsupp_dft_card.trans hmb_eq.symm⟩

/-- Cyclic specialization on `ZMod n`: lower bound, exact attainment for all `1 ≤ k ≤ n`, and
subgroup-coset attainment `(|supp f|, |supp (zmodDFT ζ f)|) = (d, n / d)` for every divisor
`d ∣ n` with `1 ≤ d`. -/
theorem zmodDFT_meshulam_pincer {K : Type*} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (∀ (f : ZMod n → K) (k : ℕ), f ≠ 0 → {i : ZMod n | f i ≠ 0}.ncard ≤ k →
      meshulamBound n k ≤ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ f : ZMod n → K,
      f ≠ 0 ∧ {i : ZMod n | f i ≠ 0}.ncard ≤ k ∧
      {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k) ∧
    (∀ d : ℕ, 1 ≤ d → d ∣ n → ∃ f : ZMod n → K,
      {i : ZMod n | f i ≠ 0}.ncard = d ∧ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = n / d) := by
  let e1 : (Fin 1 → ZMod n) ≃ ZMod n := Equiv.funUnique (Fin 1) (ZMod n)
  have hprod1 : (∏ _ : Fin 1, n) = n := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
  have hdft_eq : ∀ (f : ZMod n → K) (x : Fin 1 → ZMod n),
      abelianDFT (fun _ : Fin 1 => ζ) (fun y => f (e1 y)) x = zmodDFT ζ f (e1 x) := by
    intro f x
    dsimp only [abelianDFT, zmodDFT, e1]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod n))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Equiv.funUnique_apply]
  have hncard_e1 : ∀ g : ZMod n → K,
      {y : Fin 1 → ZMod n | g (e1 y) ≠ 0}.ncard = {i : ZMod n | g i ≠ 0}.ncard := fun g => by
    have himg : {i : ZMod n | g i ≠ 0} = e1 '' {y : Fin 1 → ZMod n | g (e1 y) ≠ 0} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hi => ⟨e1.symm i, by simpa only [e1.apply_symm_apply] using hi,
        e1.apply_symm_apply i⟩, fun ⟨y, hy, hyi⟩ => hyi ▸ hy⟩
    rw [himg, Set.ncard_image_of_injective _ e1.injective]
  have hlb : ∀ (f : ZMod n → K) (k : ℕ), f ≠ 0 → {i : ZMod n | f i ≠ 0}.ncard ≤ k →
      meshulamBound n k ≤ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard := by
    intro f k hf hk
    have hf' : (fun y : Fin 1 → ZMod n => f (e1 y)) ≠ 0 := fun h0 =>
      hf (funext fun i => by
        have hi := congrFun h0 (e1.symm i)
        simpa only [e1.apply_symm_apply, Pi.zero_apply] using hi)
    have hk' : {y : Fin 1 → ZMod n | f (e1 y) ≠ 0}.ncard ≤ k := (hncard_e1 f).trans_le hk
    have hab := abelianDFT_support_ge_meshulamBound (ns := fun _ : Fin 1 => n)
      (fun _ => hζ) hf' hk'
    rw [hprod1] at hab
    have hdft_ncard : {ξ : Fin 1 → ZMod n |
        abelianDFT (fun _ : Fin 1 => ζ) (fun y => f (e1 y)) ξ ≠ 0}.ncard =
        {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard := by
      simp_rw [hdft_eq f]
      exact hncard_e1 (zmodDFT ζ f)
    rwa [hdft_ncard] at hab
  have hatt : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ f : ZMod n → K,
      f ≠ 0 ∧ {i : ZMod n | f i ≠ 0}.ncard ≤ k ∧
      {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k := by
    intro k hk1 hkn
    obtain ⟨F, hF_ne, hF_le, hF_eq⟩ := exists_abelianDFT_support_eq_meshulamBound
      (ns := fun _ : Fin 1 => n) (fun _ => hζ) hk1 (hprod1.symm ▸ hkn)
    rw [hprod1] at hF_eq
    let f : ZMod n → K := fun i => F (e1.symm i)
    have hFe1 : ∀ y : Fin 1 → ZMod n, f (e1 y) = F y := fun y => by
      dsimp only [f]; rw [e1.symm_apply_apply]
    have hf_ne : f ≠ 0 := fun h0 =>
      hF_ne (funext fun y => by rw [← hFe1 y, h0]; rfl)
    have hf_le : {i : ZMod n | f i ≠ 0}.ncard ≤ k := by
      rw [← hncard_e1 f]
      simpa only [hFe1] using hF_le
    have hf_dft : {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k := by
      rw [← hncard_e1 (zmodDFT ζ f)]
      simp_rw [← hdft_eq f, hFe1]
      exact hF_eq
    exact ⟨f, hf_ne, hf_le, hf_dft⟩
  refine ⟨hlb, hatt, fun d hd1 hdn => ?_⟩
  have hn_pos : 0 < n := NeZero.pos n
  have hdn_le : d ≤ n := Nat.le_of_dvd hn_pos hdn
  obtain ⟨f, hf_ne, hf_le, hf_dft⟩ := hatt d hd1 hdn_le
  rw [meshulamBound_dvd hd1 hdn] at hf_dft
  refine ⟨f, le_antisymm hf_le ?_, hf_dft⟩
  let k' := {i : ZMod n | f i ≠ 0}.ncard
  have hk'1 : 1 ≤ k' := by
    have hex : ∃ i : ZMod n, f i ≠ 0 := by
      by_contra h0; push Not at h0; exact hf_ne (funext h0)
    exact (Set.ncard_pos (Set.toFinite _)).mpr hex
  have hk'n : k' ≤ n := hf_le.trans hdn_le
  let qd := n / d
  have hmb_le : meshulamBound n k' ≤ qd := (hlb f k' hf_ne le_rfl).trans_eq hf_dft
  have hds := le_mul_meshulamBound hk'1 hk'n
  have hmul_le : n ≤ k' * qd := hds.trans (Nat.mul_le_mul_left k' hmb_le)
  have hd_mul : d * qd = n := Nat.mul_div_cancel' hdn
  have hq_pos : 0 < qd := by
    rcases Nat.eq_zero_or_pos qd with h0 | hp0
    · exfalso; change qd = 0 at h0; rw [h0, mul_zero] at hd_mul; omega
    · exact hp0
  rw [← hd_mul] at hmul_le
  exact Nat.le_of_mul_le_mul_right hmul_le hq_pos

end Matrix
