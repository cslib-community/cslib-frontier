/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Polynomial/MahlerMeasure.lean`)
-- Hadamard's determinant inequality fits `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`.

public import CslibFrontier.Init
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Root Magnitude and Separation Bounds

This module proves Hadamard's determinant inequality over `ℂ`, connects Cauchy's root magnitude
bound to explicit rational coefficient bounds on `ℚ[X]`, relates polynomial discriminants to
squared Vandermonde determinants, and establishes Mignotte-type root-separation lower bounds for
squarefree integer and rational polynomials.

## Main definitions

* `Polynomial.coeffSqNorm`: the sum of squares of the integer coefficients of `p : ℤ[X]`.

## Main results

* `Matrix.hadamard_det_sq_le`: Hadamard's inequality `‖A.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖A i j‖ ^ 2` for a
  complex square matrix `A`.
* `Polynomial.norm_lt_cauchyBound_of_forall_coeff_le` and
  `Polynomial.abs_lt_cauchyBound_of_forall_coeff_le`: rational Cauchy root-magnitude bounds for
  complex and real roots of `p : ℚ[X]`.
* `Polynomial.discr_eq_leadingCoeff_pow_mul_det_vandermonde_sq`: discriminant expressed via the
  leading coefficient and squared Vandermonde determinant over any field where `p` splits.
* `Polynomial.mignotte_sep_mahler_complex`, `Polynomial.mignotte_sep_sqNorm_complex`,
  `Polynomial.mignotte_sep_sqNorm_real`, and `Polynomial.mignotte_sep_sqNorm_rat`: Mignotte-type
  root-separation lower bounds via Mahler's measure and Landau's coefficient `ℓ²` inequality.

## References

* [Mahler1964], pp. 257–262 (Hadamard's determinant inequality and root-separation lower bound via
  discriminant and Mahler's measure; internal lemma/theorem numbers unverified).
* [Mignotte1982], pp. 259–263 (coefficient `ℓ²` root-separation specialization via Landau's
  inequality; internal theorem number unverified).
* [BasuPollackRoy2006] (locator unverified; `Polynomial.mignotte_sep_sqNorm_rat` packages the
  cleared-denominator rational `ℓ²` form for this library).
-/

public section

open scoped Matrix

namespace Matrix

/-- Hadamard's determinant inequality for a complex square matrix `A`: the squared modulus of
`A.det` is bounded by the product of the squared Euclidean norms of the rows of `A`. -/
theorem hadamard_det_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have hgram : Matrix.gram ℂ v = (A * Aᴴ)ᵀ := by
    ext i j
    simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  have hdet_eq : (Matrix.gram ℂ v).det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [hgram, Matrix.det_transpose, Matrix.det_mul, Matrix.det_conjTranspose]
    change A.det * (starRingEnd ℂ) A.det = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hgs := InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℂ) v
  rw [hdet_eq] at hgs
  have hreal : ‖A.det‖ ^ 2 = ∏ i : Fin n, ‖InnerProductSpace.gramSchmidt ℂ v i‖ ^ 2 := by
    norm_cast at hgs
    exact Complex.ofReal_inj.mp hgs
  rw [hreal]
  refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (InnerProductSpace.norm_gramSchmidt_le ℂ v i) 2).trans_eq
      (EuclideanSpace.norm_sq_eq (v i))

end Matrix

namespace Polynomial

/-- Sum of squares of the integer coefficients of `p : ℤ[X]`. -/
@[expose] noncomputable def coeffSqNorm (p : ℤ[X]) : ℕ :=
  ∑ i ∈ p.support, (p.coeff i).natAbs ^ 2

/-- `coeffSqNorm p` expressed as a sum over `Finset.range (p.natDegree + 1)`. -/
theorem coeffSqNorm_eq_sum_range (p : ℤ[X]) :
    coeffSqNorm p = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs ^ 2 := by
  rw [coeffSqNorm]
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le
    (le_natDegree_of_mem_supp i hi))) ?_
  intro i _ hi
  simp only [mem_support_iff, not_not] at hi
  simp only [hi, Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- Real cast of `coeffSqNorm p`. -/
theorem coeffSqNorm_cast_real (p : ℤ[X]) :
    (coeffSqNorm p : ℝ) = ∑ i ∈ p.support, ((p.coeff i : ℝ)) ^ 2 := by
  rw [coeffSqNorm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- If every lower coefficient of `p : ℚ[X]` satisfies `|p.coeff i| ≤ M` (`0 ≤ M`), then every
complex root `z` of `p` satisfies `‖z‖ < M / |p.leadingCoeff| + 1`. -/
theorem norm_lt_cauchyBound_of_forall_coeff_le {p : ℚ[X]} (hp : p ≠ 0) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ i < p.natDegree, |p.coeff i| ≤ M) {z : ℂ}
    (hz : (p.map (algebraMap ℚ ℂ)).IsRoot z) :
    ‖z‖ < ((M / |p.leadingCoeff| + 1 : ℚ) : ℝ) := by
  let pC : ℂ[X] := p.map (algebraMap ℚ ℂ)
  have hpC : pC ≠ 0 := Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective |>.mpr hp
  have hcb := hz.norm_lt_cauchyBound hpC
  have hlt : ‖z‖ < (pC.cauchyBound : ℝ) := hcb
  refine lt_of_lt_of_le hlt ?_
  have hdeg : pC.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective p
  have hlead : ‖pC.leadingCoeff‖ = |((p.leadingCoeff : ℚ) : ℝ)| := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective p,
      eq_ratCast, Complex.norm_ratCast]
  have hlead_pos : 0 < ‖pC.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hpC)
  let s : NNReal := (Finset.range pC.natDegree).sup (fun i => ‖pC.coeff i‖₊)
  let Mnn : NNReal := ⟨(M : ℝ), by exact_mod_cast hM0⟩
  have hs_le : s ≤ Mnn := by
    refine Finset.sup_le fun i hi => ?_
    have hi' : i < p.natDegree := by
      rw [← hdeg]
      exact Finset.mem_range.mp hi
    change ‖pC.coeff i‖ ≤ (M : ℝ)
    rw [Polynomial.coeff_map, eq_ratCast, Complex.norm_ratCast]
    exact_mod_cast hM i hi'
  have hsup : (s : ℝ) ≤ (M : ℝ) := hs_le
  have hcb_eq : (pC.cauchyBound : ℝ) = (s : ℝ) / ‖pC.leadingCoeff‖ + 1 := by
    rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnNorm]
  rw [hcb_eq, Rat.cast_add, Rat.cast_div, Rat.cast_abs, Rat.cast_one, ← hlead]
  gcongr

private theorem map_map_eq {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (p : R[X]) :
    (p.map (algebraMap R S)).map (algebraMap S T) = p.map (algebraMap R T) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- Real-root specialization of `norm_lt_cauchyBound_of_forall_coeff_le`. -/
theorem abs_lt_cauchyBound_of_forall_coeff_le {p : ℚ[X]} (hp : p ≠ 0) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ i < p.natDegree, |p.coeff i| ≤ M) {r : ℝ}
    (hr : (p.map (algebraMap ℚ ℝ)).IsRoot r) :
    |r| < ((M / |p.leadingCoeff| + 1 : ℚ) : ℝ) := by
  have hz : (p.map (algebraMap ℚ ℂ)).IsRoot (r : ℂ) :=
    map_map_eq (S := ℝ) (T := ℂ) p ▸ hr.map (algebraMap ℝ ℂ)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    norm_lt_cauchyBound_of_forall_coeff_le hp hM0 hM hz

/-- Under an injective leading-coefficient homomorphism into a domain, polynomial discriminant
commutes with `Polynomial.map`. -/
theorem discr_map_of_leadingCoeff_ne_zero {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {f : R[X]} (hf : 0 < f.degree) (hφ : φ f.leadingCoeff ≠ 0) :
    (f.map φ).discr = φ f.discr := by
  have hdeg_map : (f.map φ).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hφ)
  have hdeg_pos : 0 < (f.map φ).degree :=
    natDegree_pos_iff_degree_pos.mp (hdeg_map.symm ▸ natDegree_pos_iff_degree_pos.mpr hf)
  have hres := Polynomial.resultant_map_map f f.derivative f.natDegree (f.natDegree - 1) φ
  rw [Polynomial.resultant_deriv hf, ← Polynomial.derivative_map,
    ← hdeg_map, Polynomial.resultant_deriv hdeg_pos, hdeg_map] at hres
  have hlead_map : (f.map φ).leadingCoeff = φ f.leadingCoeff := by
    rw [leadingCoeff, hdeg_map, coeff_map, leadingCoeff]
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hlead_map] at hres
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hφ) hres

/-- Combinatorial identity for the Vandermonde difference product over all ordered pairs `i ≠ j` of
`Fin d`: it equals `(-1) ^ (d * (d - 1) / 2) * (Matrix.vandermonde r).det ^ 2`. -/
private theorem prod_sub_erase_eq_vandermonde_sq {K : Type*} [CommRing K] (d : ℕ)
    (r : Fin d → K) :
    (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      (-1 : K) ^ (d * (d - 1) / 2) * (Matrix.vandermonde r).det ^ 2 := by
  have hsplit : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      (∏ i : Fin d, ∏ j ∈ Finset.Iio i, (r i - r j)) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r i - r j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt],
      Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_Iio.mp h1).asymm (Finset.mem_Ioi.mp h2))]
  have hlow : (∏ i : Fin d, ∏ j ∈ Finset.Iio i, (r i - r j)) = (Matrix.vandermonde r).det := by
    have hIio (i : Fin d) : Finset.Iio i = Finset.univ.filter (· < i) := by ext; simp
    have hIoi (i : Fin d) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
    rw [Matrix.det_vandermonde]
    simp_rw [hIio, hIoi, Finset.prod_filter]
    exact Finset.prod_comm
  have hhigh : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
      (-1 : K) ^ (∑ i : Fin d, (Finset.Ioi i).card) * (Matrix.vandermonde r).det := by
    rw [Matrix.det_vandermonde, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have hcard : ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun k => d - 1 - k), Finset.sum_range_reflect (fun k => k),
      Finset.sum_range_id]
  rw [hsplit, hlow, hhigh, hcard]
  ring

/-- Discriminant of a splitting polynomial `p : K[X]` of positive degree `d = p.natDegree` in terms
of its leading coefficient and the Vandermonde determinant of its roots `r : Fin d → K`. -/
theorem discr_eq_leadingCoeff_pow_mul_det_vandermonde_sq {K : Type*} [Field K]
    {p : K[X]} (hp : p.Splits) (hd : 0 < p.natDegree) (r : Fin p.natDegree → K)
    (hr : (Finset.univ.val.map r) = p.roots) :
    p.discr = p.leadingCoeff ^ (2 * p.natDegree - 2) * (Matrix.vandermonde r).det ^ 2 := by
  have hp0 : p ≠ 0 := fun h0 => by simp only [h0, natDegree_zero, lt_self_iff_false] at hd
  have hlead0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hres_deriv := Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)
  rw [Polynomial.resultant_eq_prod_eval p p.derivative (p.natDegree - 1)
    (natDegree_derivative_le p) hp] at hres_deriv
  have hp_prod : p = C p.leadingCoeff * ∏ j : Fin p.natDegree, (X - C (r j)) := by
    have heq := hp.eq_prod_roots
    rw [← hr, Multiset.map_map] at heq
    simpa only [Function.comp_def, Finset.prod_eq_multiset_prod] using heq
  have hderiv_eval (i : Fin p.natDegree) :
      p.derivative.eval (r i) = p.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    conv_lhs => rw [hp_prod, derivative_C_mul, derivative_prod_finset]
    rw [eval_mul, eval_C, eval_finsetSum, Finset.sum_eq_single i]
    · simp only [eval_prod, derivative_X_sub_C, mul_one, eval_sub, eval_X, eval_C]
    · intro a _ hai
      rw [eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ _⟩)
          (by simp only [eval_sub, eval_X, eval_C, sub_self]), zero_mul]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have hroots_prod : (p.roots.map p.derivative.eval).prod =
      p.leadingCoeff ^ p.natDegree *
        ((-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2) * (Matrix.vandermonde r).det ^ 2) := by
    rw [← hr, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    simp_rw [Function.comp_apply, hderiv_eval]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_sub_erase_eq_vandermonde_sq]
  have hpow : p.leadingCoeff ^ (p.natDegree - 1) * p.leadingCoeff ^ p.natDegree =
      p.leadingCoeff * p.leadingCoeff ^ (2 * p.natDegree - 2) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hunit : (-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.leadingCoeff ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hlead0
  refine (mul_left_cancel₀ hunit ?_).symm
  rw [← hres_deriv, hroots_prod]
  linear_combination
    -((-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2) * (Matrix.vandermonde r).det ^ 2) * hpow

/-- Elementary sum-of-squares bound `6 * ∑ k ∈ range d, k ^ 2 ≤ 2 * d ^ 3`. -/
private theorem six_mul_sum_range_sq_le (d : ℕ) :
    6 * ∑ k ∈ Finset.range d, k ^ 2 ≤ 2 * d ^ 3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add]
    have : 2 * (d + 1) ^ 3 = 2 * d ^ 3 + 6 * d ^ 2 + 6 * d + 2 := by ring
    omega

/-- Difference of powers norm bound when `‖y‖ ≤ ‖x‖` and `k < d` (`2 ≤ d`). -/
private theorem norm_pow_sub_pow_le {x y : ℂ} (hxy : ‖y‖ ≤ ‖x‖) {k d : ℕ} (hkd : k < d)
    (hd : 2 ≤ d) :
    ‖x ^ k - y ^ k‖ ≤ ‖x - y‖ * (k : ℝ) * (max 1 ‖x‖) ^ (d - 2) := by
  rw [← geom_sum₂_mul x y k, norm_mul, mul_comm ‖_‖ ‖x - y‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hM : ∀ m ∈ Finset.range k, ‖x ^ m * y ^ (k - 1 - m)‖ ≤ (max 1 ‖x‖) ^ (d - 2) := by
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    calc ‖x ^ m * y ^ (k - 1 - m)‖
        = ‖x‖ ^ m * ‖y‖ ^ (k - 1 - m) := by rw [norm_mul, norm_pow, norm_pow]
      _ ≤ (max 1 ‖x‖) ^ m * (max 1 ‖x‖) ^ (k - 1 - m) := by
          gcongr
          · exact le_max_right 1 ‖x‖
          · exact hxy.trans (le_max_right 1 ‖x‖)
      _ = (max 1 ‖x‖) ^ (k - 1) := by rw [← pow_add, show m + (k - 1 - m) = k - 1 by omega]
      _ ≤ (max 1 ‖x‖) ^ (d - 2) := pow_le_pow_right₀ (le_max_left 1 ‖x‖) (by omega)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hM).trans_eq
    (by rw [Finset.card_range, nsmul_eq_mul]))

/-- Bound on `‖(Matrix.vandermonde r).det‖ ^ 2` isolating a pair `r i₀`, `r j₀` of roots. -/
private theorem norm_det_vandermonde_sq_le {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℂ)
    {i₀ j₀ : Fin d} (hne : i₀ ≠ j₀) :
    ‖(Matrix.vandermonde r).det‖ ^ 2 ≤
      ‖r i₀ - r j₀‖ ^ 2 * ((d : ℝ) ^ (d + 2) / 3) *
        (∏ i : Fin d, max 1 ‖r i‖) ^ (2 * (d - 1)) := by
  wlog hnorm : ‖r i₀‖ ≤ ‖r j₀‖ generalizing i₀ j₀
  · have hswap := this hne.symm (le_of_not_ge hnorm)
    rwa [norm_sub_rev] at hswap
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde r
  let W : Matrix (Fin d) (Fin d) ℂ := V.updateRow j₀ (V j₀ + (-1 : ℂ) • V i₀)
  have hhad : ‖V.det‖ ^ 2 ≤ ∏ i : Fin d, ∑ k : Fin d, ‖W i k‖ ^ 2 :=
    Matrix.det_updateRow_add_smul_self V hne.symm (-1 : ℂ) ▸ Matrix.hadamard_det_sq_le W
  have hrow_other (i : Fin d) (hij : i ≠ j₀) :
      ∑ k : Fin d, ‖W i k‖ ^ 2 ≤ (d : ℝ) * (max 1 ‖r i‖) ^ (2 * (d - 1)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    simp only [W, Matrix.updateRow_ne hij, V, Matrix.vandermonde_apply, norm_pow, ← pow_mul,
      mul_comm (k : ℕ) 2]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r i‖) _).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖r i‖) (by omega))
  have hrow_j0 :
      ∑ k : Fin d, ‖W j₀ k‖ ^ 2 ≤
        ‖r i₀ - r j₀‖ ^ 2 * ((d : ℝ) ^ 3 / 3) * (max 1 ‖r j₀‖) ^ (2 * (d - 1)) := by
    have hentry (k : Fin d) :
        ‖W j₀ k‖ ^ 2 ≤ ‖r i₀ - r j₀‖ ^ 2 * (k : ℝ) ^ 2 * (max 1 ‖r j₀‖) ^ (2 * (d - 2)) := by
      have hWj : W j₀ k = r j₀ ^ (k : ℕ) - r i₀ ^ (k : ℕ) := by
        simp only [W, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul,
          one_mul, ← sub_eq_add_neg, V, Matrix.vandermonde_apply]
      have hdiff := norm_sub_rev (r j₀) (r i₀) ▸ norm_pow_sub_pow_le hnorm k.isLt hd
      refine hWj ▸ (pow_le_pow_left₀ (norm_nonneg _) hdiff 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (d - 2) 2]
    have hsum_sq : (∑ k : Fin d, (k : ℝ) ^ 2) ≤ (d : ℝ) ^ 3 / 3 := by
      have h6R : (6 : ℝ) * ∑ k ∈ Finset.range d, (k : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 3 := by
        exact_mod_cast six_mul_sum_range_sq_le d
      rw [← Fin.sum_univ_eq_sum_range] at h6R
      linarith
    calc ∑ k : Fin d, ‖W j₀ k‖ ^ 2
        ≤ ∑ k : Fin d, ‖r i₀ - r j₀‖ ^ 2 * (k : ℝ) ^ 2 * (max 1 ‖r j₀‖) ^ (2 * (d - 2)) :=
          Finset.sum_le_sum fun k _ => hentry k
      _ = ‖r i₀ - r j₀‖ ^ 2 * (∑ k : Fin d, (k : ℝ) ^ 2) * (max 1 ‖r j₀‖) ^ (2 * (d - 2)) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ‖r i₀ - r j₀‖ ^ 2 * ((d : ℝ) ^ 3 / 3) * (max 1 ‖r j₀‖) ^ (2 * (d - 1)) := by
          gcongr
          · exact le_max_left 1 _
          · omega
  have hrest : ∏ i ∈ Finset.univ.erase j₀, ∑ k : Fin d, ‖W i k‖ ^ 2 ≤
      (d : ℝ) ^ (d - 1) * (∏ i ∈ Finset.univ.erase j₀, max 1 ‖r i‖) ^ (2 * (d - 1)) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      fun i hi => hrow_other i (Finset.mem_erase.mp hi).1).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)] at hhad
  refine hhad.trans ((mul_le_mul hrow_j0 hrest
    (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => max 1 ‖r i‖) (Finset.mem_univ j₀),
    mul_pow, show d + 2 = 3 + (d - 1) by omega, pow_add]
  ring

/-- Mignotte-type root-separation lower bound in terms of the Mahler measure of `p : ℤ[X]`:
any two distinct complex roots `α ≠ β` of `p` (`2 ≤ p.natDegree`,
`(p.map (algebraMap ℤ ℚ)).Separable`) satisfy
`3 ≤ ‖α - β‖ ^ 2 * d ^ (d + 2) * mahlerMeasure (p.map (algebraMap ℤ ℂ)) ^ (2 * (d - 1))`. -/
theorem mignotte_sep_mahler_complex {p : ℤ[X]} (hd : 2 ≤ p.natDegree)
    (hsep : (p.map (algebraMap ℤ ℚ)).Separable) {α β : ℂ}
    (hα : (p.map (algebraMap ℤ ℂ)).IsRoot α) (hβ : (p.map (algebraMap ℤ ℂ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      ‖α - β‖ ^ 2 * (p.natDegree : ℝ) ^ (p.natDegree + 2) *
        (p.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * (p.natDegree - 1)) := by
  let d := p.natDegree
  let pC : ℂ[X] := p.map (algebraMap ℤ ℂ)
  have hinjC : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hp0 : p ≠ 0 := fun h0 => by simp only [h0, natDegree_zero] at hd; omega
  have hdegC : pC.natDegree = d := natDegree_map_eq_of_injective hinjC p
  have hpC0 : pC ≠ 0 := (Polynomial.map_ne_zero_iff hinjC).mpr hp0
  have hpC_sep : pC.Separable := by
    rw [show pC = (p.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) from (map_map_eq p).symm]
    exact hsep.map
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  have hlen : pC.roots.toList.length = pC.natDegree := by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots]
  let L := pC.roots.toList
  let r : Fin pC.natDegree → ℂ := fun i => L[i.val]'(i.isLt.trans_eq hlen.symm)
  have hr_roots : Finset.univ.val.map r = pC.roots := by
    have hList_eq : List.ofFn r = L := List.ext_get (by rw [List.length_ofFn, hlen]) fun n _ _ => by
      simp only [List.get_eq_getElem, List.getElem_ofFn, r]
    change Multiset.ofList (List.map r (List.finRange pC.natDegree)) = pC.roots
    rw [← List.ofFn_eq_map, hList_eq, Multiset.coe_toList]
  have hr_inj : Function.Injective r := by
    have hnodup_L : L.Nodup :=
      Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact nodup_roots hpC_sep)
    exact fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodup_L).mp hij)
  obtain ⟨i₀', hi₀', hri₀⟩ :=
    List.mem_iff_getElem.mp (Multiset.mem_toList.mpr ((mem_roots hpC0).mpr hα.eq_zero))
  obtain ⟨j₀', hj₀', hrj₀⟩ :=
    List.mem_iff_getElem.mp (Multiset.mem_toList.mpr ((mem_roots hpC0).mpr hβ.eq_zero))
  let i₀ : Fin pC.natDegree := ⟨i₀', hi₀'.trans_eq hlen⟩
  let j₀ : Fin pC.natDegree := ⟨j₀', hj₀'.trans_eq hlen⟩
  have hij_ne : i₀ ≠ j₀ := fun heq => hne (by rw [← hri₀, ← hrj₀]; exact congrArg r heq)
  have hdiscr_vand := discr_eq_leadingCoeff_pow_mul_det_vandermonde_sq hsplits (by omega) r hr_roots
  have hdiscr_map : pC.discr = ((p.discr : ℤ) : ℂ) :=
    discr_map_of_leadingCoeff_ne_zero (algebraMap ℤ ℂ) (natDegree_pos_iff_degree_pos.mp (by omega))
      (by simpa only [eq_intCast, Int.cast_ne_zero] using leadingCoeff_ne_zero.mpr hp0)
  have hpC_discr_ne0 : pC.discr ≠ 0 := hdiscr_vand ▸
    mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hpC0))
      (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj))
  have hdiscr_norm_ge1 : (1 : ℝ) ≤ ‖pC.discr‖ := by
    rw [hdiscr_map, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs fun hz => hpC_discr_ne0 (by rw [hdiscr_map, hz, Int.cast_zero])
  have hdiscr_norm_eq : ‖pC.discr‖ =
      ‖pC.leadingCoeff‖ ^ (2 * (pC.natDegree - 1)) * ‖(Matrix.vandermonde r).det‖ ^ 2 := by
    rw [hdiscr_vand, norm_mul, norm_pow, norm_pow]
    congr 2
    omega
  have hvand_bound := norm_det_vandermonde_sq_le (hdegC.symm ▸ hd) r hij_ne
  change ‖(Matrix.vandermonde r).det‖ ^ 2 ≤
    ‖L[i₀'] - L[j₀']‖ ^ 2 * _ * _ at hvand_bound
  rw [hri₀, hrj₀] at hvand_bound
  have hmahler : pC.mahlerMeasure = ‖pC.leadingCoeff‖ * ∏ i : Fin pC.natDegree, max 1 ‖r i‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← hr_roots, Multiset.map_map]
    rfl
  have hle : (1 : ℝ) ≤
      ‖α - β‖ ^ 2 * ((d : ℝ) ^ (d + 2) / 3) * pC.mahlerMeasure ^ (2 * (d - 1)) := by
    refine hdiscr_norm_ge1.trans (hdiscr_norm_eq.symm ▸ ?_)
    rw [hmahler, mul_pow, ← hdegC]
    exact (mul_le_mul_of_nonneg_left hvand_bound (by positivity)).trans_eq (by ring)
  linarith

/-- Mignotte-type root-separation lower bound over `ℂ` using the integer coefficient squared norm
`coeffSqNorm p` via Landau's inequality `mahlerMeasure p ≤ √(coeffSqNorm p)`. -/
theorem mignotte_sep_sqNorm_complex {p : ℤ[X]} (hd : 2 ≤ p.natDegree)
    (hsep : (p.map (algebraMap ℤ ℚ)).Separable) {α β : ℂ}
    (hα : (p.map (algebraMap ℤ ℂ)).IsRoot α) (hβ : (p.map (algebraMap ℤ ℂ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      ‖α - β‖ ^ 2 *
        ((p.natDegree ^ (p.natDegree + 2) * coeffSqNorm p ^ (p.natDegree - 1) : ℕ) : ℝ) := by
  let pC : ℂ[X] := p.map (algebraMap ℤ ℂ)
  have hlandau : pC.mahlerMeasure ^ 2 ≤ (coeffSqNorm p : ℝ) := by
    refine ((pow_le_pow_left₀ (mahlerMeasure_nonneg pC)
      (Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff pC) 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
    rw [coeffSqNorm_cast_real, Polynomial.support_map_of_injective p Int.cast_injective]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, sq_abs]
  have hmahler_pow : pC.mahlerMeasure ^ (2 * (p.natDegree - 1)) ≤
      (coeffSqNorm p : ℝ) ^ (p.natDegree - 1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hlandau (p.natDegree - 1)
  refine (mignotte_sep_mahler_complex hd hsep hα hβ hne).trans ?_
  push_cast
  rw [← mul_assoc]
  gcongr

/-- Mignotte-type root-separation lower bound for real roots of `p : ℤ[X]`. -/
theorem mignotte_sep_sqNorm_real {p : ℤ[X]} (hd : 2 ≤ p.natDegree)
    (hsep : (p.map (algebraMap ℤ ℚ)).Separable) {α β : ℝ}
    (hα : (p.map (algebraMap ℤ ℝ)).IsRoot α) (hβ : (p.map (algebraMap ℤ ℝ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      |α - β| ^ 2 *
        ((p.natDegree ^ (p.natDegree + 2) * coeffSqNorm p ^ (p.natDegree - 1) : ℕ) : ℝ) := by
  have hmap := map_map_eq (S := ℝ) (T := ℂ) p
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    mignotte_sep_sqNorm_complex hd hsep (hmap ▸ hα.map (algebraMap ℝ ℂ))
      (hmap ▸ hβ.map (algebraMap ℝ ℂ)) (fun h => hne (Complex.ofReal_injective h))

/-- Mignotte-type root-separation lower bound for a separable rational polynomial `q : ℚ[X]`
witnessed by a nonzero rational multiple `p.map (algebraMap ℤ ℚ) = C c * q` with `p : ℤ[X]`. -/
theorem mignotte_sep_sqNorm_rat {q : ℚ[X]} {p : ℤ[X]} (hd : 2 ≤ q.natDegree) (hsep : q.Separable)
    {c : ℚ} (hc : c ≠ 0) (hpq : p.map (algebraMap ℤ ℚ) = C c * q) {α β : ℝ}
    (hα : (q.map (algebraMap ℚ ℝ)).IsRoot α) (hβ : (q.map (algebraMap ℚ ℝ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      |α - β| ^ 2 *
        ((q.natDegree ^ (q.natDegree + 2) * coeffSqNorm p ^ (q.natDegree - 1) : ℕ) : ℝ) := by
  have hdeg_eq : p.natDegree = q.natDegree := by
    have hinjQ : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [← Polynomial.natDegree_map_eq_of_injective hinjQ p, hpq, Polynomial.natDegree_C_mul hc]
  have hp_sep : (p.map (algebraMap ℤ ℚ)).Separable := by
    rw [hpq]
    exact ((separable_C c).mpr hc.isUnit).mul hsep
      ⟨C c⁻¹, 0, by simp only [← C_mul, inv_mul_cancel₀ hc, C_1, zero_mul, add_zero]⟩
  have hmapR : p.map (algebraMap ℤ ℝ) = C (c : ℝ) * q.map (algebraMap ℚ ℝ) := by
    rw [← map_map_eq (S := ℚ), hpq, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hroot {r : ℝ} (hr : (q.map (algebraMap ℚ ℝ)).IsRoot r) :
      (p.map (algebraMap ℤ ℝ)).IsRoot r := by
    rw [IsRoot.def, hmapR, eval_mul, hr.eq_zero, mul_zero]
  simpa only [hdeg_eq] using
    mignotte_sep_sqNorm_real (hdeg_eq.symm ▸ hd) hp_sep (hroot hα) (hroot hβ) hne

end Polynomial
