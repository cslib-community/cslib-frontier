/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.WeightedChecks
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Transformations of GRS parity checks

The parity check space can be evaluated on an arbitrary polynomial of the given degree
bound. Affine changes of locators preserve this space, as does inversion of nonzero
locators with a compensating change of weights. The Lagrange basis identifies the inverse
of the Vandermonde matrix used in the checks.

## Main results

* `Cslib.Code.parityCheckCode_grsParityCheck_affine` and
  `Cslib.Code.parityCheckCode_grsParityCheck_inv`: [Roth2006], Problem 5.4(1–2),
  with the inversion result restricted to finite nonzero locators.
* `Cslib.Code.inv_vandermonde_transpose_eq_lagrange`: [Roth2006], Problem 5.6(1).

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 5.4 and 5.6][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial Matrix

variable {F ι : Type*} [Field F] [Fintype ι]

/-- A weighted GRS syndrome vanishes iff it vanishes on evaluating all polynomials
of degree below the check count, since the monomials span that space. -/
theorem mem_parityCheckCode_grsParityCheck_iff_forall_polynomial {α v c : ι → F} {r : ℕ} :
    c ∈ parityCheckCode (grsParityCheck α v r) ↔
      ∀ p : F[X], p.degree < r → ∑ i, (c * v) i * p.eval (α i) = 0 := by
  rw [mem_parityCheckCode_grsParityCheck]
  constructor
  · intro h p hp
    by_cases hzero : p = 0
    · simp only [hzero, eval_zero, mul_zero, sum_const_zero]
    have hn := (natDegree_lt_iff_degree_lt hzero).mpr hp
    simp only [eval_eq_sum_range' hn, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    simp_rw [show ∀ i, (c * v) i * (p.coeff j * α i ^ j) =
      p.coeff j * ((c * v) i * α i ^ j) from fun i => by ring, ← mul_sum,
      h j (mem_range.mp hj), mul_zero]
  · intro h j hj
    simpa only [eval_pow, eval_X] using
      h (X ^ j) (by simpa only [degree_X_pow, Nat.cast_withBot, WithBot.coe_lt_coe] using hj)

private theorem affine_check_forward {α v c : ι → F} {r : ℕ} {μ ν η : F} (hμ : μ ≠ 0)
    (h : c ∈ parityCheckCode (grsParityCheck α v r)) :
    c ∈ parityCheckCode (grsParityCheck (fun i => μ * α i + ν) (fun i => η * v i) r) := by
  apply mem_parityCheckCode_grsParityCheck_iff_forall_polynomial.mpr
  intro p hp
  let q : F[X] := C μ * X + C ν
  have hq : q.degree = 1 := by
    exact degree_linear hμ
  have hcomp : (p.comp q).degree < r := by
    rwa [degree_comp (hq ▸ by decide), hq, mul_one]
  have hz := mem_parityCheckCode_grsParityCheck_iff_forall_polynomial.mp h (p.comp q) hcomp
  simp only [eval_comp, q, eval_add, eval_mul, eval_X, eval_C] at hz
  simp only [Pi.mul_apply] at hz ⊢
  simp_rw [show ∀ i, c i * (η * v i) * p.eval (μ * α i + ν) =
    η * (c i * v i * p.eval (μ * α i + ν)) from fun i => by ring, ← mul_sum, hz, mul_zero]

/-- Affine changes of locators and common rescaling of the column multipliers
preserve Roth's GRS parity-check code [Roth2006], Problem 5.4(1). -/
theorem parityCheckCode_grsParityCheck_affine (α v : ι → F) (r : ℕ) {μ η : F}
    (ν : F) (hμ : μ ≠ 0) (hη : η ≠ 0) :
    parityCheckCode (grsParityCheck (fun i => μ * α i + ν) (fun i => η * v i) r) =
      parityCheckCode (grsParityCheck α v r) := by
  ext c
  constructor
  · intro h
    have hi := affine_check_forward (μ := μ⁻¹) (ν := -(μ⁻¹ * ν)) (η := η⁻¹)
      (inv_ne_zero hμ) h
    simpa only [mul_add, ← mul_assoc, inv_mul_cancel₀ hμ, inv_mul_cancel₀ hη, one_mul,
      add_neg_cancel_right] using hi
  · exact affine_check_forward (ν := ν) (η := η) hμ

/-- Inversion at finite nonzero locators preserves the GRS parity check after
multiplying the weights by `α i ^ (r - 1)`. This is the finite-locator case of
[Roth2006], Problem 5.4(2). -/
theorem parityCheckCode_grsParityCheck_inv {α : ι → F} (hα : ∀ i, α i ≠ 0)
    (v : ι → F) (r : ℕ) :
    parityCheckCode (grsParityCheck (fun i => (α i)⁻¹) (fun i => v i * α i ^ (r - 1)) r) =
      parityCheckCode (grsParityCheck α v r) := by
  ext c
  simp only [mem_parityCheckCode_grsParityCheck, Pi.mul_apply]
  have he (j : ℕ) (hj : j < r) (i : ι) :
      c i * (v i * α i ^ (r - 1)) * (α i)⁻¹ ^ j =
        c i * v i * α i ^ (r - 1 - j) := by
    rw [inv_pow, mul_assoc (c i), mul_assoc, ← pow_sub₀ (α i) (hα i) (show j ≤ r - 1 by omega)]
    rw [← mul_assoc]
  constructor
  · intro h j hj
    have h' := h (r - 1 - j) (by omega)
    simp_rw [he _ (by omega : r - 1 - j < r), show r - 1 - (r - 1 - j) = j by omega] at h'
    exact h'
  · intro h j hj
    simp_rw [he j hj]
    exact h _ (by omega)

/-- A fractional linear transformation preserves Roth's GRS parity-check code
whenever all original and transformed locators are finite [Roth2006], Problem 5.4(3).
The multiplier at each locator is scaled by the denominator to the power `r-1`. -/
theorem parityCheckCode_grsParityCheck_mobius (α v : ι → F) (r : ℕ) {μ ν σ τ : F}
    (hinv : μ * τ ≠ σ * ν) (hden : ∀ i, σ * α i + τ ≠ 0) :
    parityCheckCode (grsParityCheck (fun i => (μ * α i + ν) / (σ * α i + τ))
      (fun i => v i * (σ * α i + τ) ^ (r - 1)) r) =
      parityCheckCode (grsParityCheck α v r) := by
  by_cases hσ : σ = 0
  · subst σ
    have ht : τ ≠ 0 := fun h => hinv (by simp only [h, mul_zero, zero_mul])
    have hm : μ ≠ 0 := fun h => hinv (by simp only [h, zero_mul])
    have h := parityCheckCode_grsParityCheck_affine α v r
      (μ := μ / τ) (η := τ ^ (r - 1)) (ν / τ) (div_ne_zero hm ht) (pow_ne_zero _ ht)
    simpa only [zero_mul, zero_add, add_div, ← div_mul_eq_mul_div, mul_comm (τ ^ (r - 1))]
      using h
  · let η := ν - μ * τ / σ
    have hη : η ≠ 0 := by
      intro h
      have h' : ν = μ * τ / σ := sub_eq_zero.mp h
      exact hinv ((eq_div_iff hσ).mp h' |>.symm.trans (mul_comm ν σ))
    let β (i : ι) := σ * α i + τ
    have hLoc :
        (fun i => (μ * α i + ν) / (σ * α i + τ)) =
          (fun i => η * (β i)⁻¹ + μ / σ) := by
      funext i
      apply (div_eq_iff (hden i)).2
      change μ * α i + ν = (η * (β i)⁻¹ + μ / σ) * β i
      rw [add_mul, mul_assoc, inv_mul_cancel₀ (hden i), mul_one]
      dsimp only [η, β]
      field_simp [hσ]
      ring
    rw [hLoc]
    change parityCheckCode (grsParityCheck (fun i => η * (β i)⁻¹ + μ / σ)
      (fun i => v i * β i ^ (r - 1)) r) = _
    have h₁ := parityCheckCode_grsParityCheck_affine (fun i => (β i)⁻¹)
      (fun i => v i * β i ^ (r - 1)) r (η := 1) (μ / σ) hη one_ne_zero
    simp only [one_mul] at h₁
    rw [h₁, parityCheckCode_grsParityCheck_inv hden]
    simpa only [one_mul] using
      parityCheckCode_grsParityCheck_affine α v r (η := 1) τ hσ one_ne_zero

/-- The inverse of Roth's Vandermonde matrix has the Lagrange polynomials
as its rows, in increasing coefficient order [Roth2006], Problem 5.6(1). -/
theorem inv_vandermonde_transpose_eq_lagrange {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) :
    (Matrix.vandermonde α).transpose⁻¹ =
      Matrix.of (fun i (j : Fin n) => (Lagrange.basis univ α i).coeff (j : ℕ)) := by
  classical
  apply Matrix.inv_eq_left_inv
  ext i j
  have hdeg : (Lagrange.basis univ α i).natDegree < n := by
    rw [Lagrange.natDegree_basis hα.injOn (mem_univ i), card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Fin.pos i) Nat.one_pos
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have he :
      (∑ l : Fin n, (Lagrange.basis univ α i).coeff l * α j ^ (l : ℕ)) =
        (Lagrange.basis univ α i).eval (α j) :=
    (Fin.sum_univ_eq_sum_range
      (fun l => (Lagrange.basis univ α i).coeff l * α j ^ l) n).trans
      (eval_eq_sum_range' hdeg (α j)).symm
  rw [he]
  by_cases hij : i = j
  · subst j
    rw [Lagrange.eval_basis_self hα.injOn (mem_univ i), Matrix.one_apply_eq]
  · rw [Lagrange.eval_basis_of_ne hij (mem_univ j), Matrix.one_apply_ne hij]

/-- The last column of the inverse Vandermonde matrix consists of the reciprocals
of the nodal derivative at the locators [Roth2006], Problem 5.6(2). -/
theorem inv_vandermonde_transpose_apply_last {n : ℕ} {α : Fin (n + 1) → F}
    (hα : Function.Injective α) (i : Fin (n + 1)) :
    (Matrix.vandermonde α).transpose⁻¹ i (Fin.last n) =
      ((Lagrange.nodal univ α).derivative.eval (α i))⁻¹ := by
  rw [inv_vandermonde_transpose_eq_lagrange hα, Matrix.of_apply]
  have hd := Lagrange.natDegree_basis hα.injOn (mem_univ i)
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
  change (Lagrange.basis univ α i).coeff n = _
  calc
    _ = (Lagrange.basis univ α i).leadingCoeff :=
      (congrArg (Lagrange.basis univ α i).coeff hd).symm
    _ = Lagrange.nodalWeight univ α i := by
      rw [Lagrange.leadingCoeff_basis hα.injOn (mem_univ i), Lagrange.nodalWeight,
        prod_inv_distrib]
    _ = _ := Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)

/-- Multiplying the normalized parity check by the inverse Vandermonde selects
the first `r` coordinates [Roth2006], Problem 5.7(2). In particular its last
`n-r` columns are zero. -/
theorem grsParityCheck_mul_inv_vandermonde_transpose {n r : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hr : r ≤ n) :
    grsParityCheck α 1 r * (Matrix.vandermonde α).transpose⁻¹ =
      (1 : Matrix (Fin n) (Fin n) F).submatrix (Fin.castLE hr) id := by
  have hdet : IsUnit (Matrix.vandermonde α).transpose.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have h := Matrix.mul_nonsing_inv (Matrix.vandermonde α).transpose hdet
  ext i j
  have hij := congrFun (congrFun h (Fin.castLE hr i)) j
  simpa only [Matrix.mul_apply, grsParityCheck, Matrix.of_apply, Pi.one_apply, one_mul,
    Matrix.submatrix_apply, Function.id_def, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Fin.val_castLE] using hij

/-- The normalized parity check of codimension one has a one-dimensional kernel
spanned by the barycentric weights. Thus the weights in [Roth2006], Problem 5.7(1)
are determined up to a common scalar. -/
theorem mem_grsParityCheck_iff_smul_nodalWeight {n : ℕ} {α : Fin (n + 1) → F}
    {w : Fin (n + 1) → F} (hα : Function.Injective α) :
    w ∈ parityCheckCode (grsParityCheck α 1 n) ↔
      ∃ b : F, w = fun i => b * Lagrange.nodalWeight univ α i := by
  have h := parityCheckCode_grsParityCheck (k := 1) (N := n + 1)
    (v := (1 : Fin (n + 1) → F)) (by omega) hα (fun _ => one_ne_zero)
  rw [show n + 1 - 1 = n by omega] at h
  simp only [Pi.one_apply, div_one] at h
  rw [h, mem_generalizedReedSolomon]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hy
    have hp' : p.natDegree = 0 := by
      by_cases hz : p = 0
      · simp only [hz, natDegree_zero]
      · have ht := (natDegree_lt_iff_degree_lt hz).mpr hp
        omega
    refine ⟨p.coeff 0, funext fun i => ?_⟩
    change Lagrange.nodalWeight univ α i * p.eval (α i) =
      p.coeff 0 * Lagrange.nodalWeight univ α i
    have he : p.eval (α i) = p.coeff 0 :=
      (congrArg (eval (α i)) (eq_C_of_natDegree_eq_zero hp')).trans eval_C
    rw [he, mul_comm]
  · rintro ⟨b, rfl⟩
    refine ⟨fun _ => b, ?_, funext fun i => mul_comm _ _⟩
    exact mem_reedSolomon.mpr ⟨C b, degree_C_le.trans_lt (by decide), funext fun _ => eval_C⟩


/-- The last columns of the inverse Vandermonde generate the normalized
parity-check kernel [Roth2006], Problem 5.7(3). Transposing the displayed
generator gives Roth's last rows. -/
theorem parityCheckCode_grsParityCheck_eq_range_inv_vandermonde_transpose
    {r k : ℕ} {α : Fin (r + k) → F} (hα : Function.Injective α) :
    parityCheckCode (grsParityCheck α 1 r) =
      LinearMap.range
        (((Matrix.vandermonde α).transpose⁻¹).submatrix id (Fin.natAdd r)).mulVecLin := by
  let X := (Matrix.vandermonde α).transpose
  let B := X⁻¹
  have hdet : IsUnit X.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hα
  have hXB : X * B = 1 := Matrix.mul_nonsing_inv _ hdet
  have hBX : B * X = 1 := Matrix.nonsing_inv_mul _ hdet
  have hcheck (w : Fin (r + k) → F) (i : Fin r) :
      (grsParityCheck α 1 r *ᵥ w) i = (X *ᵥ w) (i.castAdd k) := by
    simp only [Matrix.mulVec, dotProduct, grsParityCheck, Matrix.of_apply, Pi.one_apply,
      one_mul, X, Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.val_castAdd]
  have htail (w : Fin k → F) :
      (B.submatrix id (Fin.natAdd r)) *ᵥ w = B *ᵥ Fin.addCases 0 w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
  ext w
  rw [mem_parityCheckCode, LinearMap.mem_range]
  constructor
  · intro hw
    let u := X *ᵥ w
    have hu (i : Fin r) : u (i.castAdd k) = 0 :=
      (hcheck w i).symm.trans (congrFun hw i)
    have heq : Fin.addCases (0 : Fin r → F) (fun i => u (Fin.natAdd r i)) = u := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, hu]
        rfl
      · rw [Fin.addCases_right]
    refine ⟨fun i => u (Fin.natAdd r i), ?_⟩
    change (B.submatrix id (Fin.natAdd r)) *ᵥ _ = w
    rw [htail, heq, Matrix.mulVec_mulVec, hBX, Matrix.one_mulVec]
  · rintro ⟨u, rfl⟩
    change grsParityCheck α 1 r *ᵥ ((B.submatrix id (Fin.natAdd r)) *ᵥ u) = 0
    funext i
    rw [hcheck, htail, Matrix.mulVec_mulVec, hXB, Matrix.one_mulVec, Fin.addCases_left]

end Cslib.Code
