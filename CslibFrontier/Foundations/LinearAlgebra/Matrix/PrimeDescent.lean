/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.NumberTheory.PrimeAvoidance
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Specializing integer row relations at a small prime

The prime descent in Section 17 of [OpenAI2026HamiltonianPermanent] clears a
rational row relation by a maximal minor. Avoiding the prime factors of this
minor preserves the relation over every extension of the chosen prime field.

## Main results

* `Matrix.mem_rowSpan_iff_annihilates_kernel` tests row membership on kernel vectors.
* `Matrix.exists_bounded_row_denominator` clears coefficients with a common minor.
* `Matrix.exists_prime_preserving_rowSpan` chooses one prime for all the row relations.
-/

public section

namespace Matrix

open Submodule Finset

variable {m n : Type*}

/-- The row span consists of exactly the linear forms vanishing on the kernel. -/
theorem mem_rowSpan_iff_annihilates_kernel [Finite m] [Fintype n]
    {K : Type*} [Field K] (A : Matrix m n K) (u : n → K) :
    u ∈ span K (Set.range A.row) ↔ ∀ v, A *ᵥ v = 0 → u ⬝ᵥ v = 0 := by
  classical
  let _ := Fintype.ofFinite m
  constructor
  · rw [← range_vecMulLinear]
    rintro ⟨w, rfl⟩ v hv
    change (w ᵥ* A) ⬝ᵥ v = 0
    rw [← dotProduct_mulVec, hv, dotProduct_zero]
  · intro h
    let E := dotProductEquiv K n
    have hker : ⨅ i, LinearMap.ker (E (A.row i)) ≤ LinearMap.ker (E u) := by
      intro v hv
      exact h v (funext fun i => (Submodule.mem_iInf _).mp hv i)
    obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun K).mp (mem_span_of_iInf_ker_le_ker hker)
    apply (mem_span_range_iff_exists_fun K).mpr
    exact ⟨w, E.injective (by simpa only [map_sum, map_smul] using hw)⟩

/-- A single bounded nonzero determinant clears every rational row relation of
an integer matrix. The bound depends on the rank and entry height. -/
theorem exists_bounded_row_denominator [Finite m] [Finite n]
    (A : Matrix m n ℤ) (B : ℕ) (hB : ∀ i j, |A i j| ≤ B) :
    let Q := A.map (Int.castRingHom ℚ)
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (Nat.factorial Q.rank * B ^ Q.rank : ℕ) ∧
      ∀ u : n → ℤ, (fun j => (u j : ℚ)) ∈ span ℚ (Set.range Q.row) →
        d • u ∈ span ℤ (Set.range A.row) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let Q := A.map (Int.castRingHom ℚ)
  obtain ⟨r, c, _, _, hdet⟩ := exists_submatrix_det_ne_zero Q
  let S := (A.submatrix r c).transpose
  let d := S.det
  have hcast : (d : ℚ) = (Q.submatrix r c).det := by
    rw [show d = (A.submatrix r c).det from det_transpose _]
    exact (Int.castRingHom ℚ).map_det _
  have hd : d ≠ 0 := by
    intro h
    simp [← hcast, h] at hdet
  have hsize : |d| ≤ (Nat.factorial Q.rank * B ^ Q.rank : ℕ) := by
    simpa [d, nsmul_eq_mul] using det_le (abv := AbsoluteValue.abs)
      (show ∀ i j, |S i j| ≤ B from fun i j => hB (r j) (c i))
  refine ⟨d, hd, hsize, ?_⟩
  intro u hu
  let T := Q.submatrix r id
  have hrows : LinearIndependent ℚ T.row := by
    let π : (n → ℚ) →ₗ[ℚ] (Fin Q.rank → ℚ) := LinearMap.pi fun i => LinearMap.proj (c i)
    exact LinearIndependent.of_comp π (linearIndependent_row_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)))
  have hspan : span ℚ (Set.range T.row) = span ℚ (Set.range Q.row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact span_mono (fun _ ⟨i, hi⟩ => ⟨r i, hi⟩)
    · rw [finrank_span_range_row, finrank_span_eq_card hrows, Fintype.card_fin]
  rw [← hspan, ← range_vecMulLinear] at hu
  obtain ⟨v, hv⟩ := hu
  have hcol (j : n) : ∑ i, v i * (A (r i) j : ℚ) = (u j : ℚ) := congrFun hv j
  have hS : S.map (Int.castRingHom ℚ) *ᵥ v = fun i => (u (c i) : ℚ) := by
    funext i
    simpa [S, mulVec, dotProduct, mul_comm] using hcol (c i)
  let z := S.cramer (u ∘ c)
  have hz : (fun i => (z i : ℚ)) = (d : ℚ) • v :=
    map_cramer_eq_det_smul (Int.castRingHom ℚ) hS
  have hzrow : d • u = ∑ i, z i • A.row (r i) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [fun i => congrFun hz i, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    rw [← hcol j]
    rfl
  rw [hzrow]
  exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨r i, rfl⟩)

private theorem cast_mem_rowSpan {K : Type*} [Field K] (A : Matrix m n ℤ)
    {u : n → ℤ} (hu : u ∈ span ℤ (Set.range A.row)) :
    (fun j => (u j : K)) ∈ span K (Set.range (A.map (Int.castRingHom K)).row) := by
  induction hu using Submodule.span_induction with
  | mem v hv => obtain ⟨i, rfl⟩ := hv; exact subset_span ⟨i, rfl⟩
  | zero => simp only [Pi.zero_apply, Int.cast_zero]; exact zero_mem _
  | add x y _ _ hx hy => simpa [Pi.add_def] using add_mem hx hy
  | smul z v _ hv => simpa [Pi.smul_def, smul_eq_mul] using smul_mem _ (z : K) hv

/-- One prime of polynomial numerical size in the denominator bit bound preserves
every integral vector in the rational row span, over every extension field. The
positive exceptional factor allows simultaneous specialization of fixed constants. -/
theorem exists_prime_preserving_rowSpan [Finite m] [Finite n]
    (A : Matrix m n ℤ) (B b E : ℕ)
    (hB : ∀ i j, |A i j| ≤ B) (hE : 0 < E)
    (hb : E * (Nat.factorial (A.map (Int.castRingHom ℚ)).rank *
      B ^ (A.map (Int.castRingHom ℚ)).rank) < 2 ^ b) :
    ∃ p, p.Prime ∧ p ≤ (6 * (b + 1)) ^ 2 ∧ ¬p ∣ E ∧
      ∀ (K : Type*) [Field K] [CharP K p] (u : n → ℤ),
        (fun j => (u j : ℚ)) ∈ span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) →
        (fun j => (u j : K)) ∈ span K (Set.range (A.map (Int.castRingHom K)).row) := by
  obtain ⟨d, hd, hsize, hden⟩ := exists_bounded_row_denominator A B hB
  let r := (A.map (Int.castRingHom ℚ)).rank
  have hsize' : d.natAbs ≤ Nat.factorial r * B ^ r := by
    exact_mod_cast (Int.natCast_natAbs d ▸ hsize : (d.natAbs : ℤ) ≤ _)
  obtain ⟨p, hp, hpb, hgood⟩ := Nat.exists_prime_not_dvd_of_lt_two_pow
    (Nat.mul_pos hE (Int.natAbs_pos.mpr hd))
    (lt_of_le_of_lt (Nat.mul_le_mul_left E hsize') hb)
  refine ⟨p, hp, hpb, fun h => hgood (dvd_mul_of_dvd_left h _), ?_⟩
  intro K _ _ u hu
  have hdK : (d : K) ≠ 0 := by
    intro h
    have hdiv := (CharP.intCast_eq_zero_iff K p d).mp h
    exact hgood (dvd_mul_of_dvd_right (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv) _)
  have h := cast_mem_rowSpan (K := K) A (hden u hu)
  have hcast : (fun j => ((d • u) j : K)) = (d : K) • fun j => (u j : K) := by
    ext j
    simp [smul_eq_mul]
  rw [hcast] at h
  simpa [smul_smul, hdK] using smul_mem _ (d : K)⁻¹ h

end Matrix
