/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachineRank
public import CslibFrontier.Foundations.Data.Code.RationalSeries
import CslibFrontier.Foundations.Data.Code.LinearStateMachineRealization
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.MaximalMinor
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generator matrices of one convolutional code

A convolutional code is the span over the power series of the rows of a matrix with independent
rows, whose entries are quotients of polynomials. Two such matrices span the same code exactly when
they differ by a matrix that is nonsingular at zero. So the rank of a generator at zero belongs to
the code. It is full exactly when the code has a systematic generator, and exactly when all lossless
linear state machines that present the code are deterministic. Here a generator is systematic if it
contains the identity matrix in some columns, which need not be the first ones.

## Main results

* `Cslib.Code.span_row_eq_iff`: the change of generator.
* `Cslib.Code.systematic_tfae`: the codes with a systematic generator.
* `Cslib.Code.exists_systematic_supercode`: a polynomial generator whose maximal minors are not all
  divisible by `X ^ (r + 1)` generates a code between `X ^ r C'` and `C'` for a code `C'` with a
  systematic generator.
* `Cslib.Code.LinearStateMachine.range_output_constant`: a generator with constant entries.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problems 14.20 and 14.21, pp. 511–512, and
  Problem 14.33, p. 517][Roth2006]
-/

public section

open Matrix Submodule

namespace Cslib.Code

variable {k n : ℕ}

/-- Two matrices with the same number of rows, the first with independent rows, span the same module
exactly when they differ by an invertible matrix. -/
private theorem span_row_eq_iff_isUnit {R : Type*} [CommRing R] {A A' : Matrix (Fin k) (Fin n) R}
    (hA : LinearIndependent R A.row) :
    span R (Set.range A'.row) = span R (Set.range A.row) ↔
      ∃ T : Matrix (Fin k) (Fin k) R, IsUnit T.det ∧ A' = T * A := by
  have factor {B B' : Matrix (Fin k) (Fin n) R}
      (h : span R (Set.range B'.row) ≤ span R (Set.range B.row)) :
      ∃ T : Matrix (Fin k) (Fin k) R, B' = T * B := by
    have (i : Fin k) : ∃ t : Fin k → R, t ᵥ* B = B' i := by
      have := h (subset_span ⟨i, rfl⟩)
      rwa [← range_vecMulLinear] at this
    choose T hT using this
    exact ⟨Matrix.of T, funext fun i => (hT i).symm⟩
  have le (T : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
      span R (Set.range (T * B).row) ≤ span R (Set.range B.row) := by
    rw [← range_vecMulLinear, ← range_vecMulLinear]
    rintro _ ⟨v, rfl⟩
    exact ⟨v ᵥ* T, by simp only [vecMulLinear_apply, vecMul_vecMul]⟩
  constructor
  · intro h
    obtain ⟨T, hT⟩ := factor h.le
    obtain ⟨S, hS⟩ := factor h.ge
    refine ⟨T, ?_, hT⟩
    have : S * T = 1 := by
      refine ext_of_single_vecMul fun i => vecMul_injective_iff.mpr hA ?_
      simp only [vecMul_vecMul, Matrix.mul_assoc, ← hT, ← hS, Matrix.one_mul]
    exact isUnit_det_of_left_inverse this
  · rintro ⟨T, hT, rfl⟩
    refine le_antisymm (le T A) ?_
    have := le T⁻¹ (T * A)
    rwa [nonsing_inv_mul_cancel_left _ _ hT] at this

section

variable {F : Type*} [Field F]

private theorem isUnit_det_iff {T : Matrix (Fin k) (Fin k) (PowerSeries F)} :
    IsUnit T.det ↔ (T.map PowerSeries.constantCoeff).det ≠ 0 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, RingHom.map_det]
  rfl

/-- [Roth2006], Problem 14.21, pp. 511–512. Two matrices over the rational power series, the first
with independent rows, generate the same code exactly when they differ by a matrix over the rational
power series that is nonsingular at zero. -/
theorem span_row_eq_iff {A A' : Matrix (Fin k) (Fin n) (PowerSeries F)}
    (hA : LinearIndependent (PowerSeries F) A.row) (hr : ∀ i j, A i j ∈ rationalSeries F)
    (hr' : ∀ i j, A' i j ∈ rationalSeries F) :
    span (PowerSeries F) (Set.range A'.row) = span (PowerSeries F) (Set.range A.row) ↔
      ∃ T : Matrix (Fin k) (Fin k) (PowerSeries F), (∀ i j, T i j ∈ rationalSeries F) ∧
        (T.map PowerSeries.constantCoeff).det ≠ 0 ∧ A' = T * A := by
  rw [span_row_eq_iff_isUnit hA]
  refine exists_congr fun T => ?_
  rw [isUnit_det_iff]
  refine ⟨fun ⟨hT, h⟩ => ⟨?_, hT, h⟩, fun h => h.2⟩
  obtain ⟨f, hf⟩ := ForMathlib.Matrix.exists_det_ne_zero_of_linearIndependent hA
  have e : (A.submatrix id f)ᵀ * Tᵀ = (A'.submatrix id f)ᵀ := by
    rw [← transpose_mul, h]
    rfl
  exact fun i j => mem_rationalSeries_of_mul_eq ((det_transpose _).trans_ne hf) (fun _ _ => hr _ _)
    (fun _ _ => hr' _ _) e j i

private theorem rank_map_mul {A : Matrix (Fin k) (Fin n) (PowerSeries F)}
    {T : Matrix (Fin k) (Fin k) (PowerSeries F)} :
    (T * A).map PowerSeries.constantCoeff =
      T.map PowerSeries.constantCoeff * A.map PowerSeries.constantCoeff :=
  Matrix.map_mul

/-- Every generator of a code has the same rank at zero. -/
private theorem rank_constantCoeff_eq {A A' : Matrix (Fin k) (Fin n) (PowerSeries F)}
    (hA : LinearIndependent (PowerSeries F) A.row)
    (h : span (PowerSeries F) (Set.range A'.row) = span (PowerSeries F) (Set.range A.row)) :
    (A'.map PowerSeries.constantCoeff).rank = (A.map PowerSeries.constantCoeff).rank := by
  obtain ⟨T, hT, rfl⟩ := (span_row_eq_iff_isUnit hA).mp h
  rw [rank_map_mul]
  refine rank_mul_eq_right_of_isUnit_det _ _ ?_
  exact isUnit_iff_ne_zero.mpr (isUnit_det_iff.mp hT)

/-- Full rank at zero gives a systematic generator, by inverting a minor. -/
private theorem exists_systematic {A : Matrix (Fin k) (Fin n) (PowerSeries F)}
    (hr : ∀ i j, A i j ∈ rationalSeries F)
    (h : (A.map PowerSeries.constantCoeff).rank = k) :
    ∃ A' : Matrix (Fin k) (Fin n) (PowerSeries F), (∀ i j, A' i j ∈ rationalSeries F) ∧
      span (PowerSeries F) (Set.range A'.row) = span (PowerSeries F) (Set.range A.row) ∧
        ∃ f : Fin k → Fin n, A'.submatrix id f = 1 := by
  obtain ⟨f, hf⟩ := (ForMathlib.Matrix.rank_eq_card_iff_exists_det_ne_zero _).mp
    (h.trans (Fintype.card_fin k).symm)
  let M := A.submatrix id f
  have hM : IsUnit M.det := isUnit_det_iff.mpr hf
  have hone : (M⁻¹ * A).submatrix id f = 1 := (nonsing_inv_mul M hM :)
  have hA : LinearIndependent (PowerSeries F) A.row := by
    rw [← vecMul_injective_iff]
    intro u v e
    have : u ᵥ* M = v ᵥ* M := congrArg (· ∘ f) e
    exact vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det M).mpr hM) this
  refine ⟨M⁻¹ * A, mem_rationalSeries_of_mul_eq hM.ne_zero (fun _ _ => hr _ _) hr
    (mul_nonsing_inv_cancel_left _ _ hM), ?_, f, hone⟩
  exact (span_row_eq_iff_isUnit hA).mpr ⟨M⁻¹, isUnit_nonsing_inv_det M hM, rfl⟩

/-- [Roth2006], Problem 14.33, part 1, p. 517. For a generator `A` of a convolutional code over a
field the following are equivalent: `A` has full rank at zero; the code has a generator that
contains the identity matrix in some columns; every lossless linear state machine that presents the
code is deterministic. -/
theorem systematic_tfae {A : Matrix (Fin k) (Fin n) (PowerSeries F)}
    (hA : LinearIndependent (PowerSeries F) A.row) (hr : ∀ i j, A i j ∈ rationalSeries F) :
    [(A.map PowerSeries.constantCoeff).rank = k,
      ∃ A' : Matrix (Fin k) (Fin n) (PowerSeries F), (∀ i j, A' i j ∈ rationalSeries F) ∧
        span (PowerSeries F) (Set.range A'.row) = span (PowerSeries F) (Set.range A.row) ∧
          ∃ f : Fin k → Fin n, A'.submatrix id f = 1,
      ∀ (m : ℕ) (G : LinearStateMachine F k n m), G.encoder.Lossless →
        Set.range (G.output 0) = {c | LinearStateMachine.series c ∈
          span (PowerSeries F) (Set.range A.row)} → G.Deterministic].TFAE := by
  tfae_have 1 → 2 := exists_systematic hr
  tfae_have 2 → 1 := by
    rintro ⟨A', -, hs, f, hf⟩
    rw [← rank_constantCoeff_eq hA hs]
    refine ((ForMathlib.Matrix.rank_eq_card_iff_exists_det_ne_zero _).mpr ⟨f, ?_⟩).trans
      (Fintype.card_fin k)
    change ((A'.submatrix id f).map PowerSeries.constantCoeff).det ≠ 0
    rw [hf, Matrix.map_one _ (map_zero _) (map_one _), det_one]
    exact one_ne_zero
  tfae_have 1 → 3 := by
    intro h m G _ hG
    rw [G.deterministic_iff_rank]
    refine (rank_constantCoeff_eq hA (SetLike.ext fun v => ?_)).trans h
    obtain ⟨c, rfl⟩ := LinearStateMachine.series_surjective v
    exact Set.ext_iff.mp (G.range_output.symm.trans hG) c
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨m, G, hG, hl, -⟩ := LinearStateMachine.exists_response_eq A hA hr
    rw [← hG]
    exact G.deterministic_iff_rank.mp (h m G hl (by rw [G.range_output, hG]))
  tfae_finish

open Polynomial in
/-- One step removes a factor `X` from every maximal minor. -/
private theorem exists_reduction (r : ℕ) (A : Matrix (Fin k) (Fin n) F[X]) (f : Fin k → Fin n)
    (hf : ¬ X ^ (r + 1) ∣ (A.submatrix id f).det) :
    ∃ (A' : Matrix (Fin k) (Fin n) F[X]) (S R : Matrix (Fin k) (Fin k) F[X]),
      (A'.map (fun p : F[X] => p.coeff 0)).rank = k ∧ A = S * A' ∧ (X ^ r : F[X]) • A' = R * A := by
  classical
  induction r generalizing A with
  | zero =>
    refine ⟨A, 1, 1, ?_, (Matrix.one_mul A).symm, by simp⟩
    refine ((ForMathlib.Matrix.rank_eq_card_iff_exists_det_ne_zero _).mpr ⟨f, fun h => hf ?_⟩).trans
      (Fintype.card_fin k)
    rw [zero_add, pow_one, X_dvd_iff]
    have h' := RingHom.map_det constantCoeff (A.submatrix id f)
    rw [constantCoeff_apply] at h'
    exact h'.trans h
  | succ r ih =>
    by_cases hA : (A.map (fun p : F[X] => p.coeff 0)).rank = k
    · exact ⟨A, 1,
        (X ^ (r + 1) : F[X]) • (1 : Matrix (Fin k) (Fin k) F[X]), hA, (Matrix.one_mul A).symm,
        by rw [Matrix.smul_mul, Matrix.one_mul]⟩
    obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_of_rank_lt
      (A.map fun p : F[X] => p.coeff 0)
      ((rank_le_card_height _).lt_of_ne fun h => hA (h.trans (Fintype.card_fin k)))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hdvd (j : Fin n) : X ∣ ((C ∘ v) ᵥ* A) j := by
      rw [X_dvd_iff]
      have := congrFun hvA j
      simpa [vecMul, dotProduct, finsetSum_coeff] using this
    choose w hw using hdvd
    let V : Matrix (Fin k) (Fin k) F[X] := updateRow 1 i (C ∘ v)
    have hV : V.det = C (v i) := by
      rw [← cramer_transpose_apply, transpose_one, cramer_one]
      rfl
    let E : Matrix (Fin k) (Fin k) F[X] := diagonal (Function.update 1 i X)
    have hE : E.det = X := by simp [E, det_diagonal, Finset.prod_update_of_mem]
    let B := updateRow A i w
    have hVA : V * A = E * B := by
      ext1 a j
      rw [diagonal_mul]
      by_cases ha : a = i
      · subst ha
        simp only [B, updateRow_self, Function.update_self, ← hw]
        simp [V, Matrix.mul_apply_eq_vecMul]
      · simp only [B, updateRow_ne ha, Function.update_of_ne ha, Pi.one_apply, one_mul]
        rw [Matrix.mul_apply_eq_vecMul, show V a = (1 : Matrix (Fin k) (Fin k) F[X]) a from
          updateRow_ne ha, ← Matrix.mul_apply_eq_vecMul, Matrix.one_mul]
    have hVu : IsUnit V.det := hV ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hi)
    have hB : ¬ X ^ (r + 1) ∣ (B.submatrix id f).det := by
      intro h
      apply hf
      rw [← hVu.dvd_mul_left, ← det_mul, show V * A.submatrix id f = E * B.submatrix id f from
        congrArg (·.submatrix id f) hVA, det_mul, hE, pow_succ']
      exact mul_dvd_mul_left X h
    obtain ⟨A', S, R, h₁, h₂, h₃⟩ := ih B hB
    refine ⟨A', V⁻¹ * (E * S), R * (E.adjugate * V), h₁, ?_, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h₂, ← hVA, nonsing_inv_mul_cancel_left _ _ hVu]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hVA, ← Matrix.mul_assoc E.adjugate, adjugate_mul, hE,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← h₃, smul_smul, pow_succ']

open Polynomial in
/-- [Roth2006], Problem 14.33, part 2, p. 517. Let `A` be a polynomial generator of a code `C`, and
let `X ^ (r + 1)` not divide the determinant on the columns `f`. Then there is a code `C'` with a
polynomial generator `A'`, and with a generator that contains the identity matrix, such that
`C ⊆ C'` and `X ^ r C' ⊆ C`. The source takes the largest `r` for which `X ^ r` divides all maximal
minors. -/
theorem exists_systematic_supercode (A : Matrix (Fin k) (Fin n) F[X]) (f : Fin k → Fin n) {r : ℕ}
    (hf : ¬ X ^ (r + 1) ∣ (A.submatrix id f).det) :
    ∃ A' : Matrix (Fin k) (Fin n) F[X],
      (∃ A'' : Matrix (Fin k) (Fin n) (PowerSeries F), (∀ i j, A'' i j ∈ rationalSeries F) ∧
        span (PowerSeries F) (Set.range A''.row) =
          span (PowerSeries F) (Set.range (A'.map coeToPowerSeries.ringHom).row) ∧
            ∃ f : Fin k → Fin n, A''.submatrix id f = 1) ∧
      span (PowerSeries F) (Set.range (A.map coeToPowerSeries.ringHom).row) ≤
        span (PowerSeries F) (Set.range (A'.map coeToPowerSeries.ringHom).row) ∧
      ∀ c ∈ span (PowerSeries F) (Set.range (A'.map coeToPowerSeries.ringHom).row),
        (PowerSeries.X ^ r : PowerSeries F) • c ∈
          span (PowerSeries F) (Set.range (A.map coeToPowerSeries.ringHom).row) := by
  obtain ⟨A', S, R, h₁, h₂, h₃⟩ := exists_reduction r A f hf
  refine ⟨A', exists_systematic (fun i j => coe_mem_rationalSeries _) ?_, ?_, ?_⟩
  · rw [Matrix.map_map]
    convert h₁ using 3
    funext p
    exact constantCoeff_coe p
  · rw [← range_vecMulLinear, ← range_vecMulLinear]
    rintro _ ⟨v, rfl⟩
    refine ⟨v ᵥ* S.map coeToPowerSeries.ringHom, ?_⟩
    rw [vecMulLinear_apply, vecMulLinear_apply, vecMul_vecMul, ← Matrix.map_mul, ← h₂]
  · rw [← range_vecMulLinear, ← range_vecMulLinear]
    rintro _ ⟨v, rfl⟩
    refine ⟨v ᵥ* R.map coeToPowerSeries.ringHom, ?_⟩
    rw [vecMulLinear_apply, vecMulLinear_apply, vecMul_vecMul, ← Matrix.map_mul, ← h₃,
      Matrix.map_smul' _ _ _ (map_mul _), vecMul_smul, map_pow]
    simp

end

namespace LinearStateMachine

variable {F : Type*} [CommRing F]

/-- [Roth2006], Problem 14.20, p. 511. A code whose generator has constant entries consists of the
sequences over the row space of the generator. So the labels at the start of the code words are the
block code with this generator, which is part 2. A machine with no state coordinates, and thus with
a single state, presents the code. -/
theorem range_output_constant (A : Matrix (Fin k) (Fin n) F) :
    {c | series c ∈ span (PowerSeries F) (Set.range (A.map PowerSeries.C).row)} =
        {c | ∀ t, c t ∈ span F (Set.range A.row)} ∧
      Set.range ((⟨0, 0, 0, A⟩ : LinearStateMachine F k n 0).output 0) =
        {c | series c ∈ span (PowerSeries F) (Set.range (A.map PowerSeries.C).row)} := by
  constructor
  · ext c
    simp only [Set.mem_ofPred_eq]
    rw [← range_vecMulLinear, ← range_vecMulLinear]
    constructor
    · rintro ⟨v, hv⟩ t
      obtain ⟨u, rfl⟩ := series_surjective v
      rw [vecMulLinear_apply, ← series_vecMul] at hv
      exact ⟨u t, congrFun (series_injective hv) t⟩
    · intro h
      choose u hu using h
      refine ⟨series u, ?_⟩
      rw [vecMulLinear_apply, ← series_vecMul]
      exact congrArg series (funext hu)
  · rw [range_output]
    congr! 5
    funext j
    simp [response, Matrix.row]

end LinearStateMachine

end Cslib.Code
