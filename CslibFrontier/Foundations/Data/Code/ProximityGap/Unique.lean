/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.BerlekampWelch
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolynomialDegree
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateResultant
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Proximity gaps for Reed–Solomon codes in the unique-decoding regime

This module proves correlated agreement and proximity gaps for Reed–Solomon codes in the
unique-decoding regime `2 * e + k ≤ |ι|` over arbitrary fields, following Ben-Sasson, Carmon,
Ishai, Kopparty, and Saraf [BenSassonCarmonIshaiKoppartySaraf2020], Theorem 4.1 (affine lines),
Theorem 6.1 (parameterized curves), and Theorem 1.2 (the finite-field proximity-gap dichotomy).

## Mathematical overview

Let `α : ι → F` be distinct evaluation points with `n = |ι|` and let `e, k : ℕ` satisfy
`2 * e + k ≤ n`. Given `d + 1` words `u : Fin (d + 1) → (ι → F)` and a finite set `S : Finset F`
of size strictly greater than `d * n` such that every curve point `∑ j, z ^ (j : ℕ) • u j`
(`z ∈ S`) lies within Hamming distance `e` of `reedSolomon α k`, there exists a single shared
coordinate subset `D' : Finset ι` of size at least `n - e` together with codewords
`v : Fin (d + 1) → (ι → F)` in `reedSolomon α k` such that `u j i = v j i` for all `i ∈ D'` and
all `j` (`Cslib.Code.exists_correlatedAgreement_curve_unique`). Specializing `d = 1` yields
correlated agreement on affine lines `u₀ + z • u₁` above the exact threshold `n < #S`
(`Cslib.Code.exists_correlatedAgreement_unique`).

The proof follows the bivariate Berlekamp–Welch interpolation strategy of
[BenSassonCarmonIshaiKoppartySaraf2020, Section 4]:
1. Form the `n × (2 * e + k + 1)` Berlekamp–Welch linear system over `F[Z]` whose first `k + e`
   columns have `Z`-degree `0` and whose last `e + 1` columns have `Z`-degree at most `d`.
2. Show the system has nontrivial kernel over `FractionRing F[Z]` (using
   `Cslib.Code.BerlekampWelch.exists_isSolution` at every `z ∈ S` to annihilate any square full
   minor of `Z`-degree at most `d * (e + 1) < #S`) and extract a nonzero polynomial kernel vector
   `(A, B) ∈ F[Z][X] × F[Z][X]` via `Matrix.cramer` on a maximal independent column subset, giving
   `deg_X A < k + e`, `deg_X B ≤ e`, `deg_Z A ≤ d * (e + 1)`, and `deg_Z B ≤ d * e`.
3. Divide out the `F[Z]`-content of `B` (using Lagrange interpolation on `k + e` points to show it
   also divides `A`), obtaining primitive `B` so that `B(X, z) ≠ 0` for every `z : F`.
4. Factor out `g = gcd A B` in the GCD domain `F[Z][X]` to obtain relatively prime `A₀, B₀`, and
   apply a padded Sylvester resultant multiplicity bound symmetrically in both `X` and `Z` (via
   `Polynomial.Bivariate.swap`). The two resultant degree bounds force `deg_Z B₀ ≤ d * deg_X B₀`
   and `deg_X B₀ * #S ≤ d * n * deg_X B₀`, forcing `B₀` to be a nonzero scalar in `F`.
5. Thus `B ∣ A` in `F[Z][X]`, and the quotient `P = A / B` has `X`-degree `< k` and agrees with
   `∑ j, u j i * Z ^ j` on `D' = {i | B(α i, Z) ≠ 0}` of size at least `n - e`.

## Main results

* `Cslib.Code.hammingDist_curve_le_of_eq_on`: shared agreement of `d + 1` words on a subset of
  size at least `|ι| - e` implies Hamming distance at most `e` at every point on the curve.
* `Cslib.Code.hammingDist_add_smul_le_of_eq_on`: line specialization of
  `Cslib.Code.hammingDist_curve_le_of_eq_on`.
* `Cslib.Code.exists_correlatedAgreement_curve_unique`: correlated agreement on parameterized
  curves of degree `d` in the unique-decoding regime when `d * |ι| < #S`
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]).
* `Cslib.Code.exists_correlatedAgreement_unique`: correlated agreement on affine lines
  `u₀ + z • u₁` in the unique-decoding regime when `|ι| < #S`
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 4.1]).
* `Cslib.Code.exists_uniqueMaximal_correlatedAgreement_of_exists`: generic uniqueness step in the
  unique-decoding regime: given an existing correlated-agreement witness for any indexed word
  family, upgrades it to the unique maximal shared agreement set and unique codewords.
* `Cslib.Code.exists_uniqueMaximal_correlatedAgreement_curve_unique`: unique maximal agreement set
  and unique codewords on degree-`d` parameterized curves in the unique-decoding regime
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.5 & Theorem 6.1]).
* `Cslib.Code.exists_uniqueMaximal_correlatedAgreement_unique`: unique maximal agreement set and
  unique codewords on affine lines in the unique-decoding regime
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.4, Theorem 4.1 & Remark 4.1]).
* `Cslib.Code.proximityGap_curve_unique`: finite-field proximity-gap dichotomy for parameterized
  curves in the unique-decoding regime.
* `Cslib.Code.proximityGap_unique`: finite-field proximity-gap dichotomy for affine lines in the
  unique-decoding regime ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.2]).

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Code

open Finset Polynomial
open scoped Polynomial.Bivariate

variable {F ι : Type*} [Field F]

/-! ### Private algebraic helpers: degree bounds, Gauss coprimality, and Sylvester resultants -/

section Helpers

private lemma card_filter_eval_ne_zero_ge {R : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq R] {β : ι → R} (hβ : Function.Injective β)
    {p : R[X]} (hp : p ≠ 0) :
    Fintype.card ι - p.natDegree ≤ (Finset.univ.filter fun i => p.eval (β i) ≠ 0).card := by
  have hcompl : (Finset.univ.filter fun i => p.eval (β i) = 0).card ≤ p.natDegree :=
    Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hp hβ.injOn fun _ hi => (mem_filter.1 hi).2
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i => p.eval (β i) = 0)
  rw [card_univ] at htot
  change _ + (Finset.univ.filter fun i => p.eval (β i) ≠ 0).card = Fintype.card ι at htot
  omega

private noncomputable def curveCoordPoly [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F))
    (i : ι) : F[X] :=
  ofFn (d + 1) fun j => u j i

private lemma eval_curveCoordPoly [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F)) (i : ι)
    (z : F) :
    (curveCoordPoly u i).eval z = (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) i := by
  simp [curveCoordPoly, ofFn_eq_sum_monomial, eval_finsetSum, mul_comm]

private lemma natDegree_curveCoordPoly_le [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F))
    (i : ι) : (curveCoordPoly u i).natDegree ≤ d :=
  Nat.lt_succ_iff.1 (ofFn_natDegree_lt (Nat.succ_pos d) _)

private lemma coeff_curveCoordPoly [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F)) (i : ι)
    (j : Fin (d + 1)) : (curveCoordPoly u i).coeff (j : ℕ) = u j i :=
  ofFn_coeff_eq_val_of_lt _ j.isLt

private lemma degree_coeff_swap_lt {p : F[X][Y]} {k : ℕ} (hp : p.degree < k) (d : ℕ) :
    ((Bivariate.swap p).coeff d).degree < k :=
  (degree_lt_iff_coeff_zero _ _).2 fun t ht => by
    rw [Bivariate.coeff_coeff_swap,
      coeff_eq_zero_of_degree_lt (hp.trans_le (Nat.cast_le.2 ht)), coeff_zero]

/-! ### Linear algebra helper: invertible submatrix and Cramer kernel extraction -/

private lemma exists_det_ne_zero_submatrix_of_linearIndependent_cols {κ ι' : Type*}
    [Fintype κ] [DecidableEq κ] [Finite ι']
    {K : Type*} [Field K] (A : Matrix ι' κ K)
    (hli : LinearIndependent K fun j : κ => fun i : ι' => A i j) :
    ∃ ρ : κ → ι', (A.submatrix ρ id).det ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range fun i : ι' => A i) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let v : κ → K := fun j => φ (Pi.single j 1)
    have hφ (x : κ → K) : φ x = ∑ j, x j * v j := by
      conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1 : K) from funext fun j => by
        simp [Pi.single_apply]]
      simp [v, map_sum, map_smul]
    have hv : v = 0 := funext <| Fintype.linearIndependent_iff.1 hli v <| funext fun i => by
      have h0 : φ (A i) = 0 := hφ_le (Submodule.subset_span ⟨i, rfl⟩)
      simpa [hφ, Finset.sum_apply, mul_comm] using h0
    exact hφ_ne (LinearMap.ext fun x => by simp [hφ, hv])
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range fun i : ι' => A i)
  let _ : Fintype s := ((Set.finite_range fun i : ι' => A i).subset hs_sub).fintype
  let e : κ ≃ s := Fintype.equivOfCardEq <| by
    have hcard := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, hspan, finrank_top, Module.finrank_pi] at hcard
    simpa using hcard
  choose ρ hρ using fun j : κ => hs_sub (e j).property
  exact ⟨ρ, isUnit_iff_ne_zero.1 <| (Matrix.isUnit_iff_isUnit_det _).1 <|
    Matrix.linearIndependent_row_iff_isUnit.1 <| by
      convert hs_li.comp e e.injective using 1
      exact funext fun j => funext (congrFun (hρ j))⟩

private lemma natDegree_cramer_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Finset κ} {j₀ : κ} (hj₀ : j₀ ∉ C) (N : Matrix C C F[X]) (v : C → F[X])
    (colDeg : κ → ℕ) (hN : ∀ a b : C, (N a b).natDegree ≤ colDeg b.val)
    (hv : ∀ a : C, (v a).natDegree ≤ colDeg j₀) (c : C) :
    (N.cramer v c).natDegree ≤ ∑ t ∈ Finset.univ.erase c.val, colDeg t := by
  rw [Matrix.cramer_apply]
  let d' : C → ℕ := Function.update (fun b : C => colDeg b.val) c (colDeg j₀)
  have hdet := Matrix.natDegree_det_le_sum (N.updateCol c v) d' fun a b => by
    by_cases hbc : b = c <;> simp [d', hbc, hN, hv]
  have h1 : ∑ b : C, d' b = colDeg j₀ + ∑ b ∈ Finset.univ.erase c, colDeg b.val := by
    rw [← Finset.add_sum_erase _ _ (mem_univ c)]
    simp only [d', Function.update_self]
    exact congrArg (colDeg j₀ + ·) (Finset.sum_congr rfl fun b hb =>
      Function.update_of_ne (mem_erase.1 hb).1 _ _)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset C) (fun b => colDeg b.val) (mem_univ c)
  have h3 := Finset.add_sum_erase C colDeg c.property
  change colDeg c.val + _ = ∑ b ∈ C.attach, colDeg b.val at h2
  rw [Finset.sum_attach C colDeg] at h2
  have hle :
      ∑ t ∈ insert j₀ (C.erase c.val), colDeg t ≤ ∑ t ∈ Finset.univ.erase c.val, colDeg t :=
    Finset.sum_le_sum_of_subset fun t ht => by
      rcases mem_insert.1 ht with rfl | ht'
      · exact mem_erase.2 ⟨fun h => hj₀ (h ▸ c.property), mem_univ _⟩
      · exact mem_erase.2 ⟨(mem_erase.1 ht').1, mem_univ _⟩
  rw [Finset.sum_insert (fun h => hj₀ (mem_erase.1 h).2)] at hle
  omega

private lemma exists_max_indep_cols {κ ι' : Type*} [Finite κ]
    {K : Type*} [Field K]
    (MK : Matrix ι' κ K) (hdep : ¬ LinearIndependent K fun j : κ => fun r : ι' => MK r j) :
    ∃ (C : Finset κ) (j₀ : κ) (w : C → K),
      LinearIndependent K (fun c : C => fun r : ι' => MK r c.val) ∧
      j₀ ∉ C ∧ ∑ c : C, w c • (fun r : ι' => MK r c.val) = fun r : ι' => MK r j₀ := by
  classical
  let _ := Fintype.ofFinite κ
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image
    (Finset.univ.filter fun C : Finset κ =>
      LinearIndependent K fun c : C => fun r : ι' => MK r c.val)
    Finset.card ⟨∅, mem_filter.2 ⟨mem_univ _, linearIndependent_empty_type⟩⟩
  have hC_li : LinearIndependent K fun c : C => fun r : ι' => MK r c.val := (mem_filter.1 hC_mem).2
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : κ, j₀ ∉ C := by
    by_contra! hall
    exact hdep (hC_li.comp (fun j => ⟨j, hall j⟩) fun _ _ h => congrArg Subtype.val h)
  have hspan : (fun r : ι' => MK r j₀) ∈
      Submodule.span K (Set.range fun c : C => fun r : ι' => MK r c.val) := by
    by_contra hnot
    have hli' :
        LinearIndependent K fun c : (insert j₀ C : Finset κ) => fun r : ι' => MK r c.val := by
      have h := (show LinearIndepOn K (fun j r => MK r j) (C : Set κ) from hC_li).insert
        (by rwa [Set.image_eq_range])
      rwa [← Finset.coe_insert] at h
    have hle := hC_max (insert j₀ C) (mem_filter.2 ⟨mem_univ _, hli'⟩)
    rw [card_insert_of_notMem hj₀] at hle
    omega
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨w, hw⟩ := hspan
  exact ⟨C, j₀, w, hC_li, hj₀, hw⟩

/-- Extract a nonzero vector in the kernel of a matrix over `F[X]` with linearly dependent columns
over `FractionRing F[X]`, bounding each entry's degree by the sum of all *other* column degrees. -/
private lemma exists_cramer_kernel_vec {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Finite ι']
    (M : Matrix ι' κ F[X]) (colDeg : κ → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ colDeg j)
    (hdep : ¬ LinearIndependent (FractionRing F[X])
      fun j => fun i => algebraMap F[X] (FractionRing F[X]) (M i j)) :
    ∃ x : κ → F[X], x ≠ 0 ∧ M.mulVec x = 0 ∧
      ∀ j, (x j).natDegree ≤ ∑ c ∈ Finset.univ.erase j, colDeg c := by
  let K := FractionRing F[X]
  let iK : F[X] →+* K := algebraMap F[X] K
  let MK : Matrix ι' κ K := M.map iK
  obtain ⟨C, j₀, w, hC_li, hj₀, hw⟩ := exists_max_indep_cols MK (fun h => hdep h)
  obtain ⟨ρ, hρ_det⟩ := exists_det_ne_zero_submatrix_of_linearIndependent_cols
    (MK.submatrix id (fun c : C => c.val)) hC_li
  let N : Matrix C C F[X] := M.submatrix ρ (·.val)
  have hNK : (MK.submatrix id (fun c : C => c.val)).submatrix ρ id = N.map iK :=
    Matrix.ext fun _ _ => rfl
  have hN_det : N.det ≠ 0 := fun h0 => hρ_det <| by
    rw [hNK, show (N.map iK).det = iK N.det from (RingHom.map_det iK N).symm, h0, map_zero]
  let v : C → F[X] := fun c => M (ρ c) j₀
  let x : κ → F[X] := Pi.single j₀ N.det - ∑ c : C, Pi.single c.val (N.cramer v c)
  have hc_ne (c : C) : c.val ≠ j₀ := fun h => hj₀ (h ▸ c.property)
  have hx_j₀ : x j₀ = N.det := by simp [x, fun c : C => (hc_ne c).symm]
  have hNw : (N.map iK).mulVec w = fun c => iK (v c) := funext fun c => by
    have hrc := congrFun hw (ρ c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrc
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, N, Matrix.submatrix_apply, v]
    exact (Finset.sum_congr rfl fun b _ => mul_comm _ _).trans hrc
  have hc (c : C) : iK (N.cramer v c) = iK N.det * w c :=
    congrFun (Matrix.map_cramer_eq_det_smul iK hNw) c
  have hMx : M.mulVec x = 0 := funext fun r => IsFractionRing.injective F[X] K <| by
    have hrw := congrFun hw r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MK, Matrix.map_apply] at hrw
    rw [Pi.zero_apply, map_zero,
      show (M.mulVec x) r = N.det * M r j₀ - ∑ c : C, N.cramer v c * M r c.val by
        simp [x, Matrix.mulVec_sub, Matrix.mulVec_sum],
      map_sub, map_mul, map_sum]
    have hsum :
        ∑ c : C, iK (N.cramer v c * M r c.val) = iK N.det * ∑ c : C, w c * iK (M r c.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, hc c, mul_assoc]
    rw [hsum, hrw, sub_self]
  refine ⟨x, fun hx0 => hN_det (hx_j₀ ▸ congrFun hx0 j₀), hMx, fun j => ?_⟩
  by_cases hj : j = j₀
  · subst hj
    rw [hx_j₀]
    exact ((Matrix.natDegree_det_le_sum N (fun c => colDeg c.val)
        fun a b => hM (ρ a) b.val).trans_eq
      (Finset.sum_attach C colDeg)).trans
      (Finset.sum_le_sum_of_subset fun c hc => mem_erase.2 ⟨fun h => hj₀ (h ▸ hc), mem_univ c⟩)
  · by_cases hm : j ∈ C
    · have hxj : x j = -(N.cramer v ⟨j, hm⟩) := by
        simp [x, Pi.single_apply, hj, show ∀ c : C, (j = c.val) ↔ c = ⟨j, hm⟩ from fun c => by
          rw [Subtype.ext_iff, eq_comm]]
      rw [hxj, natDegree_neg]
      exact natDegree_cramer_le hj₀ N v colDeg (fun a b => hM (ρ a) b.val) (fun a => hM (ρ a) j₀)
        ⟨j, hm⟩
    · have hxj : x j = 0 := by
        simp [x, hj, fun c : C => show c.val ≠ j from fun h => hm (h ▸ c.property)]
      simp [hxj]

/-! ### Stage 1: bivariate Berlekamp–Welch linear dependence and quotient extraction -/

private noncomputable def bwMatrix [DecidableEq F] {d : ℕ} (α : ι → F)
    (u : Fin (d + 1) → (ι → F)) (e k : ℕ) :
    Matrix ι (Fin (k + e) ⊕ Fin (e + 1)) F[X] :=
  fun i => Sum.elim (fun t => C (α i ^ (t : ℕ)))
    (fun t => -(curveCoordPoly u i * C (α i ^ (t : ℕ))))

private def bwColDeg (d e k : ℕ) : Fin (k + e) ⊕ Fin (e + 1) → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => d)

private lemma bwMatrix_natDegree_le [DecidableEq F] {d : ℕ} (α : ι → F)
    (u : Fin (d + 1) → (ι → F)) (e k : ℕ) (i : ι) (j : Fin (k + e) ⊕ Fin (e + 1)) :
    (bwMatrix α u e k i j).natDegree ≤ bwColDeg d e k j := by
  rcases j with t | t
  · exact (natDegree_C _).le
  · change (-(curveCoordPoly u i * C (α i ^ (t : ℕ)))).natDegree ≤ d
    have := natDegree_curveCoordPoly_le u i
    nat_degree

private lemma natDegree_swap_ofFn_le [DecidableEq F] {m bd : ℕ} (f : Fin m → F[X])
    (hf : ∀ t, (f t).natDegree ≤ bd) : (Bivariate.swap (ofFn m f)).natDegree ≤ bd :=
  (Bivariate.natDegree_swap_le_iff _ _).2 fun t => by
    by_cases ht : t < m
    · rw [ofFn_coeff_eq_val_of_lt _ ht]
      exact hf ⟨t, ht⟩
    · simp [ofFn_coeff_eq_zero_of_ge _ (not_lt.1 ht)]

private lemma berlekampWelch_cols_not_linearIndependent [Fintype ι] [DecidableEq F]
    {α : ι → F} {e k d : ℕ}
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hde_lt_S : d * (e + 1) < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e)
    (hk1 : 1 ≤ k) :
    ¬ LinearIndependent (FractionRing F[X])
      fun j => fun i => algebraMap F[X] (FractionRing F[X]) (bwMatrix α u e k i j) := by
  intro hli
  let iK := algebraMap F[X] (FractionRing F[X])
  obtain ⟨ρ, hρ_det⟩ :=
    exists_det_ne_zero_submatrix_of_linearIndependent_cols ((bwMatrix α u e k).map iK) hli
  let N := (bwMatrix α u e k).submatrix ρ id
  have hNK : ((bwMatrix α u e k).map iK).submatrix ρ id = N.map iK := Matrix.ext fun _ _ => rfl
  have hN_det : N.det ≠ 0 := fun h0 => hρ_det <| by
    rw [hNK, show (N.map iK).det = iK N.det from (RingHom.map_det iK N).symm, h0, map_zero]
  have hN_deg : N.det.natDegree ≤ d * (e + 1) := by
    refine (Matrix.natDegree_det_le_sum N (bwColDeg d e k)
      fun a b => bwMatrix_natDegree_le α u e k (ρ a) b).trans_eq ?_
    rw [Fintype.sum_sum_type]
    simp [bwColDeg, mul_comm]
  refine hN_det (eq_zero_of_degree_lt_of_eval_finset_eq_zero S (by nat_degree) fun z hz => ?_)
  obtain ⟨c, hcRS, hdist⟩ := hclose z hz
  obtain ⟨p, hp_deg, rfl⟩ := mem_reedSolomon.1 hcRS
  obtain ⟨E, Q, hsol⟩ := BerlekampWelch.exists_isSolution (α := α)
    (w := ∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) hp_deg ((hammingDist_comm _ _).trans_le hdist)
  let y : Fin (k + e) ⊕ Fin (e + 1) → F :=
    Sum.elim (fun t => Q.coeff t.val) (fun t => E.coeff t.val)
  have hy_ne : y ≠ 0 := fun hy0 => by
    have h1 := congrFun hy0 (.inr ⟨e, Nat.lt_succ_self e⟩)
    simp only [y, Sum.elim_inr, Pi.zero_apply] at h1
    rw [← hsol.natDegree_eq, ← leadingCoeff, hsol.monic.leadingCoeff] at h1
    exact one_ne_zero h1
  have hNy : (N.map (evalRingHom z)).mulVec y = 0 := funext fun a => by
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hdegQ : Q.natDegree < k + e := by
      have := hsol.degree_lt
      nat_degree
    have h1 : ∑ t : Fin (k + e), (N.map (evalRingHom z)) a (.inl t) * y (.inl t) =
        Q.eval (α (ρ a)) := by
      rw [eval_eq_sum_range' hdegQ, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ => by
        change eval z (C (α (ρ a) ^ (t : ℕ))) * Q.coeff (t : ℕ) = _
        rw [eval_C, mul_comm]
    have h2 : ∑ t : Fin (e + 1), (N.map (evalRingHom z)) a (.inr t) * y (.inr t) =
        -((∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) (ρ a) * E.eval (α (ρ a))) := by
      have hdegE : E.natDegree < e + 1 := hsol.natDegree_eq ▸ Nat.lt_succ_self e
      rw [eval_eq_sum_range' hdegE, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        change eval z (-(curveCoordPoly u (ρ a) * C (α (ρ a) ^ (t : ℕ)))) * E.coeff (t : ℕ) = _
        rw [eval_neg, eval_mul, eval_C, eval_curveCoordPoly]
        ring
    rw [h1, h2, hsol.eval_eq (ρ a), add_neg_cancel]
  have hdet0 : (N.map (evalRingHom z)).det = 0 := by
    by_contra hnz
    exact hy_ne <| (smul_eq_zero.1 <| by
      simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] using
        congrArg (N.map (evalRingHom z)).adjugate.mulVec hNy).resolve_left hnz
  simpa only [coe_evalRingHom] using (RingHom.map_det (evalRingHom z) N).trans hdet0

private lemma exists_quotient_of_bivariate_solution [Fintype ι] [DecidableEq F]
    {α : ι → F} {e k d : ℕ} (hα : Function.Injective α)
    (he : 2 * e + k ≤ Fintype.card ι) (hk1 : 1 ≤ k)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e)
    {x : Fin (k + e) ⊕ Fin (e + 1) → F[X]} (hx_ne : x ≠ 0)
    (hMx : (bwMatrix α u e k).mulVec x = 0)
    (hx_deg : ∀ j, (x j).natDegree ≤ ∑ c ∈ Finset.univ.erase j, bwColDeg d e k c) :
    ∃ B P : F[X][Y], B ≠ 0 ∧ B.natDegree ≤ e ∧ P.degree < k ∧
      ∀ i : ι, B.eval (C (α i)) ≠ 0 → P.eval (C (α i)) = curveCoordPoly u i := by
  classical
  let A : F[X][Y] := ofFn (k + e) fun t => x (.inl t)
  let B : F[X][Y] := ofFn (e + 1) fun t => x (.inr t)
  have hAB (i : ι) : A.eval (C (α i)) = curveCoordPoly u i * B.eval (C (α i)) := by
    rw [← sub_eq_zero, ← show (bwMatrix α u e k).mulVec x i = 0 from congrFun hMx i]
    sum_ring [A, B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, bwMatrix,
      Sum.elim_inl, Sum.elim_inr, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial, ← C_pow]
  have hsum_deg : ∑ c, bwColDeg d e k c = d * (e + 1) := by
    simp [bwColDeg, Fintype.sum_sum_type, mul_comm]
  have hA_deg : A.degree < (k + e : ℕ) := ofFn_degree_lt _
  have hB_deg : B.natDegree ≤ e := Nat.lt_succ_iff.1 (ofFn_natDegree_lt (Nat.succ_pos e) _)
  have hA_degZ : (Bivariate.swap A).natDegree ≤ d * (e + 1) := natDegree_swap_ofFn_le _ fun t =>
    (hx_deg (.inl t)).trans (hsum_deg ▸ Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  have hB_degZ : (Bivariate.swap B).natDegree ≤ d * e := natDegree_swap_ofFn_le _ fun t =>
    (hx_deg (.inr t)).trans_eq <| Nat.add_left_cancel (n := d) <|
      (Finset.add_sum_erase Finset.univ (bwColDeg d e k) (mem_univ (Sum.inr t))).trans
        (hsum_deg.trans (by ring))
  have hB_ne : B ≠ 0 := fun hB0 => hx_ne <| funext <| Sum.rec
    (congrFun <| injective_ofFn (k + e) <| (eq_zero_of_degree_lt_of_eval_finset_eq_zero (f := A)
      (Finset.univ.image (C ∘ α))
      (by rw [card_image_of_injective _ (C_injective.comp hα), card_univ]
          exact hA_deg.trans_le (Nat.cast_le.2 (by omega)))
      fun _ hy => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hy
        simp [hAB i, hB0]).trans (map_zero _).symm)
    (congrFun <| injective_ofFn (e + 1) <| hB0.trans (map_zero _).symm)
  have hslice (z : F) (hz : z ∈ S) : ∃ Pz : F[X], Pz.natDegree ≤ k - 1 ∧
      A.map (evalRingHom z) = B.map (evalRingHom z) * Pz := by
    obtain ⟨_, hcRS, hdist⟩ := hclose z hz
    obtain ⟨Pz, hPz_deg, rfl⟩ := mem_reedSolomon.1 hcRS
    exact ⟨Pz, by nat_degree, (BerlekampWelch.eq_mul_of_eval_eq hα he hPz_deg
      ((hammingDist_comm _ _).trans_le hdist) (natDegree_map_le.trans hB_deg)
      (degree_map_le.trans_lt (Nat.add_comm k e ▸ hA_deg)) fun i => by
        simp only [Polynomial.map_evalRingHom_eval, Polynomial.evalEval, hAB i, eval_mul,
          eval_curveCoordPoly]).trans (mul_comm _ _)⟩
  let _ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let cols : F → F[X] := fun z => if hz : z ∈ S then (hslice z hz).choose else 0
  let rows : F → F[X] := curveCoordPoly u ∘ Function.invFun α
  have hrows (i : ι) : rows (α i) = curveCoordPoly u i :=
    congrArg (curveCoordPoly u) (Function.leftInverse_invFun hα i)
  have hsize : d * (e + 1) * (Finset.univ.image α).card + (k - 1 + e) * S.card <
      S.card * (Finset.univ.image α).card := by
    rw [card_image_of_injective _ hα, card_univ]
    calc d * (e + 1) * Fintype.card ι + (k - 1 + e) * S.card
        < S.card * (e + 1) + (k - 1 + e) * S.card := Nat.add_lt_add_right
          (by simpa only [mul_right_comm] using Nat.mul_lt_mul_of_pos_right hS (Nat.succ_pos e)) _
      _ = S.card * (2 * e + k) := by
          rw [mul_comm (k - 1 + e), ← mul_add, show e + 1 + (k - 1 + e) = 2 * e + k by omega]
      _ ≤ S.card * Fintype.card ι := Nat.mul_le_mul_left _ he
  obtain ⟨q, -, -, hq_deg, -, hq_rows⟩ := Bivariate.exists_quotient_of_slice_mul (rX := d)
    (rY := k - 1) S (Finset.univ.image α) hB_ne hA_degZ (by nat_degree) hsize
    ((Nat.add_le_add_left hB_degZ d).trans_eq (by ring)) (by omega)
    (rows := rows) (cols := cols)
    (fun z hz => by simpa only [cols, hz, ↓reduceDIte] using (hslice z hz).choose_spec)
    (fun _ hy => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact ⟨hrows i ▸ natDegree_curveCoordPoly_le u i, hrows i ▸ (hAB i).trans (mul_comm _ _)⟩)
  exact ⟨B, q, hB_ne, hB_deg, by nat_degree, fun i hi =>
    (hq_rows (α i) (mem_image_of_mem α (mem_univ i)) hi).trans (hrows i)⟩

end Helpers

/-! ### Public correlated agreement and proximity-gap theorems -/

variable [Fintype ι] [DecidableEq F]

/-- If `d + 1` words `u j` agree with `v j` on a shared subset `D'` of size at least `|ι| - e`,
then every linear combination `∑ j, z ^ j • u j` on the parameterized curve is within Hamming
distance `e` of `∑ j, z ^ j • v j`. -/
theorem hammingDist_curve_le_of_eq_on {e d : ℕ} {D' : Finset ι}
    {u v : Fin (d + 1) → (ι → F)} (hD' : Fintype.card ι - e ≤ D'.card)
    (hagree : ∀ i ∈ D', ∀ j, u j i = v j i) (z : F) :
    hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j)
      (∑ j : Fin (d + 1), z ^ (j : ℕ) • v j) ≤ e := by
  have htot := card_filter_eq_add_hammingDist
    (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) (∑ j : Fin (d + 1), z ^ (j : ℕ) • v j)
  have hle : D'.card ≤ (Finset.univ.filter fun i =>
      (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) i = (∑ j : Fin (d + 1), z ^ (j : ℕ) • v j) i).card :=
    card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, by
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hagree i hi j]⟩
  omega

/-- If two words `u₀, u₁` agree with `v₀, v₁` on a shared subset `D'` of size at least `|ι| - e`,
then `u₀ + z • u₁` is within Hamming distance `e` of `v₀ + z • v₁` for every scalar `z : F`. -/
theorem hammingDist_add_smul_le_of_eq_on {e : ℕ} {D' : Finset ι}
    {u₀ u₁ v₀ v₁ : ι → F} (hD' : Fintype.card ι - e ≤ D'.card)
    (hagree : ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i) (z : F) :
    hammingDist (u₀ + z • u₁) (v₀ + z • v₁) ≤ e := by
  have htot := card_filter_eq_add_hammingDist (u₀ + z • u₁) (v₀ + z • v₁)
  have hle : D'.card ≤ (Finset.univ.filter fun i => (u₀ + z • u₁) i = (v₀ + z • v₁) i).card :=
    card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, by simp [(hagree i hi).1, (hagree i hi).2]⟩
  omega

/-- **Correlated agreement on parameterized curves in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]).

Let `α : ι → F` be distinct evaluation points, `2 * e + k ≤ |ι|`, and `u : Fin (d + 1) → (ι → F)`.
If strictly more than `d * |ι|` scalars `z ∈ S` satisfy that the curve point
`∑ j : Fin (d + 1), z ^ (j : ℕ) • u j` lies within Hamming distance `e` of `reedSolomon α k`,
then there exist a single shared coordinate subset `D' : Finset ι` with `|ι| - e ≤ #D'` and
codewords `v : Fin (d + 1) → (ι → F)` in `reedSolomon α k` agreeing with `u` at every
coordinate in `D'`. -/
theorem exists_correlatedAgreement_curve_unique {α : ι → F} {e k d : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : Fin (d + 1) → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        ∀ i ∈ D', ∀ j, u j i = v j i := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let D' : Finset ι := Finset.univ.filter fun i => ∀ j, u j i = 0
    refine ⟨D', ?_, fun _ => 0, fun _ => Submodule.zero_mem _, fun i hi j => (mem_filter.1 hi).2 j⟩
    by_contra hlt
    have hsub : S ⊆ D'ᶜ.biUnion fun i => (curveCoordPoly u i).roots.toFinset := fun z hz => by
      obtain ⟨_, hcRS, hdist⟩ := hclose z hz
      obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hcRS
      rw [show (fun i => p.eval (α i)) = 0 from funext fun i => by
        simp [Polynomial.degree_eq_bot.1 (by simpa using hp)]] at hdist
      let zeros := Finset.univ.filter fun i =>
        (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) i = (0 : ι → F) i
      have htot : zeros.card + hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) 0 =
          Fintype.card ι := card_filter_eq_add_hammingDist _ _
      obtain ⟨i, hiZ, hiD'⟩ := Finset.not_subset.1 (show ¬ zeros ⊆ D' from fun h => by
        have := card_le_card h
        omega)
      have hw_ne : curveCoordPoly u i ≠ 0 := fun h0 => hiD' <| mem_filter.2 ⟨mem_univ i, fun j => by
        rw [← coeff_curveCoordPoly u i j, h0, coeff_zero]⟩
      exact mem_biUnion.2 ⟨i, mem_compl.2 hiD', Multiset.mem_toFinset.2 <|
        (mem_roots hw_ne).2 (by simpa [IsRoot, eval_curveCoordPoly] using (mem_filter.1 hiZ).2)⟩
    have hle := (card_le_card hsub).trans <| (card_biUnion_le_card_mul _ _ _ fun i _ =>
      (Polynomial.card_roots_toFinset_le _).trans (natDegree_curveCoordPoly_le u i)).trans <|
      (Nat.mul_le_mul_right d (Finset.card_le_univ _)).trans_eq (mul_comm _ _)
    omega
  obtain ⟨x, hx_ne, hMx, hx_deg⟩ := exists_cramer_kernel_vec (bwMatrix α u e k) (bwColDeg d e k)
    (bwMatrix_natDegree_le α u e k)
    (berlekampWelch_cols_not_linearIndependent u S
      ((Nat.mul_le_mul_left d (by omega : e + 1 ≤ Fintype.card ι)).trans_lt hS) hclose hk)
  obtain ⟨B, P, hB_ne, hB_deg, hP_deg, hP_eval⟩ := exists_quotient_of_bivariate_solution hα he hk
    u S hS hclose hx_ne hMx hx_deg
  let D' : Finset ι := Finset.univ.filter fun i => B.eval (C (α i)) ≠ 0
  refine ⟨D', (Nat.sub_le_sub_left hB_deg _).trans
      (card_filter_eval_ne_zero_ge (C_injective.comp hα) hB_ne),
    fun j i => ((Bivariate.swap P).coeff (j : ℕ)).eval (α i),
    fun j => eval_mem_reedSolomon α (degree_coeff_swap_lt hP_deg j), fun i hi j => ?_⟩
  simpa [Bivariate.eval_C_eq_map_swap, coeff_curveCoordPoly] using
    congrArg (fun q : F[X] => q.coeff (j : ℕ)) (hP_eval i (mem_filter.1 hi).2).symm

/-- **Correlated agreement on affine lines in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 4.1]).

Let `α : ι → F` be distinct evaluation points, `2 * e + k ≤ |ι|`, and `u₀, u₁ : ι → F`. If
strictly more than `|ι|` scalars `z ∈ S` satisfy that `u₀ + z • u₁` lies within Hamming distance
`e` of `reedSolomon α k`, then there exist a single shared coordinate subset `D' : Finset ι` with
`|ι| - e ≤ #D'` and codewords `v₀, v₁ ∈ reedSolomon α k` agreeing with `u₀, u₁` on `D'`. -/
theorem exists_correlatedAgreement_unique {α : ι → F} {e k : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ u₁ : ι → F) (S : Finset F) (hS : Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v₀ ∈ reedSolomon α k, ∃ v₁ ∈ reedSolomon α k,
        ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i := by
  obtain ⟨D', hD', v, hvRS, hagree⟩ := exists_correlatedAgreement_curve_unique (d := 1) hα he
    ![u₀, u₁] S (by simpa only [one_mul] using hS) fun z hz => by
      simpa only [show (∑ j : Fin 2, z ^ (j : ℕ) • ![u₀, u₁] j) = u₀ + z • u₁ by
        simp [Fin.sum_univ_two]] using hclose z hz
  exact ⟨D', hD', v 0, hvRS 0, v 1, hvRS 1, fun i hi => ⟨hagree i hi 0, hagree i hi 1⟩⟩

/-- **Proximity-gap dichotomy for parameterized curves in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]).

Over a finite field `F`, for any `d + 1` words `u : Fin (d + 1) → (ι → F)` and `2 * e + k ≤ |ι|`,
either every point on the curve `∑ j, z ^ j • u j` lies within Hamming distance `e` of
`reedSolomon α k`, or at most `d * |ι|` scalars `z : F` do. -/
theorem proximityGap_curve_unique [Fintype F] {α : ι → F} {e k d : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u : Fin (d + 1) → (ι → F))
    [DecidablePred fun z : F => ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e] :
    (∀ z : F, ∃ c ∈ reedSolomon α k,
        hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) ∨
      (Finset.univ.filter fun z : F => ∃ c ∈ reedSolomon α k,
        hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e).card ≤
          d * Fintype.card ι := by
  refine (le_or_gt _ _).symm.imp (fun hgt z => ?_) id
  obtain ⟨D', hD', v, hvRS, hagree⟩ := exists_correlatedAgreement_curve_unique hα he u _ hgt
    fun z hz => (mem_filter.1 hz).2
  exact ⟨∑ j : Fin (d + 1), z ^ (j : ℕ) • v j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvRS j),
    hammingDist_curve_le_of_eq_on hD' hagree z⟩

/-- **Proximity-gap dichotomy for affine lines in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.2]).

Over a finite field `F`, for any two words `u₀, u₁ : ι → F` and `2 * e + k ≤ |ι|`, either every
point `u₀ + z • u₁` on the affine line lies within Hamming distance `e` of `reedSolomon α k`, or
at most `|ι|` scalars `z : F` do. -/
theorem proximityGap_unique [Fintype F] {α : ι → F} {e k : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ u₁ : ι → F)
    [DecidablePred fun z : F => ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e] :
    (∀ z : F, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) ∨
      (Finset.univ.filter fun z : F =>
        ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e).card ≤ Fintype.card ι := by
  refine (le_or_gt _ _).symm.imp (fun hgt z => ?_) id
  obtain ⟨D', hD', v₀, hv₀, v₁, hv₁, hagree⟩ := exists_correlatedAgreement_unique hα he u₀ u₁ _
    hgt fun z hz => (mem_filter.1 hz).2
  exact ⟨v₀ + z • v₁, Submodule.add_mem _ hv₀ (Submodule.smul_mem _ z hv₁),
    hammingDist_add_smul_le_of_eq_on hD' hagree z⟩

/-! ### Unique maximal agreement set and unique codewords (Theorems 1.4–1.6) -/

omit [DecidableEq F] in
/-- **Generic uniqueness step in the unique-decoding regime:** given an existing
correlated-agreement witness `(D₀, v)` in the unique-decoding regime `2 * e + k ≤ |ι|`, upgrades it
to the unique maximal shared agreement set and unique codewords (used to prove the uniqueness
clauses of [BenSassonCarmonIshaiKoppartySaraf2020, Theorems 1.4, 1.5, and 1.6], accepted JACM 2023
manuscript pp. 5–6; Remark 4.1, p. 13).

Let `α : ι → F` be distinct evaluation points and `2 * e + k ≤ |ι|`. For any indexed family of
words `u : κ → (ι → F)` whose premise already supplies a shared agreement set `D₀` of size at least
`|ι| - e` with codewords `v : κ → (ι → F)` in `reedSolomon α k`, there exist a greatest (hence
unique maximal) shared agreement set `D' : Finset ι` of size at least `|ι| - e` and unique
codewords `v : κ → (ι → F)` in `reedSolomon α k`: every qualifying pair `(D'', w)` satisfies
`D'' ⊆ D'` and `w = v`. -/
theorem exists_uniqueMaximal_correlatedAgreement_of_exists
    {α : ι → F} {e k : ℕ} {κ : Type*}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    {u : κ → (ι → F)}
    (hex : ∃ D₀ : Finset ι, Fintype.card ι - e ≤ D₀.card ∧
      ∃ v : κ → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        ∀ i ∈ D₀, ∀ j, u j i = v j i) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : κ → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        (∀ i ∈ D', ∀ j, u j i = v j i) ∧
        ∀ (D'' : Finset ι) (w : κ → (ι → F)),
          Fintype.card ι - e ≤ D''.card → (∀ j, w j ∈ reedSolomon α k) →
          (∀ i ∈ D'', ∀ j, u j i = w j i) →
          D'' ⊆ D' ∧ w = v := by
  classical
  obtain ⟨D₀, hD₀, v, hvRS, hagree₀⟩ := hex
  let D' : Finset ι := Finset.univ.filter fun i => ∀ j, u j i = v j i
  have hdist {D : Finset ι} {w : κ → (ι → F)} (hD : Fintype.card ι - e ≤ D.card)
      (hag : ∀ i ∈ D, ∀ j, u j i = w j i) (j : κ) : hammingDist (u j) (w j) ≤ e := by
    have htot := card_filter_eq_add_hammingDist (u j) (w j)
    have hle := card_le_card (s := D) (t := Finset.univ.filter fun i => u j i = w j i)
      fun i hi => mem_filter.2 ⟨mem_univ i, hag i hi j⟩
    omega
  refine ⟨D', hD₀.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, hagree₀ i hi⟩),
    v, hvRS, fun i hi => (mem_filter.1 hi).2, fun D'' w hD'' hwRS hag'' => ?_⟩
  have hw : w = v := funext fun j =>
    eq_of_hammingDist_le_reedSolomon hα he (hwRS j) (hvRS j)
      (hdist hD'' hag'' j) (hdist hD₀ hagree₀ j)
  exact ⟨fun i hi => mem_filter.2 ⟨mem_univ i, fun j => hw ▸ hag'' i hi j⟩, hw⟩

/-- **Unique maximal correlated agreement on parameterized curves in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.5 & Theorem 6.1], accepted JACM 2023 manuscript
pp. 6 and 28).

Extends `Cslib.Code.exists_correlatedAgreement_curve_unique` with the unique-decoding uniqueness
clause: the maximal shared agreement set `D'` of size at least `|ι| - e` and the codewords
`v : Fin (d + 1) → (ι → F)` are uniquely determined, with every qualifying `(D'', w)` satisfying
`D'' ⊆ D'` and `w = v`. -/
theorem exists_uniqueMaximal_correlatedAgreement_curve_unique {α : ι → F} {e k d : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : Fin (d + 1) → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        (∀ i ∈ D', ∀ j, u j i = v j i) ∧
        ∀ (D'' : Finset ι) (w : Fin (d + 1) → (ι → F)),
          Fintype.card ι - e ≤ D''.card → (∀ j, w j ∈ reedSolomon α k) →
          (∀ i ∈ D'', ∀ j, u j i = w j i) →
          D'' ⊆ D' ∧ w = v :=
  exists_uniqueMaximal_correlatedAgreement_of_exists hα he
    (exists_correlatedAgreement_curve_unique hα he u S hS hclose)

/-- **Unique maximal correlated agreement on affine lines in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.4, Theorem 4.1 & Remark 4.1], accepted JACM 2023
manuscript pp. 5 and 13).

Extends `Cslib.Code.exists_correlatedAgreement_unique` with the unique-decoding uniqueness clause:
the maximal shared agreement set `D'` of size at least `|ι| - e` and the codewords `v₀, v₁` are
uniquely determined, with every qualifying `(D'', w₀, w₁)` satisfying `D'' ⊆ D'`, `w₀ = v₀`, and
`w₁ = v₁`. -/
theorem exists_uniqueMaximal_correlatedAgreement_unique {α : ι → F} {e k : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ u₁ : ι → F) (S : Finset F) (hS : Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v₀ ∈ reedSolomon α k, ∃ v₁ ∈ reedSolomon α k,
        (∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i) ∧
        ∀ (D'' : Finset ι) (w₀ w₁ : ι → F),
          Fintype.card ι - e ≤ D''.card →
          w₀ ∈ reedSolomon α k → w₁ ∈ reedSolomon α k →
          (∀ i ∈ D'', u₀ i = w₀ i ∧ u₁ i = w₁ i) →
          D'' ⊆ D' ∧ w₀ = v₀ ∧ w₁ = v₁ := by
  obtain ⟨D', hD', v, hvRS, hagree, hmax⟩ := exists_uniqueMaximal_correlatedAgreement_curve_unique
    (d := 1) hα he ![u₀, u₁] S (by simpa only [one_mul] using hS) fun z hz => by
      simpa only [show (∑ j : Fin 2, z ^ (j : ℕ) • ![u₀, u₁] j) = u₀ + z • u₁ by
        simp [Fin.sum_univ_two]] using hclose z hz
  refine ⟨D', hD', v 0, hvRS 0, v 1, hvRS 1, fun i hi => ⟨hagree i hi 0, hagree i hi 1⟩,
    fun D'' w₀ w₁ hD'' hw₀ hw₁ hag => ?_⟩
  obtain ⟨hsub, hweq⟩ := hmax D'' ![w₀, w₁] hD'' (Fin.forall_fin_two.2 ⟨hw₀, hw₁⟩) fun i hi =>
    Fin.forall_fin_two.2 (hag i hi)
  exact ⟨hsub, congrFun hweq 0, congrFun hweq 1⟩

end Cslib.Code
