/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.SchattenBounds
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
import CslibFrontier.Foundations.Data.Fin.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PSD Crossing-Rank Sandwich and Exact Saturation Witnesses

This module connects positive-semidefinite (PSD) partial-transpose crossing decompositions to the
bilinear sum-of-squares composition rank (`minBilinearSosRank`, after
[HrubesWigdersonYehudayoff2010], §1), and constructs explicit integer-Gram families that saturate
both the Frobenius and Schatten-`∞` crossing lower bounds:

* **Real and complex PSD-to-SoS sandwich**:
  - `minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d` and
    `minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d`,
  - `minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d` and
    `minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d`.
* **Unscaled integer PSD-to-SoS bound**:
  any unscaled integer outer-square crossing decomposition (`IsIntPsdCrossingDecomp d RA RB`)
  yields an integer bilinear sum-of-squares decomposition of size `RA + RB`, so
  `minBilinearSosRank ℤ d ≤ RA + RB`.
* **Exact saturation and tightness witnesses**:
  - `(2, 2; 1, 1)` saturates both Frobenius and Schatten-`∞` bounds and proves
    `minPsdCrossingRank 𝕜 2 = 1` and `minBilinearSosRank ℝ 2 = 2` (exact tightness of the real
    sandwich factor `2`),
  - Quaternion `(4, 4; 4, 4)` saturates both bounds with `frobSq X + frobSq Y = 32`,
  - Koszul `(4, 6; 4, 4)` saturates both bounds with `frobSq X + frobSq Y = 72`.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.IsBilinearSosDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank`: bilinear sum-of-squares composition
  predicate and minimum rank `σ_R(d)`.
* `Cslib.Matrix.PartialTransposeCrossing.IsPsdCrossingDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank`: PSD partial-transpose crossing
  decomposition predicate and minimum symmetric rank `R_𝕜^{PSD}(d, d)`.
* `Cslib.Matrix.PartialTransposeCrossing.IsIntPsdCrossingDecomp`: unscaled integer outer-square
  crossing decomposition predicate.
* `Cslib.Matrix.PartialTransposeCrossing.IsCrossingSaturation`: bundled PSD, rank, Frobenius, and
  operator-norm saturation predicate for concrete crossing pairs `(X, Y)`.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_two_mul_minPsdCrossingRank_real`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_real_le_minBilinearSosRank`:
  real PSD crossing sandwich.
* `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_complex_le_minBilinearSosRank`:
  complex PSD crossing sandwich.
* `Cslib.Matrix.PartialTransposeCrossing.isBilinearSosDecomp_of_isIntPsdCrossingDecomp`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp`:
  unscaled integer PSD-to-SoS bounds.
* `Cslib.Matrix.PartialTransposeCrossing.witnessTwoTwo_saturation`,
  `Cslib.Matrix.PartialTransposeCrossing.minPsdCrossingRank_two`,
  `Cslib.Matrix.PartialTransposeCrossing.minBilinearSosRank_real_two`,
  `Cslib.Matrix.PartialTransposeCrossing.witnessQuat_saturation`,
  `Cslib.Matrix.PartialTransposeCrossing.witnessKoszul46_saturation`:
  exact saturation witnesses and rank-2 tightness evaluations.

## Implementation notes

The PSD-to-SoS direction spectral-decomposes each rank-`≤ R` PSD matrix via
`exists_psd_sum_vecMulVec_of_rank_le` (reusing `Fin.sum_pad_zero` from
`CslibFrontier.Foundations.Data.Fin.Prefix`) and reduces both the real and complex cases (taking
real and imaginary parts) to the ring-level identity
`isBilinearSosDecomp_of_sum_outer_eq_one`. The reverse SoS-to-PSD direction polarizes the
polynomial identity on basis vectors and pairwise sums, while all three concrete witnesses share
`scaledOrthogonalOuterSum` and `IsCrossingSaturation`.

## References

* [P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Non-commutative Circuits and the Sum-of-Squares
  Problem*][HrubesWigdersonYehudayoff2010], §1
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators ComplexOrder _root_.Matrix

/-! ### Section 1: Bilinear sum-of-squares and PSD crossing rank -/

section PsdSandwich

/-- A bilinear sum-of-squares composition identity of size `s` over `R`:
`(∑ i, X_i ^ 2) * (∑ j, Y_j ^ 2) = ∑ k < s, (∑ i, ∑ j, A k i j * X_i * Y_j) ^ 2`
in `MvPolynomial (Fin d ⊕ Fin d) R`. -/
@[expose] def IsBilinearSosDecomp (R : Type*) [CommRing R] (d s : ℕ) : Prop :=
  ∃ A : Fin s → Matrix (Fin d) (Fin d) R,
    (∑ i : Fin d, MvPolynomial.X (Sum.inl i) ^ 2) *
      (∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2) =
    ∑ k : Fin s,
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
          MvPolynomial.X (Sum.inr j)) ^ 2

/-- Every dimension `d` admits the trivial bilinear sum-of-squares decomposition of size `d * d`. -/
theorem isBilinearSosDecomp_mul_self (R : Type*) [CommRing R] (d : ℕ) :
    IsBilinearSosDecomp R d (d * d) := by
  let e : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm
  refine ⟨fun k => Matrix.single (e k).1 (e k).2 1, ?_⟩
  have hterm : ∀ k : Fin (d * d),
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (Matrix.single (e k).1 (e k).2 (1 : R) i j) *
          MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)) =
      MvPolynomial.X (Sum.inl (e k).1) * MvPolynomial.X (Sum.inr (e k).2) := by
    intro k
    have hinner : ∀ i : Fin d,
        (∑ j : Fin d,
          MvPolynomial.C (Matrix.single (e k).1 (e k).2 (1 : R) i j) *
            (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin d) R) *
            MvPolynomial.X (Sum.inr j)) =
        if i = (e k).1 then
          MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (e k).2)
        else 0 := by
      intro i
      by_cases hi : i = (e k).1
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (e k).2]
        · simp only [Matrix.single_apply, and_self, ↓reduceIte, map_one, one_mul]
        · intro j _ hj
          simp only [Matrix.single_apply, hj.symm, and_false, ↓reduceIte, map_zero, zero_mul]
        · exact fun h => (h (Finset.mem_univ _)).elim
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Matrix.single_apply, Ne.symm hi, false_and, ↓reduceIte, map_zero, zero_mul]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hterm]
  rw [Equiv.sum_comp e (fun p : Fin d × Fin d =>
    ((MvPolynomial.X (Sum.inl p.1) : MvPolynomial (Fin d ⊕ Fin d) R) *
      MvPolynomial.X (Sum.inr p.2)) ^ 2), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Minimum bilinear sum-of-squares composition size `σ_R(d)`. -/
@[expose] noncomputable def minBilinearSosRank (R : Type*) [CommRing R] (d : ℕ) : ℕ :=
  open Classical in
  Nat.find (p := fun s => IsBilinearSosDecomp R d s) ⟨d * d, isBilinearSosDecomp_mul_self R d⟩

theorem minBilinearSosRank_spec (R : Type*) [CommRing R] (d : ℕ) :
    IsBilinearSosDecomp R d (minBilinearSosRank R d) :=
  open Classical in
  Nat.find_spec (p := fun s => IsBilinearSosDecomp R d s) ⟨d * d, isBilinearSosDecomp_mul_self R d⟩

theorem minBilinearSosRank_le {R : Type*} [CommRing R] {d s : ℕ}
    (h : IsBilinearSosDecomp R d s) : minBilinearSosRank R d ≤ s :=
  open Classical in
  Nat.find_min' (p := fun s => IsBilinearSosDecomp R d s)
    ⟨d * d, isBilinearSosDecomp_mul_self R d⟩ h

/-- Existence of a positive-semidefinite partial-transpose crossing decomposition
`X + partialTransposeRight Y = 1` with `X, Y` PSD and `X.rank ≤ RA`, `Y.rank ≤ RB`. -/
@[expose] def IsPsdCrossingDecomp (𝕜 : Type*) [RCLike 𝕜] (dX dY RA RB : ℕ) : Prop :=
  ∃ X Y : Matrix (Fin dX × Fin dY) (Fin dX × Fin dY) 𝕜,
    X.PosSemidef ∧ Y.PosSemidef ∧ X.rank ≤ RA ∧ Y.rank ≤ RB ∧
      X + partialTransposeRight Y = 1

/-- Trivial PSD crossing decomposition `X = 1`, `Y = 0` of rank at most `d * d`. -/
theorem isPsdCrossingDecomp_mul_self (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsPsdCrossingDecomp 𝕜 d d (d * d) (d * d) := by
  refine ⟨1, 0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      Matrix.rank_le_card_width (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) 𝕜)
  · simp only [Matrix.rank_zero, Nat.zero_le]
  · simp only [partialTransposeRight_zero, add_zero]

/-- Minimum symmetric PSD crossing rank `R_𝕜^{PSD}(d, d)`. -/
@[expose] noncomputable def minPsdCrossingRank (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  open Classical in
  Nat.find (p := fun R => IsPsdCrossingDecomp 𝕜 d d R R) ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩

theorem minPsdCrossingRank_spec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    IsPsdCrossingDecomp 𝕜 d d (minPsdCrossingRank 𝕜 d) (minPsdCrossingRank 𝕜 d) :=
  open Classical in
  Nat.find_spec (p := fun R => IsPsdCrossingDecomp 𝕜 d d R R)
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩

theorem minPsdCrossingRank_le {𝕜 : Type*} [RCLike 𝕜] {d R : ℕ}
    (h : IsPsdCrossingDecomp 𝕜 d d R R) : minPsdCrossingRank 𝕜 d ≤ R :=
  open Classical in
  Nat.find_min' (p := fun R => IsPsdCrossingDecomp 𝕜 d d R R)
    ⟨d * d, isPsdCrossingDecomp_mul_self 𝕜 d⟩ h

/-- Unscaled integer outer-square crossing decomposition:
`∑_{α < RA} u_α u_αᵀ + (∑_{β < RB} p_β p_βᵀ)^{T₂} = 1` with `u_α, p_β : (Fin d × Fin d) → ℤ`.
This unscaled `ℤ`-Gram predicate is strictly narrower than arbitrary integer-entry or
rational-scaled integer PSD splits (such as `witnessQuat`). -/
@[expose] def IsIntPsdCrossingDecomp (d RA RB : ℕ) : Prop :=
  ∃ (u : Fin RA → (Fin d × Fin d) → ℤ) (p : Fin RB → (Fin d × Fin d) → ℤ),
    (∑ α : Fin RA, Matrix.vecMulVec (u α) (u α)) +
      partialTransposeRight (∑ β : Fin RB, Matrix.vecMulVec (p β) (p β)) = 1

/-- Any PSD matrix `A` over `ℝ` or `ℂ` of rank at most `R` decomposes as a sum of `R` rank-one
PSD outer products `vecMulVec (u α) (star (u α))`. -/
private theorem exists_psd_sum_vecMulVec_of_rank_le {ι 𝕜 : Type*} [Finite ι]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) {R : ℕ} (hR : A.rank ≤ R) :
    ∃ u : Fin R → ι → 𝕜, A = ∑ α : Fin R, Matrix.vecMulVec (u α) (star (u α)) := by
  classical
  cases nonempty_fintype ι
  -- Scale eigenvectors of nonzero eigenvalues by `√λ_i` and pad with zeros to `Fin R`.
  set hH := hA.isHermitian
  set S := {i : ι // hH.eigenvalues i ≠ 0}
  have hcard : Fintype.card S = A.rank := hH.rank_eq_card_non_zero_eigs.symm
  set e : Fin A.rank ≃ S := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])).symm
  set u : Fin R → ι → 𝕜 := fun α p =>
    if hα : (α : ℕ) < A.rank then
      ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
        hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val
    else 0
  refine ⟨u, ?_⟩
  ext p q
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  have hrhs : ∀ α : Fin R, u α p * star (u α q) =
      if hα : (α : ℕ) < A.rank then
        hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
          ((hH.eigenvalues (e ⟨α.val, hα⟩).val : ℝ) : 𝕜) *
          star (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val)
      else 0 := by
    intro α
    by_cases hα : (α : ℕ) < A.rank
    · simp only [u, hα, ↓reduceDIte, RCLike.star_def, map_mul, RCLike.conj_ofReal]
      have hsq : ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
          ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) =
          ((hH.eigenvalues (e ⟨α.val, hα⟩).val : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg _)]
      calc ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
              hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
              (((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
                starRingEnd 𝕜 (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val))
          = hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
              (((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜) *
                ((Real.sqrt (hH.eigenvalues (e ⟨α.val, hα⟩).val) : ℝ) : 𝕜)) *
              starRingEnd 𝕜 (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val) := by ring
        _ = hH.eigenvectorUnitary p (e ⟨α.val, hα⟩).val *
              ((hH.eigenvalues (e ⟨α.val, hα⟩).val : ℝ) : 𝕜) *
              star (hH.eigenvectorUnitary q (e ⟨α.val, hα⟩).val) := by
              rw [hsq, RCLike.star_def]
    · simp only [u, hα, ↓reduceDIte, star_zero, mul_zero]
  -- Drop zero-padded terms and match against the full spectral sum over `ι`.
  simp only [hrhs]
  rw [Fin.sum_pad_zero hR (fun k : Fin A.rank =>
    hH.eigenvectorUnitary p (e k).val * ((hH.eigenvalues (e k).val : ℝ) : 𝕜) *
      star (hH.eigenvectorUnitary q (e k).val)),
    Equiv.sum_comp e fun x : S =>
      hH.eigenvectorUnitary p x.val * ((hH.eigenvalues x.val : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q x.val)]
  have hsub : ∑ x : S,
      hH.eigenvectorUnitary p x.val * ((hH.eigenvalues x.val : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q x.val) =
      ∑ i ∈ Finset.univ.filter (fun i : ι => hH.eigenvalues i ≠ 0),
        hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
          star (hH.eigenvectorUnitary q i) :=
    (Finset.sum_subtype (Finset.univ.filter fun i : ι => hH.eigenvalues i ≠ 0)
      (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun i => hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q i))).symm
  rw [hsub]
  have h1 : ∑ i : ι,
      ((hH.eigenvectorUnitary : Matrix ι ι 𝕜) *
          Matrix.diagonal (RCLike.ofReal (K := 𝕜) ∘ hH.eigenvalues)) p i *
        star (hH.eigenvectorUnitary q i) =
      ∑ i : ι, hH.eigenvectorUnitary p i * ((hH.eigenvalues i : ℝ) : 𝕜) *
        star (hH.eigenvectorUnitary q i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal]
    rfl
  rw [h1]
  symm
  refine Finset.sum_subset
    (Finset.filter_subset (fun i : ι => hH.eigenvalues i ≠ 0) Finset.univ) fun i _ hi => ?_
  have h0 : hH.eigenvalues i = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  simp only [h0, RCLike.ofReal_zero, mul_zero, zero_mul]

/-- Core polynomial-sum identity: if
`∑ α, u α (i,j) * u α (i',j') + ∑ β, p β (i,j') * p β (i',j) = δ_{i,i'} δ_{j,j'}`
over a commutative ring `R`, then `IsBilinearSosDecomp R d (RA + RB)` holds. -/
private theorem isBilinearSosDecomp_of_sum_outer_eq_one {R : Type*} [CommRing R]
    {d RA RB : ℕ} (u : Fin RA → (Fin d × Fin d) → R) (p : Fin RB → (Fin d × Fin d) → R)
    (hEq : (∑ α : Fin RA, Matrix.vecMulVec (u α) (u α)) +
      partialTransposeRight (∑ β : Fin RB, Matrix.vecMulVec (p β) (p β)) = 1) :
    IsBilinearSosDecomp R d (RA + RB) := by
  let A : Fin (RA + RB) → Matrix (Fin d) (Fin d) R :=
    Fin.addCases (fun α => Matrix.of fun i j => u α (i, j))
      (fun β => Matrix.of fun i j => p β (i, j))
  refine ⟨A, ?_⟩
  let f : (Fin d × Fin d → R) → MvPolynomial (Fin d ⊕ Fin d) R :=
    fun w => ∑ i : Fin d, ∑ j : Fin d,
      MvPolynomial.C (w (i, j)) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)
  let mon : Fin d → Fin d → Fin d → Fin d → MvPolynomial (Fin d ⊕ Fin d) R :=
    fun i i' j j' =>
      MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inl i') *
        MvPolynomial.X (Sum.inr j) * MvPolynomial.X (Sum.inr j')
  -- Expand `f w ^ 2` in both the standard `(i, j, i', j')` and partial-transpose `(i, j', i', j)`
  -- monomial orderings.
  have hsq_expand : ∀ w : Fin d × Fin d → R,
      f w ^ 2 = ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (w (i, j) * w (i', j')) * mon i i' j j' := by
    intro w
    rw [sq]
    simp only [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun j' _ => by
        simp only [mon, map_mul]
        ring
  have hsq_expand_pt : ∀ w : Fin d × Fin d → R,
      f w ^ 2 = ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (w (i, j') * w (i', j)) * mon i i' j j' := by
    intro w
    rw [hsq_expand w]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by
      simp only [mon]
      ring
  have hrhs : ∑ k : Fin (RA + RB),
      (∑ i : Fin d, ∑ j : Fin d,
        MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
          MvPolynomial.X (Sum.inr j)) ^ 2 =
      (∑ α : Fin RA, f (u α) ^ 2) + ∑ β : Fin RB, f (p β) ^ 2 := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [A, Fin.addCases_left, Matrix.of_apply, f]
    · refine Finset.sum_congr rfl fun β _ => ?_
      simp only [A, Fin.addCases_right, Matrix.of_apply, f]
  rw [hrhs]
  -- Swap the outer cut index past the four coordinate sums and combine coefficients via `hEq`.
  have hswap4 : ∀ {n : ℕ} (g : Fin n → Fin d → Fin d → Fin d → Fin d → R),
      (∑ a : Fin n, ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (g a i i' j j') * mon i i' j j') =
      ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ a : Fin n, g a i i' j j') * mon i i' j j' := by
    intro n g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_sum, Finset.sum_mul]
  have hA_sum : ∑ α : Fin RA, f (u α) ^ 2 =
      ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ α : Fin RA, u α (i, j) * u α (i', j')) * mon i i' j j' := by
    simp only [hsq_expand]
    exact hswap4 fun α i i' j j' => u α (i, j) * u α (i', j')
  have hB_sum : ∑ β : Fin RB, f (p β) ^ 2 =
      ∑ i : Fin d, ∑ i' : Fin d, ∑ j : Fin d, ∑ j' : Fin d,
        MvPolynomial.C (∑ β : Fin RB, p β (i, j') * p β (i', j)) * mon i i' j j' := by
    simp only [hsq_expand_pt]
    exact hswap4 fun β i i' j j' => p β (i, j') * p β (i', j)
  have hcomb : ∀ i i' j j' : Fin d,
      (∑ α : Fin RA, u α (i, j) * u α (i', j')) +
        (∑ β : Fin RB, p β (i, j') * p β (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := fun i i' j j' => by
    simpa only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, Prod.mk.injEq] using
      congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) R => M (i, j) (i', j')) hEq
  rw [hA_sum, hB_sum, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib, ← add_mul, ← map_add, hcomb]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [and_self, ↓reduceIte, map_one, one_mul, mon]
      ring
    · intro j' _ hj'
      simp only [hj'.symm, and_false, ↓reduceIte, map_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro i' _ hi'
    simp only [hi'.symm, false_and, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **Real PSD-to-SoS bound**: any real PSD crossing decomposition of ranks `(RA, RB)` yields a
real bilinear sum-of-squares decomposition of size `RA + RB`. -/
theorem isBilinearSosDecomp_of_isPsdCrossingDecomp_real {d RA RB : ℕ}
    (h : IsPsdCrossingDecomp ℝ d d RA RB) : IsBilinearSosDecomp ℝ d (RA + RB) := by
  obtain ⟨X, Y, hXpsd, hYpsd, hXrk, hYrk, hEq⟩ := h
  obtain ⟨u, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hXpsd hXrk
  obtain ⟨p, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hYpsd hYrk
  simp only [star_trivial] at hEq
  exact isBilinearSosDecomp_of_sum_outer_eq_one u p hEq

/-- **Complex PSD-to-real-SoS bound**: any complex PSD crossing decomposition of ranks `(RA, RB)`
yields a real bilinear sum-of-squares decomposition of size `2 * (RA + RB)`. -/
theorem isBilinearSosDecomp_of_isPsdCrossingDecomp_complex {d RA RB : ℕ}
    (h : IsPsdCrossingDecomp ℂ d d RA RB) : IsBilinearSosDecomp ℝ d (2 * (RA + RB)) := by
  obtain ⟨X, Y, hXpsd, hYpsd, hXrk, hYrk, hEq⟩ := h
  obtain ⟨u, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hXpsd hXrk
  obtain ⟨p, rfl⟩ := exists_psd_sum_vecMulVec_of_rank_le hYpsd hYrk
  let uR : Fin (RA + RA) → (Fin d × Fin d) → ℝ :=
    Fin.addCases (fun α x => (u α x).re) (fun α x => (u α x).im)
  let pR : Fin (RB + RB) → (Fin d × Fin d) → ℝ :=
    Fin.addCases (fun β x => (p β x).re) (fun β x => (p β x).im)
  have hEqR : (∑ α : Fin (RA + RA), Matrix.vecMulVec (uR α) (uR α)) +
      partialTransposeRight (∑ β : Fin (RB + RB), Matrix.vecMulVec (pR β) (pR β)) = 1 := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    have hre := congrArg Complex.re
      (congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M (i, j) (i', j')) hEq)
    simp only [Matrix.add_apply, partialTransposeRight_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply] at hre ⊢
    simp only [Pi.star_apply, RCLike.star_def, Complex.add_re, Complex.re_sum] at hre
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hre
    simp only [Matrix.one_apply, Prod.mk.injEq] at hre ⊢
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [uR, pR, Fin.addCases_left, Fin.addCases_right]
    have h1 : (∑ α : Fin RA, (u α (i, j)).re * (u α (i', j')).re) +
        (∑ α : Fin RA, (u α (i, j)).im * (u α (i', j')).im) =
        ∑ α : Fin RA, ((u α (i, j)).re * (u α (i', j')).re +
          (u α (i, j)).im * (u α (i', j')).im) := (Finset.sum_add_distrib).symm
    have h2 : (∑ β : Fin RB, (p β (i, j')).re * (p β (i', j)).re) +
        (∑ β : Fin RB, (p β (i, j')).im * (p β (i', j)).im) =
        ∑ β : Fin RB, ((p β (i, j')).re * (p β (i', j)).re +
          (p β (i, j')).im * (p β (i', j)).im) := (Finset.sum_add_distrib).symm
    rw [h1, h2, hre]
    split_ifs <;> simp
  have hsos := isBilinearSosDecomp_of_sum_outer_eq_one uR pR hEqR
  have hcard : (RA + RA) + (RB + RB) = 2 * (RA + RB) := by omega
  rwa [hcard] at hsos

/-- Polarization of a real bilinear sum-of-squares identity by evaluating at standard basis
vectors and their pairwise sums. -/
private theorem bilinearSos_polarization_entry {d s : ℕ}
    {A : Fin s → Matrix (Fin d) (Fin d) ℝ}
    (h : (∑ i : Fin d, MvPolynomial.X (Sum.inl i) ^ 2) *
        (∑ j : Fin d, MvPolynomial.X (Sum.inr j) ^ 2) =
      ∑ k : Fin s,
        (∑ i : Fin d, ∑ j : Fin d,
          MvPolynomial.C (A k i j) * MvPolynomial.X (Sum.inl i) *
            MvPolynomial.X (Sum.inr j)) ^ 2)
    (i i' j j' : Fin d) :
    (1 / 2 : ℝ) * ((∑ k : Fin s, A k i j * A k i' j') +
        (∑ k : Fin s, A k i j' * A k i' j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  let B : Fin s → (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun k x y => ∑ c : Fin d, ∑ g : Fin d, A k c g * x c * y g
  have heval : ∀ x y : Fin d → ℝ,
      (∑ a : Fin d, x a ^ 2) * (∑ b : Fin d, y b ^ 2) = ∑ k : Fin s, B k x y ^ 2 := by
    intro x y
    have := congrArg (MvPolynomial.eval (Sum.elim x y)) h
    simpa only [B, map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Sum.elim_inl, Sum.elim_inr] using this
  -- Bilinearity of `B k` and evaluation on standard basis vectors `e a = Pi.single a 1`.
  let e : Fin d → Fin d → ℝ := fun a => Pi.single a (1 : ℝ)
  have hB_add_left : ∀ k x₁ x₂ y, B k (x₁ + x₂) y = B k x₁ y + B k x₂ y := by
    intro k x₁ x₂ y
    simp only [B, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by ring
  have hB_add_right : ∀ k x y₁ y₂, B k x (y₁ + y₂) = B k x y₁ + B k x y₂ := by
    intro k x y₁ y₂
    simp only [B, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by ring
  have hB_basis : ∀ k a b, B k (e a) (e b) = A k a b := by
    intro k a b
    simp only [B, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have he_sq : ∀ a : Fin d, ∑ c : Fin d, e a c ^ 2 = 1 := by
    intro a
    simp [e, Pi.single_apply]
  have hnorm_pair : ∀ (a b : Fin d), a ≠ b → ∑ c : Fin d, (e a c + e b c) ^ 2 = 2 := by
    intro a b hab
    rw [Finset.sum_eq_add a b hab]
    · simp [e, hab, hab.symm]
      norm_num
    · rintro c _ ⟨hca, hcb⟩
      simp [e, hca, hcb]
    · exact fun h => (h (Finset.mem_univ _)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hsum_sq_add : ∀ u v : Fin s → ℝ,
      ∑ k : Fin s, (u k + v k) ^ 2 =
        (∑ k : Fin s, u k * u k) + 2 * (∑ k : Fin s, u k * v k) + (∑ k : Fin s, v k * v k) := by
    intro u v
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- Deduce diagonal norms and single-row / single-column orthogonality.
  have hdiag : ∀ a b : Fin d, ∑ k : Fin s, A k a b * A k a b = 1 := by
    intro a b
    have h1 := heval (e a) (e b)
    rw [he_sq a, he_sq b, mul_one] at h1
    simp only [hB_basis, sq] at h1
    exact h1.symm
  have hcol : ∀ (a b b' : Fin d), b ≠ b' → ∑ k : Fin s, A k a b * A k a b' = 0 := by
    intro a b b' hbb'
    have h1 := heval (e a) (e b + e b')
    simp only [Pi.add_apply, he_sq, hnorm_pair b b' hbb', one_mul, hB_add_right, hB_basis] at h1
    rw [hsum_sq_add (fun k => A k a b) (fun k => A k a b'), hdiag a b, hdiag a b'] at h1
    linarith
  have hrow : ∀ (a a' b : Fin d), a ≠ a' → ∑ k : Fin s, A k a b * A k a' b = 0 := by
    intro a a' b haa'
    have h1 := heval (e a + e a') (e b)
    simp only [Pi.add_apply, hnorm_pair a a' haa', he_sq, mul_one, hB_add_left, hB_basis] at h1
    rw [hsum_sq_add (fun k => A k a b) (fun k => A k a' b), hdiag a b, hdiag a' b] at h1
    linarith
  -- Polarize the four cases of `(i = i', j = j')`.
  by_cases hi : i = i' <;> by_cases hj : j = j'
  · subst hi
    subst hj
    simp only [and_self, ↓reduceIte, hdiag]
    norm_num
  · subst hi
    simp only [hj, and_false, ↓reduceIte, hcol i j j' hj, hcol i j' j (Ne.symm hj)]
    norm_num
  · subst hj
    simp only [hi, false_and, ↓reduceIte, hrow i i' j hi]
    norm_num
  · simp only [hi, false_and, ↓reduceIte]
    have h1 := heval (e i + e i') (e j + e j')
    simp only [Pi.add_apply, hnorm_pair i i' hi, hnorm_pair j j' hj, hB_add_left, hB_add_right,
      hB_basis] at h1
    have hexp : ∑ k : Fin s, (A k i j + A k i j' + (A k i' j + A k i' j')) ^ 2 =
        (∑ k : Fin s, A k i j * A k i j) + (∑ k : Fin s, A k i j' * A k i j') +
        (∑ k : Fin s, A k i' j * A k i' j) + (∑ k : Fin s, A k i' j' * A k i' j') +
        2 * (∑ k : Fin s, A k i j * A k i j') + 2 * (∑ k : Fin s, A k i' j * A k i' j') +
        2 * (∑ k : Fin s, A k i j * A k i' j) + 2 * (∑ k : Fin s, A k i j' * A k i' j') +
        2 * ((∑ k : Fin s, A k i j * A k i' j') + (∑ k : Fin s, A k i j' * A k i' j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hdiag i j, hdiag i j', hdiag i' j, hdiag i' j',
      hcol i j j' hj, hcol i' j j' hj, hrow i i' j hi, hrow i i' j' hi] at h1
    linarith

/-- **SoS-to-PSD bound (over both `ℝ` and `ℂ`)**: any real bilinear sum-of-squares decomposition
of size `s` yields a symmetric PSD crossing decomposition of ranks `(s, s)` over `[RCLike 𝕜]`. -/
theorem isPsdCrossingDecomp_of_isBilinearSosDecomp_real (𝕜 : Type*) [RCLike 𝕜] {d s : ℕ}
    (h : IsBilinearSosDecomp ℝ d s) : IsPsdCrossingDecomp 𝕜 d d s s := by
  obtain ⟨A, hA⟩ := h
  let C : Matrix (Fin d × Fin d) (Fin s) 𝕜 :=
    Matrix.of fun p k => ((Real.sqrt (1 / 2) * A k p.1 p.2 : ℝ) : 𝕜)
  let X : Matrix (Fin d × Fin d) (Fin d × Fin d) 𝕜 := C * Cᴴ
  have hXpsd : X.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hXrk : X.rank ≤ s :=
    (Matrix.rank_mul_le_left C Cᴴ).trans (by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width C)
  have hXentry : ∀ p q : Fin d × Fin d,
      X p q = (((1 / 2 : ℝ) * ∑ k : Fin s, A k p.1 p.2 * A k q.1 q.2 : ℝ) : 𝕜) := by
    intro p q
    change ∑ k : Fin s, C p k * star (C q k) = _
    rw [RCLike.ofReal_mul, RCLike.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [C, Matrix.of_apply, RCLike.star_def, map_mul, RCLike.conj_ofReal]
    have hsq : ((Real.sqrt (1 / 2) : ℝ) : 𝕜) * ((Real.sqrt (1 / 2) : ℝ) : 𝕜) =
        ((1 / 2 : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    calc ((Real.sqrt (1 / 2) : ℝ) : 𝕜) * (A k p.1 p.2 : 𝕜) *
            (((Real.sqrt (1 / 2) : ℝ) : 𝕜) * (A k q.1 q.2 : 𝕜))
        = (((Real.sqrt (1 / 2) : ℝ) : 𝕜) * ((Real.sqrt (1 / 2) : ℝ) : 𝕜)) *
            ((A k p.1 p.2 : 𝕜) * (A k q.1 q.2 : 𝕜)) := by ring
      _ = ((1 / 2 : ℝ) : 𝕜) * ((A k p.1 p.2 : 𝕜) * (A k q.1 q.2 : 𝕜)) := by rw [hsq]
  refine ⟨X, X, hXpsd, hXpsd, hXrk, hXrk, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [Matrix.add_apply, partialTransposeRight_apply, hXentry, hXentry, Matrix.one_apply,
    ← RCLike.ofReal_add, ← mul_add]
  simp only [Prod.mk.injEq]
  rw [bilinearSos_polarization_entry hA i i' j j']
  split_ifs <;> simp

/-- **Real PSD sandwich (lower bound)**: `σ_ℝ(d) ≤ 2 * R_ℝ^{PSD}(d, d)`. -/
theorem minBilinearSosRank_le_two_mul_minPsdCrossingRank_real (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d := by
  have h := isBilinearSosDecomp_of_isPsdCrossingDecomp_real (minPsdCrossingRank_spec ℝ d)
  rw [← two_mul] at h
  exact minBilinearSosRank_le h

/-- **Real PSD sandwich (upper bound)**: `R_ℝ^{PSD}(d, d) ≤ σ_ℝ(d)`. -/
theorem minPsdCrossingRank_real_le_minBilinearSosRank (d : ℕ) :
    minPsdCrossingRank ℝ d ≤ minBilinearSosRank ℝ d :=
  minPsdCrossingRank_le (isPsdCrossingDecomp_of_isBilinearSosDecomp_real ℝ
    (minBilinearSosRank_spec ℝ d))

/-- **Complex PSD sandwich (lower bound)**: `σ_ℝ(d) ≤ 4 * R_ℂ^{PSD}(d, d)`. -/
theorem minBilinearSosRank_le_four_mul_minPsdCrossingRank_complex (d : ℕ) :
    minBilinearSosRank ℝ d ≤ 4 * minPsdCrossingRank ℂ d := by
  have h := isBilinearSosDecomp_of_isPsdCrossingDecomp_complex (minPsdCrossingRank_spec ℂ d)
  have h4 : 2 * (minPsdCrossingRank ℂ d + minPsdCrossingRank ℂ d) =
      4 * minPsdCrossingRank ℂ d := by omega
  rw [h4] at h
  exact minBilinearSosRank_le h

/-- **Complex PSD sandwich (upper bound)**: `R_ℂ^{PSD}(d, d) ≤ σ_ℝ(d)`. -/
theorem minPsdCrossingRank_complex_le_minBilinearSosRank (d : ℕ) :
    minPsdCrossingRank ℂ d ≤ minBilinearSosRank ℝ d :=
  minPsdCrossingRank_le (isPsdCrossingDecomp_of_isBilinearSosDecomp_real ℂ
    (minBilinearSosRank_spec ℝ d))

/-- **Unscaled integer PSD-to-SoS bound**: any unscaled integer outer-square crossing
decomposition `∑ u_α u_αᵀ + (∑ p_β p_βᵀ)^{T₂} = 1` of ranks `(RA, RB)` yields an integer
bilinear sum-of-squares decomposition of size `RA + RB`. -/
theorem isBilinearSosDecomp_of_isIntPsdCrossingDecomp {d RA RB : ℕ}
    (h : IsIntPsdCrossingDecomp d RA RB) : IsBilinearSosDecomp ℤ d (RA + RB) := by
  obtain ⟨u, p, hEq⟩ := h
  exact isBilinearSosDecomp_of_sum_outer_eq_one u p hEq

/-- Any unscaled integer outer-square crossing decomposition of ranks `(RA, RB)` satisfies
`minBilinearSosRank ℤ d ≤ RA + RB`. -/
theorem minBilinearSosRank_int_le_of_isIntPsdCrossingDecomp {d RA RB : ℕ}
    (h : IsIntPsdCrossingDecomp d RA RB) : minBilinearSosRank ℤ d ≤ RA + RB :=
  minBilinearSosRank_le (isBilinearSosDecomp_of_isIntPsdCrossingDecomp h)

end PsdSandwich

/-! ### Section 2: Concrete saturation and tightness witnesses -/

section Witnesses

section SaturationSpec

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Exact PSD, rank, Frobenius, and operator-norm (Schatten-`∞`) saturation specification for a
crossing pair `(X, Y)` on a finite index type `ι` with ranks `(RA, RB)`. -/
structure IsCrossingSaturation (X Y : Matrix ι ι 𝕜) (RA RB : ℕ) (fX fY oX oY : ℝ) : Prop where
  /-- First-cut matrix `X` is positive semidefinite. -/
  posSemidef_left : X.PosSemidef
  /-- Second-cut matrix `Y` is positive semidefinite. -/
  posSemidef_right : Y.PosSemidef
  /-- `X` has exact matrix rank `RA`. -/
  rank_left : X.rank = RA
  /-- `Y` has exact matrix rank `RB`. -/
  rank_right : Y.rank = RB
  /-- Exact squared Frobenius norm of `X`. -/
  frobSq_left : frobSq X = fX
  /-- Exact squared Frobenius norm of `Y`. -/
  frobSq_right : frobSq Y = fY
  /-- Exact Euclidean operator norm of `X`. -/
  opNorm_left : opNorm X = oX
  /-- Exact Euclidean operator norm of `Y`. -/
  opNorm_right : opNorm Y = oY
  /-- Exact equality in the Frobenius lower bound
  `|ι| ^ 2 = (RA + RB) * (frobSq X + frobSq Y)`. -/
  frob_bound_eq : ((Fintype.card ι : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (frobSq X + frobSq Y)
  /-- Exact equality in the Schatten-`∞` lower bound
  `|ι| = max RA RB * (opNorm X + opNorm Y)`. -/
  opNorm_bound_eq : ((Fintype.card ι : ℕ) : ℝ) = (max RA RB : ℝ) * (opNorm X + opNorm Y)

/-- Assemble an `IsCrossingSaturation` certificate directly from integer pairwise-orthogonality
certificates for both cuts by lifting to `[RCLike 𝕜]` and applying
`scaledOrthogonalOuterSum_props`. -/
private theorem isCrossingSaturation_of_intOrth
    {RA RB : ℕ} {s : ℝ} {cX cY : ℤ} {fX fY oX oY : ℝ}
    (hs : 0 < s) (hcX : 0 < (cX : ℝ)) (hcY : 0 < (cY : ℝ)) (hRA : 0 < RA) (hRB : 0 < RB)
    (vX : Fin RA → ι → ℤ) (vY : Fin RB → ι → ℤ)
    (horthX : ∀ a b : Fin RA, ∑ x : ι, vX a x * vX b x = if a = b then cX else 0)
    (horthY : ∀ a b : Fin RB, ∑ x : ι, vY a x * vY b x = if a = b then cY else 0)
    (hfX : (RA : ℝ) * (s * (cX : ℝ)) ^ 2 = fX) (hfY : (RB : ℝ) * (s * (cY : ℝ)) ^ 2 = fY)
    (hoX : s * (cX : ℝ) = oX) (hoY : s * (cY : ℝ) = oY)
    (hFrob : ((Fintype.card ι : ℕ) : ℝ) ^ 2 = ((RA + RB : ℕ) : ℝ) * (fX + fY))
    (hOp : ((Fintype.card ι : ℕ) : ℝ) = (max RA RB : ℝ) * (oX + oY)) :
    IsCrossingSaturation
      (scaledOrthogonalOuterSum s fun a q => (vX a q : 𝕜))
      (scaledOrthogonalOuterSum s fun b q => (vY b q : 𝕜))
      RA RB fX fY oX oY := by
  have hcast : ∀ {r : ℕ} (v : Fin r → ι → ℤ) (c : ℤ),
      (∀ a b : Fin r, ∑ x : ι, v a x * v b x = if a = b then c else 0) →
      ∀ a b : Fin r,
        ∑ x : ι, star (v a x : 𝕜) * (v b x : 𝕜) = if a = b then ((c : ℝ) : 𝕜) else 0 := by
    intro r v c hInt a b
    simpa only [RCLike.star_def, map_intCast, Int.cast_sum, Int.cast_mul,
      apply_ite (Int.cast (R := 𝕜)), RCLike.ofReal_intCast, Int.cast_zero] using
      congrArg (Int.cast (R := 𝕜)) (hInt a b)
  have hX : IsScaledProjectorSpec (scaledOrthogonalOuterSum s fun a q => (vX a q : 𝕜))
      RA (s * (cX : ℝ)) :=
    scaledOrthogonalOuterSum_props hs hcX _ (hcast vX cX horthX)
  have hY : IsScaledProjectorSpec (scaledOrthogonalOuterSum s fun b q => (vY b q : 𝕜))
      RB (s * (cY : ℝ)) :=
    scaledOrthogonalOuterSum_props hs hcY _ (hcast vY cY horthY)
  exact ⟨hX.posSemidef, hY.posSemidef, hX.rank_eq, hY.rank_eq, hX.frobSq_eq.trans hfX,
    hY.frobSq_eq.trans hfY, (hX.opNorm_eq hRA).trans hoX, (hY.opNorm_eq hRB).trans hoY,
    by rw [hX.frobSq_eq, hY.frobSq_eq, hfX, hfY, hFrob],
    by rw [hX.opNorm_eq hRA, hY.opNorm_eq hRB, hoX, hoY, hOp]⟩

end SaturationSpec

/-- Helper lifting an integer outer-product identity to any `[RCLike 𝕜]`. -/
private theorem int_outer_partialTranspose_cast {dX dY RA RB : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (u : Fin RA → (Fin dX × Fin dY) → ℤ) (p : Fin RB → (Fin dX × Fin dY) → ℤ) (s : ℝ) (c : ℤ)
    (hInt : ∀ i i' : Fin dX, ∀ j j' : Fin dY,
      (∑ a : Fin RA, u a (i, j) * u a (i', j')) + (∑ b : Fin RB, p b (i, j') * p b (i', j)) =
        if i = i' ∧ j = j' then c else 0) (hs : (s : 𝕜) * (c : 𝕜) = 1) :
    scaledOrthogonalOuterSum s (fun a q => (u a q : 𝕜)) +
      partialTransposeRight (scaledOrthogonalOuterSum s (fun b q => (p b q : 𝕜))) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [Matrix.add_apply, partialTransposeRight_apply, scaledOrthogonalOuterSum_apply,
    scaledOrthogonalOuterSum_apply, ← mul_add, Matrix.one_apply]
  simp only [RCLike.star_def, map_intCast, Prod.mk.injEq]
  have hcast := congrArg (Int.cast (R := 𝕜)) (hInt i i' j j')
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := 𝕜)),
    Int.cast_zero] at hcast
  rw [hcast]
  split_ifs
  · exact hs
  · exact mul_zero _

/-! #### Witness 1: `(2, 2; 1, 1)` exact Frobenius, Schatten-`∞`, and PSD-sandwich saturation -/

/-- First vector `vec(I₂)` for the `(2, 2; 1, 1)` witness over `ℤ`. -/
@[expose] def twoTwoVecXInt : Fin 1 → (Fin 2 × Fin 2) → ℤ :=
  fun _ p => if p.1 = p.2 then 1 else 0

/-- Second vector `vec(S₀₁)` for the `(2, 2; 1, 1)` witness over `ℤ`. -/
@[expose] def twoTwoVecYInt : Fin 1 → (Fin 2 × Fin 2) → ℤ :=
  fun _ p => if p.1 = 0 ∧ p.2 = 1 then 1 else if p.1 = 1 ∧ p.2 = 0 then -1 else 0

/-- Explicit `(2, 2; 1, 1)` first-cut matrix `X = vec(I₂) vec(I₂)ᴴ`. -/
@[expose] def witnessTwoTwoX (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun a p => (twoTwoVecXInt a p : 𝕜)

/-- Explicit `(2, 2; 1, 1)` second-cut matrix `Y = vec(S₀₁) vec(S₀₁)ᴴ`. -/
@[expose] def witnessTwoTwoY (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun b p => (twoTwoVecYInt b p : 𝕜)

private theorem twoTwo_int_eq : ∀ i i' j j' : Fin 2,
    (∑ a : Fin 1, twoTwoVecXInt a (i, j) * twoTwoVecXInt a (i', j')) +
      (∑ b : Fin 1, twoTwoVecYInt b (i, j') * twoTwoVecYInt b (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  decide

private theorem twoTwoX_int_orth : ∀ a b : Fin 1,
    ∑ x : Fin 2 × Fin 2, twoTwoVecXInt a x * twoTwoVecXInt b x = if a = b then 2 else 0 := by
  decide

private theorem twoTwoY_int_orth : ∀ a b : Fin 1,
    ∑ x : Fin 2 × Fin 2, twoTwoVecYInt a x * twoTwoVecYInt b x = if a = b then 2 else 0 := by
  decide

theorem witnessTwoTwo_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessTwoTwoX 𝕜 + partialTransposeRight (witnessTwoTwoY 𝕜) = 1 :=
  int_outer_partialTranspose_cast twoTwoVecXInt twoTwoVecYInt 1 1 twoTwo_int_eq (by simp)

/-- Complete spectral, rank, Frobenius, and operator-norm saturation at `(2, 2; 1, 1)`. -/
theorem witnessTwoTwo_saturation (𝕜 : Type*) [RCLike 𝕜] :
    IsCrossingSaturation (witnessTwoTwoX 𝕜) (witnessTwoTwoY 𝕜) 1 1 4 4 2 2 :=
  isCrossingSaturation_of_intOrth zero_lt_one (by norm_num) (by norm_num) Nat.one_pos Nat.one_pos
    twoTwoVecXInt twoTwoVecYInt twoTwoX_int_orth twoTwoY_int_orth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.card_prod]) (by norm_num [Fintype.card_prod])

/-- Non-vacuity witness for `IsIntPsdCrossingDecomp 2 1 1`. -/
theorem isIntPsdCrossingDecomp_two_one_one : IsIntPsdCrossingDecomp 2 1 1 := by
  refine ⟨twoTwoVecXInt, twoTwoVecYInt, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  simpa [partialTransposeRight_apply, Matrix.one_apply, Matrix.vecMulVec_apply] using
    twoTwo_int_eq i i' j j'

/-- Exact evaluation `minPsdCrossingRank 𝕜 2 = 1` over `ℝ` and `ℂ`. -/
theorem minPsdCrossingRank_two (𝕜 : Type*) [RCLike 𝕜] : minPsdCrossingRank 𝕜 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hs := witnessTwoTwo_saturation 𝕜
    exact minPsdCrossingRank_le ⟨witnessTwoTwoX 𝕜, witnessTwoTwoY 𝕜, hs.posSemidef_left,
      hs.posSemidef_right, hs.rank_left.le, hs.rank_right.le,
      witnessTwoTwo_add_partialTranspose_eq_one 𝕜⟩
  · by_contra h0
    have hz : minPsdCrossingRank 𝕜 2 = 0 := by omega
    have hspec := minPsdCrossingRank_spec 𝕜 2
    rw [hz] at hspec
    obtain ⟨X, Y, _, _, hX, hY, hEq⟩ := hspec
    have hsq := sq_mul_le_add_mul_frobSq_add hX hY hEq
    norm_num at hsq

/-- Exact evaluation `minBilinearSosRank ℝ 2 = 2`, proving tightness of
`minBilinearSosRank ℝ d ≤ 2 * minPsdCrossingRank ℝ d`. -/
theorem minBilinearSosRank_real_two : minBilinearSosRank ℝ 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have h := minBilinearSosRank_le_two_mul_minPsdCrossingRank_real 2
    rwa [minPsdCrossingRank_two ℝ] at h
  · by_contra hlt
    have hs : minBilinearSosRank ℝ 2 ≤ 1 := by omega
    have hspec := minBilinearSosRank_spec ℝ 2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
    · rw [h0] at hspec
      obtain ⟨A, hA⟩ := hspec
      have hpol := bilinearSos_polarization_entry hA 0 0 0 0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, and_self,
        ↓reduceIte] at hpol
      norm_num at hpol
    · rw [h1] at hspec
      obtain ⟨A, hA⟩ := hspec
      have h00 := bilinearSos_polarization_entry hA 0 0 0 0
      have h01 := bilinearSos_polarization_entry hA 0 0 1 1
      have hcross := bilinearSos_polarization_entry hA 0 0 0 1
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, and_self,
        ↓reduceIte, zero_ne_one, and_false] at h00 h01 hcross
      set a := A 0 0 0
      set b := A 0 0 1
      have ha2 : a ^ 2 = 1 := by nlinarith
      have hb2 : b ^ 2 = 1 := by nlinarith
      have hab : a * b = 0 := by nlinarith
      nlinarith [sq_nonneg (a * b)]

/-! #### Witness 2: Quaternion `(4, 4; 4, 4)` exact Frobenius and Schatten-`∞` saturation -/

/-- The four `4 × 4` integer left-multiplication matrices of the quaternion basis `1, i, j, k`. -/
@[expose] def quatVecInt : Fin 4 → (Fin 4 × Fin 4) → ℤ
  | 0, (r, c) => if r = c then 1 else 0
  | 1, (0, 1) => -1 | 1, (1, 0) => 1 | 1, (2, 3) => -1 | 1, (3, 2) => 1 | 1, _ => 0
  | 2, (0, 2) => -1 | 2, (1, 3) => 1 | 2, (2, 0) => 1  | 2, (3, 1) => -1 | 2, _ => 0
  | 3, (0, 3) => -1 | 3, (1, 2) => -1 | 3, (2, 1) => 1 | 3, (3, 0) => 1 | 3, _ => 0

/-- Explicit quaternion `(4, 4; 4, 4)` PSD matrix `(1/2) • ∑_a vec(H_a) vec(H_a)ᴴ`. -/
@[expose] noncomputable def witnessQuat (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) 𝕜 :=
  scaledOrthogonalOuterSum (1 / 2) fun a p => (quatVecInt a p : 𝕜)

private theorem quat_int_eq : ∀ i i' j j' : Fin 4,
    (∑ a : Fin 4, quatVecInt a (i, j) * quatVecInt a (i', j')) +
      (∑ a : Fin 4, quatVecInt a (i, j') * quatVecInt a (i', j)) =
      if i = i' ∧ j = j' then 2 else 0 := by
  decide

private theorem quat_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 4, quatVecInt a x * quatVecInt b x = if a = b then 4 else 0 := by
  decide

theorem witnessQuat_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessQuat 𝕜 + partialTransposeRight (witnessQuat 𝕜) = 1 :=
  int_outer_partialTranspose_cast quatVecInt quatVecInt (1 / 2) 2 quat_int_eq (by
    simp only [one_div, map_inv₀, RCLike.ofReal_ofNat, Int.cast_ofNat]
    exact inv_mul_cancel₀ two_ne_zero)

/-- Complete spectral, rank, Frobenius (`frobSq X + frobSq Y = 32`), and Schatten-`∞` saturation
at quaternion `(4, 4; 4, 4)`. -/
theorem witnessQuat_saturation (𝕜 : Type*) [RCLike 𝕜] :
    IsCrossingSaturation (witnessQuat 𝕜) (witnessQuat 𝕜) 4 4 16 16 2 2 :=
  isCrossingSaturation_of_intOrth (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    quatVecInt quatVecInt quat_int_orth quat_int_orth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.card_prod]) (by norm_num [Fintype.card_prod])

/-! #### Witness 3: Koszul `(4, 6; 4, 4)` exact Frobenius (`Frob² = 72`) and Schatten-`∞` -/

/-- The six ordered pairs `a < b` in `Fin 4`, indexing `Λ²(K⁴)`. -/
@[expose] def koszulPair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- Interior-contraction integer vectors `ι_x ω` for Koszul `(4, 6; 4, 4)`. -/
@[expose] def koszulContractionVecInt : Fin 4 → (Fin 4 × Fin 6) → ℤ :=
  fun α p =>
    let ab := koszulPair p.2
    if ab.1 = p.1 ∧ ab.2 = α then 1 else if ab.1 = α ∧ ab.2 = p.1 then -1 else 0

/-- Exterior-wedge integer vectors `x ∧ ω` for Koszul `(4, 6; 4, 4)`. -/
@[expose] def koszulWedgeVecInt : Fin 4 → (Fin 4 × Fin 6) → ℤ :=
  fun β p =>
    let ab := koszulPair p.2
    if p.1 ≠ ab.1 ∧ p.1 ≠ ab.2 ∧ β ≠ p.1 ∧ β ≠ ab.1 ∧ β ≠ ab.2 then
      if ab.1 < p.1 ∧ p.1 < ab.2 then -1 else 1
    else 0

/-- Explicit Koszul `(4, 6; 4, 4)` contraction matrix `X`. -/
@[expose] def witnessKoszul46X (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun a p => (koszulContractionVecInt a p : 𝕜)

/-- Explicit Koszul `(4, 6; 4, 4)` wedge matrix `Y`. -/
@[expose] def witnessKoszul46Y (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 4 × Fin 6) (Fin 4 × Fin 6) 𝕜 :=
  scaledOrthogonalOuterSum 1 fun b p => (koszulWedgeVecInt b p : 𝕜)

private theorem koszul46_int_eq : ∀ i i' : Fin 4, ∀ j j' : Fin 6,
    (∑ a : Fin 4, koszulContractionVecInt a (i, j) * koszulContractionVecInt a (i', j')) +
      (∑ b : Fin 4, koszulWedgeVecInt b (i, j') * koszulWedgeVecInt b (i', j)) =
      if i = i' ∧ j = j' then 1 else 0 := by
  decide

private theorem koszul46X_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 6, koszulContractionVecInt a x * koszulContractionVecInt b x =
      if a = b then 3 else 0 := by
  decide

private theorem koszul46Y_int_orth : ∀ a b : Fin 4,
    ∑ x : Fin 4 × Fin 6, koszulWedgeVecInt a x * koszulWedgeVecInt b x =
      if a = b then 3 else 0 := by
  decide

theorem witnessKoszul46_add_partialTranspose_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    witnessKoszul46X 𝕜 + partialTransposeRight (witnessKoszul46Y 𝕜) = 1 :=
  int_outer_partialTranspose_cast koszulContractionVecInt koszulWedgeVecInt 1 1 koszul46_int_eq
    (by simp)

/-- Complete spectral, rank, Frobenius (`frobSq X + frobSq Y = 72`), and Schatten-`∞`
saturation at Koszul `(4, 6; 4, 4)`. -/
theorem witnessKoszul46_saturation (𝕜 : Type*) [RCLike 𝕜] :
    IsCrossingSaturation (witnessKoszul46X 𝕜) (witnessKoszul46Y 𝕜) 4 4 36 36 3 3 :=
  isCrossingSaturation_of_intOrth zero_lt_one (by norm_num) (by norm_num) (by omega) (by omega)
    koszulContractionVecInt koszulWedgeVecInt koszul46X_int_orth koszul46Y_int_orth
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fintype.card_prod]) (by norm_num [Fintype.card_prod])

end Witnesses

end Cslib.Matrix.PartialTransposeCrossing
