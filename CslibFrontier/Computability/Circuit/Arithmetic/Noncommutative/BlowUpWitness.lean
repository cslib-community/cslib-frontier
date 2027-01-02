/-
Copyright (c) 2027 Swarat Chaudhuri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScaling
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingDecision
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.ShrunkSubspace
public import CslibFrontier.Init
import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.GridNullstellensatz
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.BlowUpRegularity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.WongSequence
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Blow-up Witnesses and Unconditional GGOW Capacity & Algorithm G Theorems

This module bridges Swarat Chaudhuri's operator-scaling formalization
(`OperatorScaling.lean` and `OperatorScalingDecision.lean`) with the algebraic noncommutative rank
and Derksen-Makam blow-up theory (`ShrunkSubspace.lean` and `BlowUpRegularity.lean`), discharging
all three conditional blow-up steps to establish the unconditional GGOW theorems:

1. **Rank-decrease / shrunk-subspace equivalence:** over `ℝ`, `OperatorScaling.IsRankDecreasing A c`
   holds if and only if `Cslib.NoncommutativeRank.HasShrunkSubspace A c`, whence
   `n - maxRankDecrease A = ncRank A` and `ncRank` is invariant between `ℚ` and `ℝ`.
2. **Small-norm nonnegative integer blow-up witness (GGOW Corollary 2.16, integer/real
   specialization):** via `GridNullstellensatz.schauz_lason_grid_coeff` (specializing the
   background Combinatorial Nullstellensatz of Lemma 2.15 to the homogeneous blow-up determinant
   polynomial `det (∑ i, X_i ⊗ₖ A_i)`, rather than formalizing the general complex polynomial
   Lemma 2.15 over `ℂ[x₁, ..., xₙ]`), every integer tuple `A` with real `¬ IsRankDecreasing A 1`
   (restricted from arbitrary complex tuples `M_n(ℂ)` in Corollary 2.16 to integer tuples with real
   `¬ IsRankDecreasing`, while strengthening the witness size to explicit `d = max 1 (n - 1)`)
   admits nonnegative integer matrices `D_i` of size `d = max 1 (n - 1)` with
   `det (∑ i, D_i ⊗ₖ A_i) ≠ 0` and `∑ i, ∑ k, ∑ l, (D_i k l) ^ 2 ≤ n ^ 2 * d`
   ([GargGurvitsOliveiraWigderson2020, Corollary 2.16, arXiv:1511.03730v4 p. 25]).
3. **Unconditional GGOW capacity bounds and exact-arithmetic Algorithm G stopping criterion
   (Theorems 2.18, 2.20, and the exact real-arithmetic stopping criterion of Theorem 2.14):**
   proves `((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity A`,
   `((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ capacity (rightNorm A)`, and the unconditional exact
   real-arithmetic Algorithm G stopping criterion `exists_exactIter_dsDist_lt_iff` with zero
   blow-up hypothesis. Finite-precision truncation (`OperatorScalingTruncation.lean`) and
   polynomial-time runtime remain open.

## Main results

* `isRankDecreasing_iff_hasShrunkSubspace`: `IsRankDecreasing A c ↔ HasShrunkSubspace A c` over `ℝ`.
* `ncRank_eq_sub_maxRankDecrease`, `maxRankDecrease_eq_sub_ncRank`,
  `isFullNCRank_iff_not_isRankDecreasing`, `ncRank_rat_eq_real`,
  `sub_maxRankDecreaseVia_eq_ncRank`: exact bridges between `OperatorScaling` and
  `Cslib.NoncommutativeRank`.
* `exists_nonneg_int_blowUp_witness_of_det_ne_zero`: blow-up determinant specialization used in
  the proof of GGOW Corollary 2.16 via `GridNullstellensatz.schauz_lason_grid_coeff`
  ([GargGurvitsOliveiraWigderson2020, arXiv:1511.03730v4 p. 25]; specializes the background
  Lemma 2.15 Combinatorial Nullstellensatz to integer tuples with an invertible real blow-up,
  rather than formalizing the general complex polynomial Lemma 2.15).
* `exists_small_norm_blowUp_witness_of_not_isRankDecreasing`: integer/real specialization of GGOW
  Corollary 2.16 ([GargGurvitsOliveiraWigderson2020, arXiv:1511.03730v4 p. 25]; restricted from
  complex tuples `M_n(ℂ)` to integer tuples with real `¬ IsRankDecreasing`, with explicit witness
  dimension `d = max 1 (n - 1)`).
* `inv_pow_le_capacity_of_not_isRankDecreasing`: unconditional GGOW Theorem 2.18
  ([GargGurvitsOliveiraWigderson2020, pp. 26-27]).
* `inv_pow_le_capacity_rightNorm_of_not_isRankDecreasing`: unconditional GGOW Theorem 2.20
  ([GargGurvitsOliveiraWigderson2020, p. 28]).
* `exists_exactIter_dsDist_lt_iff`, `exists_exactIter_dsDist_lt_iff_isFullNCRank`: unconditional
  exact real-arithmetic stopping criterion of GGOW Theorem 2.14
  ([GargGurvitsOliveiraWigderson2020, §2.2 p. 24]; finite-precision truncation in
  `OperatorScalingTruncation.lean` and polynomial-time runtime remain open).

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Found. Comput. Math. 20(2):223-290, 2020
  (arXiv:1511.03730v4).
* [H. Derksen and V. Makam, *Polynomial degree bounds for matrix
  semi-invariants*][DerksenMakam2017], Adv. Math. 310:44-63, 2017 (arXiv:1512.03393v1).
* [N. Alon, *Combinatorial Nullstellensatz*][Alon1999], Combin. Probab. Comput. 8(1-2):7-29, 1999.
* [U. Schauz, *Algebraically solvable problems: describing polynomials as equivalent to explicit
  solutions*][Schauz2008] and [M. Lasoń, *A generalization of Combinatorial Nullstellensatz*]
  [Lason2010].

## Attribution

Builds read-only (zero edits) on Swarat Chaudhuri's
`CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/OperatorScaling.lean` and
`CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/OperatorScalingDecision.lean`,
and on `GridNullstellensatz.lean`,
`CslibFrontier/Foundations/LinearAlgebra/Matrix/NoncommutativeRank/`
(`ShrunkSubspace.lean`, `WongSequence.lean`, `BlowUpRegularity.lean`)
(Samuel Schlesinger), and `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rank.lean`
(Samuel Schlesinger, Karn Seth, Sam McGuire).
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling

open Finset Matrix Cslib.NoncommutativeRank
open scoped BigOperators Kronecker

/-! ### Bridge between `OperatorScaling.IsRankDecreasing` and `HasShrunkSubspace` -/

section RankDecreasingBridge

/-- If `X.PosSemidef` and `cpOp A X *ᵥ w = 0`, then `X *ᵥ ((A i)ᵀ *ᵥ w) = 0` for every `i`. -/
private theorem mulVec_transpose_eq_zero_of_cpOp_mulVec_eq_zero {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef)
    {w : Fin n → ℝ} (hw : cpOp A X *ᵥ w = 0) (i : Fin m) :
    X *ᵥ ((A i)ᵀ *ᵥ w) = 0 := by
  have h0 : ∑ j : Fin m, ((A j)ᵀ *ᵥ w) ⬝ᵥ (X *ᵥ ((A j)ᵀ *ᵥ w)) = 0 := by
    rw [← dotProduct_zero w, ← hw, cpOp, sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun j _ => Eq.symm <| by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hi := (sum_eq_zero_iff_of_nonneg fun j _ => by
    simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg ((A j)ᵀ *ᵥ w)).mp h0 i (mem_univ i)
  exact (hX.dotProduct_mulVec_zero_iff (x := (A i)ᵀ *ᵥ w)).mp
    (by simpa only [star_trivial] using hi)

/-- **Rank-decrease / shrunk-subspace equivalence over `ℝ`**:
`OperatorScaling.IsRankDecreasing A c ↔ HasShrunkSubspace A c`. -/
theorem isRankDecreasing_iff_hasShrunkSubspace {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : ℕ) :
    IsRankDecreasing A c ↔ HasShrunkSubspace A c := by
  rw [hasShrunkSubspace_iff]
  constructor
  · rintro ⟨X, hX, hrank⟩
    let U := LinearMap.range X.mulVecLin
    let W := imageSubspace A U
    let b := Module.finBasis ℝ W
    let B : Matrix (Fin (Module.finrank ℝ W)) (Fin n) ℝ := Matrix.of fun j a => (b j : Fin n → ℝ) a
    have hB_rank : B.rank = Module.finrank ℝ W := by
      rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col,
        show Bᵀ.col = (W.subtype ∘ b) from rfl,
        finrank_span_eq_card (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)),
        Fintype.card_fin]
    have hker_le : LinearMap.ker (cpOp A X).mulVecLin ≤ LinearMap.ker B.mulVecLin := fun w hw => by
      have hXw := mulVec_transpose_eq_zero_of_cpOp_mulVec_eq_zero A hX hw
      have horth : W ≤ LinearMap.ker
          ({ toFun := fun u => u ⬝ᵥ w, map_add' := fun _ _ => add_dotProduct _ _ _,
             map_smul' := fun r _ => smul_dotProduct r _ _ } : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
        rw [imageSubspace_le_iff]
        rintro i _ ⟨_, ⟨v, rfl⟩, rfl⟩
        calc (A i *ᵥ (X *ᵥ v)) ⬝ᵥ w = w ⬝ᵥ (A i *ᵥ (X *ᵥ v)) := dotProduct_comm _ _
          _ = ((A i)ᵀ *ᵥ w) ⬝ᵥ (X *ᵥ v) := by rw [dotProduct_mulVec, ← mulVec_transpose]
          _ = (X *ᵥ ((A i)ᵀ *ᵥ w)) ⬝ᵥ v := by
              rw [dotProduct_mulVec, ← mulVec_transpose, hX.isHermitian.isSymm.eq]
          _ = 0 := by rw [hXw i, zero_dotProduct]
      exact funext fun j => horth (b j).property
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (cpOp A X).mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Matrix.finrank_range_mulVecLin] at hrn1 hrn2
    rw [hB_rank] at hrn2
    have := Submodule.finrank_mono hker_le
    refine ⟨U, ?_⟩
    rw [isShrunkSubspace_iff, Matrix.finrank_range_mulVecLin]
    change Module.finrank ℝ W + c ≤ X.rank
    omega
  · rintro ⟨U, hU⟩
    let b := Module.finBasis ℝ U
    let V : Matrix (Fin n) (Fin (Module.finrank ℝ U)) ℝ := Matrix.of fun a j => (b j : Fin n → ℝ) a
    have hX_rk : (V * Vᵀ).rank = Module.finrank ℝ U := by
      rw [Matrix.rank_self_mul_transpose, ← Matrix.finrank_span_range_col,
        show V.col = (U.subtype ∘ b) from rfl,
        finrank_span_eq_card (b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)),
        Fintype.card_fin]
    have hrange : LinearMap.range (cpOp A (V * Vᵀ)).mulVecLin ≤ imageSubspace A U := by
      rintro _ ⟨w, rfl⟩
      rw [mulVecLin_apply, cpOp, sum_mulVec]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      refine mulVec_mem_imageSubspace i ?_
      rw [← mulVec_mulVec, show V *ᵥ (Vᵀ *ᵥ ((A i)ᵀ *ᵥ w)) =
          ∑ j, (Vᵀ *ᵥ ((A i)ᵀ *ᵥ w)) j • (b j : Fin n → ℝ) from
        funext fun a => by simp [V, Matrix.mulVec, dotProduct, mul_comm]]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).property
    have := Matrix.finrank_range_mulVecLin (cpOp A (V * Vᵀ)) ▸ Submodule.finrank_mono hrange
    rw [isShrunkSubspace_iff] at hU
    exact ⟨V * Vᵀ, by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose V,
      by omega⟩

/-- Exact identity `n - maxRankDecrease A = ncRank A` over `ℝ`. -/
@[simp, scoped grind =]
theorem ncRank_eq_sub_maxRankDecrease {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    n - maxRankDecrease A = ncRank A := by
  have hmax : maxRankDecrease A ≤ n := maxRankDecrease_le A
  have hnc : ncRank A ≤ n := by simpa only [Fintype.card_fin] using ncRank_le_card A
  have hle : ncRank A + maxRankDecrease A ≤ n := by
    simpa only [Fintype.card_fin] using (hasShrunkSubspace_iff_ncRank_add_le A _).mp
      ((isRankDecreasing_iff_hasShrunkSubspace A _).mp
        ((isRankDecreasing_iff_le_maxRankDecrease A hmax).mpr le_rfl))
  have hge : n - ncRank A ≤ maxRankDecrease A :=
    (isRankDecreasing_iff_le_maxRankDecrease A (Nat.sub_le n (ncRank A))).mp
      ((isRankDecreasing_iff_hasShrunkSubspace A _).mpr
        ((hasShrunkSubspace_iff_ncRank_add_le A _).mpr
          ((Fintype.card_fin n).symm ▸ (Nat.add_sub_of_le hnc).le)))
  omega

/-- Exact identity `maxRankDecrease A = n - ncRank A` over `ℝ`. -/
theorem maxRankDecrease_eq_sub_ncRank {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    maxRankDecrease A = n - ncRank A := by
  have hle : maxRankDecrease A ≤ n := maxRankDecrease_le A
  have heq := ncRank_eq_sub_maxRankDecrease A
  omega

/-- Over `ℝ`, full noncommutative rank is equivalent to rank non-decrease `¬ IsRankDecreasing A 1`.
-/
theorem isFullNCRank_iff_not_isRankDecreasing {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsFullNCRank A ↔ ¬ IsRankDecreasing A 1 := by
  rw [isFullNCRank_iff_not_hasShrunkSubspace, isRankDecreasing_iff_hasShrunkSubspace]

/-- Rational and real noncommutative ranks coincide (`ncRank_rat_eq_real`). -/
@[simp]
theorem ncRank_rat_eq_real {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℚ) :
    ncRank (fun i => (A i).map (Rat.cast : ℚ → ℝ)) = ncRank A :=
  ncRank_map_eq (Rat.castHom ℝ) A

/-- Rational and real full noncommutative rank coincide with `¬ IsRankDecreasing` over `ℝ`. -/
theorem isFullNCRank_rat_iff_not_isRankDecreasing {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    IsFullNCRank (fun i => (A i).map (Int.cast : ℤ → ℚ)) ↔
      ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 := by
  have hmap : (fun i => (A i).map (Int.cast : ℤ → ℝ)) =
      fun i => ((A i).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) := funext fun i => by
    ext r c
    simp
  rw [hmap, ← isFullNCRank_iff_not_isRankDecreasing, isFullNCRank_iff, isFullNCRank_iff,
    ncRank_rat_eq_real]

/-- Bridge for oracle-based `ncRank` computation: `n - maxRankDecreaseVia oracle A = ncRank A`
(over `ℚ` and `ℝ`). -/
theorem sub_maxRankDecreaseVia_eq_ncRank
    (oracle : (N K : ℕ) → (Fin K → Matrix (Fin N) (Fin N) ℤ) → Bool)
    (hor : ∀ N K (B : Fin K → Matrix (Fin N) (Fin N) ℤ),
      oracle N K B = true ↔ ¬ IsRankDecreasing (fun i => (B i).map (Int.cast : ℤ → ℝ)) 1)
    {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    n - maxRankDecreaseVia oracle A = ncRank (fun i => (A i).map (Int.cast : ℤ → ℚ)) := by
  have hmap : (fun i => (A i).map (Int.cast : ℤ → ℝ)) =
      fun i => ((A i).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) := funext fun i => by
    ext r c
    simp
  rw [maxRankDecreaseVia_eq oracle hor A, ncRank_eq_sub_maxRankDecrease, hmap, ncRank_rat_eq_real]

end RankDecreasingBridge

/-! ### GGOW Corollary 2.16 (integer/real specialization): Small-Norm Blow-up Witness -/

section SmallNormWitness

open Cslib.Combinatorics.CombinatorialNullstellensatz MvPolynomial

private def blowUpIdxEquiv (m d : ℕ) : Fin m × Fin d × Fin d ≃ Fin (m * (d * d)) :=
  (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv

/-- The generic `d × d` blow-up determinant polynomial of an integer tuple `A` over `ℚ`, indexed by
`Fin (m * (d * d))`. -/
private noncomputable def blowUpDetPoly {m n d : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin (m * (d * d))) ℚ :=
  (blowUp (fun i => (A i).map ((C : ℚ →+* MvPolynomial _ ℚ).comp (Int.castRingHom ℚ)))
    (fun i => Matrix.of fun k l => X (blowUpIdxEquiv m d (i, k, l)))).det

/-- Evaluating `blowUpDetPoly A` along `φ : ℚ →+* R` recovers `det (blowUp A T)`. -/
private theorem eval₂_blowUpDetPoly {R : Type*} [CommRing R] {m n d : ℕ} (φ : ℚ →+* R)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (x : Fin (m * (d * d)) → R) :
    eval₂Hom φ x (blowUpDetPoly (d := d) A) =
      (blowUp (fun i => (A i).map (Int.castRingHom R))
        (fun i => Matrix.of fun k l => x (blowUpIdxEquiv m d (i, k, l)))).det :=
  (RingHom.map_det _ _).trans <| congrArg Matrix.det <| Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, blowUp_apply, Matrix.of_apply,
      map_sum, map_mul, eval₂Hom_X', eq_intCast, map_intCast]

/-- `blowUpDetPoly A` is homogeneous of degree `d * n`, and its degree in every variable is at most
`n`. -/
private theorem blowUpDetPoly_isHomogeneous_and_degreeOf_le {m n d : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) :
    (blowUpDetPoly (d := d) A).IsHomogeneous (d * n) ∧
    ∀ v : Fin (m * (d * d)), (blowUpDetPoly (d := d) A).degreeOf v ≤ n := by
  classical
  let e := blowUpIdxEquiv m d
  let M := blowUp (fun i => (A i).map ((C : ℚ →+* MvPolynomial _ ℚ).comp (Int.castRingHom ℚ)))
    (fun i => Matrix.of fun k l => X (e (i, k, l)))
  have hM : ∀ p q : Fin d × Fin n,
      M p q = ∑ i : Fin m, X (e (i, p.1, q.1)) * C (A i p.2 q.2 : ℚ) :=
    fun ⟨_, _⟩ ⟨_, _⟩ => by simp [M, blowUp_apply]
  have hsign (σ : Equiv.Perm (Fin d × Fin n)) (q : MvPolynomial (Fin (m * (d * d))) ℚ) :
      Equiv.Perm.sign σ • q = C (Equiv.Perm.sign σ : ℚ) * q := by
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : ℚ →+* MvPolynomial _ ℚ)]
  rw [show blowUpDetPoly (d := d) A = M.det from rfl, Matrix.det_apply]
  refine ⟨IsHomogeneous.sum Finset.univ _ (d * n) fun σ _ => (hsign σ _).symm ▸ by
      simpa only [zero_add] using (isHomogeneous_C _ (Equiv.Perm.sign σ : ℚ)).mul <|
        (show d * n = ∑ _q : Fin d × Fin n, (1 : ℕ) by simp) ▸
        IsHomogeneous.prod Finset.univ _ _ fun q _ => hM (σ q) q ▸
          IsHomogeneous.sum Finset.univ _ 1 fun i _ => by
            simpa only [add_zero] using (isHomogeneous_X ℚ _).mul
              (isHomogeneous_C _ (A i (σ q).2 q.2 : ℚ)),
    fun v => ?_⟩
  rcases e.surjective v with ⟨⟨i₀, k₀, l₀⟩, rfl⟩
  refine (degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun σ _ => (hsign σ _).symm ▸
    ((degreeOf_mul_le _ _ _).trans_eq <| by rw [degreeOf_C, zero_add]).trans <|
    (degreeOf_prod_le _ _ _).trans <|
    (Finset.sum_le_sum (g := fun q : Fin d × Fin n => if q.1 = l₀ then 1 else 0) fun q _ =>
      (hM (σ q) q ▸ degreeOf_sum_le _ _ _).trans <| Finset.sup_le fun i _ =>
        (degreeOf_mul_le _ _ _).trans <| by
          simp only [degreeOf_C, add_zero, degreeOf_X, e.injective.eq_iff, Prod.mk.injEq]
          grind).trans_eq <| (Fintype.sum_prod_type _).trans (by simp [apply_ite Finset.card])

/-- **Blow-up determinant specialization for GGOW Corollary 2.16**
([GargGurvitsOliveiraWigderson2020, §2.3 p. 25]): if an integer tuple `A` has an invertible
`d × d` blow-up over `ℝ`, then Combinatorial Nullstellensatz
(`GridNullstellensatz.schauz_lason_grid_coeff`, specializing the background Lemma 2.15 statement)
produces nonnegative integer matrices `D_i` of size `d × d` with `det (∑ i, D_i ⊗ₖ A_i) ≠ 0` and
`∑ i, ∑ k, ∑ l, (D_i k l) ^ 2 ≤ n ^ 2 * d`. This formalizes only the blow-up determinant step used
inside the proof of Corollary 2.16, not the general multivariate complex polynomial Combinatorial
Nullstellensatz of Lemma 2.15 over `ℂ[x₁, ..., xₙ]`. -/
theorem exists_nonneg_int_blowUp_witness_of_det_ne_zero {m n d : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hdet : ∃ T : Fin m → Matrix (Fin d) (Fin d) ℝ,
      (blowUp (fun i => (A i).map (Int.cast : ℤ → ℝ)) T).det ≠ 0) :
    ∃ D : Fin m → Matrix (Fin d) (Fin d) ℕ,
      (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0 ∧
      ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d := by
  classical
  let e := blowUpIdxEquiv m d
  let P := blowUpDetPoly (d := d) A
  obtain ⟨T, hT⟩ := hdet
  obtain ⟨μ, hμ_supp⟩ : P.support.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he => hT <| by
    simpa [P, e, Equiv.symm_apply_apply, support_eq_empty.mp he,
      show (fun i => Matrix.of fun k l => T i k l) = T from funext fun _ => rfl] using
      (eval₂_blowUpDetPoly (Rat.castHom ℝ) A
        fun v => T (e.symm v).1 (e.symm v).2.1 (e.symm v).2.2).symm
  obtain ⟨hhom, hdeg_le⟩ := blowUpDetPoly_isHomogeneous_and_degreeOf_le (d := d) A
  have hdeg_eq {m'} (hm' : m' ∈ P.support) : ∑ v, m' v = d * n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom (by simpa using hm')
  let S : Fin (m * (d * d)) → Finset ℚ := fun v => (Finset.range (μ v + 1)).image (Nat.cast : ℕ → ℚ)
  obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ Fintype.piFinset S, eval x P ≠ 0 :=
    by_contra fun hall => mem_support_iff.mp hμ_supp <|
      (schauz_lason_grid_coeff P μ S (fun m' hm' hle => Finsupp.ext fun v =>
          ((Finset.sum_eq_sum_iff_of_le fun w _ => hle w).mp
            ((hdeg_eq hμ_supp).trans (hdeg_eq hm').symm) v (Finset.mem_univ v)).symm)
        fun v => by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]) ▸
      Finset.sum_eq_zero fun x hx => by
        rw [not_ne_iff.mp ((not_and.mp (not_exists.mp hall x)) hx), zero_div]
  choose f hf_le hf_eq using fun v => (show ∃ a : ℕ, a ≤ μ v ∧ (a : ℚ) = x v by
    simpa [S, Nat.lt_succ_iff] using Fintype.mem_piFinset.mp hx_mem v)
  let D : Fin m → Matrix (Fin d) (Fin d) ℕ := fun i => Matrix.of fun k l => f (e (i, k, l))
  refine ⟨D, fun h0 => hx_ne ?_, ?_⟩
  · refine (eval₂_blowUpDetPoly (RingHom.id ℚ) A x).trans ?_
    rw [show blowUp (fun i => (A i).map (Int.castRingHom ℚ)) _ =
        (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).map (Int.castRingHom ℚ) from
      Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => by simp [blowUp_apply, D, e, ← hf_eq, Matrix.sum_apply],
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · calc ∑ i, ∑ k, ∑ l, (D i k l) ^ 2 = ∑ v, (f v) ^ 2 := by
          simpa [D, e, Fintype.sum_prod_type] using Fintype.sum_equiv e _ (fun v => (f v) ^ 2)
            fun _ => rfl
      _ ≤ ∑ v, n * μ v := Finset.sum_le_sum fun v _ => by
          nlinarith [hf_le v, (le_degreeOf_of_mem_support v hμ_supp).trans (hdeg_le v)]
      _ = n ^ 2 * d := by rw [← Finset.mul_sum, hdeg_eq hμ_supp, mul_comm d, ← mul_assoc, ← sq]

/-- **GGOW Corollary 2.16 (integer/real specialization)**
([GargGurvitsOliveiraWigderson2020, arXiv:1511.03730v4 p. 25]): every integer tuple `A` whose
real embedding satisfies `¬ IsRankDecreasing A 1` admits a small-norm nonnegative integer blow-up
witness `D` of size `d = max 1 (n - 1)` with `det (∑ i, D_i ⊗ₖ A_i) ≠ 0` and
`∑ i, ∑ k, ∑ l, (D_i k l) ^ 2 ≤ n ^ 2 * d`. Relative to Corollary 2.16 in the paper (which applies
to arbitrary complex matrices `A₁, ..., Aₘ ∈ M_n(ℂ)`), this theorem is restricted to integer
tuples with real `¬ IsRankDecreasing`, while strengthening the witness dimension to explicit
`d = max 1 (n - 1)`. -/
theorem exists_small_norm_blowUp_witness_of_not_isRankDecreasing {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hnd : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1) :
    ∃ D : Fin m → Matrix (Fin (max 1 (n - 1))) (Fin (max 1 (n - 1))) ℕ,
      (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0 ∧
      ∑ i : Fin m, ∑ k : Fin (max 1 (n - 1)), ∑ l : Fin (max 1 (n - 1)),
        (D i k l) ^ 2 ≤ n ^ 2 * max 1 (n - 1) := by
  have hfull : IsFullNCRank (fun i => (A i).map (Int.cast : ℤ → ℝ)) :=
    (isFullNCRank_iff_not_isRankDecreasing _).mpr hnd
  have hdet := exists_blowUp_det_ne_zero_of_isFullNCRank (fun i => (A i).map (Int.cast : ℤ → ℝ))
    hfull
  rw [Fintype.card_fin] at hdet
  exact exists_nonneg_int_blowUp_witness_of_det_ne_zero A hdet

end SmallNormWitness

/-! ### Unconditional GGOW Theorems 2.18, 2.20, and exact-arithmetic Theorem 2.14 -/

section UnconditionalGGOW

/-- **Unconditional GGOW Theorem 2.18** ([GargGurvitsOliveiraWigderson2020, Sec. 2.3, pp. 26-27]):
every rank non-decreasing integer Kraus tuple `A` (`n ≥ 1`) satisfies
`((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity A`. -/
theorem inv_pow_le_capacity_of_not_isRankDecreasing {m n : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hnd : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1) :
    ((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity (fun i => (A i).map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨D, hdet, hnorm⟩ := exists_small_norm_blowUp_witness_of_not_isRankDecreasing A hnd
  exact inv_pow_le_capacity_of_blowup_witness hn (le_max_left 1 (n - 1)) A D hdet hnorm

/-- **Unconditional GGOW Theorem 2.20** ([GargGurvitsOliveiraWigderson2020, Sec. 2.3, p. 28]):
every rank non-decreasing integer Kraus tuple `A` (`n ≥ 1`) with entries bounded by `M` satisfies
`((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ capacity (rightNorm A)`. -/
theorem inv_pow_le_capacity_rightNorm_of_not_isRankDecreasing {m n M : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (hnd : ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1) :
    ((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤
      capacity (rightNorm (fun i => (A i).map (Int.cast : ℤ → ℝ))) := by
  obtain ⟨D, hdet, hnorm⟩ := exists_small_norm_blowUp_witness_of_not_isRankDecreasing A hnd
  exact inv_pow_le_capacity_rightNorm_of_blowup hn (le_max_left 1 (n - 1)) A hA D hdet hnorm

/-- **Unconditional exact-arithmetic stopping criterion of GGOW Theorem 2.14**
([GargGurvitsOliveiraWigderson2020, §2.2, p. 24]): in exact real arithmetic, Algorithm G
unconditionally decides rank non-decrease for every integer Kraus tuple `A` (`n ≥ 1`, entries
bounded by `M`) within `ggowIterBound n m M` iterations, with zero blow-up hypothesis.
Finite-precision truncation (`OperatorScalingTruncation.lean`) and polynomial-time runtime are not
formalized here. -/
theorem exists_exactIter_dsDist_lt_iff {m n M : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) :
    (∃ j ≤ ggowIterBound n m M,
        dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ))) ↔
      ¬ IsRankDecreasing (fun i => (A i).map (Int.cast : ℤ → ℝ)) 1 :=
  exists_exactIter_dsDist_lt_iff_of_blowup hn A hA fun hnd =>
    let ⟨D, hdet, hnorm⟩ := exists_small_norm_blowUp_witness_of_not_isRankDecreasing A hnd
    ⟨max 1 (n - 1), le_max_left 1 (n - 1), D, hdet, hnorm⟩

/-- Unconditional exact-arithmetic stopping criterion of GGOW Theorem 2.14 phrased directly in
terms of rational `IsFullNCRank` (finite-precision truncation and polynomial-time runtime are not
formalized here). -/
theorem exists_exactIter_dsDist_lt_iff_isFullNCRank {m n M : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ)) :
    (∃ j ≤ ggowIterBound n m M,
        dsDist (exactIter (fun i => (A i).map (Int.cast : ℤ → ℝ)) j) < 1 / (12 * (n : ℝ))) ↔
      IsFullNCRank (fun i => (A i).map (Int.cast : ℤ → ℚ)) := by
  rw [exists_exactIter_dsDist_lt_iff hn A hA, isFullNCRank_rat_iff_not_isRankDecreasing]

end UnconditionalGGOW

/-! ### Concrete non-vacuity witness (`3 × 3` skew-symmetric tuple) -/

private example :
    ¬ IsRankDecreasing (skewSym3 ℝ) 1 ∧
    ((3 : ℝ) ^ 6)⁻¹ ≤ capacity (skewSym3 ℝ) ∧
    ∃ j ≤ ggowIterBound 3 3 1, dsDist (exactIter (skewSym3 ℝ) j) < 1 / (12 * (3 : ℝ)) := by
  have hmap : (fun i => (skewSym3 ℤ i).map (Int.cast : ℤ → ℝ)) = skewSym3 ℝ := by
    funext i
    ext r c
    fin_cases i <;> fin_cases r <;> fin_cases c <;>
      simp [skewSym3_zero, skewSym3_one, skewSym3_two]
  have hnd : ¬ IsRankDecreasing (skewSym3 ℝ) 1 := by
    rw [← isFullNCRank_iff_not_isRankDecreasing, isFullNCRank_iff, ncRank_skewSym3,
      Fintype.card_fin]
  have hbd : ∀ i r c, |skewSym3 ℤ i r c| ≤ (1 : ℤ) := fun i r c => by
    fin_cases i <;> fin_cases r <;> fin_cases c <;>
      simp [skewSym3_zero, skewSym3_one, skewSym3_two]
  refine ⟨hnd, ?_, ?_⟩
  · simpa [hmap] using
      inv_pow_le_capacity_of_not_isRankDecreasing (by decide : 1 ≤ 3) (skewSym3 ℤ) (hmap ▸ hnd)
  · simpa [hmap] using
      (exists_exactIter_dsDist_lt_iff (by decide : 1 ≤ 3) (skewSym3 ℤ) hbd).mpr (hmap ▸ hnd)

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
