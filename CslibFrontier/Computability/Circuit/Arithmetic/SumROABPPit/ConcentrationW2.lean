/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Sharp Width-2 Freezing-Stable Strong Concentration over All Fields

This module proves sharp width-2 rank characterizations and freezing-stable strong support
concentration over **every** field `K` (finite, infinite, positive characteristic including
`ZMod 2`, and imperfect fields such as `FractionRing (ZMod p)[X]`), descending from the infinite
field `FractionRing K[X]` via `isStronglyConcentratedMat_iff_map` and using only division-free
factorization `A i₀ j₀ • A = col j₀ ⊗ row i₀` (no `MvPowerSeries`, `AlgebraicClosure`, or
`ringKrullDim`).

## Main results

* `strong_four_concentration_interval_w2`: freezing-stable strong `4`-concentration of every
  shifted interval over every field `K`.
* `strong_two_concentration_prefix_w2`: freezing-stable strong `2`-concentration of every shifted
  prefix row vector over every field `K`.
* `strong_two_concentration_suffix_w2`: freezing-stable strong `2`-concentration of every shifted
  suffix column vector over every field `K` (via reversed-order transposition).
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### §1. Exact Rank Characterizations for `2 × 2` Matrices -/

theorem rank_eq_zero_iff_eq_zero {K : Type*} [Field K] {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) :
    A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h; rw [← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin] at h
    have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    refine Matrix.ext fun i j => ?_
    have hv : A.mulVecLin (Pi.single j 1) = 0 := by
      rw [← Submodule.mem_bot K, ← hbot]; exact ⟨Pi.single j 1, rfl⟩
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
      Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using congrFun hv i
  · rintro rfl; exact Matrix.rank_zero

theorem rank_two_iff_det_ne_zero {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.rank = 2 ↔ A.det ≠ 0 := by
  constructor
  · intro h
    have htop : LinearMap.range A.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_pi, Fintype.card_fin, Matrix.range_mulVecLin,
          Matrix.finrank_span_range_col]; exact h)
    have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp htop
    let e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
      LinearEquiv.ofBijective A.mulVecLin ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    let B : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      refine Matrix.ext fun i j => ?_
      have h : (A * B).mulVec (Pi.single j 1) =
          (1 : Matrix (Fin 2) (Fin 2) K).mulVec (Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        change A.mulVecLin (B.mulVecLin (Pi.single j 1)) = Pi.single j 1
        rw [LinearMap.mulVecLin_toMatrix']
        exact e.apply_symm_apply _
      simpa only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] using
        congrFun h i
    have hBA : B * A = 1 := by
      refine Matrix.ext fun i j => ?_
      have h : (B * A).mulVec (Pi.single j 1) =
          (1 : Matrix (Fin 2) (Fin 2) K).mulVec (Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
        change B.mulVecLin (A.mulVecLin (Pi.single j 1)) = Pi.single j 1
        rw [LinearMap.mulVecLin_toMatrix']
        exact e.symm_apply_apply _
      simpa only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] using
        congrFun h i
    have hu : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  · intro h; obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
    have htop : LinearMap.range (u : Matrix (Fin 2) (Fin 2) K).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']; intro v
      refine ⟨(u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ).val.mulVec v, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      change (u * u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ).val.mulVec v = v
      rw [mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← Matrix.finrank_span_range_col, ← Matrix.range_mulVecLin]
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

theorem rank_le_two {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) : A.rank ≤ 2 :=
  Matrix.rank_le_height A

theorem rank_one_iff_two_by_two {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.rank = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
  have hle := rank_le_two A; have h0 := rank_eq_zero_iff_eq_zero A
  have h2 := rank_two_iff_det_ne_zero A; constructor
  · intro h
    exact ⟨fun hz => by rw [h0.mpr hz] at h; omega,
      by_contra fun hd => by rw [h2.mpr hd] at h; omega⟩
  · rintro ⟨hne, hd⟩; have : A.rank ≠ 0 := fun h => hne (h0.mp h)
    have : A.rank ≠ 2 := fun h => h2.mp h hd; omega

/-- Division-free rank-`≤ 1` `2 × 2` outer-product identity over any commutative ring. -/
theorem smul_eq_outer_of_det_zero {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hdet : A.det = 0) (i₀ j₀ : Fin 2) :
    A i₀ j₀ • A = Matrix.of fun i j => A i j₀ * A i₀ j := by
  rw [Matrix.det_fin_two] at hdet; refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have h := sub_eq_zero.mp hdet
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    first | (rw [h]; ring) | (rw [← h]; ring) | ring

theorem genericRank_le_of_mul_left {σ F : Type*} [Field F] {w : ℕ}
    (A B : Matrix (Fin w) (Fin w) (MvPolynomial σ F)) :
    genericRank (A * B) ≤ genericRank A := by
  unfold genericRank
  rw [show (A * B).map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))) =
    A.map (algebraMap _ _) * B.map (algebraMap _ _) from
    map_mul (RingHom.mapMatrix (algebraMap _ _)) A B]
  exact Matrix.rank_mul_le_left _ _

theorem genericRank_le_of_mul_right {σ F : Type*} [Field F] {w : ℕ}
    (A B : Matrix (Fin w) (Fin w) (MvPolynomial σ F)) :
    genericRank (A * B) ≤ genericRank B := by
  unfold genericRank
  rw [show (A * B).map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))) =
    A.map (algebraMap _ _) * B.map (algebraMap _ _) from
    map_mul (RingHom.mapMatrix (algebraMap _ _)) A B]
  exact Matrix.rank_mul_le_right _ _

theorem genericRank_eq_zero_iff {σ F : Type*} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) : genericRank A = 0 ↔ A = 0 := by
  unfold genericRank; rw [rank_eq_zero_iff_eq_zero]; constructor
  · intro h; refine Matrix.ext fun i j =>
      IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) ?_
    rw [Matrix.zero_apply, map_zero]; exact congrFun (congrFun h i) j
  · rintro rfl; exact Matrix.ext fun _ _ => by
      simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
private theorem det_map_hom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {w : ℕ} (A : Matrix (Fin w) (Fin w) R) : (A.map φ).det = φ A.det := (φ.map_det A).symm
private theorem eval_map_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (a : Fin n → K) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.eval (fun i => algebraMap K L (a i)) (MvPolynomial.map (algebraMap K L) f) =
      algebraMap K L (MvPolynomial.eval a f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_mul, map_X, eval_X, eval_X, hp]
private theorem infinite_fracPoly (K : Type*) [Field K] : Infinite (FractionRing K[X]) :=
  Infinite.of_injective (fun k : ℕ => algebraMap K[X] (FractionRing K[X]) (Polynomial.X ^ k))
    fun _ _ h => by
      have hp := IsFractionRing.injective K[X] (FractionRing K[X]) h
      have hd := congrArg Polynomial.natDegree hp; simpa only [Polynomial.natDegree_X_pow] using hd

theorem genericRank_two_iff_det_ne_zero {σ F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F)) : genericRank A = 2 ↔ A.det ≠ 0 := by
  unfold genericRank; rw [rank_two_iff_det_ne_zero, det_map_hom]
  have hinj := IsFractionRing.injective (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))
  exact ⟨fun h hd => h (by rw [hd, map_zero]), fun h hd => h (hinj (by rwa [map_zero]))⟩

theorem genericRank_one_iff_two_by_two {σ F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F)) : genericRank A = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
  have hle : genericRank A ≤ 2 := rank_le_two _; have h0 := genericRank_eq_zero_iff A
  have h2 := genericRank_two_iff_det_ne_zero A; constructor
  · intro h
    exact ⟨fun hz => by rw [h0.mpr hz] at h; omega,
      by_contra fun hd => by rw [h2.mpr hd] at h; omega⟩
  · rintro ⟨hne, hd⟩; have : genericRank A ≠ 0 := fun h => hne (h0.mp h)
    have : genericRank A ≠ 2 := fun h => h2.mp h hd; omega

private theorem rank_map_w2_of_injective {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (A : Matrix (Fin 2) (Fin 2) K) : (A.map φ).rank = A.rank := by
  have hzero : A.map φ = 0 ↔ A = 0 := ⟨fun h => Matrix.ext fun i j => φ.injective (by
      rw [Matrix.zero_apply, map_zero]; exact congrFun (congrFun h i) j), by
       rintro rfl
       exact Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]⟩
  have hdet : (A.map φ).det = 0 ↔ A.det = 0 := by
    rw [det_map_hom]; exact ⟨fun h => φ.injective (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩
  by_cases hz : A = 0
  · rw [(rank_eq_zero_iff_eq_zero _).mpr hz, (rank_eq_zero_iff_eq_zero _).mpr (hzero.mpr hz)]
  · by_cases hd : A.det = 0
    · rw [(rank_one_iff_two_by_two _).mpr ⟨hz, hd⟩,
        (rank_one_iff_two_by_two _).mpr ⟨mt hzero.mp hz, hdet.mpr hd⟩]
    · rw [(rank_two_iff_det_ne_zero _).mpr hd, (rank_two_iff_det_ne_zero _).mpr (mt hdet.mp hd)]

theorem genericRank_map_w2 {σ K L : Type*} [Field K] [Field L] [Algebra K L]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial σ K)) :
    genericRank (A.map (MvPolynomial.map (algebraMap K L))) = genericRank A := by
  have hinj := MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective (σ := σ)
  have hzero : A.map (MvPolynomial.map (algebraMap K L)) = 0 ↔ A = 0 :=
    ⟨fun h => Matrix.ext fun i j => hinj (by
      rw [Matrix.zero_apply, map_zero]; exact congrFun (congrFun h i) j), by
       rintro rfl
       exact Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]⟩
  have hdet : (A.map (MvPolynomial.map (algebraMap K L))).det = 0 ↔ A.det = 0 := by
    rw [det_map_hom]; exact ⟨fun h => hinj (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩
  by_cases hz : A = 0
  · rw [(genericRank_eq_zero_iff _).mpr hz, (genericRank_eq_zero_iff _).mpr (hzero.mpr hz)]
  · by_cases hd : A.det = 0
    · rw [(genericRank_one_iff_two_by_two _).mpr ⟨hz, hd⟩,
        (genericRank_one_iff_two_by_two _).mpr ⟨mt hzero.mp hz, hdet.mpr hd⟩]
    · rw [(genericRank_two_iff_det_ne_zero _).mpr hd,
        (genericRank_two_iff_det_ne_zero _).mpr (mt hdet.mp hd)]

/-! ### §2. Elementary Specialization Helpers over Infinite Fields -/
private theorem coeff_update_X_C {K : Type*} [Field K] {n : ℕ}
    (x : Fin n) (b : K) (d m' : Fin n →₀ ℕ) (r : K) :
    (MvPolynomial.aeval (Function.update (X : Fin n → MvPolynomial (Fin n) K) x (C b))
      (monomial d r)).coeff m' = if d.erase x = m' then r * b ^ d x else 0 := by
  classical
  rw [aeval_monomial, algebraMap_eq]
  have hprod : d.prod (fun v k =>
      (Function.update (X : Fin n → MvPolynomial (Fin n) K) x (C b) v) ^ k) =
      C (b ^ d x) * monomial (d.erase x) 1 := by
    rw [Finsupp.prod, monomial_eq, map_one, one_mul, Finsupp.prod]
    by_cases hxd : x ∈ d.support
    · rw [← Finset.mul_prod_erase d.support _ hxd, Function.update_self, ← map_pow,
        Finsupp.support_erase]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvx : v ≠ x := (Finset.mem_erase.mp hv).left
      rw [Function.update_of_ne hvx, Finsupp.erase_ne hvx]
    · rw [Finsupp.notMem_support_iff.mp hxd, pow_zero, map_one, one_mul,
        Finsupp.erase_of_notMem_support hxd]
      refine Finset.prod_congr rfl fun v hv =>
        by rw [Function.update_of_ne (fun h => hxd (by rwa [← h]))]
  rw [hprod, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one, coeff_monomial]
private theorem exists_eval_one_var_three_ne_zero {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (x : Fin n) {p₁ p₂ p₃ : MvPolynomial (Fin n) K}
    (h1 : p₁ ≠ 0) (h2 : p₂ ≠ 0) (h3 : p₃ ≠ 0) :
    ∃ b : K,
      MvPolynomial.aeval (Function.update (X : Fin n → MvPolynomial (Fin n) K) x (C b)) p₁ ≠ 0 ∧
      MvPolynomial.aeval (Function.update (X : Fin n → MvPolynomial (Fin n) K) x (C b)) p₂ ≠ 0 ∧
      MvPolynomial.aeval (Function.update (X : Fin n → MvPolynomial (Fin n) K) x (C b)) p₃ ≠ 0 := by
  classical
  have hfin : ∀ p : MvPolynomial (Fin n) K, p ≠ 0 → {b : K | MvPolynomial.aeval
        (Function.update (X : Fin n → MvPolynomial (Fin n) K) x (C b)) p = 0}.Finite := by
    intro p hp; obtain ⟨m, hm⟩ := support_nonempty.mpr hp; set m' : Fin n →₀ ℕ := m.erase x
    let u : K[X] := ∑ d ∈ p.support.filter (fun d => d.erase x = m'),
      Polynomial.monomial (d x) (p.coeff d)
    have hu_ne : u ≠ 0 := fun hz => by
      have hc := congrArg (Polynomial.lcoeff K (m x)) hz; dsimp only [u] at hc
      rw [map_zero, map_sum, Finset.sum_eq_single m] at hc
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same] at hc
        exact mem_support_iff.mp hm hc
      · intro d hd hdm; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        by_cases hdx : d x = m x
        · exfalso; apply hdm; ext v
          by_cases hvx : v = x
          · exact hvx ▸ hdx
          · have := congrArg (fun f : Fin n →₀ ℕ => f v) (Finset.mem_filter.mp hd).right
            simpa only [m', Finsupp.erase_ne hvx] using this
        · exact Finsupp.single_eq_of_ne (Ne.symm hdx)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, rfl⟩) (by simpa [m'] using hnot)
    refine (Polynomial.roots u).toFinset.finite_toSet.subset fun b hb => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hu_ne, Polynomial.IsRoot]
    have hc := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff m') hb
    rw [show (0 : MvPolynomial (Fin n) K).coeff m' = 0 from rfl,
      MvPolynomial.as_sum p, map_sum, coeff_sum] at hc
    simp_rw [coeff_update_X_C] at hc; rw [← hc]; change Polynomial.evalRingHom b u = _
    dsimp only [u]; rw [map_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp [Polynomial.coe_evalRingHom]
  have hbad := ((hfin p₁ h1).union (hfin p₂ h2)).union (hfin p₃ h3)
  obtain ⟨b, hb⟩ := (Set.infinite_univ.sdiff hbad).nonempty; have hb' : b ∉ _ := hb.right
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hb'
  exact ⟨b, hb'.left.left, hb'.left.right, hb'.right⟩
private theorem exists_support_subset_of_aeval_ne_zero {K : Type*} [Field K] {n : ℕ}
    {S : Finset (Fin n)} {g : MvPolynomial (Fin n) K} {σ : Fin n → MvPolynomial (Fin n) K}
    (hzero : ∀ i, i ∉ S → σ i = 0) (hne : MvPolynomial.aeval σ g ≠ 0) :
    ∃ τ : Fin n →₀ ℕ, τ.support ⊆ S ∧ g.coeff τ ≠ 0 := by
  classical
  by_contra hall; push Not at hall; apply hne
  rw [MvPolynomial.as_sum g, map_sum]; refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨i, hid, hiS⟩ := Finset.not_subset.mp fun h => mem_support_iff.mp hd (hall d h)
  rw [aeval_monomial, Finsupp.prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hid
    (by rw [hzero i hiS, zero_pow (Finsupp.mem_support_iff.mp hid)]))
private theorem eval_interval_singleton_eq {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (t : Fin n) :
    (P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a) =
      (P.layer t).map (Polynomial.eval (a (P.order t))) := by
  rw [P.intervalProd_singleton t]; refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [algebraMap_eq]

theorem invertible_w2_row_conc {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n)) {p₀ q₀ : ℕ}
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (row : Fin 2 → K) :
    IsStronglyConcentratedMat 1
      ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (row j)) *
        shiftedFrozenInterval P a F₀ p₀ q₀) := by
  have h1 : (Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (row j)) =
      (Matrix.of fun (_ : Fin 1) j => row j).map (C : K → MvPolynomial (Fin n) K) :=
    Matrix.ext fun _ _ => rfl
  rw [h1]
  exact isStronglyConcentrated_shiftedFrozenInterval_of_isUnit _ P a F₀ hinv
private theorem invertible_w2_col_conc {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (col : Fin 2 → K) :
    IsStronglyConcentratedMat 1
      (shiftedFrozenInterval P a F₀ p₀ q₀ * (Matrix.of fun i (_ : Fin 1) => C (col i))) := by
  have hinv_tr : ∀ t : Fin n, n - q₀ ≤ t.val → t.val < n - p₀ →
      IsUnit ((P.transpose.layer t).map (Polynomial.eval (a (P.transpose.order t)))) := by
    intro t ht1 ht2
    have hu := hinv t.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    have hmat : (P.transpose.layer t).map (Polynomial.eval (a (P.transpose.order t))) =
        ((P.layer t.rev).map (Polynomial.eval (a (P.order t.rev)))).transpose :=
      Matrix.ext fun i j => by simp [UnknownOrderROABP.transpose, Matrix.transpose_apply]
    rwa [hmat, Matrix.det_transpose]
  have htr : shiftedFrozenInterval P a F₀ p₀ q₀ * (Matrix.of fun i (_ : Fin 1) => C (col i)) =
      ((Matrix.of fun (_ : Fin 1) j => C (col j)) *
        shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)).transpose := by
    rw [Matrix.transpose_mul]; congr 1
    simp only [shiftedFrozenInterval, P.intervalProd_transpose hpq hq]
    exact Matrix.ext fun _ _ => rfl
  rw [htr]; intro m
  have hcm : matCoeff ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (col j)) *
      shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)).transpose m =
      (matCoeff ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (col j)) *
      shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)) m).transpose :=
    Matrix.ext fun _ _ => rfl
  rw [hcm]
  refine Submodule.span_induction ?_ (by rw [Matrix.transpose_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [Matrix.transpose_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ hx)
    (invertible_w2_row_conc P.transpose a F₀ hinv_tr col m)
  rintro _ ⟨τ, hτ, rfl⟩; exact Submodule.subset_span ⟨τ, hτ, rfl⟩

/-- Given a nonzero dual evaluation of an outer product `(UL * col) ⊗ (row * UR)` over disjoint
invertible intervals `[p₀, tMin)` and `(tMax, q₀)`, extracts a pair `(τL, τR)` each of support
at most `1` giving a nonzero coefficient `τL + τR`. -/
private theorem exists_disjoint_outer_pair {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} {tMin tMax : Fin n} (htMin : p₀ ≤ tMin.val) (hmm : tMin.val ≤ tMax.val)
    (hinvL : ∀ t : Fin n, p₀ ≤ t.val → t.val < tMin.val →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (hinvR : ∀ t : Fin n, tMax.val + 1 ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (Λ : Matrix (Fin 2) (Fin 2) K →ₗ[K] K) (pV qV : Fin 2 → K)
    (hne : applyDualMat Λ (Matrix.of fun i j =>
      (shiftedFrozenInterval P a F₀ p₀ tMin.val *
        (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))) i 0 *
      ((Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
        shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀) 0 j) ≠ 0) :
    ∃ τL τR : Fin n →₀ ℕ, τL.support.card ≤ 1 ∧ τR.support.card ≤ 1 ∧
      (applyDualMat Λ (Matrix.of fun i j =>
        (shiftedFrozenInterval P a F₀ p₀ tMin.val *
          (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))) i 0 *
        ((Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
          shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀) 0 j)).coeff (τL + τR) ≠ 0 := by
  classical
  set colP : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) :=
    shiftedFrozenInterval P a F₀ p₀ tMin.val *
      (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))
  set rowQ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
    (Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
      shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀
  have hcol_only : ∀ i m, (colP i 0).coeff m ≠ 0 →
      ∀ v, m v ≠ 0 → (P.order.symm v).val < tMin.val := fun i m hm v hmv => by_contra fun hge => by
    apply hm; simp only [colP, Matrix.mul_apply, Matrix.of_apply, coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_comm, coeff_C_mul]
    exact mul_eq_zero_of_right _ (by_contra fun hne' => hmv
      (shiftedFrozenInterval_coeff_zero_outside P a F₀ p₀ tMin.val
        (Or.inr (Or.inr (not_lt.mp hge))) i k m hne'))
  have hrow_only : ∀ j m, (rowQ 0 j).coeff m ≠ 0 →
      ∀ v, m v ≠ 0 → tMax.val < (P.order.symm v).val := fun j m hm v hmv => by_contra fun hle => by
    apply hm; simp only [rowQ, Matrix.mul_apply, Matrix.of_apply, coeff_sum, coeff_C_mul]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (by_contra fun hne' => hmv
      (shiftedFrozenInterval_coeff_zero_outside P a F₀ (tMax.val + 1) q₀
        (Or.inr (Or.inl (by omega))) k j m hne'))
  obtain ⟨s, hs⟩ := support_nonempty.mpr hne; have hs' := mem_support_iff.mp hs
  rw [coeff_applyDualMat] at hs'
  have hex_pair : ∃ d₁ d₂ : Fin n →₀ ℕ,
      Λ (Matrix.of fun i j => (colP i 0).coeff d₁ * (rowQ 0 j).coeff d₂) ≠ 0 := by
    by_contra hall; push Not at hall; apply hs'
    have hme : matCoeff (Matrix.of fun i j => colP i 0 * rowQ 0 j) s = ∑ ab ∈ Finset.antidiagonal s,
          Matrix.of fun i j => (colP i 0).coeff ab.fst * (rowQ 0 j).coeff ab.snd :=
      Matrix.ext fun i j => by
        simp only [matCoeff, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply, coeff_mul]
    rw [hme, map_sum]; exact Finset.sum_eq_zero fun ab _ => hall ab.fst ab.snd
  obtain ⟨d₁, d₂, hd₁₂⟩ := hex_pair
  let ΛL : Matrix (Fin 2) (Fin 1) K →ₗ[K] K :=
    { toFun := fun M => Λ (Matrix.of fun i j => M i 0 * (rowQ 0 j).coeff d₂)
      map_add' := fun A B => by
        rw [← map_add]; congr 1; exact Matrix.ext fun i j => by simp [add_mul]
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, ← map_smul]; congr 1
        exact Matrix.ext fun i j => by simp [mul_assoc] }
  have hcol_c := invertible_w2_col_conc P a F₀ htMin (by omega) hinvL pV
  obtain ⟨τL, hτL_card, hτL_ne⟩ : ∃ τL : Fin n →₀ ℕ, τL.support.card ≤ 1 ∧
      ΛL (matCoeff colP τL) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hd₁₂ ((isStronglyConcentrated_iff_dual.mp hcol_c) ΛL hall d₁)
  let ΛR : Matrix (Fin 1) (Fin 2) K →ₗ[K] K :=
    { toFun := fun M => Λ (Matrix.of fun i j => (colP i 0).coeff τL * M 0 j)
      map_add' := fun A B => by
        rw [← map_add]; congr 1; exact Matrix.ext fun i j => by simp [mul_add]
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, ← map_smul]; congr 1
        exact Matrix.ext fun i j => by simp; ring }
  have hrow_c := invertible_w2_row_conc P a F₀ hinvR qV
  obtain ⟨τR, hτR_card, hτR_ne⟩ : ∃ τR : Fin n →₀ ℕ, τR.support.card ≤ 1 ∧
      ΛR (matCoeff rowQ τR) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hτL_ne ((isStronglyConcentrated_iff_dual.mp hrow_c) ΛR hall d₂)
  refine ⟨τL, τR, hτL_card, hτR_card, ?_⟩
  rw [coeff_applyDualMat]
  have hτL_ok : ∀ v, τL v ≠ 0 → (P.order.symm v).val < tMin.val := fun v hv => by_contra fun h =>
    hτR_ne (by
      have hz : Matrix.of (fun i j => (colP i 0).coeff τL * matCoeff rowQ τR 0 j) = 0 :=
        Matrix.ext fun i j => by
          have : (colP i 0).coeff τL = 0 := by_contra fun hc => h (hcol_only i τL hc v hv)
          simp [this]
      change Λ _ = 0; rw [hz, map_zero])
  have hτR_ok : ∀ v, τR v ≠ 0 → tMax.val < (P.order.symm v).val := fun v hv => by_contra fun h =>
    hτR_ne (by
      have hz : Matrix.of (fun i j => (colP i 0).coeff τL * matCoeff rowQ τR 0 j) = 0 :=
        Matrix.ext fun i j => by
          have : (rowQ 0 j).coeff τR = 0 := by_contra fun hc => h (hrow_only j τR hc v hv)
          simp [matCoeff, this]
      change Λ _ = 0; rw [hz, map_zero])
  have hme : matCoeff (Matrix.of fun i j => colP i 0 * rowQ 0 j) (τL + τR) =
      Matrix.of fun i j => (colP i 0).coeff τL * (rowQ 0 j).coeff τR := Matrix.ext fun i j => by
      simp only [matCoeff, Matrix.map_apply, Matrix.of_apply, coeff_mul]
      rw [Finset.sum_eq_single (τL, τR)]
      · intro ⟨e₁, e₂⟩ he hne_p
        by_cases h1 : (colP i 0).coeff e₁ = 0
        · rw [h1, zero_mul]
        · by_cases h2 : (rowQ 0 j).coeff e₂ = 0
          · rw [h2, mul_zero]
          · exfalso; apply hne_p; have hsum := Finset.mem_antidiagonal.mp he
            have he1 : e₁ = τL := by
              ext v; have hv := congrArg (fun f : Fin n →₀ ℕ => f v) hsum
              simp only [Finsupp.add_apply] at hv
              by_cases hlt : (P.order.symm v).val < tMin.val
              · have := by_contra fun h => by have := hrow_only j e₂ h2 v h; omega
                have := by_contra fun h => (by have := hτR_ok v h; omega); omega
              · have := by_contra fun h => hlt (hcol_only i e₁ h1 v h)
                have := by_contra fun h => hlt (hτL_ok v h); omega
            exact Prod.ext he1 (add_left_cancel (he1 ▸ hsum))
      · intro hnot
        have hmem : (τL, τR) ∈ Finset.antidiagonal (τL + τR) := Finset.mem_antidiagonal.mpr rfl
        exact absurd hmem hnot
  rw [hme]; exact hτR_ne

/-- Extract constant-evaluation equality for a polynomial depending only on variables in `S`. -/
private theorem aeval_eq_C_eval {K : Type*} [Field K] {n : ℕ}
    (pt : Fin n → K) {σ : Fin n → MvPolynomial (Fin n) K} {f : MvPolynomial (Fin n) K}
    (h : ∀ v, (∃ m, f.coeff m ≠ 0 ∧ m v ≠ 0) → σ v = C (pt v)) :
    MvPolynomial.aeval σ f = C (MvPolynomial.eval pt f) := by
  classical
  rw [aeval_congr_of_coeff_zero (σ₂ := fun v => C (pt v)) h]; clear h
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp]

/-! ### §3. Sharp Width-2 Interval Strong `4`-Concentration -/
private theorem strong_four_concentration_interval_w2_infinite {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hpres : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      ((P.intervalProd p q).map (MvPolynomial.eval a)).rank = genericRank (P.intervalProd p q)) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
  classical
  have hlayer_inv_of_r2 : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      genericRank (P.intervalProd t.val (t.val + 1)) = 2 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht1 ht2 hr2 => by
    have hd := (rank_two_iff_det_ne_zero _).mp
      ((hpres t.val (t.val + 1) ht1 (Nat.le_succ _) ht2).trans hr2)
    rw [eval_interval_singleton_eq] at hd
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  set r := genericRank (P.intervalProd p₀ q₀); have hr_le : r ≤ 2 := rank_le_two _
  by_cases hr0 : r = 0
  · have hz := (genericRank_eq_zero_iff _).mp hr0
    rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = 0 by
      rw [shiftedFrozenInterval, hz]
      exact Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]]
    exact isStronglyConcentratedMat_zero 4
  by_cases hr2 : r = 2
  · have hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
        IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht1 ht2 => by
      refine hlayer_inv_of_r2 t ht1 ht2 ?_
      have hfac : P.intervalProd p₀ q₀ = P.intervalProd p₀ t.val *
          P.intervalProd t.val (t.val + 1) * P.intervalProd (t.val + 1) q₀ := by
        rw [P.intervalProd_mul ht1 (Nat.le_succ _), P.intervalProd_mul (by omega) ht2]
      have hge : r ≤ genericRank (P.intervalProd t.val (t.val + 1)) := by
        change genericRank (P.intervalProd p₀ q₀) ≤ _; rw [hfac]
        exact (genericRank_le_of_mul_left _ _).trans (genericRank_le_of_mul_right _ _)
      have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := rank_le_two _; omega
    have h1C : (1 : Matrix (Fin 2) (Fin 2) K).map (C : K → MvPolynomial (Fin n) K) = 1 :=
      Matrix.ext fun i j => by simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have h3 : IsStronglyConcentratedMat 3 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
      rw [← Matrix.one_mul (shiftedFrozenInterval P a F₀ p₀ q₀), ← h1C]
      exact isStronglyConcentrated_shiftedFrozenInterval_of_isUnit _ P a F₀ hinv
    exact h3.mono (by decide)
  -- Main case: `r = 1`.
  have hr1 : r = 1 := by omega
  have hev_full_ne : (P.intervalProd p₀ q₀).map (MvPolynomial.eval a) ≠ 0 :=
    ((rank_one_iff_two_by_two _).mp ((hpres p₀ q₀ le_rfl hpq le_rfl).trans hr1)).left
  have hlayer_ne0 : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      genericRank (P.intervalProd t.val (t.val + 1)) ≠ 0 := fun t ht1 ht2 hz => by
    have hfac : P.intervalProd p₀ q₀ = P.intervalProd p₀ t.val *
        P.intervalProd t.val (t.val + 1) * P.intervalProd (t.val + 1) q₀ := by
      rw [P.intervalProd_mul ht1 (Nat.le_succ _), P.intervalProd_mul (by omega) ht2]
    have hge : r ≤ genericRank (P.intervalProd t.val (t.val + 1)) := by
      change genericRank (P.intervalProd p₀ q₀) ≤ _; rw [hfac]
      exact (genericRank_le_of_mul_left _ _).trans (genericRank_le_of_mul_right _ _)
    omega
  set R1 : Finset (Fin n) := Finset.univ.filter fun t =>
    p₀ ≤ t.val ∧ t.val < q₀ ∧ genericRank (P.intervalProd t.val (t.val + 1)) = 1
  have hinv_not_R1 : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ → t ∉ R1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht1 ht2 hnot => by
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := rank_le_two _
    have := hlayer_ne0 t ht1 ht2; have := hnot ht1 ht2; exact hlayer_inv_of_r2 t ht1 ht2 (by omega)
  have hR1_ne : R1.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdet : ∀ m, p₀ ≤ m → m ≤ q₀ →
        ((P.intervalProd p₀ m).map (MvPolynomial.eval a)).det ≠ 0 := by
      intro m hpm hmq
      induction m with
      | zero =>
        rw [show p₀ = 0 by omega, P.intervalProd_empty le_rfl,
          show (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)).map (MvPolynomial.eval a) = 1
            from Matrix.ext fun i j => by simp [Matrix.one_apply], Matrix.det_one]
        exact one_ne_zero
      | succ m ih =>
        by_cases hpe : p₀ = m + 1
        · rw [← hpe, P.intervalProd_empty le_rfl,
            show (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)).map (MvPolynomial.eval a) =
              1 from Matrix.ext fun i j => by simp [Matrix.one_apply], Matrix.det_one]
          exact one_ne_zero
        · rw [← P.intervalProd_mul (b := m) (by omega) (Nat.le_succ m)]
          change (RingHom.mapMatrix (MvPolynomial.eval a) _).det ≠ 0; rw [map_mul, Matrix.det_mul]
          have hmn : m < n := (by omega); have hpm' : p₀ ≤ m := by omega
          have hmq' : m < q₀ := by omega
          have hu := hinv_not_R1 ⟨m, hmn⟩ hpm' hmq' (hempty ▸ Finset.notMem_empty _)
          rw [← eval_interval_singleton_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu
          exact mul_ne_zero (ih (by omega) (by omega)) hu
    have := (rank_two_iff_det_ne_zero _).mpr (hdet q₀ hpq le_rfl)
    have := (hpres p₀ q₀ le_rfl hpq le_rfl).trans hr1; omega
  set tMin := R1.min' hR1_ne; set tMax := R1.max' hR1_ne
  obtain ⟨htMin_ge, htMin_lt, htMin_r1⟩ := (Finset.mem_filter.mp (Finset.min'_mem R1 hR1_ne)).right
  obtain ⟨htMax_ge, htMax_lt, htMax_r1⟩ := (Finset.mem_filter.mp (Finset.max'_mem R1 hR1_ne)).right
  have hmm : tMin.val ≤ tMax.val := Finset.min'_le R1 tMax (Finset.max'_mem R1 hR1_ne)
  have hinvL : ∀ t : Fin n, p₀ ≤ t.val → t.val < tMin.val →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 =>
    hinv_not_R1 t h1 (by omega) fun hm => not_le.mpr h2 (Finset.min'_le R1 t hm)
  have hinvR : ∀ t : Fin n, tMax.val + 1 ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 =>
    hinv_not_R1 t (by omega) h2 fun hm => not_le.mpr h1 (Finset.le_max' R1 t hm)
  -- Pick nonzero-at-`0` pivot of `ML` (and `MR`).
  have hpivot : ∀ (t : Fin n), p₀ ≤ t.val → t.val < q₀ →
      genericRank (P.intervalProd t.val (t.val + 1)) = 1 →
      ∃ i₀ j₀ : Fin 2, MvPolynomial.eval 0 (shiftedFrozenInterval P a F₀ t.val (t.val + 1) i₀ j₀) ≠
        0 := fun t h1 h2 hr => by
    by_contra hall; push Not at hall
    have hne := ((rank_one_iff_two_by_two _).mp
      ((hpres t.val (t.val + 1) h1 (Nat.le_succ _) h2).trans hr)).left
    rw [← eval_zero_shiftedFrozenInterval P a F₀] at hne
    exact hne (Matrix.ext fun i j => hall i j)
  obtain ⟨iL, jL, hL0⟩ := hpivot tMin htMin_ge htMin_lt htMin_r1
  set Mfull := shiftedFrozenInterval P a F₀ p₀ q₀
  set UL := shiftedFrozenInterval P a F₀ p₀ tMin.val
  set ML := shiftedFrozenInterval P a F₀ tMin.val (tMin.val + 1)
  set UR := shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀
  have hML_fac := smul_eq_outer_of_det_zero ML (by
    change ((P.intervalProd tMin.val (tMin.val + 1)).map (shiftFreeze a F₀).toRingHom).det = 0
    rw [det_map_hom, ((genericRank_one_iff_two_by_two _).mp htMin_r1).right, map_zero]) iL jL
  set x₁ := P.order tMin
  set x₂ := P.order tMax; rw [IsStronglyConcentratedMat, isStronglyConcentrated_iff_dual]
  intro Λ hΛ m; by_contra hΛm
  have hΛ_ne : applyDualMat Λ Mfull ≠ 0 := fun h => hΛm (by rw [← coeff_applyDualMat, h]; rfl)
  -- Conclude from `aeval σ (Λ Mfull) = C sc * Λ(outer)` with `sc ≠ 0`.
  have hclose : ∀ (b₁ b₂ sc : K) (pV qV : Fin 2 → K), sc ≠ 0 →
      (let σ : Fin n → MvPolynomial (Fin n) K := fun i =>
        if i = x₁ then C b₁ else if i = x₂ then C b₂
        else if i ∉ F₀ ∧ ((P.order.symm i).val < tMin.val ∨ tMax.val < (P.order.symm i).val)
          then X i else 0
       MvPolynomial.aeval σ (applyDualMat Λ Mfull) = C sc * applyDualMat Λ (Matrix.of fun i j =>
           (UL * (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))) i 0 *
           ((Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) * UR) 0 j)) →
      applyDualMat Λ (Matrix.of fun i j =>
        (UL * (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))) i 0 *
        ((Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) * UR) 0 j) ≠ 0 →
      False := by
    intro b₁ b₂ sc pV qV hsc heq houter
    obtain ⟨τL, τR, hcL, hcR, hcoeff⟩ :=
      exists_disjoint_outer_pair P a F₀ htMin_ge hmm hinvL hinvR Λ pV qV houter
    set T := τL.support ∪ τR.support
    set σ : Fin n → MvPolynomial (Fin n) K := fun i =>
      if i = x₁ then C b₁ else if i = x₂ then C b₂
      else if i ∉ F₀ ∧ ((P.order.symm i).val < tMin.val ∨ tMax.val < (P.order.symm i).val)
        then X i else 0
    let kill := MvPolynomial.aeval (R := K) fun i : Fin n =>
      if i ∈ T then (X i : MvPolynomial (Fin n) K) else 0
    have hk_ne : kill (MvPolynomial.aeval σ (applyDualMat Λ Mfull)) ≠ 0 := fun hz => by
      have hsub : (τL + τR).support ⊆ T := Finsupp.support_add
      have hc := coeff_kill_outside T (MvPolynomial.aeval σ (applyDualMat Λ Mfull)) hsub
      rw [show MvPolynomial.aeval (fun i => if i ∈ T then X i else 0) _ = 0 from hz] at hc
      rw [heq, coeff_C_mul] at hc; exact mul_ne_zero hsc hcoeff hc.symm
    let σ' : Fin n → MvPolynomial (Fin n) K := fun i => kill (σ i)
    have hcomp : kill (MvPolynomial.aeval σ (applyDualMat Λ Mfull)) =
        MvPolynomial.aeval σ' (applyDualMat Λ Mfull) := by
      rw [← AlgHom.comp_apply]
      exact congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K =>
        f (applyDualMat Λ Mfull)) (by ext v; simp [σ'])
    rw [hcomp] at hk_ne
    obtain ⟨τ, hτ_sub, hτ_ne⟩ := exists_support_subset_of_aeval_ne_zero
      (S := {x₁, x₂} ∪ T) (fun i hi => by
        have h1 : i ≠ x₁ := fun h => hi (by simp [h])
        have h2 : i ≠ x₂ := fun h => hi (by simp [h])
        have hT : i ∉ T := fun h => hi (by simp [h])
        simp only [σ', σ, ite_eq_right h1, ite_eq_right h2]
        split_ifs
        · simp [kill, hT]
        · exact map_zero _) hk_ne
    have hcard : τ.support.card ≤ 4 := by
      have h1 : τ.support.card ≤ ({x₁, x₂} ∪ T).card := Finset.card_le_card hτ_sub
      have h2 : ({x₁, x₂} ∪ T).card ≤ ({x₁, x₂} : Finset (Fin n)).card + T.card :=
        Finset.card_union_le _ _
      have h3 : T.card ≤ τL.support.card + τR.support.card := Finset.card_union_le _ _
      have h4 : ({x₁, x₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two; omega
    rw [coeff_applyDualMat] at hτ_ne; exact hτ_ne (hΛ τ hcard)
  -- Helper: `aeval zMid` fixes `UL, UR, ML, MR`.
  let zMid : Fin n → MvPolynomial (Fin n) K := fun i =>
    if i = x₁ ∨ i = x₂ then X i
    else if i ∉ F₀ ∧ ((P.order.symm i).val < tMin.val ∨ tMax.val < (P.order.symm i).val) then X i
    else 0
  have hzMid_fix : ∀ p q, (q ≤ tMin.val ∨ tMax.val + 1 ≤ p ∨
      (p = tMin.val ∧ q = tMin.val + 1) ∨ (p = tMax.val ∧ q = tMax.val + 1)) →
      ∀ i j, MvPolynomial.aeval zMid (shiftedFrozenInterval P a F₀ p q i j) =
        shiftedFrozenInterval P a F₀ p q i j := fun p q hcase i j => by
    refine (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => ?_).trans
      (MvPolynomial.aeval_X_left_apply _)
    have hnF : v ∉ F₀ := fun hF =>
      hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q (Or.inl hF) i j d hd)
    have hge : p ≤ (P.order.symm v).val := by_contra fun h =>
      hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q (Or.inr (Or.inl (not_le.mp h)))
        i j d hd)
    have hlt : (P.order.symm v).val < q := by_contra fun h =>
      hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q (Or.inr (Or.inr (not_lt.mp h)))
        i j d hd)
    dsimp only [zMid]
    rcases hcase with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split_ifs with ha hb
      · rfl
      · rfl
      · exact absurd ⟨hnF, Or.inl (by omega)⟩ hb
    · split_ifs with ha hb
      · rfl
      · rfl
      · exact absurd ⟨hnF, Or.inr (by omega)⟩ hb
    · exact ite_eq_left (Or.inl (by
        rw [show x₁ = P.order (P.order.symm v) from congrArg P.order (Fin.ext (by omega)),
          Equiv.apply_symm_apply]))
    · exact ite_eq_left (Or.inr (by
        rw [show x₂ = P.order (P.order.symm v) from congrArg P.order (Fin.ext (by omega)),
          Equiv.apply_symm_apply]))
  have hsingle_only : ∀ (t : Fin n) i j d,
      (shiftedFrozenInterval P a F₀ t.val (t.val + 1) i j).coeff d ≠ 0 →
      ∀ v, d v ≠ 0 → v = P.order t := fun t i j d hd v hdv => by_contra fun hne =>
    hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ t.val (t.val + 1) (Or.inr (by
        have : (P.order.symm v).val ≠ t.val := fun he =>
          hne (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext he])
        omega)) i j d hd)
  by_cases hsame : tMin = tMax
  · set hL := ML iL jL
    set pL : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) := Matrix.of fun i _ => ML i jL
    set qL : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) := Matrix.of fun _ j => ML iL j
    have hfac : hL • Mfull = Matrix.of fun i j => (UL * pL) i 0 * (qL * UR) 0 j := by
      have hm : Mfull = UL * ML * UR := by
        dsimp only [Mfull, UL, ML, UR]
        rw [← hsame, shiftedFrozenInterval_mul P a F₀ htMin_ge (Nat.le_succ _),
          shiftedFrozenInterval_mul P a F₀ (by omega) htMin_lt]
      rw [hm, ← Matrix.smul_mul, ← Matrix.mul_smul, hML_fac]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, pL, qL, Fin.sum_univ_two]; ring
    have hdual : hL * applyDualMat Λ Mfull =
        applyDualMat Λ (Matrix.of fun i j => (UL * pL) i 0 * (qL * UR) 0 j) := by
      rw [← applyDualMat_smul, hfac]
    have hL_ne : hL ≠ 0 := fun h => hL0 (by rw [h, map_zero])
    have hout_ne : applyDualMat Λ (Matrix.of fun i j => (UL * pL) i 0 * (qL * UR) 0 j) ≠ 0 :=
      hdual ▸ mul_ne_zero hL_ne hΛ_ne
    obtain ⟨b₁, hb1_hL, _, hb1_out⟩ := exists_eval_one_var_three_ne_zero x₁ hL_ne hL_ne hout_ne
    let upd := Function.update (X : Fin n → MvPolynomial (Fin n) K) x₁ (C b₁)
    let pt : Fin n → K := Function.update 0 x₁ b₁
    have hML_c : ∀ i j, MvPolynomial.aeval upd (ML i j) = C (MvPolynomial.eval pt (ML i j)) :=
      fun i j => aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => by
        rw [hsingle_only tMin i j d hd v hdv]; simp [upd, pt, x₁]
    have hUL_u : ∀ i j, MvPolynomial.aeval upd (UL i j) = UL i j := fun i j =>
      (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        refine Function.update_of_ne (fun h : v = x₁ => hdv (by
          subst h
          exact shiftedFrozenInterval_coeff_zero_outside P a F₀ p₀ tMin.val
            (Or.inr (Or.inr (by simp [x₁]))) i j d hd)) _ _).trans
        (MvPolynomial.aeval_X_left_apply _)
    have hUR_u : ∀ i j, MvPolynomial.aeval upd (UR i j) = UR i j := fun i j =>
      (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        refine Function.update_of_ne (fun h : v = x₁ => hdv (by
          subst h
          exact shiftedFrozenInterval_coeff_zero_outside P a F₀ (tMax.val + 1) q₀
            (Or.inr (Or.inl (by simp [x₁, hsame]))) i j d hd)) _ _).trans
        (MvPolynomial.aeval_X_left_apply _)
    have hout_u : MvPolynomial.aeval upd
        (applyDualMat Λ (Matrix.of fun i j => (UL * pL) i 0 * (qL * UR) 0 j)) =
        applyDualMat Λ (Matrix.of fun i j =>
          (UL * (Matrix.of fun r (_ : Fin 1) =>
            (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (ML r jL)))) i 0 *
          ((Matrix.of fun (_ : Fin 1) c =>
            (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (ML iL c))) * UR) 0 j) := by
      rw [aeval_applyDualMat]; congr 1; refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.mul_apply, map_sum, pL, qL,
        hUL_u, hUR_u, hML_c]
    have hLv_ne : MvPolynomial.eval pt hL ≠ 0 := fun h => hb1_hL (by rw [hML_c, h, map_zero])
    refine hclose b₁ b₁ (MvPolynomial.eval pt hL)⁻¹
      (fun r => MvPolynomial.eval pt (ML r jL)) (fun c => MvPolynomial.eval pt (ML iL c))
      (inv_ne_zero hLv_ne) ?_ (hout_u ▸ hb1_out)
    have hcomp : MvPolynomial.aeval (fun i => if i = x₁ then C b₁ else if i = x₂ then C b₁
        else if i ∉ F₀ ∧ ((P.order.symm i).val < tMin.val ∨ tMax.val < (P.order.symm i).val)
          then X i else 0) (applyDualMat Λ Mfull) =
        MvPolynomial.aeval upd (applyDualMat Λ Mfull) := by
      refine aeval_congr_of_coeff_zero fun v ⟨d, hd, hdv⟩ => ?_
      have hv_notF : v ∉ F₀ := fun hF => by
        apply hd; rw [coeff_applyDualMat]
        have : matCoeff Mfull d = 0 := Matrix.ext fun i j =>
          by_contra fun h => hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ p₀ q₀
            (Or.inl hF) i j d h)
        rw [this, map_zero]
      by_cases hv1 : v = x₁
      · subst hv1; simp [upd]
      · have hne_t : (P.order.symm v).val < tMin.val ∨ tMax.val < (P.order.symm v).val := by
          have : (P.order.symm v).val ≠ tMin.val := fun h => hv1 (by
            rw [← Equiv.apply_symm_apply P.order v, Fin.ext h])
          rw [← hsame]; omega
        have hv2 : v ≠ x₂ := by rwa [show x₂ = x₁ from congrArg P.order hsame.symm]
        rw [ite_eq_right hv1, ite_eq_right hv2, ite_eq_left ⟨hv_notF, hne_t⟩]
        exact (Function.update_of_ne hv1 _ _).symm
    dsimp only; rw [hcomp]; have h1 := congrArg (MvPolynomial.aeval upd) hdual
    rw [map_mul, hML_c iL jL, hout_u] at h1
    apply mul_left_cancel₀ (show (C (MvPolynomial.eval pt hL) : MvPolynomial (Fin n) K) ≠ 0 by
      rwa [ne_eq, C_eq_zero])
    rw [h1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hLv_ne, map_one, one_mul]
  · -- `tMin < tMax`
    have hlt : tMin.val < tMax.val := lt_of_le_of_ne hmm fun h => hsame (Fin.ext h)
    have hx₁₂ : x₁ ≠ x₂ := fun h => hsame (P.order.injective h)
    obtain ⟨iR, jR, hR0⟩ := hpivot tMax htMax_ge htMax_lt htMax_r1
    set MR := shiftedFrozenInterval P a F₀ tMax.val (tMax.val + 1)
    set Mmid := shiftedFrozenInterval P a F₀ (tMin.val + 1) tMax.val
    have hMR_fac := smul_eq_outer_of_det_zero MR (by
      change ((P.intervalProd tMax.val (tMax.val + 1)).map (shiftFreeze a F₀).toRingHom).det = 0
      rw [det_map_hom, ((genericRank_one_iff_two_by_two _).mp htMax_r1).right, map_zero]) iR jR
    set hL := ML iL jL; set hR := MR iR jR
    set pL : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) := Matrix.of fun i _ => ML i jL
    set qL : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) := Matrix.of fun _ j => ML iL j
    set pR : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) := Matrix.of fun i _ => MR i jR
    set qR : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) := Matrix.of fun _ j => MR iR j
    set μ := (qL * Mmid * pR) 0 0
    have hfac : (hL * hR) • Mfull = μ • Matrix.of fun i j => (UL * pL) i 0 * (qR * UR) 0 j := by
      have hm : Mfull = UL * ML * Mmid * MR * UR := by
        dsimp only [Mfull, UL, ML, Mmid, MR, UR]
        rw [shiftedFrozenInterval_mul P a F₀ htMin_ge (Nat.le_succ _),
          shiftedFrozenInterval_mul P a F₀ (by omega) hlt,
          shiftedFrozenInterval_mul P a F₀ (by omega) (Nat.le_succ _),
          shiftedFrozenInterval_mul P a F₀ (by omega) htMax_lt]
      have hsm : (hL * hR) • Mfull = UL * (hL • ML) * Mmid * (hR • MR) * UR := by
        rw [hm]; refine Matrix.ext fun i j => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hsm, hML_fac, hMR_fac]; refine Matrix.ext fun i j => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
        μ, pL, qL, pR, qR, Fin.sum_univ_two]; ring
    set outP := applyDualMat Λ (Matrix.of fun i j => (UL * pL) i 0 * (qR * UR) 0 j)
    have hdual : (hL * hR) * applyDualMat Λ Mfull = μ * outP := by
      rw [← applyDualMat_smul, hfac, applyDualMat_smul]
    have hL_ne : hL ≠ 0 := fun h => hL0 (by rw [h, map_zero])
    have hR_ne : hR ≠ 0 := fun h => hR0 (by rw [h, map_zero])
    have hout_ne : outP ≠ 0 := fun h => by
      rw [h, mul_zero] at hdual; exact mul_ne_zero (mul_ne_zero hL_ne hR_ne) hΛ_ne hdual
    set μ0 := MvPolynomial.aeval zMid μ
    have hμ0_ne : μ0 ≠ 0 := fun hz => by
      have hev0 : MvPolynomial.eval 0 μ = 0 := by
        have hcomp : ∀ f : MvPolynomial (Fin n) K,
            MvPolynomial.eval 0 (MvPolynomial.aeval zMid f) = MvPolynomial.eval 0 f := fun f => by
          induction f using MvPolynomial.induction_on with
          | C r => simp
          | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
          | mul_X f₁ k h1 =>
            rw [map_mul, map_mul, map_mul, h1]; congr 1
            simp only [aeval_X, eval_X, zMid]; split_ifs <;> simp
        rw [← hcomp μ]; exact (congrArg (MvPolynomial.eval 0) hz).trans (map_zero _)
      apply hev_full_ne; rw [← eval_zero_shiftedFrozenInterval P a F₀ p₀ q₀]
      refine Matrix.ext fun i j => ?_
      have hij := congrArg (MvPolynomial.eval 0) (congrFun (congrFun hfac i) j)
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hev0, zero_mul] at hij
      exact (mul_eq_zero.mp hij).resolve_left (mul_ne_zero hL0 hR0)
    have hdual_z : (hL * hR) * MvPolynomial.aeval zMid (applyDualMat Λ Mfull) = μ0 * outP := by
      have h := congrArg (MvPolynomial.aeval zMid) hdual
      rw [map_mul, map_mul, map_mul, hzMid_fix _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        hzMid_fix _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))] at h
      have ho : MvPolynomial.aeval zMid outP = outP := by
        dsimp only [outP]; rw [aeval_applyDualMat]; congr 1; refine Matrix.ext fun i j => ?_
        have h1 : ∀ r s, MvPolynomial.aeval zMid (UL r s) = UL r s :=
          hzMid_fix p₀ tMin.val (Or.inl le_rfl)
        have h2 : ∀ r s, MvPolynomial.aeval zMid (UR r s) = UR r s :=
          hzMid_fix (tMax.val + 1) q₀ (Or.inr (Or.inl le_rfl))
        have h3 : ∀ r s, MvPolynomial.aeval zMid (ML r s) = ML r s :=
          hzMid_fix tMin.val (tMin.val + 1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have h4 : ∀ r s, MvPolynomial.aeval zMid (MR r s) = MR r s :=
          hzMid_fix tMax.val (tMax.val + 1) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.mul_apply, map_sum, pL, qR,
          h1, h2, h3, h4]
      rwa [ho] at h
    obtain ⟨b₁, hb1_hL, hb1_μ, hb1_out⟩ := exists_eval_one_var_three_ne_zero x₁ hL_ne hμ0_ne hout_ne
    let upd₁ := Function.update (X : Fin n → MvPolynomial (Fin n) K) x₁ (C b₁)
    obtain ⟨b₂, hb2_hR, hb2_μ, hb2_out⟩ := exists_eval_one_var_three_ne_zero x₂ hR_ne hb1_μ hb1_out
    let upd₂ := Function.update (X : Fin n → MvPolynomial (Fin n) K) x₂ (C b₂)
    let pt : Fin n → K := Function.update (Function.update 0 x₁ b₁) x₂ b₂
    let u12 : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
      (MvPolynomial.aeval upd₂).comp (MvPolynomial.aeval upd₁)
    have hu12_eq : u12 = MvPolynomial.aeval (fun v =>
        if v = x₁ then C b₁ else if v = x₂ then C b₂ else X v) := by
      ext v; simp only [u12, AlgHom.comp_apply, aeval_X, upd₁, upd₂]
      by_cases h1 : v = x₁
      · subst h1; simp
      · by_cases h2 : v = x₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hML_c : ∀ i j, u12 (ML i j) = C (MvPolynomial.eval pt (ML i j)) := fun i j => by
      rw [hu12_eq]
      exact aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => by
        rw [hsingle_only tMin i j d hd v hdv]; simp [pt, x₁, Function.update_of_ne hx₁₂]
    have hMR_c : ∀ i j, u12 (MR i j) = C (MvPolynomial.eval pt (MR i j)) := fun i j => by
      rw [hu12_eq]
      exact aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => by
        rw [hsingle_only tMax i j d hd v hdv]; simp [pt, x₂, hx₁₂.symm]
    have hμ0_c : u12 μ0 = C (MvPolynomial.eval pt μ0) := by
      rw [hu12_eq]; refine aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => ?_
      have hmem_pair : μ0 ∈ MvPolynomial.supported K ({x₁, x₂} : Set (Fin n)) := by
        have hsub : ∀ p q i j, tMin.val ≤ p → q ≤ tMax.val + 1 →
            shiftedFrozenInterval P a F₀ p q i j ∈ MvPolynomial.supported K
              {w : Fin n | tMin.val ≤ (P.order.symm w).val ∧
                (P.order.symm w).val < tMax.val + 1} := fun p q i j hp hq' => by
          rw [MvPolynomial.mem_supported]; intro w hw
          obtain ⟨e, he, hew⟩ := (MvPolynomial.mem_vars_iff_mem_support w).mp (Finset.mem_coe.mp hw)
          exact ⟨by_contra fun hc => Finsupp.mem_support_iff.mp hew
            (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q
              (Or.inr (Or.inl (by omega))) i j e (mem_support_iff.mp he)),
            by_contra fun hc => Finsupp.mem_support_iff.mp hew
              (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q
                (Or.inr (Or.inr (by omega))) i j e (mem_support_iff.mp he))⟩
        refine MvPolynomial.aeval_mem_of_mem_supported
          (s := {w : Fin n | tMin.val ≤ (P.order.symm w).val ∧
            (P.order.symm w).val < tMax.val + 1}) ?_ _ fun w hw => ?_
        · simp only [μ, Matrix.mul_apply, qL, pR, Matrix.of_apply]
          exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem
            (hsub _ _ _ _ le_rfl (by omega)) (hsub _ _ _ _ (by omega) (by omega)))
            (hsub _ _ _ _ (by omega) le_rfl)
        · dsimp only [zMid]
          by_cases hw12 : w = x₁ ∨ w = x₂
          · rw [ite_eq_left hw12]; exact Algebra.subset_adjoin ⟨w, by simpa using hw12, rfl⟩
          · rw [ite_eq_right hw12, ite_eq_right (by
              obtain ⟨hw1, hw2⟩ : tMin.val ≤ (P.order.symm w).val ∧
                (P.order.symm w).val < tMax.val + 1 := hw
              rintro ⟨_, h1 | h2⟩ <;> omega)]
            exact zero_mem _
      have hv := MvPolynomial.mem_supported.mp hmem_pair (Finset.mem_coe.mpr
        ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨d, mem_support_iff.mpr hd, Finsupp.mem_support_iff.mpr hdv⟩))
      rcases hv with rfl | rfl
      · simp [pt, Function.update_of_ne hx₁₂]
      · simp [pt, hx₁₂.symm]
    have hUL_u : ∀ i j, u12 (UL i j) = UL i j := fun i j => by
      rw [hu12_eq]
      exact (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        have h1 : v ≠ x₁ := fun h => hdv (h ▸ shiftedFrozenInterval_coeff_zero_outside
          P a F₀ p₀ tMin.val (Or.inr (Or.inr (by simp [x₁]))) i j d hd)
        have h2 : v ≠ x₂ := fun h => hdv (h ▸ shiftedFrozenInterval_coeff_zero_outside
          P a F₀ p₀ tMin.val (Or.inr (Or.inr (by simp [x₂]; omega))) i j d hd)
        simp [h1, h2]).trans (MvPolynomial.aeval_X_left_apply _)
    have hUR_u : ∀ i j, u12 (UR i j) = UR i j := fun i j => by
      rw [hu12_eq]
      exact (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        have h1 : v ≠ x₁ := fun h => hdv (h ▸ shiftedFrozenInterval_coeff_zero_outside
          P a F₀ (tMax.val + 1) q₀ (Or.inr (Or.inl (by simp [x₁]; omega))) i j d hd)
        have h2 : v ≠ x₂ := fun h => hdv (h ▸ shiftedFrozenInterval_coeff_zero_outside
          P a F₀ (tMax.val + 1) q₀ (Or.inr (Or.inl (by simp [x₂]))) i j d hd)
        simp [h1, h2]).trans (MvPolynomial.aeval_X_left_apply _)
    have hLv_ne : MvPolynomial.eval pt hL ≠ 0 := fun hz => by
      have h1 : MvPolynomial.aeval upd₁ hL = C (MvPolynomial.eval pt hL) :=
        aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => by
          rw [hsingle_only tMin iL jL d hd v hdv]; simp [upd₁, pt, x₁, Function.update_of_ne hx₁₂]
      exact hb1_hL (by rw [h1, hz, map_zero])
    have hRv_ne : MvPolynomial.eval pt hR ≠ 0 := fun hz => by
      have h1 : MvPolynomial.aeval upd₁ hR = hR :=
        (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
          refine Function.update_of_ne (fun h : v = x₁ => hx₁₂ (by
            have hv := hsingle_only tMax iR jR d hd v hdv
            rw [← h, hv])) _ _).trans
          (MvPolynomial.aeval_X_left_apply _)
      exact hb2_hR (by rw [← h1]; change u12 hR = 0; rw [hMR_c iR jR, hz, map_zero])
    have hμv_ne : MvPolynomial.eval pt μ0 ≠ 0 := fun hz =>
      hb2_μ (show u12 μ0 = 0 by rw [hμ0_c, hz, map_zero])
    have hout_u : u12 outP = applyDualMat Λ (Matrix.of fun i j =>
        (UL * (Matrix.of fun r (_ : Fin 1) =>
          (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (ML r jL)))) i 0 *
        ((Matrix.of fun (_ : Fin 1) c =>
          (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (MR iR c))) * UR) 0 j) := by
      dsimp only [outP]; change MvPolynomial.aeval upd₂ (MvPolynomial.aeval upd₁ _) = _
      rw [aeval_applyDualMat, aeval_applyDualMat]; congr 1; refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.mul_apply, map_sum, pL, qR]
      refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·)
        (hUL_u i k) (hML_c k jL)) (Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·)
        (hMR_c iR k) (hUR_u k j))
    refine hclose b₁ b₂ ((MvPolynomial.eval pt hL * MvPolynomial.eval pt hR)⁻¹ *
        MvPolynomial.eval pt μ0)
      (fun r => MvPolynomial.eval pt (ML r jL)) (fun c => MvPolynomial.eval pt (MR iR c))
      (mul_ne_zero (inv_ne_zero (mul_ne_zero hLv_ne hRv_ne)) hμv_ne) ?_ (hout_u ▸ hb2_out)
    have hcomp : MvPolynomial.aeval (fun i => if i = x₁ then C b₁ else if i = x₂ then C b₂
        else if i ∉ F₀ ∧ ((P.order.symm i).val < tMin.val ∨ tMax.val < (P.order.symm i).val)
          then X i else 0) (applyDualMat Λ Mfull) =
        u12 (MvPolynomial.aeval zMid (applyDualMat Λ Mfull)) := by
      rw [hu12_eq, ← AlgHom.comp_apply]; congr 1; ext v
      simp only [AlgHom.comp_apply, aeval_X, zMid]
      by_cases h1 : v = x₁
      · subst h1; simp
      · by_cases h2 : v = x₂
        · subst h2; simp [h1]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
          split_ifs <;> simp [h1, h2]
    dsimp only; rw [hcomp]; have h := congrArg u12 hdual_z
    rw [map_mul, map_mul, map_mul, hML_c iL jL, hMR_c iR jR, hμ0_c, hout_u, ← map_mul] at h
    apply mul_left_cancel₀ (show (C (MvPolynomial.eval pt hL * MvPolynomial.eval pt hR) :
        MvPolynomial (Fin n) K) ≠ 0 by rw [ne_eq, C_eq_zero]; exact mul_ne_zero hLv_ne hRv_ne)
    rw [h, ← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hLv_ne hRv_ne),
      one_mul]
private theorem shiftFreeze_map_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (a : Fin n → K) (F₀ : Finset (Fin n)) (f : MvPolynomial (Fin n) K) :
    shiftFreeze (fun i => algebraMap K L (a i)) F₀ (MvPolynomial.map (algebraMap K L) f) =
      MvPolynomial.map (algebraMap K L) (shiftFreeze a F₀ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [shiftFreeze]
  | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X f₁ k h1 =>
    rw [map_mul, map_mul, map_mul, map_mul, h1]; congr 1
    simp only [map_X, shiftFreeze, aeval_X]; split_ifs <;> simp

/-- **Sharp width-2 interval strong `4`-concentration (all fields `K`):** For every width-2
ROABP `P` over **any** field `K` (finite, infinite, positive characteristic, or imperfect), if
`a : Fin n → K` preserves the exact generic rank of every sub-interval of `[p₀, q₀)`, then
`shiftedFrozenInterval P a F₀ p₀ q₀` is strongly `4`-concentrated over `K` for every `F₀`. -/
theorem strong_four_concentration_interval_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hpres : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      ((P.intervalProd p q).map (MvPolynomial.eval a)).rank = genericRank (P.intervalProd p q)) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
  let L := FractionRing K[X]; let aL : Fin n → L := fun i => algebraMap K L (a i)
  have hpresL : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      (((P.baseChange (E := L)).intervalProd p q).map (MvPolynomial.eval aL)).rank =
        genericRank ((P.baseChange (E := L)).intervalProd p q) := fun p q hp hpq' hq' => by
    rw [P.intervalProd_baseChange, genericRank_map_w2]
    have hev : ((P.intervalProd p q).map (MvPolynomial.map (algebraMap K L))).map
        (MvPolynomial.eval aL) =
        ((P.intervalProd p q).map (MvPolynomial.eval a)).map (algebraMap K L) :=
      Matrix.ext fun i j => by simp only [Matrix.map_apply, aL]; exact eval_map_algebraMap a _
    rw [hev, rank_map_w2_of_injective]; exact hpres p q hp hpq' hq'
  have : Infinite L := infinite_fracPoly K
  have hinf := strong_four_concentration_interval_w2_infinite (P.baseChange (E := L)) aL F₀
    hpq hq hpresL
  have hsf : shiftedFrozenInterval (P.baseChange (E := L)) aL F₀ p₀ q₀ =
      (shiftedFrozenInterval P a F₀ p₀ q₀).map (MvPolynomial.map (algebraMap K L)) :=
    Matrix.ext fun i j => by
      simp only [shiftedFrozenInterval, P.intervalProd_baseChange, Matrix.map_apply]
      exact shiftFreeze_map_algebraMap a F₀ _
  exact (isStronglyConcentratedMat_iff_map (L := L) _).mpr (hsf ▸ hinf)

/-- Convenience bridge: `PreservesAllPaddedRanks` implies strong `4`-concentration of every
unpadded interval `[p, q)` of a width-2 ROABP over any field `K`. -/
theorem strong_four_concentration_of_preservesAllPaddedRanks {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p q) := by
  refine strong_four_concentration_interval_w2 P a F₀ hpq hq fun p' q' _ hpq' hq' => ?_
  by_cases heq : p' = q'
  · subst heq; rw [P.intervalProd_empty le_rfl]
    have h1 : ((1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)).map
        (MvPolynomial.eval a)).rank = 2 := by
      rw [rank_two_iff_det_ne_zero,
        show (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)).map (MvPolynomial.eval a) = 1
          from Matrix.ext fun i j => by simp [Matrix.one_apply], Matrix.det_one]
      exact one_ne_zero
    have h2 : genericRank (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)) = 2 :=
      (genericRank_two_iff_det_ne_zero _).mpr (by rw [Matrix.det_one]; exact one_ne_zero)
    rw [h1, h2]
  · have h := hpres (p' + 1) q' (by omega) (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at h; exact h

/-! ### §4. Sharp Width-2 Prefix & Suffix Strong `2`-Concentration -/
private theorem strong_two_concentration_prefix_w2_infinite {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenPrefix P a F₀ b) := by
  classical
  let prefMat : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
    Matrix.of fun _ j => shiftedFrozenPrefix P a F₀ b j
  suffices hmat : IsStronglyConcentratedMat 2 prefMat by
    intro m; change (fun j => matCoeff prefMat m 0 j) ∈ _
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun r _ _ hx => Submodule.smul_mem _ r hx) (hmat m)
    rintro _ ⟨τ, hτ, rfl⟩; exact Submodule.subset_span ⟨τ, hτ, rfl⟩
  have hpad_row : ∀ q ≤ n, ∀ j : Fin 2,
      P.paddedIntervalProd 0 q 0 j = ∑ i : Fin 2, C (P.leftVec i) * P.intervalProd 0 q i j := by
    intro q hq j
    cases q with
    | zero =>
      rw [P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.intervalProd_empty le_rfl]
      simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat, Matrix.one_apply]
    | succ q' =>
      rw [← P.paddedIntervalProd_mul (m := 0) le_rfl (Nat.succ_pos _),
        P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.paddedIntervalProd_eq_intervalProd hq]
      simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat, Matrix.mul_apply]
  by_cases hzero : genericRank (P.paddedIntervalProd 0 b) = 0
  · have hz := (genericRank_eq_zero_iff _).mp hzero
    rw [show prefMat = 0 from Matrix.ext fun _ j => by
      have hsum0 : ∑ i : Fin 2, C (P.leftVec i) * P.intervalProd 0 b i j = 0 := by
        rw [← hpad_row b hb j, hz]; rfl
      have h0 := congrArg (shiftFreeze a F₀) hsum0; rw [map_zero, map_sum] at h0
      simpa only [prefMat, Matrix.of_apply, shiftedFrozenPrefix, shiftedFrozenInterval, shiftFreeze,
        Matrix.map_apply, map_mul, aeval_C, algebraMap_eq, Matrix.zero_apply] using h0]
    exact isStronglyConcentratedMat_zero 2
  set R1 : Finset (Fin n) := Finset.univ.filter fun t =>
    t.val < b ∧ genericRank (P.intervalProd t.val (t.val + 1)) = 1
  have hinv_not_R1 : ∀ t : Fin n, t.val < b → t ∉ R1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht hnot => by
    have hne0 : genericRank (P.intervalProd t.val (t.val + 1)) ≠ 0 := fun hz => hzero (by
      have hfac : genericRank (P.paddedIntervalProd 0 b) ≤
          genericRank (P.paddedIntervalProd (t.val + 1) (t.val + 1)) := by
        by_cases ht' : t.val + 2 ≤ b
        · rw [← P.paddedIntervalProd_mul (m := t.val + 1) (Nat.zero_le _) ht',
            ← P.paddedIntervalProd_mul (m := t.val) (Nat.zero_le _) le_rfl]
          exact (genericRank_le_of_mul_left _ _).trans (genericRank_le_of_mul_right _ _)
        · rw [show b = t.val + 1 by omega,
            ← P.paddedIntervalProd_mul (m := t.val) (Nat.zero_le _) le_rfl]
          exact genericRank_le_of_mul_right _ _
      rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at hfac; omega)
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := rank_le_two _
    have hr2 : genericRank (P.intervalProd t.val (t.val + 1)) = 2 := by have := hnot ht; omega
    have hp := hpres (t.val + 1) (t.val + 1) le_rfl (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega), hr2] at hp
    have hd := (rank_two_iff_det_ne_zero _).mp hp
    change ((P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a)).det ≠ 0 at hd
    rw [eval_interval_singleton_eq] at hd
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  by_cases hR1 : R1.Nonempty
  · set tMax := R1.max' hR1
    obtain ⟨htMax_lt, htMax_r1⟩ := (Finset.mem_filter.mp (Finset.max'_mem R1 hR1)).right
    set MR := shiftedFrozenInterval P a F₀ tMax.val (tMax.val + 1)
    set UR := shiftedFrozenInterval P a F₀ (tMax.val + 1) b
    have hMR_ev : MR.map (MvPolynomial.eval 0) ≠ 0 := by
      rw [eval_zero_shiftedFrozenInterval]
      have hp := hpres (tMax.val + 1) (tMax.val + 1) le_rfl (by omega)
      rw [P.paddedIntervalProd_eq_intervalProd (by omega), htMax_r1] at hp
      exact ((rank_one_iff_two_by_two _).mp hp).left
    obtain ⟨iR, jR, hR0⟩ : ∃ iR jR : Fin 2, MvPolynomial.eval 0 (MR iR jR) ≠ 0 := by
      by_contra hall; push Not at hall; exact hMR_ev (Matrix.ext fun i j => hall i j)
    have hMR_fac := smul_eq_outer_of_det_zero MR (by
      change ((P.intervalProd tMax.val (tMax.val + 1)).map (shiftFreeze a F₀).toRingHom).det = 0
      rw [det_map_hom, ((genericRank_one_iff_two_by_two _).mp htMax_r1).right, map_zero]) iR jR
    set hR := MR iR jR
    set uRow : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
      Matrix.of fun _ j => C (P.leftVec j)
    set Mleft := shiftedFrozenInterval P a F₀ 0 tMax.val
    set pR : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) := Matrix.of fun i _ => MR i jR
    set qR : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) := Matrix.of fun _ j => MR iR j
    set μ₀ := (uRow * Mleft * pR) 0 0
    have hfac_l : hR • (uRow * Mleft * MR) = μ₀ • qR := by
      rw [← Matrix.mul_smul, hMR_fac]; refine Matrix.ext fun r j => ?_
      fin_cases r
      simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.of_apply, μ₀, pR, qR, Fin.sum_univ_two]; ring
    have houter : hR • prefMat = μ₀ • (qR * UR) := by
      have hp : prefMat = uRow * Mleft * MR * UR := by
        rw [show prefMat = uRow * shiftedFrozenInterval P a F₀ 0 b from Matrix.ext fun _ _ => rfl,
          ← shiftedFrozenInterval_mul P a F₀ (Nat.zero_le (tMax.val + 1)) htMax_lt,
          ← shiftedFrozenInterval_mul P a F₀ (Nat.zero_le tMax.val) (Nat.le_succ _)]
        simp only [Mleft, MR, UR, Matrix.mul_assoc]
      rw [hp, ← Matrix.smul_mul, hfac_l, Matrix.smul_mul]
    have hμ0_ev0 : MvPolynomial.eval 0 μ₀ ≠ 0 := fun hz => by
      have hpad_ne : genericRank (P.paddedIntervalProd 0 (tMax.val + 1)) ≠ 0 := fun h0 => hzero (by
        by_cases hlt' : tMax.val + 2 ≤ b
        · have := genericRank_le_of_mul_left (P.paddedIntervalProd 0 (tMax.val + 1))
            (P.paddedIntervalProd (tMax.val + 2) b)
          rw [P.paddedIntervalProd_mul (Nat.zero_le _) hlt'] at this; omega
        · exact (show b = tMax.val + 1 by omega) ▸ h0)
      have hev_ne : (P.paddedIntervalProd 0 (tMax.val + 1)).map (MvPolynomial.aeval a) ≠ 0 :=
        fun h => hpad_ne (by
          rw [← hpres 0 (tMax.val + 1) (Nat.zero_le _) (by omega), h]
          exact (rank_eq_zero_iff_eq_zero _).mpr rfl)
      apply hev_ne; refine Matrix.ext fun i j => ?_
      fin_cases i
      · change MvPolynomial.eval a (P.paddedIntervalProd 0 (tMax.val + 1) 0 j) = 0
        rw [hpad_row (tMax.val + 1) (by omega) j, map_sum]
        have h0 := congrArg (MvPolynomial.eval 0) (congrFun (congrFun hfac_l 0) j)
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hz, zero_mul] at h0
        have heq0 := (mul_eq_zero.mp h0).resolve_left hR0
        have hmul0 := shiftedFrozenInterval_mul P a F₀ (Nat.zero_le tMax.val) (Nat.le_succ _)
        rw [Matrix.mul_assoc, hmul0] at heq0
        simp only [Matrix.mul_apply, uRow, Matrix.of_apply, map_sum, map_mul, eval_C] at heq0 ⊢
        refine (Finset.sum_congr rfl fun k _ => congrArg (P.leftVec k * ·) ?_).trans heq0
        exact (congrFun (congrFun (eval_zero_shiftedFrozenInterval P a F₀ 0 (tMax.val + 1)) k)
          j).symm
      · rw [← P.paddedIntervalProd_mul (m := 0) le_rfl (Nat.succ_pos _),
          P.paddedIntervalProd_singleton ⟨0, by omega⟩]
        simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat, Matrix.mul_apply]
    rw [IsStronglyConcentratedMat, isStronglyConcentrated_iff_dual]; intro Λ hΛ m; by_contra hΛm
    have hΛ_ne : applyDualMat Λ prefMat ≠ 0 := fun h => hΛm (by rw [← coeff_applyDualMat, h]; rfl)
    have hdual : hR * applyDualMat Λ prefMat = μ₀ * applyDualMat Λ (qR * UR) := by
      rw [← applyDualMat_smul, houter, applyDualMat_smul]
    have hR_ne : hR ≠ 0 := fun h => hR0 (by rw [h, map_zero])
    have hqU_ne : applyDualMat Λ (qR * UR) ≠ 0 := fun h => by
      rw [h, mul_zero] at hdual; exact mul_ne_zero hR_ne hΛ_ne hdual
    set x₂ := P.order tMax
    let zL : Fin n → MvPolynomial (Fin n) K := fun i =>
      if i = x₂ then X i else if i ∉ F₀ ∧ tMax.val < (P.order.symm i).val then X i else 0
    have hMR_z : ∀ i j, MvPolynomial.aeval zL (MR i j) = MR i j := fun i j =>
      (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        have hv : v = x₂ := by_contra fun h => hdv (shiftedFrozenInterval_coeff_zero_outside
          P a F₀ tMax.val (tMax.val + 1) (Or.inr (by
            have : (P.order.symm v).val ≠ tMax.val := fun he =>
              h (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext he])
            omega)) i j d hd)
        simp [zL, hv]).trans (MvPolynomial.aeval_X_left_apply _)
    have hUR_z : ∀ i j, MvPolynomial.aeval zL (UR i j) = UR i j := fun i j =>
      (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        have hnF : v ∉ F₀ := fun hF =>
          hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ (tMax.val + 1) b (Or.inl hF) i j d
            hd)
        have hgt : tMax.val < (P.order.symm v).val := by_contra fun h =>
          hdv (shiftedFrozenInterval_coeff_zero_outside P a F₀ (tMax.val + 1) b
            (Or.inr (Or.inl (by omega))) i j d hd)
        have hne : v ≠ x₂ := fun h => by subst h; simp [x₂] at hgt
        dsimp only [zL]; rw [ite_eq_right hne, ite_eq_left ⟨hnF, hgt⟩]).trans
        (MvPolynomial.aeval_X_left_apply _)
    set μz := MvPolynomial.aeval zL μ₀
    have hμz_ne : μz ≠ 0 := fun hz => hμ0_ev0 (by
      have hcomp : ∀ f : MvPolynomial (Fin n) K,
          MvPolynomial.eval 0 (MvPolynomial.aeval zL f) = MvPolynomial.eval 0 f := fun f => by
        induction f using MvPolynomial.induction_on with
        | C r => simp
        | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
        | mul_X f₁ k h1 =>
          rw [map_mul, map_mul, map_mul, h1]; congr 1
          simp only [aeval_X, eval_X, zL]; split_ifs <;> simp
      rw [← hcomp μ₀]; exact (congrArg (MvPolynomial.eval 0) hz).trans (map_zero _))
    have hdual_z : hR * MvPolynomial.aeval zL (applyDualMat Λ prefMat) =
        μz * applyDualMat Λ (qR * UR) := by
      have h := congrArg (MvPolynomial.aeval zL) hdual; rw [map_mul, map_mul, hMR_z iR jR] at h
      have ho : MvPolynomial.aeval zL (applyDualMat Λ (qR * UR)) = applyDualMat Λ (qR * UR) := by
        rw [aeval_applyDualMat]; congr 1; refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, qR, Matrix.of_apply,
          hMR_z, hUR_z]
      rwa [ho] at h
    obtain ⟨b₂, hb2_hR, hb2_μ, hb2_out⟩ := exists_eval_one_var_three_ne_zero x₂ hR_ne hμz_ne hqU_ne
    let upd₂ := Function.update (X : Fin n → MvPolynomial (Fin n) K) x₂ (C b₂)
    let pt : Fin n → K := Function.update 0 x₂ b₂
    have hMR_c : ∀ i j, MvPolynomial.aeval upd₂ (MR i j) = C (MvPolynomial.eval pt (MR i j)) :=
      fun i j => aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => by
        have hv : v = x₂ := by_contra fun h => hdv (shiftedFrozenInterval_coeff_zero_outside
          P a F₀ tMax.val (tMax.val + 1) (Or.inr (by
            have : (P.order.symm v).val ≠ tMax.val := fun he =>
              h (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext he])
            omega)) i j d hd)
        simp [upd₂, pt, hv]
    have hμz_c : MvPolynomial.aeval upd₂ μz = C (MvPolynomial.eval pt μz) :=
      aeval_eq_C_eval pt fun v ⟨d, hd, hdv⟩ => by
        have hsupp : μz ∈ MvPolynomial.supported K ({x₂} : Set (Fin n)) := by
          have hsub : ∀ p q i j, q ≤ tMax.val + 1 →
              shiftedFrozenInterval P a F₀ p q i j ∈ MvPolynomial.supported K
                {w : Fin n | (P.order.symm w).val < tMax.val + 1} := fun p q i j hq' => by
            rw [MvPolynomial.mem_supported]; intro w hw
            obtain ⟨e, he, hew⟩ :=
              (MvPolynomial.mem_vars_iff_mem_support w).mp (Finset.mem_coe.mp hw)
            exact by_contra fun hc => Finsupp.mem_support_iff.mp hew
              (shiftedFrozenInterval_coeff_zero_outside P a F₀ p q (Or.inr (Or.inr (by
                  have hge : tMax.val + 1 ≤ (P.order.symm w).val := by exact not_lt.mp hc
                  omega))) i j e (mem_support_iff.mp he))
          refine MvPolynomial.aeval_mem_of_mem_supported
            (s := {w : Fin n | (P.order.symm w).val < tMax.val + 1}) ?_ _ fun w hw => ?_
          · simp only [μ₀, Matrix.mul_apply, uRow, pR, Matrix.of_apply]
            exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem
              ((MvPolynomial.supported K _).algebraMap_mem _) (hsub _ _ _ _ (by omega)))
              (hsub _ _ _ _ le_rfl)
          · dsimp only [zL]
            by_cases hw2 : w = x₂
            · rw [ite_eq_left hw2]; exact Algebra.subset_adjoin ⟨w, hw2, rfl⟩
            · rw [ite_eq_right hw2, ite_eq_right (by
                have hw' : (P.order.symm w).val < tMax.val + 1 := hw
                rintro ⟨_, hgt⟩; omega)]; exact zero_mem _
        have hv : v = x₂ := MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
          ((MvPolynomial.mem_vars_iff_mem_support v).mpr
            ⟨d, mem_support_iff.mpr hd, Finsupp.mem_support_iff.mpr hdv⟩))
        simp [upd₂, pt, hv]
    have hUR_u : ∀ i j, MvPolynomial.aeval upd₂ (UR i j) = UR i j := fun i j =>
      (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
        refine Function.update_of_ne (fun h : v = x₂ => hdv (by
          subst h
          exact shiftedFrozenInterval_coeff_zero_outside P a F₀ (tMax.val + 1) b
            (Or.inr (Or.inl (by simp [x₂]))) i j d hd)) _ _).trans
        (MvPolynomial.aeval_X_left_apply _)
    set qV : Fin 2 → K := fun j => MvPolynomial.eval pt (MR iR j)
    have hout_u : MvPolynomial.aeval upd₂ (applyDualMat Λ (qR * UR)) =
        applyDualMat Λ ((Matrix.of fun (_ : Fin 1) j => C (qV j)) * UR) := by
      rw [aeval_applyDualMat]; congr 1; refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, qR, Matrix.of_apply,
        hMR_c, hUR_u, qV]
    have hrow_c := invertible_w2_row_conc P a F₀ (fun t ht1 ht2 => hinv_not_R1 t ht2 fun hm =>
        not_le.mpr (show tMax < t from ht1) (Finset.le_max' R1 t hm)) qV
    obtain ⟨τR, hτR_card, hτR_ne⟩ : ∃ τR : Fin n →₀ ℕ, τR.support.card ≤ 1 ∧
        (applyDualMat Λ ((Matrix.of fun (_ : Fin 1) j => C (qV j)) * UR)).coeff τR ≠ 0 := by
      by_contra hall; push Not at hall; apply (hout_u ▸ hb2_out); ext d
      rw [show (0 : MvPolynomial (Fin n) K).coeff d = 0 from rfl, coeff_applyDualMat]
      exact (isStronglyConcentrated_iff_dual.mp hrow_c) Λ
        (fun τ hτ => by simpa only [coeff_applyDualMat] using hall τ hτ) d
    have hμv_ne : MvPolynomial.eval pt μz ≠ 0 := fun h => hb2_μ (by rw [hμz_c, h, map_zero])
    let kill := MvPolynomial.aeval (R := K) fun i : Fin n =>
      if i ∈ τR.support then (X i : MvPolynomial (Fin n) K) else 0
    have hdual_u := congrArg (MvPolynomial.aeval upd₂) hdual_z
    rw [map_mul, map_mul, hMR_c iR jR, hμz_c, hout_u] at hdual_u
    have hk_ne : kill (MvPolynomial.aeval upd₂ (MvPolynomial.aeval zL (applyDualMat Λ prefMat))) ≠
        0 := fun hz => by
      have h := congrArg kill hdual_u; rw [map_mul, map_mul, hz, mul_zero] at h
      have hC_ne : kill (C (MvPolynomial.eval pt μz)) ≠ 0 := by simp [kill, hμv_ne]
      have hk0 := (mul_eq_zero.mp h.symm).resolve_left hC_ne
      have hc := coeff_kill_outside τR.support
        (applyDualMat Λ ((Matrix.of fun (_ : Fin 1) j => C (qV j)) * UR)) (Subset.refl _)
      rw [show MvPolynomial.aeval (fun i => if i ∈ τR.support then X i else 0) _ = 0 from hk0] at hc
      exact hτR_ne hc.symm
    let σ : Fin n → MvPolynomial (Fin n) K := fun i =>
      kill (MvPolynomial.aeval upd₂ (zL i))
    have hcomp : kill (MvPolynomial.aeval upd₂ (MvPolynomial.aeval zL (applyDualMat Λ prefMat))) =
        MvPolynomial.aeval σ (applyDualMat Λ prefMat) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
      exact congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K =>
        f (applyDualMat Λ prefMat)) (by ext v; simp [σ])
    rw [hcomp] at hk_ne
    obtain ⟨τ, hτ_sub, hτ_ne⟩ := exists_support_subset_of_aeval_ne_zero
      (S := insert x₂ τR.support) (fun i hi => by
        have h1 : i ≠ x₂ := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        have h2 : i ∉ τR.support := fun h => hi (Finset.mem_insert_of_mem h)
        simp only [σ, zL, ite_eq_right h1]
        split_ifs
        · simp [upd₂, h1, kill, Finsupp.notMem_support_iff.mp h2]
        · simp) hk_ne
    rw [coeff_applyDualMat] at hτ_ne
    exact hτ_ne (hΛ τ ((Finset.card_le_card hτ_sub).trans
      ((Finset.card_insert_le x₂ τR.support).trans (by omega))))
  · rw [Finset.not_nonempty_iff_eq_empty] at hR1
    rw [show prefMat = (Matrix.of fun (_ : Fin 1) j => C (P.leftVec j)) *
      shiftedFrozenInterval P a F₀ 0 b from Matrix.ext fun _ _ => rfl]
    exact (invertible_w2_row_conc P a F₀
      (fun t _ ht => hinv_not_R1 t ht (hR1 ▸ Finset.notMem_empty t)) P.leftVec).mono (by decide)

/-- **Sharp width-2 prefix row-vector strong `2`-concentration (all fields `K`):** If `a`
preserves all padded interval generic ranks of a width-2 ROABP `P`, then for every frozen `F₀`
and `b ≤ n`, `shiftedFrozenPrefix P a F₀ b` is strongly `2`-concentrated over `K`. -/
theorem strong_two_concentration_prefix_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenPrefix P a F₀ b) := by
  let L := FractionRing K[X]; let aL : Fin n → L := fun i => algebraMap K L (a i)
  have hpresL : PreservesAllPaddedRanks (P.baseChange (E := L)) aL := fun p q hpq hq => by
    rw [P.paddedIntervalProd_baseChange, genericRank_map_w2]
    have hev : ((P.paddedIntervalProd p q).map (MvPolynomial.map (algebraMap K L))).map
        (MvPolynomial.aeval aL) =
        ((P.paddedIntervalProd p q).map (MvPolynomial.aeval a)).map (algebraMap K L) :=
      Matrix.ext fun i j => by
        simp only [Matrix.map_apply, aL]
        change MvPolynomial.eval aL (MvPolynomial.map (algebraMap K L) _) =
          algebraMap K L (MvPolynomial.eval a _)
        exact eval_map_algebraMap a _
    rw [hev, rank_map_w2_of_injective]; exact hpres p q hpq hq
  have : Infinite L := infinite_fracPoly K
  have hinf := strong_two_concentration_prefix_w2_infinite (P.baseChange (E := L)) aL F₀ hb hpresL
  have hvec : shiftedFrozenPrefix (P.baseChange (E := L)) aL F₀ b =
      fun j => MvPolynomial.map (algebraMap K L) (shiftedFrozenPrefix P a F₀ b j) :=
    funext fun j => by
    simp only [shiftedFrozenPrefix, map_sum, map_mul, map_C, shiftedFrozenInterval,
      P.intervalProd_baseChange, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (shiftFreeze_map_algebraMap a F₀ _)
  exact isStronglyConcentratedVec_of_map (L := L) (hvec ▸ hinf)

/-- **Sharp width-2 suffix column-vector strong `2`-concentration (all fields `K`):** By
reversed-order transposition, if `a` preserves all padded interval generic ranks of a width-2
ROABP `P`, then for every frozen `F₀` and `a₀ ≤ n`, `shiftedFrozenSuffix P a F₀ a₀` is strongly
`2`-concentrated over `K`. -/
theorem strong_two_concentration_suffix_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {a₀ : ℕ} (ha₀ : a₀ ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenSuffix P a F₀ a₀) := by
  have hpres_tr : PreservesAllPaddedRanks P.transpose a := fun p q hpq hq => by
    have hsub := P.paddedIntervalProd_transpose (p := n + 1 - q) (q := n + 1 - p)
      (by omega) (by omega)
    rw [show n + 1 - (n + 1 - p) = p by omega, show n + 1 - (n + 1 - q) = q by omega] at hsub
    rw [hsub]
    have h1 : ((P.paddedIntervalProd (n + 1 - q) (n + 1 - p)).transpose.map
        (MvPolynomial.aeval a)).rank =
        ((P.paddedIntervalProd (n + 1 - q) (n + 1 - p)).map (MvPolynomial.aeval a)).rank :=
      Matrix.rank_transpose _
    have h2 : genericRank (P.paddedIntervalProd (n + 1 - q) (n + 1 - p)).transpose =
        genericRank (P.paddedIntervalProd (n + 1 - q) (n + 1 - p)) := Matrix.rank_transpose _
    rw [h1, h2]; exact hpres (n + 1 - q) (n + 1 - p) (by omega) (by omega)
  have hpref :=
    strong_two_concentration_prefix_w2 P.transpose a F₀ (b := n - a₀) (by omega) hpres_tr
  have heq : shiftedFrozenSuffix P a F₀ a₀ = shiftedFrozenPrefix P.transpose a F₀ (n - a₀) :=
    funext fun i => by
      simp only [shiftedFrozenSuffix, shiftedFrozenPrefix, shiftedFrozenInterval]
      have htr := P.intervalProd_transpose ha₀ le_rfl; rw [Nat.sub_self] at htr; rw [htr]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [UnknownOrderROABP.transpose, Matrix.map_apply, Matrix.transpose_apply, mul_comm]
  rwa [heq]

end Cslib.Circuits.Arithmetic.SumROABPPit
