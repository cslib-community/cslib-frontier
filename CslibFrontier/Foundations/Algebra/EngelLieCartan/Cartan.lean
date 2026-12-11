/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Engel
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Lie
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cartan's Solvability Criteria, Semisimple Decomposition, and Killing-Form Witnesses

This module proves É. Cartan's trace and Killing-form solvability criteria in characteristic zero,
J. Dieudonné's perfection and finite simple-ideal direct-sum decomposition for finite-dimensional
semisimple Lie algebras over arbitrary fields, and explicit witnesses on `sl_2(K)`, the
3-dimensional Heisenberg algebra `strictUpperTri K 3`, and modular `sl_3(F₃)`.

## Main results

* `Cslib.Algebra.LieAndSl2.cartan_matrix_solvable_iff_trace_eq_zero`: two-sided trace solvability
  criterion for matrix Lie subalgebras over any characteristic-zero field.
* `Cslib.Algebra.LieAndSl2.cartan_isSolvable_iff_killingForm_eq_zero`: two-sided Killing-form
  solvability criterion (supplying the converse to Mathlib's
  `LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`).
* `Cslib.Algebra.LieAndSl2.semisimple_derivedSeries_one_eq_top_and_decomp`: `[L, L] = L` and
  explicit finite internal direct-sum decomposition into simple ideals for finite-dimensional
  semisimple Lie algebras over any field.
* `Cslib.Algebra.LieAndSl2.sl2BasisE`, `Cslib.Algebra.LieAndSl2.sl2BasisF`,
  `Cslib.Algebra.LieAndSl2.sl2BasisH`: standard Chevalley basis of `sl_2(K)`.
* `Cslib.Algebra.LieAndSl2.cartan_sl2_heisenberg_and_sl3_charThree_witnesses`: concrete witnesses
  for `sl_2(K)` (`det κ = -128`, Killing, simple), `strictUpperTri K 3` (`κ = 0`, step-2
  nilpotent), and modular `sl_3(F₃)` (`finrank = 8`, `[L, L] = L`, non-solvable, `κ = 0`).

## Implementation notes

* The forward direction of `cartan_matrix_solvable_iff_trace_eq_zero` base-changes `L` to
  `AlgebraicClosure K`, applies `lie_solvable_triangularization`, and uses that the product of an
  upper-triangular matrix and a strictly upper-triangular matrix has zero trace.
* The converse invokes Mathlib's `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero` and
  applies `engel_matrix_triangularization` on `[[L, L], [L, L]]`.
* `sl2_brackets` and `sl2_decomp` are exposed for reuse in the `Sl2Rep` modules.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### Base-change and derived-series helpers for Cartan's criteria -/

private lemma lieBracket_mapRingHom {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (φ : K →+* K') (X Y : Matrix (Fin n) (Fin n) K) :
    ⁅X, Y⁆.map φ = ⁅X.map φ, Y.map φ⁆ := by
  ext i j
  change ((X * Y - Y * X).map φ) i j = (X.map φ * Y.map φ - Y.map φ * X.map φ) i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]

private lemma derivedSeries_succ_map_incl {K : Type*} {M : Type*} [Field K] [LieRing M]
    [LieAlgebra K M] (L : LieSubalgebra K M) (k : ℕ) :
    (LieAlgebra.derivedSeries K L (k + 1)).toSubmodule.map L.incl.toLinearMap =
      Submodule.span K {Z | ∃ A ∈ (LieAlgebra.derivedSeries K L k).toSubmodule.map
        L.incl.toLinearMap,
        ∃ B ∈ (LieAlgebra.derivedSeries K L k).toSubmodule.map L.incl.toLinearMap,
        Z = ⁅A, B⁆} := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lieIdeal_oper_eq_linear_span,
    Submodule.map_span]
  congr 1
  ext Z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a.val.val, ⟨a.val, a.property, rfl⟩, b.val.val, ⟨b.val, b.property, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨⁅a, b⁆, ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩, rfl⟩

private lemma isSolvable_of_derivedSeries_map_incl {K : Type*} {M : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] (L : LieSubalgebra K M)
    (hsolv : LieAlgebra.IsSolvable ((LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl)) :
    LieAlgebra.IsSolvable L := by
  let e : LieAlgebra.derivedSeries K L 1 →ₗ⁅K⁆
      ((LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl) :=
    { toFun := fun z => ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  obtain ⟨k, hk⟩ := hsolv.solvable K
  have hL1 : LieAlgebra.derivedSeries K (LieAlgebra.derivedSeries K L 1) k = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    have hmem := LieIdeal.derivedSeries_map_le (f := e) k (LieIdeal.mem_map hz)
    rw [hk, LieSubmodule.mem_bot] at hmem
    have hval : (e z).val = 0 := congrArg Subtype.val hmem
    exact Subtype.ext (Subtype.ext hval)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hL1
  refine (LieAlgebra.isSolvable_iff K L).mpr ⟨1 + k, ?_⟩
  rwa [LieAlgebra.derivedSeries_def, add_comm 1 k, LieAlgebra.derivedSeriesOfIdeal_add]

private lemma trace_mul_eq_zero_of_isSolvable {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) (hsolv : LieAlgebra.IsSolvable L)
    (X : L) {Y : L} (hY : Y ∈ LieAlgebra.derivedSeries K L 1) :
    (X.val * Y.val).trace = 0 := by
  -- Base-change `L` to `AlgebraicClosure K` via entrywise `algebraMap`.
  set Kbar := AlgebraicClosure K
  let ι : K →+* Kbar := algebraMap K Kbar
  let liftM : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) Kbar := fun A => A.map ι
  have hlift0 : liftM 0 = 0 := by
    ext i j
    simp [liftM]
  have hlift_add : ∀ A B, liftM (A + B) = liftM A + liftM B := fun A B => by
    ext i j
    simp [liftM]
  have hlift_smul : ∀ (c : K) A, liftM (c • A) = ι c • liftM A := fun c A => by
    ext i j
    simp [liftM]
  let Sbar : Submodule Kbar (Matrix (Fin n) (Fin n) Kbar) :=
    Submodule.span Kbar (liftM '' (L.toSubmodule : Set _))
  have hbr_span : ∀ (S T : Submodule K (Matrix (Fin n) (Fin n) K)),
      Submodule.span Kbar
        {Z | ∃ A ∈ Submodule.span Kbar (liftM '' S),
             ∃ B ∈ Submodule.span Kbar (liftM '' T), Z = ⁅A, B⁆} =
      Submodule.span Kbar (liftM ''
        (Submodule.span K {Z | ∃ A ∈ S, ∃ B ∈ T, Z = ⁅A, B⁆} : Set _)) := by
    intro S T
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      refine lie_mem_of_mem_span ?_ hA hB
      rintro _ ⟨A₀, hA₀, rfl⟩ _ ⟨B₀, hB₀, rfl⟩
      rw [← lieBracket_mapRingHom ι A₀ B₀]
      exact Submodule.subset_span ⟨⁅A₀, B₀⁆,
        Submodule.subset_span ⟨A₀, hA₀, B₀, hB₀, rfl⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨Z, hZ, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨A, hA, B, hB, rfl⟩
        change ⁅A, B⁆.map ι ∈ _
        rw [lieBracket_mapRingHom]
        exact Submodule.subset_span ⟨liftM A, Submodule.subset_span ⟨A, hA, rfl⟩,
          liftM B, Submodule.subset_span ⟨B, hB, rfl⟩, rfl⟩
      · rw [hlift0]
        exact zero_mem _
      · intro Z₁ Z₂ _ _ h₁ h₂
        rw [hlift_add]
        exact add_mem h₁ h₂
      · intro c Z₁ _ h₁
        rw [hlift_smul]
        exact Submodule.smul_mem _ (ι c) h₁
  let Lbar : LieSubalgebra Kbar (Matrix (Fin n) (Fin n) Kbar) :=
    { toSubmodule := Sbar
      lie_mem' := fun {A B} hA hB => by
        have hmem : ⁅A, B⁆ ∈ Submodule.span Kbar
            {Z | ∃ A ∈ Sbar, ∃ B ∈ Sbar, Z = ⁅A, B⁆} :=
          Submodule.subset_span ⟨A, hA, B, hB, rfl⟩
        dsimp only [Sbar] at hmem
        rw [hbr_span L.toSubmodule L.toSubmodule] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨Z, hZ, rfl⟩
        refine ⟨Z, ?_, rfl⟩
        have hle : Submodule.span K {Z | ∃ A ∈ L.toSubmodule, ∃ B ∈ L.toSubmodule, Z = ⁅A, B⁆} ≤
            L.toSubmodule := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨A₀, hA₀, B₀, hB₀, rfl⟩
          exact L.lie_mem hA₀ hB₀
        exact hle hZ }
  -- Track derived series under base change and deduce solvability of `Lbar`.
  have hder_bar : ∀ k : ℕ,
      (LieAlgebra.derivedSeries Kbar Lbar k).toSubmodule.map Lbar.incl.toLinearMap =
        Submodule.span Kbar
          (liftM '' (((LieAlgebra.derivedSeries K L k).toSubmodule.map
            L.incl.toLinearMap : Submodule K _) : Set _)) := by
    intro k
    induction k with
    | zero =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero,
        LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero,
        LieSubmodule.top_toSubmodule, LieSubmodule.top_toSubmodule, Submodule.map_top,
        Submodule.map_top]
      have hrL : LinearMap.range L.incl.toLinearMap = L.toSubmodule := Submodule.range_subtype _
      have hrLb : LinearMap.range Lbar.incl.toLinearMap = Sbar := Submodule.range_subtype _
      rw [hrL, hrLb]
    | succ k ih =>
      rw [derivedSeries_succ_map_incl Lbar k, derivedSeries_succ_map_incl L k, ih, hbr_span]
  have hbar_solv : LieAlgebra.IsSolvable Lbar := by
    obtain ⟨k, hk⟩ := hsolv.solvable K
    refine (LieAlgebra.isSolvable_iff Kbar Lbar).mpr ⟨k, ?_⟩
    have hmap : (LieAlgebra.derivedSeries Kbar Lbar k).toSubmodule.map
        Lbar.incl.toLinearMap = ⊥ := by
      rw [hder_bar k, hk, LieSubmodule.bot_toSubmodule, Submodule.map_bot, eq_bot_iff]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨Z, hZ, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hZ
      subst hZ
      rw [hlift0]
      exact zero_mem _
    rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    have hm : z.val ∈ (⊥ : Submodule Kbar (Matrix (Fin n) (Fin n) Kbar)) :=
      hmap ▸ ⟨z, hz, rfl⟩
    exact Subtype.ext ((Submodule.mem_bot Kbar).mp hm)
  -- Apply Lie's theorem to `Lbar` and compute the trace in the triangularizing basis.
  have : LieAlgebra.IsSolvable Lbar := hbar_solv
  obtain ⟨_, ⟨P, hP⟩, _, _⟩ := lie_solvable_triangularization Lbar
  have hX_ut : conjLieEquiv P (liftM X.val) ∈ upperTriSubmodule Kbar n := by
    intro i j hij
    rw [conjLieEquiv_apply]
    exact hP (liftM X.val) (Submodule.subset_span ⟨X.val, X.property, rfl⟩) i j hij
  have hY_sut : conjLieEquiv P (liftM Y.val) ∈ strictUpperTri Kbar n := by
    have hY_mem : liftM Y.val ∈
        (LieAlgebra.derivedSeries Kbar Lbar 1).toSubmodule.map Lbar.incl.toLinearMap := by
      rw [hder_bar 1]
      exact Submodule.subset_span ⟨Y.val, ⟨Y, hY, rfl⟩, rfl⟩
    rcases hY_mem with ⟨Ybar, hYbar, hYeq⟩
    rw [← hYeq]
    exact conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one hP hYbar
  have htr0 : (liftM X.val * liftM Y.val).trace = 0 := by
    have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
    have hconj_mul : conjLieEquiv P (liftM X.val) * conjLieEquiv P (liftM Y.val) =
        (P⁻¹).val * (liftM X.val * liftM Y.val) * P.val := by
      rw [conjLieEquiv_apply, conjLieEquiv_apply]
      calc (P⁻¹).val * liftM X.val * P.val * ((P⁻¹).val * liftM Y.val * P.val)
          = (P⁻¹).val * liftM X.val * (P.val * (P⁻¹).val) * liftM Y.val * P.val := by
            simp only [Matrix.mul_assoc]
        _ = (P⁻¹).val * (liftM X.val * liftM Y.val) * P.val := by
            rw [hPP, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have htr_conj : ((P⁻¹).val * (liftM X.val * liftM Y.val) * P.val).trace =
        (liftM X.val * liftM Y.val).trace := by
      rw [Matrix.trace_mul_cycle, hPP, Matrix.one_mul]
    rw [← htr_conj, ← hconj_mul, Matrix.trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m < i
    · rw [hX_ut i m hm, zero_mul]
    · rw [hY_sut m i (not_lt.mp hm), mul_zero]
  have hmap_tr : ι ((X.val * Y.val).trace) = (liftM X.val * liftM Y.val).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul, liftM,
      Matrix.map_apply]
  rw [htr0] at hmap_tr
  exact ι.injective (hmap_tr.trans (map_zero ι).symm)

private lemma trace_toLinAlgEquiv' {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    LinearMap.trace K (Fin n → K) (Matrix.toLinAlgEquiv' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
  congr 1
  ext i j
  simp

private lemma isSolvable_of_trace_mul_eq_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (htr : ∀ X : L, ∀ Y ∈ LieAlgebra.derivedSeries K L 1, (X.val * Y.val).trace = 0) :
    LieAlgebra.IsSolvable L := by
  let DM : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    (LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl
  have htf0 : LieModule.traceForm K DM (MatVec K n) = 0 := by
    ext x y
    change LinearMap.trace K (Fin n → K)
      ((Matrix.toLinAlgEquiv' x.val).comp (Matrix.toLinAlgEquiv' y.val)) = 0
    have hcomp : (Matrix.toLinAlgEquiv' x.val).comp (Matrix.toLinAlgEquiv' y.val) =
        Matrix.toLinAlgEquiv' (x.val * y.val) := by
      rw [map_mul]
      rfl
    rw [hcomp, trace_toLinAlgEquiv']
    rcases x.property with ⟨x', _, hx'⟩
    rcases y.property with ⟨y', hy', hy'eq⟩
    rw [← hx', ← hy'eq]
    exact htr x' y' hy'
  have : IsNoetherian K (MatVec K n) := inferInstanceAs (IsNoetherian K (Fin n → K))
  have : Module.Free K (MatVec K n) := inferInstanceAs (Module.Free K (Fin n → K))
  have hnilDD : LieModule.IsNilpotent (LieAlgebra.derivedSeries K DM 1) (MatVec K n) :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf0
  let DDM : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    (LieAlgebra.derivedSeries K DM 1).toLieSubalgebra.map DM.incl
  have hDDM_nil : ∀ Z ∈ DDM, IsNilpotent Z := by
    rintro Z ⟨z, hz, rfl⟩
    have hnil_end : IsNilpotent (LieModule.toEnd K
        (LieAlgebra.derivedSeries K DM 1) (MatVec K n) ⟨z, hz⟩) :=
      LieModule.isNilpotent_toEnd_of_isNilpotent K
        (LieAlgebra.derivedSeries K DM 1) (MatVec K n) ⟨z, hz⟩
    obtain ⟨m, hm⟩ := hnil_end
    refine ⟨m, ?_⟩
    have hm' : (Matrix.toLinAlgEquiv' z.val) ^ m = 0 := hm
    rw [← map_pow] at hm'
    exact (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective (hm'.trans (map_zero _).symm)
  have hDDM_lcs := (engel_matrix_triangularization DDM hDDM_nil).right.right.right
  have hDDM_der : LieAlgebra.derivedSeries K DDM (n - 1) = ⊥ :=
    le_bot_iff.mp ((LieModule.derivedSeries_le_lowerCentralSeries K DDM (n - 1)).trans
      (le_of_eq hDDM_lcs))
  have hDDM_solv : LieAlgebra.IsSolvable DDM :=
    (LieAlgebra.isSolvable_iff K DDM).mpr ⟨n - 1, hDDM_der⟩
  exact isSolvable_of_derivedSeries_map_incl L (isSolvable_of_derivedSeries_map_incl DM hDDM_solv)

/-! ### Cartan's criteria and semisimple decomposition -/

/-- **Cartan's trace criterion for solvability (1894, `iff`):** a matrix Lie subalgebra `L` over a
characteristic-zero field `K` is solvable iff `Tr(X * Y) = 0` for all `X ∈ L` and `Y ∈ [L, L]`. -/
theorem cartan_matrix_solvable_iff_trace_eq_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieAlgebra.IsSolvable L ↔
      ∀ X : L, ∀ Y ∈ LieAlgebra.derivedSeries K L 1, (X.val * Y.val).trace = 0 :=
  ⟨fun hsolv X _ hY => trace_mul_eq_zero_of_isSolvable L hsolv X hY,
    isSolvable_of_trace_mul_eq_zero L⟩

/-- **Cartan's Killing-form criterion for solvability (1894, `iff`):** a finite-dimensional Lie
algebra over a characteristic-zero field `K` is solvable iff its Killing form vanishes on
`L × [L, L]` (supplying the converse to Mathlib's
`LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`). -/
theorem cartan_isSolvable_iff_killingForm_eq_zero {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieAlgebra.IsSolvable L ↔
      ∀ x : L, ∀ y ∈ LieAlgebra.derivedSeries K L 1, killingForm K L x y = 0 := by
  constructor
  · intro hsolv x y hy
    let d := Module.finrank K L
    let b : Module.Basis (Fin d) K L := Module.finBasis K L
    let toMat : Module.End K L ≃ₐ[K] Matrix (Fin d) (Fin d) K := LinearMap.toMatrixAlgEquiv b
    let adMat : L →ₗ⁅K⁆ Matrix (Fin d) (Fin d) K :=
      { toFun := fun a => toMat (LieAlgebra.ad K L a)
        map_add' := fun a c => by rw [map_add, map_add]
        map_smul' := fun c a => by
          rw [map_smul, map_smul]
          rfl
        map_lie' := fun {a c} => by
          rw [LieHom.map_lie]
          change toMat ((LieAlgebra.ad K L a) * (LieAlgebra.ad K L c) -
            (LieAlgebra.ad K L c) * (LieAlgebra.ad K L a)) = _
          rw [map_sub, map_mul, map_mul]
          rfl }
    let M : LieSubalgebra K (Matrix (Fin d) (Fin d) K) := adMat.range
    let adSurj : L →ₗ⁅K⁆ M := adMat.rangeRestrict
    have hsurj : Function.Surjective adSurj := fun ⟨_, ⟨a, rfl⟩⟩ => ⟨a, rfl⟩
    have : LieAlgebra.IsSolvable M := Function.Surjective.lieAlgebra_isSolvable (f := adSurj) hsurj
    have htr0 := (cartan_matrix_solvable_iff_trace_eq_zero M).mp this
      (adSurj x) (adSurj y) (LieIdeal.derivedSeries_map_le (f := adSurj) 1 (LieIdeal.mem_map hy))
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K b]
    have heq : LinearMap.toMatrix b b ((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y)) =
        adMat x * adMat y := by
      change toMat ((LieAlgebra.ad K L x) * (LieAlgebra.ad K L y)) =
        toMat (LieAlgebra.ad K L x) * toMat (LieAlgebra.ad K L y)
      exact map_mul toMat (LieAlgebra.ad K L x) (LieAlgebra.ad K L y)
    rw [heq]
    exact htr0
  · exact LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K) (L := L)

private lemma semisimple_derivedSeries_one_eq_top {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)]
  refine sSup_le fun I hI => ?_
  have hne : ⁅I, I⁆ ≠ ⊥ := by
    intro hbot
    have hab : IsLieAbelian I := ⟨fun x y => by
      have hm : ⁅(x : L), (y : L)⁆ ∈ (⊥ : LieIdeal K L) :=
        hbot ▸ LieSubmodule.lie_mem_lie x.property y.property
      rw [LieSubmodule.mem_bot] at hm
      exact Subtype.ext hm⟩
    exact LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI hab
  have hle : ⁅I, I⁆ ≤ I := le_trans (LieSubmodule.lie_le_inf I I) inf_le_right
  have heq : ⁅I, I⁆ = I := (hI.le_iff.mp hle).resolve_left hne
  rw [← heq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.val) (LieSubmodule.mem_top b.val)

private lemma semisimple_ideal_atom_decomp {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    ∀ (d : ℕ) (M : LieIdeal K L), Module.finrank K M = d →
      ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
        (∀ i : Fin r, IsAtom (S i)) ∧
        (⨆ i : Fin r, S i) = M ∧
        ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M hd
    classical
    by_cases hMbot : M = ⊥
    · subst hMbot
      exact ⟨0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩
    · -- Pick a minimal-dimension nonzero ideal `I ≤ M`; it is necessarily an atom.
      let Sset : Set ℕ :=
        {m : ℕ | ∃ I : LieIdeal K L, I ≤ M ∧ I ≠ ⊥ ∧ Module.finrank K I = m}
      have hSset_ne : Sset.Nonempty := ⟨d, M, le_rfl, hMbot, hd⟩
      let m₀ := Nat.find hSset_ne
      obtain ⟨I, hIM, hIne, hIdim⟩ := Nat.find_spec hSset_ne
      have hIatom : IsAtom I := by
        refine ⟨hIne, fun J hJlt => ?_⟩
        by_contra hJne
        have hge : m₀ ≤ Module.finrank K J :=
          Nat.find_min' hSset_ne ⟨J, hJlt.le.trans hIM, hJne, rfl⟩
        have hJsub_lt : J.toSubmodule < I.toSubmodule :=
          lt_of_le_of_ne (fun x hx => hJlt.le hx) fun heq =>
            hJlt.ne (by
              ext x
              exact SetLike.ext_iff.mp heq x)
        have hlt : Module.finrank K J.toSubmodule < Module.finrank K I.toSubmodule :=
          Submodule.finrank_lt_finrank_of_lt hJsub_lt
        change Module.finrank K J < Module.finrank K I at hlt
        omega
      -- Split `M = I ⊕ M'` via the complemented ideal lattice of a semisimple Lie algebra.
      let M' : LieIdeal K L := M ⊓ Iᶜ
      have hsup : I ⊔ M' = M := by
        dsimp only [M']
        rw [sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_eq_right.mpr hIM]
      have hdisjIM' : Disjoint I M' := disjoint_compl_right.mono_right inf_le_right
      have hIpos : 0 < Module.finrank K I := by
        by_contra h0
        have hf0 : Module.finrank K I.toSubmodule = 0 := by
          change Module.finrank K I = 0
          omega
        have hsub : I.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hf0
        exact hIne (by
          ext x
          rw [LieSubmodule.mem_bot, ← LieSubmodule.mem_toSubmodule, hsub, Submodule.mem_bot])
      have hM'_lt : Module.finrank K M' < d := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq I.toSubmodule M'.toSubmodule
        have hsup_sub : I.toSubmodule ⊔ M'.toSubmodule = M.toSubmodule := by
          rw [← LieSubmodule.sup_toSubmodule, hsup]
        have hinf_sub : I.toSubmodule ⊓ M'.toSubmodule = ⊥ := by
          change (I ⊓ M').toSubmodule = ⊥
          rw [hdisjIM'.eq_bot, LieSubmodule.bot_toSubmodule]
        rw [hsup_sub, hinf_sub, finrank_bot, add_zero] at hadd
        have hadd' : Module.finrank K M = Module.finrank K I + Module.finrank K M' := hadd
        omega
      obtain ⟨r', S', hS'_atom, hS'_sup, hS'_disj⟩ := ih (Module.finrank K M') hM'_lt M' rfl
      let S : Fin (r' + 1) → LieIdeal K L := Fin.cons I S'
      refine ⟨r' + 1, S, fun i => Fin.cases hIatom hS'_atom i, ?_, ?_⟩
      · have hsup_all : (⨆ i : Fin (r' + 1), S i) = I ⊔ ⨆ j : Fin r', S' j := by
          refine le_antisymm ?_ ?_
          · refine iSup_le fun i =>
              Fin.cases le_sup_left (fun j => le_sup_of_le_right (le_iSup S' j)) i
          · exact sup_le (le_iSup S 0) (iSup_le fun j => le_iSup S j.succ)
        rw [hsup_all, hS'_sup, hsup]
      · intro i
        refine Fin.cases ?_ ?_ i
        · have hle : (⨆ j : Fin (r' + 1), if j = 0 then (⊥ : LieIdeal K L) else S j) ≤ M' := by
            refine iSup_le fun j => Fin.cases (by simp) (fun j' => ?_) j
            simp only [Fin.succ_ne_zero, ↓reduceIte, S, Fin.cons_succ]
            exact hS'_sup ▸ le_iSup S' j'
          exact hdisjIM'.mono_right hle
        · intro i'
          have hle : (⨆ j : Fin (r' + 1), if j = i'.succ then (⊥ : LieIdeal K L) else S j) ≤
              I ⊔ ⨆ j' : Fin r', if j' = i' then (⊥ : LieIdeal K L) else S' j' := by
            refine iSup_le fun j => Fin.cases ?_ ?_ j
            · simp only [(Fin.succ_ne_zero i').symm, ↓reduceIte, S, Fin.cons_zero]
              exact le_sup_left
            · intro j'
              by_cases hji : j' = i'
              · subst hji
                simp
              · have hne : j'.succ ≠ i'.succ := fun h => hji (Fin.succ_inj.mp h)
                simp only [hne, ↓reduceIte, S, Fin.cons_succ]
                refine le_sup_of_le_right ?_
                have hle' := le_iSup
                  (fun k : Fin r' => if k = i' then (⊥ : LieIdeal K L) else S' k) j'
                simpa only [hji, ↓reduceIte] using hle'
          refine Disjoint.mono_right hle ?_
          rw [disjoint_iff, inf_sup_left]
          have h1 : S' i' ⊓ I = ⊥ :=
            (hdisjIM'.symm.mono_left (hS'_sup ▸ le_iSup S' i')).eq_bot
          have h2 : S' i' ⊓ (⨆ j' : Fin r', if j' = i' then (⊥ : LieIdeal K L) else S' j') = ⊥ :=
            (hS'_disj i').eq_bot
          simp only [S, Fin.cons_succ, h1, h2, bot_sup_eq]

/-- **Perfection and finite simple-ideal direct-sum decomposition of finite-dimensional semisimple
Lie algebras (J. Dieudonné, 1944):** over any field `K`, a finite-dimensional semisimple Lie algebra
`L` satisfies `[L, L] = L` (`LieAlgebra.derivedSeries K L 1 = ⊤`) and decomposes as a finite
internal direct sum of simple (minimal non-abelian) ideals. -/
theorem semisimple_derivedSeries_one_eq_top_and_decomp {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ ∧
    ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
      (∀ i : Fin r, IsAtom (S i) ∧ LieAlgebra.IsSimple K (S i)) ∧
      (⨆ i : Fin r, S i) = ⊤ ∧
      ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  obtain ⟨r, S, hS_atom, hS_sup, hS_disj⟩ :=
    semisimple_ideal_atom_decomp (K := K) (L := L) (Module.finrank K (⊤ : LieIdeal K L)) ⊤ rfl
  exact ⟨semisimple_derivedSeries_one_eq_top, r, S,
    fun i => ⟨hS_atom i, LieAlgebra.IsSemisimple.isSimple_of_isAtom (S i) (hS_atom i)⟩,
    hS_sup, hS_disj⟩

/-! ### Standard Chevalley basis of `sl_2(K)` and concrete Cartan witnesses -/

variable {K : Type u} [Field K]

/-- Standard Chevalley raising element `E = E_{0,1}` in `LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisE (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.single (R := K) (0 : Fin 2) 1 (by decide) 1

/-- Standard Chevalley lowering element `F = E_{1,0}` in `LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisF (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.single (R := K) (1 : Fin 2) 0 (by decide) 1

/-- Standard Chevalley Cartan element `H = E_{0,0} - E_{1,1}` in
`LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisH (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.singleSubSingle (R := K) (0 : Fin 2) 1 1

/-- Commutation relations `[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H` in `sl_2(K)`. -/
lemma sl2_brackets (K : Type u) [Field K] :
    ⁅sl2BasisH K, sl2BasisE K⁆ = (2 : K) • sl2BasisE K ∧
    ⁅sl2BasisH K, sl2BasisF K⁆ = (-2 : K) • sl2BasisF K ∧
    ⁅sl2BasisE K, sl2BasisF K⁆ = sl2BasisH K := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    ext i j
    change ((sl2BasisH K).val * (sl2BasisE K).val - (sl2BasisE K).val * (sl2BasisH K).val) i j =
      ((2 : K) • (sl2BasisE K).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisE, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply Subtype.ext
    ext i j
    change ((sl2BasisH K).val * (sl2BasisF K).val - (sl2BasisF K).val * (sl2BasisH K).val) i j =
      ((-2 : K) • (sl2BasisF K).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisF, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply Subtype.ext
    ext i j
    change ((sl2BasisE K).val * (sl2BasisF K).val - (sl2BasisF K).val * (sl2BasisE K).val) i j =
      (sl2BasisH K).val i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisE, sl2BasisF, sl2BasisH]

/-- Chevalley coordinate decomposition of any element of `sl_2(K)`. -/
lemma sl2_decomp (x : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    x = x.val 0 1 • sl2BasisE K + x.val 1 0 • sl2BasisF K + x.val 0 0 • sl2BasisH K := by
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    have hx := x.property
    change x.val.trace = 0 at hx
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hx
  have h11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htr
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2BasisE, sl2BasisF, sl2BasisH, h11]

private noncomputable def sl2Basis (K : Type u) [Field K] :
    Module.Basis (Fin 3) K (LieAlgebra.SpecialLinear.sl (Fin 2) K) :=
  let v : Fin 3 → LieAlgebra.SpecialLinear.sl (Fin 2) K := ![sl2BasisE K, sl2BasisF K, sl2BasisH K]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv0 : v 0 = sl2BasisE K := rfl
    have hv1 : v 1 = sl2BasisF K := rfl
    have hv2 : v 2 = sl2BasisH K := rfl
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hc
    have hval : c 0 • (sl2BasisE K).val + c 1 • (sl2BasisF K).val + c 2 • (sl2BasisH K).val = 0 :=
      congrArg Subtype.val hc
    have h01 := congrFun (congrFun hval 0) 1
    have h10 := congrFun (congrFun hval 1) 0
    have h00 := congrFun (congrFun hval 0) 0
    intro i
    fin_cases i
    · simpa [sl2BasisE, sl2BasisF, sl2BasisH] using h01
    · simpa [sl2BasisE, sl2BasisF, sl2BasisH] using h10
    · simpa [sl2BasisE, sl2BasisF, sl2BasisH] using h00
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    rw [sl2_decomp x]
    exact add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  Module.Basis.mk hli hsp

private lemma sl2Basis_apply (K : Type u) [Field K] :
    sl2Basis K 0 = sl2BasisE K ∧ sl2Basis K 1 = sl2BasisF K ∧ sl2Basis K 2 = sl2BasisH K := by
  simp [sl2Basis]

private lemma sl2Basis_repr (K : Type u) [Field K] (x : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    (sl2Basis K).repr x 0 = x.val 0 1 ∧
    (sl2Basis K).repr x 1 = x.val 1 0 ∧
    (sl2Basis K).repr x 2 = x.val 0 0 := by
  have hsum : x = x.val 0 1 • sl2Basis K 0 + x.val 1 0 • sl2Basis K 1 +
      x.val 0 0 • sl2Basis K 2 := by
    rw [(sl2Basis_apply K).left, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right]
    exact sl2_decomp x
  have hrepr : ∀ i : Fin 3, (sl2Basis K).repr x i =
      x.val 0 1 * (if i = 0 then 1 else 0) +
      x.val 1 0 * (if i = 1 then 1 else 0) +
      x.val 0 0 * (if i = 2 then 1 else 0) := fun i => by
    conv_lhs => rw [hsum]
    simp [Finsupp.single_apply, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hrepr 0
  · simpa using hrepr 1
  · simpa using hrepr 2

private lemma sl2_killingForm_matrix_entries (K : Type u) [Field K] (i j : Fin 3) :
    killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K) (sl2Basis K i) (sl2Basis K j) =
      match i, j with
      | 0, 1 => 4
      | 1, 0 => 4
      | 2, 2 => 8
      | _, _ => 0 := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) K
  let bL := sl2Basis K
  have hkill_xy : ∀ x y : L, killingForm K L x y =
      (⁅x, ⁅y, sl2BasisE K⁆⁆).val 0 1 + (⁅x, ⁅y, sl2BasisF K⁆⁆).val 1 0 +
        (⁅x, ⁅y, sl2BasisH K⁆⁆).val 0 0 := fun x y => by
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K bL]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
      LinearMap.comp_apply]
    rw [(sl2Basis_repr K _).left, (sl2Basis_repr K _).right.left, (sl2Basis_repr K _).right.right]
    change (⁅x, ⁅y, bL 0⁆⁆).val 0 1 + (⁅x, ⁅y, bL 1⁆⁆).val 1 0 + (⁅x, ⁅y, bL 2⁆⁆).val 0 0 = _
    rw [(sl2Basis_apply K).left, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right]
  obtain ⟨hHE, hHF, hEF⟩ := sl2_brackets K
  have hEH : ⁅sl2BasisE K, sl2BasisH K⁆ = (-2 : K) • sl2BasisE K := by
    rw [← lie_skew, hHE, ← neg_smul]
  have hFH : ⁅sl2BasisF K, sl2BasisH K⁆ = (2 : K) • sl2BasisF K := by
    rw [← lie_skew, hHF, ← neg_smul, neg_neg]
  have hFE : ⁅sl2BasisF K, sl2BasisE K⁆ = -sl2BasisH K := by rw [← lie_skew, hEF]
  have h01 : killingForm K L (sl2BasisE K) (sl2BasisF K) = 4 := by
    rw [hkill_xy, hFE, lie_neg, hEH, lie_self, lie_zero, hFH, lie_smul, hEF]
    simp [sl2BasisE, sl2BasisH]
    ring
  have h02 : killingForm K L (sl2BasisE K) (sl2BasisH K) = 0 := by
    rw [hkill_xy, hHE, hHF, lie_self, lie_zero, lie_smul, lie_smul, lie_self, smul_zero, hEF]
    simp [sl2BasisH]
  have h12 : killingForm K L (sl2BasisF K) (sl2BasisH K) = 0 := by
    rw [hkill_xy, hHE, hHF, lie_self, lie_zero, lie_smul, lie_smul, hFE, lie_self, smul_zero]
    simp [sl2BasisH]
  obtain ⟨h0, h1, h2⟩ := sl2Basis_apply K
  match i, j with
  | 0, 0 =>
    rw [h0, hkill_xy, lie_self, lie_zero, hEF, hEH, lie_smul, lie_self, smul_zero]
    simp [sl2BasisE]
  | 0, 1 =>
    rw [h0, h1]
    exact h01
  | 0, 2 =>
    rw [h0, h2]
    exact h02
  | 1, 0 =>
    rw [h1, h0, LieModule.traceForm_comm]
    exact h01
  | 1, 1 =>
    rw [h1, hkill_xy, hFE, lie_neg, hFH, lie_self, lie_zero, lie_smul, lie_self, smul_zero]
    simp [sl2BasisF]
  | 1, 2 =>
    rw [h1, h2]
    exact h12
  | 2, 0 =>
    rw [h2, h0, LieModule.traceForm_comm]
    exact h02
  | 2, 1 =>
    rw [h2, h1, LieModule.traceForm_comm]
    exact h12
  | 2, 2 =>
    rw [h2, hkill_xy, hHE, hHF, lie_self, lie_zero, lie_smul, lie_smul, hHE, hHF]
    simp [sl2BasisE, sl2BasisF]
    ring

private lemma sl2_isSimple (K : Type u) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) := by
  set L := LieAlgebra.SpecialLinear.sl (Fin 2) K
  obtain ⟨hHE, hHF, hEF⟩ := sl2_brackets K
  have hnonab : ¬ IsLieAbelian L := fun hab => by
    have h0 : sl2BasisH K = 0 := by
      rw [← hEF]
      exact hab.trivial _ _
    have h00 := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
    simp [sl2BasisH] at h00
  refine ⟨fun J => ?_, hnonab⟩
  by_cases hJbot : J = ⊥
  · exact Or.inl hJbot
  · right
    obtain ⟨v, hvJ, hv0⟩ : ∃ v ∈ J, v ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hJbot (eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot _).mpr (hnone x hx))
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hmem_of_smul : ∀ {c : K} {x : L}, c ≠ 0 → c • x ∈ J → x ∈ J := fun {c _} hc hx => by
      simpa [smul_smul, inv_mul_cancel₀ hc] using J.smul_mem c⁻¹ hx
    have hgen_E : sl2BasisE K ∈ J → J = ⊤ := fun hE => by
      have hH : sl2BasisH K ∈ J := by
        rw [← hEF, ← lie_skew]
        exact J.neg_mem (J.lie_mem hE)
      have hF : sl2BasisF K ∈ J := hmem_of_smul (neg_ne_zero.mpr h2ne) (by
        rw [← hHF, ← lie_skew]
        exact J.neg_mem (J.lie_mem hH))
      rw [eq_top_iff]
      intro x _
      rw [sl2_decomp x]
      exact add_mem (add_mem (J.smul_mem _ hE) (J.smul_mem _ hF)) (J.smul_mem _ hH)
    have hEH : ⁅sl2BasisE K, sl2BasisH K⁆ = (-2 : K) • sl2BasisE K := by
      rw [← lie_skew, hHE, ← neg_smul]
    have h1 : ⁅sl2BasisE K, v⁆ ∈ J := J.lie_mem hvJ
    have h2 : ⁅sl2BasisE K, ⁅sl2BasisE K, v⁆⁆ ∈ J := J.lie_mem h1
    have hv_eq : ⁅sl2BasisE K, v⁆ =
        v.val 1 0 • sl2BasisH K + (-2 * v.val 0 0) • sl2BasisE K := by
      conv_lhs => rw [sl2_decomp v]
      simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, hEF, hEH, smul_smul]
      ring_nf
    have hv2_eq : ⁅sl2BasisE K, ⁅sl2BasisE K, v⁆⁆ = (-2 * v.val 1 0) • sl2BasisE K := by
      rw [hv_eq, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, hEH, smul_smul]
      ring_nf
    by_cases h10 : v.val 1 0 ≠ 0
    · exact hgen_E (hmem_of_smul (mul_ne_zero (neg_ne_zero.mpr h2ne) h10) (hv2_eq ▸ h2))
    · push Not at h10
      by_cases h00 : v.val 0 0 ≠ 0
      · rw [hv_eq, h10, zero_smul, zero_add] at h1
        exact hgen_E (hmem_of_smul (mul_ne_zero (neg_ne_zero.mpr h2ne) h00) h1)
      · push Not at h00
        have h01 : v.val 0 1 ≠ 0 := fun h01 => hv0 (by
          rw [sl2_decomp v, h01, h10, h00]
          simp)
        have hvE : v = v.val 0 1 • sl2BasisE K := by
          conv_lhs => rw [sl2_decomp v]
          rw [h10, h00, zero_smul, zero_smul, add_zero, add_zero]
        exact hgen_E (hmem_of_smul h01 (hvE ▸ hvJ))

private lemma cartan_sl2_witness (K : Type u) [Field K] [CharZero K] :
    (Matrix.of fun i j =>
      killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 ∧
    LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
    LieAlgebra.derivedSeries K (LieAlgebra.SpecialLinear.sl (Fin 2) K) 1 = ⊤ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) K
  let bL := sl2Basis K
  let b0 : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j =>
      match i, j with
      | 0, 1 => 4
      | 1, 0 => 4
      | 2, 2 => 8
      | _, _ => 0
  have hb_eq : ∀ i j : Fin 3, killingForm K L (bL i) (bL j) = b0 i j :=
    sl2_killingForm_matrix_entries K
  -- Determinant of the Killing matrix in the Chevalley basis.
  have hmat_eq : (Matrix.of fun i j =>
      killingForm K L (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)) = b0 := by
    ext i j
    have hv : ∀ k : Fin 3, ![sl2BasisE K, sl2BasisF K, sl2BasisH K] k = bL k := fun k => by
      fin_cases k
      · exact (sl2Basis_apply K).left.symm
      · exact (sl2Basis_apply K).right.left.symm
      · exact (sl2Basis_apply K).right.right.symm
    simp only [Matrix.of_apply, hv, hb_eq]
  have hdet : (Matrix.of fun i j =>
      killingForm K L (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 := by
    rw [hmat_eq, Matrix.det_fin_three]
    simp only [b0, Matrix.of_apply]
    ring
  -- Nondegeneracy of the Killing form (`IsKilling`).
  have hKil : LieAlgebra.IsKilling K L := by
    refine ⟨?_⟩
    ext x
    simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_bot]
    refine ⟨fun hx => ?_, fun h => by
      subst h
      intro y _
      simp⟩
    have hkx : ∀ j : Fin 3, killingForm K L x (bL j) = 0 := fun j => by
      rw [LieModule.traceForm_comm]
      exact hx (bL j) (LieSubmodule.mem_top _)
    have hexp : ∀ j : Fin 3, killingForm K L x (bL j) =
        x.val 0 1 * b0 0 j + x.val 1 0 * b0 1 j + x.val 0 0 * b0 2 j := fun j => by
      have hxsum : x = x.val 0 1 • bL 0 + x.val 1 0 • bL 1 + x.val 0 0 • bL 2 := by
        rw [(sl2Basis_apply K).left, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right]
        exact sl2_decomp x
      conv_lhs => rw [hxsum]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb_eq]
    have h0 := (hexp 0).symm.trans (hkx 0)
    have h1 := (hexp 1).symm.trans (hkx 1)
    have h2 := (hexp 2).symm.trans (hkx 2)
    simp only [b0, Matrix.of_apply, mul_zero, add_zero, zero_add] at h0 h1 h2
    have h4ne : (4 : K) ≠ 0 := by norm_num
    have h8ne : (8 : K) ≠ 0 := by norm_num
    have hx01 : x.val 0 1 = 0 := (mul_eq_zero.mp h1).resolve_right h4ne
    have hx10 : x.val 1 0 = 0 := (mul_eq_zero.mp h0).resolve_right h4ne
    have hx00 : x.val 0 0 = 0 := (mul_eq_zero.mp h2).resolve_right h8ne
    rw [sl2_decomp x, hx01, hx10, hx00, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hSimp : LieAlgebra.IsSimple K L := sl2_isSimple K
  have hder1 : LieAlgebra.derivedSeries K L 1 = ⊤ :=
    semisimple_derivedSeries_one_eq_top (K := K) (L := L)
  exact ⟨hdet, hKil, hSimp, hder1⟩

private lemma cartan_heisenberg_witness (K : Type u) [Field K] [CharZero K] :
    LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ ∧
    LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ ∧
    LieRing.IsNilpotent (strictUpperTri K 3) ∧
    ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) ∧
    killingForm K (strictUpperTri K 3) = 0 := by
  have hs := engel_strictUpperTri_sharp K 3
  have hlcs1_ne : LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ :=
    hs.right.right.right (by decide)
  have hlcs2 : LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ :=
    (engel_matrix_triangularization (strictUpperTri K 3) fun X hX =>
      ⟨3, hs.right.left X hX⟩).right.right.right
  have hnil : LieRing.IsNilpotent (strictUpperTri K 3) :=
    (LieModule.isNilpotent_iff K (strictUpperTri K 3) (strictUpperTri K 3)).mpr ⟨2, hlcs2⟩
  have hkill0 : killingForm K (strictUpperTri K 3) = 0 := by
    ext x y
    rw [killingForm_apply_apply]
    have hcomp : (LieAlgebra.ad K (strictUpperTri K 3) x).comp
        (LieAlgebra.ad K (strictUpperTri K 3) y) = 0 := by
      apply LinearMap.ext
      intro z
      have h1 : ⁅y, z⁆ ∈ LieModule.lowerCentralSeries K (strictUpperTri K 3)
          (strictUpperTri K 3) 1 := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
      have h2 : ⁅x, ⁅y, z⁆⁆ ∈ LieModule.lowerCentralSeries K (strictUpperTri K 3)
          (strictUpperTri K 3) 2 := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) h1
      rw [hlcs2, LieSubmodule.mem_bot] at h2
      exact h2
    rw [hcomp, map_zero]
    rfl
  have hnot_tr : ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) := by
    intro hTR
    have hKil : LieAlgebra.IsKilling K (strictUpperTri K 3) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling K (strictUpperTri K 3)).mp hTR
    let e01 : strictUpperTri K 3 :=
      ⟨Matrix.single (0 : Fin 3) 1 (1 : K), fun i j hij => by
        simp only [Matrix.single, Matrix.of_apply]
        refine ite_eq_right fun h => ?_
        rcases h with ⟨rfl, rfl⟩
        exact absurd hij (by decide)⟩
    have hmem : e01 ∈ LieIdeal.killingCompl K (strictUpperTri K 3) ⊤ := by
      rw [LieIdeal.mem_killingCompl]
      intro y _
      rw [hkill0]
      rfl
    rw [hKil.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hmem
    have h01 := congrFun (congrFun (congrArg Subtype.val hmem) 0) 1
    simp [e01] at h01
  exact ⟨hlcs1_ne, hlcs2, hnil, hnot_tr, hkill0⟩

private lemma lieBracket_single_single {n : ℕ} (a b c d : Fin n) :
    ⁅Matrix.single a b (1 : K), Matrix.single c d (1 : K)⁆ =
      (if b = c then Matrix.single a d (1 : K) else 0) -
        (if d = a then Matrix.single c b (1 : K) else 0) := by
  ext i j
  change (Matrix.single a b (1 : K) * Matrix.single c d (1 : K) -
    Matrix.single c d (1 : K) * Matrix.single a b (1 : K)) i j = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  congr 1
  · rw [Finset.sum_eq_single b]
    · by_cases hbc : b = c <;> by_cases hia : a = i <;> by_cases hjd : d = j <;>
        simp [hbc, Ne.symm, hia, hjd]
    · intro m _ hmb
      have : ¬ (a = i ∧ b = m) := fun h => hmb h.right.symm
      simp [this]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · rw [Finset.sum_eq_single d]
    · by_cases hda : d = a <;> by_cases hic : c = i <;> by_cases hjb : b = j <;>
        simp [hda, Ne.symm, hic, hjb]
    · intro m _ hmd
      have : ¬ (c = i ∧ d = m) := fun h => hmd h.right.symm
      simp [this]
    · intro hd
      exact absurd (Finset.mem_univ d) hd

private lemma sl3_finrank_eq_eight (F : Type u) [Field F] :
    Module.finrank F (LieAlgebra.SpecialLinear.sl (Fin 3) F) = 8 := by
  set trLin : Matrix (Fin 3) (Fin 3) F →ₗ[F] F := Matrix.traceLinearMap (Fin 3) F F
  set L := LieAlgebra.SpecialLinear.sl (Fin 3) F
  have hsurj : LinearMap.range trLin = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Matrix.single (0 : Fin 3) 0 c, ?_⟩
    change (Matrix.single (0 : Fin 3) 0 c).trace = c
    simp [Matrix.trace]
  have hrn := LinearMap.finrank_range_add_finrank_ker trLin
  have hmat9 : Module.finrank F (Matrix (Fin 3) (Fin 3) F) = 9 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  have hker : LinearMap.ker trLin = L.toSubmodule := rfl
  rw [hsurj, finrank_top, Module.finrank_self, hmat9, hker] at hrn
  change Module.finrank F L.toSubmodule = 8
  omega

private lemma sl3_derivedSeries_one_eq_top (F : Type u) [Field F] :
    LieAlgebra.derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 3) F) 1 = ⊤ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 3) F
  let eij (i j : Fin 3) (h : i ≠ j) : L :=
    LieAlgebra.SpecialLinear.single (R := F) i j h 1
  let h01 : L := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 3) 1 1
  let h12 : L := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (1 : Fin 3) 2 1
  have hbr_mem : ∀ a b : L, ⁅a, b⁆ ∈ LieAlgebra.derivedSeries F L 1 := fun a b => by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
  have heij_mem : ∀ (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j),
      eij i j hij ∈ LieAlgebra.derivedSeries F L 1 := fun i k j hik hkj hij => by
    have h : ⁅eij i k hik, eij k j hkj⁆ = eij i j hij := by
      apply Subtype.ext
      change ⁅Matrix.single i k (1 : F), Matrix.single k j (1 : F)⁆ = Matrix.single i j (1 : F)
      rw [lieBracket_single_single, ite_eq_left rfl, ite_eq_right hij.symm, sub_zero]
    exact h ▸ hbr_mem _ _
  have hdiag_mem : ∀ (i j : Fin 3) (hij : i ≠ j),
      LieAlgebra.SpecialLinear.singleSubSingle (R := F) i j 1 ∈
        LieAlgebra.derivedSeries F L 1 := fun i j hij => by
    have h : ⁅eij i j hij, eij j i hij.symm⁆ =
        LieAlgebra.SpecialLinear.singleSubSingle (R := F) i j 1 := by
      apply Subtype.ext
      change ⁅Matrix.single i j (1 : F), Matrix.single j i (1 : F)⁆ =
        Matrix.single i i (1 : F) - Matrix.single j j (1 : F)
      rw [lieBracket_single_single, ite_eq_left rfl, ite_eq_left rfl]
    exact h ▸ hbr_mem _ _
  -- Expand an arbitrary traceless `3 × 3` matrix in the 8 Chevalley generators.
  have hB_span : ∀ x : L, x =
      x.val 0 1 • eij 0 1 (by decide) + x.val 0 2 • eij 0 2 (by decide) +
      x.val 1 0 • eij 1 0 (by decide) + x.val 1 2 • eij 1 2 (by decide) +
      x.val 2 0 • eij 2 0 (by decide) + x.val 2 1 • eij 2 1 (by decide) +
      x.val 0 0 • h01 + (-x.val 2 2) • h12 := by
    intro x
    have htr : x.val 0 0 + x.val 1 1 + x.val 2 2 = 0 := by
      have hx := x.property
      change x.val.trace = 0 at hx
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hx
    apply Subtype.ext
    ext i j
    change x.val i j =
      (x.val 0 1 • Matrix.single (0 : Fin 3) 1 (1 : F) +
       x.val 0 2 • Matrix.single 0 2 1 + x.val 1 0 • Matrix.single 1 0 1 +
       x.val 1 2 • Matrix.single 1 2 1 + x.val 2 0 • Matrix.single 2 0 1 +
       x.val 2 1 • Matrix.single 2 1 1 +
       x.val 0 0 • (Matrix.single 0 0 1 - Matrix.single 1 1 1) +
       (-x.val 2 2) • (Matrix.single 1 1 1 - Matrix.single 2 2 1) :
       Matrix (Fin 3) (Fin 3) F) i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp
    linear_combination htr
  rw [eq_top_iff]
  intro x _
  rw [hB_span x]
  let D := LieAlgebra.derivedSeries F L 1
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (D.smul_mem _ (heij_mem 0 2 1 (by decide) (by decide) (by decide)))
    (D.smul_mem _ (heij_mem 0 1 2 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 1 2 0 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 1 0 2 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 2 1 0 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 2 0 1 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (hdiag_mem 0 1 (by decide))))
    (D.smul_mem _ (hdiag_mem 1 2 (by decide)))

private lemma matrix_double_lie_single_apply {F : Type u} [Field F] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) F) (a b : Fin n) :
    ⁅X, ⁅Y, Matrix.single a b (1 : F)⁆⁆ a b =
      (X * Y) a a - X a a * Y b b - Y a a * X b b + (Y * X) b b := by
  have hmul1 : ∀ (A : Matrix (Fin n) (Fin n) F) (r c : Fin n),
      (A * Matrix.single a b (1 : F)) r c = if c = b then A r a else 0 := fun A r c => by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hcb : c = b <;> simp [hcb, Ne.symm]
    · intro m _ hma
      simp [hma.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hmul2 : ∀ (A : Matrix (Fin n) (Fin n) F) (r c : Fin n),
      (Matrix.single a b (1 : F) * A) r c = if r = a then A b c else 0 := fun A r c => by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hra : r = a <;> simp [hra, Ne.symm]
    · intro m _ hmb
      simp [hmb.symm]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hstep : ⁅X, ⁅Y, Matrix.single a b (1 : F)⁆⁆ =
      (X * Y) * Matrix.single a b 1 - X * Matrix.single a b 1 * Y -
        Y * Matrix.single a b 1 * X + Matrix.single a b 1 * (Y * X) := by
    change X * (Y * Matrix.single a b 1 - Matrix.single a b 1 * Y) -
      (Y * Matrix.single a b 1 - Matrix.single a b 1 * Y) * X = _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hmid : ∀ A B : Matrix (Fin n) (Fin n) F,
      (A * Matrix.single a b (1 : F) * B) a b = A a a * B b b := fun A B => by
    simp only [Matrix.mul_apply, hmul1]
    rw [Finset.sum_eq_single b]
    · simp
    · intro m _ hmb
      simp [hmb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hstep]
  simp only [Matrix.add_apply, Matrix.sub_apply, hmul1, hmul2, ↓reduceIte, hmid]

private lemma sl3_charThree_killingForm_eq_zero (F₃ : Type u) [Field F₃] [CharP F₃ 3] :
    killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0 := by
  let trLin : Matrix (Fin 3) (Fin 3) F₃ →ₗ[F₃] F₃ := Matrix.traceLinearMap (Fin 3) F₃ F₃
  let L := LieAlgebra.SpecialLinear.sl (Fin 3) F₃
  have hfin8 : Module.finrank F₃ L = 8 := sl3_finrank_eq_eight F₃
  have h3 : (3 : F₃) = 0 := CharP.cast_eq_zero F₃ 3
  ext x y
  change killingForm F₃ L x y = 0
  let adM : Matrix (Fin 3) (Fin 3) F₃ →ₗ[F₃] Matrix (Fin 3) (Fin 3) F₃ :=
    { toFun := fun Z => ⁅x.val, ⁅y.val, Z⁆⁆
      map_add' := fun Z₁ Z₂ => by rw [lie_add, lie_add]
      map_smul' := fun c Z => by
        rw [lie_smul, lie_smul]
        rfl }
  have hadM_mem : ∀ Z, adM Z ∈ L := fun Z => L.lie_mem x.property (by
    change (y.val * Z - Z * y.val).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
  -- Compute `Tr(ad_x ∘ ad_y)` on the ambient `9`-dimensional space `gl_3(F₃)`.
  let stdM : Module.Basis (Fin 3 × Fin 3) F₃ (Matrix (Fin 3) (Fin 3) F₃) :=
    Matrix.stdBasis F₃ (Fin 3) (Fin 3)
  have htr_M : LinearMap.trace F₃ (Matrix (Fin 3) (Fin 3) F₃) adM = 0 := by
    rw [LinearMap.trace_eq_matrix_trace F₃ stdM, Matrix.trace]
    have hdiag : ∀ p : Fin 3 × Fin 3,
        LinearMap.toMatrix stdM stdM adM p p =
          (x.val * y.val) p.fst p.fst - x.val p.fst p.fst * y.val p.snd p.snd -
            y.val p.fst p.fst * x.val p.snd p.snd + (y.val * x.val) p.snd p.snd := by
      rintro ⟨a, b⟩
      rw [LinearMap.toMatrix_apply]
      have hrepr : stdM.repr (adM (stdM (a, b))) (a, b) = adM (stdM (a, b)) a b := by
        simp [stdM, Matrix.stdBasis]
      rw [hrepr, Matrix.stdBasis_eq_single]
      exact matrix_double_lie_single_apply x.val y.val a b
    simp_rw [Matrix.diag_apply, hdiag, Fintype.sum_prod_type]
    have hx0 : x.val.trace = 0 := x.property
    have htot : ∑ a : Fin 3, ∑ b : Fin 3,
        ((x.val * y.val) a a - x.val a a * y.val b b -
          y.val a a * x.val b b + (y.val * x.val) b b) =
        3 * (x.val * y.val).trace + 3 * (y.val * x.val).trace -
          x.val.trace * y.val.trace - y.val.trace * x.val.trace := by
      sum_ring [Fintype.card_fin, Nat.cast_ofNat, Matrix.trace, Matrix.diag_apply]
    rw [htot, hx0, h3]
    ring
  -- Extend a basis of `sl_3(F₃)` by `e00` so the ambient trace restricts directly to `sl_3(F₃)`.
  let e00 : Matrix (Fin 3) (Fin 3) F₃ := Matrix.single 0 0 1
  have he00_tr : trLin e00 = 1 := by
    change (Matrix.single (0 : Fin 3) 0 (1 : F₃)).trace = 1
    simp [Matrix.trace]
  have hcompl : IsCompl L.toSubmodule (F₃ ∙ e00) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro A hAL hAe
      rcases Submodule.mem_span_singleton.mp hAe with ⟨c, rfl⟩
      have htr : trLin (c • e00) = 0 := hAL
      rw [map_smul, he00_tr, smul_eq_mul, mul_one] at htr
      rw [htr, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro A _
      rw [Submodule.mem_sup]
      refine ⟨A - trLin A • e00, ?_, trLin A • e00,
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), sub_add_cancel _ _⟩
      change trLin (A - trLin A • e00) = 0
      rw [map_sub, map_smul, he00_tr, smul_eq_mul, mul_one, sub_self]
  let bL : Module.Basis (Fin 8) F₃ L := Module.finBasisOfFinrankEq F₃ L hfin8
  let b9 : Fin 9 → Matrix (Fin 3) (Fin 3) F₃ := Fin.snoc (fun i => (bL i).val) e00
  have hb9_li : LinearIndependent F₃ b9 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [b9, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hLmem : ∑ i : Fin 8, c i.castSucc • (bL i).val ∈ L.toSubmodule :=
      Submodule.sum_mem L.toSubmodule fun i _ => L.toSubmodule.smul_mem _ (bL i).property
    have hemem : c (Fin.last 8) • e00 ∈ F₃ ∙ e00 :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hc_last_vec : c (Fin.last 8) • e00 = 0 := by
      have hneg : c (Fin.last 8) • e00 = -(∑ i : Fin 8, c i.castSucc • (bL i).val) :=
        eq_neg_of_add_eq_zero_right hc
      exact (Submodule.mem_bot F₃).mp
        (hcompl.disjoint.le_bot ⟨hneg ▸ L.toSubmodule.neg_mem hLmem, hemem⟩)
    have hc_last : c (Fin.last 8) = 0 := by
      have h00 := congrFun (congrFun hc_last_vec 0) 0
      simpa [e00] using h00
    rw [hc_last_vec, add_zero] at hc
    have hL0 : (∑ i : Fin 8, c i.castSucc • bL i : L) = 0 := Subtype.ext (by
      have hcoe : L.incl.toLinearMap (∑ i : Fin 8, c i.castSucc • bL i) =
          ∑ i : Fin 8, c i.castSucc • (bL i).val := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        rfl
      exact hcoe.trans hc)
    intro k
    refine Fin.lastCases hc_last (fun i => ?_) k
    exact (Fintype.linearIndependent_iff.mp bL.linearIndependent) (fun j => c j.castSucc) hL0 i
  let bM : Module.Basis (Fin 9) F₃ (Matrix (Fin 3) (Fin 3) F₃) :=
    basisOfLinearIndependentOfCardEqFinrank hb9_li (by simp [Module.finrank_matrix])
  have hrepr_L : ∀ (z : L), bM.repr z.val (Fin.last 8) = 0 ∧
      ∀ i : Fin 8, bM.repr z.val i.castSucc = bL.repr z i := by
    intro z
    have hzeq : z.val = ∑ i : Fin 8, bL.repr z i • bM i.castSucc := by
      have h1 := bL.sum_repr z
      have h2 : L.incl.toLinearMap (∑ i : Fin 8, bL.repr z i • bL i) = z.val :=
        congrArg L.incl.toLinearMap h1
      rw [map_sum] at h2
      have h3 : ∑ i : Fin 8, bL.repr z i • (bL i).val = z.val := by
        simp_rw [map_smul] at h2
        exact h2
      simpa only [bM, coe_basisOfLinearIndependentOfCardEqFinrank, b9, Fin.snoc_castSucc] using
        h3.symm
    rw [hzeq, map_sum]
    refine ⟨?_, fun i => ?_⟩
    · change Finsupp.lapply (R := F₃) (Fin.last 8)
          (∑ i : Fin 8, bM.repr (bL.repr z i • bM i.castSucc)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      change bM.repr (bL.repr z j • bM j.castSucc) (Fin.last 8) = 0
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right (fun h => Fin.castSucc_ne_last j h), smul_zero]
    · change Finsupp.lapply (R := F₃) i.castSucc
          (∑ j : Fin 8, bM.repr (bL.repr z j • bM j.castSucc)) = _
      rw [map_sum, Finset.sum_eq_single i]
      · change bM.repr (bL.repr z i • bM i.castSucc) i.castSucc = _
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hji
        change bM.repr (bL.repr z j • bM j.castSucc) i.castSucc = 0
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          ite_eq_right (fun h => hji (Fin.castSucc_inj.mp h)), smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  rw [← htr_M, killingForm_apply_apply, LinearMap.trace_eq_matrix_trace F₃ bL,
    LinearMap.trace_eq_matrix_trace F₃ bM, Matrix.trace, Matrix.trace]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have hlast0 : (LinearMap.toMatrix bM bM adM).diag (Fin.last 8) = 0 := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact (hrepr_L ⟨adM (bM (Fin.last 8)), hadM_mem _⟩).left
  rw [hlast0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hbi : bM i.castSucc = (bL i).val := by
    simp [bM, coe_basisOfLinearIndependentOfCardEqFinrank, b9]
  have hact : adM (bM i.castSucc) =
      (((LieAlgebra.ad F₃ L x).comp (LieAlgebra.ad F₃ L y)) (bL i)).val := by
    rw [hbi]
    rfl
  rw [hact]
  exact ((hrepr_L (((LieAlgebra.ad F₃ L x).comp (LieAlgebra.ad F₃ L y)) (bL i))).right i).symm

private lemma cartan_sl3_charThree_witness (F₃ : Type u) [Field F₃] [CharP F₃ 3] :
    Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 8 ∧
    LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) 1 = ⊤ ∧
    ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) ∧
    killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0 := by
  have hfin8 := sl3_finrank_eq_eight F₃
  have hder1 := sl3_derivedSeries_one_eq_top F₃
  have hnot_solv : ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) := by
    intro hsolv
    obtain ⟨k, hk⟩ := hsolv.solvable F₃
    have hall : ∀ m : ℕ,
        LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) m = ⊤ :=
      fun m => by
        induction m with
        | zero => rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
        | succ m ihm =>
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieAlgebra.derivedSeries_def, ihm]
          exact hder1
    rw [hall k] at hk
    have hf : Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0 := by
      have hsub : (⊤ : Submodule F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃)) = ⊥ :=
        congrArg LieSubmodule.toSubmodule hk
      rw [← finrank_top F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃), hsub, finrank_bot]
    omega
  exact ⟨hfin8, hder1, hnot_solv, sl3_charThree_killingForm_eq_zero F₃⟩

/-- Concrete Cartan witnesses on Mathlib's explicit Lie algebras:
`LieAlgebra.SpecialLinear.sl (Fin 2) K` (`det κ = -128`, Killing, simple, `[L, L] = L`),
the 3-dimensional Heisenberg algebra `strictUpperTri K 3` (`lowerCentral 1 ≠ ⊥`,
`lowerCentral 2 = ⊥`, nilpotent, not semisimple, `κ = 0`), and modular
`LieAlgebra.SpecialLinear.sl (Fin 3) F₃` in characteristic `3` (`finrank = 8`, `[L, L] = L`,
non-solvable, `κ = 0`). -/
theorem cartan_sl2_heisenberg_and_sl3_charThree_witnesses (K : Type u) [Field K] [CharZero K] :
    ((Matrix.of fun i j =>
        killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K)
          (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
          (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 ∧
      LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
      LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
      LieAlgebra.derivedSeries K (LieAlgebra.SpecialLinear.sl (Fin 2) K) 1 = ⊤) ∧
    (LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ ∧
      LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ ∧
      LieRing.IsNilpotent (strictUpperTri K 3) ∧
      ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) ∧
      killingForm K (strictUpperTri K 3) = 0) ∧
    (∀ (F₃ : Type u) [Field F₃] [CharP F₃ 3],
      Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 8 ∧
      LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) 1 = ⊤ ∧
      ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) ∧
      killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0) :=
  ⟨cartan_sl2_witness K, cartan_heisenberg_witness K, fun F₃ _ _ => cartan_sl3_charThree_witness F₃⟩

end Cslib.Algebra.LieAndSl2
