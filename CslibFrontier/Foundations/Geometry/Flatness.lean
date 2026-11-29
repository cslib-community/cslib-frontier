/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unimodular Completion and Khinchin's Flatness Theorem

This module provides a self-contained, constructive formalization under standard Lean axioms of:

1. **Unimodular completion (`exists_unimodular_with_first_col`,
   `exists_unimodular_with_first_row`)**: Every primitive integer vector `v ∈ ℤⁿ` (`n ≥ 1`)
   extends to an integer unimodular matrix `U ∈ GL_n(ℤ)` (`IsUnit U.det`).
2. **Minkowski short integer vector (`exists_short_int_vec_of_det_ne_zero`)**: For any
   nonsingular `A ∈ GL_n(ℝ)` and `t > 0` with `|det A| ≤ t^n`, there exists `v ∈ ℤⁿ \ {0}`
   with `‖A v‖_∞ ≤ t`.
3. **Dual short vector of a lattice hole (`exists_dual_short_vec_of_hole`)**: If `p₀ + [-r, r]ⁿ`
   misses the lattice `A(ℤⁿ)`, then there exists `w ∈ ℤⁿ \ {0}` with
   `‖(A⁻¹)ᵀ w‖_∞ ≤ dualBound n / r`, where `dualBound n = 2^(n-1) · (n-1)!`.
4. **Khinchin's Flatness Theorem (`khinchin_flatness`)**: Every lattice-free compact convex set
   `K ⊆ ℝⁿ` (`K ∩ ℤⁿ = ∅`, `n ≥ 1`) admits a nonzero integer direction `w ∈ ℤⁿ \ {0}` of
   lattice width at most `flatnessConst n = 2 * n^2 * (n + 1) * dualBound n`.
-/

public section

namespace Cslib.Geometry

open Set MeasureTheory

/-- The standard integer lattice `ℤⁿ` embedded in `ℝⁿ`. -/
@[expose] def intLattice (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, ∃ k : ℤ, x i = (k : ℝ)}

private lemma isClosed_intLattice (n : ℕ) : IsClosed (intLattice n) := by
  have heq : intLattice n = Set.univ.pi fun _ : Fin n => Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [intLattice, Set.mem_pi, eq_comm]
  rw [heq]
  exact isClosed_set_pi fun _ _ => Int.isClosedEmbedding_coe_real.isClosed_range
open scoped Matrix Pointwise

/-! ### Part 1: Primitive integer vectors and unimodular completion -/

/-- An integer vector `v : Fin n → ℤ` is primitive if the gcd of its entries' absolute values
is `1`. -/
@[expose] def IsPrimitiveIntVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (v i).natAbs) = 1

/-- Every nonzero integer vector `v` is a positive integer multiple of a primitive vector. -/
lemma exists_primitive_factor {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ (g : ℕ) (v' : Fin n → ℤ),
      1 ≤ g ∧ IsPrimitiveIntVec v' ∧ (∀ i, v i = (g : ℤ) * v' i) := by
  let g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hv
    funext i
    have hzero : (v i).natAbs = 0 := (Finset.gcd_eq_zero_iff.1 hg0) i (Finset.mem_univ i)
    exact Int.natAbs_eq_zero.1 hzero
  let v' : Fin n → ℤ := fun i => v i / (g : ℤ)
  have hdvd_int : ∀ i, (g : ℤ) ∣ v i := fun i =>
    Int.natCast_dvd.2 (Finset.gcd_dvd (Finset.mem_univ i))
  have hmul : ∀ i, v i = (g : ℤ) * v' i := fun i =>
    (Int.mul_ediv_cancel' (hdvd_int i)).symm
  have hprim : IsPrimitiveIntVec v' := by
    unfold IsPrimitiveIntVec
    have hmul_abs : ∀ i, (v i).natAbs = g * (v' i).natAbs := fun i => by
      rw [hmul i, Int.natAbs_mul, Int.natAbs_natCast]
    have hg_eq : g = g * Finset.univ.gcd (fun i => (v' i).natAbs) := by
      change Finset.univ.gcd (fun i => (v i).natAbs) = _
      simp_rw [hmul_abs]
      rw [Finset.gcd_mul_left]
      simp
    have h1 : g * 1 = g * Finset.univ.gcd (fun i => (v' i).natAbs) := by simpa using hg_eq
    exact (Nat.mul_left_cancel (by omega : 0 < g) h1).symm
  exact ⟨g, v', hg_pos, hprim, hmul⟩

/-- An integer matrix `U` with `IsUnit U.det` has an explicit integer inverse
`U.det • U.adjugate`. -/
lemma intMatrix_mul_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    U * (U.det • U.adjugate) = 1 ∧ (U.det • U.adjugate) * U = 1 := by
  have hsq : U.det * U.det = 1 := by
    rcases Int.isUnit_iff.1 hU with h1 | h1 <;> simp [h1]
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]

/-- Every primitive integer vector `v : Fin n → ℤ` (`n ≥ 1`) is the first column of an integer
unimodular matrix `U ∈ GL_n(ℤ)`. -/
theorem exists_unimodular_with_first_col :
    ∀ (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℤ), IsPrimitiveIntVec v →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ ∀ i, U i ⟨0, hn⟩ = v i
  | 0, hn, _, _ => by omega
  | 1, _, v, hprim => by
    have habs : (v 0).natAbs = 1 := by
      simpa [IsPrimitiveIntVec] using hprim
    have hunit : IsUnit (v 0) := Int.isUnit_iff_natAbs_eq.2 habs
    refine ⟨Matrix.of fun _ _ => v 0, ?_, fun i => by fin_cases i; rfl⟩
    simpa [Matrix.det_fin_one] using hunit
  | n + 2, _, v, hprim => by
    let v' : Fin (n + 1) → ℤ := fun i => v i.succ
    let g : ℕ := Finset.univ.gcd (fun i => (v' i).natAbs)
    have hgcd_split : Nat.gcd (v 0).natAbs g = 1 := by
      have h1 : Finset.univ.gcd (fun i : Fin (n + 2) => (v i).natAbs) =
          Nat.gcd (v 0).natAbs g := by
        apply Nat.dvd_antisymm
        · exact Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ 0))
            (Finset.dvd_gcd fun i _ => Finset.gcd_dvd (Finset.mem_univ i.succ))
        · refine Finset.dvd_gcd fun i _ => Fin.cases ?_ (fun i' => ?_) i
          · exact Nat.gcd_dvd_left _ _
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ i'))
      rwa [← h1]
    by_cases hg0 : g = 0
    · have hv'0 : ∀ i : Fin (n + 1), v i.succ = 0 := fun i =>
        Int.natAbs_eq_zero.1 ((Finset.gcd_eq_zero_iff.1 hg0) i (Finset.mem_univ i))
      have hv0_abs : (v 0).natAbs = 1 := by simpa [hg0] using hgcd_split
      have hunit0 : IsUnit (v 0) := Int.isUnit_iff_natAbs_eq.2 hv0_abs
      let U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.diagonal (Fin.cons (v 0) (fun _ => 1))
      refine ⟨U, ?_, fun i => ?_⟩
      · rw [Matrix.det_diagonal, Fin.prod_univ_succ]
        simpa using hunit0
      · refine Fin.cases ?_ (fun i' => ?_) i
        · simp [U]
        · simp [U, hv'0 i']
    · have hg_pos : 1 ≤ g := by omega
      let v'' : Fin (n + 1) → ℤ := fun i => v' i / (g : ℤ)
      have hdvd_int : ∀ i, (g : ℤ) ∣ v' i := fun i =>
        Int.natCast_dvd.2 (Finset.gcd_dvd (Finset.mem_univ i))
      have hmul : ∀ i, v' i = (g : ℤ) * v'' i := fun i =>
        (Int.mul_ediv_cancel' (hdvd_int i)).symm
      have hprim'' : IsPrimitiveIntVec v'' := by
        unfold IsPrimitiveIntVec
        have hmul_abs : ∀ i, (v' i).natAbs = g * (v'' i).natAbs := fun i => by
          rw [hmul i, Int.natAbs_mul, Int.natAbs_natCast]
        have hg_eq : g = g * Finset.univ.gcd (fun i => (v'' i).natAbs) := by
          change Finset.univ.gcd (fun i => (v' i).natAbs) = _
          simp_rw [hmul_abs]
          rw [Finset.gcd_mul_left]
          simp
        have h1 : g * 1 = g * Finset.univ.gcd (fun i => (v'' i).natAbs) := by simpa using hg_eq
        exact (Nat.mul_left_cancel (by omega : 0 < g) h1).symm
      obtain ⟨U', hU'det, hU'col⟩ :=
        exists_unimodular_with_first_col (n + 1) (Nat.succ_pos n) v'' hprim''
      let a : ℤ := Int.gcdA (v 0) (g : ℤ)
      let b : ℤ := Int.gcdB (v 0) (g : ℤ)
      have hbez : v 0 * a + (g : ℤ) * b = 1 := by
        have h1 := Int.gcd_eq_gcd_ab (v 0) (g : ℤ)
        have hgcd_int : Int.gcd (v 0) (g : ℤ) = 1 := by
          simpa [Int.gcd] using hgcd_split
        rw [hgcd_int] at h1
        exact h1.symm
      let U₁ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : ℤ) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : ℤ) (fun j' => U' i' j') j) i
      let U₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then v 0 else if j = 1 then -b else 0)
          else if i = 1 then (if j = 0 then (g : ℤ) else if j = 1 then a else 0)
          else if i = j then 1 else 0
      have hdet1 : U₁.det = U'.det := by
        rw [Matrix.det_succ_row_zero]
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin (n + 1),
            (-1 : ℤ) ^ (j.succ : ℕ) * U₁ 0 j.succ *
              (U₁.submatrix Fin.succ j.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [U₁]
        rw [htail, add_zero]
        have hsub : U₁.submatrix Fin.succ (0 : Fin (n + 2)).succAbove = U' := by
          ext i j; simp [U₁]
        rw [hsub]
        simp [U₁]
      have hdet2 : U₂.det = 1 := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have htail : ∑ j : Fin n,
            (-1 : ℤ) ^ (j.succ.succ : ℕ) * U₂ 0 j.succ.succ *
              (U₂.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne0 : j.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hne1 : j.succ.succ ≠ (1 : Fin (n + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [U₂, hne0, hne1]
        rw [htail, add_zero]
        have hsub0 : (U₂.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det = a := by
          have hdiag : U₂.submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
              Matrix.diagonal (Fin.cons a (fun _ : Fin n => (1 : ℤ))) := by
            ext i j
            refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
            · simp [U₂]
            · have hne1 : j'.succ.succ ≠ (1 : Fin (n + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [U₂, hne1, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
            · have hne1 : i'.succ.succ ≠ (1 : Fin (n + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [U₂, hne1]
            · have hne1 : i'.succ.succ ≠ (1 : Fin (n + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              by_cases hij : i' = j'
              · subst hij; simp [U₂, hne1]
              · have hne : i'.succ.succ ≠ j'.succ.succ :=
                  fun h => hij (Fin.succ_inj.1 (Fin.succ_inj.1 h))
                simp [U₂, hne1, hij, hne]
          rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]
          simp
        have hsub1 : (U₂.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det = (g : ℤ) := by
          have hdiag : U₂.submatrix Fin.succ (1 : Fin (n + 2)).succAbove =
              Matrix.diagonal (Fin.cons (g : ℤ) (fun _ : Fin n => (1 : ℤ))) := by
            ext i j
            refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
            · simp [U₂]
            · have hval : (1 : Fin (n + 2)).succAbove j'.succ = j'.succ.succ := by
                ext; simp [Fin.succAbove]
              have hne1 : j'.succ.succ ≠ (1 : Fin (n + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [Matrix.submatrix_apply, hval,
                Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]
              simp [U₂, hne1]
            · have hne1 : i'.succ.succ ≠ (1 : Fin (n + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [Matrix.submatrix_apply,
                Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]
              simp [U₂, hne1]
            · have hne1 : i'.succ.succ ≠ (1 : Fin (n + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              have hval : (1 : Fin (n + 2)).succAbove j'.succ = j'.succ.succ := by
                ext; simp [Fin.succAbove]
              simp only [Matrix.submatrix_apply, hval]
              by_cases hij : i' = j'
              · subst hij; simp [U₂, hne1]
              · have hne : i'.succ.succ ≠ j'.succ.succ :=
                  fun h => hij (Fin.succ_inj.1 (Fin.succ_inj.1 h))
                simp [U₂, hne1, hij, hne]
          rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]
          simp
        have h1eq : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
        rw [h1eq, hsub0, hsub1]
        have h00 : U₂ 0 0 = v 0 := by simp [U₂]
        have h01 : U₂ 0 1 = -b := by simp [U₂]
        rw [h00, h01]
        have hpow1 : (-1 : ℤ) ^ ((1 : Fin (n + 2)) : ℕ) = -1 := by simp
        rw [hpow1]
        simp only [Fin.val_zero, pow_zero, one_mul]
        linarith
      refine ⟨U₁ * U₂, ?_, fun i => ?_⟩
      · rw [Matrix.det_mul, hdet1, hdet2, mul_one]
        exact hU'det
      · change (U₁ * U₂) i 0 = v i
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have htail : ∑ k : Fin n, U₁ i k.succ.succ * U₂ k.succ.succ 0 = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hne1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [U₂, hne0, hne1]
        rw [htail, add_zero]
        have h1eq : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
        rw [h1eq]
        have h00 : U₂ 0 0 = v 0 := by simp [U₂]
        have h10 : U₂ 1 0 = (g : ℤ) := by simp [U₂]
        rw [h00, h10]
        refine Fin.cases ?_ (fun i' => ?_) i
        · have hU1_0 : U₁ 0 0 = 1 := rfl
          have hU1_1 : U₁ 0 1 = 0 := rfl
          rw [hU1_0, hU1_1]
          ring
        · have hU1_0 : U₁ i'.succ 0 = 0 := by simp [U₁]
          have hU1_1 : U₁ i'.succ 1 = U' i' 0 := rfl
          have hcol_i' : U' i' 0 = v'' i' := hU'col i'
          rw [hU1_0, hU1_1, zero_mul, zero_add, hcol_i', mul_comm, ← hmul i']

/-- Every primitive integer vector `v : Fin n → ℤ` (`n ≥ 1`) is the first row of an integer
unimodular matrix `U ∈ GL_n(ℤ)`. -/
theorem exists_unimodular_with_first_row {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℤ)
    (hprim : IsPrimitiveIntVec v) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ ∀ j, U ⟨0, hn⟩ j = v j := by
  obtain ⟨U, hdet, hcol⟩ := exists_unimodular_with_first_col n hn v hprim
  exact ⟨Uᵀ, by simpa [Matrix.det_transpose] using hdet, fun j => hcol j⟩

/-! ### Part 2: Minkowski's short integer vector via the standard lattice -/

/-- The standard `ℤⁿ` lattice equals `Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))`. -/
private lemma mem_zspan_pi_basisFun_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) ↔
      ∃ v : Fin n → ℤ, x = fun i => (v i : ℝ) := by
  constructor
  · intro hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨v, rfl⟩ := hx
    refine ⟨v, funext fun i => ?_⟩
    simp [Pi.basisFun_apply, zsmul_eq_mul, Pi.single_apply]
  · rintro ⟨v, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨v, funext fun i => ?_⟩
    simp [Pi.basisFun_apply, zsmul_eq_mul, Pi.single_apply]

/-- **Minkowski's short integer vector lemma**: for any nonsingular real matrix `A ∈ GL_n(ℝ)`
(`n ≥ 1`) and `t > 0` with `|det A| ≤ t ^ n`, there exists `v ∈ ℤⁿ \ {0}` such that
`‖A v‖_∞ ≤ t`. -/
theorem exists_short_int_vec_of_det_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0) {t : ℝ} (ht : 0 < t)
    (hle : |A.det| ≤ t ^ n) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ ∀ i : Fin n, |(A.mulVec fun j => (v j : ℝ)) i| ≤ t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Fin n → ℝ) := inferInstance
  let b := Pi.basisFun ℝ (Fin n)
  let L : AddSubgroup (Fin n → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have fund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have hvolF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of b = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [b, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' A
  have hf_det : LinearMap.det f ≠ 0 := by simpa [f, LinearMap.det_toLin'] using hdet
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearMap.equivOfDetNeZero f hf_det
  let box : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-t) t
  let s : Set (Fin n → ℝ) := e ⁻¹' box
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have hxi := hx i (Set.mem_univ i)
    have hneg : (e (-x)) i = -((e x) i) := by rw [map_neg]; rfl
    rw [hneg]
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hs_conv : Convex ℝ s :=
    (convex_pi fun _ _ => convex_Icc (-t) t).linear_preimage e.toLinearMap
  have hs_cpt : IsCompact s := by
    have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have he_eq : s = e.toContinuousLinearEquiv ⁻¹' box := rfl
    rw [he_eq]
    exact e.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.2 hbox_cpt
  have hvol_box : volume box = ENNReal.ofReal ((2 * t) ^ n) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hvol_s : volume s = ENNReal.ofReal (|A.det|⁻¹ * (2 * t) ^ n) := by
    rw [Measure.addHaar_preimage_linearEquiv, hvol_box]
    have hdet_symm : |LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = |A.det|⁻¹ := by
      rw [LinearEquiv.det_coe_symm, abs_inv]
      congr 1
      change |LinearMap.det f| = |A.det|
      rw [LinearMap.det_toLin']
    rw [hdet_symm, ENNReal.ofReal_mul (by positivity)]
  have hvol_ineq : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) ≤
      volume s := by
    rw [hvolF, one_mul, Module.finrank_fin_fun, hvol_s]
    have h2 : ((2 : ENNReal) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdet_pos : 0 < |A.det| := abs_pos.2 hdet
    have hmul : (2 : ℝ) ^ n * |A.det| ≤ (2 * t) ^ n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    rw [inv_mul_eq_div, le_div_iff₀ hdet_pos]
    exact hmul
  have hL_cnt : Countable L := by
    let φ : (Fin n → ℤ) → L := fun v =>
      ⟨fun i => (v i : ℝ), (mem_zspan_pi_basisFun_iff _).2 ⟨v, rfl⟩⟩
    have hsurj : Function.Surjective φ := fun ⟨x, hx⟩ => by
      obtain ⟨v, hv⟩ := (mem_zspan_pi_basisFun_iff x).1 hx
      exact ⟨v, Subtype.ext hv.symm⟩
    exact hsurj.countable
  have hL_disc : DiscreteTopology L := inferInstance
  obtain ⟨x, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      fund hs_symm hs_conv hs_cpt hvol_ineq
  obtain ⟨v, hv_eq⟩ := (mem_zspan_pi_basisFun_iff (x : Fin n → ℝ)).1 x.property
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx_ne
    apply Subtype.ext
    rw [hv_eq, h0]
    ext i; simp
  refine ⟨v, hv_ne, fun i => ?_⟩
  have hbox_i := hx_mem i (Set.mem_univ i)
  have he_val : e (x : Fin n → ℝ) = A.mulVec (fun j => (v j : ℝ)) := by
    rw [hv_eq]; rfl
  rw [he_val] at hbox_i
  exact abs_le.2 hbox_i

/-! ### Part 3: Dual short vector of a lattice hole (transference by induction on `n`) -/

/-- Explicit transference constant `dualBound n = 2^(n-1) · (n-1)!` for `n ≥ 1`. -/
@[expose] def dualBound : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * (n + 1) * dualBound (n + 1)

lemma dualBound_pos (n : ℕ) : 1 ≤ dualBound n := by
  induction n with
  | zero => simp [dualBound]
  | succ k ih =>
    cases k with
    | zero => simp [dualBound]
    | succ m =>
      simp only [dualBound]
      have : 1 ≤ dualBound (m + 1) := ih
      have : 1 ≤ 2 * (m + 1) := by omega
      nlinarith

private lemma int_matrix_map_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℤ) :
    (U * V).map (Int.cast : ℤ → ℝ) = U.map Int.cast * V.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply]

private lemma int_matrix_map_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma int_matrix_map_mulVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    (U.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (v j : ℝ)) =
      fun i => ((U.mulVec v i : ℤ) : ℝ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma det_ne_zero_of_mulVec_injective {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hinj : Function.Injective B.mulVec) : B.det ≠ 0 := by
  have hker : LinearMap.ker (Matrix.toLin' B) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hinj
  have hbij : Function.Bijective (Matrix.toLin' B) :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hunit : IsUnit (Matrix.toLin' B).det :=
    LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (Matrix.toLin' B) hbij)
  rw [LinearMap.det_toLin'] at hunit
  exact hunit.ne_zero

/-- **Dual short vector of a lattice hole**: if `p₀ + [-r, r]ⁿ` misses the lattice `A(ℤⁿ)`
(`A ∈ GL_n(ℝ)`, `n ≥ 1`, `r > 0`), then there exists a nonzero integer vector `w ∈ ℤⁿ \ {0}`
with `‖(A⁻¹)ᵀ w‖_∞ ≤ dualBound n / r`. -/
theorem exists_dual_short_vec_of_hole :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
      ∀ (p₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      (∀ z : Fin n → ℤ, ∃ i : Fin n, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i|) →
      ∃ w : Fin n → ℤ, w ≠ 0 ∧
        ∀ i : Fin n, |((A⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) i| ≤ (dualBound n : ℝ) / r
  | 0, hn, _, _, _, _, _, _ => by omega
  | 1, _, A, hdet, p₀, r, hr, hhole => by
    have ha_ne : A 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
    let m : ℤ := round (p₀ 0 / A 0 0)
    obtain ⟨i, hi⟩ := hhole (fun _ => m)
    fin_cases i
    have hround : |(p₀ 0 / A 0 0) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (p₀ 0 / A 0 0)
    have hdiff : |(A.mulVec (fun _ => (m : ℝ)) - p₀) 0| =
        |A 0 0| * |(p₀ 0 / A 0 0) - (m : ℝ)| := by
      have h1 : (A.mulVec (fun _ => (m : ℝ)) - p₀) 0 =
          -(A 0 0 * ((p₀ 0 / A 0 0) - (m : ℝ))) := by
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        field_simp [ha_ne]
        ring
      rw [h1, abs_neg, abs_mul]
    change r < |((A.mulVec fun _ => (m : ℝ)) - p₀) 0| at hi
    rw [hdiff] at hi
    have ha_pos : 0 < |A 0 0| := abs_pos.2 ha_ne
    have ha_gt : 2 * r < |A 0 0| := by nlinarith
    have hinv_eq : (A⁻¹) 0 0 = (A 0 0)⁻¹ := by
      have hmul := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
      have h00 := congrFun (congrFun hmul 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
      exact eq_inv_of_mul_eq_one_right h00
    refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, fun i => ?_⟩
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
      Int.cast_one, mul_one, dualBound, Nat.cast_one]
    change |A⁻¹ 0 0| ≤ 1 / r
    rw [hinv_eq, abs_inv]
    have h1 : |A 0 0|⁻¹ ≤ (2 * r)⁻¹ := (inv_le_inv₀ ha_pos (by positivity)).2 ha_gt.le
    have h2 : (2 * r)⁻¹ ≤ 1 / r := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hr (by linarith)
    exact le_trans h1 h2
  | n + 2, _, A, hdet, p₀, r, hr, hhole => by
    have hdet_pos : 0 < |A.det| := abs_pos.2 hdet
    let d : ℝ := ((n + 2 : ℕ) : ℝ)
    have hd_pos : 0 < d := by positivity
    let t : ℝ := |A.det| ^ (1 / d)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet_pos _
    have ht_pow : t ^ (n + 2) = |A.det| := by
      rw [← Real.rpow_natCast t (n + 2)]
      change (|A.det| ^ (1 / d)) ^ d = |A.det|
      rw [← Real.rpow_mul hdet_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    let s : ℝ := t⁻¹
    have hs_pos : 0 < s := inv_pos.2 ht_pos
    by_cases hs_le : s ≤ 2 / r
    · -- Subcase 1: dual lattice already has a short vector of norm ≤ s ≤ 2 / r
      have hdet_dual : (A⁻¹)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_ne_zero hdet
      have hs_pow : |(A⁻¹)ᵀ.det| ≤ s ^ (n + 2) := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_pow,
          ht_pow]
      obtain ⟨w, hw_ne, hw_le⟩ :=
        exists_short_int_vec_of_det_ne_zero (Nat.succ_pos _) (A⁻¹)ᵀ hdet_dual hs_pos hs_pow
      refine ⟨w, hw_ne, fun i => le_trans (hw_le i) (le_trans hs_le ?_)⟩
      have hdb : (2 : ℝ) ≤ (dualBound (n + 2) : ℝ) := by
        have h1 : 1 ≤ dualBound (n + 1) := dualBound_pos (n + 1)
        have h2 : 2 ≤ dualBound (n + 2) := by simp only [dualBound]; nlinarith
        exact_mod_cast h2
      exact div_le_div_of_nonneg_right hdb hr.le
    · -- Subcase 2: primal lattice has a short primitive vector of norm < r / 2
      push Not at hs_le
      have ht_lt : t < r / 2 := by
        have h1 : s⁻¹ < (2 / r)⁻¹ := (inv_lt_inv₀ hs_pos (by positivity)).2 hs_le
        simpa [s, inv_div] using h1
      obtain ⟨v₀, hv₀_ne, hv₀_le⟩ :=
        exists_short_int_vec_of_det_ne_zero (Nat.succ_pos _) A hdet ht_pos ht_pow.ge
      obtain ⟨g, v, hg_pos, hv_prim, hv₀_eq⟩ := exists_primitive_factor hv₀_ne
      have hv_le : ∀ i : Fin (n + 2), |(A.mulVec fun j => (v j : ℝ)) i| < r / 2 := by
        intro i
        have h1 : (A.mulVec fun j => (v₀ j : ℝ)) i =
            (g : ℝ) * (A.mulVec fun j => (v j : ℝ)) i := by
          simp only [Matrix.mulVec, dotProduct, hv₀_eq, Int.cast_mul, Int.cast_natCast,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have h2 := hv₀_le i
        rw [h1, abs_mul, Nat.abs_cast] at h2
        have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
        have h3 : |(A.mulVec fun j => (v j : ℝ)) i| ≤ t := by
          have : 1 * |(A.mulVec fun j => (v j : ℝ)) i| ≤
              (g : ℝ) * |(A.mulVec fun j => (v j : ℝ)) i| :=
            mul_le_mul_of_nonneg_right hg_r (abs_nonneg _)
          linarith
        exact lt_of_le_of_lt h3 ht_lt
      -- Complete `v` to a unimodular matrix `U ∈ GL_{n+2}(ℤ)`
      obtain ⟨U, hU_unit, hU_col⟩ :=
        exists_unimodular_with_first_col (n + 2) (Nat.succ_pos _) v hv_prim
      let Uinv : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ := U.det • U.adjugate
      have hU_inv := intMatrix_mul_inv hU_unit
      let Ur : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := U.map Int.cast
      let Uinvr : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Uinv.map Int.cast
      have hUr_inv1 : Ur * Uinvr = 1 := by
        rw [← int_matrix_map_mul, hU_inv.1, int_matrix_map_one]
      have hUr_inv2 : Uinvr * Ur = 1 := by
        rw [← int_matrix_map_mul, hU_inv.2, int_matrix_map_one]
      let A' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := A * Ur
      have hUr_det : Ur.det ≠ 0 := by
        have h1 : Ur.det * Uinvr.det = 1 := by rw [← Matrix.det_mul, hUr_inv1, Matrix.det_one]
        exact left_ne_zero_of_mul_eq_one h1
      have hA'_det : A'.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdet hUr_det
      have hA'_inv : A'⁻¹ = Uinvr * A⁻¹ := by
        have hmul : A' * (Uinvr * A⁻¹) = 1 := by
          calc A * Ur * (Uinvr * A⁻¹) = A * ((Ur * Uinvr) * A⁻¹) := by simp [Matrix.mul_assoc]
            _ = A * A⁻¹ := by rw [hUr_inv1, Matrix.one_mul]
            _ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
        exact Matrix.inv_eq_right_inv hmul
      let u : Fin (n + 2) → ℝ := fun i => A' i 0
      have hU_col0 : ∀ j : Fin (n + 2), U j 0 = v j := hU_col
      have hu_eq : u = A.mulVec (fun j => (v j : ℝ)) := by
        ext i
        simp only [u, A', Matrix.mul_apply, Matrix.mulVec, dotProduct, Ur, Matrix.map_apply,
          hU_col0]
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply hv₀_ne
          ext j; simp [hv₀_eq j, hv0]
        have hA_inj : A.mulVec (fun j => (v j : ℝ)) = A.mulVec 0 := by
          rw [← hu_eq, hu0, Matrix.mulVec_zero]
        have hveq : (fun j => (v j : ℝ)) = (0 : Fin (n + 2) → ℝ) := by
          have := congrArg A⁻¹.mulVec hA_inj
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)]
            using this
        apply hv_ne
        ext j
        have hj : (v j : ℝ) = 0 := congrFun hveq j
        exact Int.cast_eq_zero.1 hj
      -- Pick coordinate `i₀` maximizing `|u i|`
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (n + 2))) (fun i => |u i|)
          ⟨0, Finset.mem_univ 0⟩
      have hu_i₀_pos : 0 < |u i₀| := by
        by_contra hle0
        apply hu_ne
        ext i
        have hi_le : |u i| ≤ 0 := le_trans (hi₀_max i (Finset.mem_univ i)) (not_lt.1 hle0)
        exact abs_nonpos_iff.1 hi_le
      have hu_i₀_ne : u i₀ ≠ 0 := abs_pos.1 hu_i₀_pos
      have hu_i₀_lt : |u i₀| < r / 2 := by rw [hu_eq]; exact hv_le i₀
      have hratio_le : ∀ k : Fin (n + 1), |u (i₀.succAbove k) / u i₀| ≤ 1 := fun k => by
        rw [abs_div, div_le_one hu_i₀_pos]
        exact hi₀_max (i₀.succAbove k) (Finset.mem_univ _)
      -- Projection `π : ℝ^{n+2} → ℝ^{n+1}` killing `u`
      let π : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun x k =>
        x (i₀.succAbove k) - (u (i₀.succAbove k) / u i₀) * x i₀
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun k j => π (fun i => A' i j.succ) k
      have hπ_lin : ∀ (z : Fin (n + 1) → ℝ),
          B.mulVec z = π (A'.mulVec (Fin.cons 0 z)) := by
        intro z
        ext k
        have hRHS : (A'.mulVec (Fin.cons 0 z)) =
            fun i => ∑ j : Fin (n + 1), A' i j.succ * z j := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            mul_zero, zero_add]
        rw [hRHS]
        simp only [B, π, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      have hB_det : B.det ≠ 0 := by
        refine det_ne_zero_of_mulVec_injective fun z₁ z₂ hz => ?_
        have hz0 : B.mulVec (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
        rw [hπ_lin] at hz0
        let x := A'.mulVec (Fin.cons 0 (z₁ - z₂))
        let lam : ℝ := x i₀ / u i₀
        have hx_eq : x = lam • u := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp only [Pi.smul_apply, smul_eq_mul, lam]; field_simp [hu_i₀_ne]
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
            have hk := congrFun hz0 k
            simp only [π, Pi.zero_apply] at hk
            simp only [Pi.smul_apply, smul_eq_mul, lam]
            have : x (i₀.succAbove k) = (u (i₀.succAbove k) / u i₀) * x i₀ := sub_eq_zero.1 hk
            rw [this]; ring
        have hAu : A'.mulVec (Fin.cons (α := fun _ => ℝ) lam (fun _ => 0)) = lam • u := by
          ext i
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, mul_comm]
        have heq_in : A'.mulVec (Fin.cons (α := fun _ => ℝ) 0 (z₁ - z₂)) =
            A'.mulVec (Fin.cons (α := fun _ => ℝ) lam (fun _ => 0)) :=
          hx_eq.trans hAu.symm
        have hcons : Fin.cons (α := fun _ => ℝ) 0 (z₁ - z₂) =
            Fin.cons (α := fun _ => ℝ) lam (fun _ => 0) := by
          have := congrArg A'⁻¹.mulVec heq_in
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A' (isUnit_iff_ne_zero.2 hA'_det)]
            using this
        ext j
        have hj := congrFun hcons j.succ
        simp only [Fin.cons_succ, Pi.sub_apply] at hj
        linarith
      -- Hole condition for `(B, π p₀, r / 2)`
      have hhole_B : ∀ z_bar : Fin (n + 1) → ℤ,
          ∃ k : Fin (n + 1), r / 2 < |(B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k| := by
        intro z_bar
        let x : Fin (n + 2) → ℝ := A'.mulVec (Fin.cons 0 (fun j => (z_bar j : ℝ))) - p₀
        let m : ℤ := round (-x i₀ / u i₀)
        have hround : |(-x i₀ / u i₀) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hxi₀ : |x i₀ + (m : ℝ) * u i₀| ≤ |u i₀| / 2 := by
          have h1 : x i₀ + (m : ℝ) * u i₀ = -(u i₀ * ((-x i₀ / u i₀) - (m : ℝ))) := by
            field_simp [hu_i₀_ne]; ring
          rw [h1, abs_neg, abs_mul]
          calc |u i₀| * |(-x i₀ / u i₀) - (m : ℝ)|
              ≤ |u i₀| * (1 / 2) := mul_le_mul_of_nonneg_left hround (abs_nonneg _)
            _ = |u i₀| / 2 := by ring
        let z : Fin (n + 2) → ℤ := Fin.cons m z_bar
        let z_orig : Fin (n + 2) → ℤ := U.mulVec z
        obtain ⟨i, hi⟩ := hhole z_orig
        have hAz_eq : A.mulVec (fun j => (z_orig j : ℝ)) - p₀ = x + (m : ℝ) • u := by
          have h1 : A.mulVec (fun j => (z_orig j : ℝ)) = A'.mulVec (fun j => (z j : ℝ)) := by
            rw [show (fun j => (z_orig j : ℝ)) = Ur.mulVec (fun j => (z j : ℝ)) from
                (int_matrix_map_mulVec U z).symm,
              Matrix.mulVec_mulVec]
          rw [h1]
          ext l
          simp only [x, z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            u, mul_zero, zero_add]
          ring
        rw [hAz_eq] at hi
        have hi_ne : i ≠ i₀ := by
          intro heq
          subst heq
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
          linarith
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi_ne
        refine ⟨k, ?_⟩
        have hcoord : (x + (m : ℝ) • u) (i₀.succAbove k) =
            (B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k +
              (u (i₀.succAbove k) / u i₀) * (x i₀ + (m : ℝ) * u i₀) := by
          have hBk : (B.mulVec (fun j => (z_bar j : ℝ))) k =
              π (A'.mulVec (Fin.cons 0 (fun j => (z_bar j : ℝ)))) k := congrFun (hπ_lin _) k
          rw [Pi.sub_apply, hBk]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, π, x, Pi.sub_apply]
          field_simp [hu_i₀_ne]
          ring
        rw [hcoord] at hi
        have htri := abs_add_le ((B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k)
          ((u (i₀.succAbove k) / u i₀) * (x i₀ + (m : ℝ) * u i₀))
        have hterm : |(u (i₀.succAbove k) / u i₀) * (x i₀ + (m : ℝ) * u i₀)| < r / 4 := by
          rw [abs_mul]
          calc |u (i₀.succAbove k) / u i₀| * |x i₀ + (m : ℝ) * u i₀|
              ≤ 1 * (|u i₀| / 2) := mul_le_mul (hratio_le k) hxi₀ (abs_nonneg _) zero_le_one
            _ < r / 4 := by linarith
        linarith
      -- Apply IH in dimension `n + 1`
      obtain ⟨w_bar, hw_bar_ne, hw_bar_le⟩ :=
        exists_dual_short_vec_of_hole (n + 1) (Nat.succ_pos n) B hB_det (π p₀) (r / 2)
          (by positivity) hhole_B
      let y_bar : Fin (n + 1) → ℝ := (B⁻¹)ᵀ.mulVec (fun j => (w_bar j : ℝ))
      have hBy_bar : Bᵀ.mulVec y_bar = fun j => (w_bar j : ℝ) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB_det), Matrix.transpose_one,
          Matrix.one_mulVec]
      -- Lift `y_bar` to `y : Fin (n + 2) → ℝ` orthogonal to `u`
      let y : Fin (n + 2) → ℝ := fun i =>
        if h : i = i₀ then -∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k
        else y_bar (Classical.choose (Fin.exists_succAbove_eq h))
      have hy_i₀ : y i₀ = -∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k := by
        simp [y]
      have hy_succ : ∀ k : Fin (n + 1), y (i₀.succAbove k) = y_bar k := fun k => by
        have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
        simp only [y, dite_eq_right hne]
        have hch := Classical.choose_spec (Fin.exists_succAbove_eq hne)
        have hk_eq : Classical.choose (Fin.exists_succAbove_eq hne) = k :=
          Fin.succAbove_right_injective hch
        rw [hk_eq]
      let w' : Fin (n + 2) → ℤ := Fin.cons 0 w_bar
      have hA'y : A'ᵀ.mulVec y = fun j => (w' j : ℝ) := by
        ext j
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀]
        simp only [Matrix.transpose_apply, hy_i₀, hy_succ]
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [w', Fin.cons_zero, Int.cast_zero]
          change u i₀ * (-∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k) +
            ∑ k : Fin (n + 1), u (i₀.succAbove k) * y_bar k = 0
          rw [mul_neg, Finset.mul_sum]
          have hterm : ∀ k : Fin (n + 1),
              u i₀ * ((u (i₀.succAbove k) / u i₀) * y_bar k) = u (i₀.succAbove k) * y_bar k :=
            fun k => by field_simp [hu_i₀_ne]
          simp_rw [hterm]
          ring
        · simp only [w', Fin.cons_succ]
          have hBj := congrFun hBy_bar j'
          rw [Matrix.mulVec, dotProduct] at hBj
          rw [← hBj]
          simp only [Matrix.transpose_apply, B, Matrix.of_apply, π, sub_mul,
            Finset.sum_sub_distrib]
          rw [mul_neg, Finset.mul_sum, neg_add_eq_sub]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
      have hy_eq : (A'⁻¹)ᵀ.mulVec (fun j => (w' j : ℝ)) = y := by
        rw [← hA'y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.mul_nonsing_inv A' (isUnit_iff_ne_zero.2 hA'_det), Matrix.transpose_one,
          Matrix.one_mulVec]
      -- Transform `w'` back via `Uinvᵀ`
      let w : Fin (n + 2) → ℤ := Uinvᵀ.mulVec w'
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hw'0 : w' = 0 := by
          have := congrArg Uᵀ.mulVec hw0
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hU_inv.2, Matrix.transpose_one,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        apply hw_bar_ne
        ext j
        have := congrFun hw'0 j.succ
        simpa [w'] using this
      have hAw_eq : (A⁻¹)ᵀ.mulVec (fun j => (w j : ℝ)) = y := by
        have hw_cast : (fun j => (w j : ℝ)) = Uinvrᵀ.mulVec (fun j => (w' j : ℝ)) := by
          have h1 := int_matrix_map_mulVec Uinvᵀ w'
          have hmapT : Uinvᵀ.map (Int.cast : ℤ → ℝ) = Uinvrᵀ := rfl
          rw [hmapT] at h1
          exact h1.symm
        rw [hw_cast, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hA'_inv, hy_eq]
      refine ⟨w, hw_ne, fun i => ?_⟩
      rw [hAw_eq]
      have hbound_k : ∀ k : Fin (n + 1), |y_bar k| ≤ 2 * (dualBound (n + 1) : ℝ) / r := fun k => by
        have h := hw_bar_le k
        calc |y_bar k| ≤ (dualBound (n + 1) : ℝ) / (r / 2) := h
          _ = 2 * (dualBound (n + 1) : ℝ) / r := by ring
      have hdb_eq : (dualBound (n + 2) : ℝ) / r =
          ((n + 1 : ℕ) : ℝ) * (2 * (dualBound (n + 1) : ℝ) / r) := by
        simp only [dualBound, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hdb_eq]
      by_cases hi : i = i₀
      · rw [hi, hy_i₀, abs_neg]
        calc |∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k|
            ≤ ∑ k : Fin (n + 1), |(u (i₀.succAbove k) / u i₀) * y_bar k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin (n + 1), (2 * (dualBound (n + 1) : ℝ) / r) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              calc |u (i₀.succAbove k) / u i₀| * |y_bar k|
                  ≤ 1 * (2 * (dualBound (n + 1) : ℝ) / r) :=
                    mul_le_mul (hratio_le k) (hbound_k k) (abs_nonneg _) zero_le_one
                _ = 2 * (dualBound (n + 1) : ℝ) / r := one_mul _
          _ = ((n + 1 : ℕ) : ℝ) * (2 * (dualBound (n + 1) : ℝ) / r) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [hy_succ k]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        calc |y_bar k| ≤ 1 * (2 * (dualBound (n + 1) : ℝ) / r) := by rw [one_mul]; exact hbound_k k
          _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * (dualBound (n + 1) : ℝ) / r) :=
              mul_le_mul_of_nonneg_right hn1 (by positivity)

/-! ### Part 4: Maximum-volume simplex sandwich and Khinchin's Flatness Theorem -/

/-- Explicit flatness constant `flatnessConst n = 2 * n^2 * (n + 1) * dualBound n`. -/
@[expose] def flatnessConst (n : ℕ) : ℕ :=
  2 * n * n * (n + 1) * dualBound n

/-- Thickening a lattice-free nonempty compact convex set `K` by a small `δ > 0` yields a
full-dimensional lattice-free compact convex set containing `K`. -/
private lemma exists_fullDim_thickening {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hK_free : K ∩ intLattice n = ∅) :
    ∃ (K' : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) (δ : ℝ),
      0 < δ ∧ K ⊆ K' ∧ IsCompact K' ∧ Convex ℝ K' ∧ K' ∩ intLattice n = ∅ ∧
      (∀ u : Fin n → ℝ, (∀ i, |u i| ≤ δ) → x₀ + u ∈ K') := by
  have hZ_closed : IsClosed (intLattice n) := isClosed_intLattice n
  have hZ_ne : (intLattice n).Nonempty := ⟨0, fun _ => ⟨0, by simp⟩⟩
  have hcont : ContinuousOn (fun x : Fin n → ℝ => Metric.infDist x (intLattice n)) K :=
    (Metric.continuous_infDist_pt (intLattice n)).continuousOn
  obtain ⟨xm, hxm_mem, hxm_min⟩ := hK_cpt.exists_isMinOn hK_ne hcont
  have hδ0_pos : 0 < Metric.infDist xm (intLattice n) := by
    have hnot : xm ∉ intLattice n := fun h => by
      have : xm ∈ (∅ : Set (Fin n → ℝ)) := hK_free ▸ ⟨hxm_mem, h⟩
      exact this
    exact (hZ_closed.notMem_iff_infDist_pos hZ_ne).1 hnot
  let δ : ℝ := Metric.infDist xm (intLattice n) / 2
  have hδ_pos : 0 < δ := by positivity
  let B : Set (Fin n → ℝ) := Metric.closedBall 0 δ
  let K' : Set (Fin n → ℝ) := (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) '' (K ×ˢ B)
  have hK'_eq : K' = K + B := by
    ext x
    simp only [K', Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_add]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
      fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩
  have hK_sub : K ⊆ K' := fun x hx =>
    ⟨(x, 0), ⟨hx, Metric.mem_closedBall_self hδ_pos.le⟩, add_zero x⟩
  have hK'_cpt : IsCompact K' :=
    (hK_cpt.prod (isCompact_closedBall 0 δ)).image continuous_add
  have hK'_conv : Convex ℝ K' := by
    rw [hK'_eq]
    exact hK_conv.add (convex_closedBall 0 δ)
  have hK'_free : K' ∩ intLattice n = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨⟨y, u⟩, ⟨hyK, huB⟩, rfl⟩ hxZ
    have hdist : dist y (y + u) ≤ δ := by
      have h1 : dist y (y + u) = dist 0 u := by simp [dist_eq_norm]
      rw [h1, dist_comm]
      exact Metric.mem_closedBall.1 huB
    have hinf_le : Metric.infDist y (intLattice n) ≤ δ :=
      le_trans (Metric.infDist_le_dist_of_mem hxZ) hdist
    have hinf_ge : Metric.infDist xm (intLattice n) ≤ Metric.infDist y (intLattice n) :=
      hxm_min hyK
    dsimp only [δ] at hinf_le
    linarith
  refine ⟨K', xm, δ, hδ_pos, hK_sub, hK'_cpt, hK'_conv, hK'_free, fun u hu => ?_⟩
  refine ⟨(xm, u), ⟨hxm_mem, ?_⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ_pos.le]
  intro i
  simpa [Real.dist_eq] using hu i

/-- **Khinchin's Flatness Theorem**: For every dimension `n ≥ 1` and every compact convex set
`K ⊆ ℝⁿ` disjoint from `ℤⁿ`, there exists a nonzero integer vector `w ∈ ℤⁿ \ {0}` such that
`⟨w, x⟩ - ⟨w, y⟩ ≤ flatnessConst n` for all `x, y ∈ K`. -/
theorem khinchin_flatness {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_free : K ∩ intLattice n = ∅) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧
      ∀ x ∈ K, ∀ y ∈ K,
        (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y ≤ (flatnessConst n : ℝ) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨K', x₀, δ, hδ_pos, hK_sub, hK'_cpt, hK'_conv, hK'_free, hball⟩ :=
      exists_fullDim_thickening hK_cpt hK_conv hK_ne hK_free
    -- Maximize `|det M(v)|` over all `(n+1)`-tuples `v : Fin (n+1) → K'`
    let S : Set (Fin (n + 1) → Fin n → ℝ) := Set.univ.pi fun _ => K'
    have hS_cpt : IsCompact S := isCompact_univ_pi fun _ => hK'_cpt
    let Mof : (Fin (n + 1) → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun v =>
      Matrix.of fun i j => v j.succ i - v 0 i
    let F : (Fin (n + 1) → Fin n → ℝ) → ℝ := fun v => |(Mof v).det|
    have hF_cont : Continuous F := by
      have hM_cont : Continuous Mof := by
        change Continuous (fun (v : Fin (n + 1) → Fin n → ℝ) (i j : Fin n) =>
          v j.succ i - v 0 i)
        fun_prop
      exact continuous_abs.comp (continuous_id.matrix_det.comp hM_cont)
    let v_init : Fin (n + 1) → Fin n → ℝ :=
      Fin.cons x₀ (fun j => x₀ + Pi.single j δ)
    have hv_init_mem : v_init ∈ S := by
      intro k _
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [v_init] using hball 0 (fun i => by simp [hδ_pos.le])
      · refine hball (Pi.single j δ) fun i => ?_
        by_cases hij : i = j
        · subst hij; simp [abs_of_pos hδ_pos]
        · simp [Pi.single_eq_of_ne hij, hδ_pos.le]
    have hF_init : F v_init = δ ^ n := by
      have hM_init : Mof v_init = Matrix.diagonal (fun _ : Fin n => δ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Mof, v_init]
        · simp [Mof, v_init, hij]
      rw [show F v_init = |(Mof v_init).det| from rfl, hM_init, Matrix.det_diagonal,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos (pow_pos hδ_pos n)]
    obtain ⟨v, hv_mem, hv_max⟩ := hS_cpt.exists_isMaxOn ⟨v_init, hv_init_mem⟩ hF_cont.continuousOn
    let M : Matrix (Fin n) (Fin n) ℝ := Mof v
    have hM_det_pos : 0 < |M.det| := by
      have hle : δ ^ n ≤ |M.det| := hF_init ▸ hv_max hv_init_mem
      exact lt_of_lt_of_le (pow_pos hδ_pos n) hle
    have hM_det : M.det ≠ 0 := abs_pos.1 hM_det_pos
    have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)
    have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM_det)
    -- Pullback `K'' := {y | v 0 + M y ∈ K'}`: outer bound `‖y‖_∞ ≤ 1` and inner box `b + [-r, r]ⁿ`
    have houter : ∀ x ∈ K', ∀ k : Fin n, |(M⁻¹.mulVec (x - v 0)) k| ≤ 1 := by
      intro x hx k
      let y : Fin n → ℝ := M⁻¹.mulVec (x - v 0)
      have hMy : M.mulVec y = x - v 0 := by
        rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      let v' : Fin (n + 1) → Fin n → ℝ := Function.update v k.succ x
      have hv'_mem : v' ∈ S := by
        intro j _
        by_cases hjk : j = k.succ
        · subst hjk; simpa [v'] using hx
        · simpa [v', Function.update_of_ne hjk] using hv_mem j (Set.mem_univ j)
      have hM'_eq : Mof v' = M * Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) k y := by
        ext i j
        by_cases hjk : j = k
        · subst hjk
          have hcol : (M * Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) j y) i j =
              (M.mulVec y) i := by
            simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
          rw [hcol, hMy]
          simp [Mof, v', Function.update_of_ne (Fin.succ_ne_zero _).symm]
        · have hcol : (M * Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) k y) i j = M i j := by
            simp [Matrix.mul_apply, Matrix.updateCol_ne hjk, Matrix.one_apply]
          rw [hcol]
          have hne : j.succ ≠ k.succ := fun h => hjk (Fin.succ_inj.1 h)
          simp [Mof, M, v', Function.update_of_ne hne,
            Function.update_of_ne (Fin.succ_ne_zero _).symm]
      have hdet_upd : (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) k y).det = y k := by
        rw [Matrix.det_apply]
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
        · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq]
          rw [Finset.prod_eq_single k]
          · simp
          · intro j _ hjk
            simp [Matrix.updateCol_ne hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro σ _ hσ
          have hex : ∃ j : Fin n, j ≠ k ∧ σ j ≠ j := by
            by_contra hall
            push Not at hall
            apply hσ
            refine Equiv.ext fun j => ?_
            change σ j = j
            by_cases hjk : j = k
            · subst hjk
              by_contra hne
              have h1 := hall (σ j) hne
              exact hne (σ.injective h1)
            · exact hall j hjk
          obtain ⟨j, hjk, hσj⟩ := hex
          have hprod0 : ∏ i : Fin n,
              Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) k y (σ i) i = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            simp [Matrix.updateCol_ne hjk, hσj]
          simp [hprod0]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      have hF' : F v' = |M.det| * |y k| := by
        change |(Mof v').det| = _
        rw [hM'_eq, Matrix.det_mul, hdet_upd, abs_mul]
      have hle : |M.det| * |y k| ≤ |M.det| := hF' ▸ hv_max hv'_mem
      nlinarith
    -- Inner containment: barycenter `b` and radius `r = 1 / (n * (n + 1))`
    let b : Fin n → ℝ := fun _ => 1 / ((n + 1 : ℕ) : ℝ)
    let r : ℝ := 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have hinner : ∀ u : Fin n → ℝ, (∀ j, |u j| ≤ r) →
        v 0 + M.mulVec (b + u) ∈ K' := by
      intro u hu
      let w0 : ℝ := 1 - ∑ j : Fin n, (b j + u j)
      have hw_nonneg : ∀ j : Fin n, 0 ≤ b j + u j := fun j => by
        have hle := (abs_le.1 (hu j)).1
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hr_le : r ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
          dsimp [r]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        dsimp [b]
        linarith
      have hsum_le : ∑ j : Fin n, (b j + u j) ≤ 1 := by
        have h1 : ∀ j : Fin n, b j + u j ≤ 1 / ((n + 1 : ℕ) : ℝ) + r := fun j => by
          have := (abs_le.1 (hu j)).2; dsimp [b]; linarith
        calc ∑ j : Fin n, (b j + u j)
            ≤ ∑ _j : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + r) := Finset.sum_le_sum fun j _ => h1 j
          _ = (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) + r) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 1 := by
              have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
              have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              dsimp [r]
              field_simp [hn_ne, hn1_ne]
              push_cast; ring
      have hw0_nonneg : 0 ≤ w0 := by dsimp [w0]; linarith
      let wts : Fin (n + 1) → ℝ := Fin.cons w0 (fun j => b j + u j)
      have hwts_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ wts k := fun k _ =>
        Fin.cases hw0_nonneg hw_nonneg k
      have hwts_sum : ∑ k : Fin (n + 1), wts k = 1 := by
        rw [Fin.sum_univ_succ]; simp [wts, w0]
      have hcomb_mem : Finset.univ.centerMass wts v ∈ K' :=
        hK'_conv.centerMass_mem hwts_nonneg (by rw [hwts_sum]; norm_num)
          (fun k _ => hv_mem k (Set.mem_univ k))
      have hcomb_eq : Finset.univ.centerMass wts v = v 0 + M.mulVec (b + u) := by
        rw [Finset.centerMass, hwts_sum, inv_one, one_smul, Fin.sum_univ_succ]
        ext i
        simp only [wts, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, Matrix.mulVec, dotProduct, M, Mof, Matrix.of_apply, w0]
        rw [sub_mul, one_mul, Finset.sum_mul]
        have : ∑ j : Fin n, (v j.succ i - v 0 i) * (b j + u j) =
            (∑ j : Fin n, (b j + u j) * v j.succ i) -
            (∑ j : Fin n, (b j + u j) * v 0 i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rwa [← hcomb_eq]
    -- Apply `exists_dual_short_vec_of_hole` to `A = M⁻¹`, `p₀ = M⁻¹ (v 0) + b`, `r`
    let A : Matrix (Fin n) (Fin n) ℝ := M⁻¹
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hM_det
    let p₀ : Fin n → ℝ := A.mulVec (v 0) + b
    have hhole : ∀ z : Fin n → ℤ, ∃ i : Fin n, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i| := by
      intro z
      by_contra hall
      push Not at hall
      let u : Fin n → ℝ := A.mulVec (fun j => (z j : ℝ)) - p₀
      have hmemK' : v 0 + M.mulVec (b + u) ∈ K' := hinner u hall
      have hpt : v 0 + M.mulVec (b + u) = fun j => (z j : ℝ) := by
        have hbu : b + u = A.mulVec ((fun j => (z j : ℝ)) - v 0) := by
          dsimp [u, p₀]; rw [Matrix.mulVec_sub]; ext i; simp; ring
        rw [hbu, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
        ext i; simp
      rw [hpt] at hmemK'
      have hmemZ : (fun j => (z j : ℝ)) ∈ intLattice n := fun j => ⟨z j, rfl⟩
      have : (fun j => (z j : ℝ)) ∈ (∅ : Set (Fin n → ℝ)) := hK'_free ▸ ⟨hmemK', hmemZ⟩
      exact this
    obtain ⟨w, hw_ne, hw_le⟩ := exists_dual_short_vec_of_hole n hn A hA_det p₀ r hr_pos hhole
    have hAinv_eq : A⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)
    rw [hAinv_eq] at hw_le
    refine ⟨w, hw_ne, fun x hx y hy => ?_⟩
    have hx' : x ∈ K' := hK_sub hx
    have hy' : y ∈ K' := hK_sub hy
    let ux : Fin n → ℝ := M⁻¹.mulVec (x - v 0)
    let uy : Fin n → ℝ := M⁻¹.mulVec (y - v 0)
    have hdiff : x - y = M.mulVec (ux - uy) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_mul_inv,
        Matrix.one_mulVec, Matrix.one_mulVec]
      ext i; simp
    have hdot_eq : (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y =
        (Mᵀ.mulVec (fun i => (w i : ℝ))) ⬝ᵥ (ux - uy) := by
      rw [← dotProduct_sub, hdiff]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hdot_eq]
    have hcoord_le : ∀ i : Fin n,
        (Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i ≤
          2 * (dualBound n : ℝ) / r := fun i => by
      have h1 : |(ux - uy) i| ≤ 2 := by
        calc |(ux - uy) i| = |ux i - uy i| := rfl
          _ ≤ |ux i| + |uy i| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (houter x hx' i) (houter y hy' i)
          _ = 2 := by norm_num
      have h2 := hw_le i
      calc (Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i
          ≤ |(Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i| := le_abs_self _
        _ = |(Mᵀ.mulVec (fun j => (w j : ℝ))) i| * |(ux - uy) i| := abs_mul _ _
        _ ≤ ((dualBound n : ℝ) / r) * 2 :=
            mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = 2 * (dualBound n : ℝ) / r := by ring
    calc (Mᵀ.mulVec (fun i => (w i : ℝ))) ⬝ᵥ (ux - uy)
        = ∑ i : Fin n, (Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i := rfl
      _ ≤ ∑ _i : Fin n, (2 * (dualBound n : ℝ) / r) :=
          Finset.sum_le_sum fun i _ => hcoord_le i
      _ = (n : ℝ) * (2 * (dualBound n : ℝ) / r) := by simp
      _ = (flatnessConst n : ℝ) := by
          simp only [flatnessConst, r, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          field_simp
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, fun _ hx => hx.elim⟩
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this

end Cslib.Geometry
