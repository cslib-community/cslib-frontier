/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

import CslibFrontier.Foundations.Analysis.Lattice.Minimum
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Khinchin's Flatness Theorem

This module gives a self-contained classical existence proof of Khinchin's flatness theorem
([Khinchin1948]; inspected secondary formulation in [CodenottiHallHofscheier2021, Section 1]):
every compact convex set `K ⊆ ℝⁿ` (`n ≥ 1`) disjoint from the standard integer lattice `ℤⁿ` admits
a nonzero integer direction `w ∈ ℤⁿ \ {0}` along which `K` has lattice width at most an explicit
dimension-only constant `flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`.

The proof combines:
1. unimodular completion of primitive integer vectors to `GL_n(ℤ)` by induction on dimension;
2. Minkowski's first theorem in the supremum norm
   (`ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow`);
3. an inductive primal–dual transference bound for lattice holes in `A(ℤⁿ)` (`A ∈ GL_n(ℝ)`); and
4. a maximum-volume simplex sandwich after thickening nonempty `K` to a full-dimensional
   lattice-free compact convex set.

## Scope and comparison with the literature

* **Bound scale.** `flatnessConst n` is an explicit elementary dimension-only bound that grows
  factorially in `n` (`2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`), sufficient for fixed-dimension
  flatness applications but far larger than modern polynomial and near-linear bounds; compare
  [ReisRothvoss2023, Corollary 9], which under the same lattice-free condition `K ∩ ℤⁿ = ∅` for
  convex bodies `K ⊆ ℝⁿ` bounds the number of intersecting integer hyperplanes `⟨c, x⟩ = δ`
  (`δ ∈ ℤ`) by `O(n log² (2n))`.
* **Compact convex sets.** Unlike formulations restricted to convex bodies (compact convex sets
  with nonempty interior), `khinchin_flatness` applies to every compact convex set `K ⊆ ℝⁿ`
  disjoint from `ℤⁿ` in positive dimension `n ≥ 1`, including empty and lower-dimensional compact
  convex sets.
* **Classical proof.** The proof is non-constructive: it relies on classical choice, compactness
  extrema, and Minkowski's theorem, and uses only standard Lean axioms.

## Main definitions

* `Cslib.Geometry.intLattice`: the standard integer lattice `ℤⁿ` embedded in `ℝⁿ`.
* `Cslib.Geometry.flatnessConst`: explicit dimension-only flatness bound
  `2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`.

## Main results

* `Cslib.Geometry.khinchin_flatness`: Khinchin's flatness theorem for compact convex lattice-free
  sets in `ℝⁿ` (`n ≥ 1`).

## References

* [A. Ya. Khinchin, *A quantitative formulation of the approximation theory of
  Kronecker*][Khinchin1948] (Izv. Akad. Nauk SSSR Ser. Mat. 12(2), 113–122, 1948).
* [G. Codenotti, T. Hall, and J. Hofscheier, *Generalised Flatness Constants: A Framework Applied
  in Dimension 2*][CodenottiHallHofscheier2021], Section 1 (arXiv:2110.02770v1, p. 1).
* [V. Reis and T. Rothvoss, *The Subspace Flatness Conjecture and Faster Integer
  Programming*][ReisRothvoss2023], Corollary 9.
-/

public section

namespace Cslib.Geometry

open Set MeasureTheory
open scoped Matrix Pointwise

/-- The standard integer lattice `ℤⁿ` embedded in `ℝⁿ`. -/
@[expose] def intLattice (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, ∃ k : ℤ, x i = (k : ℝ)}

/-- Explicit flatness constant `flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`. -/
@[expose] def flatnessConst (n : ℕ) : ℕ :=
  2 * n ^ 2 * (n + 1) * 2 ^ (n - 1) * (n - 1).factorial

private lemma isClosed_intLattice (n : ℕ) : IsClosed (intLattice n) := by
  have heq : intLattice n = Set.univ.pi fun _ : Fin n => Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [intLattice, Set.mem_pi, eq_comm]
  rw [heq]
  exact isClosed_set_pi fun _ _ => Int.isClosedEmbedding_coe_real.isClosed_range

/-! ### Part 1: Primitive integer vectors and unimodular completion -/

/-- An integer vector `v : Fin n → ℤ` is primitive if the gcd of its entries' absolute values
is `1`. -/
private def IsPrimitiveIntVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  Finset.univ.gcd (fun i => (v i).natAbs) = 1

/-- Dividing a vector by its positive entry gcd yields a primitive vector. -/
private lemma isPrimitive_div_gcd {n : ℕ} (v : Fin n → ℤ)
    (hg : 1 ≤ Finset.univ.gcd fun i => (v i).natAbs) :
    let g := Finset.univ.gcd fun i => (v i).natAbs
    IsPrimitiveIntVec (fun i => v i / (g : ℤ)) ∧ ∀ i, v i = (g : ℤ) * (v i / (g : ℤ)) := by
  intro g
  have hdvd : ∀ i, (g : ℤ) ∣ v i := fun i =>
    Int.natCast_dvd.2 (Finset.gcd_dvd (Finset.mem_univ i))
  have hmul : ∀ i, v i = (g : ℤ) * (v i / (g : ℤ)) := fun i =>
    (Int.mul_ediv_cancel' (hdvd i)).symm
  refine ⟨?_, hmul⟩
  have hmul_abs : ∀ i, (v i).natAbs = g * (v i / (g : ℤ)).natAbs := fun i => by
    conv_lhs => rw [hmul i]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hg_eq : g * 1 = g * Finset.univ.gcd (fun i => (v i / (g : ℤ)).natAbs) := by
    rw [mul_one]
    change Finset.univ.gcd (fun i => (v i).natAbs) = _
    simp_rw [hmul_abs]
    rw [Finset.gcd_mul_left]
    simp
  exact (Nat.mul_left_cancel (by omega : 0 < g) hg_eq).symm

/-- Every nonzero integer vector `v` is a positive integer multiple of a primitive vector. -/
private lemma exists_primitive_factor {n : ℕ} {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ (g : ℕ) (v' : Fin n → ℤ),
      1 ≤ g ∧ IsPrimitiveIntVec v' ∧ (∀ i, v i = (g : ℤ) * v' i) := by
  let g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hv
    funext i
    exact Int.natAbs_eq_zero.1 ((Finset.gcd_eq_zero_iff.1 hg0) i (Finset.mem_univ i))
  obtain ⟨hprim, hmul⟩ := isPrimitive_div_gcd v hg_pos
  exact ⟨g, fun i => v i / (g : ℤ), hg_pos, hprim, hmul⟩

/-- An integer matrix `U` with `IsUnit U.det` has an explicit integer inverse
`U.det • U.adjugate`. -/
private lemma intMatrix_mul_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    U * (U.det • U.adjugate) = 1 ∧ (U.det • U.adjugate) * U = 1 := by
  have hsq : U.det * U.det = 1 := by
    rcases Int.isUnit_iff.1 hU with h1 | h1 <;> simp [h1]
  exact ⟨by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]⟩

/-- Every primitive integer vector `v : Fin n → ℤ` (`n ≥ 1`) is the first column of an integer
unimodular matrix `U ∈ GL_n(ℤ)`. -/
private theorem exists_unimodular_with_first_col :
    ∀ (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℤ), IsPrimitiveIntVec v →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ ∀ i, U i ⟨0, hn⟩ = v i
  | 0, hn, _, _ => by omega
  | 1, _, v, hprim => by
    have hunit : IsUnit (v 0) :=
      Int.isUnit_iff_natAbs_eq.2 (by simpa [IsPrimitiveIntVec] using hprim)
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
        · refine Finset.dvd_gcd fun i _ => Fin.cases (Nat.gcd_dvd_left _ _)
            (fun i' => dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ i'))) i
      rwa [← h1]
    by_cases hg0 : g = 0
    · have hv'0 : ∀ i : Fin (n + 1), v i.succ = 0 := fun i =>
        Int.natAbs_eq_zero.1 ((Finset.gcd_eq_zero_iff.1 hg0) i (Finset.mem_univ i))
      have hunit0 : IsUnit (v 0) := Int.isUnit_iff_natAbs_eq.2 (by simpa [hg0] using hgcd_split)
      refine ⟨Matrix.diagonal (Fin.cons (v 0) (fun _ => 1)), ?_, fun i => ?_⟩
      · rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simpa using hunit0
      · refine Fin.cases (by simp) (fun i' => by simp [hv'0 i']) i
    · have hg_pos : 1 ≤ g := by omega
      obtain ⟨hprim'', hmul⟩ := isPrimitive_div_gcd v' hg_pos
      let v'' : Fin (n + 1) → ℤ := fun i => v' i / (g : ℤ)
      obtain ⟨U', hU'det, hU'col⟩ :=
        exists_unimodular_with_first_col (n + 1) (Nat.succ_pos n) v'' hprim''
      let a : ℤ := Int.gcdA (v 0) (g : ℤ)
      let b : ℤ := Int.gcdB (v 0) (g : ℤ)
      have hbez : v 0 * a + (g : ℤ) * b = 1 := by
        have h1 := Int.gcd_eq_gcd_ab (v 0) (g : ℤ)
        have hgcd_int : Int.gcd (v 0) (g : ℤ) = 1 := by simpa [Int.gcd] using hgcd_split
        rw [hgcd_int] at h1
        exact h1.symm
      let e₁ : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) :=
        finSumFinEquiv.trans (finCongr (by omega))
      let e₂ : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
        finSumFinEquiv.trans (finCongr (by omega))
      let U₁ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.reindex e₁ e₁ (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 U')
      let U₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
        Matrix.reindex e₂ e₂
          (Matrix.fromBlocks !![v 0, -b; (g : ℤ), a] 0 0 (1 : Matrix (Fin n) (Fin n) ℤ))
      have hdet1 : U₁.det = U'.det := by
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
      have hdet2 : U₂.det = 1 := by
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two,
          Matrix.det_one]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one]
        linarith
      have he₁_inl : e₁ (Sum.inl 0) = 0 := by ext; simp [e₁]
      have he₁_inr : ∀ i' : Fin (n + 1), e₁ (Sum.inr i') = i'.succ := fun i' => by ext; simp [e₁]
      have he₂_inl0 : e₂ (Sum.inl 0) = 0 := by ext; simp [e₂]
      have he₂_inl1 : e₂ (Sum.inl 1) = 1 := by ext; simp [e₂]
      refine ⟨U₁ * U₂, ?_, fun i => ?_⟩
      · rw [Matrix.det_mul, hdet1, hdet2, mul_one]
        exact hU'det
      · change (U₁ * U₂) i 0 = v i
        rw [Matrix.mul_apply, ← e₂.sum_comp, Fintype.sum_sum_type]
        have htail : ∑ k : Fin n, U₁ i (e₂ (Sum.inr k)) * U₂ (e₂ (Sum.inr k)) 0 = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have h0 : U₂ (e₂ (Sum.inr k)) 0 = 0 := by
            rw [← he₂_inl0]
            simp [U₂]
          rw [h0, mul_zero]
        rw [htail, add_zero, Fin.sum_univ_two, he₂_inl0, he₂_inl1]
        have hU₂_00 : U₂ 0 0 = v 0 := by
          calc U₂ 0 0 = U₂ (e₂ (Sum.inl 0)) (e₂ (Sum.inl 0)) := by rw [he₂_inl0]
            _ = v 0 := by simp [U₂]
        have hU₂_10 : U₂ 1 0 = (g : ℤ) := by
          calc U₂ 1 0 = U₂ (e₂ (Sum.inl 1)) (e₂ (Sum.inl 0)) := by rw [he₂_inl1, he₂_inl0]
            _ = (g : ℤ) := by simp [U₂]
        rw [hU₂_00, hU₂_10]
        refine Fin.cases ?_ (fun i' => ?_) i
        · have hU₁_00 : U₁ 0 0 = 1 := by
            calc U₁ 0 0 = U₁ (e₁ (Sum.inl 0)) (e₁ (Sum.inl 0)) := by rw [he₁_inl]
              _ = 1 := by simp [U₁]
          have hU₁_01 : U₁ 0 1 = 0 := by
            calc U₁ 0 1 = U₁ (e₁ (Sum.inl 0)) (e₁ (Sum.inr 0)) := by
                  rw [he₁_inl, he₁_inr]; rfl
              _ = 0 := by simp [U₁]
          rw [hU₁_00, hU₁_01]
          ring
        · have hU₁_i0 : U₁ i'.succ 0 = 0 := by
            calc U₁ i'.succ 0 = U₁ (e₁ (Sum.inr i')) (e₁ (Sum.inl 0)) := by
                  rw [he₁_inr, he₁_inl]
              _ = 0 := by simp [U₁]
          have hU₁_i1 : U₁ i'.succ 1 = U' i' 0 := by
            calc U₁ i'.succ 1 = U₁ (e₁ (Sum.inr i')) (e₁ (Sum.inr 0)) := by
                  rw [he₁_inr, he₁_inr]; rfl
              _ = U' i' 0 := by simp [U₁]
          have hcol_i' : U' i' 0 = v'' i' := hU'col i'
          rw [hU₁_i0, hU₁_i1, zero_mul, zero_add, hcol_i', mul_comm, ← hmul i']

/-! ### Part 2: Minkowski's short integer vector via `ZLattice` -/

/-- **Minkowski's short integer vector lemma** in the supremum norm: for any nonsingular real
matrix `A ∈ GL_n(ℝ)` (`n ≥ 1`), there exists `v ∈ ℤⁿ \ {0}` such that
`‖A v‖_∞ ≤ |det A|^(1/n)`. Derived from `ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow`. -/
private theorem exists_short_int_vec_of_det_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧
      ∀ i : Fin n, |(A.mulVec fun j => (v j : ℝ)) i| ≤ |A.det| ^ ((n : ℝ)⁻¹) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' A
  have hf_det : LinearMap.det f ≠ 0 := by simpa [f, LinearMap.det_toLin'] using hdet
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearMap.equivOfDetNeZero f hf_det
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map e
  let L : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range b)
  have hcov : ZLattice.covolume L volume = |A.det| := by
    have hF := ZSpan.isAddFundamentalDomain b volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF, Measure.real,
      ZSpan.volume_fundamentalDomain b, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hmat : Matrix.of b = Aᵀ := by
      ext j i
      simp [b, e, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply,
        Pi.single_apply]
    rw [hmat, Matrix.det_transpose]
  obtain ⟨x, hxL, hx_ne, hx_norm⟩ := ZLattice.exists_ne_zero_mem_norm_le_covolume_rpow L
  rw [hcov, Fintype.card_fin] at hx_norm
  rw [Submodule.mem_span_range_iff_exists_fun] at hxL
  obtain ⟨v, rfl⟩ := hxL
  have hsum_eq : (∑ j : Fin n, v j • b j) = A.mulVec (fun j => (v j : ℝ)) := by
    ext i
    simp [b, e, f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply,
      zsmul_eq_mul, mul_comm]
  have hv_ne : v ≠ 0 := fun h0 => hx_ne (by simp [h0])
  refine ⟨v, hv_ne, fun i => ?_⟩
  rw [← hsum_eq]
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (∑ j : Fin n, v j • b j) i).trans hx_norm

/-! ### Part 3: Dual short vector of a lattice hole (transference by induction on `n`) -/

/-- Base case (`n = 1`) of the lattice-hole dual transference lemma. -/
private theorem exists_dual_short_vec_of_hole_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hdet : A.det ≠ 0)
    (p₀ : Fin 1 → ℝ) {r : ℝ} (hr : 0 < r)
    (hhole : ∀ z : Fin 1 → ℤ, ∃ i : Fin 1, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i|) :
    ∃ w : Fin 1 → ℤ, w ≠ 0 ∧
      ∀ i : Fin 1, |((A⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) i| ≤ 1 / r := by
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
    Int.cast_one, mul_one]
  change |A⁻¹ 0 0| ≤ 1 / r
  rw [hinv_eq, abs_inv]
  have h1 : |A 0 0|⁻¹ ≤ (2 * r)⁻¹ := (inv_le_inv₀ ha_pos (by positivity)).2 ha_gt.le
  have h2 : (2 * r)⁻¹ ≤ 1 / r := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hr (by linarith)
  exact le_trans h1 h2

/-- Projection step for `exists_dual_short_vec_of_hole`: given a nonsingular basis `A'` whose
first column `u` satisfies `0 < |u i₀| < r / 2` and maximizes `|u i|` at `i₀`, and a lattice hole
of radius `r` around `p₀`, the projected `(n + 1) × (n + 1)` lattice `B` is nonsingular and has a
hole of radius `r / 2` around `π p₀`. -/
private lemma projected_lattice_hole {n : ℕ} {A' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA'_det : A'.det ≠ 0) {p₀ : Fin (n + 2) → ℝ} {r : ℝ} {i₀ : Fin (n + 2)}
    (hu_max : ∀ i, |A' i 0| ≤ |A' i₀ 0|) (hu_pos : 0 < |A' i₀ 0|) (hu_lt : |A' i₀ 0| < r / 2)
    (hhole : ∀ z : Fin (n + 2) → ℤ,
      ∃ i : Fin (n + 2), r < |(A'.mulVec (fun j => (z j : ℝ)) - p₀) i|) :
    let u : Fin (n + 2) → ℝ := fun i => A' i 0
    let π : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun x k =>
      x (i₀.succAbove k) - (u (i₀.succAbove k) / u i₀) * x i₀
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun k j => π (fun i => A' i j.succ) k
    B.det ≠ 0 ∧
      ∀ z_bar : Fin (n + 1) → ℤ,
        ∃ k : Fin (n + 1), r / 2 < |(B.mulVec (fun j => (z_bar j : ℝ)) - π p₀) k| := by
  intro u π B
  have hu_ne : u i₀ ≠ 0 := abs_pos.1 hu_pos
  have hratio_le : ∀ k : Fin (n + 1), |u (i₀.succAbove k) / u i₀| ≤ 1 := fun k => by
    rw [abs_div, div_le_one hu_pos]
    exact hu_max (i₀.succAbove k)
  have hπ_lin : ∀ z : Fin (n + 1) → ℝ, B.mulVec z = π (A'.mulVec (Fin.cons 0 z)) := by
    intro z
    ext k
    have hRHS : A'.mulVec (Fin.cons 0 z) = fun i => ∑ j : Fin (n + 1), A' i j.succ * z j := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        mul_zero, zero_add]
    rw [hRHS]
    simp only [B, π, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, ?_⟩
  · refine ((Matrix.isUnit_iff_isUnit_det B).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)).ne_zero
    intro z₁ z₂ hz
    have hz0 : B.mulVec (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    rw [hπ_lin] at hz0
    let x := A'.mulVec (Fin.cons 0 (z₁ - z₂))
    let lam : ℝ := x i₀ / u i₀
    have hx_eq : x = lam • u := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp only [Pi.smul_apply, smul_eq_mul, lam]; field_simp [hu_ne]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        have hk := congrFun hz0 k
        simp only [π, Pi.zero_apply] at hk
        simp only [Pi.smul_apply, smul_eq_mul, lam]
        have : x (i₀.succAbove k) = (u (i₀.succAbove k) / u i₀) * x i₀ := sub_eq_zero.1 hk
        rw [this]; ring
    have hAu : A'.mulVec (Fin.cons (α := fun _ => ℝ) lam (fun _ => 0)) = lam • u := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, mul_comm]
    have hcons : Fin.cons (α := fun _ => ℝ) 0 (z₁ - z₂) =
        Fin.cons (α := fun _ => ℝ) lam (fun _ => 0) :=
      Matrix.mulVec_injective_of_det_ne_zero hA'_det (hx_eq.trans hAu.symm)
    ext j
    have hj := congrFun hcons j.succ
    simp only [Fin.cons_succ, Pi.sub_apply] at hj
    linarith
  · intro z_bar
    let x : Fin (n + 2) → ℝ := A'.mulVec (Fin.cons 0 (fun j => (z_bar j : ℝ))) - p₀
    let m : ℤ := round (-x i₀ / u i₀)
    have hround : |(-x i₀ / u i₀) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hxi₀ : |x i₀ + (m : ℝ) * u i₀| ≤ |u i₀| / 2 := by
      have h1 : x i₀ + (m : ℝ) * u i₀ = -(u i₀ * ((-x i₀ / u i₀) - (m : ℝ))) := by
        field_simp [hu_ne]; ring
      rw [h1, abs_neg, abs_mul]
      calc |u i₀| * |(-x i₀ / u i₀) - (m : ℝ)|
          ≤ |u i₀| * (1 / 2) := mul_le_mul_of_nonneg_left hround (abs_nonneg _)
        _ = |u i₀| / 2 := by ring
    let z : Fin (n + 2) → ℤ := Fin.cons m z_bar
    obtain ⟨i, hi⟩ := hhole z
    have hAz_eq : A'.mulVec (fun j => (z j : ℝ)) - p₀ = x + (m : ℝ) • u := by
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
      field_simp [hu_ne]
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

/-- Dual lifting step for `exists_dual_short_vec_of_hole`: lifting a dual vector `w_bar` of the
projected basis `B` to `w' = Fin.cons 0 w_bar` yields a dual vector of `A'` whose supremum norm
increases by at most a factor of `n + 1`. -/
private lemma lift_projected_dual_vec {n : ℕ} {A' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA'_det : A'.det ≠ 0) {i₀ : Fin (n + 2)}
    (hu_max : ∀ i, |A' i 0| ≤ |A' i₀ 0|) (hu_pos : 0 < |A' i₀ 0|)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB_det : B.det ≠ 0)
    (hB_def : B = Matrix.of fun k j =>
      A' (i₀.succAbove k) j.succ - (A' (i₀.succAbove k) 0 / A' i₀ 0) * A' i₀ j.succ)
    (w_bar : Fin (n + 1) → ℤ) {M : ℝ} (hM : 0 ≤ M)
    (hw_bar_le : ∀ k : Fin (n + 1), |((B⁻¹)ᵀ.mulVec fun j => (w_bar j : ℝ)) k| ≤ M) :
    ∀ i : Fin (n + 2),
      |((A'⁻¹)ᵀ.mulVec fun j => (Fin.cons (α := fun _ => ℤ) 0 w_bar j : ℝ)) i| ≤
        ((n + 1 : ℕ) : ℝ) * M := by
  let u : Fin (n + 2) → ℝ := fun i => A' i 0
  have hu_ne : u i₀ ≠ 0 := abs_pos.1 hu_pos
  have hratio_le : ∀ k : Fin (n + 1), |u (i₀.succAbove k) / u i₀| ≤ 1 := fun k => by
    rw [abs_div, div_le_one hu_pos]
    exact hu_max (i₀.succAbove k)
  let y_bar : Fin (n + 1) → ℝ := (B⁻¹)ᵀ.mulVec (fun j => (w_bar j : ℝ))
  have hBy_bar : Bᵀ.mulVec y_bar = fun j => (w_bar j : ℝ) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 hB_det), Matrix.transpose_one,
      Matrix.one_mulVec]
  let y₀ : ℝ := -∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k
  let y : Fin (n + 2) → ℝ := i₀.insertNth y₀ y_bar
  let w' : Fin (n + 2) → ℤ := Fin.cons 0 w_bar
  have hA'y : A'ᵀ.mulVec y = fun j => (w' j : ℝ) := by
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀]
    simp only [Matrix.transpose_apply, y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [w', Fin.cons_zero, Int.cast_zero, y₀]
      change u i₀ * (-∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k) +
        ∑ k : Fin (n + 1), u (i₀.succAbove k) * y_bar k = 0
      rw [mul_neg, Finset.mul_sum]
      have hterm : ∀ k : Fin (n + 1),
          u i₀ * ((u (i₀.succAbove k) / u i₀) * y_bar k) = u (i₀.succAbove k) * y_bar k :=
        fun k => by field_simp [hu_ne]
      simp_rw [hterm]
      ring
    · simp only [w', Fin.cons_succ, y₀]
      have hBj := congrFun hBy_bar j'
      rw [Matrix.mulVec, dotProduct] at hBj
      rw [← hBj, hB_def]
      simp only [Matrix.transpose_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      rw [mul_neg, Finset.mul_sum, neg_add_eq_sub]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
  have hy_eq : (A'⁻¹)ᵀ.mulVec (fun j => (w' j : ℝ)) = y := by
    rw [← hA'y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv A' (isUnit_iff_ne_zero.2 hA'_det), Matrix.transpose_one,
      Matrix.one_mulVec]
  intro i
  change |((A'⁻¹)ᵀ.mulVec fun j => (w' j : ℝ)) i| ≤ _
  rw [hy_eq]
  by_cases hi : i = i₀
  · rw [hi]
    simp only [y, Fin.insertNth_apply_same, y₀, abs_neg]
    calc |∑ k : Fin (n + 1), (u (i₀.succAbove k) / u i₀) * y_bar k|
        ≤ ∑ k : Fin (n + 1), |(u (i₀.succAbove k) / u i₀) * y_bar k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (n + 1), M := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          calc |u (i₀.succAbove k) / u i₀| * |y_bar k|
              ≤ 1 * M := mul_le_mul (hratio_le k) (hw_bar_le k) (abs_nonneg _) zero_le_one
            _ = M := one_mul _
      _ = ((n + 1 : ℕ) : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [y, Fin.insertNth_apply_succAbove]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc |y_bar k| ≤ 1 * M := by rw [one_mul]; exact hw_bar_le k
      _ ≤ ((n + 1 : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_right hn1 hM

/-- **Dual short vector of a lattice hole**: if `p₀ + [-r, r]ⁿ` misses the lattice `A(ℤⁿ)`
(`A ∈ GL_n(ℝ)`, `n ≥ 1`, `r > 0`), then there exists a nonzero integer vector `w ∈ ℤⁿ \ {0}`
with `‖(A⁻¹)ᵀ w‖_∞ ≤ 2^(n - 1) * (n - 1)! / r`. -/
private theorem exists_dual_short_vec_of_hole :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
      ∀ (p₀ : Fin n → ℝ) (r : ℝ), 0 < r →
      (∀ z : Fin n → ℤ, ∃ i : Fin n, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i|) →
      ∃ w : Fin n → ℤ, w ≠ 0 ∧
        ∀ i : Fin n, |((A⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) i| ≤
          ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r
  | 0, hn, _, _, _, _, _, _ => by omega
  | 1, _, A, hdet, p₀, r, hr, hhole => by
    simpa using exists_dual_short_vec_of_hole_one A hdet p₀ hr hhole
  | n + 2, _, A, hdet, p₀, r, hr, hhole => by
    have hdet_pos : 0 < |A.det| := abs_pos.2 hdet
    let t : ℝ := |A.det| ^ (((n + 2 : ℕ) : ℝ)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet_pos _
    have hdual_det : (A⁻¹)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hdet
    have hdual_rpow : |(A⁻¹)ᵀ.det| ^ (((n + 2 : ℕ) : ℝ)⁻¹) = t⁻¹ := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
        Real.inv_rpow hdet_pos.le]
    by_cases hs_le : t⁻¹ ≤ 2 / r
    · -- Subcase 1: dual lattice already has a short vector of norm ≤ t⁻¹ ≤ 2 / r
      obtain ⟨w, hw_ne, hw_le⟩ :=
        exists_short_int_vec_of_det_ne_zero (Nat.succ_pos _) (A⁻¹)ᵀ hdual_det
      rw [hdual_rpow] at hw_le
      refine ⟨w, hw_ne, fun i => (hw_le i).trans (hs_le.trans ?_)⟩
      have h2 : 2 ≤ 2 ^ (n + 1) * (n + 1).factorial := by
        have hpow : 2 ≤ 2 ^ (n + 1) := by
          simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_pos n)
        exact hpow.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hr.le
    · -- Subcase 2: primal lattice has a short primitive vector of norm < r / 2
      push Not at hs_le
      have ht_lt : t < r / 2 := by
        have h1 : (t⁻¹)⁻¹ < (2 / r)⁻¹ := (inv_lt_inv₀ (inv_pos.2 ht_pos) (by positivity)).2 hs_le
        simpa [inv_div] using h1
      obtain ⟨v₀, hv₀_ne, hv₀_le⟩ := exists_short_int_vec_of_det_ne_zero (Nat.succ_pos _) A hdet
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
      let Ur : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := U.map (Int.castRingHom ℝ)
      let Uinvr : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Uinv.map (Int.castRingHom ℝ)
      have hUr_inv1 : Ur * Uinvr = 1 := by
        rw [← Matrix.map_mul, hU_inv.1, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]
      have hA'_det : (A * Ur).det ≠ 0 := by
        have hUr_det : Ur.det ≠ 0 := by
          have h1 : Ur.det * Uinvr.det = 1 := by rw [← Matrix.det_mul, hUr_inv1, Matrix.det_one]
          exact left_ne_zero_of_mul_eq_one h1
        rw [Matrix.det_mul]; exact mul_ne_zero hdet hUr_det
      let A' : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := A * Ur
      have hA'_inv : A'⁻¹ = Uinvr * A⁻¹ := Matrix.inv_eq_right_inv <| by
        calc A * Ur * (Uinvr * A⁻¹) = A * ((Ur * Uinvr) * A⁻¹) := by simp [Matrix.mul_assoc]
          _ = A * A⁻¹ := by rw [hUr_inv1, Matrix.one_mul]
          _ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
      let u : Fin (n + 2) → ℝ := fun i => A' i 0
      have hU_col0 : ∀ j : Fin (n + 2), U j 0 = v j := hU_col
      have hu_eq : u = A.mulVec (fun j => (v j : ℝ)) := by
        ext i
        simp only [u, A', Matrix.mul_apply, Matrix.mulVec, dotProduct, Ur, Matrix.map_apply,
          Int.coe_castRingHom, hU_col0]
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hv_ne : v ≠ 0 := fun hv0 => hv₀_ne (funext fun j => by simp [hv₀_eq j, hv0])
        have hveq : (fun j => (v j : ℝ)) = 0 :=
          Matrix.mulVec_injective_of_det_ne_zero hdet (by rw [← hu_eq, hu0, Matrix.mulVec_zero])
        exact hv_ne (funext fun j => Int.cast_eq_zero.1 (congrFun hveq j))
      -- Pick coordinate `i₀` maximizing `|u i|`
      obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (n + 2))) (fun i => |u i|)
          ⟨0, Finset.mem_univ 0⟩
      have hu_i₀_pos : 0 < |u i₀| := by
        by_contra hle0
        exact hu_ne (funext fun i =>
          abs_nonpos_iff.1 ((hi₀_max i (Finset.mem_univ i)).trans (not_lt.1 hle0)))
      have hu_i₀_lt : |u i₀| < r / 2 := by rw [hu_eq]; exact hv_le i₀
      have hhole_A' : ∀ z : Fin (n + 2) → ℤ,
          ∃ i : Fin (n + 2), r < |(A'.mulVec (fun j => (z j : ℝ)) - p₀) i| := by
        intro z
        obtain ⟨i, hi⟩ := hhole (U.mulVec z)
        have hmul : A.mulVec (fun j => ((U.mulVec z j : ℤ) : ℝ)) =
            A'.mulVec (fun j => (z j : ℝ)) := by
          have hmap : (fun j => ((U.mulVec z j : ℤ) : ℝ)) = Ur.mulVec (fun j => (z j : ℝ)) := by
            ext j; simp [Matrix.mulVec, dotProduct, Ur]
          rw [hmap, Matrix.mulVec_mulVec]
        exact ⟨i, hmul ▸ hi⟩
      let π : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun x k =>
        x (i₀.succAbove k) - (u (i₀.succAbove k) / u i₀) * x i₀
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun k j => π (fun i => A' i j.succ) k
      obtain ⟨hB_det, hhole_B⟩ :=
        projected_lattice_hole hA'_det (fun i => hi₀_max i (Finset.mem_univ i))
          hu_i₀_pos hu_i₀_lt hhole_A'
      -- Apply IH in dimension `n + 1` and lift back to `A`
      obtain ⟨w_bar, hw_bar_ne, hw_bar_le⟩ :=
        exists_dual_short_vec_of_hole (n + 1) (Nat.succ_pos n) B hB_det (π p₀) (r / 2)
          (by positivity) hhole_B
      let M : ℝ := 2 * ((2 ^ n * n.factorial : ℕ) : ℝ) / r
      have hw_bar_M : ∀ k : Fin (n + 1), |((B⁻¹)ᵀ.mulVec fun j => (w_bar j : ℝ)) k| ≤ M :=
        fun k => by
          calc |((B⁻¹)ᵀ.mulVec fun j => (w_bar j : ℝ)) k|
              ≤ ((2 ^ n * n.factorial : ℕ) : ℝ) / (r / 2) := by simpa using hw_bar_le k
            _ = M := by dsimp [M]; ring
      have hlift := lift_projected_dual_vec hA'_det (fun i => hi₀_max i (Finset.mem_univ i))
        hu_i₀_pos hB_det rfl w_bar (by positivity) hw_bar_M
      let w' : Fin (n + 2) → ℤ := Fin.cons 0 w_bar
      let w : Fin (n + 2) → ℤ := Uinvᵀ.mulVec w'
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hw'0 : w' = 0 := by
          have := congrArg Uᵀ.mulVec hw0
          rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hU_inv.2, Matrix.transpose_one,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hw_bar_ne (funext fun j => by simpa [w'] using congrFun hw'0 j.succ)
      have hAw_eq : (A⁻¹)ᵀ.mulVec (fun j => (w j : ℝ)) = (A'⁻¹)ᵀ.mulVec (fun j => (w' j : ℝ)) := by
        have hw_cast : (fun j => (w j : ℝ)) = Uinvrᵀ.mulVec (fun j => (w' j : ℝ)) := by
          ext j; simp [w, Uinvr, Matrix.mulVec, dotProduct]
        rw [hw_cast, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hA'_inv]
      have hdb_eq : ((2 ^ (n + 1) * (n + 1).factorial : ℕ) : ℝ) / r =
          ((n + 1 : ℕ) : ℝ) * M := by
        dsimp [M]; rw [pow_succ, Nat.factorial_succ]; push_cast; ring
      refine ⟨w, hw_ne, fun i => ?_⟩
      change |((A⁻¹)ᵀ.mulVec fun j => (w j : ℝ)) i| ≤
        ((2 ^ (n + 1) * (n + 1).factorial : ℕ) : ℝ) / r
      rw [hAw_eq, hdb_eq]
      exact hlift i

/-! ### Part 4: Maximum-volume simplex sandwich and Khinchin's Flatness Theorem -/

/-- Thickening a lattice-free nonempty compact convex set `K` by a small `δ > 0` yields a
full-dimensional lattice-free compact convex set containing `K`. -/
private lemma exists_fullDim_thickening {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hK_free : K ∩ intLattice n = ∅) :
    ∃ (K' : Set (Fin n → ℝ)) (x₀ : Fin n → ℝ) (δ : ℝ),
      0 < δ ∧ K ⊆ K' ∧ IsCompact K' ∧ Convex ℝ K' ∧ K' ∩ intLattice n = ∅ ∧
      (∀ u : Fin n → ℝ, (∀ i, |u i| ≤ δ) → x₀ + u ∈ K') := by
  have hZ_ne : (intLattice n).Nonempty := ⟨0, fun _ => ⟨0, by simp⟩⟩
  have hcont : ContinuousOn (fun x : Fin n → ℝ => Metric.infDist x (intLattice n)) K :=
    (Metric.continuous_infDist_pt (intLattice n)).continuousOn
  obtain ⟨xm, hxm_mem, hxm_min⟩ := hK_cpt.exists_isMinOn hK_ne hcont
  have hδ0_pos : 0 < Metric.infDist xm (intLattice n) := by
    have hnot : xm ∉ intLattice n := fun h => by
      have : xm ∈ (∅ : Set (Fin n → ℝ)) := hK_free ▸ ⟨hxm_mem, h⟩
      exact this
    exact ((isClosed_intLattice n).notMem_iff_infDist_pos hZ_ne).1 hnot
  let δ : ℝ := Metric.infDist xm (intLattice n) / 2
  have hδ_pos : 0 < δ := by positivity
  let K' : Set (Fin n → ℝ) := K + Metric.closedBall 0 δ
  have hK_sub : K ⊆ K' := fun x hx =>
    ⟨x, hx, 0, Metric.mem_closedBall_self hδ_pos.le, add_zero x⟩
  have hK'_free : K' ∩ intLattice n = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨y, hyK, u, huB, rfl⟩ hxZ
    have hdist : dist y (y + u) ≤ δ := by
      have h1 : dist y (y + u) = dist 0 u := by simp [dist_eq_norm]
      rw [h1, dist_comm]
      exact Metric.mem_closedBall.1 huB
    have hinf_le : Metric.infDist y (intLattice n) ≤ δ :=
      (Metric.infDist_le_dist_of_mem hxZ).trans hdist
    have hinf_ge : Metric.infDist xm (intLattice n) ≤ Metric.infDist y (intLattice n) :=
      hxm_min hyK
    dsimp only [δ] at hinf_le
    linarith
  refine ⟨K', xm, δ, hδ_pos, hK_sub, hK_cpt.add (isCompact_closedBall 0 δ),
    hK_conv.add (convex_closedBall 0 δ), hK'_free, fun u hu => ?_⟩
  refine ⟨xm, hxm_mem, u, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ_pos.le]
  intro i
  simpa [Real.dist_eq] using hu i

/-- Maximum-volume simplex sandwich: every full-dimensional compact convex set `K' ⊆ ℝⁿ` (`n ≥ 1`)
admits a base point `v₀` and a nonsingular matrix `M ∈ GL_n(ℝ)` such that
`v₀ + M (b + [-r, r]ⁿ) ⊆ K' ⊆ v₀ + M [-1, 1]ⁿ`, where `b = (1/(n+1), …, 1/(n+1))` and
`r = 1 / (n * (n + 1))`. -/
private lemma exists_simplex_sandwich {n : ℕ} (hn : 1 ≤ n) {K' : Set (Fin n → ℝ)}
    (hK'_cpt : IsCompact K') (hK'_conv : Convex ℝ K') {x₀ : Fin n → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hball : ∀ u : Fin n → ℝ, (∀ i, |u i| ≤ δ) → x₀ + u ∈ K') :
    ∃ (v₀ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      M.det ≠ 0 ∧
      (∀ x ∈ K', ∀ k : Fin n, |(M⁻¹.mulVec (x - v₀)) k| ≤ 1) ∧
      (∀ u : Fin n → ℝ, (∀ j, |u j| ≤ 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) →
        v₀ + M.mulVec ((fun _ => 1 / ((n + 1 : ℕ) : ℝ)) + u) ∈ K') := by
  let S : Set (Fin (n + 1) → Fin n → ℝ) := Set.univ.pi fun _ => K'
  have hS_cpt : IsCompact S := isCompact_univ_pi fun _ => hK'_cpt
  let Mof : (Fin (n + 1) → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun v =>
    Matrix.of fun i j => v j.succ i - v 0 i
  let F : (Fin (n + 1) → Fin n → ℝ) → ℝ := fun v => |(Mof v).det|
  have hF_cont : Continuous F := by
    have hM_cont : Continuous Mof := by
      change Continuous (fun (v : Fin (n + 1) → Fin n → ℝ) (i j : Fin n) => v j.succ i - v 0 i)
      fun_prop
    exact continuous_abs.comp (continuous_id.matrix_det.comp hM_cont)
  let v_init : Fin (n + 1) → Fin n → ℝ := Fin.cons x₀ (fun j => x₀ + Pi.single j δ)
  have hv_init_mem : v_init ∈ S := by
    intro k _
    refine Fin.cases (by simpa [v_init] using hball 0 (fun _ => by simp [hδ_pos.le]))
      (fun j => hball (Pi.single j δ) fun i => by
        by_cases hij : i = j
        · subst hij; simp [abs_of_pos hδ_pos]
        · simp [Pi.single_eq_of_ne hij, hδ_pos.le]) k
  have hF_init : F v_init = δ ^ n := by
    have hM_init : Mof v_init = Matrix.diagonal (fun _ : Fin n => δ) := by
      ext i j
      by_cases hij : i = j <;> simp [Mof, v_init, hij]
    rw [show F v_init = |(Mof v_init).det| from rfl, hM_init, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos (pow_pos hδ_pos n)]
  obtain ⟨v, hv_mem, hv_max⟩ := hS_cpt.exists_isMaxOn ⟨v_init, hv_init_mem⟩ hF_cont.continuousOn
  let M : Matrix (Fin n) (Fin n) ℝ := Mof v
  have hM_det_pos : 0 < |M.det| := lt_of_lt_of_le (pow_pos hδ_pos n) (hF_init ▸ hv_max hv_init_mem)
  have hM_det : M.det ≠ 0 := abs_pos.1 hM_det_pos
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)
  refine ⟨v 0, M, hM_det, ?_, ?_⟩
  · intro x hx k
    let y : Fin n → ℝ := M⁻¹.mulVec (x - v 0)
    have hMy : M.mulVec y = x - v 0 := by
      rw [Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
    let v' : Fin (n + 1) → Fin n → ℝ := Function.update v k.succ x
    have hv'_mem : v' ∈ S := fun j _ => by
      by_cases hjk : j = k.succ
      · subst hjk; simpa [v'] using hx
      · simpa [v', Function.update_of_ne hjk] using hv_mem j (Set.mem_univ j)
    have hM'_eq : Mof v' = M.updateCol k (fun i => ∑ j : Fin n, y j • M i j) := by
      ext i j
      by_cases hjk : j = k
      · subst hjk
        have hcol : (∑ l : Fin n, y l • M i l) = (M.mulVec y) i := by
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [Matrix.updateCol_self, hcol, hMy]
        simp [Mof, v', Function.update_of_ne (Fin.succ_ne_zero _).symm]
      · have hne : j.succ ≠ k.succ := fun h => hjk (Fin.succ_inj.1 h)
        simp [Matrix.updateCol_ne hjk, Mof, M, v', Function.update_of_ne hne,
          Function.update_of_ne (Fin.succ_ne_zero _).symm]
    have hF' : F v' = |y k| * |M.det| := by
      change |(Mof v').det| = _
      rw [hM'_eq, Matrix.det_updateCol_sum, smul_eq_mul, abs_mul]
    have hle : |y k| * |M.det| ≤ |M.det| := hF' ▸ hv_max hv'_mem
    nlinarith
  · intro u hu
    let b : Fin n → ℝ := fun _ => 1 / ((n + 1 : ℕ) : ℝ)
    let r : ℝ := 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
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
      calc ∑ j : Fin n, (b j + u j)
          ≤ ∑ _j : Fin n, (1 / ((n + 1 : ℕ) : ℝ) + r) :=
            Finset.sum_le_sum fun j _ => by have := (abs_le.1 (hu j)).2; dsimp [b]; linarith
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
    have hwts_sum : ∑ k : Fin (n + 1), wts k = 1 := by rw [Fin.sum_univ_succ]; simp [wts, w0]
    have hcomb_mem : Finset.univ.centerMass wts v ∈ K' :=
      hK'_conv.centerMass_mem (fun k _ => Fin.cases hw0_nonneg hw_nonneg k)
        (by rw [hwts_sum]; norm_num) (fun k _ => hv_mem k (Set.mem_univ k))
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

/-- **Khinchin's Flatness Theorem** ([Khinchin1948]; inspected secondary formulation in
[CodenottiHallHofscheier2021, Section 1], arXiv:2110.02770v1, p. 1): for every positive dimension
`n ≥ 1` and every compact convex set `K ⊆ ℝⁿ` disjoint from `ℤⁿ` (`K ∩ intLattice n = ∅`), there
exists a nonzero integer vector `w ∈ ℤⁿ \ {0}` such that `⟨w, x⟩ - ⟨w, y⟩ ≤ flatnessConst n` for
all `x, y ∈ K`, where `flatnessConst n = 2 * n^2 * (n + 1) * 2^(n - 1) * (n - 1)!`.

This states an explicit dimension-only flatness bound for all compact convex lattice-free sets
(including empty and lower-dimensional ones); for asymptotic scale comparison (not a source of this
factorial bound), compare [ReisRothvoss2023, Corollary 9], which under the same disjointness
condition for convex bodies bounds the number of intersecting integer hyperplanes by
`O(n log² (2n))`. -/
theorem khinchin_flatness {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℝ)}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hK_free : K ∩ intLattice n = ∅) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧
      ∀ x ∈ K, ∀ y ∈ K,
        (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y ≤ (flatnessConst n : ℝ) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨K', x₀, δ, hδ_pos, hK_sub, hK'_cpt, hK'_conv, hK'_free, hball⟩ :=
      exists_fullDim_thickening hK_cpt hK_conv hK_ne hK_free
    obtain ⟨v₀, M, hM_det, houter, hinner⟩ :=
      exists_simplex_sandwich hn hK'_cpt hK'_conv hδ_pos hball
    have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)
    let b : Fin n → ℝ := fun _ => 1 / ((n + 1 : ℕ) : ℝ)
    let r : ℝ := 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    let A : Matrix (Fin n) (Fin n) ℝ := M⁻¹
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hM_det
    let p₀ : Fin n → ℝ := A.mulVec v₀ + b
    have hhole : ∀ z : Fin n → ℤ, ∃ i : Fin n, r < |(A.mulVec (fun j => (z j : ℝ)) - p₀) i| := by
      intro z
      by_contra hall
      push Not at hall
      let u : Fin n → ℝ := A.mulVec (fun j => (z j : ℝ)) - p₀
      have hmemK' : v₀ + M.mulVec (b + u) ∈ K' := hinner u hall
      have hpt : v₀ + M.mulVec (b + u) = fun j => (z j : ℝ) := by
        have hbu : b + u = A.mulVec ((fun j => (z j : ℝ)) - v₀) := by
          dsimp [u, p₀]; rw [Matrix.mulVec_sub]; ext i; simp; ring
        rw [hbu, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
        ext i; simp
      rw [hpt] at hmemK'
      have hmemZ : (fun j => (z j : ℝ)) ∈ intLattice n := fun j => ⟨z j, rfl⟩
      have : (fun j => (z j : ℝ)) ∈ (∅ : Set (Fin n → ℝ)) := hK'_free ▸ ⟨hmemK', hmemZ⟩
      exact this
    obtain ⟨w, hw_ne, hw_le⟩ := exists_dual_short_vec_of_hole n hn A hA_det p₀ r hr_pos hhole
    rw [Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 hM_det)] at hw_le
    refine ⟨w, hw_ne, fun x hx y hy => ?_⟩
    let ux : Fin n → ℝ := M⁻¹.mulVec (x - v₀)
    let uy : Fin n → ℝ := M⁻¹.mulVec (y - v₀)
    have hdiff : x - y = M.mulVec (ux - uy) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_mul_inv,
        Matrix.one_mulVec, Matrix.one_mulVec]
      ext i; simp
    have hdot_eq : (fun i => (w i : ℝ)) ⬝ᵥ x - (fun i => (w i : ℝ)) ⬝ᵥ y =
        (Mᵀ.mulVec (fun i => (w i : ℝ))) ⬝ᵥ (ux - uy) := by
      rw [← dotProduct_sub, hdiff, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot_eq]
    have hcoord_le : ∀ i : Fin n,
        (Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i ≤
          2 * ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r := fun i => by
      have h1 : |(ux - uy) i| ≤ 2 := by
        calc |(ux - uy) i| = |ux i - uy i| := rfl
          _ ≤ |ux i| + |uy i| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (houter x (hK_sub hx) i) (houter y (hK_sub hy) i)
          _ = 2 := by norm_num
      calc (Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i
          ≤ |(Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i| := le_abs_self _
        _ = |(Mᵀ.mulVec (fun j => (w j : ℝ))) i| * |(ux - uy) i| := abs_mul _ _
        _ ≤ (((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r) * 2 :=
            mul_le_mul (hw_le i) h1 (abs_nonneg _) (by positivity)
        _ = 2 * ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r := by ring
    calc (Mᵀ.mulVec (fun i => (w i : ℝ))) ⬝ᵥ (ux - uy)
        = ∑ i : Fin n, (Mᵀ.mulVec (fun j => (w j : ℝ))) i * (ux - uy) i := rfl
      _ ≤ ∑ _i : Fin n, (2 * ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r) :=
          Finset.sum_le_sum fun i _ => hcoord_le i
      _ = (n : ℝ) * (2 * ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℝ) / r) := by simp
      _ = (flatnessConst n : ℝ) := by
          simp only [flatnessConst, r, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
            Nat.cast_one]
          field_simp
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, fun _ hx => hx.elim⟩
    intro h0
    simpa using congrFun h0 ⟨0, hn⟩

end Cslib.Geometry
