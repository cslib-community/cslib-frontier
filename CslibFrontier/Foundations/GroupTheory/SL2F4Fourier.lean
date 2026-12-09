/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Wedderburn–Artin / non-Abelian Fourier basis of `ℝ[SL₂(𝔽₄)]`

This module proves basis-free real Schur orthogonality for finite-group matrix representations
via the idempotent averaging projection `P(T) = |G|⁻¹ ∑ g, ρ₁(g) T ρ₂(g⁻¹)`, constructs all
five real irreducible representations `{1, ρ₃, ρ₃', ρ₄, ρ₅}` of `A₅ ≅ SL₂(𝔽₄)`
(`1² + 3² + 3² + 4² + 5² = 60`), verifies their complete character table, and establishes the
exact Wedderburn–Artin matrix-trace expansion of every real-valued function `φ : GF4.SL2 → ℝ`.

1. **Basis-free real Schur orthogonality (`schur_matrixCoeff_cross_eq_zero`,
   `schur_matrixCoeff_self`):** Over `ℝ`, the averaging operator `P` on `Matrix (Fin d₁) (Fin d₂) ℝ`
   is idempotent with `trace P = finrank (range P) = |G|⁻¹ ∑ g, trace(ρ₁ g) * trace(ρ₂ g⁻¹)`.
   When this normalized character inner product is `0`, `P = 0` gives cross orthogonality of
   matrix entries; when `ρ₁ = ρ₂`, `0 < d₁`, and the normalized inner product is `1` (i.e.,
   `∑ g, trace(ρ₁ g) * trace(ρ₁ g⁻¹) = |G|`), `range P = span {1}` gives
   `P(T) = (trace T / d₁) • 1` and exact self-orthogonality of matrix entries without requiring
   complexification or orthonormalization.
2. **The five real irreducible representations of `A₅` and `SL₂(𝔽₄)`:**
   * `1` (1D trivial),
   * `Cslib.icosahedralRep` / `Cslib.GF4.icosahedralRepSL2` (3D icosahedral representation `ρ₃`,
     reused from `CslibFrontier.Foundations.GroupTheory.IcosahedralRep`),
   * `Cslib.icosahedralConjRep` / `Cslib.GF4.icosahedralConjRepSL2` (3D outer-automorphism twist
     `ρ₃'` conjugating by the odd transposition `Equiv.swap 0 1`, swapping the two `5`-cycle
     classes `5A ↔ 5B`),
   * `Cslib.stdPermRep4` / `Cslib.GF4.stdPermRep4SL2` (4D standard permutation representation `ρ₄`
     on `{v : Fin 5 → ℝ | ∑ i, v i = 0}` in the integer basis `e_j - e_4`),
   * `Cslib.symTracelessRep5` / `Cslib.GF4.symTracelessRep5SL2` (5D symmetric traceless adjoint
     representation `ρ₅` acting by `X ↦ ρ₃(g) X ρ₃(g)ᵀ` in the integer basis
     `E₀₁+E₁₀, E₀₂+E₂₀, E₁₂+E₂₁, E₀₀-E₁₁, E₁₁-E₂₂`).
3. **Complete Wedderburn–Artin expansion (`GF4.exists_wedderburn_expansion_sl2GF4`):**
   Every function `φ : GF4.SL2 → ℝ` decomposes as
   `φ g = c₀ + (C₃ * ρ₃(g)).trace + (C₃' * ρ₃'(g)).trace + (C₄ * ρ₄(g)).trace + (C₅ * ρ₅(g)).trace`.
4. **Class-character formulas:** Exact traces on order-2 (`-1` in `ρ₃`), order-3 (`0` in `ρ₃`),
   and order-5 (`-1` in `ρ₄` across both `5A` and `5B`) elements of `SL₂(𝔽₄)`, together with
   distinctness of `ρ₃` and `ρ₃'` on every order-5 element.

## Main definitions

* `Cslib.icosahedralConjRep`, `Cslib.GF4.icosahedralConjRepSL2`: outer-automorphism conjugate 3D
  icosahedral representation `ρ₃'`.
* `Cslib.stdPermRep4`, `Cslib.GF4.stdPermRep4SL2`: 4D standard permutation representation `ρ₄`.
* `Cslib.symTracelessRep5`, `Cslib.GF4.symTracelessRep5SL2`: 5D traceless symmetric adjoint
  representation `ρ₅`.

## Main results

* `Cslib.schur_matrixCoeff_cross_eq_zero`, `Cslib.schur_matrixCoeff_self`: basis-free real Schur
  orthogonality for finite-group matrix representations.
* `Cslib.icosahedralConjRep_orthogonal`: orthogonality of every matrix in the image of
  `icosahedralConjRep`.
* `Cslib.trace_stdPermRep4`, `Cslib.trace_symTracelessRep5`: explicit character formulas for `ρ₄`
  and `ρ₅`.
* `Cslib.regularChar_a5`: regular-representation character identity
  `1 + 3 χ₃(g) + 3 χ₃'(g) + 4 χ₄(g) + 5 χ₅(g) = if g = 1 then 60 else 0`.
* `Cslib.GF4.trace_icosahedralRepSL2_of_orderOf_eq_two`,
  `Cslib.GF4.trace_icosahedralRepSL2_of_orderOf_eq_three`,
  `Cslib.GF4.trace_stdPermRep4SL2_of_orderOf_eq_five`,
  `Cslib.GF4.trace_icosahedralConjRepSL2_ne_of_orderOf_eq_five`: exact class-character extraction
  identities on `SL₂(𝔽₄)`.
* `Cslib.GF4.exists_wedderburn_expansion_sl2GF4`: complete real Wedderburn–Artin expansion for
  every function `φ : GF4.SL2 → ℝ`.
-/

public section

namespace Cslib

open Equiv Equiv.Perm Matrix Finset

/-! ### Section 1: Basis-free real Schur orthogonality via averaging projections -/

section Schur

variable {G : Type*} [Group G] [Fintype G]

/-- The group-averaging linear operator `T ↦ |G|⁻¹ ∑ g, ρ₁(g) T ρ₂(g⁻¹)` on `d₁ × d₂` real
matrices. -/
private noncomputable def avgMap {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ) :
    Matrix (Fin d₁) (Fin d₂) ℝ →ₗ[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ where
  toFun T := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (ρ₁ g).val * T * (ρ₂ g⁻¹).val
  map_add' S T := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c T := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

private theorem avgMap_equivariant {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ)
    (h : G) (T : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (ρ₁ h).val * avgMap ρ₁ ρ₂ T * (ρ₂ h⁻¹).val = avgMap ρ₁ ρ₂ T := by
  simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, map_mul, _root_.mul_inv_rev]
  change (ρ₁ h).val * ((ρ₁ g).val * T * (ρ₂ g⁻¹).val) * (ρ₂ h⁻¹).val =
    ((ρ₁ h).val * (ρ₁ g).val) * T * ((ρ₂ g⁻¹).val * (ρ₂ h⁻¹).val)
  simp only [Matrix.mul_assoc]

private theorem avgMap_idem {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ) :
    (avgMap ρ₁ ρ₂).comp (avgMap ρ₁ ρ₂) = avgMap ρ₁ ρ₂ := by
  ext T i j
  change (avgMap ρ₁ ρ₂ (avgMap ρ₁ ρ₂ T)) i j = (avgMap ρ₁ ρ₂ T) i j
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : avgMap ρ₁ ρ₂ (avgMap ρ₁ ρ₂ T) = avgMap ρ₁ ρ₂ T := by
    calc avgMap ρ₁ ρ₂ (avgMap ρ₁ ρ₂ T)
        = (Fintype.card G : ℝ)⁻¹ •
            ∑ g : G, (ρ₁ g).val * avgMap ρ₁ ρ₂ T * (ρ₂ g⁻¹).val := rfl
      _ = (Fintype.card G : ℝ)⁻¹ • ∑ _g : G, avgMap ρ₁ ρ₂ T := by
            congr 1
            exact Finset.sum_congr rfl fun g _ => avgMap_equivariant ρ₁ ρ₂ g T
      _ = (Fintype.card G : ℝ)⁻¹ • ((Fintype.card G : ℝ) • avgMap ρ₁ ρ₂ T) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = avgMap ρ₁ ρ₂ T := by
            rw [smul_smul, inv_mul_cancel₀ hcard, one_smul]
  rw [heq]

/-- Conjugation by an invertible matrix preserves matrix trace. -/
private theorem trace_unit_conj_eq {d : ℕ} (U : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) : (U.val * T * U⁻¹.val).trace = T.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hinv : U⁻¹.val * U.val = 1 := by
    have := congrArg Units.val (inv_mul_cancel U)
    simpa only [Units.val_mul, Units.val_one] using this
  rw [hinv, Matrix.one_mul]

/-- Over `ℝ`, the trace of an idempotent endomorphism equals the dimension of its range. -/
private theorem trace_eq_finrank_range_of_idempotent
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : V →ₗ[ℝ] V) (hP : P.comp P = P) :
    LinearMap.trace ℝ V P = (Module.finrank ℝ (LinearMap.range P) : ℝ) :=
  LinearMap.IsProj.trace (p := LinearMap.range P)
    ⟨LinearMap.mem_range_self P, fun _ ⟨w, hw⟩ => hw ▸ LinearMap.congr_fun hP w⟩

/-- Helper evaluating `(A * Matrix.single j l 1 * B) i k = A i j * B l k`. -/
private theorem mul_single_mul_apply {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℝ) (B : Matrix (Fin d₂) (Fin d₂) ℝ)
    (i j : Fin d₁) (k l : Fin d₂) :
    (A * Matrix.single j l (1 : ℝ) * B) i k = A i j * B l k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply_same, mul_one]
    · intro a _ ha
      simp only [Matrix.single_apply, ha.symm, false_and, ↓reduceIte, mul_zero]
    · intro h; exact absurd (mem_univ j) h
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro a _
    simp only [Matrix.single_apply, hb.symm, and_false, ↓reduceIte, mul_zero]
  · intro h; exact absurd (mem_univ l) h

private theorem trace_avgMap {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ) :
    LinearMap.trace ℝ _ (avgMap ρ₁ ρ₂) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (ρ₁ g).val.trace * (ρ₂ g⁻¹).val.trace := by
  let b := Matrix.stdBasis ℝ (Fin d₁) (Fin d₂)
  have hrepr : ∀ (M : Matrix (Fin d₁) (Fin d₂) ℝ) (p : Fin d₁ × Fin d₂),
      b.repr M p = M p.1 p.2 := by
    rintro M ⟨i, j⟩
    have hsum := congrFun (congrFun (b.sum_repr M) i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hsum
    rw [Finset.sum_eq_single (i, j)] at hsum
    · simpa only [b, Matrix.stdBasis_eq_single, Matrix.single_apply_same, mul_one] using hsum
    · rintro ⟨a, c⟩ _ hq
      have hne : ¬ (a = i ∧ c = j) := fun h => hq (Prod.ext h.1 h.2)
      simp only [b, Matrix.stdBasis_eq_single, Matrix.single_apply, hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (mem_univ (i, j)) h
  rw [LinearMap.trace_eq_matrix_trace ℝ b (avgMap ρ₁ ρ₂), Matrix.trace]
  have hdiag : ∀ p : Fin d₁ × Fin d₂,
      (LinearMap.toMatrix b b (avgMap ρ₁ ρ₂)) p p =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (ρ₁ g).val p.1 p.1 * (ρ₂ g⁻¹).val p.2 p.2 := by
    rintro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, hrepr]
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, b, Matrix.stdBasis_eq_single]
    congr 1
    exact Finset.sum_congr rfl fun g _ => mul_single_mul_apply (ρ₁ g).val (ρ₂ g⁻¹).val i i j j
  simp only [Matrix.diag_apply, hdiag, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Basis-free real Schur cross-orthogonality:** if two real matrix representations `ρ₁, ρ₂` of a
finite group `G` have orthogonal characters `∑ g, trace(ρ₁ g) * trace(ρ₂ g⁻¹) = 0`, then all pairs
of matrix coefficients satisfy `∑ g, (ρ₁ g) i j * (ρ₂ g⁻¹) l k = 0`. -/
theorem schur_matrixCoeff_cross_eq_zero {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ)
    (hchar : ∑ g : G, (ρ₁ g).val.trace * (ρ₂ g⁻¹).val.trace = 0)
    (i : Fin d₁) (j : Fin d₁) (k : Fin d₂) (l : Fin d₂) :
    ∑ g : G, (ρ₁ g).val i j * (ρ₂ g⁻¹).val l k = 0 := by
  have htr : (Module.finrank ℝ (LinearMap.range (avgMap ρ₁ ρ₂)) : ℝ) = 0 := by
    rw [← trace_eq_finrank_range_of_idempotent (avgMap ρ₁ ρ₂) (avgMap_idem ρ₁ ρ₂),
      trace_avgMap, hchar, mul_zero]
  have hbot : LinearMap.range (avgMap ρ₁ ρ₂) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp htr)
  have hzero : avgMap ρ₁ ρ₂ (Matrix.single j l (1 : ℝ)) = 0 := by
    have hmem : avgMap ρ₁ ρ₂ (Matrix.single j l (1 : ℝ)) ∈ (⊥ : Submodule ℝ _) :=
      hbot ▸ LinearMap.mem_range_self (avgMap ρ₁ ρ₂) (Matrix.single j l 1)
    exact (Submodule.mem_bot ℝ).mp hmem
  have hentry : (avgMap ρ₁ ρ₂ (Matrix.single j l (1 : ℝ))) i k = 0 := by
    rw [hzero, Matrix.zero_apply]
  have hcard : (Fintype.card G : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, mul_eq_zero, hcard, false_or] at hentry
  rw [← hentry]
  exact Finset.sum_congr rfl fun g _ => (mul_single_mul_apply (ρ₁ g).val (ρ₂ g⁻¹).val i j k l).symm

/-- **Basis-free real Schur self-orthogonality:** if a `d`-dimensional real matrix representation
`ρ` satisfies `∑ g, trace(ρ g) * trace(ρ g⁻¹) = |G|` (real absolutely irreducible), then
`∑ g, (ρ g) i j * (ρ g⁻¹) l k = (|G| / d) * δ_{i, k} * δ_{j, l}`. -/
theorem schur_matrixCoeff_self {d : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hchar : ∑ g : G, (ρ g).val.trace * (ρ g⁻¹).val.trace = (Fintype.card G : ℝ))
    (i j k l : Fin d) :
    ∑ g : G, (ρ g).val i j * (ρ g⁻¹).val l k =
      ((Fintype.card G : ℝ) / (d : ℝ)) * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have hd : 0 < d := i.pos
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfin : Module.finrank ℝ (LinearMap.range (avgMap ρ ρ)) = 1 := by
    have htr : (Module.finrank ℝ (LinearMap.range (avgMap ρ ρ)) : ℝ) = 1 := by
      rw [← trace_eq_finrank_range_of_idempotent (avgMap ρ ρ) (avgMap_idem ρ ρ),
        trace_avgMap, hchar, inv_mul_cancel₀ hcard_ne]
    exact_mod_cast htr
  have hone_avg : avgMap ρ ρ (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one]
    have hmul : ∀ g : G, (ρ g).val * (ρ g⁻¹).val = 1 := fun g => by
      have := congrArg Units.val (map_mul ρ g g⁻¹)
      simpa only [mul_inv_cancel, map_one, Units.val_one, Units.val_mul] using this.symm
    simp only [hmul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hone_ne : (1 : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := by
    intro h
    have := congrFun (congrFun h i) i
    simp only [Matrix.one_apply_eq, Matrix.zero_apply, one_ne_zero] at this
  have hspan : Submodule.span ℝ {(1 : Matrix (Fin d) (Fin d) ℝ)} =
      LinearMap.range (avgMap ρ ρ) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨1, hone_avg⟩
    · rw [finrank_span_singleton hone_ne, hfin]
  have havg_eq : ∀ T : Matrix (Fin d) (Fin d) ℝ,
      avgMap ρ ρ T = (T.trace / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro T
    have hmem : avgMap ρ ρ T ∈ Submodule.span ℝ {(1 : Matrix (Fin d) (Fin d) ℝ)} :=
      hspan ▸ LinearMap.mem_range_self (avgMap ρ ρ) T
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have htr_lhs : (avgMap ρ ρ T).trace = T.trace := by
      simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul, Matrix.trace_sum,
        smul_eq_mul, map_inv, trace_unit_conj_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    have htr_rhs : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = c * (d : ℝ) := by
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hc_eq : c = T.trace / (d : ℝ) := by
      rw [eq_div_iff hd_ne, ← htr_rhs, hc, htr_lhs]
    rw [← hc, hc_eq]
  have hentry := congrFun (congrFun (havg_eq (Matrix.single j l (1 : ℝ))) i) k
  have htr_single : (Matrix.single j l (1 : ℝ)).trace = if j = l then 1 else 0 := by
    by_cases h : j = l
    · subst h; simp [Matrix.trace_single_eq_same]
    · simp [h, Matrix.trace_single_eq_of_ne _ _ _ h]
  have hlhs : (avgMap ρ ρ (Matrix.single j l (1 : ℝ))) i k =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (ρ g).val i j * (ρ g⁻¹).val l k := by
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun g _ => mul_single_mul_apply (ρ g).val (ρ g⁻¹).val i j k l
  rw [hlhs, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, htr_single] at hentry
  have hmul_card := congrArg ((Fintype.card G : ℝ) * ·) hentry
  rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hmul_card
  rw [hmul_card]
  ring

end Schur

/-! ### Section 2: `SO(3, ℝ)` Cayley–Hamilton and finite-order trace identities -/

private theorem so3_adjugate_eq_transpose {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) : M.adjugate = Mᵀ := by
  calc M.adjugate = (Mᵀ * M) * M.adjugate := by rw [horth, Matrix.one_mul]
    _ = Mᵀ * (M * M.adjugate) := Matrix.mul_assoc _ _ _
    _ = Mᵀ * (M.det • 1) := by rw [Matrix.mul_adjugate]
    _ = Mᵀ := by rw [hdet, one_smul, Matrix.mul_one]

private theorem trace_adjugate_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * M.adjugate.trace = M.trace ^ 2 - (M * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.adjugate_fin_three, Matrix.of_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem so3_trace_sq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) :
    (M * M).trace = M.trace ^ 2 - 2 * M.trace := by
  have h1 := trace_adjugate_fin_three M
  rw [so3_adjugate_eq_transpose horth hdet, Matrix.trace_transpose] at h1
  linarith

private theorem cayley_hamilton_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M * M * M - M.trace • (M * M) + M.adjugate.trace • M - M.det • 1 = 0 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Matrix.zero_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]; ring)

private theorem so3_cayley_hamilton {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) :
    M * M * M - M.trace • (M * M) + M.trace • M - 1 = 0 := by
  have h := cayley_hamilton_fin_three M
  rwa [so3_adjugate_eq_transpose horth hdet, Matrix.trace_transpose, hdet, one_smul] at h

private theorem so3_eq_one_of_trace_eq_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (htr : M.trace = 3) : M = 1 := by
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, (M i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2 = 0 := by
    have hdiag : (Mᵀ * M).trace = 3 := by
      rw [horth, Matrix.trace_one, Fintype.card_fin]
      norm_num
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three] at hdiag htr
    simp only [Fin.sum_univ_three, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linarith
  refine Matrix.ext fun i j => ?_
  have hi : ∑ j' : Fin 3, (M i j' - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j') ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum i (mem_univ i)
  have hij : (M i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)

private theorem so3_trace_eq_zero_of_cube {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) (hne : M ≠ 1) (hcube : M * M * M = 1) :
    M.trace = 0 := by
  have hch := so3_cayley_hamilton horth hdet
  rw [hcube] at hch
  have hsmul : M.trace • (M - M * M) = 0 := by
    rw [smul_sub]
    calc M.trace • M - M.trace • (M * M)
        = 1 - M.trace • (M * M) + M.trace • M - 1 := by abel
      _ = 0 := hch
  rcases smul_eq_zero.mp hsmul with ht | hdiff
  · exact ht
  · exfalso
    apply hne
    have hMM : M = M * M := sub_eq_zero.mp hdiff
    calc M = (Mᵀ * M) * M := by rw [horth, Matrix.one_mul]
      _ = Mᵀ * (M * M) := Matrix.mul_assoc _ _ _
      _ = Mᵀ * M := by rw [← hMM]
      _ = 1 := horth

/-- A nontrivial element `y` with `y ^ 5 = 1` satisfies `y * y ≠ 1` and `y ^ 3 ≠ 1`. -/
private theorem sq_and_cube_ne_one_of_pow_five {M : Type*} [Monoid M] {y : M}
    (hne : y ≠ 1) (h5 : y ^ 5 = 1) : y * y ≠ 1 ∧ y ^ 3 ≠ 1 :=
  ⟨fun hsq => hne (by
      calc y = (y * y) * (y * y) * y := by rw [hsq, one_mul, one_mul]
        _ = y ^ 5 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := h5),
   fun hcube => hne (by
      calc y = y ^ 5 * y := by rw [h5, one_mul]
        _ = y ^ (3 * 2) := by rw [← pow_succ]
        _ = (y ^ 3) ^ 2 := pow_mul y 3 2
        _ = 1 := by rw [hcube, one_pow])⟩

private theorem so3_trace_five_cycle {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) (hne : M ≠ 1) (hfive : M ^ 5 = 1) :
    M.trace ^ 2 - M.trace - 1 = 0 ∧ (M * M).trace = 1 - M.trace := by
  have hsq1 : (M * M).trace = M.trace ^ 2 - 2 * M.trace := so3_trace_sq horth hdet
  have horth2 : (M * M)ᵀ * (M * M) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, horth, Matrix.one_mul,
      horth]
  have hdet2 : (M * M).det = 1 := by rw [Matrix.det_mul, hdet, mul_one]
  have hsq2 : ((M * M) * (M * M)).trace = (M * M).trace ^ 2 - 2 * (M * M).trace :=
    so3_trace_sq horth2 hdet2
  have hpow4 : (M * M) * (M * M) = Mᵀ := by
    have h4mul : ((M * M) * (M * M)) * M = 1 := by
      have h5 : M ^ 5 = ((M * M) * (M * M)) * M := by
        simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      rw [← h5, hfive]
    have hMT : M * Mᵀ = 1 := mul_eq_one_comm.mp horth
    calc (M * M) * (M * M)
        = ((M * M) * (M * M)) * (M * Mᵀ) := by rw [hMT, Matrix.mul_one]
      _ = (((M * M) * (M * M)) * M) * Mᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = Mᵀ := by rw [h4mul, Matrix.one_mul]
  rw [hpow4, Matrix.trace_transpose] at hsq2
  have hfac : M.trace * (M.trace - 3) * (M.trace ^ 2 - M.trace - 1) = 0 := by
    have hpoly : M.trace * (M.trace - 3) * (M.trace ^ 2 - M.trace - 1) =
        (M.trace ^ 2 - 2 * M.trace) ^ 2 - 2 * (M.trace ^ 2 - 2 * M.trace) - M.trace := by ring
    rw [hpoly, ← hsq1]
    linarith
  have hne3 : M.trace ≠ 3 := fun h => hne (so3_eq_one_of_trace_eq_three horth h)
  have hne0 : M.trace ≠ 0 := by
    intro ht0
    have hch := so3_cayley_hamilton horth hdet
    rw [ht0, zero_smul, zero_smul, sub_zero, add_zero] at hch
    have hcube : M ^ 3 = 1 := by
      have h3 : M ^ 3 = M * M * M := by simp only [pow_succ, pow_zero, one_mul]
      rw [h3]
      exact sub_eq_zero.mp hch
    exact (sq_and_cube_ne_one_of_pow_five hne hfive).2 hcube
  have hquad : M.trace ^ 2 - M.trace - 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h12 | hq
    · rcases mul_eq_zero.mp h12 with h0 | h3
      · exact absurd h0 hne0
      · exact absurd (sub_eq_zero.mp h3) hne3
    · exact hq
  exact ⟨hquad, by linarith⟩

/-! ### Section 3: The five real irreducible representations of `A₅` and `SL₂(𝔽₄)` -/

private def a5SwapAut : alternatingGroup (Fin 5) →* alternatingGroup (Fin 5) where
  toFun g :=
    ⟨Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹, by
      rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
        Perm.mem_alternatingGroup.mp g.property, mul_one, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    change Equiv.swap (0 : Fin 5) 1 * (a.val * b.val) * (Equiv.swap (0 : Fin 5) 1)⁻¹ =
      (Equiv.swap (0 : Fin 5) 1 * a.val * (Equiv.swap (0 : Fin 5) 1)⁻¹) *
        (Equiv.swap (0 : Fin 5) 1 * b.val * (Equiv.swap (0 : Fin 5) 1)⁻¹)
    group)

private theorem a5SwapAut_invol (g : alternatingGroup (Fin 5)) :
    a5SwapAut (a5SwapAut g) = g := by
  apply Subtype.ext
  change Equiv.swap (0 : Fin 5) 1 *
    (Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹) *
    (Equiv.swap (0 : Fin 5) 1)⁻¹ = g.val
  have hs : Equiv.swap (0 : Fin 5) 1 * Equiv.swap (0 : Fin 5) 1 = 1 := Equiv.swap_mul_self _ _
  have hsi : (Equiv.swap (0 : Fin 5) 1)⁻¹ = Equiv.swap (0 : Fin 5) 1 :=
    inv_eq_of_mul_eq_one_left hs
  rw [hsi]
  calc Equiv.swap 0 1 * (Equiv.swap 0 1 * g.val * Equiv.swap 0 1) * Equiv.swap 0 1
      = (Equiv.swap 0 1 * Equiv.swap 0 1) * g.val * (Equiv.swap 0 1 * Equiv.swap 0 1) := by group
    _ = g.val := by rw [hs, one_mul, mul_one]

/-- **Outer-automorphism conjugate 3D icosahedral representation `ρ₃'` of `A₅`**, obtained by
conjugating `g ∈ alternatingGroup (Fin 5)` by the odd transposition `Equiv.swap 0 1` before
applying `Cslib.icosahedralRep`. This swaps the two `5`-cycle conjugacy classes `5A ↔ 5B`. -/
noncomputable def icosahedralConjRep :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  icosahedralRep.comp a5SwapAut

/-- Explicit defining equation for `icosahedralConjRep` via conjugation by `Equiv.swap 0 1`. -/
theorem icosahedralConjRep_val_eq (g : alternatingGroup (Fin 5))
    (h : Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹ ∈
      alternatingGroup (Fin 5)) :
    (icosahedralConjRep g).val =
      (icosahedralRep ⟨Equiv.swap 0 1 * g.val * (Equiv.swap 0 1)⁻¹, h⟩).val := by rfl

/-- Every matrix in the image of `icosahedralConjRep` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralConjRep_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralConjRep g).valᵀ * (icosahedralConjRep g).val = 1 :=
  icosahedralRep_orthogonal (a5SwapAut g)

/-- Defining equation of `icosahedralConjRep`: conjugation of `g ∈ A₅` by `Equiv.swap 0 1`
followed by `icosahedralRep`. -/
theorem icosahedralConjRep_apply (g : alternatingGroup (Fin 5)) :
    icosahedralConjRep g =
      icosahedralRep
        ⟨Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹, by
          rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
            Perm.mem_alternatingGroup.mp g.property, mul_one, mul_inv_cancel]⟩ := by
  rfl

private theorem stdPermMat4_one :
    (Matrix.of fun (i j : Fin 4) =>
      (if (1 : Perm (Fin 5)) j.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if (1 : Perm (Fin 5)) 4 = i.castSucc then 1 else 0)) = 1 := by
  refine Matrix.ext fun i j => ?_
  have h4 : (4 : Fin 5) ≠ i.castSucc := fun h => by
    have := congrArg Fin.val h
    have hi := i.isLt
    simp only [Fin.val_castSucc] at this
    omega
  simp only [Matrix.of_apply, Perm.coe_one, id_eq, Matrix.one_apply, h4, ↓reduceIte, sub_zero]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective 4 h).symm
    simp [hij, hji]

private theorem stdPermMat4_mul (π σ : Perm (Fin 5)) :
    (Matrix.of fun (i j : Fin 4) =>
      (if (π * σ) j.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if (π * σ) 4 = i.castSucc then 1 else 0)) =
    (Matrix.of fun (i k : Fin 4) =>
      (if π k.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if π 4 = i.castSucc then 1 else 0)) *
    (Matrix.of fun (k j : Fin 4) =>
      (if σ j.castSucc = k.castSucc then (1 : ℝ) else 0) -
        (if σ 4 = k.castSucc then 1 else 0)) := by
  have hsum_delta : ∀ (i : Fin 4) (a : Fin 5),
      (∑ k : Fin 4,
        ((if π k.castSucc = i.castSucc then (1 : ℝ) else 0) -
          (if π 4 = i.castSucc then 1 else 0)) *
        (if a = k.castSucc then 1 else 0)) =
      (if π a = i.castSucc then (1 : ℝ) else 0) - (if π 4 = i.castSucc then 1 else 0) := by
    intro i a
    by_cases ha4 : a = 4
    · subst ha4
      rw [sub_self, Finset.sum_eq_zero]
      intro k _
      have hne : (4 : Fin 5) ≠ k.castSucc := fun h => by
        have := congrArg Fin.val h; have hk := k.isLt; simp only [Fin.val_castSucc] at this; omega
      simp [hne]
    · have ha_lt : a.val < 4 := by
        have := a.isLt
        have : a.val ≠ 4 := fun h => ha4 (Fin.ext h)
        omega
      let k₀ : Fin 4 := ⟨a.val, ha_lt⟩
      have ha_eq : a = k₀.castSucc := Fin.ext rfl
      rw [Finset.sum_eq_single k₀]
      · simp [ha_eq]
      · intro k _ hk
        have hne : a ≠ k.castSucc := fun h =>
          hk (Fin.castSucc_injective 4 (ha_eq.symm.trans h)).symm
        simp [hne]
      · intro h; exact absurd (mem_univ k₀) h
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, hsum_delta,
    Perm.mul_apply, sub_sub_sub_cancel_right]
  rfl

/-- **4D standard permutation representation `ρ₄` of `A₅`** on `{v : Fin 5 → ℝ | ∑ i, v i = 0}` in
the pure-integer basis `b_j = e_j - e_4` (`j : Fin 4`). -/
def stdPermRep4 :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 4) ℝ where
  toFun g :=
    { val := Matrix.of fun i j =>
        (if g.val j.castSucc = i.castSucc then (1 : ℝ) else 0) -
          (if g.val 4 = i.castSucc then 1 else 0)
      inv := Matrix.of fun i j =>
        (if g.val⁻¹ j.castSucc = i.castSucc then (1 : ℝ) else 0) -
          (if g.val⁻¹ 4 = i.castSucc then 1 else 0)
      val_inv := by rw [← stdPermMat4_mul, mul_inv_cancel, stdPermMat4_one]
      inv_val := by rw [← stdPermMat4_mul, inv_mul_cancel, stdPermMat4_one] }
  map_one' := Units.ext stdPermMat4_one
  map_mul' a b := Units.ext (stdPermMat4_mul a.val b.val)

/-- Explicit entry formula for `stdPermRep4` in the basis `b_j = e_j - e_4`. -/
theorem stdPermRep4_val_apply (g : alternatingGroup (Fin 5)) (i j : Fin 4) :
    (stdPermRep4 g).val i j =
      (if g.val j.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if g.val 4 = i.castSucc then 1 else 0) := by rfl

/-- Explicit character formula for `stdPermRep4`: `trace(ρ₄ g) = #{i : Fin 5 | g i = i} - 1`. -/
theorem trace_stdPermRep4 (g : alternatingGroup (Fin 5)) :
    (stdPermRep4 g).val.trace =
      ((Finset.univ.filter fun i : Fin 5 => g.val i = i).card : ℝ) - 1 := by
  change (∑ i : Fin 4,
    ((if g.val i.castSucc = i.castSucc then (1 : ℝ) else 0) -
      (if g.val 4 = i.castSucc then 1 else 0))) = _
  rw [Finset.sum_sub_distrib]
  have hcast :
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card =
        (Finset.univ.filter fun i : Fin 4 => g.val i.castSucc = i.castSucc).card +
          if g.val 4 = 4 then 1 else 0 := by
    have hsplit : (Finset.univ : Finset (Fin 5)) =
        insert 4 (Finset.univ.map Fin.castSuccEmb) := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        true_and, true_iff]
      by_cases ha : a = 4
      · exact Or.inl ha
      · right
        have hlt : a.val < 4 := by
          have := a.isLt; have : a.val ≠ 4 := fun h => ha (Fin.ext h); omega
        exact ⟨⟨a.val, hlt⟩, Fin.ext rfl⟩
    have h4not : (4 : Fin 5) ∉ Finset.univ.map Fin.castSuccEmb := by
      intro hm
      obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hm
      have := congrArg Fin.val hk
      have hkl := k.isLt
      simp only [Fin.castSuccEmb_apply, Fin.val_castSucc] at this
      omega
    rw [hsplit, Finset.filter_insert]
    split_ifs with h4
    · rw [Finset.card_insert_of_notMem (fun hm => h4not (Finset.mem_filter.mp hm).1),
        Finset.filter_map, Finset.card_map]
      rfl
    · rw [Finset.filter_map, Finset.card_map, add_zero]
      rfl
  have hsum1 : (∑ i : Fin 4, if g.val i.castSucc = i.castSucc then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin 4 => g.val i.castSucc = i.castSucc).card : ℝ) := by
    rw [Finset.sum_boole]
  have hsum2 : (∑ i : Fin 4, if g.val 4 = i.castSucc then (1 : ℝ) else 0) =
      if g.val 4 = 4 then 0 else 1 := by
    by_cases h4 : g.val 4 = 4
    · rw [ite_eq_left h4, Finset.sum_eq_zero]
      intro i _
      have hne : (4 : Fin 5) ≠ i.castSucc := fun h => by
        have := congrArg Fin.val h; have hi := i.isLt; simp only [Fin.val_castSucc] at this; omega
      simp [h4, hne]
    · rw [ite_eq_right h4]
      let i₀ : Fin 4 := ⟨(g.val 4).val, by
        have := (g.val 4).isLt; have : (g.val 4).val ≠ 4 := fun h => h4 (Fin.ext h); omega⟩
      have heq : g.val 4 = i₀.castSucc := Fin.ext rfl
      rw [Finset.sum_eq_single i₀]
      · simp [heq]
      · intro i _ hi
        have hne : g.val 4 ≠ i.castSucc := fun h =>
          hi (Fin.castSucc_injective 4 (heq.symm.trans h)).symm
        simp [hne]
      · intro h; exact absurd (mem_univ i₀) h
  rw [hsum1, hsum2, hcast]
  split_ifs <;> push_cast <;> ring

/-- Pure-integer basis `{E₀₁+E₁₀, E₀₂+E₂₀, E₁₂+E₂₁, E₀₀-E₁₁, E₁₁-E₂₂}` of traceless symmetric
`3 × 3` real matrices. -/
@[expose] def symBasis5 : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | ⟨3, _⟩ => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | ⟨4, _⟩ => !![0, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Coordinate extraction functional on traceless symmetric `3 × 3` matrices relative to
`symBasis5`. -/
@[expose] def symCoord5 (Y : Matrix (Fin 3) (Fin 3) ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => Y 0 1
  | ⟨1, _⟩ => Y 0 2
  | ⟨2, _⟩ => Y 1 2
  | ⟨3, _⟩ => Y 0 0
  | ⟨4, _⟩ => -Y 2 2

private theorem symBasis5_symm (j : Fin 5) : (symBasis5 j)ᵀ = symBasis5 j := by
  refine Matrix.ext fun r s => ?_
  fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [symBasis5]

private theorem symBasis5_trace (j : Fin 5) : (symBasis5 j).trace = 0 := by
  fin_cases j <;> simp [symBasis5, Matrix.trace, Fin.sum_univ_three]

private theorem symBasis5_repr {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Yᵀ = Y) (htr : Y.trace = 0) :
    Y = ∑ k : Fin 5, symCoord5 Y k • symBasis5 k := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  have h10 : Y 1 0 = Y 0 1 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 1
  have h20 : Y 2 0 = Y 0 2 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym 0) 2
  have h21 : Y 2 1 = Y 1 2 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym 1) 2
  refine Matrix.ext fun r s => ?_
  fin_cases r <;> fin_cases s <;>
    (simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_five, symCoord5, symBasis5,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue]; linarith)

private theorem symCoord5_sum (f : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 5) :
    symCoord5 (∑ k : Fin 5, f k) i = ∑ k : Fin 5, symCoord5 (f k) i := by
  fin_cases i <;> simp [symCoord5, Matrix.sum_apply]

private theorem symCoord5_smul (c : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 5) :
    symCoord5 (c • Y) i = c * symCoord5 Y i := by
  fin_cases i <;> simp [symCoord5, Matrix.smul_apply]

private theorem symTracelessMat5_one :
    (Matrix.of fun i j : Fin 5 =>
      symCoord5 ((1 : Matrix (Fin 3) (Fin 3) ℝ) * symBasis5 j * 1ᵀ) i) = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [symCoord5, symBasis5]

private theorem symTracelessMat5_mul {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (Matrix.of fun i j : Fin 5 => symCoord5 ((Q₁ * Q₂) * symBasis5 j * (Q₁ * Q₂)ᵀ) i) =
    (Matrix.of fun i k : Fin 5 => symCoord5 (Q₁ * symBasis5 k * Q₁ᵀ) i) *
    (Matrix.of fun k j : Fin 5 => symCoord5 (Q₂ * symBasis5 j * Q₂ᵀ) k) := by
  refine Matrix.ext fun i j => ?_
  set Y := Q₂ * symBasis5 j * Q₂ᵀ
  have hY_sym : Yᵀ = Y := by
    simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, symBasis5_symm,
      Matrix.mul_assoc]
  have hY_tr : Y.trace = 0 := by
    simp only [Y]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂, Matrix.one_mul, symBasis5_trace]
  have hconj : (Q₁ * Q₂) * symBasis5 j * (Q₁ * Q₂)ᵀ =
      ∑ k : Fin 5, symCoord5 Y k • (Q₁ * symBasis5 k * Q₁ᵀ) := by
    calc (Q₁ * Q₂) * symBasis5 j * (Q₁ * Q₂)ᵀ
        = Q₁ * Y * Q₁ᵀ := by simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q₁ * (∑ k : Fin 5, symCoord5 Y k • symBasis5 k) * Q₁ᵀ := by
            rw [← symBasis5_repr hY_sym hY_tr]
      _ = ∑ k : Fin 5, symCoord5 Y k • (Q₁ * symBasis5 k * Q₁ᵀ) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, hconj, symCoord5_sum, symCoord5_smul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **5D symmetric traceless adjoint representation `ρ₅` of `A₅`**, given by the conjugation action
`X ↦ ρ₃(g) X ρ₃(g)ᵀ` on traceless symmetric `3 × 3` matrices in the integer basis
`E₀₁+E₁₀, E₀₂+E₂₀, E₁₂+E₂₁, E₀₀-E₁₁, E₁₁-E₂₂`. -/
noncomputable def symTracelessRep5 :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 5) ℝ where
  toFun g :=
    { val := Matrix.of fun i j =>
        symCoord5 ((icosahedralRep g).val * symBasis5 j * (icosahedralRep g).valᵀ) i
      inv := Matrix.of fun i j =>
        symCoord5 ((icosahedralRep g⁻¹).val * symBasis5 j * (icosahedralRep g⁻¹).valᵀ) i
      val_inv := by
        rw [← symTracelessMat5_mul (icosahedralRep_orthogonal g⁻¹)]
        have hmul : (icosahedralRep g).val * (icosahedralRep g⁻¹).val = 1 := by
          have := congrArg Subtype.val (map_mul icosahedralRep g g⁻¹)
          simpa only [mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one,
            Matrix.SpecialLinearGroup.coe_mul] using this.symm
        rw [hmul]
        exact symTracelessMat5_one
      inv_val := by
        rw [← symTracelessMat5_mul (icosahedralRep_orthogonal g)]
        have hmul : (icosahedralRep g⁻¹).val * (icosahedralRep g).val = 1 := by
          have := congrArg Subtype.val (map_mul icosahedralRep g⁻¹ g)
          simpa only [inv_mul_cancel, map_one, Matrix.SpecialLinearGroup.coe_one,
            Matrix.SpecialLinearGroup.coe_mul] using this.symm
        rw [hmul]
        exact symTracelessMat5_one }
  map_one' := Units.ext (by
    dsimp only [Units.val_one]
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]
    exact symTracelessMat5_one)
  map_mul' a b := Units.ext (by
    dsimp only [Units.val_mul]
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact symTracelessMat5_mul (icosahedralRep_orthogonal b))

/-- Explicit entry formula for `symTracelessRep5`. -/
theorem symTracelessRep5_val_apply (g : alternatingGroup (Fin 5)) (i j : Fin 5) :
    (symTracelessRep5 g).val i j =
      symCoord5 ((icosahedralRep g).val * symBasis5 j * (icosahedralRep g).valᵀ) i := by rfl

/-- Explicit character formula for `symTracelessRep5`:
`trace(ρ₅ g) = (trace(ρ₃ g)² + trace(ρ₃ (g²))) / 2 - 1`. -/
theorem trace_symTracelessRep5 (g : alternatingGroup (Fin 5)) :
    (symTracelessRep5 g).val.trace =
      ((icosahedralRep g).val.trace ^ 2 + (icosahedralRep (g ^ 2)).val.trace) / 2 - 1 := by
  set Q := (icosahedralRep g).val
  have hsq : (icosahedralRep (g ^ 2)).val = Q * Q := by
    rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, sq]
  have horth11 : (Qᵀ * Q) 1 1 = 1 := by
    rw [icosahedralRep_orthogonal g, Matrix.one_apply_eq]
  rw [hsq]
  change (∑ i : Fin 5, symCoord5 (Q * symBasis5 i * Qᵀ) i) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at horth11
  simp only [Fin.sum_univ_five, symCoord5, symBasis5, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  linarith

namespace GF4

/-- Outer-automorphism conjugate 3D icosahedral representation `ρ₃'` on `SL₂(𝔽₄)`. -/
@[expose] noncomputable def icosahedralConjRepSL2 :
    GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  icosahedralConjRep.comp sl2GF4EquivAlternatingGroup.toMonoidHom

/-- 4D standard permutation representation `ρ₄` on `SL₂(𝔽₄)`. -/
@[expose] noncomputable def stdPermRep4SL2 :
    GF4.SL2 →* Matrix.GeneralLinearGroup (Fin 4) ℝ :=
  stdPermRep4.comp sl2GF4EquivAlternatingGroup.toMonoidHom

/-- 5D symmetric traceless adjoint representation `ρ₅` on `SL₂(𝔽₄)`. -/
@[expose] noncomputable def symTracelessRep5SL2 :
    GF4.SL2 →* Matrix.GeneralLinearGroup (Fin 5) ℝ :=
  symTracelessRep5.comp sl2GF4EquivAlternatingGroup.toMonoidHom

end GF4

/-! ### Section 4: Explicit 5-class partition of `A₅` and character table -/

private def a5P2 : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
private def a5P3 : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 4 2
private def a5P5 : Perm (Fin 5) := Equiv.addRight (1 : Fin 5)

private def a5Pv : Fin 4 → Perm (Fin 5)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => a5P2
  | ⟨2, _⟩ => a5P3 * a5P2 * a5P3 ^ 2
  | ⟨3, _⟩ => a5P3 ^ 2 * a5P2 * a5P3

private theorem a5P2_mem : a5P2 ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩

private theorem a5P3_mem : a5P3 ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨4, 2, by decide, rfl⟩

private theorem a5P5_mem : a5P5 ∈ alternatingGroup (Fin 5) :=
  Perm.mem_alternatingGroup.mpr (by decide)

private def a5C5 : alternatingGroup (Fin 5) := ⟨a5P5, a5P5_mem⟩

private theorem a5C5_pow_five : a5C5 ^ 5 = 1 :=
  Subtype.ext (Perm.ext fun x => by fin_cases x <;> decide)

private theorem a5C5_ne_one : a5C5 ≠ 1 := fun h =>
  absurd (congrFun (congrArg (fun g : alternatingGroup (Fin 5) => (g.val : Fin 5 → Fin 5)) h) 0)
    (by decide)

private theorem card_A5_eq_60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

private def a5ParamFun : Fin 5 × Fin 4 × Fin 3 → Perm (Fin 5)
  | (j, i, c) => a5P5 ^ j.val * (a5Pv i * a5P3 ^ c.val)

private theorem a5ParamFun_mem (p : Fin 5 × Fin 4 × Fin 3) :
    a5ParamFun p ∈ alternatingGroup (Fin 5) := by
  rcases p with ⟨j, i, c⟩
  refine mul_mem (pow_mem a5P5_mem j.val) (mul_mem ?_ (pow_mem a5P3_mem c.val))
  fin_cases i
  · exact one_mem _
  · exact a5P2_mem
  · exact mul_mem (mul_mem a5P3_mem a5P2_mem) (pow_mem a5P3_mem 2)
  · exact mul_mem (mul_mem (pow_mem a5P3_mem 2) a5P2_mem) a5P3_mem

private noncomputable def a5Equiv : Fin 5 × Fin 4 × Fin 3 ≃ alternatingGroup (Fin 5) :=
  Equiv.ofBijective (fun p => ⟨a5ParamFun p, a5ParamFun_mem p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        rintro ⟨j₁, i₁, c₁⟩ ⟨j₂, i₂, c₂⟩ h
        have hv : ∀ x : Fin 5, a5ParamFun (j₁, i₁, c₁) x = a5ParamFun (j₂, i₂, c₂) x := fun x =>
          congrFun (congrArg (fun g : alternatingGroup (Fin 5) => (g.val : Fin 5 → Fin 5)) h) x
        have hinj : ∀ (a₁ a₂ : Fin 5) (b₁ b₂ : Fin 4) (d₁ d₂ : Fin 3),
            (∀ x : Fin 5, a5ParamFun (a₁, b₁, d₁) x = a5ParamFun (a₂, b₂, d₂) x) →
            a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by decide
        obtain ⟨hj, hi, hc⟩ := hinj j₁ j₂ i₁ i₂ c₁ c₂ hv
        subst hj; subst hi; subst hc; rfl,
      by
        rw [card_A5_eq_60]
        decide⟩)

/-- Helper: conjugation in `A₅` preserves traces of any `GL(d, ℝ)` representation. -/
private theorem trace_conj_eq {d : ℕ}
    (ρ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin d) ℝ)
    (h g : alternatingGroup (Fin 5)) :
    (ρ (h * g * h⁻¹)).val.trace = (ρ g).val.trace := by
  rw [map_mul, map_mul, map_inv]
  exact trace_unit_conj_eq (ρ h) (ρ g).val

/-- Helper: conjugation in `A₅` preserves traces of any `SL(3, ℝ)` representation. -/
private theorem trace_sl3_conj_eq
    (ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (h g : alternatingGroup (Fin 5)) :
    (ρ (h * g * h⁻¹)).val.trace = (ρ g).val.trace :=
  trace_conj_eq (Matrix.SpecialLinearGroup.toGL.comp ρ) h g

/-- Direct `Fin 5 → Fin 5` action matching `a5ParamFun` without `Equiv.Perm` closure chains. -/
private def a5Act : Fin 5 × Fin 4 × Fin 3 → Fin 5 → Fin 5
  | (j, i, c), x =>
    let x1 : Fin 5 := match c, x with
      | ⟨0, _⟩, y => y
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨3, _⟩ => 3 | ⟨1, _⟩, ⟨4, _⟩ => 2
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 4
      | ⟨2, _⟩, ⟨3, _⟩ => 3 | ⟨2, _⟩, ⟨4, _⟩ => 1
    let x2 : Fin 5 := match i, x1 with
      | ⟨0, _⟩, y => y
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 3
      | ⟨1, _⟩, ⟨3, _⟩ => 2 | ⟨1, _⟩, ⟨4, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 3 | ⟨2, _⟩, ⟨2, _⟩ => 4
      | ⟨2, _⟩, ⟨3, _⟩ => 1 | ⟨2, _⟩, ⟨4, _⟩ => 2
      | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 2 | ⟨3, _⟩, ⟨2, _⟩ => 1
      | ⟨3, _⟩, ⟨3, _⟩ => 4 | ⟨3, _⟩, ⟨4, _⟩ => 3
    x2 + j

private theorem a5ParamFun_eq_a5Act (p : Fin 5 × Fin 4 × Fin 3) (x : Fin 5) :
    a5ParamFun p x = a5Act p x := by
  rcases p with ⟨j, i, c⟩
  have h5 : ∀ (k y : Fin 5), (a5P5 ^ k.val) y = y + k := by
    intro k y; fin_cases k <;> fin_cases y <;> decide
  have hc : ∀ (d : Fin 3) (y : Fin 5), (a5P3 ^ d.val) y = a5Act (0, 0, d) y := by
    intro d y; fin_cases d <;> fin_cases y <;> decide
  have hi : ∀ (b : Fin 4) (y : Fin 5), a5Pv b y = a5Act (0, b, 0) y := by
    intro b y; fin_cases b <;> fin_cases y <;> decide
  change (a5P5 ^ j.val) (a5Pv i ((a5P3 ^ c.val) x)) = a5Act (j, i, c) x
  rw [h5, hi, hc]
  simp only [a5Act, add_zero]

/-- Fast pointwise order label on `Fin 5 × Fin 4 × Fin 3`:
`0` = identity (1), `1` = order-2 (15), `2` = order-3 (20), `3` = order-5 (24). -/
private def a5OrderLabel (p : Fin 5 × Fin 4 × Fin 3) : Fin 4 :=
  let f := a5Act p
  if ∀ x : Fin 5, f x = x then 0
  else if ∀ x : Fin 5, f (f x) = x then 1
  else if ∀ x : Fin 5, f (f (f x)) = x then 2
  else 3

private theorem a5OrderLabel_cards :
    (Finset.univ.filter fun p => a5OrderLabel p = 0).card = 1 ∧
    (Finset.univ.filter fun p => a5OrderLabel p = 1).card = 15 ∧
    (Finset.univ.filter fun p => a5OrderLabel p = 2).card = 20 ∧
    (Finset.univ.filter fun p => a5OrderLabel p = 3).card = 24 := by
  decide

private theorem a5Act_order_props (p : Fin 5 × Fin 4 × Fin 3) :
    let f := a5Act p
    (a5OrderLabel p = 0 → ∀ x : Fin 5, f x = x) ∧
    (a5OrderLabel p = 1 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f x) = x) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 1) ∧
    (a5OrderLabel p = 2 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f (f x)) = x) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 2) ∧
    (a5OrderLabel p = 3 → (∃ x : Fin 5, f x ≠ x) ∧
      (∀ x : Fin 5, f (f (f (f (f x)))) = x) ∧
      (∀ k₁ k₂ : Fin 5, f^[k₁.val] 0 = f^[k₂.val] 0 → k₁ = k₂) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 0) := by
  revert p
  decide

private theorem a5ParamFun_order_props (p : Fin 5 × Fin 4 × Fin 3) :
    let π := a5ParamFun p
    (a5OrderLabel p = 0 → ∀ x : Fin 5, π x = x) ∧
    (a5OrderLabel p = 1 → (∃ x : Fin 5, π x ≠ x) ∧ (∀ x : Fin 5, π (π x) = x) ∧
      (Finset.univ.filter fun i : Fin 5 => π i = i).card = 1) ∧
    (a5OrderLabel p = 2 → (∃ x : Fin 5, π x ≠ x) ∧ (∀ x : Fin 5, π (π (π x)) = x) ∧
      (Finset.univ.filter fun i : Fin 5 => π i = i).card = 2) ∧
    (a5OrderLabel p = 3 → (∃ x : Fin 5, π x ≠ x) ∧
      (∀ x : Fin 5, (π ^ 5) x = x) ∧
      (∀ k₁ k₂ : Fin 5, (π ^ k₁.val) 0 = (π ^ k₂.val) 0 → k₁ = k₂) ∧
      (Finset.univ.filter fun i : Fin 5 => π i = i).card = 0) := by
  have heq : (a5ParamFun p : Fin 5 → Fin 5) = a5Act p := funext (a5ParamFun_eq_a5Act p)
  have hiter : ∀ (n : ℕ) (x : Fin 5), (a5ParamFun p ^ n) x = (a5Act p)^[n] x := by
    intro n x
    rw [Perm.coe_pow, heq]
  obtain ⟨h0, h1, h2, h3⟩ := a5Act_order_props p
  dsimp only
  simp_rw [hiter, heq]
  exact ⟨h0, h1, h2, fun hl => by
    obtain ⟨a, b, c, d⟩ := h3 hl
    exact ⟨a, b, c, d⟩⟩

/-- Every element of `A₅` whose orbit of `0` has size `5` and satisfies `g ^ 5 = 1` is conjugate in
`A₅` either to `a5C5` (`5A`) or to `a5C5 ^ 2` (`5B`). -/
private theorem exists_conj_a5C5_or_sq {g : alternatingGroup (Fin 5)}
    (h5 : g.val ^ 5 = 1)
    (horb : Function.Injective fun k : Fin 5 => (g.val ^ k.val) 0) :
    (∃ h : alternatingGroup (Fin 5), h * a5C5 * h⁻¹ = g) ∨
      (∃ h : alternatingGroup (Fin 5), h * a5C5 ^ 2 * h⁻¹ = g) := by
  let τ : Perm (Fin 5) :=
    Equiv.ofBijective (fun k : Fin 5 => (g.val ^ k.val) 0)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨horb, rfl⟩)
  have hτ_conj : τ * a5P5 * τ⁻¹ = g.val := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Perm.ext fun k => ?_
    change (g.val ^ (k + 1).val) 0 = g.val ((g.val ^ k.val) 0)
    have hpow : g.val ^ (k + 1).val = g.val * g.val ^ k.val := by
      rw [← pow_succ']
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · change g.val ^ 0 = g.val ^ 5
        rw [pow_zero, h5]
    rw [hpow, Perm.mul_apply]
  rcases Int.units_eq_one_or (Perm.sign τ) with hpos | hneg
  · left
    exact ⟨⟨τ, Perm.mem_alternatingGroup.mpr hpos⟩, Subtype.ext hτ_conj⟩
  · right
    let s2 : Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3
    have hs2_sign : Perm.sign s2 = -1 := by
      simp only [s2, map_mul, Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
        Perm.sign_swap (by decide : (2 : Fin 5) ≠ 4),
        Perm.sign_swap (by decide : (4 : Fin 5) ≠ 3)]
      rfl
    have hs2_conj : s2 * a5P5 * s2⁻¹ = a5P5 ^ 2 := by
      rw [mul_inv_eq_iff_eq_mul]
      refine Perm.ext fun x => ?_
      fin_cases x <;> decide
    have hmem : τ * s2⁻¹ ∈ alternatingGroup (Fin 5) := by
      rw [Perm.mem_alternatingGroup, map_mul, map_inv, hneg, hs2_sign]
      rfl
    refine ⟨⟨τ * s2⁻¹, hmem⟩, Subtype.ext ?_⟩
    change (τ * s2⁻¹) * a5P5 ^ 2 * (τ * s2⁻¹)⁻¹ = g.val
    calc (τ * s2⁻¹) * a5P5 ^ 2 * (τ * s2⁻¹)⁻¹
        = (τ * s2⁻¹) * (s2 * a5P5 * s2⁻¹) * (τ * s2⁻¹)⁻¹ := by rw [← hs2_conj]
      _ = τ * a5P5 * τ⁻¹ := by group
      _ = g.val := hτ_conj

private theorem a5C5_inv_conj :
    ∃ h : alternatingGroup (Fin 5), h * a5C5 * h⁻¹ = a5C5⁻¹ := by
  refine ⟨⟨a5P2, a5P2_mem⟩, Subtype.ext ?_⟩
  change a5P2 * a5P5 * a5P2⁻¹ = a5P5⁻¹
  rw [mul_inv_eq_iff_eq_mul]
  refine Perm.ext fun x => ?_
  fin_cases x <;> decide

private theorem a5SwapAut_a5C5 :
    ∃ h : alternatingGroup (Fin 5), a5SwapAut a5C5 = h * a5C5 ^ 2 * h⁻¹ := by
  let h0 : Perm (Fin 5) := Equiv.swap 4 3 * Equiv.swap 3 1
  have hh0 : h0 ∈ alternatingGroup (Fin 5) :=
    Perm.mul_mem_alternatingGroup_of_isSwap ⟨4, 3, by decide, rfl⟩ ⟨3, 1, by decide, rfl⟩
  refine ⟨⟨h0, hh0⟩, Subtype.ext ?_⟩
  change Equiv.swap (0 : Fin 5) 1 * a5P5 * (Equiv.swap (0 : Fin 5) 1)⁻¹ = h0 * a5P5 ^ 2 * h0⁻¹
  refine Perm.ext fun x => ?_
  fin_cases x <;> decide

private theorem a5SwapAut_a5C5_sq :
    ∃ h : alternatingGroup (Fin 5), a5SwapAut (a5C5 ^ 2) = h * a5C5 * h⁻¹ := by
  obtain ⟨h, hh⟩ := a5SwapAut_a5C5
  refine ⟨(a5SwapAut h)⁻¹, ?_⟩
  have h1 := congrArg a5SwapAut hh
  rw [a5SwapAut_invol, map_mul, map_mul, map_inv] at h1
  calc a5SwapAut (a5C5 ^ 2)
      = (a5SwapAut h)⁻¹ * (a5SwapAut h * a5SwapAut (a5C5 ^ 2) * (a5SwapAut h)⁻¹) *
          ((a5SwapAut h)⁻¹)⁻¹ := by group
    _ = (a5SwapAut h)⁻¹ * a5C5 * ((a5SwapAut h)⁻¹)⁻¹ := by rw [← h1]

/-- Every nontrivial element `g ∈ A₅` of order dividing `5` satisfies the golden-ratio trace
identities `tr(ρ₃ g)² - tr(ρ₃ g) - 1 = 0` and `tr(ρ₃ (g²)) = 1 - tr(ρ₃ g)`. -/
theorem trace_icosahedralRep_of_five_cycle {g : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hfive : g ^ 5 = 1) :
    (icosahedralRep g).val.trace ^ 2 - (icosahedralRep g).val.trace - 1 = 0 ∧
      (icosahedralRep (g ^ 2)).val.trace = 1 - (icosahedralRep g).val.trace := by
  have hne : (icosahedralRep g).val ≠ 1 := fun h =>
    hg (icosahedralRep_injective (by rw [map_one]; exact Subtype.ext h))
  have h5 : (icosahedralRep g).val ^ 5 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, ← map_pow, hfive, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  have h := so3_trace_five_cycle (icosahedralRep_orthogonal g) (icosahedralRep g).property hne h5
  rw [← sq, ← Matrix.SpecialLinearGroup.coe_pow, ← map_pow] at h
  exact h

private theorem a5C5_trace_props :
    (icosahedralRep a5C5).val.trace ^ 2 - (icosahedralRep a5C5).val.trace - 1 = 0 ∧
      (icosahedralRep (a5C5 ^ 2)).val.trace = 1 - (icosahedralRep a5C5).val.trace :=
  trace_icosahedralRep_of_five_cycle a5C5_ne_one a5C5_pow_five

private theorem a5C5_trace_ne_sq :
    (icosahedralRep a5C5).val.trace ≠ (icosahedralRep (a5C5 ^ 2)).val.trace := by
  obtain ⟨ht_sq, ht2⟩ := a5C5_trace_props
  rw [ht2]
  intro heq
  have : (icosahedralRep a5C5).val.trace = 1 / 2 := by linarith
  rw [this] at ht_sq
  norm_num at ht_sq

/-- Every nontrivial element `g ∈ A₅` with `g ^ 3 = 1` has trace `0` under `icosahedralRep`. -/
theorem trace_icosahedralRep_of_cube {g : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hcube : g ^ 3 = 1) : (icosahedralRep g).val.trace = 0 := by
  have hne : (icosahedralRep g).val ≠ 1 := fun h =>
    hg (icosahedralRep_injective (by rw [map_one]; exact Subtype.ext h))
  have hm : (icosahedralRep g).val * (icosahedralRep g).val * (icosahedralRep g).val = 1 := by
    have h3 : (icosahedralRep g).val ^ 3 =
        (icosahedralRep g).val * (icosahedralRep g).val * (icosahedralRep g).val := by
      simp only [pow_succ, pow_zero, one_mul]
    rw [← h3, ← Matrix.SpecialLinearGroup.coe_pow, ← map_pow, hcube, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  exact so3_trace_eq_zero_of_cube (icosahedralRep_orthogonal g) (icosahedralRep g).property hne hm

/-- Trivial 1D real representation of `A₅`. -/
private def trivRep1 : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 1) ℝ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

open Classical in
/-- Noncomputable 5-class label on `A₅`:
`0` = identity (1), `1` = order-2 (15), `2` = order-3 (20), `3` = `5A` (12), `4` = `5B` (12). -/
private noncomputable def a5Class (g : alternatingGroup (Fin 5)) : Fin 5 :=
  if g = 1 then 0
  else if g * g = 1 then 1
  else if g ^ 3 = 1 then 2
  else if ∃ h : alternatingGroup (Fin 5), h * a5C5 * h⁻¹ = g then 3
  else 4

private theorem a5Class_of_conj_a5C5 (h : alternatingGroup (Fin 5)) :
    a5Class (h * a5C5 * h⁻¹) = 3 := by
  have hne : h * a5C5 * h⁻¹ ≠ 1 := fun h1 =>
    a5C5_ne_one (by calc a5C5 = h⁻¹ * (h * a5C5 * h⁻¹) * h := by group
      _ = 1 := by rw [h1]; group)
  have h5 : (h * a5C5 * h⁻¹) ^ 5 = 1 := by
    rw [conj_pow, a5C5_pow_five, mul_one, mul_inv_cancel]
  obtain ⟨hnsq, hncube⟩ := sq_and_cube_ne_one_of_pow_five hne h5
  have hA : ∃ u : alternatingGroup (Fin 5), u * a5C5 * u⁻¹ = h * a5C5 * h⁻¹ := ⟨h, rfl⟩
  simp only [a5Class, hne, hnsq, hncube, hA, ↓reduceIte]

private theorem a5Class_of_conj_a5C5_sq (h : alternatingGroup (Fin 5)) :
    a5Class (h * a5C5 ^ 2 * h⁻¹) = 4 := by
  have hne : h * a5C5 ^ 2 * h⁻¹ ≠ 1 := fun h1 => by
    have hsq : a5C5 * a5C5 = 1 := by
      calc a5C5 * a5C5 = h⁻¹ * (h * a5C5 ^ 2 * h⁻¹) * h := by rw [sq]; group
        _ = 1 := by rw [h1]; group
    exact (sq_and_cube_ne_one_of_pow_five a5C5_ne_one a5C5_pow_five).1 hsq
  have h5 : (h * a5C5 ^ 2 * h⁻¹) ^ 5 = 1 := by
    rw [conj_pow, ← pow_mul, mul_comm, pow_mul, a5C5_pow_five, one_pow, mul_one, mul_inv_cancel]
  obtain ⟨hnsq, hncube⟩ := sq_and_cube_ne_one_of_pow_five hne h5
  have hnotA : ¬ ∃ u : alternatingGroup (Fin 5), u * a5C5 * u⁻¹ = h * a5C5 ^ 2 * h⁻¹ := by
    rintro ⟨u, hu⟩
    have htr := congrArg (fun x => (icosahedralRep x).val.trace) hu
    rw [trace_sl3_conj_eq, trace_sl3_conj_eq] at htr
    exact a5C5_trace_ne_sq htr
  simp only [a5Class, hne, hnsq, hncube, hnotA, ↓reduceIte]

private theorem a5Class_of_orderLabel (p : Fin 5 × Fin 4 × Fin 3) :
    (a5OrderLabel p = 0 → a5Class (a5Equiv p) = 0) ∧
    (a5OrderLabel p = 1 → a5Class (a5Equiv p) = 1) ∧
    (a5OrderLabel p = 2 → a5Class (a5Equiv p) = 2) ∧
    (a5OrderLabel p = 3 → a5Class (a5Equiv p) = 3 ∨ a5Class (a5Equiv p) = 4) := by
  obtain ⟨h0, h1, h2, h3⟩ := a5ParamFun_order_props p
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have hg : a5Equiv p = 1 := Subtype.ext (Perm.ext (h0 hc))
    simp [a5Class, hg]
  · obtain ⟨⟨x, hx⟩, hsq, -⟩ := h1 hc
    have hne : a5Equiv p ≠ 1 := fun h => hx (congrFun (congrArg (fun g => g.val) h) x)
    have hsq' : a5Equiv p * a5Equiv p = 1 := Subtype.ext (Perm.ext hsq)
    simp [a5Class, hne, hsq']
  · obtain ⟨⟨x, hx⟩, hcube, -⟩ := h2 hc
    have hne : a5Equiv p ≠ 1 := fun h => hx (congrFun (congrArg (fun g => g.val) h) x)
    have hcube' : a5Equiv p ^ 3 = 1 := Subtype.ext (Perm.ext fun y => by
      change ((a5ParamFun p ^ 3 : Perm (Fin 5)) y) = y
      rw [show a5ParamFun p ^ 3 = a5ParamFun p * a5ParamFun p * a5ParamFun p from by
        simp only [pow_succ, pow_zero, one_mul]]
      exact hcube y)
    have hnsq : a5Equiv p * a5Equiv p ≠ 1 := by
      intro hsq
      apply hne
      calc a5Equiv p = (a5Equiv p * a5Equiv p) * a5Equiv p := by rw [hsq, one_mul]
        _ = a5Equiv p ^ 3 := by simp only [pow_succ, pow_zero, one_mul]
        _ = 1 := hcube'
    simp [a5Class, hne, hnsq, hcube']
  · obtain ⟨⟨x, hx⟩, h5, -, -⟩ := h3 hc
    have hne : a5Equiv p ≠ 1 := fun h => hx (congrFun (congrArg (fun g => g.val) h) x)
    have h5' : a5Equiv p ^ 5 = 1 := Subtype.ext (Perm.ext h5)
    obtain ⟨hnsq, hncube⟩ := sq_and_cube_ne_one_of_pow_five hne h5'
    unfold a5Class
    simp only [hne, hnsq, hncube, ↓reduceIte]
    split_ifs <;> simp

private theorem a5OrderLabel_of_a5Class (p : Fin 5 × Fin 4 × Fin 3) :
    (a5Class (a5Equiv p) = 0 → a5OrderLabel p = 0) ∧
    (a5Class (a5Equiv p) = 1 → a5OrderLabel p = 1) ∧
    (a5Class (a5Equiv p) = 2 → a5OrderLabel p = 2) ∧
    (a5Class (a5Equiv p) = 3 → a5OrderLabel p = 3) ∧
    (a5Class (a5Equiv p) = 4 → a5OrderLabel p = 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := a5Class_of_orderLabel p
  generalize hl : a5OrderLabel p = l
  fin_cases l
  · rw [h0 hl]; decide
  · rw [h1 hl]; decide
  · rw [h2 hl]; decide
  · rcases h3 hl with h | h <;> (rw [h]; decide)

private theorem a5Class_five_conj_sq {g : alternatingGroup (Fin 5)} (hc : a5Class g = 4) :
    ∃ h : alternatingGroup (Fin 5), h * a5C5 ^ 2 * h⁻¹ = g := by
  obtain ⟨p, rfl⟩ := a5Equiv.surjective g
  have hl3 : a5OrderLabel p = 3 := (a5OrderLabel_of_a5Class p).2.2.2.2 hc
  obtain ⟨-, h5, horb, -⟩ := (a5ParamFun_order_props p).2.2.2 hl3
  rcases exists_conj_a5C5_or_sq (g := a5Equiv p) (Perm.ext h5)
      (fun _ _ h => horb _ _ h) with ⟨h, hh⟩ | hB
  · exfalso
    have h3eq : a5Class (a5Equiv p) = 3 := by rw [← hh]; exact a5Class_of_conj_a5C5 h
    exact absurd (hc.symm.trans h3eq) (by decide)
  · exact hB

private theorem a5Class_cards :
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = 0).card = 1 ∧
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = 1).card = 15 ∧
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = 2).card = 20 ∧
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = 3).card = 12 ∧
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = 4).card = 12 := by
  classical
  obtain ⟨hl0, hl1, hl2, hl3⟩ := a5OrderLabel_cards
  have hcard_via : ∀ (k : Fin 4) (c : Fin 5),
      (∀ p, a5OrderLabel p = k ↔ a5Class (a5Equiv p) = c) →
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = c).card =
        (Finset.univ.filter fun p => a5OrderLabel p = k).card := by
    intro k c hiff
    refine (Finset.card_bij (fun p _ => a5Equiv p) ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hiff p).mp hp
    · intro p₁ _ p₂ _ h; exact a5Equiv.injective h
    · intro g hg
      obtain ⟨p, rfl⟩ := a5Equiv.surjective g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨p, (hiff p).mpr hg, rfl⟩
  have hc0 : (Finset.univ.filter fun g => a5Class g = 0).card = 1 := by
    rw [hcard_via 0 0 (fun p => ⟨(a5Class_of_orderLabel p).1, (a5OrderLabel_of_a5Class p).1⟩), hl0]
  have hc1 : (Finset.univ.filter fun g => a5Class g = 1).card = 15 := by
    rw [hcard_via 1 1 (fun p => ⟨(a5Class_of_orderLabel p).2.1, (a5OrderLabel_of_a5Class p).2.1⟩),
      hl1]
  have hc2 : (Finset.univ.filter fun g => a5Class g = 2).card = 20 := by
    rw [hcard_via 2 2 (fun p =>
      ⟨(a5Class_of_orderLabel p).2.2.1, (a5OrderLabel_of_a5Class p).2.2.1⟩), hl2]
  have hsum_all : ∑ c : Fin 5,
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) => a5Class g = c).card = 60 := by
    have hf := Finset.card_eq_sum_card_fiberwise (f := a5Class)
      (s := (Finset.univ : Finset (alternatingGroup (Fin 5)))) (t := (Finset.univ : Finset (Fin 5)))
      (fun _ _ => mem_univ _)
    rw [Finset.card_univ, card_A5_eq_60] at hf
    exact hf.symm
  rw [Fin.sum_univ_five, hc0, hc1, hc2] at hsum_all
  have hswap34 : ∀ g : alternatingGroup (Fin 5), a5Class g = 3 → a5Class (a5SwapAut g) = 4 := by
    intro g hg
    have hconj : ∃ h : alternatingGroup (Fin 5), h * a5C5 * h⁻¹ = g := by
      unfold a5Class at hg
      split_ifs at hg with h1 h2 h3 h4
      · exact absurd hg (by decide)
      · exact absurd hg (by decide)
      · exact absurd hg (by decide)
      · exact h4
      · exact absurd hg (by decide)
    obtain ⟨h, rfl⟩ := hconj
    obtain ⟨k, hk⟩ := a5SwapAut_a5C5
    have hsg : a5SwapAut (h * a5C5 * h⁻¹) = (a5SwapAut h * k) * a5C5 ^ 2 * (a5SwapAut h * k)⁻¹ := by
      rw [map_mul, map_mul, map_inv, hk]; group
    rw [hsg]
    exact a5Class_of_conj_a5C5_sq (a5SwapAut h * k)
  have hswap43 : ∀ g : alternatingGroup (Fin 5), a5Class g = 4 → a5Class (a5SwapAut g) = 3 := by
    intro g hg
    obtain ⟨h, rfl⟩ := a5Class_five_conj_sq hg
    obtain ⟨k, hk⟩ := a5SwapAut_a5C5_sq
    have hsg : a5SwapAut (h * a5C5 ^ 2 * h⁻¹) =
        (a5SwapAut h * k) * a5C5 * (a5SwapAut h * k)⁻¹ := by
      rw [map_mul, map_mul, map_inv, hk]; group
    rw [hsg]
    exact a5Class_of_conj_a5C5 (a5SwapAut h * k)
  have h34_eq : (Finset.univ.filter fun g => a5Class g = 3).card =
      (Finset.univ.filter fun g => a5Class g = 4).card := by
    refine Finset.card_bij (fun g _ => a5SwapAut g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hswap34 g hg
    · intro g₁ _ g₂ _ h
      have := congrArg a5SwapAut h
      rwa [a5SwapAut_invol, a5SwapAut_invol] at this
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨a5SwapAut g, hswap43 g hg, a5SwapAut_invol g⟩
  refine ⟨hc0, hc1, hc2, by omega, by omega⟩

/-- Values of the 5 irreducible characters on each conjugacy class `0..4` of `A₅`. -/
private def classVals (t : ℝ) : Fin 5 → Fin 5 → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => t
  | ⟨1, _⟩, ⟨4, _⟩ => 1 - t
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 1 - t
  | ⟨2, _⟩, ⟨4, _⟩ => t
  | ⟨3, _⟩, ⟨0, _⟩ => 4
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨4, _⟩ => -1
  | ⟨4, _⟩, ⟨0, _⟩ => 5
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0

private theorem a5Class_props (g : alternatingGroup (Fin 5)) :
    (a5Class g = 0 → g = 1) ∧
    (a5Class g = 1 → g ≠ 1 ∧ g * g = 1 ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 1) ∧
    (a5Class g = 2 → g ≠ 1 ∧ g ^ 3 = 1 ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 2) ∧
    (a5Class g = 3 → (∃ h : alternatingGroup (Fin 5), h * a5C5 * h⁻¹ = g) ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0) ∧
    (a5Class g = 4 → (∃ h : alternatingGroup (Fin 5), h * a5C5 ^ 2 * h⁻¹ = g) ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0) := by
  classical
  have hfix : ∀ (g : alternatingGroup (Fin 5)),
      (a5Class g = 1 → (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 1) ∧
      (a5Class g = 2 → (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 2) ∧
      (a5Class g = 3 → (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0) ∧
      (a5Class g = 4 → (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0) := by
    intro g
    obtain ⟨p, rfl⟩ := a5Equiv.surjective g
    obtain ⟨-, hl1, hl2, hl3, hl4⟩ := a5OrderLabel_of_a5Class p
    obtain ⟨-, hp1, hp2, hp3⟩ := a5ParamFun_order_props p
    exact ⟨fun hc => (hp1 (hl1 hc)).2.2, fun hc => (hp2 (hl2 hc)).2.2,
      fun hc => (hp3 (hl3 hc)).2.2.2, fun hc => (hp3 (hl4 hc)).2.2.2⟩
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · unfold a5Class at hc; split_ifs at hc <;> first | assumption | exact absurd hc (by decide)
  · refine ⟨?_, ?_, (hfix g).1 hc⟩ <;>
      (unfold a5Class at hc; split_ifs at hc <;> first | assumption | exact absurd hc (by decide))
  · refine ⟨?_, ?_, (hfix g).2.1 hc⟩ <;>
      (unfold a5Class at hc; split_ifs at hc <;> first | assumption | exact absurd hc (by decide))
  · refine ⟨?_, (hfix g).2.2.1 hc⟩
    unfold a5Class at hc; split_ifs at hc <;> first | assumption | exact absurd hc (by decide)
  · exact ⟨a5Class_five_conj_sq hc, (hfix g).2.2.2 hc⟩

private theorem a5Class_inv (g : alternatingGroup (Fin 5)) : a5Class g⁻¹ = a5Class g := by
  classical
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  obtain ⟨r, hr⟩ := a5C5_inv_conj
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc, inv_one]; simp [a5Class]
  · obtain ⟨hne, hsq, -⟩ := h1 hc
    have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_left hsq
    rw [hinv, hc]
  · obtain ⟨hne, hcube, -⟩ := h2 hc
    have hne' : g⁻¹ ≠ 1 := inv_ne_one.mpr hne
    have hcube' : (g⁻¹) ^ 3 = 1 := by rw [inv_pow, hcube, inv_one]
    have hnsq' : g⁻¹ * g⁻¹ ≠ 1 := fun hsq => hne' (by
      calc g⁻¹ = (g⁻¹ * g⁻¹) * g⁻¹ := by rw [hsq, one_mul]
        _ = (g⁻¹) ^ 3 := by simp only [pow_succ, pow_zero, one_mul]
        _ = 1 := hcube')
    simp [a5Class, hne', hnsq', hcube']
  · obtain ⟨⟨h, hh⟩, -⟩ := h3 hc
    have hinv : (h * r) * a5C5 * (h * r)⁻¹ = g⁻¹ := by
      rw [← hh]
      calc (h * r) * a5C5 * (h * r)⁻¹ = h * (r * a5C5 * r⁻¹) * h⁻¹ := by group
        _ = h * a5C5⁻¹ * h⁻¹ := by rw [hr]
        _ = (h * a5C5 * h⁻¹)⁻¹ := by group
    rw [← hinv, a5Class_of_conj_a5C5]; rfl
  · obtain ⟨⟨h, hh⟩, -⟩ := h4 hc
    have hinv : (h * r) * a5C5 ^ 2 * (h * r)⁻¹ = g⁻¹ := by
      rw [← hh]
      calc (h * r) * a5C5 ^ 2 * (h * r)⁻¹ = h * (r * a5C5 * r⁻¹) ^ 2 * h⁻¹ := by
            rw [conj_pow]; group
        _ = h * (a5C5⁻¹) ^ 2 * h⁻¹ := by rw [hr]
        _ = (h * a5C5 ^ 2 * h⁻¹)⁻¹ := by rw [inv_pow]; group
    rw [← hinv, a5Class_of_conj_a5C5_sq]; rfl

private theorem trace_icosahedralRep_eq_classVals (g : alternatingGroup (Fin 5)) :
    (icosahedralRep g).val.trace = classVals (icosahedralRep a5C5).val.trace 1 (a5Class g) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  have ht2 := a5C5_trace_props.2
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    norm_num [classVals]
  · obtain ⟨hne, hsq, -⟩ := h1 hc
    simpa [classVals] using trace_icosahedralRep_of_involution hne hsq
  · obtain ⟨hne, hcube, -⟩ := h2 hc
    simpa [classVals] using trace_icosahedralRep_of_cube hne hcube
  · obtain ⟨⟨h, hh⟩, -⟩ := h3 hc
    rw [← hh, trace_sl3_conj_eq]; rfl
  · obtain ⟨⟨h, hh⟩, -⟩ := h4 hc
    rw [← hh, trace_sl3_conj_eq, ht2]; rfl

private theorem trace_icosahedralConjRep_eq_classVals (g : alternatingGroup (Fin 5)) :
    (icosahedralConjRep g).val.trace = classVals (icosahedralRep a5C5).val.trace 2 (a5Class g) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  have ht2 := a5C5_trace_props.2
  have hdef : ∀ x : alternatingGroup (Fin 5), icosahedralConjRep x = icosahedralRep (a5SwapAut x) :=
    fun _ => rfl
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    norm_num [classVals]
  · obtain ⟨hne, hsq, -⟩ := h1 hc
    rw [hdef]
    have hne' : a5SwapAut g ≠ 1 := fun h => hne (by
      have := congrArg a5SwapAut h; rwa [a5SwapAut_invol, map_one] at this)
    have hsq' : a5SwapAut g * a5SwapAut g = 1 := by rw [← map_mul, hsq, map_one]
    simpa [classVals] using trace_icosahedralRep_of_involution hne' hsq'
  · obtain ⟨hne, hcube, -⟩ := h2 hc
    rw [hdef]
    have hne' : a5SwapAut g ≠ 1 := fun h => hne (by
      have := congrArg a5SwapAut h; rwa [a5SwapAut_invol, map_one] at this)
    have hcube' : (a5SwapAut g) ^ 3 = 1 := by rw [← map_pow, hcube, map_one]
    simpa [classVals] using trace_icosahedralRep_of_cube hne' hcube'
  · obtain ⟨⟨h, hh⟩, -⟩ := h3 hc
    rw [← hh, trace_sl3_conj_eq, hdef]
    obtain ⟨k, hk⟩ := a5SwapAut_a5C5
    rw [hk, trace_sl3_conj_eq, ht2]; rfl
  · obtain ⟨⟨h, hh⟩, -⟩ := h4 hc
    rw [← hh, trace_sl3_conj_eq, hdef]
    obtain ⟨k, hk⟩ := a5SwapAut_a5C5_sq
    rw [hk, trace_sl3_conj_eq]; rfl

private theorem trace_stdPermRep4_eq_classVals (g : alternatingGroup (Fin 5)) :
    (stdPermRep4 g).val.trace = classVals (icosahedralRep a5C5).val.trace 3 (a5Class g) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  rw [trace_stdPermRep4]
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc]; simp [classVals]; norm_num
  · rw [(h1 hc).2.2]; simp [classVals]
  · rw [(h2 hc).2.2]; simp [classVals]; norm_num
  · rw [(h3 hc).2]; simp [classVals]
  · rw [(h4 hc).2]; simp [classVals]

private theorem trace_symTracelessRep5_eq_classVals (g : alternatingGroup (Fin 5)) :
    (symTracelessRep5 g).val.trace = classVals (icosahedralRep a5C5).val.trace 4 (a5Class g) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  obtain ⟨ht_sq, ht2⟩ := a5C5_trace_props
  rw [trace_symTracelessRep5, trace_icosahedralRep_eq_classVals g]
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc, one_pow, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin]
    simp [classVals]; norm_num
  · obtain ⟨-, hsq, -⟩ := h1 hc
    rw [show g ^ 2 = g * g from sq g, hsq, map_one, Matrix.SpecialLinearGroup.coe_one,
      Matrix.trace_one, Fintype.card_fin]
    simp [classVals]; norm_num
  · obtain ⟨hne, hcube, -⟩ := h2 hc
    have h2_eq_inv : g ^ 2 = g⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rwa [← pow_succ]
    rw [h2_eq_inv, trace_icosahedralRep_eq_classVals g⁻¹, a5Class_inv, hc]
    simp [classVals]
  · obtain ⟨⟨h, hh⟩, -⟩ := h3 hc
    rw [← hh, conj_pow, trace_sl3_conj_eq, ht2]
    dsimp only [classVals]
    linarith
  · obtain ⟨⟨h, hh⟩, -⟩ := h4 hc
    have h4inv : a5C5 ^ (2 * 2) = a5C5⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact Subtype.ext (Perm.ext fun x => by fin_cases x <;> decide)
    obtain ⟨r, hr⟩ := a5C5_inv_conj
    rw [← hh, conj_pow, ← pow_mul, h4inv, ← hr, trace_sl3_conj_eq, trace_sl3_conj_eq]
    dsimp only [classVals]
    linarith

private theorem sum_class_func (f : Fin 5 → ℝ) :
    (∑ g : alternatingGroup (Fin 5), f (a5Class g)) =
      1 * f 0 + 15 * f 1 + 20 * f 2 + 12 * f 3 + 12 * f 4 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := a5Class) (fun _ _ => mem_univ _)]
  have hterm : ∀ c : Fin 5,
      (∑ g ∈ Finset.univ.filter (fun g => a5Class g = c), f (a5Class g)) =
        ((Finset.univ.filter fun g => a5Class g = c).card : ℝ) * f c := by
    intro c
    calc (∑ g ∈ Finset.univ.filter (fun g => a5Class g = c), f (a5Class g))
        = ∑ _g ∈ Finset.univ.filter (fun g => a5Class g = c), f c :=
            Finset.sum_congr rfl fun g hg => congrArg f (Finset.mem_filter.mp hg).2
      _ = ((Finset.univ.filter fun g => a5Class g = c).card : ℝ) * f c := by
            simp only [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hterm]
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := a5Class_cards
  rw [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]
  norm_num

private noncomputable def a5IrrepTrace (k : Fin 5) (g : alternatingGroup (Fin 5)) : ℝ :=
  match k with
  | ⟨0, _⟩ => (trivRep1 g).val.trace
  | ⟨1, _⟩ => (icosahedralRep g).val.trace
  | ⟨2, _⟩ => (icosahedralConjRep g).val.trace
  | ⟨3, _⟩ => (stdPermRep4 g).val.trace
  | ⟨4, _⟩ => (symTracelessRep5 g).val.trace

private theorem a5IrrepTrace_eq_classVals (k : Fin 5) (g : alternatingGroup (Fin 5)) :
    a5IrrepTrace k g = classVals (icosahedralRep a5C5).val.trace k (a5Class g) := by
  fin_cases k
  · simp [a5IrrepTrace, trivRep1, classVals]
  · exact trace_icosahedralRep_eq_classVals g
  · exact trace_icosahedralConjRep_eq_classVals g
  · exact trace_stdPermRep4_eq_classVals g
  · exact trace_symTracelessRep5_eq_classVals g

private theorem a5IrrepTrace_inner (a b : Fin 5) :
    (∑ g : alternatingGroup (Fin 5), a5IrrepTrace a g * a5IrrepTrace b g⁻¹) =
      if a = b then 60 else 0 := by
  simp_rw [a5IrrepTrace_eq_classVals, a5Class_inv]
  rw [sum_class_func fun c =>
    classVals (icosahedralRep a5C5).val.trace a c * classVals (icosahedralRep a5C5).val.trace b c]
  have ht := a5C5_trace_props.1
  fin_cases a <;> fin_cases b <;>
    (simp only [classVals, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]; linarith [ht])

/-- **Regular-representation character identity on `A₅`:**
`1 + 3 χ₃(g) + 3 χ₃'(g) + 4 χ₄(g) + 5 χ₅(g) = 60` when `g = 1`, and `0` otherwise. -/
theorem regularChar_a5 (g : alternatingGroup (Fin 5)) :
    1 + 3 * (icosahedralRep g).val.trace + 3 * (icosahedralConjRep g).val.trace +
      4 * (stdPermRep4 g).val.trace + 5 * (symTracelessRep5 g).val.trace =
      if g = 1 then 60 else 0 := by
  rw [trace_icosahedralRep_eq_classVals, trace_icosahedralConjRep_eq_classVals,
    trace_stdPermRep4_eq_classVals, trace_symTracelessRep5_eq_classVals]
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  generalize hc : a5Class g = c
  fin_cases c
  · simp only [h0 hc, ↓reduceIte, classVals]; norm_num
  · simp only [(h1 hc).1, ↓reduceIte, classVals]; norm_num
  · simp only [(h2 hc).1, ↓reduceIte, classVals]; norm_num
  · have hne : g ≠ 1 := fun h => by
      have hf := (h3 hc).2
      rw [h] at hf
      simp at hf
    simp only [hne, ↓reduceIte, classVals]; ring
  · have hne : g ≠ 1 := fun h => by
      have hf := (h4 hc).2
      rw [h] at hf
      simp at hf
    simp only [hne, ↓reduceIte, classVals]; ring

/-! ### Section 5: Complete Wedderburn–Artin expansion and class-character extraction -/

private abbrev A5EntryIdx : Type :=
  Unit ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 4 × Fin 4) ⊕ (Fin 5 × Fin 5)

private noncomputable def a5EntryFun : A5EntryIdx → alternatingGroup (Fin 5) → ℝ
  | Sum.inl (), _ => 1
  | Sum.inr (Sum.inl (i, j)), g => (icosahedralRep g).val i j
  | Sum.inr (Sum.inr (Sum.inl (i, j))), g => (icosahedralConjRep g).val i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))), g => (stdPermRep4 g).val i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))), g => (symTracelessRep5 g).val i j

private def a5EntrySwap : A5EntryIdx → A5EntryIdx
  | Sum.inl () => Sum.inl ()
  | Sum.inr (Sum.inl (i, j)) => Sum.inr (Sum.inl (j, i))
  | Sum.inr (Sum.inr (Sum.inl (i, j))) => Sum.inr (Sum.inr (Sum.inl (j, i)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, i))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, i))))

private def a5EntryDim : A5EntryIdx → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl _) => 3
  | Sum.inr (Sum.inr (Sum.inl _)) => 3
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 4
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 5

private theorem a5EntryDim_ne_zero (α : A5EntryIdx) : a5EntryDim α ≠ 0 := by
  rcases α with ⟨⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> norm_num [a5EntryDim]

private theorem card_A5_real : (Fintype.card (alternatingGroup (Fin 5)) : ℝ) = 60 := by
  exact_mod_cast card_A5_eq_60

private theorem schur_self_a5 {d : ℕ}
    (ρ : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hchar : ∑ g : alternatingGroup (Fin 5), (ρ g).val.trace * (ρ g⁻¹).val.trace = 60)
    (i j k l : Fin d) :
    (∑ g : alternatingGroup (Fin 5), (ρ g).val i j * (ρ g⁻¹).val l k) =
      if (i, j) = (k, l) then 60 / (d : ℝ) else 0 := by
  have h := schur_matrixCoeff_self ρ (by rw [card_A5_real]; exact hchar) i j k l
  rw [card_A5_real] at h
  rw [h]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

private theorem a5EntryFun_orth (α β : A5EntryIdx) :
    (∑ g : alternatingGroup (Fin 5), a5EntryFun α g * a5EntryFun (a5EntrySwap β) g⁻¹) =
      if α = β then 60 / a5EntryDim α else 0 := by
  let ρ₁ := Matrix.SpecialLinearGroup.toGL.comp icosahedralRep
  let ρ₂ := Matrix.SpecialLinearGroup.toGL.comp icosahedralConjRep
  have htr : ∀ a b : Fin 5,
      (∑ g : alternatingGroup (Fin 5), a5IrrepTrace a g * a5IrrepTrace b g⁻¹) =
        if a = b then 60 else 0 := a5IrrepTrace_inner
  rcases α with ⟨⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;>
    rcases β with ⟨⟩ | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩
  · simp only [a5EntryFun, a5EntrySwap, a5EntryDim, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_A5_real, ↓reduceIte, div_one]
  · exact (schur_matrixCoeff_cross_eq_zero trivRep1 ρ₁ (by exact htr 0 1) 0 0 k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero trivRep1 ρ₂ (by exact htr 0 2) 0 0 k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero trivRep1 stdPermRep4 (by exact htr 0 3) 0 0 k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero trivRep1 symTracelessRep5 (by exact htr 0 4)
      0 0 k l).trans (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero ρ₁ trivRep1 (by exact htr 1 0) i j 0 0).trans
      (by simp)
  · exact (schur_self_a5 ρ₁ (by exact htr 1 1) i j k l).trans (by simp [a5EntryDim])
  · exact (schur_matrixCoeff_cross_eq_zero ρ₁ ρ₂ (by exact htr 1 2) i j k l).trans (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero ρ₁ stdPermRep4 (by exact htr 1 3) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero ρ₁ symTracelessRep5 (by exact htr 1 4) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero ρ₂ trivRep1 (by exact htr 2 0) i j 0 0).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero ρ₂ ρ₁ (by exact htr 2 1) i j k l).trans (by simp)
  · exact (schur_self_a5 ρ₂ (by exact htr 2 2) i j k l).trans (by simp [a5EntryDim])
  · exact (schur_matrixCoeff_cross_eq_zero ρ₂ stdPermRep4 (by exact htr 2 3) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero ρ₂ symTracelessRep5 (by exact htr 2 4) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero stdPermRep4 trivRep1 (by exact htr 3 0) i j 0 0).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero stdPermRep4 ρ₁ (by exact htr 3 1) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero stdPermRep4 ρ₂ (by exact htr 3 2) i j k l).trans
      (by simp)
  · exact (schur_self_a5 stdPermRep4 (by exact htr 3 3) i j k l).trans (by simp [a5EntryDim])
  · exact (schur_matrixCoeff_cross_eq_zero stdPermRep4 symTracelessRep5 (by exact htr 3 4)
      i j k l).trans (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero symTracelessRep5 trivRep1 (by exact htr 4 0)
      i j 0 0).trans (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero symTracelessRep5 ρ₁ (by exact htr 4 1) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero symTracelessRep5 ρ₂ (by exact htr 4 2) i j k l).trans
      (by simp)
  · exact (schur_matrixCoeff_cross_eq_zero symTracelessRep5 stdPermRep4 (by exact htr 4 3)
      i j k l).trans (by simp)
  · exact (schur_self_a5 symTracelessRep5 (by exact htr 4 4) i j k l).trans (by simp [a5EntryDim])

private theorem a5EntryFun_linearIndependent : LinearIndependent ℝ a5EntryFun := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  have hsum : (∑ g : alternatingGroup (Fin 5),
      (∑ α : A5EntryIdx, c α * a5EntryFun α g) * a5EntryFun (a5EntrySwap β) g⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    have hg := congrFun hc g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hg
    rw [hg, zero_mul]
  simp only [Finset.sum_mul, mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  have hsimp : (∑ α : A5EntryIdx,
      ∑ g : alternatingGroup (Fin 5), c α * (a5EntryFun α g * a5EntryFun (a5EntrySwap β) g⁻¹)) =
      c β * (60 / a5EntryDim β) := by
    simp_rw [← Finset.mul_sum, a5EntryFun_orth]
    rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hα; simp [hα]
    · intro h; exact absurd (mem_univ β) h
  rw [hsimp] at hsum
  have hnz : (60 : ℝ) / a5EntryDim β ≠ 0 := div_ne_zero (by norm_num) (a5EntryDim_ne_zero β)
  exact (mul_eq_zero.mp hsum).resolve_right hnz

namespace GF4

/-- **Complete real Wedderburn–Artin expansion of `ℝ[SL₂(𝔽₄)]`:** every real-valued function
`φ : GF4.SL2 → ℝ` is a linear combination of the constant `1` and matrix-trace functionals of the
four nontrivial real irreducible representations `ρ₃, ρ₃', ρ₄, ρ₅`. -/
theorem exists_wedderburn_expansion_sl2GF4 (φ : GF4.SL2 → ℝ) :
    ∃ (c₀ : ℝ) (C₃ C₃' : Matrix (Fin 3) (Fin 3) ℝ) (C₄ : Matrix (Fin 4) (Fin 4) ℝ)
      (C₅ : Matrix (Fin 5) (Fin 5) ℝ),
      ∀ g : GF4.SL2,
        φ g = c₀ + (C₃ * (icosahedralRepSL2 g).val).trace
                 + (C₃' * (icosahedralConjRepSL2 g).val).trace
                 + (C₄ * (stdPermRep4SL2 g).val).trace
                 + (C₅ * (symTracelessRep5SL2 g).val).trace := by
  have hcard_idx : Fintype.card A5EntryIdx = 60 := by decide
  have hfin : Module.finrank ℝ (alternatingGroup (Fin 5) → ℝ) = 60 := by
    rw [Module.finrank_fintype_fun_eq_card, card_A5_eq_60]
  let b : Module.Basis A5EntryIdx ℝ (alternatingGroup (Fin 5) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank a5EntryFun_linearIndependent
      (hcard_idx.trans hfin.symm)
  have hb_apply : ∀ α : A5EntryIdx, b α = a5EntryFun α := fun α =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank a5EntryFun_linearIndependent
      (hcard_idx.trans hfin.symm)) α
  let ψ : alternatingGroup (Fin 5) → ℝ := fun a => φ (sl2GF4EquivAlternatingGroup.symm a)
  let w : A5EntryIdx → ℝ := fun α => b.repr ψ α
  let c₀ : ℝ := w (Sum.inl ())
  let C₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => w (Sum.inr (Sum.inl (j, i)))
  let C₃' : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => w (Sum.inr (Sum.inr (Sum.inl (j, i))))
  let C₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, i)))))
  let C₅ : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j => w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, i)))))
  have htr_sum : ∀ {d : ℕ} (f : Fin d × Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ),
      ((Matrix.of fun i j => f (j, i)) * M).trace = ∑ p : Fin d × Fin d, f p * M p.1 p.2 := by
    intro d f M
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_comm
  refine ⟨c₀, C₃, C₃', C₄, C₅, fun g => ?_⟩
  let a := sl2GF4EquivAlternatingGroup g
  have hφ : φ g = ψ a := by
    simp only [ψ, a, MulEquiv.symm_apply_apply]
  have hsum := congrFun (b.sum_repr ψ) a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply] at hsum
  rw [hφ, ← hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_unique]
  change w (Sum.inl ()) * 1 +
      ((∑ p : Fin 3 × Fin 3, w (Sum.inr (Sum.inl p)) * (icosahedralRep a).val p.1 p.2) +
        ((∑ p : Fin 3 × Fin 3,
            w (Sum.inr (Sum.inr (Sum.inl p))) * (icosahedralConjRep a).val p.1 p.2) +
          ((∑ p : Fin 4 × Fin 4,
              w (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) * (stdPermRep4 a).val p.1 p.2) +
            ∑ p : Fin 5 × Fin 5,
              w (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) * (symTracelessRep5 a).val p.1 p.2))) =
    c₀ + (C₃ * (icosahedralRep a).val).trace + (C₃' * (icosahedralConjRep a).val).trace +
      (C₄ * (stdPermRep4 a).val).trace + (C₅ * (symTracelessRep5 a).val).trace
  rw [htr_sum (fun p => w (Sum.inr (Sum.inl p))),
    htr_sum (fun p => w (Sum.inr (Sum.inr (Sum.inl p)))),
    htr_sum (fun p => w (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))),
    htr_sum (fun p => w (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))]
  simp only [c₀, mul_one, add_assoc]

/-- Every element of `SL₂(𝔽₄)` of order `2` (all 15 involutions) has trace `-1` under
`icosahedralRepSL2`. -/
theorem trace_icosahedralRepSL2_of_orderOf_eq_two {g : GF4.SL2} (hg : orderOf g = 2) :
    (icosahedralRepSL2 g).val.trace = -1 := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 2 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  have ha_ne : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha_ord; omega
  have ha_sq : a * a = 1 := by
    have := pow_orderOf_eq_one a
    rwa [ha_ord, sq] at this
  exact trace_icosahedralRep_of_involution ha_ne ha_sq

/-- Every element of `SL₂(𝔽₄)` of order `3` (all 20 three-cycles) has trace `0` under
`icosahedralRepSL2`. -/
theorem trace_icosahedralRepSL2_of_orderOf_eq_three {g : GF4.SL2} (hg : orderOf g = 3) :
    (icosahedralRepSL2 g).val.trace = 0 := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 3 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  have ha_ne : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha_ord; omega
  have ha_cube : a ^ 3 = 1 := by
    have := pow_orderOf_eq_one a
    rwa [ha_ord] at this
  exact trace_icosahedralRep_of_cube ha_ne ha_cube

/-- Helper: every order-`5` element of `A₅` lies in class `3` (`5A`) or `4` (`5B`). -/
private theorem a5Class_eq_three_or_four_of_orderOf_eq_five {a : alternatingGroup (Fin 5)}
    (ha_ord : orderOf a = 5) : a5Class a = 3 ∨ a5Class a = 4 := by
  obtain ⟨h0, h1, h2, -, -⟩ := a5Class_props a
  generalize hc : a5Class a = c
  fin_cases c
  · exfalso; rw [h0 hc, orderOf_one] at ha_ord; omega
  · exfalso
    have hsq : a ^ 2 = 1 := by simpa only [sq] using (h1 hc).2.1
    have hdvd : 5 ∣ 2 := ha_ord ▸ orderOf_dvd_of_pow_eq_one hsq
    omega
  · exfalso
    have hdvd : 5 ∣ 3 := ha_ord ▸ orderOf_dvd_of_pow_eq_one (h2 hc).2.1
    omega
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every element of `SL₂(𝔽₄)` of order `5` (all 24 five-cycles across both `5A` and `5B`) has
trace `-1` under `stdPermRep4SL2`. -/
theorem trace_stdPermRep4SL2_of_orderOf_eq_five {g : GF4.SL2} (hg : orderOf g = 5) :
    (stdPermRep4SL2 g).val.trace = -1 := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 5 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  change (stdPermRep4 a).val.trace = -1
  rw [trace_stdPermRep4_eq_classVals a]
  rcases a5Class_eq_three_or_four_of_orderOf_eq_five ha_ord with h | h <;> rw [h] <;> rfl

/-- On every order-`5` element of `SL₂(𝔽₄)`, the two 3D icosahedral representations
`icosahedralConjRepSL2` and `icosahedralRepSL2` have distinct traces (`1 - t ≠ t` since
`t² - t - 1 = 0`). -/
theorem trace_icosahedralConjRepSL2_ne_of_orderOf_eq_five {g : GF4.SL2} (hg : orderOf g = 5) :
    (icosahedralConjRepSL2 g).val.trace ≠ (icosahedralRepSL2 g).val.trace := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 5 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  change (icosahedralConjRep a).val.trace ≠ (icosahedralRep a).val.trace
  rw [trace_icosahedralConjRep_eq_classVals a, trace_icosahedralRep_eq_classVals a]
  have ht2 := a5C5_trace_props.2
  have hne := a5C5_trace_ne_sq
  rw [ht2] at hne
  rcases a5Class_eq_three_or_four_of_orderOf_eq_five ha_ord with h | h <;> rw [h]
  · exact hne.symm
  · exact hne

end GF4

end Cslib
