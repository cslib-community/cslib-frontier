/-
Copyright (c) 2026 Swarm Tips Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: corsur
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: W-state border rank vs rank separation)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.GeometricBorderRank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Rank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The `W`-state tensor and border-rank vs. exact-rank separation (`2 < 3`)

The three-qubit `W`-state tensor
`wState R = e₀ ⊗ e₀ ⊗ e₁ + e₀ ⊗ e₁ ⊗ e₀ + e₁ ⊗ e₀ ⊗ e₀` on `Fin 2 × Fin 2 × Fin 2`
separates border rank from exact tensor rank over every field `K` (including characteristic `2`):

1. **Degeneration and exact geometric border rank `2`:** Over `R[ε]`, the two-term degeneration
   `(e₀ + ε e₁) ⊗ (e₀ + ε e₁) ⊗ (e₀ + ε e₁) - e₀ ⊗ e₀ ⊗ e₀ = ε · wState + ε² · E` witnesses
   `IsDegen 1 (wState R) (unit 2)` (`isDegen_wState_unit_two`). Combining this with the general
   bridge `IsDegen.geometricBorderRankLE` (every order-`h` degeneration of a rank-`≤ r` tensor lies
   in the Zariski closure of the rank-`≤ r` locus over `AlgebraicClosure K`, since evaluating at
   nonzero scalars `c` gives `c ^ h • (T + c • E(c))` of rank `≤ r` on an infinite set) yields
   `GeometricBorderRankLE 2 (wState K)`. Conversely, the `2 × 2` output slice
   `M₀ = !![0, 1; 1, 0]` has determinant `-1 ≠ 0` over every field `K`, so
   `GeometricBorderRankLE.card_le_of_minor` rules out `GeometricBorderRankLE 1 (wState K)`
   (`not_geometricBorderRankLE_one_wState`).
2. **Exact rank `3`:** `wState` has an explicit 3-term decomposition (`rank_three_wState`), while
   comparing the two output slices `M₀ = !![0, 1; 1, 0]` and `M₁ = !![1, 0; 0, 0]` rules out any
   2-term decomposition over any field `K` (`not_rank_two_wState`): if `M_k = A * D_k * B`, then
   `det M₀ = -1 ≠ 0` forces `A`, `D₀`, and `B` to be invertible, so `B * (M₀ * M₁) = D * B` for
   diagonal `D = D₀⁻¹ * D₁`; since `(M₀ * M₁)² = 0`, we get `D² = 0`, hence `D = 0` over the
   field `K`, contradicting `M₀ * M₁ ≠ 0`.

## Main definitions

* `Cslib.Tensor.wState`: the three-qubit `W`-state tensor on `Fin 2 × Fin 2 × Fin 2`.

## Main results

* `Cslib.Tensor.isDegen_wState_unit_two`: `IsDegen 1 (wState R) (unit 2)` over any `CommRing R`.
* `Cslib.Tensor.IsDegen.geometricBorderRankLE`: a degeneration of a rank-`≤ r` tensor has
  geometric border rank `≤ r`.
* `Cslib.Tensor.geometricBorderRankLE_wState_two`: `GeometricBorderRankLE 2 (wState K)`.
* `Cslib.Tensor.not_geometricBorderRankLE_one_wState`: `¬ GeometricBorderRankLE 1 (wState K)`
  over every field `K`.
* `Cslib.Tensor.not_rank_two_wState`: `¬ Rank 2 (wState K)` over every field `K`.
* `Cslib.Tensor.rank_three_wState`, `Cslib.Tensor.rank_wState`: `Rank 3 (wState R)` and
  `rank (wState K) = 3`.
* `Cslib.Tensor.exists_isDegen_unit_two_and_not_rank_two`: existence of a tensor in
  `Fin 2 × Fin 2 × Fin 2` separating exact geometric border rank `2` from exact rank `3` over
  every field `K`.
-/

public section

namespace Cslib.Tensor

open Matrix Polynomial

/-- The three-qubit `W`-state tensor `e₀ ⊗ e₀ ⊗ e₁ + e₀ ⊗ e₁ ⊗ e₀ + e₁ ⊗ e₀ ⊗ e₀` on
`Fin 2 × Fin 2 × Fin 2`. -/
@[expose] def wState (R : Type*) [Zero R] [One R] : Tensor R (Fin 2) (Fin 2) (Fin 2) :=
  fun i j k => if i.val + j.val + k.val = 1 then 1 else 0

@[simp] theorem wState_apply (R : Type*) [Zero R] [One R] (i j k : Fin 2) :
    wState R i j k = if i.val + j.val + k.val = 1 then 1 else 0 :=
  rfl

/-- Classic two-term order-`1` degeneration of `unit 2` to `wState R` over any commutative ring `R`:
`(e₀ + ε e₁) ⊗ (e₀ + ε e₁) ⊗ (e₀ + ε e₁) - e₀ ⊗ e₀ ⊗ e₀ = ε · wState R + ε² · E`. -/
theorem isDegen_wState_unit_two (R : Type*) [CommRing R] : IsDegen 1 (wState R) (unit 2) := by
  let α : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun t i =>
      if t.val = 0 then (if i.val = 0 then 1 else Polynomial.X)
      else (if i.val = 0 then 1 else 0)
  let γ : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun k t =>
      if t.val = 0 then (if k.val = 0 then 1 else Polynomial.X)
      else (if k.val = 0 then -1 else 0)
  let E : Tensor R[X] (Fin 2) (Fin 2) (Fin 2) :=
    fun i j k =>
      if i.val + j.val + k.val = 2 then 1
      else if i.val + j.val + k.val = 3 then Polynomial.X
      else 0
  refine ⟨α, α, γ, E, ?_⟩
  rw [map_unit, pow_one]
  funext i j k
  rw [restrict_unit]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [α, γ, E, wState_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Tensor.map_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
      map_one, map_zero] <;>
    ring

/-- Any order-`h` degeneration of a rank-`≤ r` tensor `S` to `T` has geometric border rank at most
`r`: over `L = AlgebraicClosure K`, evaluating the polynomial degeneration at nonzero scalars
`c : L` gives tensors `T_L + c • E(c)` of rank `≤ r`, so every polynomial vanishing on the
rank-`≤ r` locus vanishes along the line `c ↦ T_L + c • E(c)` and hence at `c = 0`. -/
theorem IsDegen.geometricBorderRankLE {K X Y Z X' Y' Z' : Type*} [Field K]
    [Fintype X'] [Fintype Y'] [Fintype Z'] {h r : ℕ} {T : Tensor K X Y Z}
    {S : Tensor K X' Y' Z'} (hD : IsDegen h T S) (hS : Rank r S) :
    GeometricBorderRankLE r T := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let φ : K[X] →+* L[X] := Polynomial.mapRingHom ι
  obtain ⟨α, β, γ, E, hE⟩ := hD
  let T_L : Tensor L X Y Z := T.map ι
  let E_L : Tensor L[X] X Y Z := E.map φ
  have hS_L : Rank r (S.map ι) := hS.map ι
  have hE_L : restrict (α.map φ) (β.map φ) (γ.map φ) ((S.map ι).map Polynomial.C) =
      (Polynomial.X ^ h : L[X]) • T_L.map Polynomial.C +
        (Polynomial.X ^ (h + 1) : L[X]) • E_L := by
    have hmap : (restrict α β γ (S.map Polynomial.C)).map φ =
        restrict (α.map φ) (β.map φ) (γ.map φ) ((S.map ι).map Polynomial.C) := by
      rw [map_restrict]
      congr 1
      funext x' y' z'
      simp only [Tensor.map_apply, φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [← hmap, hE]
    funext x y z
    simp only [Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ,
      Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, T_L, E_L]
  rw [GeometricBorderRankLE, MvPolynomial.mem_zeroLocus_iff]
  intro P hP
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hP
  let vPoly : X × Y × Z → L[X] :=
    fun p => Polynomial.C (T_L p.1 p.2.1 p.2.2) + Polynomial.X * E_L p.1 p.2.1 p.2.2
  let q : L[X] := MvPolynomial.aeval vPoly P
  have hq_eval (c : L) : q.eval c = MvPolynomial.aeval (fun p => (vPoly p).eval c) P := by
    rw [← Polynomial.coe_aeval_eq_eval]
    have hext : (Polynomial.aeval c).comp (MvPolynomial.aeval vPoly) =
        MvPolynomial.aeval (fun p : X × Y × Z => (vPoly p).eval c) :=
      MvPolynomial.algHom_ext fun p => by
        simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          Polynomial.coe_aeval_eq_eval]
    exact AlgHom.congr_fun hext P
  have hq_root (c : L) (hc : c ≠ 0) : q.IsRoot c := by
    rw [Polynomial.IsRoot, hq_eval]
    let ev : L[X] →+* L := Polynomial.evalRingHom c
    let T_c : Tensor L X Y Z := fun x y z => T_L x y z + c * (E_L x y z).eval c
    have hT_c : IsRestriction T_c (S.map ι) := by
      refine ⟨(α.map φ).map ev, (β.map φ).map ev, (c ^ h)⁻¹ • (γ.map φ).map ev, ?_⟩
      funext x y z
      have hval := congrArg (fun M : Tensor L[X] X Y Z => ev (M x y z)) hE_L
      have hres : ev (restrict (α.map φ) (β.map φ) (γ.map φ) ((S.map ι).map Polynomial.C) x y z) =
          restrict ((α.map φ).map ev) ((β.map φ).map ev) ((γ.map φ).map ev) (S.map ι) x y z := by
        simp only [restrict, Matrix.map_apply, Tensor.map_apply, map_sum, map_mul, ev,
          Polynomial.coe_evalRingHom, Polynomial.eval_C]
      have hrhs : ev (((Polynomial.X ^ h : L[X]) • T_L.map Polynomial.C +
            (Polynomial.X ^ (h + 1) : L[X]) • E_L) x y z) =
          c ^ h * T_c x y z := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Tensor.map_apply, ev,
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, T_c]
        ring
      have hscale : restrict ((α.map φ).map ev) ((β.map φ).map ev)
            ((c ^ h)⁻¹ • (γ.map φ).map ev) (S.map ι) x y z =
          (c ^ h)⁻¹ * restrict ((α.map φ).map ev) ((β.map φ).map ev) ((γ.map φ).map ev)
            (S.map ι) x y z := by
        sum_ring [restrict, Matrix.smul_apply, smul_eq_mul]
      rw [hscale, ← hres, hval, hrhs, inv_mul_cancel_left₀ (pow_ne_zero h hc)]
    have hv_eq : (fun p : X × Y × Z => (vPoly p).eval c) = fun p => T_c p.1 p.2.1 p.2.2 := by
      funext ⟨x, y, z⟩
      simp only [vPoly, T_c, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]
    rw [hv_eq]
    exact hP (fun p => T_c p.1 p.2.1 p.2.2) (hT_c.trans hS_L)
  have hinf : ({c : L | q.IsRoot c}).Infinite := by
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))).mono ?_
    intro c hc
    exact hq_root c (by simpa only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] using hc)
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hinf
  have h0 := congrArg (Polynomial.eval 0) hq0
  rw [hq_eval 0, Polynomial.eval_zero] at h0
  simpa only [vPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, zero_mul, add_zero, T_L, Tensor.map_apply, ι] using h0

/-- The `W`-state tensor has geometric border rank at most `2` over every field `K`. -/
theorem geometricBorderRankLE_wState_two (K : Type*) [Field K] :
    GeometricBorderRankLE 2 (wState K) :=
  (isDegen_wState_unit_two K).geometricBorderRankLE (IsRestriction.refl (unit 2))

/-- The `W`-state tensor does not have geometric border rank `≤ 1` over any field `K`
(regardless of characteristic), so its exact geometric border rank is `2`. -/
theorem not_geometricBorderRankLE_one_wState (K : Type*) [Field K] :
    ¬ GeometricBorderRankLE 1 (wState K) := by
  intro h
  have hdet : (coordinateMatrix (wState K) (fun i j : Fin 2 => (i, j, 0))).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [coordinateMatrix, wState]
  have hle := h.card_le_of_minor (fun i j : Fin 2 => (i, j, 0)) hdet fun S hr =>
    hr.swap13.rank_flattening_submatrix_le id (fun _ => 0) id
  simp at hle

/-- The `W`-state tensor does not have exact rank `≤ 2` over any field `K` (regardless of
characteristic). -/
theorem not_rank_two_wState (K : Type*) [Field K] : ¬ Rank 2 (wState K) := by
  rintro ⟨α, β, γ, h⟩
  let A : Matrix (Fin 2) (Fin 2) K := αᵀ
  let D₀ : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal (γ 0)
  let D₁ : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal (γ 1)
  let M₀ : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
  let M₁ : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
  have hslice (k : Fin 2) :
      A * Matrix.diagonal (γ k) * β = Matrix.of fun i j => wState K i j k := by
    ext i j
    have hij := congrFun (congrFun (congrFun h i) j) k
    rw [restrict_unit] at hij
    simp only [Matrix.of_apply]
    rw [← hij, Matrix.mul_apply]
    simp only [A, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hM₀ : A * D₀ * β = M₀ := by
    refine (hslice 0).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀]
  have hM₁ : A * D₁ * β = M₁ := by
    refine (hslice 1).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₁]
  have hdet : (A * D₀).det * β.det = -1 := by
    rw [← Matrix.det_mul, hM₀, Matrix.det_fin_two]
    simp [M₀]
  have hunit_neg_one : IsUnit (-1 : K) := isUnit_iff_ne_zero.mpr (by simp)
  have hAD₀ : IsUnit (A * D₀).det := isUnit_of_mul_isUnit_left (hdet.symm ▸ hunit_neg_one)
  have hβ : IsUnit β.det := isUnit_of_mul_isUnit_right (hdet.symm ▸ hunit_neg_one)
  have hD₀_unit : IsUnit D₀.det := isUnit_of_mul_isUnit_right (by simpa [Matrix.det_mul] using hAD₀)
  have hD₀_diag : γ 0 0 * γ 0 1 ≠ 0 := by
    have hne := hD₀_unit.ne_zero
    simpa [D₀, Matrix.det_diagonal, Fin.prod_univ_two] using hne
  have hγ0 : γ 0 0 ≠ 0 := left_ne_zero_of_mul hD₀_diag
  have hγ1 : γ 0 1 ≠ 0 := right_ne_zero_of_mul hD₀_diag
  let D : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal fun t => γ 1 t / γ 0 t
  have hD : D₀ * D = D₁ := by
    ext t s
    fin_cases t <;> fin_cases s <;> simp [D₀, D₁, D, mul_div_cancel₀ _ hγ0, mul_div_cancel₀ _ hγ1]
  let N : Matrix (Fin 2) (Fin 2) K := M₀ * M₁
  have hM₀sq : M₀ * M₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀]
  have hNsq : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, M₀, M₁]
  have hN10 : N 1 0 = 1 := by simp [N, M₀, M₁]
  have hconj : β * N = D * β := by
    have hmul : (A * D₀) * (β * N) = (A * D₀) * (D * β) := by
      calc (A * D₀) * (β * N)
          = (A * D₀ * β) * (M₀ * M₁) := by simp only [N, Matrix.mul_assoc]
        _ = (M₀ * M₀) * M₁ := by rw [hM₀, Matrix.mul_assoc]
        _ = M₁ := by rw [hM₀sq, Matrix.one_mul]
        _ = A * D₁ * β := hM₁.symm
        _ = (A * D₀) * (D * β) := by rw [← hD]; simp only [Matrix.mul_assoc]
    have hcancel := congrArg ((A * D₀)⁻¹ * ·) hmul
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hAD₀] using hcancel
  have hDsqβ : (D * D) * β = 0 := by
    calc (D * D) * β
        = D * (D * β) := Matrix.mul_assoc D D β
      _ = D * (β * N) := by rw [hconj]
      _ = (D * β) * N := (Matrix.mul_assoc D β N).symm
      _ = (β * N) * N := by rw [hconj]
      _ = β * (N * N) := Matrix.mul_assoc β N N
      _ = 0 := by rw [hNsq, Matrix.mul_zero]
  have hDsq : D * D = 0 := by
    have hcancel := congrArg (· * β⁻¹) hDsqβ
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hβ, Matrix.zero_mul] using hcancel
  have hD0 : D = 0 := by
    ext t s
    fin_cases t <;> fin_cases s
    · have h00 := congrFun (congrFun hDsq 0) 0
      have hsq : γ 1 0 / γ 0 0 * (γ 1 0 / γ 0 0) = 0 := by
        simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using h00
      simp only [D, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      exact mul_self_eq_zero.mp hsq
    · simp [D]
    · simp [D]
    · have h11 := congrFun (congrFun hDsq 1) 1
      have hsq : γ 1 1 / γ 0 1 * (γ 1 1 / γ 0 1) = 0 := by
        simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using h11
      simp only [D, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      exact mul_self_eq_zero.mp hsq
  have hβN0 : β * N = 0 := by rw [hconj, hD0, Matrix.zero_mul]
  have hN0 : N = 0 := by
    have hcancel := congrArg (β⁻¹ * ·) hβN0
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hβ, Matrix.mul_zero] using hcancel
  have h01 : (0 : K) = 1 := by
    have h10 := congrFun (congrFun hN0 1) 0
    simpa [hN10] using h10.symm
  exact zero_ne_one h01

/-- Explicit three-term rank decomposition of `wState R` over any commutative semiring `R`. -/
theorem rank_three_wState (R : Type*) [CommSemiring R] : Rank 3 (wState R) := by
  let α : Matrix (Fin 3) (Fin 2) R := !![1, 0; 1, 0; 0, 1]
  let β : Matrix (Fin 3) (Fin 2) R := !![1, 0; 0, 1; 1, 0]
  let γ : Matrix (Fin 2) (Fin 3) R := !![0, 1, 1; 1, 0, 0]
  refine ⟨α, β, γ, ?_⟩
  funext i j k
  rw [restrict_unit]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [α, β, γ, Fin.sum_univ_three]

/-- Over every field `K`, the exact tensor rank of `wState K` is `3`. -/
theorem rank_wState (K : Type*) [Field K] : rank (wState K) = 3 := by
  apply le_antisymm (rank_le_iff.mpr (rank_three_wState K))
  by_contra! hlt
  exact not_rank_two_wState K (rank_le_iff.mp (Nat.lt_succ_iff.mp hlt))

/-- Over every field `K`, there exists a tensor in `Fin 2 × Fin 2 × Fin 2` with exact geometric
border rank `2` (and order-`1` degeneration from `unit 2`) and exact tensor rank `3`. -/
theorem exists_isDegen_unit_two_and_not_rank_two (K : Type*) [Field K] :
    ∃ T : Tensor K (Fin 2) (Fin 2) (Fin 2),
      IsDegen 1 T (unit 2) ∧ GeometricBorderRankLE 2 T ∧ ¬ GeometricBorderRankLE 1 T ∧
        Rank 3 T ∧ ¬ Rank 2 T :=
  ⟨wState K, isDegen_wState_unit_two K, geometricBorderRankLE_wState_two K,
    not_geometricBorderRankLE_one_wState K, rank_three_wState K, not_rank_two_wState K⟩

/-! ### Concrete field instantiations and boundary witnesses -/

-- Concrete bilinear evaluation and exact geometric border rank `2` vs. exact rank `3` over `ℚ`
-- and `ℂ` (characteristic `0`) and `ZMod 2` (characteristic `2`).
private example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (wState ℚ).bil ![2, 3] ![5, 7] 0 = 29 ∧ (wState ℚ).bil ![2, 3] ![5, 7] 1 = 10 ∧
      (GeometricBorderRankLE 2 (wState ℚ) ∧ ¬ GeometricBorderRankLE 1 (wState ℚ) ∧
        rank (wState ℚ) = 3) ∧
      (GeometricBorderRankLE 2 (wState ℂ) ∧ ¬ GeometricBorderRankLE 1 (wState ℂ) ∧
        rank (wState ℂ) = 3) ∧
      (GeometricBorderRankLE 2 (wState (ZMod 2)) ∧
        ¬ GeometricBorderRankLE 1 (wState (ZMod 2)) ∧ rank (wState (ZMod 2)) = 3) := by
  intro _
  refine ⟨?_, ?_,
    ⟨geometricBorderRankLE_wState_two ℚ, not_geometricBorderRankLE_one_wState ℚ, rank_wState ℚ⟩,
    ⟨geometricBorderRankLE_wState_two ℂ, not_geometricBorderRankLE_one_wState ℂ, rank_wState ℂ⟩,
    ⟨geometricBorderRankLE_wState_two (ZMod 2), not_geometricBorderRankLE_one_wState (ZMod 2),
      rank_wState (ZMod 2)⟩⟩
  · simp only [bil, wState, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      zero_mul, add_zero, zero_add]
    ring
  · simp only [bil, wState, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      zero_mul, add_zero]
    ring

-- Boundary witness: exact rank is not preserved by order-`1` degeneration (`unit 2` has exact
-- rank `2`, yet `IsDegen 1 (wState ℚ) (unit 2)` has `¬ Rank 2`).
private example :
    Rank 2 (unit 2 : Tensor ℚ _ _ _) ∧
      ¬ Rank 1 (unit 2 : Tensor ℚ _ _ _) ∧
      IsDegen 1 (wState ℚ) (unit 2) ∧
      ¬ Rank 2 (wState ℚ) := by
  refine ⟨IsRestriction.refl (unit 2), fun h1 => ?_, isDegen_wState_unit_two ℚ,
    not_rank_two_wState ℚ⟩
  have hle := h1.rank_flattening_submatrix_le (id : Fin 2 → _) id id
  have hid : (Matrix.of fun i j : Fin 2 => (unit 2 : Tensor ℚ _ _ _) j j i) = 1 := by
    ext i j
    simp [unit, Matrix.one_apply, eq_comm]
  simp only [id_eq] at hle
  rw [hid, Matrix.rank_one, Fintype.card_fin] at hle
  omega

-- Boundary witness: each individual output slice of `wState ℚ` has rank at most `2` (slice `0`
-- has rank `2` and slice `1` has rank `1`), so only their simultaneous coupling obstructs rank `2`.
private example :
    Rank 2 (fun i j k : Fin 2 => if k = 0 then wState ℚ i j 0 else 0) ∧
      Rank 1 (fun i j k : Fin 2 => if k = 1 then wState ℚ i j 1 else 0) := by
  refine ⟨⟨!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 0], ?_⟩,
      ⟨!![1, 0], !![1, 0], !![0; 1], ?_⟩⟩
  · ext i j k
    rw [restrict_unit]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [wState, Fin.sum_univ_two]
  · ext i j k
    rw [restrict_unit]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [wState]

end Cslib.Tensor
