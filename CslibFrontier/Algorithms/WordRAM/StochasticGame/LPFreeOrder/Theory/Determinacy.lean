/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.BareissMMatrix
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.MarkovChain
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discounted `λ`-SSGs, Positional Determinacy, and Bellman Optimality

This module proves positional determinacy for arbitrary (possibly non-stopping) finite Simple
Stochastic Games (`SimpleStochasticGame.exists_gameValue`) via discounted `λ`-SSGs (`0 ≤ λ < 1`)
and an algebraic `λ → 1⁻` limit, and proves that every game value satisfies the Bellman optimality
equations (`SimpleStochasticGame.isGameValue_bellmanOp`).

## Main results

* `SimpleStochasticGame.exists_gameValue`: every finite SSG admits a positional saddle-point
  game value `v : Fin G.n → ℚ`.
* `SimpleStochasticGame.isGameValue_mem_Icc`: every game value lies in `[0, 1]`.
* `SimpleStochasticGame.exists_argmax_diff_pos` and
  `SimpleStochasticGame.chainVal_le_of_argmax_step_le`: argmax comparison principles for
  `chainVal`.
* `SimpleStochasticGame.isGameValue_bellmanOp`: every game value is a Bellman fixed point.

## Implementation notes

* The internal `IsDiscSaddlePair` is a `Prop`-valued structure with named fields (`isMax`, `isMin`,
  `le_min`, `max_le`), eliminating nested positional projections across the discounted induction.
* `discMMatrix_mulVec_apply` serves as the coordinate normal form for discounted M-matrix systems.
* The discounted determinacy induction on `excessEdges G` is factored into one-step Bellman lemmas
  (`discVal_bellman_max_of_saddle`, `discVal_bellman_min_of_saddle`), `max`/`min` edge-split
  merging lemmas, and the outdegree-`1` base case (`discVal_eq_of_outdeg_one`).

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Discounted `λ`-SSGs (`0 ≤ λ < 1`) and algebraic `λ → 1⁻` limit -/

section DiscountedSSG

private def discMMatrix (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ) :
    Matrix (Fin G.n) (Fin G.n) ℚ :=
  (2 : ℚ) • (1 : Matrix (Fin G.n) (Fin G.n) ℚ) -
    lam • (G.chainMatrix σ ρ).map (Int.cast : ℤ → ℚ)

private def discRhs (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ)
    (u : Fin G.n) : ℚ :=
  if G.vtype u = .sink1 then 2 else lam * (G.chainRhs σ ρ u : ℚ)

private theorem discMMatrix_mulVec_apply (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (lam : ℚ) (x : Fin G.n → ℚ) (u : Fin G.n) :
    (G.discMMatrix σ ρ lam *ᵥ x) u =
      2 * x u - lam * ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v := by
  simp only [discMMatrix, mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_assoc]
  congr 1
  simp [mul_ite]

private theorem discMMatrix_nonneg_of_mulVec_nonneg {G : SimpleStochasticGame}
    {σ ρ : Fin G.n → Fin G.n} {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {x : Fin G.n → ℚ} (hx : ∀ u, 0 ≤ (G.discMMatrix σ ρ lam *ᵥ x) u) : ∀ u, 0 ≤ x u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  let m : ℚ := Finset.univ.inf' hne x
  have hm_neg : m < 0 := lt_of_le_of_lt (Finset.inf'_le x (Finset.mem_univ u₀)) hu₀
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_inf' hne x
  have hA := (G.chainMatrix_isHalfAvgSystem σ ρ).absorbing
  have hrow := G.discMMatrix_mulVec_apply σ ρ lam x u
  have hsum_ge : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v ≥
      (∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ)) * m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ v))
        (by exact_mod_cast hA.nonneg u v)
  have hA_le : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) ≤ 2 := by exact_mod_cast hA.rowSum_le u
  have hge_2m : (∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ)) * m ≥ 2 * m :=
    mul_le_mul_of_nonpos_right hA_le hm_neg.le
  have hmul_ge : lam * ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v ≥ lam * (2 * m) :=
    mul_le_mul_of_nonneg_left (hge_2m.trans hsum_ge) hlam0
  have hxu : x u = m := hu_eq.symm
  have hge0 := hx u
  rw [hrow, hxu] at hge0
  nlinarith

private theorem discMMatrix_det_ne_zero (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) : (G.discMMatrix σ ρ lam).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 (x := x) fun u => by
    rw [hMx]
    simp
  have h2 := G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 (x := -x) fun u => by
    rw [Matrix.mulVec_neg, hMx]
    simp
  apply hx0
  funext u
  change x u = 0
  have ha := h1 u
  have hb : 0 ≤ -x u := h2 u
  linarith

private noncomputable def discVal (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ) :
    Fin G.n → ℚ :=
  (G.discMMatrix σ ρ lam)⁻¹ *ᵥ G.discRhs σ ρ lam

private theorem discVal_mulVec {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
  have hdet := G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1
  rw [discVal, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private theorem discVal_mem_Icc {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    0 ≤ G.discVal σ ρ lam u ∧ G.discVal σ ρ lam u ≤ 1 := by
  have hsys := G.chainMatrix_isHalfAvgSystem σ ρ
  have hmul := G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1
  have hlow : ∀ i, 0 ≤ G.discVal σ ρ lam i :=
    G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 fun i => by
      rw [hmul]
      unfold discRhs
      split_ifs
      · norm_num
      · exact mul_nonneg hlam0 (by exact_mod_cast hsys.rhs_nonneg i)
  have hhi : ∀ i, 0 ≤ ((fun _ : Fin G.n => (1 : ℚ)) - G.discVal σ ρ lam) i :=
    G.discMMatrix_nonneg_of_mulVec_nonneg hlam0 hlam1 fun i => by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hmul, discMMatrix_mulVec_apply]
      simp only [mul_one]
      unfold discRhs
      split_ifs with ht1
      · have h0 : ∀ j, G.chainMatrix σ ρ i j = 0 := fun j => by simp [chainMatrix, ht1]
        simp [h0]
      · have hQ : ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
          exact_mod_cast hsys.rowSum_add_rhs_le i
        have hsum_nn : 0 ≤ ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) :=
          add_nonneg (Finset.sum_nonneg fun j _ => by exact_mod_cast hsys.absorbing.nonneg i j)
            (by exact_mod_cast hsys.rhs_nonneg i)
        nlinarith
  have hi' := hhi u
  simp only [Pi.sub_apply] at hi'
  exact ⟨hlow u, by linarith⟩

private theorem discVal_eq_zero_of_notMem {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u : Fin G.n} (hu : u ∉ G.chainReach1 σ ρ) :
    G.discVal σ ρ lam u = 0 := by
  have hu_row := congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) u
  have hne1 : G.vtype u ≠ .sink1 := fun h => hu (G.sink1_mem_chainReach1 σ ρ h)
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb0 : G.discRhs σ ρ lam u = 0 := by simp [discRhs, chainRhs, hu, hne1]
  rw [discMMatrix_mulVec_apply] at hu_row
  simp only [hA0, hb0, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at hu_row
  linarith

private theorem discVal_sink1 {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.discVal σ ρ lam u = 1 := by
  have hu_row := congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) u
  have hA0 : ∀ v, G.chainMatrix σ ρ u v = 0 := fun v => by simp [chainMatrix, hu]
  have hb2 : G.discRhs σ ρ lam u = 2 := by simp [discRhs, hu]
  rw [discMMatrix_mulVec_apply] at hu_row
  simp only [hA0, hb2, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at hu_row
  linarith

private theorem discVal_evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    G.discVal σ ρ lam u =
      match G.vtype u with
      | .sink0 => 0
      | .sink1 => 1
      | .max => lam * G.discVal σ ρ lam (σ u)
      | .min => lam * G.discVal σ ρ lam (ρ u)
      | .avg =>
        lam * ((G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2) := by
  by_cases hR : u ∈ G.chainReach1 σ ρ
  · by_cases ht1 : G.vtype u = .sink1
    · rw [G.discVal_sink1 hlam0 hlam1 ht1]
      simp [ht1]
    · have hu_row := congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) u
      rw [discMMatrix_mulVec_apply] at hu_row
      have htot := G.sum_chainMatrix_add_rhs_eq σ ρ
        (fun _ hw => G.discVal_eq_zero_of_notMem hlam0 hlam1 hw)
        (fun _ hw => G.discVal_sink1 hlam0 hlam1 hw) hR ht1
      have hrhs : G.discRhs σ ρ lam u = lam * (G.chainRhs σ ρ u : ℚ) := by
        simp [discRhs, ht1]
      have hlam_eq : G.discVal σ ρ lam u = lam * G.evalStep σ ρ (G.discVal σ ρ lam) u := by
        have hscaled := congrArg (lam * ·) htot
        linarith
      rw [hlam_eq]
      cases ht : G.vtype u with
      | sink0 => exact absurd hR (G.sink0_notMem_chainReach1 σ ρ ht)
      | sink1 => exact absurd ht ht1
      | max | min | avg => simp [evalStep, ht]
  · have hfix := G.chainReachStep_chainReach1 σ ρ
    have hnot : u ∉ G.chainReachStep σ ρ (G.chainReach1 σ ρ) := by rwa [hfix]
    rw [mem_chainReachStep_iff, not_or] at hnot
    have hnot2 := hnot.2
    rw [G.discVal_eq_zero_of_notMem hlam0 hlam1 hR]
    cases ht : G.vtype u with
    | sink0 => rfl
    | sink1 => simp [ht] at hnot2
    | max =>
      simp only [ht] at hnot2
      simp [G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2]
    | min =>
      simp only [ht] at hnot2
      simp [G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2]
    | avg =>
      simp only [ht, not_or] at hnot2
      simp [G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2.1,
        G.discVal_eq_zero_of_notMem hlam0 hlam1 hnot2.2]

/-- Algebraic `λ → 1⁻` error bound: `0 ≤ chainVal G σ ρ u - discVal G σ ρ lam u ≤ (1 - lam) * C`. -/
private theorem chainVal_sub_discVal_bound (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ lam : ℚ, 0 ≤ lam → lam < 1 → ∀ u : Fin G.n,
      0 ≤ G.chainVal σ ρ u - G.discVal σ ρ lam u ∧
        G.chainVal σ ρ u - G.discVal σ ρ lam u ≤ (1 - lam) * C := by
  have hsys := G.chainMatrix_isHalfAvgSystem σ ρ
  have hA := hsys.absorbing
  let M₁ := halfAvgMMatrixQ (G.chainMatrix σ ρ)
  let C : ℚ := 4 * ∑ u : Fin G.n, ∑ v : Fin G.n, M₁⁻¹ u v
  have hInv_nn : ∀ u v, 0 ≤ M₁⁻¹ u v := fun u v => hA.inv_apply_nonneg u v
  refine ⟨C, mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hInv_nn u v), ?_⟩
  intro lam hlam0 hlam1 u
  have hdet₁ := hA.det_ne_zero_rat
  have hMx₁ := G.chainVal_mulVec σ ρ
  have hMx_lam := G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1
  -- Compute and bound `M₁ *ᵥ (chainVal - discVal)` coordinatewise by `4 * (1 - lam)`.
  let diff := G.chainVal σ ρ - G.discVal σ ρ lam
  have hMdiff : ∀ i, (M₁ *ᵥ diff) i =
      ((G.chainRhs σ ρ i : ℚ) - G.discRhs σ ρ lam i) +
        (1 - lam) * ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j := by
    intro i
    have h1 := congrFun hMx₁ i
    have h2 := congrFun hMx_lam i
    have hsub : (M₁ *ᵥ diff) i = (M₁ *ᵥ G.chainVal σ ρ) i - (M₁ *ᵥ G.discVal σ ρ lam) i := by
      simp [diff, Matrix.mulVec_sub]
    have hM1_x := halfAvgMMatrixQ_mulVec_apply (G.chainMatrix σ ρ) (G.discVal σ ρ lam) i
    have hMl_x := G.discMMatrix_mulVec_apply σ ρ lam (G.discVal σ ρ lam) i
    rw [hsub, h1, hM1_x]
    rw [hMl_x] at h2
    linarith
  have hMdiff_bounds : ∀ i, 0 ≤ (M₁ *ᵥ diff) i ∧ (M₁ *ᵥ diff) i ≤ 4 * (1 - lam) := by
    intro i
    rw [hMdiff i]
    have hrhs_diff : 0 ≤ (G.chainRhs σ ρ i : ℚ) - G.discRhs σ ρ lam i ∧
        (G.chainRhs σ ρ i : ℚ) - G.discRhs σ ρ lam i ≤ 2 * (1 - lam) := by
      unfold discRhs
      split_ifs with ht1
      · simp [chainRhs, ht1]
        linarith
      · have hnn : (0 : ℚ) ≤ (G.chainRhs σ ρ i : ℚ) := by exact_mod_cast hsys.rhs_nonneg i
        have hle2 : (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
          have hrow := hsys.rowSum_add_rhs_le i
          have hA_nn : 0 ≤ ∑ j : Fin G.n, G.chainMatrix σ ρ i j :=
            Finset.sum_nonneg fun j _ => hA.nonneg i j
          have hZ : G.chainRhs σ ρ i ≤ 2 := by linarith
          exact_mod_cast hZ
        constructor <;> nlinarith
    have hAx_nn : 0 ≤ ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast hA.nonneg i j) (G.discVal_mem_Icc hlam0 hlam1 j).1
    have hAx_le : ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j ≤ 2 := by
      calc ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j
          ≤ ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (G.discVal_mem_Icc hlam0 hlam1 j).2
                (by exact_mod_cast hA.nonneg i j)
        _ = ∑ j : Fin G.n, (G.chainMatrix σ ρ i j : ℚ) := by simp
        _ ≤ 2 := by exact_mod_cast hA.rowSum_le i
    constructor <;> nlinarith
  -- Invert `M₁` using entrywise nonnegativity of `M₁⁻¹`.
  have hdiff_eq : diff = M₁⁻¹ *ᵥ (M₁ *ᵥ diff) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet₁),
      Matrix.one_mulVec]
  have hlow : 0 ≤ diff u := hA.nonneg_of_mulVec_nonneg (fun i => (hMdiff_bounds i).1) u
  have hhi : diff u ≤ (1 - lam) * C := by
    rw [hdiff_eq]
    simp only [mulVec, dotProduct]
    calc ∑ v : Fin G.n, M₁⁻¹ u v * (M₁ *ᵥ diff) v
        ≤ ∑ v : Fin G.n, M₁⁻¹ u v * (4 * (1 - lam)) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hMdiff_bounds v).2 (hInv_nn u v)
      _ = (1 - lam) * (4 * ∑ v : Fin G.n, M₁⁻¹ u v) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (1 - lam) * C := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          dsimp only [C]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hInv_nn i j)
            (Finset.mem_univ u)
  exact ⟨hlow, hhi⟩

private theorem discVal_le_of_super {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : Fin G.n → ℚ}
    (hv : ∀ u, match G.vtype u with
      | .sink0 => 0 ≤ v u
      | .sink1 => 1 ≤ v u
      | .max => lam * v (σ u) ≤ v u
      | .min => lam * v (ρ u) ≤ v u
      | .avg => lam * ((v (G.avgLeft u) + v (G.avgRight u)) / 2) ≤ v u) :
    ∀ u, G.discVal σ ρ lam u ≤ v u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  set M : ℚ := Finset.univ.sup' hne fun u => G.discVal σ ρ lam u - v u
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith)
    (Finset.le_sup' (fun u => G.discVal σ ρ lam u - v u) (Finset.mem_univ u₀))
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' hne fun u => G.discVal σ ρ lam u - v u
  have hle : ∀ w, G.discVal σ ρ lam w - v w ≤ M := fun w =>
    Finset.le_sup' (fun x => G.discVal σ ρ lam x - v x) (Finset.mem_univ w)
  have hdu := G.discVal_evalStep σ ρ hlam0 hlam1 u
  have hvu := hv u
  cases ht : G.vtype u <;> simp only [ht] at hdu hvu
  · linarith
  · linarith
  · have hσ_le := hle (σ u)
    nlinarith
  · have hρ_le := hle (ρ u)
    nlinarith
  · have hl := hle (G.avgLeft u)
    have hr := hle (G.avgRight u)
    have havg : (G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2 -
        (v (G.avgLeft u) + v (G.avgRight u)) / 2 ≤ M := by linarith
    have hml := mul_le_mul_of_nonneg_left havg hlam0
    rw [mul_sub] at hml
    have hMle : G.discVal σ ρ lam u - v u ≤ lam * M := by
      rw [hdu]
      exact (sub_le_sub_left hvu _).trans hml
    have hltM : lam * M < M := by nlinarith
    linarith

private theorem le_discVal_of_sub {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : Fin G.n → ℚ}
    (hv : ∀ u, match G.vtype u with
      | .sink0 => v u ≤ 0
      | .sink1 => v u ≤ 1
      | .max => v u ≤ lam * v (σ u)
      | .min => v u ≤ lam * v (ρ u)
      | .avg => v u ≤ lam * ((v (G.avgLeft u) + v (G.avgRight u)) / 2)) :
    ∀ u, v u ≤ G.discVal σ ρ lam u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin G.n)).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  set M : ℚ := Finset.univ.sup' hne fun u => v u - G.discVal σ ρ lam u
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith)
    (Finset.le_sup' (fun u => v u - G.discVal σ ρ lam u) (Finset.mem_univ u₀))
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' hne fun u => v u - G.discVal σ ρ lam u
  have hle : ∀ w, v w - G.discVal σ ρ lam w ≤ M := fun w =>
    Finset.le_sup' (fun x => v x - G.discVal σ ρ lam x) (Finset.mem_univ w)
  have hdu := G.discVal_evalStep σ ρ hlam0 hlam1 u
  have hvu := hv u
  cases ht : G.vtype u <;> simp only [ht] at hdu hvu
  · linarith
  · linarith
  · have hσ_le := hle (σ u)
    nlinarith
  · have hρ_le := hle (ρ u)
    nlinarith
  · have hl := hle (G.avgLeft u)
    have hr := hle (G.avgRight u)
    have havg : (v (G.avgLeft u) + v (G.avgRight u)) / 2 -
        (G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2 ≤ M := by linarith
    have hml := mul_le_mul_of_nonneg_left havg hlam0
    rw [mul_sub] at hml
    have hMle : v u - G.discVal σ ρ lam u ≤ lam * M := by
      rw [hdu]
      exact (sub_le_sub_right hvu _).trans hml
    have hltM : lam * M < M := by nlinarith
    linarith

/-- A positional saddle-point strategy pair `(σ, ρ)` for the `lam`-discounted SSG. -/
private structure IsDiscSaddlePair (G : SimpleStochasticGame) (lam : ℚ)
    (σ ρ : Fin G.n → Fin G.n) : Prop where
  isMax : G.IsMaxStrategy σ
  isMin : G.IsMinStrategy ρ
  le_min : ∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ lam u ≤ G.discVal σ ρ' lam u
  max_le : ∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ lam u ≤ G.discVal σ ρ lam u

private def excessEdges (G : SimpleStochasticGame) : ℕ :=
  ∑ u : Fin G.n,
    if G.vtype u = .max ∨ G.vtype u = .min then (G.adj u).length - 1 else 0

private def replaceAdj (G : SimpleStochasticGame) (u₀ : Fin G.n) (l : List (Fin G.n))
    (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg) : SimpleStochasticGame where
  n := G.n
  vtype := G.vtype
  adj := fun u => if u = u₀ then l else G.adj u
  avgLeft := G.avgLeft
  avgRight := G.avgRight
  adj_ne_nil := fun u => by by_cases h : u = u₀ <;> simp [h, hl, G.adj_ne_nil]
  avg_adj := fun u hu => by
    have hne : u ≠ u₀ := fun heq => hnotavg (heq ▸ hu)
    simp [hne, G.avg_adj u hu]

private theorem replaceAdj_adj_self (G : SimpleStochasticGame) (u₀ : Fin G.n) (l : List (Fin G.n))
    (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg) :
    (G.replaceAdj u₀ l hl hnotavg).adj u₀ = l := by
  simp [replaceAdj]

private theorem replaceAdj_adj_ne (G : SimpleStochasticGame) (u₀ : Fin G.n) (l : List (Fin G.n))
    (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg) {u : Fin G.n} (hu : u ≠ u₀) :
    (G.replaceAdj u₀ l hl hnotavg).adj u = G.adj u := by
  simp [replaceAdj, hu]

private theorem replaceAdj_excessEdges_lt (G : SimpleStochasticGame) (u₀ : Fin G.n)
    (l : List (Fin G.n)) (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg)
    (htype₀ : G.vtype u₀ = .max ∨ G.vtype u₀ = .min) (hlen : l.length < (G.adj u₀).length) :
    (G.replaceAdj u₀ l hl hnotavg).excessEdges < G.excessEdges := by
  unfold excessEdges
  refine Finset.sum_lt_sum (fun (u : Fin G.n) _ => ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
  · change (if G.vtype u = .max ∨ G.vtype u = .min then
        (if u = u₀ then l else G.adj u).length - 1 else 0) ≤ _
    by_cases h : u = u₀
    · subst h
      simp only [htype₀, ↓reduceIte]
      omega
    · rw [ite_eq_right h]
  · change (if G.vtype u₀ = .max ∨ G.vtype u₀ = .min then
        (if u₀ = u₀ then l else G.adj u₀).length - 1 else 0) < _
    simp only [htype₀, ↓reduceIte]
    have hpos : 1 ≤ l.length := List.length_pos_of_ne_nil hl
    omega

private theorem discVal_bellman_max_of_saddle {H : SimpleStochasticGame} {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {σ ρ : Fin H.n → Fin H.n}
    (hsad : H.IsDiscSaddlePair lam σ ρ) {u : Fin H.n} (htu : H.vtype u = .max)
    {b : Fin H.n} (hb : b ∈ H.adj u) :
    lam * H.discVal σ ρ lam b ≤ H.discVal σ ρ lam u := by
  let σ' := Function.update σ u b
  have hσ' : H.IsMaxStrategy σ' := fun x htx => by
    by_cases hx : x = u
    · subst hx
      simpa [σ'] using hb
    · simpa [σ', hx] using hsad.isMax x htx
  by_contra hlt
  push Not at hlt
  have hsub : ∀ x, H.discVal σ ρ lam x ≤ H.discVal σ' ρ lam x :=
    H.le_discVal_of_sub hlam0 hlam1 fun x => by
      have hx := H.discVal_evalStep σ ρ hlam0 hlam1 x
      by_cases hxu : x = u
      · subst hxu
        simp only [htu, σ', Function.update_self] at hx ⊢
        linarith
      · have hupd : σ' x = σ x := Function.update_of_ne hxu b σ
        cases htx : H.vtype x with
        | sink0 | sink1 | min | avg =>
          simp only [htx] at hx
          exact hx.le
        | max =>
          simp only [htx] at hx
          rw [hupd]
          exact hx.le
  have hstep := H.discVal_evalStep σ' ρ hlam0 hlam1 u
  simp only [htu, σ', Function.update_self] at hstep
  have hge : lam * H.discVal σ ρ lam b ≤ lam * H.discVal σ' ρ lam b :=
    mul_le_mul_of_nonneg_left (hsub b) hlam0
  have hle := hsad.max_le σ' hσ' u
  linarith

private theorem discVal_bellman_min_of_saddle {H : SimpleStochasticGame} {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {σ ρ : Fin H.n → Fin H.n}
    (hsad : H.IsDiscSaddlePair lam σ ρ) {u : Fin H.n} (htu : H.vtype u = .min)
    {b : Fin H.n} (hb : b ∈ H.adj u) :
    H.discVal σ ρ lam u ≤ lam * H.discVal σ ρ lam b := by
  let ρ' := Function.update ρ u b
  have hρ' : H.IsMinStrategy ρ' := fun x htx => by
    by_cases hx : x = u
    · subst hx
      simpa [ρ'] using hb
    · simpa [ρ', hx] using hsad.isMin x htx
  by_contra hlt
  push Not at hlt
  have hsup : ∀ x, H.discVal σ ρ' lam x ≤ H.discVal σ ρ lam x :=
    H.discVal_le_of_super hlam0 hlam1 fun x => by
      have hx := H.discVal_evalStep σ ρ hlam0 hlam1 x
      by_cases hxu : x = u
      · subst hxu
        simp only [htu, ρ', Function.update_self] at hx ⊢
        linarith
      · have hupd : ρ' x = ρ x := Function.update_of_ne hxu b ρ
        cases htx : H.vtype x with
        | sink0 | sink1 | max | avg =>
          simp only [htx] at hx
          exact hx.ge
        | min =>
          simp only [htx] at hx
          rw [hupd]
          exact hx.ge
  have hstep := H.discVal_evalStep σ ρ' hlam0 hlam1 u
  simp only [htu, ρ', Function.update_self] at hstep
  have hle_b : lam * H.discVal σ ρ' lam b ≤ lam * H.discVal σ ρ lam b :=
    mul_le_mul_of_nonneg_left (hsup b) hlam0
  have hle := hsad.le_min ρ' hρ' u
  linarith

private theorem exists_disc_saddle_of_split_max {G : SimpleStochasticGame} {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u₀ : Fin G.n}
    (hmax₀ : G.vtype u₀ = .max) (hnotavg : G.vtype u₀ ≠ .avg)
    {A B : List (Fin G.n)} (hA : A ≠ []) (hB : B ≠ [])
    (hAsub : ∀ x ∈ A, x ∈ G.adj u₀) (hcov : ∀ x ∈ G.adj u₀, x ∈ A ∨ x ∈ B)
    {σA ρA σB ρB : Fin G.n → Fin G.n}
    (hsadA : (G.replaceAdj u₀ A hA hnotavg).IsDiscSaddlePair lam σA ρA)
    (hsadB : (G.replaceAdj u₀ B hB hnotavg).IsDiscSaddlePair lam σB ρB)
    (hcmp : G.discVal σB ρB lam u₀ ≤ G.discVal σA ρA lam u₀) :
    ∃ σ ρ, G.IsDiscSaddlePair lam σ ρ := by
  let GA := G.replaceAdj u₀ A hA hnotavg
  let GB := G.replaceAdj u₀ B hB hnotavg
  have hGA_self : GA.adj u₀ = A := G.replaceAdj_adj_self u₀ A hA hnotavg
  have hGA_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GA.adj u = G.adj u := fun h =>
    G.replaceAdj_adj_ne u₀ A hA hnotavg h
  have hGB_self : GB.adj u₀ = B := G.replaceAdj_adj_self u₀ B hB hnotavg
  have hGB_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GB.adj u = G.adj u := fun h =>
    G.replaceAdj_adj_ne u₀ B hB hnotavg h
  have hσAG : G.IsMaxStrategy σA := fun u hu => by
    have h1 := hsadA.isMax u hu
    by_cases h : u = u₀
    · rw [h] at h1 ⊢
      rw [hGA_self] at h1
      exact hAsub _ h1
    · change σA u ∈ GA.adj u at h1
      rwa [hGA_ne h] at h1
  have hρAG : G.IsMinStrategy ρA := fun u hu => by
    have hne : u ≠ u₀ := fun h => by
      rw [h, hmax₀] at hu
      cases hu
    have h1 := hsadA.isMin u hu
    rwa [hGA_ne hne] at h1
  have hρBG : G.IsMinStrategy ρB := fun u hu => by
    have hne : u ≠ u₀ := fun h => by
      rw [h, hmax₀] at hu
      cases hu
    have h2 := hsadB.isMin u hu
    rwa [hGB_ne hne] at h2
  -- Show no edge `b ∈ B` strictly improves MAX's discounted value at `u₀`.
  have hB_le : ∀ b ∈ B, lam * G.discVal σA ρA lam b ≤ G.discVal σA ρA lam u₀ := by
    intro b hb
    by_contra hlt
    push Not at hlt
    let σ' := Function.update σA u₀ b
    have hσ' : GB.IsMaxStrategy σ' := fun (x : Fin G.n) hx => by
      change σ' x ∈ GB.adj x
      by_cases hxu : x = u₀
      · rw [hxu, hGB_self]
        change Function.update σA u₀ b u₀ ∈ B
        rw [Function.update_self]
        exact hb
      · rw [hGB_ne hxu]
        change Function.update σA u₀ b x ∈ G.adj x
        rw [Function.update_of_ne hxu]
        exact hσAG x hx
    have hsub : ∀ x, G.discVal σA ρA lam x ≤ G.discVal σ' ρB lam x :=
      G.le_discVal_of_sub hlam0 hlam1 fun x => by
        have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
        by_cases hxu : x = u₀
        · rw [hxu] at hx ⊢
          have hupd : σ' u₀ = b := Function.update_self u₀ b σA
          simp only [hmax₀, hupd] at hx ⊢
          linarith
        · have hupd : σ' x = σA x := Function.update_of_ne hxu b σA
          cases htx : G.vtype x with
          | sink0 | sink1 | avg =>
            simp only [htx] at hx
            exact hx.le
          | max =>
            simp only [htx] at hx
            rw [hupd]
            exact hx.le
          | min =>
            have hmemA : ρB x ∈ GA.adj x := by
              rw [hGA_ne hxu]
              exact hρBG x htx
            exact discVal_bellman_min_of_saddle hlam0 hlam1 hsadA htx hmemA
    have hstep := G.discVal_evalStep σ' ρB hlam0 hlam1 u₀
    have hupd : σ' u₀ = b := Function.update_self u₀ b σA
    simp only [hmax₀, hupd] at hstep
    have hmaxB : G.discVal σ' ρB lam u₀ ≤ G.discVal σB ρB lam u₀ := hsadB.max_le σ' hσ' u₀
    linarith [mul_le_mul_of_nonneg_left (hsub b) hlam0, hmaxB]
  refine ⟨σA, ρA, { isMax := hσAG, isMin := hρAG, le_min := ?_, max_le := ?_ }⟩
  · intro ρ' hρ' u
    exact hsadA.le_min ρ' (fun (x : Fin G.n) hx => by
      have hne : x ≠ u₀ := fun h => by
        rw [h] at hx
        change G.vtype u₀ = .min at hx
        rw [hmax₀] at hx
        cases hx
      change ρ' x ∈ GA.adj x
      rw [hGA_ne hne]
      exact hρ' x hx) u
  · intro σ' hσ'
    exact G.discVal_le_of_super hlam0 hlam1 fun x => by
      have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
      cases htx : G.vtype x with
      | sink0 | sink1 | min | avg =>
        simp only [htx] at hx
        exact hx.ge
      | max =>
        by_cases hxu : x = u₀
        · rw [hxu] at htx ⊢
          rcases hcov (σ' u₀) (hσ' u₀ htx) with hA' | hB'
          · have hmemA : σ' u₀ ∈ GA.adj u₀ := by
              rw [hGA_self]
              exact hA'
            exact discVal_bellman_max_of_saddle hlam0 hlam1 hsadA htx hmemA
          · exact hB_le (σ' u₀) hB'
        · have hmemA : σ' x ∈ GA.adj x := by
            rw [hGA_ne hxu]
            exact hσ' x htx
          exact discVal_bellman_max_of_saddle hlam0 hlam1 hsadA htx hmemA

private theorem exists_disc_saddle_of_split_min {G : SimpleStochasticGame} {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u₀ : Fin G.n}
    (hmin₀ : G.vtype u₀ = .min) (hnotavg : G.vtype u₀ ≠ .avg)
    {A B : List (Fin G.n)} (hA : A ≠ []) (hB : B ≠ [])
    (hAsub : ∀ x ∈ A, x ∈ G.adj u₀) (hcov : ∀ x ∈ G.adj u₀, x ∈ A ∨ x ∈ B)
    {σA ρA σB ρB : Fin G.n → Fin G.n}
    (hsadA : (G.replaceAdj u₀ A hA hnotavg).IsDiscSaddlePair lam σA ρA)
    (hsadB : (G.replaceAdj u₀ B hB hnotavg).IsDiscSaddlePair lam σB ρB)
    (hcmp : G.discVal σA ρA lam u₀ ≤ G.discVal σB ρB lam u₀) :
    ∃ σ ρ, G.IsDiscSaddlePair lam σ ρ := by
  let GA := G.replaceAdj u₀ A hA hnotavg
  let GB := G.replaceAdj u₀ B hB hnotavg
  have hGA_self : GA.adj u₀ = A := G.replaceAdj_adj_self u₀ A hA hnotavg
  have hGA_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GA.adj u = G.adj u := fun h =>
    G.replaceAdj_adj_ne u₀ A hA hnotavg h
  have hGB_self : GB.adj u₀ = B := G.replaceAdj_adj_self u₀ B hB hnotavg
  have hGB_ne : ∀ {u : Fin G.n}, u ≠ u₀ → GB.adj u = G.adj u := fun h =>
    G.replaceAdj_adj_ne u₀ B hB hnotavg h
  have hρAG : G.IsMinStrategy ρA := fun u hu => by
    have h1 := hsadA.isMin u hu
    by_cases h : u = u₀
    · rw [h] at h1 ⊢
      rw [hGA_self] at h1
      exact hAsub _ h1
    · change ρA u ∈ GA.adj u at h1
      rwa [hGA_ne h] at h1
  have hσAG : G.IsMaxStrategy σA := fun u hu => by
    have hne : u ≠ u₀ := fun h => by
      rw [h, hmin₀] at hu
      cases hu
    have h1 := hsadA.isMax u hu
    rwa [hGA_ne hne] at h1
  have hσBG : G.IsMaxStrategy σB := fun u hu => by
    have hne : u ≠ u₀ := fun h => by
      rw [h, hmin₀] at hu
      cases hu
    have h2 := hsadB.isMax u hu
    rwa [hGB_ne hne] at h2
  -- Show no edge `b ∈ B` strictly improves MIN's discounted value at `u₀`.
  have hB_ge : ∀ b ∈ B, G.discVal σA ρA lam u₀ ≤ lam * G.discVal σA ρA lam b := by
    intro b hb
    by_contra hlt
    push Not at hlt
    let ρ' := Function.update ρA u₀ b
    have hρ' : GB.IsMinStrategy ρ' := fun (x : Fin G.n) hx => by
      change ρ' x ∈ GB.adj x
      by_cases hxu : x = u₀
      · rw [hxu, hGB_self]
        change Function.update ρA u₀ b u₀ ∈ B
        rw [Function.update_self]
        exact hb
      · rw [hGB_ne hxu]
        change Function.update ρA u₀ b x ∈ G.adj x
        rw [Function.update_of_ne hxu]
        exact hρAG x hx
    have hsup : ∀ x, G.discVal σB ρ' lam x ≤ G.discVal σA ρA lam x :=
      G.discVal_le_of_super hlam0 hlam1 fun x => by
        have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
        by_cases hxu : x = u₀
        · rw [hxu] at hx ⊢
          have hupd : ρ' u₀ = b := Function.update_self u₀ b ρA
          simp only [hmin₀, hupd] at hx ⊢
          linarith
        · have hupd : ρ' x = ρA x := Function.update_of_ne hxu b ρA
          cases htx : G.vtype x with
          | sink0 | sink1 | avg =>
            simp only [htx] at hx
            exact hx.ge
          | min =>
            simp only [htx] at hx
            rw [hupd]
            exact hx.ge
          | max =>
            have hmemA : σB x ∈ GA.adj x := by
              rw [hGA_ne hxu]
              exact hσBG x htx
            exact discVal_bellman_max_of_saddle hlam0 hlam1 hsadA htx hmemA
    have hstep := G.discVal_evalStep σB ρ' hlam0 hlam1 u₀
    have hupd : ρ' u₀ = b := Function.update_self u₀ b ρA
    simp only [hmin₀, hupd] at hstep
    have hminB : G.discVal σB ρB lam u₀ ≤ G.discVal σB ρ' lam u₀ := hsadB.le_min ρ' hρ' u₀
    linarith [mul_le_mul_of_nonneg_left (hsup b) hlam0, hminB]
  refine ⟨σA, ρA, { isMax := hσAG, isMin := hρAG, le_min := ?_, max_le := ?_ }⟩
  · intro ρ' hρ'
    exact G.le_discVal_of_sub hlam0 hlam1 fun x => by
      have hx := G.discVal_evalStep σA ρA hlam0 hlam1 x
      cases htx : G.vtype x with
      | sink0 | sink1 | max | avg =>
        simp only [htx] at hx
        exact hx.le
      | min =>
        by_cases hxu : x = u₀
        · rw [hxu] at htx ⊢
          rcases hcov (ρ' u₀) (hρ' u₀ htx) with hA' | hB'
          · have hmemA : ρ' u₀ ∈ GA.adj u₀ := by
              rw [hGA_self]
              exact hA'
            exact discVal_bellman_min_of_saddle hlam0 hlam1 hsadA htx hmemA
          · exact hB_ge (ρ' u₀) hB'
        · have hmemA : ρ' x ∈ GA.adj x := by
            rw [hGA_ne hxu]
            exact hρ' x htx
          exact discVal_bellman_min_of_saddle hlam0 hlam1 hsadA htx hmemA
  · intro σ' hσ' u
    exact hsadA.max_le σ' (fun (x : Fin G.n) hx => by
      have hne : x ≠ u₀ := fun h => by
        rw [h] at hx
        change G.vtype u₀ = .max at hx
        rw [hmin₀] at hx
        cases hx
      change σ' x ∈ GA.adj x
      rw [hGA_ne hne]
      exact hσ' x hx) u

private theorem discVal_eq_of_outdeg_one {G : SimpleStochasticGame} {lam : ℚ}
    (hctrl : ∀ u : Fin G.n, G.vtype u = .max ∨ G.vtype u = .min → (G.adj u).length < 2)
    {σ' ρ' : Fin G.n → Fin G.n} (hσ' : G.IsMaxStrategy σ') (hρ' : G.IsMinStrategy ρ') :
    G.discVal σ' ρ' lam =
      G.discVal (fun u => (G.adj u).head (G.adj_ne_nil u))
        (fun u => (G.adj u).head (G.adj_ne_nil u)) lam := by
  let σ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
  let ρ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
  have huniq : ∀ u, (G.vtype u = .max ∨ G.vtype u = .min) → ∀ w ∈ G.adj u, w = σ u := by
    intro u htu w hw
    have hlen := hctrl u htu
    obtain ⟨a, as, hadj⟩ := List.exists_cons_of_ne_nil (G.adj_ne_nil u)
    cases as with
    | nil =>
      simp only [hadj, List.mem_singleton] at hw
      simp only [σ, hadj, List.head_cons]
      exact hw
    | cons b bs => simp [hadj] at hlen
  have hr : G.chainReach1 σ' ρ' = G.chainReach1 σ ρ := by
    have hstep : G.chainReachStep σ' ρ' = G.chainReachStep σ ρ := by
      funext S
      ext u
      rw [mem_chainReachStep_iff, mem_chainReachStep_iff]
      cases ht : G.vtype u with
      | sink0 | sink1 | avg => rfl
      | max =>
        have h1 : σ' u = σ u := huniq u (Or.inl ht) (σ' u) (hσ' u ht)
        rw [h1]
      | min =>
        have h1 : ρ' u = ρ u := huniq u (Or.inr ht) (ρ' u) (hρ' u ht)
        rw [h1]
    simp [chainReach1, hstep]
  have hmat : G.chainMatrix σ' ρ' = G.chainMatrix σ ρ := by
    ext u v
    simp only [chainMatrix, Matrix.of_apply, hr]
    by_cases hcond : u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
        v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      cases ht : G.vtype u with
      | sink0 | sink1 | avg => rfl
      | max =>
        have h1 : σ' u = σ u := huniq u (Or.inl ht) (σ' u) (hσ' u ht)
        rw [h1]
      | min =>
        have h1 : ρ' u = ρ u := huniq u (Or.inr ht) (ρ' u) (hρ' u ht)
        rw [h1]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  have hrhs : G.chainRhs σ' ρ' = G.chainRhs σ ρ := by
    funext u
    simp only [chainRhs, hr]
    by_cases ht1 : G.vtype u = .sink1
    · rw [ite_eq_left ht1, ite_eq_left ht1]
    · rw [ite_eq_right ht1, ite_eq_right ht1]
      by_cases hR : u ∈ G.chainReach1 σ ρ
      · rw [ite_eq_left hR, ite_eq_left hR]
        cases ht : G.vtype u with
        | sink0 | sink1 | avg => rfl
        | max =>
          have h1 : σ' u = σ u := huniq u (Or.inl ht) (σ' u) (hσ' u ht)
          rw [h1]
        | min =>
          have h1 : ρ' u = ρ u := huniq u (Or.inr ht) (ρ' u) (hρ' u ht)
          rw [h1]
      · rw [ite_eq_right hR, ite_eq_right hR]
  have hdiscRhs : G.discRhs σ' ρ' lam = G.discRhs σ ρ lam :=
    funext fun u => by simp only [discRhs, hrhs]
  rw [discVal, discVal, discMMatrix, discMMatrix, hmat, hdiscRhs]

/-- **Positional determinacy for every discounted `λ`-SSG (`0 ≤ λ < 1`)**, proved by induction on
`excessEdges G`. -/
private theorem exists_disc_saddle (G : SimpleStochasticGame) {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ σ ρ, G.IsDiscSaddlePair lam σ ρ := by
  suffices ∀ k (G : SimpleStochasticGame), G.excessEdges = k → ∃ σ ρ, G.IsDiscSaddlePair lam σ ρ by
    exact this G.excessEdges G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk
    by_cases hctrl : ∃ u₀ : Fin G.n,
        (G.vtype u₀ = .max ∨ G.vtype u₀ = .min) ∧ 2 ≤ (G.adj u₀).length
    · obtain ⟨u₀, htype₀, hlen₀⟩ := hctrl
      have hnotavg : G.vtype u₀ ≠ .avg := by rcases htype₀ with h | h <;> simp [h]
      cases hadj : G.adj u₀ with
      | nil => simp [hadj] at hlen₀
      | cons w ws =>
        have hws_ne : ws ≠ [] := by
          intro h
          simp [hadj, h] at hlen₀
        let G₁ := G.replaceAdj u₀ [w] (List.cons_ne_nil _ _) hnotavg
        let G₂ := G.replaceAdj u₀ ws hws_ne hnotavg
        have hlen₁ : ([w] : List (Fin G.n)).length < (G.adj u₀).length := by
          rw [hadj]
          simp [List.length_pos_of_ne_nil hws_ne]
        have hlen₂ : ws.length < (G.adj u₀).length := by
          rw [hadj]
          simp
        have hex₁ : G₁.excessEdges < k :=
          hk ▸ G.replaceAdj_excessEdges_lt u₀ [w] _ hnotavg htype₀ hlen₁
        have hex₂ : G₂.excessEdges < k :=
          hk ▸ G.replaceAdj_excessEdges_lt u₀ ws _ hnotavg htype₀ hlen₂
        obtain ⟨σ₁, ρ₁, hsad₁⟩ := ih G₁.excessEdges hex₁ G₁ rfl
        obtain ⟨σ₂, ρ₂, hsad₂⟩ := ih G₂.excessEdges hex₂ G₂ rfl
        have hsub1 : ∀ x ∈ [w], x ∈ G.adj u₀ := fun x hx => by
          rw [List.mem_singleton] at hx
          rw [hx, hadj]
          exact List.mem_cons_self
        have hsub2 : ∀ x ∈ ws, x ∈ G.adj u₀ := fun x hx => by
          rw [hadj]
          exact List.mem_cons_of_mem w hx
        have hcov12 : ∀ x ∈ G.adj u₀, x ∈ [w] ∨ x ∈ ws := fun x hx => by
          rw [hadj, List.mem_cons] at hx
          simp [hx]
        have hcov21 : ∀ x ∈ G.adj u₀, x ∈ ws ∨ x ∈ [w] := fun x hx => (hcov12 x hx).symm
        rcases htype₀ with hmax₀ | hmin₀
        · by_cases hcmp : G.discVal σ₂ ρ₂ lam u₀ ≤ G.discVal σ₁ ρ₁ lam u₀
          · exact exists_disc_saddle_of_split_max hlam0 hlam1 hmax₀ hnotavg
              (List.cons_ne_nil _ _) hws_ne hsub1 hcov12 hsad₁ hsad₂ hcmp
          · exact exists_disc_saddle_of_split_max hlam0 hlam1 hmax₀ hnotavg
              hws_ne (List.cons_ne_nil _ _) hsub2 hcov21 hsad₂ hsad₁ (le_of_not_ge hcmp)
        · by_cases hcmp : G.discVal σ₁ ρ₁ lam u₀ ≤ G.discVal σ₂ ρ₂ lam u₀
          · exact exists_disc_saddle_of_split_min hlam0 hlam1 hmin₀ hnotavg
              (List.cons_ne_nil _ _) hws_ne hsub1 hcov12 hsad₁ hsad₂ hcmp
          · exact exists_disc_saddle_of_split_min hlam0 hlam1 hmin₀ hnotavg
              hws_ne (List.cons_ne_nil _ _) hsub2 hcov21 hsad₂ hsad₁ (le_of_not_ge hcmp)
    · push Not at hctrl
      let σ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
      let ρ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
      have hσ : G.IsMaxStrategy σ := fun u _ => List.head_mem (G.adj_ne_nil u)
      have hρ : G.IsMinStrategy ρ := fun u _ => List.head_mem (G.adj_ne_nil u)
      refine ⟨σ, ρ, { isMax := hσ, isMin := hρ, le_min := ?_, max_le := ?_ }⟩
      · intro ρ' hρ' u
        rw [discVal_eq_of_outdeg_one hctrl hσ hρ']
      · intro σ' hσ' u
        rw [discVal_eq_of_outdeg_one hctrl hσ' hρ]

end DiscountedSSG

/-- **Positional determinacy of general (possibly non-stopping) Simple Stochastic Games**:
every finite SSG admits a positional saddle-point value `v : Fin G.n → ℚ`. -/
theorem exists_gameValue (G : SimpleStochasticGame) :
    ∃ v : Fin G.n → ℚ, G.IsGameValue v := by
  classical
  -- Phase 1: for each `k : ℕ`, choose a discounted saddle pair at `lam k = 1 - 1 / (k + 2)`.
  let lam : ℕ → ℚ := fun k => 1 - 1 / ((k : ℚ) + 2)
  have hlam : ∀ k : ℕ, 0 ≤ lam k ∧ lam k < 1 := fun k => by
    have hpos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    have hge2 : (2 : ℚ) ≤ (k : ℚ) + 2 := by linarith [Nat.cast_nonneg (α := ℚ) k]
    have hdiv_le : 1 / ((k : ℚ) + 2) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    have hdiv_pos : (0 : ℚ) < 1 / ((k : ℚ) + 2) := div_pos zero_lt_one hpos
    dsimp only [lam]
    exact ⟨by linarith, by linarith⟩
  let stratPair : ℕ → (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n) := fun k =>
    let h := G.exists_disc_saddle (hlam k).1 (hlam k).2
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  -- Phase 2: by Pigeonhole on finite strategy pairs, one pair `(σ, ρ)` occurs infinitely often.
  have hinf : ∃ p : (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n),
      ∀ N : ℕ, ∃ k ≥ N, stratPair k = p := by
    by_contra hnot
    push Not at hnot
    let bound : (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n) → ℕ :=
      fun p => Classical.choose (hnot p)
    let M : ℕ := Finset.univ.sup bound
    have hlt := Classical.choose_spec (hnot (stratPair M)) M
      (Finset.le_sup (f := bound) (Finset.mem_univ (stratPair M)))
    exact hlt rfl
  obtain ⟨⟨σ, ρ⟩, hfreq⟩ := hinf
  have hspec : ∀ k, stratPair k = (σ, ρ) → G.IsDiscSaddlePair (lam k) σ ρ := by
    intro k hk
    have h := G.exists_disc_saddle (hlam k).1 (hlam k).2
    have h1 := Classical.choose_spec (Classical.choose_spec h)
    have hσeq : Classical.choose h = σ := congrArg Prod.fst hk
    have hρeq : Classical.choose (Classical.choose_spec h) = ρ := congrArg Prod.snd hk
    exact hρeq ▸ hσeq ▸ h1
  obtain ⟨k₀, _, hk₀⟩ := hfreq 0
  have h0 := hspec k₀ hk₀
  -- Phase 3: pass to the algebraic `λ → 1⁻` limit along the subsequence where `(σ, ρ)` recurs.
  have hlim : ∀ (σ₁ ρ₁ σ₂ ρ₂ : Fin G.n → Fin G.n) (u : Fin G.n),
      (∀ k, stratPair k = (σ, ρ) →
        G.discVal σ₁ ρ₁ (lam k) u ≤ G.discVal σ₂ ρ₂ (lam k) u) →
      G.chainVal σ₁ ρ₁ u ≤ G.chainVal σ₂ ρ₂ u := by
    intro σ₁ ρ₁ σ₂ ρ₂ u hdisc
    obtain ⟨C₁, hC₁0, hC₁b⟩ := G.chainVal_sub_discVal_bound σ₁ ρ₁
    obtain ⟨_, _, hC₂b⟩ := G.chainVal_sub_discVal_bound σ₂ ρ₂
    by_contra hlt
    push Not at hlt
    set δ : ℚ := G.chainVal σ₁ ρ₁ u - G.chainVal σ₂ ρ₂ u
    have hδ : 0 < δ := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (C₁ / δ)
    obtain ⟨k, hkN, hk⟩ := hfreq N
    have hopt := hdisc k hk
    have hb1 := (hC₁b (lam k) (hlam k).1 (hlam k).2 u).2
    have hb2 := (hC₂b (lam k) (hlam k).1 (hlam k).2 u).1
    have h1ml : 1 - lam k = 1 / ((k : ℚ) + 2) := by
      dsimp only [lam]
      ring
    have hpos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    have hle : δ ≤ C₁ / ((k : ℚ) + 2) := by
      rw [← mul_one_div, ← h1ml]
      linarith
    have hk_ge : (N : ℚ) ≤ (k : ℚ) := by exact_mod_cast hkN
    have hC_lt : C₁ / ((k : ℚ) + 2) < δ := by
      rw [div_lt_iff₀ hpos]
      have h1 : C₁ < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    linarith
  exact ⟨G.chainVal σ ρ, σ, ρ,
    { isMax := h0.isMax
      isMin := h0.isMin
      le_min := fun ρ' hρ' u => hlim σ ρ σ ρ' u fun k hk => (hspec k hk).le_min ρ' hρ' u
      max_le := fun σ' hσ' u => hlim σ' ρ σ ρ u fun k hk => (hspec k hk).max_le σ' hσ' u }⟩

/-! ## Bellman optimality of `IsGameValue` -/

/-- Every coordinate of a game value lies in `[0, 1]`. -/
theorem isGameValue_mem_Icc {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hv : G.IsGameValue v) (u : Fin G.n) : 0 ≤ v u ∧ v u ≤ 1 := by
  obtain ⟨σ, ρ, hsad⟩ := hv
  have heq : v u = G.chainVal σ ρ u :=
    le_antisymm (hsad.le_min ρ hsad.isMin u) (hsad.max_le σ hsad.isMax u)
  rw [heq]
  exact G.chainVal_mem_Icc σ ρ u

/-- If `a` is not pointwise `≤ b` on `Fin n`, the positive maximum gap `M = max (a - b)` is
attained on a nonempty argmax set. -/
theorem exists_argmax_diff_pos {n : ℕ} {a b : Fin n → ℚ} (hnot : ¬∀ x, a x ≤ b x) :
    ∃ M : ℚ, 0 < M ∧
      (Finset.univ.filter fun x => a x - b x = M).Nonempty ∧
      ∀ x, a x - b x ≤ M := by
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let M : ℚ := Finset.univ.sup' hne fun x => a x - b x
  refine ⟨M, lt_of_lt_of_le (by linarith)
      (Finset.le_sup' (fun x => a x - b x) (Finset.mem_univ x₀)), ?_,
    fun x => Finset.le_sup' (fun t => a t - b t) (Finset.mem_univ x)⟩
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_sup' hne fun x => a x - b x
  exact ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁.symm⟩⟩

/-- Comparison principle for `chainVal`: if `b ≥ 0`, `b = 1` on `sink1`, and `b` is superharmonic
under `(σ, ρ)` on every positive argmax layer of `chainVal - b`, then `chainVal G σ ρ ≤ b`. -/
theorem chainVal_le_of_argmax_step_le {G : SimpleStochasticGame}
    {σ ρ : Fin G.n → Fin G.n} {b : Fin G.n → ℚ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, G.vtype x = .sink1 → b x = 1)
    (hstep : ∀ (M : ℚ), 0 < M → (∀ t, G.chainVal σ ρ t - b t ≤ M) →
      ∀ x, G.chainVal σ ρ x - b x = M → G.evalStep σ ρ b x ≤ b x) :
    ∀ x, G.chainVal σ ρ x ≤ b x := by
  by_contra hnot
  obtain ⟨M, hMpos, hSne, hleM⟩ := exists_argmax_diff_pos hnot
  let S : Finset (Fin G.n) := Finset.univ.filter fun x => G.chainVal σ ρ x - b x = M
  have hns : ∀ x ∈ S, G.vtype x ≠ .sink1 := fun x hx ht1 => by
    have hdiff : G.chainVal σ ρ x - b x = M := (Finset.mem_filter.mp hx).2
    rw [G.chainVal_sink1 σ ρ ht1, hb1 x ht1] at hdiff
    linarith
  have hclosed : ∀ x ∈ S, match G.vtype x with
      | .sink0 | .sink1 => True
      | .max => σ x ∈ S
      | .min => ρ x ∈ S
      | .avg => G.avgLeft x ∈ S ∧ G.avgRight x ∈ S := fun x hx => by
    have hdiff : G.chainVal σ ρ x - b x = M := (Finset.mem_filter.mp hx).2
    have hax := G.chainVal_evalStep σ ρ x
    have hbx := hstep M hMpos hleM x hdiff
    cases htx : G.vtype x with
    | sink0 | sink1 => trivial
    | max =>
      simp only [evalStep, htx] at hax hbx
      have hσ_le := hleM (σ x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    | min =>
      simp only [evalStep, htx] at hax hbx
      have hρ_le := hleM (ρ x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    | avg =>
      simp only [evalStep, htx] at hax hbx
      have hl := hleM (G.avgLeft x)
      have hr := hleM (G.avgRight x)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  obtain ⟨x₁, hx₁⟩ := hSne
  have hnotR := G.chainVal_eq_zero_of_closed_avoid_sink1 hns hclosed x₁ hx₁
  have ha0 : G.chainVal σ ρ x₁ = 0 := G.chainVal_eq_zero_of_notMem σ ρ hnotR
  have hdiff : G.chainVal σ ρ x₁ - b x₁ = M := (Finset.mem_filter.mp hx₁).2
  linarith [hb0 x₁]

/-- Every positional saddle-point game value is a fixed point of the Bellman operator
`bellmanOp`. -/
theorem isGameValue_bellmanOp {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hv : G.IsGameValue v) : G.bellmanOp v = v := by
  obtain ⟨σ, ρ, hsad⟩ := hv
  have hveq : v = G.chainVal σ ρ :=
    funext fun u => le_antisymm (hsad.le_min ρ hsad.isMin u) (hsad.max_le σ hsad.isMax u)
  -- Phase 1: at `max` vertices, `v w ≤ v u` for every neighbor `w`.
  have hmax_le : ∀ u, G.vtype u = .max → ∀ w ∈ G.adj u, v w ≤ v u := by
    intro u htu w hw
    by_contra hlt
    push Not at hlt
    let σ' := Function.update σ u w
    have hσ' : G.IsMaxStrategy σ' := fun x htx => by
      by_cases hx : x = u
      · subst hx
        simpa [σ'] using hw
      · simpa [σ', hx] using hsad.isMax x htx
    let z := G.chainVal σ' ρ
    have hzu : z u = z w := by
      have hev := G.chainVal_evalStep σ' ρ u
      simpa [evalStep, htu, σ'] using hev
    have hvz : ∀ x, v x ≤ z x := by
      rw [hveq]
      refine G.chainVal_le_of_argmax_step_le (fun x => (G.chainVal_mem_Icc σ' ρ x).1)
        (fun x ht1 => G.chainVal_sink1 σ' ρ ht1) fun M _ hleM x hdiff => ?_
      have hne_u : x ≠ u := fun heq => by
        subst heq
        rw [← hveq] at hdiff
        have hle_w := hleM w
        rw [← hveq] at hle_w
        linarith
      have hzx := G.chainVal_evalStep σ' ρ x
      cases htx : G.vtype x <;>
        simp only [evalStep, htx, σ', Function.update_of_ne hne_u] at hzx ⊢ <;> linarith
    linarith [hsad.max_le σ' hσ' u, hvz w]
  -- Phase 2: dually, at `min` vertices, `v u ≤ v w` for every neighbor `w`.
  have hmin_ge : ∀ u, G.vtype u = .min → ∀ w ∈ G.adj u, v u ≤ v w := by
    intro u htu w hw
    by_contra hlt
    push Not at hlt
    let ρ' := Function.update ρ u w
    have hρ' : G.IsMinStrategy ρ' := fun x htx => by
      by_cases hx : x = u
      · subst hx
        simpa [ρ'] using hw
      · simpa [ρ', hx] using hsad.isMin x htx
    let z := G.chainVal σ ρ'
    have hzu : z u = z w := by
      have hev := G.chainVal_evalStep σ ρ' u
      simpa [evalStep, htu, ρ'] using hev
    have hzv : ∀ x, z x ≤ v x := G.chainVal_le_of_argmax_step_le
      (fun x => (G.isGameValue_mem_Icc ⟨σ, ρ, hsad⟩ x).1)
      (fun x ht1 => by
        rw [hveq]
        exact G.chainVal_sink1 σ ρ ht1)
      fun M _ hleM x hdiff => by
        have hne_u : x ≠ u := fun heq => by
          subst heq
          have hle_w := hleM w
          linarith
        have hvx := G.chainVal_evalStep σ ρ x
        rw [← hveq] at hvx
        cases htx : G.vtype x <;>
          simp only [evalStep, htx, ρ', Function.update_of_ne hne_u] at hvx ⊢ <;> linarith
    linarith [hsad.le_min ρ' hρ' u, hzv w]
  -- Phase 3: verify the Bellman equation vertex by vertex.
  funext u
  have hev := G.chainVal_evalStep σ ρ u
  rw [← hveq] at hev
  cases ht : G.vtype u with
  | sink0 =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    exact hev.symm
  | sink1 =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    exact hev.symm
  | max =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun w hw => hmax_le u ht w (List.mem_toFinset.mp hw)
    · rw [hev]
      exact Finset.le_sup' v (List.mem_toFinset.mpr (hsad.isMax u ht))
  | min =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    refine le_antisymm ?_ ?_
    · rw [hev]
      exact Finset.inf'_le v (List.mem_toFinset.mpr (hsad.isMin u ht))
    · exact Finset.le_inf' _ _ fun w hw => hmin_ge u ht w (List.mem_toFinset.mp hw)
  | avg =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    exact hev.symm

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
