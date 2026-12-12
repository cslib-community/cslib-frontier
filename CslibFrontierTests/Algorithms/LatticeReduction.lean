/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.LatticeReduction.Babai
import CslibFrontier.Algorithms.LatticeReduction.LLL
import CslibFrontier.Algorithms.LatticeReduction.Potential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for LLL-reduced bases, the LLL algorithm, and Babai's nearest-plane algorithm

* Two-dimensional witnesses in `EuclideanSpace ℝ (Fin 2)` for `IsReduced`, size reduction,
  exchange steps, and the LLL potential;
* `lll` and `lllWith δ` compiled evaluation (`#guard`), linear-independence positive/negative
  witnesses, and `not_isReduced_D` at `δ = 99/100`;
* `nearestPlane` and `babai` compiled evaluation (`#guard`), empty-basis boundary, and positive /
  negative `IsNearestPlane` and approximation-bound witnesses.
-/

namespace CslibFrontierTests.Algorithms.LatticeReduction

open InnerProductSpace Cslib.Algorithms.LatticeReduction

local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Dimension two -/

/-- In dimension two the potential is `‖b₀‖²`. -/
theorem potential_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin 2 → E) : potential b = ‖b 0‖ ^ 2 := by
  have h0 : gramPrefixDet b 0 = 1 := by simp [gramPrefixDet]
  have h1 := gramPrefixDet_succ b 0
  simp only [Fin.val_zero, zero_add] at h1
  rw [potential, Finset.prod_range_succ, Finset.prod_range_one, h0, one_mul, h1, h0, one_mul,
    ← bot_eq_zero, gramSchmidt_bot]

/-- In dimension two, the exchange condition at `(0, 1)` says `δ ‖b₀‖² ≤ ‖b₁‖²`. -/
theorem exchangeCondAt_two_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ : ℝ) (b : Fin 2 → E) : ExchangeCondAt δ b 0 1 ↔ δ * ‖b 0‖ ^ 2 ≤ ‖b 1‖ ^ 2 := by
  have h0 : gramSchmidt ℝ b 0 = b 0 := by rw [← bot_eq_zero, gramSchmidt_bot]
  have hsum := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b 1
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [hIio, Finset.sum_singleton] at hsum
  rw [ExchangeCondAt, ← hsum, h0]

/-- Swapping a pair turns the first Gram–Schmidt vector into the old second vector. -/
example (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    gramSchmidt ℝ (b ∘ Equiv.swap 0 1) 0 = b 1 := by
  rw [← bot_eq_zero, gramSchmidt_bot]
  simp

/-! ### A reduced basis -/

/-- The standard basis of `ℤ²` is `3/4`-reduced. -/
theorem isReduced_std : IsReduced (3 / 4) ![e₀, e₁] := by
  have horth : Pairwise fun i j => inner ℝ (![e₀, e₁] i) (![e₀, e₁] j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [EuclideanSpace.inner_single_left]
  have hgs : gramSchmidt ℝ ![e₀, e₁] = ![e₀, e₁] := gramSchmidt_of_orthogonal ℝ horth
  refine ⟨?_, ?_⟩
  · intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [gramSchmidtCoeff, EuclideanSpace.inner_single_left]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ExchangeCondAt, gramSchmidtCoeff,
      EuclideanSpace.inner_single_left, PiLp.norm_single]
    norm_num

/-- The SVP bound applies to the standard basis. -/
example {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Submodule.span ℤ (Set.range ![e₀, e₁]))
    (hx0 : x ≠ 0) : ‖e₀‖ ≤ Real.sqrt 2 ^ 1 * ‖x‖ :=
  isReduced_std.norm_le_sqrt_two_pow_mul hx hx0

/-! ### A reduced basis with a nonzero size coefficient -/

/-- The basis `(e₀, ½ e₀ + e₁)`. -/
noncomputable abbrev bHalf : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, (1 / 2 : ℝ) • e₀ + e₁]

/-- `μ₁₀ = 1/2` for `(e₀, ½ e₀ + e₁)`. -/
theorem gramSchmidtCoeff_bHalf : gramSchmidtCoeff ℝ bHalf 1 0 = 1 / 2 := by
  have h0 : gramSchmidt ℝ bHalf 0 = e₀ := gramSchmidt_bot ℝ bHalf
  rw [gramSchmidtCoeff, h0]
  simp [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left, PiLp.norm_single]

theorem norm_sq_bHalf_one : ‖bHalf 1‖ ^ 2 = 5 / 4 := by
  simp only [bHalf, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [@norm_add_sq_real, norm_smul, PiLp.norm_single, PiLp.norm_single, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  norm_num

theorem norm_bHalf_zero : ‖bHalf 0‖ = 1 := by
  simp only [bHalf, Matrix.cons_val_zero, PiLp.norm_single, norm_one]

/-- `(e₀, ½ e₀ + e₁)` is `3/4`-reduced with the extreme size coefficient `μ₁₀ = 1/2`. -/
theorem isReduced_bHalf : IsReduced (3 / 4) bHalf := by
  refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
  · have hlt := Fin.lt_def.1 hji
    obtain rfl : i = 1 := Fin.ext (by have := i.isLt; simp only [Fin.val_one]; omega)
    obtain rfl : j = 0 := Fin.ext <| by
      simp only [Fin.val_one] at hlt; simp only [Fin.val_zero]; omega
    rw [gramSchmidtCoeff_bHalf]
    norm_num
  · obtain rfl : j = 1 := Fin.ext (by have := j.isLt; simp only [Fin.val_one]; omega)
    obtain rfl : i = 0 := Fin.ext <| by
      simp only [Fin.val_one] at hij; simp only [Fin.val_zero]; omega
    rw [exchangeCondAt_two_iff, norm_sq_bHalf_one, norm_bHalf_zero]
    norm_num

/-! ### A basis that is not size reduced -/

/-- `(e₀, e₀ + e₁)` has `μ₁₀ = 1`, so it is not size reduced. -/
example : ¬ IsSizeReduced ![e₀, e₀ + e₁] := by
  intro h
  have h10 := h 1 0 (by decide)
  have h0 : gramSchmidt ℝ ![e₀, e₀ + e₁] 0 = e₀ := gramSchmidt_bot ℝ ![e₀, e₀ + e₁]
  rw [gramSchmidtCoeff, h0] at h10
  simp [inner_add_right, EuclideanSpace.inner_single_left, PiLp.norm_single] at h10
  norm_num at h10

/-! ### An exchange step -/

/-- The basis `(2 e₀, e₀ + e₁)`. -/
noncomputable abbrev bSwap : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![(2 : ℝ) • e₀, e₀ + e₁]

theorem norm_sq_bSwap_zero : ‖bSwap 0‖ ^ 2 = 4 := by
  simp only [bSwap, Matrix.cons_val_zero, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs]
  norm_num

theorem norm_sq_bSwap_one : ‖bSwap 1‖ ^ 2 = 2 := by
  simp only [bSwap, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [@norm_add_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_left]
  norm_num

/-- `(2 e₀, e₀ + e₁)` violates the exchange condition at `(0, 1)`: `3/4 · 4 > 2`. -/
theorem not_exchangeCondAt_bSwap : ¬ ExchangeCondAt (3 / 4) bSwap 0 1 := by
  rw [exchangeCondAt_two_iff, norm_sq_bSwap_zero, norm_sq_bSwap_one]
  norm_num

/-- Swapping `(2 e₀, e₀ + e₁)` is an exchange step. -/
theorem isSwapStep_bSwap : IsSwapStep (3 / 4) bSwap (bSwap ∘ Equiv.swap 0 1) :=
  ⟨0, 1, rfl, not_exchangeCondAt_bSwap, rfl⟩

theorem potential_bSwap : potential bSwap = 4 := by
  rw [potential_two, norm_sq_bSwap_zero]

theorem potential_bSwap_swap : potential (bSwap ∘ Equiv.swap 0 1) = 2 := by
  rw [potential_two, Function.comp_apply, Equiv.swap_apply_left, norm_sq_bSwap_one]

/-- The exchange step strictly decreases the potential: `2 < (3/4) · 4`. -/
example : potential (bSwap ∘ Equiv.swap 0 1) < 3 / 4 * potential bSwap := by
  rw [potential_bSwap, potential_bSwap_swap]
  norm_num

namespace LLL

set_option linter.hashCommand false

/-- The integer basis `(1, 0), (7, 1)` of `ℤ²`. -/
def B₀ : Vector (Vector ℤ 2) 2 := #v[#v[1, 0], #v[7, 1]]

#guard lll B₀ == #v[#v[1, 0], #v[0, 1]]
#guard lll #v[#v[(2 : ℤ), 0], #v[1, 1]] == #v[#v[-1, 1], #v[1, 1]]
#guard lll #v[#v[(1 : ℤ), 1, 1], #v[-1, 0, 2], #v[3, 5, 6]] ==
  #v[#v[0, 1, 0], #v[1, 0, 1], #v[-2, 0, 1]]
#guard lll #v[#v[(1 : ℤ), 0, 0, 1345], #v[0, 1, 0, 35], #v[0, 0, 1, 154]] ==
  #v[#v[0, 9, -2, 7], #v[1, 1, -9, -6], #v[1, -3, -8, 8]]
#guard gramSchmidtRows #v[#v[(1 : ℤ), 1, 1], #v[-1, 0, 2], #v[3, 5, 6]] ==
  #v[#v[1, 1, 1], #v[-4 / 3, -1 / 3, 5 / 3], #v[-3 / 7, 9 / 14, -3 / 14]]

/-- A basis that is `3/4`-reduced but not `99/100`-reduced. -/
def D : Vector (Vector ℤ 2) 2 := #v[#v[10, 0], #v[0, 9]]

#guard swapFactor (1 / 2) == 1
#guard swapFactor (99 / 100) == 99
#guard lll D == D
#guard lllWith (3 / 4) D == D
#guard lllWith (99 / 100) D == #v[#v[0, 9], #v[10, 0]]
#guard lllWith (99 / 100) #v[#v[(1 : ℤ), 0, 0, 1345], #v[0, 1, 0, 35], #v[0, 0, 1, 154]] ==
  #v[#v[1, 1, -9, -6], #v[0, 9, -2, 7], #v[1, -3, -8, 8]]

theorem linearIndependent_B₀ : LinearIndependent ℝ (realRows B₀) := by
  rw [linearIndependent_realRows_iff, Matrix.det_fin_two]
  simp [B₀, dotProduct, Fin.sum_univ_two]

theorem linearIndependent_D : LinearIndependent ℝ (realRows D) := by
  rw [linearIndependent_realRows_iff, Matrix.det_fin_two]
  simp [D, dotProduct, Fin.sum_univ_two]

/-- `D` is not `99/100`-reduced: the exchange condition fails at `(0, 1)`, since
`(99/100) · 100 > 81`. -/
theorem not_isReduced_D : ¬ IsReduced ((99 / 100 : ℚ) : ℝ) (realRows D) := fun h => by
  have h1 := ((isGramSchmidtRows_gramSchmidtRows D).exchangeCondQ_iff (99 / 100)
    (i := 0) (j := 1) (by decide)).2 (h.exchange 0 1 rfl)
  revert h1
  decide +kernel

/-- Dependent rows fail the hypothesis of `isReduced_lll`. -/
example : ¬ LinearIndependent ℝ (realRows (#v[#v[1, 2], #v[2, 4]] : Vector (Vector ℤ 2) 2)) := by
  rw [linearIndependent_realRows_iff, Matrix.det_fin_two]
  simp [dotProduct, Fin.sum_univ_two]

end LLL

namespace Babai

set_option linter.hashCommand false

/-- The integer basis `(201, 37), (1648, 297)` of a lattice of determinant `-1279`. -/
def B₁ : Vector (Vector ℤ 2) 2 := #v[#v[201, 37], #v[1648, 297]]

/-- A knapsack-style basis of a rank-3 lattice in `ℤ⁴`. -/
def K : Vector (Vector ℤ 4) 3 := #v[#v[1, 0, 0, 1345], #v[0, 1, 0, 35], #v[0, 0, 1, 154]]

/-- The squared Euclidean distance between two integer vectors. -/
def sqDist {m : ℕ} (x y : Vector ℤ m) : ℤ := (List.ofFn fun l : Fin m => (x[l] - y[l]) ^ 2).sum

#guard nearestPlane #v[#v[(2 : ℤ), 0], #v[0, 2]] #v[3, 5] == #v[4, 6]
#guard babai B₁ #v[100, 100] == #v[83, 98]
#guard nearestPlane K #v[3, 7, 11, 100] == #v[-1, 7, 11, 594]
#guard sqDist (nearestPlane K #v[3, 7, 11, 100]) #v[3, 7, 11, 100] == 244052
#guard babai K #v[3, 7, 11, 100] == #v[-1, 6, 8, 97]
#guard sqDist (babai K #v[3, 7, 11, 100]) #v[3, 7, 11, 100] == 35
#guard (#v[-1, 6, 8, 97] : Vector ℤ 4) ==
  Vector.ofFn fun l => -K[0][l] + 6 * K[1][l] + 8 * K[2][l]
#guard babai K #v[1, 1, 1, 1534] == #v[1, 1, 1, 1534]
#guard babai (#v[] : Vector (Vector ℤ 3) 0) #v[10, -3, 7] == #v[0, 0, 0]

theorem linearIndependent_B₁ : LinearIndependent ℝ (realRows B₁) := by
  rw [linearIndependent_realRows_iff, Matrix.det_fin_two]
  simp [B₁, dotProduct, Fin.sum_univ_two]

theorem gramSchmidt_one : gramSchmidt ℝ ![(1 : ℝ)] 0 = 1 := by
  have h := gramSchmidt_bot ℝ ![(1 : ℝ)]
  rw [bot_eq_zero] at h
  rw [h]
  rfl

/-- The basis `(1)` of `ℤ ⊂ ℝ` is `δ`-reduced for every `δ`: with one vector, both conditions are
vacuous. -/
theorem isReduced_one (δ : ℝ) : IsReduced δ ![(1 : ℝ)] := by
  refine ⟨fun i j hji => (lt_irrefl j (Subsingleton.elim i j ▸ hji)).elim, fun i j hij => ?_⟩
  have := i.isLt
  have := j.isLt
  omega

/-- In `ℝ` with the basis `(1)`, the lattice point `0` is a nearest-plane output for the
target `2/5`. -/
theorem isNearestPlane_zero : IsNearestPlane ![(1 : ℝ)] (2 / 5) 0 := by
  refine ⟨zero_mem _, fun j => ?_⟩
  rw [Subsingleton.elim j 0, gramSchmidt_one]
  norm_num

/-- In `ℝ` with the basis `(1)`, the lattice point `5` is not a nearest-plane output for the
target `0`. -/
theorem not_isNearestPlane : ¬ IsNearestPlane ![(1 : ℝ)] 0 5 := by
  intro h
  have := h.abs_inner_le 0
  rw [gramSchmidt_one] at this
  norm_num at this

/-- The approximation bound fails for that point, although the basis `(1)` is `3/4`-reduced and
`5` and `0` are lattice points: `‖0 - 5‖² > 2¹ ‖0 - 0‖²`. So the nearest-plane hypothesis of
`IsNearestPlane.norm_sq_le_two_pow_mul` cannot be dropped. -/
example : IsReduced (3 / 4) ![(1 : ℝ)] ∧ (5 : ℝ) ∈ Submodule.span ℤ (Set.range ![(1 : ℝ)]) ∧
    ¬ ‖(0 : ℝ) - 5‖ ^ 2 ≤ 2 ^ 1 * ‖(0 : ℝ) - 0‖ ^ 2 := by
  refine ⟨isReduced_one _, ?_, by norm_num⟩
  have h : (5 : ℝ) = (5 : ℤ) • ![(1 : ℝ)] 0 := by norm_num
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

end Babai

end CslibFrontierTests.Algorithms.LatticeReduction
