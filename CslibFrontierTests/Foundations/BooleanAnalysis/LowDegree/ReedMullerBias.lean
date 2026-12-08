/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.ReedMullerBias

/-!
# Tests for Coset Bias Reduction and Exact Restricted Reed–Muller Dimension
-/

open Cslib.BitString Finset Module

namespace CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.ReedMullerBias

/-- Boundary values of `signBias`: constant `0` has bias `1`, constant `1` has bias `-1`, and a
single coordinate `x ↦ bitVal (ZMod 2) (x 0)` is unbiased (`signBias = 0`). -/
example :
    signBias (fun _ : Fin 2 → Bool => (0 : ZMod 2)) = 1 ∧
      signBias (fun _ : Fin 2 → Bool => (1 : ZMod 2)) = -1 ∧
      signBias (fun x : Fin 2 → Bool => bitVal (ZMod 2) (x 0)) = 0 := by
  have h0 : bitEquiv (0 : ZMod 2) = false := by decide
  have h1 : bitEquiv (1 : ZMod 2) = true := by decide
  refine ⟨by norm_num [signBias_eq_sum, h0, signVal],
    by norm_num [signBias_eq_sum, h1, signVal], ?_⟩
  rw [signBias_eq_sum, div_eq_zero_iff]
  left
  have huniv : (univ : Finset (Fin 2 → Bool)) = {![false, false], ![false, true],
      ![true, false], ![true, true]} := by decide
  rw [huniv]
  norm_num [bitVal, signVal, ite_eq_left (by decide : (1 : Bool) = true)]

/-- Non-vacuous bent-function witness for `card_lowDegree_one_add_bias_ge_le` and
`card_submodule_add_bias_ge_le`: on `Fin 2`, `h x = x 0 * x 1` has `|signBias (h + P)| = 1 / 2`
for every affine `P ∈ lowDegree (ZMod 2) (Fin 2) 1`, attaining equality (`1 ≤ 1`) in the Parseval
tail bound at `η = 1 / 2`. -/
example :
    let h : (Fin 2 → Bool) → ZMod 2 := fun x => bitVal (ZMod 2) (x 0) * bitVal (ZMod 2) (x 1)
    letI : Fintype (lowDegree (ZMod 2) (Fin 2) 1) := Fintype.ofFinite _
    |signBias h| = 1 / 2 ∧
      (#{P : lowDegree (ZMod 2) (Fin 2) 1 | (1 / 2 : ℝ) ≤ |signBias (h + P.val)|} : ℝ) /
          (Fintype.card (lowDegree (ZMod 2) (Fin 2) 1) : ℝ) ≤
        1 / ((1 / 2 : ℝ) ^ 2 * (2 ^ Fintype.card (Fin 2) : ℝ)) ∧
      (#{A : lowDegree (ZMod 2) (Fin 2) 1 | (1 / 2 : ℝ) ≤ |signBias (A.val + h)|} : ℝ) ≤
        (4 / (1 / 2 : ℝ) ^ 2) *
          #{D : lowDegree (ZMod 2) (Fin 2) 1 | (1 / 2 : ℝ) ^ 2 / 2 ≤ |signBias D.val|} := by
  intro h
  let _ : Fintype (lowDegree (ZMod 2) (Fin 2) 1) := Fintype.ofFinite _
  refine ⟨?_, card_lowDegree_one_add_bias_ge_le h (by norm_num),
    card_submodule_add_bias_ge_le (lowDegree (ZMod 2) (Fin 2) 1) h (by norm_num)⟩
  have huniv : (univ : Finset (Fin 2 → Bool)) = {![false, false], ![false, true],
      ![true, false], ![true, true]} := by decide
  have h0 : bitEquiv (0 : ZMod 2) = false := by decide
  have h1 : bitEquiv (1 : ZMod 2) = true := by decide
  rw [signBias_eq_sum, huniv]
  norm_num [h, bitVal, h0, h1, signVal]

/-- Non-dyadic values of `rmMinDim` on `s = 3`, `a = 1`, `N = 5 = 2^2 + 2^0`:
`rmMinDim 1 5 = (1 + 2) + 1 = 4`, achieved strictly at `N = 5` while `N = 4 = 2^2` drops to `3`
(an affine 2-plane in `{0, 1}^3`). -/
example :
    rmMinDim 1 4 = 3 ∧ rmMinDim 1 5 = 4 ∧
      (∃ S : Finset (Fin 3 → Bool),
        #S = 4 ∧ finrank (ZMod 2) (LinearMap.range (lowDegreeRestrict (ZMod 2) S 1)) = 3) ∧
      (∀ S : Finset (Fin 3 → Bool),
        #S = 5 → finrank (ZMod 2) (LinearMap.range (lowDegreeRestrict (ZMod 2) S 1)) = 4) := by
  have hsum : ∑ x ∈ range 2, Nat.choose 2 x = 3 := by decide
  have h4 : rmMinDim 1 4 = 3 := by
    simpa [rmMinDim_succ_succ, show Nat.log 2 4 = 2 by decide] using hsum
  have h5 : rmMinDim 1 5 = 4 := by
    simp [rmMinDim_succ_succ, show Nat.log 2 5 = 2 by decide, hsum]
  refine ⟨h4, h5, ?_, fun S hS => le_antisymm ?_ ?_⟩
  · simpa [h4] using
      exists_finset_finrank_lowDegreeRestrict_eq (ZMod 2) (ι := Fin 3) 1 (N := 4) (by norm_num)
  · refine (LinearMap.finrank_range_le _).trans ?_
    have : finrank (ZMod 2) (lowDegree (ZMod 2) (Fin 3) 1) = 4 := by
      rw [finrank_lowDegree]
      decide
    omega
  · simpa [hS, h5] using rmMinDim_le_finrank_lowDegreeRestrict (K := ZMod 2) 1 S

/-- Non-vacuous witness of `exists_linearIndependent_evalMonoVec` on an infinite coordinate type
`ι = ℕ`: a 4-point subset of `ℕ → Bool` yields `∑_{i ≤ 1} C(2, i) = 3` points with linearly
independent degree-`≤ 1` monomial evaluation vectors over `ℚ`. -/
example :
    ∃ S : Finset (ℕ → Bool), #S = 4 ∧
      ∃ xs : Fin (∑ i ∈ range 2, (2 : ℕ).choose i) → ℕ → Bool,
        (∀ j, xs j ∈ S) ∧ LinearIndependent ℚ (fun j => evalMonoVec ℚ 1 (xs j)) := by
  let p : Fin 4 → ℕ → Bool := ![fun _ => false, fun n => decide (n = 0),
    fun n => decide (n = 1), fun n => decide (n = 0 ∨ n = 1)]
  have hinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      have h0 := congrFun hij 0
      have h1 := congrFun hij 1
      simp [p] at h0 h1)
  let S : Finset (ℕ → Bool) := univ.map ⟨p, hinj⟩
  have hcard : #S = 4 := by
    rw [card_map, card_univ, Fintype.card_fin]
  exact ⟨S, hcard, exists_linearIndependent_evalMonoVec ℚ 1 2 S (by omega)⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.LowDegree.ReedMullerBias
