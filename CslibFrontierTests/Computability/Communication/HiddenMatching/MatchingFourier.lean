/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier`

Concrete witnesses exercising `card_partialMatching`, `prob_exists_edgeVertices_eq`,
`choose_div_choose_two_mul_le`, `chi_parityVec`, `hm_set_expect_edge_sq_le`, and
`bhm_set_l1_bias_sq_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace CslibFrontierTests.Computability.Communication.HiddenMatching.MatchingFourier

open Cslib Cslib.Communication Cslib.BitString Finset
open scoped BigOperators

/-- Exact counts `|PartialMatching 2 1| = 6` and `|PartialMatching 2 2| = 6`. -/
theorem witness_card_partialMatching :
    Fintype.card (PartialMatching 2 1) = 6 ∧
    Fintype.card (PartialMatching 2 2) = 6 := by
  have h1 := card_partialMatching 2 1
  have h2 := card_partialMatching 2 2
  have hd1 : (2 * 2).descFactorial (2 * 1) = 12 := by decide
  have hd2 : (2 * 2).descFactorial (2 * 2) = 24 := by decide
  omega

/-- Exact inclusion probability for a 2-vertex set `{0, 1}` in `PartialMatching 2 1` is `1 / 6`. -/
theorem witness_prob_exists_edgeVertices :
    ((#(Finset.univ.filter fun M : PartialMatching 2 1 =>
        ∃ T, M.edgeVertices T = ({0, 1} : Finset (Fin 4))) : ℝ) /
      Fintype.card (PartialMatching 2 1)) = 1 / 6 := by
  have h := prob_exists_edgeVertices_eq (n := 2) (m := 1) (k := 1) (by omega) (by omega)
    ({0, 1} : Finset (Fin 4)) (by decide)
  rw [h]
  norm_num [Nat.choose]

/-- Concrete combinatorial ratio decay `choose 2 1 / choose 8 2 ≤ (1 / 8) ^ 1` and
`choose 2 2 / choose 8 4 ≤ (2 / 8) ^ 2`. -/
theorem witness_choose_ratio :
    (Nat.choose 2 1 : ℝ) / (Nat.choose 8 2 : ℝ) ≤ (1 / 8 : ℝ) ^ 1 ∧
    (Nat.choose 2 2 : ℝ) / (Nat.choose 8 4 : ℝ) ≤ (2 / 8 : ℝ) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := choose_div_choose_two_mul_le (n := 4) (m := 2) (k := 1)
      (by omega) (by omega) (by omega)
    norm_num at h ⊢
    linarith
  · have h := choose_div_choose_two_mul_le (n := 4) (m := 2) (k := 2)
      (by omega) (by omega) (by omega)
    norm_num at h ⊢
    linarith

/-- Concrete character pullback identity `chi_parityVec` on an explicit `PartialMatching 2 1`. -/
theorem witness_chi_parityVec :
    let part21 : PartialMatching 2 1 :=
      { embed :=
          { toFun := fun p => if p.2 then ⟨2, by omega⟩ else ⟨0, by omega⟩
            inj' := by
              rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
              fin_cases r₁
              fin_cases r₂
              cases b₁ <;> cases b₂ <;> simp at h ⊢ }
        ordered := fun r => by
          fin_cases r
          decide }
    let x : BitString 4 := ![true, false, false, false]
    BitString.chi ℝ ({0} : Finset (Fin 1)) (part21.parityVec x) =
      BitString.chi ℝ (part21.edgeVertices {0}) x := by
  intro part21 x
  exact chi_parityVec part21 {0} x

/-- Concrete strictly-positive-LHS instantiation of `hm_set_expect_edge_sq_le` on the singleton
`A = {fun _ => false}` (`n = 2`, density `1 / 16`, where every degree-2 Fourier coefficient equals
`1 / 16` so LHS `= 1 / 128 > 0`). -/
theorem witness_hm_set_expect_edge_sq_le :
    let A : Finset (BitString 4) := {fun _ => false}
    0 < (Fintype.card (PartialMatching 2 2) : ℝ)⁻¹ *
      ∑ M : PartialMatching 2 2, ∑ r : Fin 2,
        BitString.fourierCoeff ((A : Set (BitString 4)).indicator 1)
          {M.left r, M.right r} ^ 2 ∧
    (Fintype.card (PartialMatching 2 2) : ℝ)⁻¹ *
      ∑ M : PartialMatching 2 2, ∑ r : Fin 2,
        BitString.fourierCoeff ((A : Set (BitString 4)).indicator 1)
          {M.left r, M.right r} ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) x) ^ 2 / (2 * 2 - 1) := by
  intro A
  have hne : A.Nonempty := Finset.singleton_nonempty _
  refine ⟨?_, by simpa using hm_set_expect_edge_sq_le (n := 2) (by omega) A hne⟩
  have hind : (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) =
      fun x => if x = fun _ => false then (1 : ℝ) else 0 := by
    funext x
    simp [A, Set.indicator]
  have hfc (S : Finset (Fin 4)) :
      BitString.fourierCoeff ((A : Set (BitString 4)).indicator 1) S = 1 / 16 := by
    rw [hind, BitString.fourierCoeff_ite_eq]
    have hchi : BitString.chi ℝ S (fun _ => false) = 1 := by
      simp [BitString.chi]
    rw [hchi, Fintype.card_fin]
    norm_num
  have hcard : (0 : ℝ) < Fintype.card (PartialMatching 2 2) := by
    exact_mod_cast card_partialMatching_pos (n := 2) (m := 2) le_rfl
  simp_rw [hfc]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  positivity

/-- Concrete strictly-positive-LHS instantiation of `bhm_set_l1_bias_sq_le` at `n = 2, m = 1` on
`A = Finset.univ.erase (fun _ => false)` (`|A| = 15`, density `15 / 16`, where every matching has
7 even-parity vs 8 odd-parity inputs in `A`, so LHS `> 0`). -/
theorem witness_bhm_set_l1_bias_sq_le :
    let A : Finset (BitString 4) := Finset.univ.erase (fun _ => false)
    0 < ((Fintype.card (PartialMatching 2 1) : ℝ)⁻¹ *
      ∑ M : PartialMatching 2 1, (1 / 4 : ℝ) * ∑ w : BitString 1,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ∧
    ((Fintype.card (PartialMatching 2 1) : ℝ)⁻¹ *
      ∑ M : PartialMatching 2 1, (1 / 4 : ℝ) * ∑ w : BitString 1,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString 4)).indicator
            (1 : BitString 4 → ℝ) x)⁻¹ ^ 2 + 3) / (4 * (2 : ℕ)) := by
  intro A
  have hcardA : A.card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hα : 𝔼 x, (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) x = 15 / 16 := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have hsum : ∑ x : BitString 4, (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) x =
        (A.card : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · simp [Set.indicator]
      · intro x _ hx
        simp [Set.indicator, hx]
    rw [hsum, hcardA]
    norm_num
  have hL : 3 * Real.log (𝔼 x, (A : Set (BitString 4)).indicator
      (1 : BitString 4 → ℝ) x)⁻¹ ≤ Real.sqrt (2 : ℕ) := by
    rw [hα]
    have hlog : Real.log (15 / 16 : ℝ)⁻¹ ≤ 1 / 15 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (15 / 16 : ℝ)⁻¹ by norm_num)
      linarith [show (15 / 16 : ℝ)⁻¹ - 1 = 1 / 15 by norm_num]
    have hsq : (1 : ℝ) ≤ Real.sqrt (2 : ℕ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc 3 * Real.log (15 / 16 : ℝ)⁻¹ ≤ 3 * (1 / 15) := by linarith
      _ ≤ 1 := by norm_num
      _ ≤ Real.sqrt (2 : ℕ) := hsq
  refine ⟨?_, bhm_set_l1_bias_sq_le (n := 2) (m := 1) (by omega) (by omega) A hne hL⟩
  have hcardM_nat : 0 < Fintype.card (PartialMatching 2 1) :=
    card_partialMatching_pos (n := 2) (m := 1) (by omega)
  have : Nonempty (PartialMatching 2 1) := Fintype.card_pos_iff.mp hcardM_nat
  have hcardM : (0 : ℝ) < Fintype.card (PartialMatching 2 1) := by exact_mod_cast hcardM_nat
  refine sq_pos_of_pos (mul_pos (inv_pos.mpr hcardM) ?_)
  refine Finset.sum_pos (fun M _ => ?_) Finset.univ_nonempty
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨fun _ => false, Finset.mem_univ _, abs_pos.mpr ?_⟩)
  let S : Finset (Fin 4) := {M.left 0, M.right 0}
  have hpar (x : BitString 4) : M.parityVec x 0 = Cslib.parityOn S x := by
    simp only [PartialMatching.parityVec, S, Cslib.parityOn_insert
      (Finset.notMem_singleton.mpr (M.left_ne_right 0)), Cslib.parityOn_singleton]
  have hcnt (b : Bool) : #(Finset.univ.filter fun x : BitString 4 => M.parityVec x = fun _ => b) =
      8 := by
    have hfilt : (Finset.univ.filter fun x : BitString 4 => M.parityVec x = fun _ => b) =
        Finset.univ.filter fun x : BitString 4 => Cslib.parityOn S x = b := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_fin_one, hpar]
    rw [hfilt, Cslib.card_filter_parityOn_eq (Finset.insert_nonempty _ _) b, Fintype.card_fin]
    norm_num
  have h0 : (A.filter fun x => M.parityVec x = fun _ => false).card = 7 := by
    have hmem : (fun _ : Fin 4 => false) ∈
        Finset.univ.filter fun x : BitString 4 => M.parityVec x = fun _ => false := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, funext fun _ => rfl⟩
    have heq : (A.filter fun x => M.parityVec x = fun _ => false) =
        (Finset.univ.filter fun x : BitString 4 => M.parityVec x = fun _ => false).erase
          (fun _ => false) := by
      ext x
      simp [A, and_comm]
    rw [heq, Finset.card_erase_of_mem hmem, hcnt false]
  have h1 : (A.filter fun x => M.parityVec x = fun _ => !false).card = 8 := by
    have heq : (A.filter fun x => M.parityVec x = fun _ => !false) =
        Finset.univ.filter fun x : BitString 4 => M.parityVec x = fun _ => true := by
      ext x
      simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Bool.not_false, true_and, and_iff_right_iff_imp]
      intro hx hfalse
      subst hfalse
      have h := congrFun hx 0
      simp [PartialMatching.parityVec] at h
    rw [heq, hcnt true]
  rw [h0, h1, hcardA]
  norm_num

end CslibFrontierTests.Computability.Communication.HiddenMatching.MatchingFourier
