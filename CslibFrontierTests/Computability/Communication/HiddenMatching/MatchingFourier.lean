/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Communication.HiddenMatching.MatchingFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

open Cslib Cslib.Communication Cslib.BitString Finset Probability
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

/-- Concrete non-vacuous instantiation of `hm_set_expect_edge_sq_le` on the half-cube
`A = {x : BitString 4 | x 0 = true}` (`n = 2`, density `1 / 2`). -/
theorem witness_hm_set_expect_edge_sq_le :
    let A : Finset (BitString 4) := Finset.univ.filter fun x => x 0 = true
    (Fintype.card (PartialMatching 2 2) : ℝ)⁻¹ *
      ∑ M : PartialMatching 2 2, ∑ r : Fin 2,
        BitString.fourierCoeff ((A : Set (BitString 4)).indicator 1)
          {M.left r, M.right r} ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, (A : Set (BitString 4)).indicator (1 : BitString 4 → ℝ) x) ^ 2 / (2 * 2 - 1) := by
  intro A
  have hne : A.Nonempty := ⟨fun _ => true, by simp [A]⟩
  simpa using hm_set_expect_edge_sq_le (n := 2) (by omega) A hne

/-- Concrete non-vacuous instantiation of `bhm_set_l1_bias_sq_le` at `n = 2, m = 1` on
`A = Finset.univ` (`α = 1`, `L = 0 ≤ √2`, giving upper bound `3 / 8`). -/
theorem witness_bhm_set_l1_bias_sq_le :
    ((Fintype.card (PartialMatching 2 1) : ℝ)⁻¹ *
      ∑ M : PartialMatching 2 1, (1 / 4 : ℝ) * ∑ w : BitString 1,
        |(((Finset.univ : Finset (BitString 4)).filter fun x => M.parityVec x = w).card : ℝ) /
            (Finset.univ : Finset (BitString 4)).card -
          (((Finset.univ : Finset (BitString 4)).filter fun x =>
              M.parityVec x = fun r => !w r).card : ℝ) /
            (Finset.univ : Finset (BitString 4)).card|) ^ 2 ≤ 3 / 8 := by
  have hα : 𝔼 x, ((Finset.univ : Finset (BitString 4)) : Set (BitString 4)).indicator
      (1 : BitString 4 → ℝ) x = 1 := by
    simp [Finset.expect_const]
  have hL : 3 * Real.log (𝔼 x, ((Finset.univ : Finset (BitString 4)) : Set (BitString 4)).indicator
      (1 : BitString 4 → ℝ) x)⁻¹ ≤ Real.sqrt (2 : ℕ) := by
    rw [hα, inv_one, Real.log_one, mul_zero]
    exact Real.sqrt_nonneg _
  have h := bhm_set_l1_bias_sq_le (n := 2) (m := 1) (by omega) (by omega) Finset.univ
    Finset.univ_nonempty hL
  rw [hα, inv_one, Real.log_one] at h
  linarith

end CslibFrontierTests.Computability.Communication.HiddenMatching.MatchingFourier
