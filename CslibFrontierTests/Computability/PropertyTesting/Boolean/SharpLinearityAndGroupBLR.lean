/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PropertyTesting.Boolean.SharpLinearityAndGroupBLR

/-!
# Witness Regression Tests for BCHKS Identities and Coppersmith `2 / 9` BLR

Concrete non-vacuous strict-`module` witnesses exercising every public definition and theorem of
`CslibFrontier.Computability.PropertyTesting.Boolean.SharpLinearityAndGroupBLR`:
* BCHKS Schur-triple identity (`schur_identity`), 4-cycle fourth-moment bound (`four_cycle_bound`),
  exact `45 / 128` evaluations on `thrFourThree` (`thrFourThree_blr`) and `majFive`
  (`majFive_blr_and_dist`, with parity distance `≥ 5 / 16`).
* Exact normalization bridge `rejection_eq_blrFailCount_div`, sharp Coppersmith `< 2 / 9` unique
  decoding on a corrupted `ZMod 13 → ZMod 13` map whose rejection `37 / 169` lies strictly inside
  `(1 / 6, 2 / 9)` (`coppersmith_group_decoding`), unique `ZMod` linear-form extraction on both
  prime `ZMod 13` and composite `ZMod 14` (`zmod_blr_decoding`), and exact `coppersmithMod9`
  tightness (`blrFailCount = 18`, `hammingDist ≥ 6`).
-/

namespace CslibFrontierTests.Computability.PropertyTesting.Boolean.SharpLinearityAndGroupBLR

open Cslib Cslib.BitString Cslib.GroupBLR Finset
open scoped BigOperators

-- Concrete evaluation of `schur_identity`, `four_cycle_bound`, `thrFourThree_blr`, and
-- `majFive_blr_and_dist` on `thrFourThree` and `majFive`.
example :
    let δ : ℝ := (hammingDist thrFourThree (parityOn ∅) : ℝ) / 2 ^ Fintype.card (Fin 4)
    (1 - blrAcceptance thrFourThree = 3 * δ - 6 * δ ^ 2 +
      4 * (𝔼 x, 𝔼 y, if thrFourThree x ≠ parityOn ∅ x ∧ thrFourThree y ≠ parityOn ∅ y ∧
        thrFourThree (x + y) ≠ parityOn ∅ (x + y) then (1 : ℝ) else 0)) ∧
    ((3 / 8 : ℝ) * (1 - ∑ T : Finset (Fin 4),
      fourierCoeff (fun x => signVal (thrFourThree x)) T ^ 4) ≤
      1 - blrAcceptance thrFourThree) ∧
    1 - blrAcceptance thrFourThree = 45 / 128 ∧
    1 - blrAcceptance majFive = 45 / 128 ∧
    (∀ T : Finset (Fin 5), (5 / 16 : ℝ) ≤ (hammingDist majFive (parityOn T) : ℝ) / 2 ^ 5) :=
  ⟨schur_identity thrFourThree ∅, four_cycle_bound thrFourThree, thrFourThree_blr,
    majFive_blr_and_dist.1, majFive_blr_and_dist.2⟩

-- Concrete non-vacuous witness exercising `rejection_eq_blrFailCount_div`,
-- `coppersmith_group_decoding`, `zmod_blr_decoding` (on prime `ZMod 13` and composite `ZMod 14`),
-- `coppersmithMod9_blrFailCount`, and `coppersmithMod9_hammingDist_ge`: a single-point
-- perturbation on `ZMod 13` has rejection `37 / 169 ∈ (1 / 6, 2 / 9)`, uniquely decoding to
-- `x ↦ 2 * x` at distance `1`.
example :
    let f : ZMod 13 → ZMod 13 := fun x => if x = 0 then 1 else 2 * x
    let h : (Fin 1 → ZMod 13) → ZMod 13 := fun x => f (x 0)
    let h₁₄ : (Fin 1 → ZMod 14) → ZMod 14 := fun x => if x 0 = 0 then 1 else 5 * x 0
    blrFailCount f = 37 ∧
    HomomorphismTesting.rejection f = (37 : ℝ) / (13 : ℝ) ^ 2 ∧
    (∃! g : ZMod 13 →+ ZMod 13, 3 * hammingDist f g < 13 ∧
      13 * hammingDist f g ≤ 37 ∧ 3 * 13 * hammingDist f g ≤ 37 + 6 * hammingDist f g ^ 2) ∧
    (∃! c : Fin 1 → ZMod 13,
      3 * hammingDist h (fun x => ∑ i, c i * x i) < 13 ∧
      13 * hammingDist h (fun x => ∑ i, c i * x i) ≤ 37 ∧
      3 * 13 * hammingDist h (fun x => ∑ i, c i * x i) ≤
        37 + 6 * hammingDist h (fun x => ∑ i, c i * x i) ^ 2) ∧
    (∃! c : Fin 1 → ZMod 14,
      3 * hammingDist h₁₄ (fun x => ∑ i, c i * x i) < 14 ∧
      14 * hammingDist h₁₄ (fun x => ∑ i, c i * x i) ≤ blrFailCount h₁₄ ∧
      3 * 14 * hammingDist h₁₄ (fun x => ∑ i, c i * x i) ≤
        blrFailCount h₁₄ + 6 * hammingDist h₁₄ (fun x => ∑ i, c i * x i) ^ 2) ∧
    blrFailCount coppersmithMod9 = 18 ∧
    (∀ φ : ZMod 9 →+ ZMod 3, 6 ≤ hammingDist coppersmithMod9 φ) := by
  intro f h h₁₄
  have hfail_f : blrFailCount f = 37 := by
    change blrFailCount (fun x : ZMod 13 => if x = 0 then 1 else 2 * x) = 37
    decide
  have hfail_h : blrFailCount h = 37 := by
    change blrFailCount (fun x : Fin 1 → ZMod 13 => if x 0 = 0 then 1 else 2 * x 0) = 37
    decide
  have hlt_f : 9 * blrFailCount f < 2 * Fintype.card (ZMod 13) ^ 2 := by
    rw [hfail_f, ZMod.card]
    decide
  have hlt_h : 9 * blrFailCount h < 2 * 13 ^ (2 * 1) := by
    rw [hfail_h]
    decide
  have hlt_h₁₄ : 9 * blrFailCount h₁₄ < 2 * 14 ^ (2 * 1) := by
    change 9 * blrFailCount (fun x : Fin 1 → ZMod 14 => if x 0 = 0 then 1 else 5 * x 0) <
      2 * 14 ^ (2 * 1)
    decide
  refine ⟨hfail_f, ?_, ?_, ?_, ?_, coppersmithMod9_blrFailCount, coppersmithMod9_hammingDist_ge⟩
  · simpa only [hfail_f, ZMod.card, Nat.cast_ofNat] using rejection_eq_blrFailCount_div f
  · simpa only [hfail_f, ZMod.card] using coppersmith_group_decoding f hlt_f
  · simpa only [hfail_h, pow_one] using zmod_blr_decoding 13 1 h hlt_h
  · simpa only [pow_one] using zmod_blr_decoding 14 1 h₁₄ hlt_h₁₄

end CslibFrontierTests.Computability.PropertyTesting.Boolean.SharpLinearityAndGroupBLR
