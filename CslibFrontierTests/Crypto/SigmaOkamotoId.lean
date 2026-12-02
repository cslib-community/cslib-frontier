/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.OkamotoId
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Okamoto's `k`-generator representation Sigma protocol

Exercises `Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId` over `ZMod 11` (`k = 2`) and `ZMod 7`
(`k = 3` and the `k = 1` boundary), checking executable `verifyBool` completeness and rejection,
special-soundness extraction, exact 2-generator discrete-log recovery, non-unique responses,
fixed-challenge and adaptive interactive witness indistinguishability, and the 1-generator unique
responses contrast.
-/

public section

namespace CslibFrontierTests.Crypto.SigmaOkamotoId

open Cslib.Crypto.Protocols.SigmaProtocol.OkamotoId
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal

/-- Proof that `11` is prime. -/
theorem prime11 : Nat.Prime 11 := by norm_num

/-- Proof that `7` is prime. -/
theorem prime7 : Nat.Prime 7 := by norm_num

/-- Two-generator tuple `g₁ = 1, g₂ = 3 = 3 • 1` over `ZMod 11`. -/
@[expose] def g11 : Fin 2 → ZMod 11 := ![1, 3]

/-- First representation `4 * 1 + 1 * 3 = 7` in `ZMod 11`. -/
@[expose] def x11a : Fin 2 → ZMod 11 := ![4, 1]

/-- Second representation `1 * 1 + 2 * 3 = 7` in `ZMod 11`. -/
@[expose] def x11b : Fin 2 → ZMod 11 := ![1, 2]

/-- Concrete prover randomness `(5, 2)` committing to `5 * 1 + 2 * 3 = 0` in `ZMod 11`. -/
@[expose] def r11a : Fin 2 → ZMod 11 := ![5, 2]

/-- Three-generator tuple `![1, 2, 5]` over `ZMod 7`. -/
@[expose] def g7 : Fin 3 → ZMod 7 := ![1, 2, 5]

/-- First 3-generator witness `1 * 1 + 1 * 2 + 1 * 5 = 1` in `ZMod 7`. -/
@[expose] def x7a : Fin 3 → ZMod 7 := ![1, 1, 1]

/-- Second 3-generator witness `3 * 1 + 0 * 2 + 1 * 5 = 1` in `ZMod 7`. -/
@[expose] def x7b : Fin 3 → ZMod 7 := ![3, 0, 1]

/-- Single-generator tuple `![1]` over `ZMod 7` (boundary case `k = 1`). -/
@[expose] def g1 : Fin 1 → ZMod 7 := ![1]

/-! ### 2-generator completeness, rejection, special soundness, and DLog extraction (`ZMod 11`) -/

/-- Executable `decide` checks for `g11`: distinct representations of `7`, honest acceptance under
multiple challenges, tampered rejection, and special-soundness `extract`. -/
example :
    (∑ j, x11a j • g11 j = 7) ∧
      (∑ j, x11b j • g11 j = 7) ∧
      x11a ≠ x11b ∧
      (∑ j, r11a j • g11 j = 0) ∧
      verifyBool g11 7 0 2 (r11a + (2 : ZMod 11) • x11a) = true ∧
      verifyBool g11 7 0 5 (r11a + (5 : ZMod 11) • x11a) = true ∧
      verifyBool g11 7 0 (2 : ZMod 11) ![0, 0] = false ∧
      verifyBool g11 7 1 2 (r11a + (2 : ZMod 11) • x11a) = false ∧
      verifyBool g11 8 0 2 (r11a + (2 : ZMod 11) • x11a) = false ∧
      extract 7 0 (2 : ZMod 11) (r11a + (2 : ZMod 11) • x11a) 5
        (r11a + (5 : ZMod 11) • x11a) = x11a := by
  decide +kernel

/-- Concrete DLog extraction and response collision at the same `(t = 0, c = 2)` in `ZMod 11`. -/
example :
    (x11b 0 - x11a 0) * (x11a 1 - x11b 1)⁻¹ = (3 : ZMod 11) ∧
      r11a + (2 : ZMod 11) • x11a ≠ r11a + (2 : ZMod 11) • x11b ∧
      verifyBool g11 7 0 2 (r11a + (2 : ZMod 11) • x11a) = true ∧
      verifyBool g11 7 0 2 (r11a + (2 : ZMod 11) • x11b) = true := by
  decide +kernel

/-- Exact discrete-log recovery (`α = 3`) and failure of `UniqueResponses` for `g11` over `ZMod 11`
(`Fintype.card (ZMod 11) = 11`, `k = 2`). -/
theorem zmod11_twoGen_dlog_and_not_unique :
    (x11a 1 ≠ x11b 1 ∧ (x11b 0 - x11a 0) * (x11a 1 - x11b 1)⁻¹ = (3 : ZMod 11)) ∧
      ¬ (okamoto2Sigma 11 (1 : ZMod 11) 3).UniqueResponses ∧
      ¬ (okamotoSigma 11 g11).UniqueResponses := by
  have hne1 : (1 : ZMod 11) ≠ 0 := by decide
  have hgen : (3 : ZMod 11) = (3 : ZMod 11) • 1 := by decide
  have hx : repRel2 (1 : ZMod 11) 3 x11a 7 := by decide
  have hx' : repRel2 (1 : ZMod 11) 3 x11b 7 := by decide
  have hne : x11a ≠ x11b := by decide
  have h3 : (3 : ZMod 11) • (1 : ZMod 11) = 3 := by decide
  have hf : Fact (Nat.Prime 11) := ⟨prime11⟩
  refine ⟨extractDLog_twoGen hne1 hgen hx hx' hne, ?_, ?_⟩
  · simpa only [h3] using
      okamoto_not_uniqueResponses_of_twoGen_smul (q := 11) (1 : ZMod 11) 3
  · exact okamoto_not_uniqueResponses_of_card_eq g11 (ZMod.card 11) (le_refl 2)

/-! ### 3-generator completeness, extraction, and nontrivial relation (`ZMod 7`) -/

/-- Executable `decide` checks for 3-generator `g7` over `ZMod 7`: completeness, rejection,
special-soundness extraction, and nontrivial relation `x7a - x7b` summing to `0`. -/
example :
    (∑ j, x7a j • g7 j = 1) ∧
      (∑ j, x7b j • g7 j = 1) ∧
      x7a ≠ x7b ∧
      x7a - x7b ≠ 0 ∧
      (∑ j, (x7a - x7b) j • g7 j = 0) ∧
      verifyBool g7 1 (∑ j, (![2, 3, 4] : Fin 3 → ZMod 7) j • g7 j) 1
        (![2, 3, 4] + (1 : ZMod 7) • x7a) = true ∧
      verifyBool g7 1 (∑ j, (![2, 3, 4] : Fin 3 → ZMod 7) j • g7 j) 4
        (![2, 3, 4] + (4 : ZMod 7) • x7a) = true ∧
      verifyBool g7 2 (∑ j, (![2, 3, 4] : Fin 3 → ZMod 7) j • g7 j) 1
        (![2, 3, 4] + (1 : ZMod 7) • x7a) = false ∧
      extract 1 (∑ j, (![2, 3, 4] : Fin 3 → ZMod 7) j • g7 j) (1 : ZMod 7)
        (![2, 3, 4] + (1 : ZMod 7) • x7a) 4 (![2, 3, 4] + (4 : ZMod 7) • x7a) = x7a := by
  decide +kernel

/-! ### Fixed-challenge and adaptive interactive Witness Indistinguishability -/

/-- Concrete non-uniform adaptive challenge distribution depending on commitment `t`. -/
@[expose] noncomputable def adaptiveAdv11 (t : ZMod 11) : PMF (ZMod 11) :=
  if t = 0 then PMF.pure 2 else PMF.pure 5

/-- Fixed-challenge WI, adaptive interactive WI against `adaptiveAdv11`, and exact `(121)⁻¹`
point mass for `g11` over `ZMod 11`. -/
theorem zmod11_wi_and_interactive_wi :
    (okamotoSigma 11 g11).transcript x11a 7 2 = (okamotoSigma 11 g11).transcript x11b 7 2 ∧
      interactiveView g11 adaptiveAdv11 x11a 7 = interactiveView g11 adaptiveAdv11 x11b 7 ∧
      interactiveView g11 adaptiveAdv11 x11a 7 (0, 2, r11a + (2 : ZMod 11) • x11a) =
        (121 : ℝ≥0∞)⁻¹ := by
  have hx : repRel g11 x11a 7 := by decide
  have hx' : repRel g11 x11b 7 := by decide
  refine ⟨okamoto_witnessIndistinguishable g11 hx hx' 2,
    okamoto_interactiveWI g11 adaptiveAdv11 hx hx', ?_⟩
  rw [interactiveView_apply g11 adaptiveAdv11 hx]
  have heq : ∑ j, (r11a + (2 : ZMod 11) • x11a) j • g11 j = 0 + (2 : ZMod 11) • 7 := by decide
  have hcard : Fintype.card (Fin 2 → ZMod 11) = 121 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hadv : adaptiveAdv11 (0 : ZMod 11) (2 : ZMod 11) = 1 := by
    simp only [adaptiveAdv11, PMF.pure_apply, ↓reduceIte]
  rw [ite_eq_left_iff.mpr fun h => (h heq).elim, hcard, hadv, mul_one]
  norm_num

/-! ### Negative / 1-generator boundary witness (`k = 1`, `g1 = ![1]` over `ZMod 7`) -/

/-- Contrast for `k = 1` (`g1 = ![1]` over `ZMod 7`): `g1` is linearly independent, so
`okamotoSigma 7 g1` has unique responses and strong special soundness. -/
theorem zmod7_oneGen_uniqueResponses :
    (okamotoSigma 7 g1).UniqueResponses ∧
      (okamotoSigma 7 g1).StrongSpecialSoundness (repRel g1) extract := by
  have hf : Fact (Nat.Prime 7) := ⟨prime7⟩
  have hli : LinearIndependent (ZMod 7) g1 := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum j
    fin_cases j
    have h0 : α 0 = 0 := by
      simpa only [Fin.sum_univ_one, g1, Matrix.cons_val_zero, smul_eq_mul, mul_one] using hsum
    exact h0
  have hu : (okamotoSigma 7 g1).UniqueResponses := (okamoto_uniqueResponses_iff g1).mpr hli
  exact ⟨hu, (OkamotoId.okamoto_specialSoundness g1).strong hu⟩

/-- Negative boundary witness for `k = 1` by exhaustive `decide`: every statement `y : ZMod 7`
has a unique representation `x` (so no distinct witness pair exists for WI separation), and at
`(y = 3, t = 2, c = 4)` accepting responses are unique. -/
example :
    (∀ y : ZMod 7, ∀ x x' : Fin 1 → ZMod 7,
      (∑ j, x j • g1 j = y) → (∑ j, x' j • g1 j = y) → x = x') ∧
      (∀ z z' : Fin 1 → ZMod 7,
        verifyBool g1 3 2 4 z = true → verifyBool g1 3 2 4 z' = true → z = z') := by
  decide

end CslibFrontierTests.Crypto.SigmaOkamotoId
