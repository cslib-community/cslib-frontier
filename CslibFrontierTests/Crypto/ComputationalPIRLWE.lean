/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.LWEFamily
import CslibFrontier.Crypto.Protocols.PIR.SingleServer
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for LWE / SimplePIR Single-Server Computational PIR

External-module verification of `lweBlockMatrixCPIR`, SimplePIR offline-hint algebraic correctness
and online wire lengths, concrete IT-PIR communication comparisons, and the growing efficient
`lweBlockFamily`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRLWE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
  Turing.MultiTapeTM

/-- Concrete joint witness at `n = 2, w = 8, η = 1, r = 4, c = 4, B = 2`
(`2 ^ 3 * (4 * 3 * 1) = 96 < 256 = 2 ^ 8`): jointly witnesses wrap-around rounding decoding
(`m = 0, err = -12`), zero-error correctness and worst-case wire bound `192` of
`lweBlockMatrixCPIR`, and zero-error correctness plus online wire length `64` of SimplePIR. -/
example (D : Fin 4 × Fin 4 → Fin (2 ^ 2)) (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 8)))
    (s : Fin 2 → ZMod (2 ^ 8)) (i j : Fin 4) :
    lweDecodeBlock 8 2 (((0 : ℤ) * 2 ^ (8 - 2) + (-12 : ℤ) : ZMod (2 ^ 8)).val) = 0 ∧
      (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 4 4 2).IsCorrect ∧
      (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 4 4 2).HasCommBound
        (fun _ => 192) ∧
      simplePIROnlineReconstruct 2 (simplePIRHint D A) s
        (simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => -1) j)) i = D (i, j) ∧
      (Cslib.Matrix.toBinary
          (_root_.Matrix.of fun _ : Fin 1 => simplePIROnlineQuery 2 A s (fun _ => -1) j)).length +
        (Cslib.Matrix.toBinary
          (_root_.Matrix.of fun _ : Fin 1 =>
            simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => -1) j))).length =
        64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lweDecodeBlock_eq_of_error (m := 0) (err := -12) (by decide) (by decide) (by decide)
  · exact isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩
  · exact (hasCommBound_lweBlockMatrixCPIR _ _ _ 4 4 2).mono fun _ => by decide
  · exact simplePIROnline_correct D A s (fun _ => -1) i j (η := 1) (by decide)
      (fun _ => by decide) (by decide)
  · rw [Cslib.Matrix.length_toBinary, Cslib.Matrix.length_toBinary]

/-- Concrete SimplePIR online-communication comparison at `r = c = 16, w = 12, B = 2, η = 1`:
noise bound `2 ^ 3 * (16 * 3 * 1) = 384 < 4096 = 2 ^ 12` and online communication
`(16 + 16) * 12 = 384 < 512 = 16 * 16 * 2`, strictly below stateless single-server IT-PIR
(independent of any LWE dimension `n`). -/
example (n : ℕ) (D : Fin 16 × Fin 16 → Fin (2 ^ 2))
    (A : _root_.Matrix (Fin 16) (Fin n) (ZMod (2 ^ 12)))
    (s : Fin n → ZMod (2 ^ 12)) (i j : Fin 16) :
    simplePIROnlineReconstruct 2 (simplePIRHint D A) s
        (simplePIROnlineAnswer D (simplePIROnlineQuery 2 A s (fun _ => 1) j)) i = D (i, j) ∧
      (16 + 16) * 12 < Protocols.PIR.communication Unit Unit (Fin 16 × Fin 16 × Fin 2 → Bool) := by
  refine ⟨simplePIROnline_correct D A s (fun _ => 1) i j (η := 1) (by decide)
      (fun _ => by decide) (by decide), ?_⟩
  have hcard : Fintype.card (Fin 16 × Fin 16 × Fin 2) = 16 * 16 * 2 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact (by decide : (16 + 16) * 12 < 16 * 16 * 2).trans_le
    (hcard ▸ (Protocols.PIR.download (Fin 16 × Fin 16 × Fin 2)).card_le_communication
      (Protocols.PIR.isCorrect_download _) (Protocols.PIR.isPrivate_download _))

/-- Concrete stateless one-round `lweBlockMatrixCPIR` separation witness at `n = 1, w = 12, η = 1,
r = c = 32, B = 2`: noise bound `2 ^ 3 * (32 * 3 * 1) = 768 < 4096 = 2 ^ 12` and total wire length
`(32 + 32) * (1 + 1) * 12 = 1536 < 2048 = 32 * 32 * 2`, strictly beating single-server IT-PIR. -/
example :
    let P := lweBlockMatrixCPIR (fun _ => 1) (fun _ => 12) (fun _ => 1) 32 32 2
    P.IsCorrect ∧ P.HasCommBound (fun _ => 1536) ∧
      1536 < Protocols.PIR.communication Unit Unit (Fin 32 × Fin 32 × Fin 2 → Bool) := by
  refine ⟨isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩,
    (hasCommBound_lweBlockMatrixCPIR _ _ _ 32 32 2).mono fun _ => by decide, ?_⟩
  have hcard : Fintype.card (Fin 32 × Fin 32 × Fin 2) = 32 * 32 * 2 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact (by decide : 1536 < 32 * 32 * 2).trans_le
    (hcard ▸ (Protocols.PIR.download (Fin 32 × Fin 32 × Fin 2)).card_le_communication
      (Protocols.PIR.isCorrect_download _) (Protocols.PIR.isPrivate_download _))

/-- Unconditional joint non-vacuity witness for `lweBlockFamily` with `n κ = 1`, `w κ = κ + 8`,
`η κ = 1`, `s κ = 3 * κ + 1`, and `B κ = 2`: zero-error correctness, worst-case wire bound
`2 * (3 * κ + 1) * 2 * (κ + 8)`, eventual strict sublinearity `< (3 * κ + 1) ^ 2 * 2` (for all
`κ ≥ 16`), and full honest-party efficiency hold simultaneously. -/
example :
    let n : ℕ → ℕ := fun _ => 1
    let w : ℕ → ℕ := fun κ => κ + 8
    let η : ℕ → ℕ := fun _ => 1
    let s : ℕ → ℕ := fun κ => 3 * κ + 1
    let B : ℕ → ℕ := fun _ => 2
    let P := lweBlockFamily n w η s B
    P.IsCorrect ∧ P.HasCommBound (fun κ => 2 * s κ * (n κ + 1) * w κ) ∧
      (∀ᶠ κ in Filter.atTop, 2 * s κ * (n κ + 1) * w κ < s κ ^ 2 * B κ) ∧
      P.IsEfficient (fun κ => encFinNat (s κ ^ 2))
        (fun κ => encFinFn (s κ ^ 2) (encFinFn (B κ) encBool))
        (fun κ => encFinFn (B κ) encBool) := by
  intro n w η s B P
  have hn : ComputableInPolyTime n encUnary encUnary := ComputableInPolyTime.const 1
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hη : ComputableInPolyTime η encUnary encUnary := ComputableInPolyTime.const 1
  have hs : ComputableInPolyTime s encUnary encUnary := by realize_ppt
  have hB : ComputableInPolyTime B encUnary encUnary := ComputableInPolyTime.const 2
  refine ⟨isCorrect_lweBlockFamily fun κ => ?_, hasCommBound_lweBlockFamily n w η s B,
    eventually_lweBlockFamilyComm_lt_dbBits ?_, isEfficient_lweBlockFamily hn hw hη hs hB⟩
  · refine ⟨by dsimp [B, w]; omega, ?_⟩
    have hpow : κ + 1 ≤ 2 ^ κ := Nat.lt_two_pow_self
    have h2 : 2 ^ (κ + 8) = 2 ^ κ * 256 := by rw [pow_add]; norm_num
    dsimp only [n, w, η, s, B]
    rw [h2]
    omega
  · rw [Filter.eventually_atTop]
    exact ⟨16, fun κ hκ => by dsimp only [n, w, s, B]; omega⟩

end CslibFrontierTests.Crypto.ComputationalPIRLWE
