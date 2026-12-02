/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICSignature
import Mathlib.Tactic.NormNum

/-!
# Tests for Rabin–Ben-Or Information-Checking Signatures

Non-redundant finite witnesses exercising `Cslib.Crypto.Protocols.MPC.ICSignature`:

1. **`ZMod 7` single-vector witnesses:**
   - Honest `Verify` completeness (`decide`) and exact single-line forgery dichotomy
     (`eval_icForgeFieldGame_eq`, `eval_icForgeUnitsGame_eq`: `1 / 7` vs `0` when `mask' = mask`,
     and `1 / 6` over `(ZMod 7)ˣ` with unique matching key `b = 5`).
2. **`ZMod 17` dishonest-dealer detection:**
   - Dishonest-dealer check where `(3, 5)` vs `(4, 1)` passes at the unique root `d = 15` and is
     caught with real probability `16 / 17`, while honest inputs pass with probability `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICSignature

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.MPC.ICSignature
open scoped ENNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. `ZMod 7`: completeness and unforgeability dichotomy -/

/-- Over `ZMod 7`, honest `(3, 5)` verifies against `(2, 6)`, whereas the forged signature
`(1, 4)` collides with `(3, 5)` at the unique key `b = 5`, yields exact field-forgery probability
`1 / 7`, unit-forgery probability `1 / 6`, and probability `0` when keeping `mask' = 5`. -/
theorem ic_single_zmod7_witness :
    let sig : Signature 7 := ⟨3, 5⟩
    let chk : CheckVec 7 := ⟨2, 3 + 5 * 2⟩
    let forgedDiffMask : Signature 7 := ⟨1, 4⟩
    let forgedSameMask : Signature 7 := ⟨1, 5⟩
    chk.Verify sig ∧
      (⟨5, 3 + 5 * 5⟩ : CheckVec 7).Verify forgedDiffMask ∧
      ¬ chk.Verify forgedDiffMask ∧
      (ProbComp.eval (icForgeFieldGame 7 sig forgedDiffMask)) true = (7 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (icForgeFieldGame 7 sig forgedSameMask)) true = 0 ∧
      (ProbComp.eval (icForgeUnitsGame 7 sig forgedDiffMask)) true = (6 : ℝ≥0∞)⁻¹ := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [eval_icForgeFieldGame_eq (q := 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 4⟩) (by decide)]
    simp only [show ((4 : ZMod 7) = 5 ↔ False) by decide, ↓reduceIte, Nat.cast_ofNat]
  · simpa only [↓reduceIte] using
      eval_icForgeFieldGame_eq (q := 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 5⟩) (by decide)
  · rw [eval_icForgeUnitsGame_eq (q := 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 4⟩) (by decide)]
    simp only [show ((4 : ZMod 7) = 5 ↔ False) by decide, ↓reduceIte]
    norm_num

/-! ### 2. `ZMod 17`: dishonest-dealer detection -/

/-- Over `ZMod 17`, a dishonest dealer giving `sig = (3, 5)` vs `check = (4, 1)` and auxiliary
`((2, 3), 4)` passes `dealerCheckAccept` only at challenge `d = 15`, so `R` catches the dealer with
exact probability `16 / 17`, while honest primary+auxiliary inputs pass with probability `1`. -/
theorem dealer_consistency_zmod17_witness :
    let sig : Signature 17 := ⟨3, 5⟩
    let chkCheat : CheckVec 17 := ⟨4, 1⟩
    let chkHonest : CheckVec 17 := ⟨4, 6⟩
    let aux : Signature 17 := ⟨2, 3⟩
    dealerCheckAccept sig aux chkCheat 4 15 = true ∧
      dealerCheckAccept sig aux chkCheat 4 1 = false ∧
      ((ProbComp.eval (dealerCheckGame 17 sig aux chkCheat 4)) false).toReal = 16 / 17 ∧
      (ProbComp.eval (dealerCheckGame 17 sig aux chkHonest 14)) true = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [probability_dealerCheckGame_caught (q := 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 1⟩ 4 (by decide)]
    norm_num
  · exact eval_dealerCheckGame_honest (q := 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 6⟩ 14 (by decide) (by decide)

end CslibFrontierTests.Crypto.MPCICSignature
