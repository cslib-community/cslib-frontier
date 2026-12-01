/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICSignature
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Rabin–Ben-Or Information-Checking Signatures

Non-redundant finite witnesses exercising `Cslib.Crypto.Protocols.MPC.ICSignature`:

1. **`ZMod 7` single-vector witnesses:**
   - Honest `Verify` completeness (`decide`) and exact single-line forgery dichotomy
     (`eval_icForgeFieldGame_eq`, `eval_icForgeUnitsGame_eq`: `1 / 7` vs `0` when `mask' = mask`,
     and `1 / 6` over `(ZMod 7)ˣ` with unique matching key `b = 5`).
   - Corrupt-`R` exact privacy (`icGen_receiverView_indep 2 5`) paired with the `b = 0` leakage
     witness (`icGenZeroKey_distinguishes`, `icGenZeroKey_tag_ne_uniform`).
2. **`ZMod 17` `k = 2` amplification & dishonest-dealer detection:**
   - Explicit `k = 2` adaptive forger bounded by `1 / 289` (`ZMod 17`) and `1 / 256`
     (`(ZMod 17)ˣ`).
   - Dishonest-dealer check where `(3, 5)` vs `(4, 1)` passes at the unique root `d = 15` and is
     caught with real probability `16 / 17`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICSignature

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.MPC.ICSignature
open scoped ENNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. `ZMod 7`: completeness, unforgeability dichotomy, privacy, and `b = 0` leakage -/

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

/-- Over `ZMod 7`, `icGen` hides the secret perfectly between `2` and `5`, whereas setting `b = 0`
separates their views and fails uniformity. -/
theorem ic_privacy_and_zeroKey_leak_zmod7 :
    (ProbComp.eval (icGen 7 2)).map Prod.snd = (ProbComp.eval (icGen 7 5)).map Prod.snd ∧
      (PMF.uniformOfFintype (ZMod 7)).map (fun y => (⟨0, 2 + y * 0⟩ : CheckVec 7)) ≠
        (PMF.uniformOfFintype (ZMod 7)).map (fun y => (⟨0, 5 + y * 0⟩ : CheckVec 7)) ∧
      (PMF.uniformOfFintype (ZMod 7)).map (fun y => (2 : ZMod 7) + y * 0) ≠
        PMF.uniformOfFintype (ZMod 7) :=
  ⟨icGen_receiverView_indep 2 5, icGenZeroKey_distinguishes (q := 7) (by decide),
    icGenZeroKey_tag_ne_uniform (q := 7) 2⟩

/-! ### 2. `ZMod 17`: `k = 2` batch amplification and dishonest-dealer detection -/

private def batchAdv17 : BatchSignature 17 2 → ProbComp (BatchSignature 17 2) :=
  fun sig => pure ⟨sig.val + 1, fun j => sig.masks j + 1⟩

/-- Concrete `k = 2` adaptive forger over `ZMod 17` is bounded by `1 / 289` over `ZMod 17` and
`1 / 256` over `(ZMod 17)ˣ`. -/
theorem ic_batch_amplification_zmod17 :
    Pr[icBatchForgeFieldAdvGame 17 2 6 batchAdv17] ≤ 1 / 289 ∧
      Pr[icBatchForgeUnitsAdvGame 17 2 6 batchAdv17] ≤ 1 / 256 :=
  ⟨(probability_icBatchForgeFieldAdvGame_le 6 batchAdv17).trans (by norm_num),
    (probability_icBatchForgeUnitsAdvGame_le 6 batchAdv17).trans (by norm_num)⟩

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
