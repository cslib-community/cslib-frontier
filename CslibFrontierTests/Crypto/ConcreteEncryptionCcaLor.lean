/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete
import CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.Concrete
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.EncForge
import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.RandomPads

/-!
# Checked tests for concrete LoR-CPA, HalfBlockPRP, and MAC-then-Encrypt bounds

Standalone private regression module (zero public imports, zero exported declarations) exercising
unconditional identities, query-budget preservation, separate `IsPPT`/`IsOraclePPT` certificates,
and concrete attack separations across:

* `CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete`
* `CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.Concrete`
* `CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt` (and its `EncForge` / `RandomPads`
  submodules)
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteEncryptionCcaLor

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem one_sub_half_nnreal : (1 : ℝ≥0) - 2⁻¹ = 2⁻¹ :=
  NNReal.coe_injective (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)

private theorem one_sub_half_sq_nnreal : (1 : ℝ≥0) - (1 - ((2 : ℝ≥0) ^ 1)⁻¹) ^ 2 = 3 / 4 := by
  rw [pow_one, one_sub_half_nnreal]
  exact NNReal.coe_injective (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)

/-- `0`-query LoR-CPA adversaries attain zero distinguishing advantage on arbitrary schemes. -/
private theorem lorCPA_zeroQueries_advantage_eq_zero {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adv : Encryption.LoRAdversaryOf Msg) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.lorGameOn valid keyGen encrypt (fun _ => 0) adv false n))
      (ProbComp.eval (Encryption.lorGameOn valid keyGen encrypt (fun _ => 0) adv true n)) = 0 :=
  le_antisymm
    (Encryption.lorCPA_zeroQueries_indistinguishableWithin valid keyGen encrypt (fun _ => 0)
      (fun _ (_ : Unit) _ => True) (fun _ _ _ _ => rfl) n () adv trivial)
    zero_le

/-- `leakyBitEncrypt 1` is `2⁻¹`-single-challenge indistinguishable, with separate PPT certificates
and exact `2`-query LoR-CPA advantage `3 / 4 > 2⁻¹` (refuting `2⁻¹` statistically). -/
private theorem leakyBitEncrypt_k1_q2_checks (n : ℕ) :
    Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        (Encryption.gameOn (fun _ _ _ _ => true) Encryption.leakyKeyGen
          (Encryption.leakyBitEncrypt 1) adv false m))
      (fun adv m => ProbComp.eval
        (Encryption.gameOn (fun _ _ _ _ => true) Encryption.leakyKeyGen
          (Encryption.leakyBitEncrypt 1) adv true m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((2 : ℝ≥0) ^ 1)⁻¹) ∧
    IsPPTOn (encKeyedInput encBool) encBits
      (fun p => Encryption.leakyBitEncrypt 1 p.1 p.2.1 p.2.2) ∧
    Encryption.LoRAdversaryOf.IsPPT encBool Encryption.lorAnyLeakAdversary ∧
    Game.advantage
      (ProbComp.eval (Encryption.lorGame Encryption.leakyKeyGen (Encryption.leakyBitEncrypt 1)
        (fun _ => 2) Encryption.lorAnyLeakAdversary false n))
      (ProbComp.eval (Encryption.lorGame Encryption.leakyKeyGen (Encryption.leakyBitEncrypt 1)
        (fun _ => 2) Encryption.lorAnyLeakAdversary true n)) = (3 / 4 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        (Encryption.lorGame Encryption.leakyKeyGen (Encryption.leakyBitEncrypt 1)
          (fun _ => 2) adv false m))
      (fun adv m => ProbComp.eval
        (Encryption.lorGame Encryption.leakyKeyGen (Encryption.leakyBitEncrypt 1)
          (fun _ => 2) adv true m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 2⁻¹) := by
  have hadv : Game.advantage
      (ProbComp.eval (Encryption.lorGame Encryption.leakyKeyGen (Encryption.leakyBitEncrypt 1)
        (fun _ => 2) Encryption.lorAnyLeakAdversary false n))
      (ProbComp.eval (Encryption.lorGame Encryption.leakyKeyGen (Encryption.leakyBitEncrypt 1)
        (fun _ => 2) Encryption.lorAnyLeakAdversary true n)) = (3 / 4 : ℝ≥0) := by
    rw [Encryption.advantage_lorGame_leakyBitEncrypt_eq 1 (fun _ => 2) n, one_sub_half_sq_nnreal]
  refine ⟨Encryption.leakyBitEncrypt_singleChallenge_indistinguishableWithin 1
      (fun _ _ _ _ => true),
    Encryption.isPPTOn_leakyBitEncrypt 1, Encryption.lorAnyLeakAdversary_isPPT, hadv,
    Game.IndistinguishableWithin.not_of_lt n () Encryption.lorAnyLeakAdversary trivial ?_⟩
  rw [hadv]
  norm_num

/-- Ideal Strong-PRP CCA bound check at `Q = 2`, `n = 2` (`(2.choose 2) * 2⁻² + 2 * 2⁻⁴ = 3/8`). -/
private theorem halfBlockCipher_ideal_q2_n2_bound (adv : CCAAdversary)
    (hw : Game.WithinQueries 2 2 adv) :
    Game.advantage
      (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary false adv) 2))
      (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary true adv) 2)) ≤
      (3 / 8 : ℝ≥0) := by
  have h := halfBlockCipher_ideal_indistinguishableWithin 2 2 adv hw
  norm_num at h
  exact h

/-- Unconditional `0`-query `encForgeGame` break and `2`/`3`-query nonce-collision CCA2 attacks on
`F.halfBlockCipher hblock` under `Game.WithinQueries`, with separate `IsOraclePPT` checks. -/
private theorem halfBlockCipher_attacks_check (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) :
    ProbOracleComp.IsQueryBounded (F.allOnesForger 1 []) 0 ∧
    IsOraclePPT encBits F.allOnesForger ∧
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).encForgeGame adv m))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.advantage
      (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame
        (halfBlockRepeatNonceAdv (fun _ => 2)) false 1))
      (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame
        (halfBlockRepeatNonceAdv (fun _ => 2)) true 1)) = ((2 : ℝ≥0) ^ 1)⁻¹ ∧
    Game.advantage
      (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame
        (halfBlockRepeatNonceAdv (fun _ => 3)) false 1))
      (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame
        (halfBlockRepeatNonceAdv (fun _ => 3)) true 1)) = (3 / 4 : ℝ≥0) ∧
    IsOraclePPT encBool (halfBlockRepeatNonceAdv (fun _ => 2)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false m))
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true m))
      Game.WithinQueries (fun n _ => ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by
  have h2 := halfBlockCipher_repeatNonce_twoQueries_eq F hblock (fun _ => 2) le_rfl rfl
  have h3 : Game.advantage
      (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame
        (halfBlockRepeatNonceAdv (fun _ => 3)) false 1))
      (ProbComp.eval ((F.halfBlockCipher hblock).ccaGame
        (halfBlockRepeatNonceAdv (fun _ => 3)) true 1)) = (3 / 4 : ℝ≥0) := by
    rw [advantage_ccaGame_halfBlockCipher_repeatNonceAdv F hblock (fun _ => 3) le_rfl (by omega)]
    exact one_sub_half_sq_nnreal
  refine ⟨isQueryBounded_allOnesForger F 1 [], F.isOraclePPT_allOnesForger, fun hs => ?_, h2, h3,
    isOraclePPT_halfBlockRepeatNonceAdv (q := fun _ => 2) (by fun_prop),
    Game.IndistinguishableWithin.not_of_lt 1 2 (halfBlockRepeatNonceAdv (fun _ => 2))
      (isQueryBounded_halfBlockRepeatNonceAdv (fun _ => 2) 1 []) ?_⟩
  · have hle := hs 1 0 F.allOnesForger (isQueryBounded_allOnesForger F 1 [])
    dsimp only at hle
    rw [F.eval_encForgeGame_halfBlockCipher_allOnesForger hblock 1] at hle
    simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
    exact not_lt_of_ge hle (by norm_num)
  · rw [h2]
    exact NNReal.coe_lt_coe.mp (by norm_num)

/-- Unconditional query-preservation check (`q → q` for CPA/MAC, `q → q + 1` for CI→PRF) and
`1`-query CI + `2`-query `OneTimeINDCCA` breaks on `macThenEncrypt E.extendCipher M` under
`Game.WithinQueries`, with separate `IsOraclePPT` checks. -/
private theorem mte_extendCipher_attacks_check (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (advCPA : OracleDistinguisher) (advCI : CIAdversary) (ctBound : ℕ → ℕ)
    (hadvCPA : ProbOracleComp.IsQueryBounded (advCPA 1 []) 3)
    (hadvCI : ProbOracleComp.IsQueryBounded (advCI 1 []) 3)
    (hmono : StrictMono ptLen) :
    ProbOracleComp.IsQueryBounded (mteToCPAAdversary M ptLen ctBound advCPA (ptLen 1) []) 3 ∧
    ProbOracleComp.IsQueryBounded (mteToMACForger E M ptLen ctBound advCI 1 []) 3 ∧
    ProbOracleComp.IsQueryBounded (mteCIToPrfDistinguisher M ptLen advCI (ptLen 1) []) 4 ∧
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ciOneTimeGame adv m))
      Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          false m))
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          true m))
      Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) := by
  obtain ⟨cb, hcbPoly, hcb⟩ :=
    (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).exists_ciphertext_length_bound_of_length_eq
  have _ : IsOraclePPT encBits (macThenEncryptExtendCIAdversary cb) :=
    isOraclePPT_macThenEncryptExtendCIAdversary hcbPoly
  have _ : IsOraclePPT encBool (macThenEncryptExtendCCAAdversary cb) :=
    isOraclePPT_macThenEncryptExtendCCAAdversary hcbPoly
  refine ⟨isQueryBounded_mteToCPAAdversary M ptLen ctBound advCPA 3 (ptLen 1) [] fun _ => by
      rw [GeneratorReindex.parameter_apply_of_strictMono hmono 1]
      exact hadvCPA,
    isQueryBounded_mteToMACForger E M ptLen ctBound advCI 3 1 [] hadvCI,
    isQueryBounded_mteCIToPrfDistinguisher M ptLen advCI 3 (ptLen 1) [] fun _ => by
      rw [GeneratorReindex.parameter_apply_of_strictMono hmono 1]
      exact hadvCI,
    fun hci => ?_,
    Game.IndistinguishableWithin.not_of_lt 1 2 (macThenEncryptExtendCCAAdversary cb)
      (isQueryBounded_macThenEncryptExtendCCAAdversary cb 1 []) ?_⟩
  · have hle := hci 1 1 (macThenEncryptExtendCIAdversary cb)
      (isQueryBounded_macThenEncryptExtendCIAdversary cb 1 [])
    dsimp only at hle
    rw [eval_ciOneTimeGame_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen cb 1
      (hcb 1)] at hle
    simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
    exact not_lt_of_ge hle (by norm_num)
  · rw [advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one E M ptLen hptLenPoly hmsgLen
      hpairLen cb le_rfl (hcb 1)]
    norm_num

end CslibFrontierTests.Crypto.ConcreteEncryptionCcaLor
