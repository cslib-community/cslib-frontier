/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.Concrete

/-!
# Checked tests for concrete LoR-CPA, HalfBlockPRP, and MAC-then-Encrypt bounds

Exercises the concrete security reductions, query-budget transfers, and tightness/malleability
attacks in:
* `CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete`
* `CslibFrontier.Crypto.Computational.Encryption.HalfBlockPRP.Concrete`
* `CslibFrontier.Crypto.Computational.Encryption.MACThenEncrypt.Concrete`
-/

public section

namespace Cslib.Tests.ConcreteEncryptionCcaLor

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section LoRCPAChecks

open Cslib.Crypto.Encryption

/-- `0`-query LoR-CPA adversaries attain zero distinguishing advantage on arbitrary schemes. -/
theorem lorCPA_zeroQueries_advantage_eq_zero {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adv : LoRAdversaryOf Msg) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt (fun _ => 0) adv false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt (fun _ => 0) adv true n)) = 0 :=
  le_antisymm
    (lorCPA_zeroQueries_indistinguishableWithin valid keyGen encrypt (fun _ => 0)
      (fun _ (_ : Unit) _ => True) (fun _ _ _ _ => rfl) n () adv trivial)
    zero_le

/-- `1`-query LoR-CPA advantage reduces identically to the single-challenge game at cut `0`. -/
theorem lorCPA_oneQuery_reduces {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adv : LoRAdversaryOf Msg) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (lorGameOn valid keyGen encrypt (fun _ => 1) adv false n))
      (ProbComp.eval (lorGameOn valid keyGen encrypt (fun _ => 1) adv true n)) =
      Game.advantage
        (ProbComp.eval (gameOn valid keyGen encrypt
          (lorToSingleAt valid encrypt (fun _ => 1) adv 0) false n))
        (ProbComp.eval (gameOn valid keyGen encrypt
          (lorToSingleAt valid encrypt (fun _ => 1) adv 0) true n)) :=
  advantage_lorGameOn_oneQuery_eq valid keyGen encrypt rfl adv

/-- Conditional `2 * (Q n + 1) * ε` transfer check over an arbitrary single-challenge bound. -/
theorem lorCPA_twoMul_transfer_check {Msg : Type} {ResourceS ResourceL : Type*}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (Q : ℕ → ℕ)
    {WithinS : ℕ → ResourceS → AdversaryOf Msg → Prop}
    {WithinL : ℕ → ResourceL → LoRAdversaryOf Msg → Prop}
    (mapRes : ℕ → ResourceL → ResourceS) {ε : ℕ → ResourceS → ℝ≥0}
    (hred : ∀ n r adv, WithinL n r adv →
      WithinS n (mapRes n r) (lorToSingle valid encrypt Q adv))
    (hsingle : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv false n))
      (fun adv n => ProbComp.eval (gameOn valid keyGen encrypt adv true n)) WithinS ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv false n))
      (fun adv n => ProbComp.eval (lorGameOn valid keyGen encrypt Q adv true n))
      WithinL (fun n r => 2 * ((Q n : ℝ≥0) + 1) * ε n (mapRes n r)) :=
  lorCPA_indistinguishableWithin_twoMul_of_reduction_le valid keyGen encrypt Q mapRes hred hsingle

/-- `leakyBitEncrypt 1` is `2⁻¹`-single-challenge indistinguishable, yet `lorAnyLeakAdversary`
attains exact `2`-query LoR-CPA advantage `3 / 4 > 2⁻¹` and refutes any PPT `2⁻¹` bound. -/
theorem leakyBitEncrypt_k1_q2_checks (n : ℕ) :
    Game.IndistinguishableWithin
      (fun adv m =>
        ProbComp.eval (gameOn (fun _ _ _ _ => true) leakyKeyGen (leakyBitEncrypt 1) adv false m))
      (fun adv m =>
        ProbComp.eval (gameOn (fun _ _ _ _ => true) leakyKeyGen (leakyBitEncrypt 1) adv true m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((2 : ℝ≥0) ^ 1)⁻¹) ∧
    IsPPTOn (encKeyedInput encBool) encBits
      (fun p => leakyBitEncrypt 1 p.1 p.2.1 p.2.2) ∧
    Game.advantage
      (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt 1) (fun _ => 2)
        lorAnyLeakAdversary false n))
      (ProbComp.eval (lorGame leakyKeyGen (leakyBitEncrypt 1) (fun _ => 2)
        lorAnyLeakAdversary true n)) = (3 / 4 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        (lorGame leakyKeyGen (leakyBitEncrypt 1) (fun _ => 2) adv false m))
      (fun adv m => ProbComp.eval
        (lorGame leakyKeyGen (leakyBitEncrypt 1) (fun _ => 2) adv true m))
      (fun _ (_ : Unit) adv => LoRAdversaryOf.IsPPT encBool adv) (fun _ _ => 2⁻¹) := by
  have h1 : (1 : ℝ≥0) - 2⁻¹ = 2⁻¹ :=
    NNReal.coe_injective (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]; norm_num)
  have h34 : (1 : ℝ≥0) - (1 - ((2 : ℝ≥0) ^ 1)⁻¹) ^ 2 = 3 / 4 := by
    rw [pow_one, h1]
    exact NNReal.coe_injective
      (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]; norm_num)
  refine ⟨leakyBitEncrypt_singleChallenge_indistinguishableWithin 1 (fun _ _ _ _ => true),
    isPPTOn_leakyBitEncrypt 1, ?_,
    not_lorCPA_leakyBitEncrypt_isPPT 1 (fun _ => 2) (fun _ _ => 2⁻¹) n ?_⟩
  · rw [advantage_lorGame_leakyBitEncrypt_eq 1 (fun _ => 2) n, h34]
  · rw [h34]
    norm_num

end LoRCPAChecks

section HalfBlockPRPChecks

/-- Ideal Strong-PRP CCA bound check at `Q = 2`, `n = 2` (`(2.choose 2) * 2⁻² + 2 * 2⁻⁴ = 3/8`). -/
theorem halfBlockCipher_ideal_q2_n2_bound (adv : CCAAdversary)
    (hw : Game.WithinQueries 2 2 adv) :
    Game.advantage
      (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary false adv) 2))
      (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) (ccaToStrongPRPAdversary true adv) 2)) ≤
      (3 / 8 : ℝ≥0) := by
  have h := halfBlockCipher_ideal_indistinguishableWithin 2 2 adv hw
  norm_num at h
  exact h

/-- Conditional Strong-PRP → IND-CCA2 `(WithinQueries ∧ IsOraclePPT)` transfer check. -/
theorem halfBlockCipher_conditional_cca_check (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) {ε : ℕ → ℕ → ℝ≥0}
    (hprp : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (F.strongPRPRealGame adv n))
      (fun adv n => ProbComp.eval (strongPRPIdealGame F.blockLen adv n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv) ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv)
      (fun n Q =>
        2 * ε n Q + (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ ^ 2) :=
  halfBlockCipher_cca_indistinguishableWithin_pptQueries_of_reduction_le F hblock hprp

/-- Unconditional `0`-query `encForgeGame` break and `2`/`3`-query nonce-collision CCA2 attacks on
`(F.halfBlockCipher hblock)` for any block cipher `F`. -/
theorem halfBlockCipher_attacks_check (F : BlockCipher)
    (hblock : ∀ n, F.blockLen n = 2 * n) :
    ProbOracleComp.IsQueryBounded (F.allOnesForger 1 []) 0 ∧
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).encForgeGame adv m))
      (fun m Q' adv => Game.WithinQueries m Q' adv ∧ IsOraclePPT encBits adv)
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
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
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv false m))
      (fun adv m => ProbComp.eval ((F.halfBlockCipher hblock).ccaGame adv true m))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv)
      (fun n _ => ((2 : ℝ≥0) ^ (n + 1))⁻¹) := by
  have h1 : (1 : ℝ≥0) - 2⁻¹ = 2⁻¹ :=
    NNReal.coe_injective (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]; norm_num)
  refine ⟨isQueryBounded_allOnesForger F 1 [],
    not_halfBlockCipher_encForge_succWithin_pptQueries F hblock (fun _ _ => 1 / 2) 1 0
      (by norm_num),
    halfBlockCipher_repeatNonce_twoQueries_eq F hblock (fun _ => 2) le_rfl rfl, ?_,
    not_halfBlockCipher_cca_indistinguishableWithin_pptQueries F hblock (q := fun _ => 2)
      (by fun_prop) (fun n _ => ((2 : ℝ≥0) ^ (n + 1))⁻¹) 1 le_rfl (by omega) ?_⟩
  · rw [advantage_ccaGame_halfBlockCipher_repeatNonceAdv F hblock (fun _ => 3) le_rfl (by omega),
      pow_one, h1]
    exact NNReal.coe_injective
      (by rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]; norm_num)
  · simp only [pow_one, h1]
    exact NNReal.coe_lt_coe.mp (by norm_num)

end HalfBlockPRPChecks

section MACThenEncryptChecks

/-- Conditional `IND-CPA`, `encForgeGame`, and PRF + birthday `ciGame` transfers for
`macThenEncrypt`. -/
theorem mte_conditional_transfers_check
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (M : MACScheme) (ptLen tagBound ctBound : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (htagBoundPoly : ComputableInPolyTime tagBound encUnary encUnary)
    (hctBoundPoly : ComputableInPolyTime ctBound encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (htagBound : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hctBound : ∀ n, (prfCipher family hpoly hlen).CiphertextLengthLE (ptLen n)
      (ctBound (ptLen n)))
    {εCPA εMAC εPRF εIdeal : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv false m))
      (fun adv m => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv true m))
      (fun m Q adv => Game.WithinQueries m Q adv ∧ IsOraclePPT encBool adv) εCPA)
    (hmac : Game.SuccWithin (fun f n => ProbComp.eval (M.eufCmaGame f n))
      (fun n Q f => Game.WithinQueries n Q f ∧ IsOraclePPT (encProd encBits encBits) f) εMAC)
    (hprf : Game.IndistinguishableWithin
      (fun d m => ProbComp.eval (prfRealGame id family d m))
      (fun d m => ProbComp.eval (prfIdealGame id id d m))
      (fun m Q d => Game.WithinQueries m Q d ∧ IsOraclePPT encBool d) εPRF)
    (hideal : Game.SuccWithin
      (fun adv n => (ProbComp.eval (M.keyGen n)).bind fun km =>
        (ProbOracleComp.runWith (mteForgetfulOracle M n (ptLen n) km) (adv n []) {}).bind
          (mteIdealFinal M n (ptLen n) km))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBits adv) εIdeal) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen).cpaGame
          adv false n))
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen).cpaGame
          adv true n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBool adv)
      (fun n Q => εCPA (ptLen n) Q) ∧
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen
          hpairLen).encForgeGame adv n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBits adv) εMAC ∧
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        ((macThenEncrypt (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen).ciGame
          adv n))
      (fun n Q adv => Game.WithinQueries n Q adv ∧ IsOraclePPT encBits adv)
      (fun n Q =>
        εPRF (ptLen n) (Q + 1) + (Q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ ptLen n)⁻¹ + εIdeal n Q) :=
  ⟨cpa_macThenEncrypt_indistinguishableWithin_pptQueries_of_reduction_le
      (prfCipher family hpoly hlen) M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound
      hctBoundPoly hctBound hcpa,
    encForge_macThenEncrypt_succWithin_pptQueries_of_reduction_le
      (prfCipher family hpoly hlen) M ptLen hptLenPoly hmsgLen hpairLen tagBound
      htagBoundPoly htagBound hmac,
    ci_macThenEncrypt_prfCipher_succWithin_pptQueries_le_freshPads_of_reduction_le family hpoly hlen
      M ptLen hptLenPoly hmono hmsgLen hpairLen hprf hideal⟩

/-- Unconditional query-preservation check (`Q → Q` for CPA/MAC, `Q → Q + 1` for CI→PRF) and
`1`-query CI + `2`-query `OneTimeINDCCA` breaks on `macThenEncrypt E.extendCipher M`. -/
theorem mte_extendCipher_attacks_check (E : SymmetricCipher) (M : MACScheme) (ptLen : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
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
      (fun m Q adv => Game.WithinQueries m Q adv ∧ IsOraclePPT encBits adv)
      (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          false m))
      (fun adv m => ProbComp.eval
        ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).ccaOneTimeGame adv
          true m))
      (fun m Q adv => Game.WithinQueries m Q adv ∧ IsOraclePPT encBool adv)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  obtain ⟨cb, hcbPoly, hcb⟩ :=
    (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).exists_ciphertext_length_bound_of_length_eq
  refine ⟨isQueryBounded_mteToCPAAdversary M ptLen ctBound advCPA 3 (ptLen 1) [] fun _ => by
      rw [GeneratorReindex.parameter_apply_of_strictMono hmono 1]
      exact hadvCPA,
    isQueryBounded_mteToMACForger E M ptLen ctBound advCI 3 1 [] hadvCI,
    isQueryBounded_mteCIToPrfDistinguisher M ptLen advCI 3 (ptLen 1) [] fun _ => by
      rw [GeneratorReindex.parameter_apply_of_strictMono hmono 1]
      exact hadvCI,
    not_macThenEncrypt_extendCipher_ciOneTime_succWithin_pptQueries E M ptLen hptLenPoly hmsgLen
      hpairLen hcbPoly (fun _ _ => 3 / 4) 1 (hcb 1) (by norm_num),
    not_macThenEncrypt_extendCipher_ccaOneTime_indistinguishableWithin_pptQueries E M ptLen
      hptLenPoly hmsgLen hpairLen hcbPoly (fun _ _ => 3 / 4) 1 le_rfl (hcb 1) (by norm_num)⟩

end MACThenEncryptChecks

end Cslib.Tests.ConcreteEncryptionCcaLor

end
