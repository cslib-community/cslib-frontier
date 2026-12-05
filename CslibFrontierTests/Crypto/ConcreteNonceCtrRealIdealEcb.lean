/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.Encryption.NonceCTR.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE.Concrete
import CslibFrontier.Crypto.Computational.Encryption.ECB.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Checked finite instantiations for NonceCTR, RealIdealAE, and ECB concrete security

Exercises concrete query-budget bounds, forward and backward `Game.IndistinguishableWithin`
transfers, `Qd ≤ 1` lossless bounds, and explicit distinguisher refutations for
`CslibFrontier.Crypto.Computational.Encryption.NonceCTR.Concrete`,
`CslibFrontier.Crypto.Computational.Encryption.RealIdealAE.Concrete`, and
`CslibFrontier.Crypto.Computational.Encryption.ECB.Concrete` on finite concrete instances, with
zero `False` or refutable premises.
-/

namespace Cslib.Tests.ConcreteNonceCtrRealIdealEcb

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. NonceCTR concrete security and counter-overlap attack -/

/-- Bitwise XOR block family (`query.length = key.length →
    (xorFamily key query).length = key.length`). -/
def xorFamily (key query : List Bool) : List Bool :=
  List.zipWith Bool.xor key query

theorem xorFamily_length_eq (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

/-- Trivial `0`-query CPA adversary returning `false`. -/
def zeroQueryCPAAdv : OracleDistinguisher :=
  fun _ _ => pure false

/-- `1`-query CPA adversary querying one `1`-bit message pair with a `1`-bit nonce. -/
def oneQueryCPAAdv : OracleDistinguisher :=
  fun _ _ => do
    let _ ← List.take 1 <$> ProbOracleComp.query
      ((), delimit [false] ++ delimit [true] ++ [false])
    pure false

theorem ctrKeystreamQueries_isQueryBounded_three :
    (ctrKeystreamQueries 4 [false, false, false, false] 3).IsQueryBounded 3 :=
  isQueryBounded_ctrKeystreamQueries 4 [false, false, false, false] 3

theorem oneQueryCPAAdv_toPRF_isQueryBounded :
    (nonceCTRToPRF (fun _ => 1) oneQueryCPAAdv 2 []).IsQueryBounded 7 := by
  have hq : (oneQueryCPAAdv 2 []).IsQueryBounded 1 :=
    (OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      fun _ => .pure _ 0)
  have hlen : (oneQueryCPAAdv 2 []).QueriesSatisfy fun req => req.2.length ≤ 7 := by
    dsimp only [oneQueryCPAAdv]
    refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) ?_ fun _ => .pure _ 0
    rw [OracleComp.isCostBounded_map_iff]
    refine (OracleComp.IsCostBounded.liftBind_iff).mpr ⟨?_, fun _ => .pure _ _⟩
    simp only [List.length_append, length_delimit, List.length_singleton, Sum.elim_inr]
    split_ifs <;> omega
  simpa using isQueryBounded_nonceCTRToPRF (fun _ => 1) hq hlen

theorem unscaledNonceCTRAdversary_within_pptQueries_two :
    NonceCTRWithinPPTQueries 2 (2, 20) unscaledNonceCTRAdversary :=
  ⟨isOraclePPT_unscaledNonceCTRAdversary,
    NonceCTRWithinQueries.mono (r₁ := (2, 20)) le_rfl le_rfl
      ⟨isQueryBounded_unscaledNonceCTRAdversary 2,
        queriesSatisfy_unscaledNonceCTRAdversary 2⟩⟩

theorem unscaledNonceCTRCipher_refuted_pptQueries :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher xorFamily m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) false))
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher xorFamily m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) true))
      NonceCTRWithinPPTQueries (fun _ _ => 1 / 2) :=
  not_indistinguishableWithin_unscaledNonceCTRCipher_pptQueries xorFamily xorFamily_length_eq
    (2, 20) 2 (by omega) le_rfl le_rfl (by norm_num)

theorem nonceCTR_concrete_transfer_trivialSingleton :
    Game.IndistinguishableWithin
      (fun (adversary : OracleDistinguisher) n =>
        ProbComp.eval ((nonceCTRCipher xorFamily n (id n)).cpaExperiment
          (BitString.sampleList n) (nonceCTRValid id n) (nonceCTRValidNonce id n)
          (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun (adversary : OracleDistinguisher) n =>
        ProbComp.eval ((nonceCTRCipher xorFamily n (id n)).cpaExperiment
          (BitString.sampleList n) (nonceCTRValid id n) (nonceCTRValidNonce id n)
          (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 2) := by
  have hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id xorFamily adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  exact nonceCTR_indistinguishableWithin_of_reduction_le xorFamily xorFamily_length_eq id
    (fun _ => le_rfl) hPRF (fun _ _ => ()) (fun _ _ _ _ => trivial) fun _ _ => by norm_num

/-! ### 2. RealIdealAE concrete security and `1`-query attacks -/

/-- Transparent plaintext-echo symmetric cipher (used to test concrete `RealIdealAE` bounds and
attacks). -/
noncomputable def echoSymmetricCipher : SymmetricCipher where
  keyGen := BitString.sampleList
  encrypt := fun _ _ msg => pure msg
  decrypt := fun n _ ct => if ct.length == n then some ct else none
  keyGen_ppt := by fun_prop
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := fun n _ _ msg hmsg ct hct => by
    have hct' : ct = msg := by simpa using hct
    subst hct'
    simp [hmsg]

theorem aeForgeAdversary_echo_queries (n : ℕ) :
    SymmetricCipher.IsEncryptionQueryBounded
        (aeForgeAdversary (fun m => List.replicate m true) n []) 0 ∧
      SymmetricCipher.IsDecryptionQueryBounded
        (aeForgeAdversary (fun m => List.replicate m true) n []) 1 :=
  ⟨isEncryptionQueryBounded_aeForgeAdversary _ n, isDecryptionQueryBounded_aeForgeAdversary _ n⟩

theorem aeForgeAdversary_echo_ppt :
    IsOraclePPT encBool (aeForgeAdversary fun m => List.replicate m true) :=
  isOraclePPT_aeForgeAdversary (by fun_prop)

theorem echoSymmetricCipher_refuted_by_forge :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (echoSymmetricCipher.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (echoSymmetricCipher.aeIdealGame adversary m))
      AEWithinQueries (fun _ _ => 1 / 2) :=
  not_realIdealAE_indistinguishableWithin_queries_of_forge echoSymmetricCipher
    (fun m => List.replicate m true) (0, 1) 2 (by omega)
    (fun k _ => by simp [echoSymmetricCipher]) (by norm_num)

theorem echoSymmetricCipher_refuted_by_encryptCheck :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (echoSymmetricCipher.aeRealGame adversary m))
      (fun adversary m => ProbComp.eval (echoSymmetricCipher.aeIdealGame adversary m))
      AEWithinQueries (fun _ _ => 1 / 2) :=
  not_realIdealAE_indistinguishableWithin_queries_of_encryptCheck echoSymmetricCipher
    (fun m => m) (fun m => List.replicate m true) (fun m reply => reply == List.replicate m true)
    (1, 0) 2 (by omega) (by simp)
    (fun k _ ct hct => by
      have hct' : ct = List.replicate 2 true := by simpa [echoSymmetricCipher] using hct
      subst hct'
      simp)
    (fun k _ ct hct => by
      have hct' : ct = List.replicate 2 false := by simpa [echoSymmetricCipher] using hct
      subst hct'
      simp)
    (by norm_num)

theorem echoSymmetricCipher_le_one_transfer_and_backward :
    (Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.aeIdealGame adversary n))
      (fun n q adversary => AEWithinQueries n (q, 1) adversary) (fun _ _ => 2)) ∧
    (Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.ccaGame adversary true n))
      (fun n q adversary => AEWithinQueries n (q, 1) adversary) (fun _ _ => 4)) := by
  have hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.ccaGame adversary true n))
      AEWithinQueries (fun _ _ => 1) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  have hCI : Game.SuccWithin
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.ciGame adversary n))
      Game.WithinQueries (fun _ _ => 1) :=
    fun _ _ _ _ => Game.succProbability_le_one _
  have hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (echoSymmetricCipher.aeIdealGame adversary n))
      AEWithinQueries (fun _ _ => 1) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  refine ⟨?_, ?_⟩
  · simpa [show (1 : ℝ≥0) + 1 = 2 by norm_num] using
      realIdealAE_indistinguishableWithin_queries_le_one echoSymmetricCipher hCCA hCI
  · simpa [show (2 : ℝ≥0) + 2 = 4 by norm_num] using
      cca_indistinguishableWithin_queries_le_one echoSymmetricCipher hAE

/-! ### 3. ECB concrete security and two-block attack -/

/-- Identity block cipher (`encrypt = decrypt = id`), used to test concrete ECB query bounds and
the two-block attack. -/
def idBlockCipher : BlockCipher where
  keyLen := id
  blockLen := id
  keyLen_polyTime := by fun_prop
  blockLen_polyTime := by fun_prop
  encrypt := fun _ _ block => block
  decrypt := fun _ _ block => block
  encrypt_polyTime := by fun_prop
  decrypt_polyTime := by fun_prop
  length_encrypt := fun _ _ _ _ hb => hb
  length_decrypt := fun _ _ _ _ hb => hb
  decrypt_encrypt := fun _ _ _ _ _ => rfl
  encrypt_decrypt := fun _ _ _ _ _ => rfl

theorem idBlockCipher_oneBlock_prpQueries (A : Encryption.AdversaryOf (List Bool)) (n : ℕ) :
    (idBlockCipher.ecbToPrpDistinguisher (fun _ => 1) A n []).IsQueryBounded 1 :=
  idBlockCipher.isQueryBounded_ecbToPrpDistinguisher_one A n []

theorem idBlockCipher_oneBlock_transfer :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn
        (idBlockCipher.ecbAdmissible (fun _ => 1))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A false n))
      (fun A n => ProbComp.eval (Encryption.demKeyGameOn
        (idBlockCipher.ecbAdmissible (fun _ => 1))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 2) := by
  have hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (idBlockCipher.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame idBlockCipher.blockLen adversary n))
      Game.WithinQueries (fun _ _ => 1) :=
    fun _ _ _ _ => Game.advantage_le_one _ _
  simpa using idBlockCipher.ecb_oneBlock_indistinguishableWithin_queries hPRP

theorem idBlockCipher_ecb_refuted_ppt :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (idBlockCipher.ecbAdmissible (fun _ => 2))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (idBlockCipher.ecbAdmissible (fun _ => 2))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A true m))
      BlockCipher.ECBWithinPPT (fun _ _ => 1 / 2) :=
  idBlockCipher.not_ecb_indistinguishableWithin_ppt (fun _ => 2) 1 (by omega)
    (by simp [idBlockCipher]) (by norm_num)

end Cslib.Tests.ConcreteNonceCtrRealIdealEcb
