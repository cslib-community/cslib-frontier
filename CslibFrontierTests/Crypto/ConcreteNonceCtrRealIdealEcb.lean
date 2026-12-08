/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.ECB.Concrete
import CslibFrontier.Crypto.Computational.Encryption.NonceCTR.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE.Concrete

/-!
# Checked instances for concrete NonceCTR, RealIdealAE, and ECB security

* NonceCTR: the reduction's query count on a one-block, one-query CPA adversary, and the
  counter-overlap refutation of unscaled counter mode below error `1 / 2`.
* RealIdealAE: the query budget of `cpaToAEAdversary` on the same CPA adversary.
* ECB: the reduction's query count at one block, and the two-block refutation below error `1 / 2`
  for the identity block cipher.
-/

set_option linter.privateModule false

namespace Cslib.Tests.ConcreteNonceCtrRealIdealEcb

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. NonceCTR -/

/-- Bitwise XOR block family. -/
private def xorFamily (key query : List Bool) : List Bool :=
  List.zipWith Bool.xor key query

private theorem xorFamily_length_eq (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

/-- One CPA query on the one-bit message pair `([false], [true])` with nonce `[false]`. -/
private def oneQueryCPAAdv : OracleDistinguisher :=
  fun _ _ => do
    let _ ← List.take 1 <$> ProbOracleComp.query
      ((), delimit [false] ++ delimit [true] ++ [false])
    pure false

private theorem isQueryBounded_oneQueryCPAAdv (n : ℕ) : (oneQueryCPAAdv n []).IsQueryBounded 1 :=
  OracleComp.IsCostBounded.bind (n := 1) (m := 0)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    fun _ => .pure _ 0

private theorem decodeQuery_oneQueryCPAAdv :
    NonceCipher.unitCPACodec.decodeQuery ((), delimit [false] ++ delimit [true] ++ [false]) =
      some (⟨[false], [true]⟩, (), [false]) := by
  rfl

/-- At `n = 1`, the one-block CPA adversary yields a one-query PRF distinguisher. -/
example : (nonceCTRToPRF (fun _ => 1) oneQueryCPAAdv 1 []).IsQueryBounded 1 := by
  have hblocks : (oneQueryCPAAdv 1 []).QueriesSatisfy fun request => ∀ pair d nonce,
      NonceCipher.unitCPACodec.decodeQuery request = some (pair, d, nonce) →
        pair.msg₀.length / 1 ≤ 1 := by
    refine OracleComp.QueriesSatisfy.bind ?_ fun _ => .pure _
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_)
    intro pair d nonce h
    rw [decodeQuery_oneQueryCPAAdv] at h
    cases h
    decide
  simpa using isQueryBounded_nonceCTRToPRF (fun _ => 1) (isQueryBounded_oneQueryCPAAdv 1) hblocks

example :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher xorFamily m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) false))
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher xorFamily m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) true))
      (fun _ (_ : Unit) adversary => adversary = unscaledNonceCTRAdversary)
      (fun _ _ => 1 / 2) :=
  not_indistinguishableWithin_unscaledNonceCTRCipher xorFamily xorFamily_length_eq () 2
    (by omega) rfl (by norm_num)

/-! ### 2. RealIdealAE -/

example : AEWithinQueries 2 (1, 0) (SymmetricCipher.cpaToAEAdversary id false oneQueryCPAAdv) :=
  aeWithinQueries_cpaToAEAdversary id false (isQueryBounded_oneQueryCPAAdv 2)

/-! ### 3. ECB -/

/-- Identity block cipher (`encrypt = decrypt = id`). -/
private def idBlockCipher : BlockCipher where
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

example (A : Encryption.AdversaryOf (List Bool)) (n : ℕ) :
    (idBlockCipher.ecbToPrpDistinguisher (fun _ => 1) A n []).IsQueryBounded 1 :=
  idBlockCipher.isQueryBounded_ecbToPrpDistinguisher (fun _ => 1) A n []

example :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (idBlockCipher.ecbAdmissible (fun _ => 2))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (idBlockCipher.ecbAdmissible (fun _ => 2))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A true m))
      (fun _ (_ : Unit) A => A = idBlockCipher.ecbTwoBlockAdversary) (fun _ _ => 1 / 2) :=
  idBlockCipher.not_ecb_indistinguishableWithin_of_twoBlock (fun _ => 2) () 1 (by omega)
    (by simp [idBlockCipher]) rfl (by norm_num)

end Cslib.Tests.ConcreteNonceCtrRealIdealEcb
