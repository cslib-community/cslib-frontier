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

* NonceCTR: a one-query, one-block CPA adversary lies in `NonceCTRWithinQueries n (1, 1)` at
  every `n`, and the counter-overlap attack refutes error `1 / 2` for unscaled counter mode.
* RealIdealAE: the query budget of `cpaToAEAdversary` on the same CPA adversary.
* ECB: the two-block attack refutes error `1 / 2` for the identity block cipher.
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

/-- One CPA query on the one-block message pair `(0ⁿ, 1ⁿ)` with empty nonce. -/
private def oneBlockCPAAdv : OracleDistinguisher :=
  fun n _ => do
    let _ ← ProbOracleComp.query (NonceCipher.unitCPACodec.encodeQuery
      (⟨List.replicate n false, List.replicate n true⟩, (), []))
    pure false

private theorem isQueryBounded_oneBlockCPAAdv (n : ℕ) : (oneBlockCPAAdv n []).IsQueryBounded 1 :=
  OracleComp.IsCostBounded.bind (n := 1) (m := 0) (ProbOracleComp.IsQueryBounded.query _)
    fun _ => .pure _ 0

/-- At every parameter `n`, the adversary is in the budget of one query of one `n`-bit block. -/
example (n : ℕ) : NonceCTRWithinQueries n (1, 1) oneBlockCPAAdv := by
  refine ⟨isQueryBounded_oneBlockCPAAdv n, OracleComp.QueriesSatisfy.bind
    (ProbOracleComp.QueriesSatisfy.query ?_) fun _ => .pure _⟩
  intro pair d nonce h
  rw [OracleCodec.decodeQuery_encodeQuery] at h
  cases h
  simp only [List.length_replicate]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.div_self hn]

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
  Game.IndistinguishableWithin.not_of_lt 2 () _ rfl ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
    (advantage_cpaExperiment_unscaledNonceCTRAdversary xorFamily_length_eq (by omega)).symm)

/-! ### 2. RealIdealAE -/

example : AEWithinQueries 2 (1, 0) (SymmetricCipher.cpaToAEAdversary id false oneBlockCPAAdv) :=
  aeWithinQueries_cpaToAEAdversary id false (isQueryBounded_oneBlockCPAAdv 2)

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

example :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (idBlockCipher.ecbAdmissible (fun _ => 2))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (idBlockCipher.ecbAdmissible (fun _ => 2))
        idBlockCipher.keyLen idBlockCipher.ecbEncrypt A true m))
      (fun _ (_ : Unit) A => A = idBlockCipher.ecbTwoBlockAdversary) (fun _ _ => 1 / 2) :=
  Game.IndistinguishableWithin.not_of_lt 1 () _ rfl ((by norm_num : (1 / 2 : ℝ≥0) < 1).trans_eq
    (idBlockCipher.advantage_demKeyGameOn_ecbTwoBlockAdversary (ℓ := fun _ => 2) (by omega)
      (by simp [idBlockCipher])).symm)

end Cslib.Tests.ConcreteNonceCtrRealIdealEcb
