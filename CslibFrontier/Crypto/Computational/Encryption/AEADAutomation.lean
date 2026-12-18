/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.AEADAutomation.Init
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.CCAToCPA
public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections

/-!
# Automation Spine for Symmetric Authenticated Encryption and Encrypt-then-MAC

This module registers the `aead_simps` simplification set and `scoped grind` /
`scoped grind_pattern` automation rules in `namespace Cslib.Crypto.SymmetricCipher` covering
symmetric ciphers, adaptive and one-time IND-CPA, ciphertext integrity, plaintext integrity
(`EncForge`), authenticated encryption, IND-CCA, and Encrypt-then-MAC reductions.

## Main simplification set

* `aead_simps`: domain `simp` attribute (declared in `AEADAutomation.Init`) collecting confluent
  normal-form rewrites for `SymmetricCipher.decryptChecked`, `SymmetricCipher.decrypt`,
  `SymmetricCipher.AuthenticatedEncryption`, `SymmetricCipher.OneTimeAuthenticatedEncryption`,
  `blockPairValid`, `symmetricCPAReplyOn`, `encryptThenMAC`, CPA/CI/CCA query-limiting and
  channel-forwarding reductions, and `otpLinearHashCipher`.

## Main results

* `Cslib.Crypto.SymmetricCipher.decryptChecked_encrypt`,
  `Cslib.Crypto.SymmetricCipher.decryptChecked_eq_none_of_ctSpace_eq_false`: completeness and
  ciphertext-space rejection for length-checked decryption.
* `Cslib.Crypto.SymmetricCipher.CiphertextLength.le`,
  `Cslib.Crypto.SymmetricCipher.CiphertextLengthLE.mono`: monotonicity bridges for ciphertext
  length bounds.
* `Cslib.Crypto.SymmetricCipher.authenticatedEncryption_iff`,
  `Cslib.Crypto.SymmetricCipher.oneTimeAuthenticatedEncryption_iff`: conjunction normal forms for
  multi-query and one-time authenticated encryption.
* `Cslib.Crypto.blockPairValid_iff`, `Cslib.Crypto.blockPairValid_self`,
  `Cslib.Crypto.symmetricCPAReplyOn_encProd`, `Cslib.Crypto.symmetricCPAReplyOn_of_invalid`:
  pair-framing and admissibility normal forms for `symmetricCPAReplyOn`.
* `Cslib.Crypto.encryptThenMAC_decrypt_pair`,
  `Cslib.Crypto.encryptThenMAC_decrypt_of_valid`,
  `Cslib.Crypto.encryptThenMAC_decrypt_of_verify_false`,
  `Cslib.Crypto.encryptThenMAC_decrypt_of_unframed`,
  `Cslib.Crypto.encryptThenMAC_ctSpace_pair`: framed decryption and ciphertext-space normal forms
  for `encryptThenMAC`.
* `Cslib.Crypto.SymmetricCipher.coe_succProbability_encForgeGame_le_ciGame`,
  `Cslib.Crypto.coe_succProbability_encForgeGame_encryptThenMAC_le`,
  `Cslib.Crypto.coe_advantage_ccaGame_encryptThenMAC_le`,
  `Cslib.Crypto.coe_otpLinearHashCipher_oneTimeCI_le`: real-valued coercions of concrete AEAD
  bounds for `grind` linear arithmetic.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Symmetric Cipher Decryption, Length Bounds, and Security Predicates -/

namespace SymmetricCipher

attribute [aead_simps, scoped grind =]
  decrypt_eq_none_of_ctSpace_eq_false
  decryptChecked_filter_length

scoped grind_pattern decrypt_encrypt => self.decrypt n k ct, self.encrypt n k msg
scoped grind_pattern decryptChecked_length_eq => E.decryptChecked κ k c, m.length

/-- Every ciphertext produced by `E.encrypt` on an `n`-bit message under a supported secret key
passes `E.decryptChecked n k` and recovers `some msg`. -/
theorem decryptChecked_encrypt (E : SymmetricCipher) {n : ℕ} {k msg ct : List Bool}
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval (E.encrypt n k msg)).support) :
    E.decryptChecked n k ct = some msg := by
  simp only [decryptChecked, E.decrypt_encrypt n k hk msg hmsg ct hct, hmsg, beq_self_eq_true,
    Option.filter_some, ↓reduceIte]

scoped grind_pattern decryptChecked_encrypt => E.decryptChecked n k ct, E.encrypt n k msg

/-- Length-checked decryption rejects every word outside `E.ctSpace`. -/
@[aead_simps, scoped grind =]
theorem decryptChecked_eq_none_of_ctSpace_eq_false (E : SymmetricCipher) (n : ℕ) (k ct : List Bool)
    (h : E.ctSpace n ct = false) :
    E.decryptChecked n k ct = none := by
  simp only [decryptChecked, E.decrypt_eq_none_of_ctSpace_eq_false n k ct h, Option.filter_none]

/-- Exact ciphertext length `E.CiphertextLength n len` implies the upper bound
`E.CiphertextLengthLE n len`. -/
theorem CiphertextLength.le {E : SymmetricCipher} {n len : ℕ}
    (h : E.CiphertextLength n len) :
    E.CiphertextLengthLE n len :=
  fun k hk msg hmsg ct hct => (h k hk msg hmsg ct hct).le

scoped grind_pattern CiphertextLength.le => E.CiphertextLength n len

/-- `CiphertextLengthLE` is monotone in the length bound. -/
theorem CiphertextLengthLE.mono {E : SymmetricCipher} {n b₁ b₂ : ℕ}
    (h : E.CiphertextLengthLE n b₁) (hle : b₁ ≤ b₂) :
    E.CiphertextLengthLE n b₂ :=
  fun k hk msg hmsg ct hct => (h k hk msg hmsg ct hct).trans hle

scoped grind_pattern CiphertextLengthLE.mono => E.CiphertextLengthLE n b₁, E.CiphertextLengthLE n b₂

/-- Unfolding characterization of multi-query `AuthenticatedEncryption`. -/
@[aead_simps, scoped grind =]
theorem authenticatedEncryption_iff (E : SymmetricCipher) :
    E.AuthenticatedEncryption ↔ E.INDCPA ∧ E.CiphertextIntegrity :=
  Iff.rfl

/-- Unfolding characterization of one-time `OneTimeAuthenticatedEncryption`. -/
@[aead_simps, scoped grind =]
theorem oneTimeAuthenticatedEncryption_iff (E : SymmetricCipher) :
    E.OneTimeAuthenticatedEncryption ↔ E.OneTimeINDCPA ∧ E.OneTimeCiphertextIntegrity :=
  Iff.rfl

end SymmetricCipher

/-! ### Pair-Framing Normal Forms for `symmetricCPAReplyOn` and `encryptThenMAC` -/

/-- Boolean characterization of `blockPairValid`. -/
@[aead_simps]
theorem blockPairValid_iff (n : ℕ) (m₀ m₁ : List Bool) :
    blockPairValid n m₀ m₁ = true ↔ m₀.length = m₁.length ∧ m₀.length % n = 0 := by
  simp only [blockPairValid, Bool.and_eq_true, beq_iff_eq]

/-- Any message whose length is a multiple of `n` forms a valid identical challenge pair under
`blockPairValid n`. -/
@[aead_simps]
theorem blockPairValid_self (n : ℕ) (m : List Bool) (hm : m.length % n = 0) :
    blockPairValid n m m = true := by
  simp only [blockPairValid, beq_self_eq_true, hm, Bool.and_self]

/-- Evaluating `symmetricCPAReplyOn` on a canonically framed message pair eliminates pair-decoding
boilerplate (`undelimit` and `dropDelimited`). -/
@[aead_simps]
theorem symmetricCPAReplyOn_encProd (valid : ℕ → List Bool → List Bool → Bool)
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) (k : List Bool)
    (bit : Bool) (m₀ m₁ : List Bool) :
    symmetricCPAReplyOn valid encrypt n k bit ((), encProd encBits encBits (m₀, m₁)) =
      if valid n m₀ m₁ then encrypt n k (if bit then m₁ else m₀) else pure [] := by
  simp only [symmetricCPAReplyOn, undelimit_encProd_encBits, dropDelimited_encProd_encBits]

/-- `symmetricCPAReplyOn` returns `pure []` whenever the decoded message pair fails `valid`. -/
@[aead_simps]
theorem symmetricCPAReplyOn_of_invalid (valid : ℕ → List Bool → List Bool → Bool)
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)) (n : ℕ) (k : List Bool)
    (bit : Bool) (req : List Bool)
    (h : valid n (undelimit req) (dropDelimited req) = false) :
    symmetricCPAReplyOn valid encrypt n k bit ((), req) = pure [] := by
  simp only [symmetricCPAReplyOn, h, Bool.false_eq_true, ↓reduceIte]

/-- Decrypting a canonically framed `(c, tag)` ciphertext under a canonically framed `(ke, km)` key
in `encryptThenMAC` reduces directly to the ciphertext-length check, MAC verification, and inner
decryption. -/
@[aead_simps]
theorem encryptThenMAC_decrypt_pair (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (n : ℕ) (ke km c tag : List Bool) :
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, tag)) =
      if (c.length == M.msgLen n) && M.verify km c tag then E.decrypt n ke c else none := by
  simp only [encryptThenMAC, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    beq_self_eq_true, Bool.true_and]

/-- Framed `encryptThenMAC` decryption succeeds and returns `E.decrypt n ke c` whenever `c` has
length `M.msgLen n` and `M.verify km c tag = true`. -/
theorem encryptThenMAC_decrypt_of_valid (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) {n : ℕ} {ke km c tag : List Bool}
    (hc : c.length = M.msgLen n) (hver : M.verify km c tag = true) :
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, tag)) =
      E.decrypt n ke c := by
  simp only [encryptThenMAC_decrypt_pair, hc, beq_self_eq_true, hver, Bool.and_self, ↓reduceIte]

/-- Framed `encryptThenMAC` decryption rejects whenever MAC verification returns `false`. -/
theorem encryptThenMAC_decrypt_of_verify_false (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) {n : ℕ} {ke km c tag : List Bool}
    (hver : M.verify km c tag = false) :
    (encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km))
        (encProd encBits encBits (c, tag)) =
      none := by
  simp only [encryptThenMAC_decrypt_pair, hver, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `encryptThenMAC` decryption rejects any ciphertext that is not canonically pair-framed. -/
@[aead_simps]
theorem encryptThenMAC_decrypt_of_unframed (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (n : ℕ) (k ct : List Bool)
    (h : encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct) :
    (encryptThenMAC E M hctLen).decrypt n k ct = none := by
  simp only [encryptThenMAC, beq_false_of_ne h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Ciphertext-space membership of a canonically framed `(c, tag)` pair in `encryptThenMAC`. -/
@[aead_simps]
theorem encryptThenMAC_ctSpace_pair (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (n : ℕ) (c tag : List Bool) :
    (encryptThenMAC E M hctLen).ctSpace n (encProd encBits encBits (c, tag)) =
      ((c.length == M.msgLen n) && E.ctSpace n c) := by
  simp only [encryptThenMAC, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    beq_self_eq_true, Bool.true_and]

/-! ### Real-Valued Concrete Bound Bridges -/

namespace SymmetricCipher

/-- Real-valued form of `succProbability_encForgeGame_le_ciGame` for `grind` linear arithmetic. -/
theorem coe_succProbability_encForgeGame_le_ciGame (E : SymmetricCipher)
    (adversary : CIAdversary) (n : ℕ) :
    (Game.succProbability (ProbComp.eval (E.encForgeGame adversary n)) : ℝ) ≤
      Game.succProbability (ProbComp.eval (E.ciGame adversary n)) :=
  NNReal.coe_le_coe.mpr (E.succProbability_encForgeGame_le_ciGame adversary n)

end SymmetricCipher

/-- Real-valued form of `succProbability_encForgeGame_encryptThenMAC_le` for `grind` linear
arithmetic. -/
theorem coe_succProbability_encForgeGame_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (tagBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ)
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n) :
    (Game.succProbability
        (ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame adversary n)) : ℝ) ≤
      Game.succProbability
        (ProbComp.eval (M.eufCmaGame (etmToMACForger E M tagBound adversary) n)) :=
  NNReal.coe_le_coe.mpr
    (succProbability_encForgeGame_encryptThenMAC_le E M hctLen tagBound adversary n htagBound)

/-- Real-valued form of `advantage_ccaGame_encryptThenMAC_le` for `grind` linear arithmetic. -/
theorem coe_advantage_ccaGame_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (ctBound tagBound : ℕ → ℕ)
    (adv : CCAAdversary) (n qd : ℕ)
    (hctBound : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hqd : SymmetricCipher.IsDecryptionQueryBounded (adv n []) qd) :
    (Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
        (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            false n))
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            true n)) : ℝ) +
      4 * (qd : ℝ) *
        (Game.succProbability
          (ProbComp.eval
            (M.sufCmaGame
              (etmToMACForger E M tagBound
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adv)) n)) :
            ℝ) := by
  have h := NNReal.coe_le_coe.mpr
    (advantage_ccaGame_encryptThenMAC_le E M hctLen ctBound tagBound adv n qd hctBound htagBound
      hqd)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] using h

/-- Real-valued form of `otpLinearHashCipher_oneTimeCI_le` for `grind` linear arithmetic. -/
theorem coe_otpLinearHashCipher_oneTimeCI_le (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary)
    (adversary : CIAdversary) (n : ℕ) :
    (Game.succProbability
        (ProbComp.eval ((otpLinearHashCipher tagLen htag).ciOneTimeGame adversary n)) : ℝ) ≤
      ((2 : ℝ) ^ tagLen n)⁻¹ := by
  have h := NNReal.coe_le_coe.mpr (otpLinearHashCipher_oneTimeCI_le tagLen htag adversary n)
  simpa only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] using h

/-! ### Domain `aead_simps` Reduction Equations and Scoped `grind` Rules -/

namespace SymmetricCipher

attribute [aead_simps, scoped grind =]
  eval_cpaGame_cpaLimitToOneQuery
  eval_ciGame_ciLimitToOneQuery
  eval_ccaGame_ccaLimitToOneEncryptionQuery
  eval_ccaGame_cpaToCCAAdversary
  eval_cpaGame_ccaToCPAAdversary
  eval_cpaOneTimeGame_ccaToCPAAdversary
  _root_.Cslib.Crypto.advantage_cpaGame_encryptThenMAC_eq
  _root_.Cslib.Crypto.advantage_cpaOneTimeGame_encryptThenMAC_eq
  _root_.Cslib.Crypto.otpLinearHashCipher_oneTimeCPA_zero

attribute [aead_simps]
  ne_eq
  not_false_eq_true

attribute [scoped grind =]
  _root_.Cslib.Crypto.blockPairValid_iff
  _root_.Cslib.Crypto.blockPairValid_self
  _root_.Cslib.Crypto.symmetricCPAReplyOn_encProd
  _root_.Cslib.Crypto.symmetricCPAReplyOn_of_invalid
  _root_.Cslib.Crypto.encryptThenMAC_decrypt_pair
  _root_.Cslib.Crypto.encryptThenMAC_decrypt_of_unframed
  _root_.Cslib.Crypto.encryptThenMAC_ctSpace_pair

/-! #### Exact Distribution Reduction Patterns -/

scoped grind_pattern _root_.Cslib.Crypto.succProbability_ciGame_encryptThenMAC_eq =>
  (encryptThenMAC E M hctLen).ciGame adversary n,
  M.sufCmaGame (etmToMACForger E M tagBound adversary) n

scoped grind_pattern _root_.Cslib.Crypto.succProbability_ciOneTimeGame_encryptThenMAC_eq =>
  (encryptThenMAC E M hctLen).ciOneTimeGame adversary n,
  M.sufOneTimeGame (etmToOneTimeMACForger E M tagBound adversary) n

scoped grind_pattern _root_.Cslib.Crypto.eval_cpaGame_etmToCPAAdversary =>
  E.cpaGame (etmToCPAAdversary M adversary) bit n,
  (encryptThenMAC E M hctLen).cpaGame adversary bit n

scoped grind_pattern _root_.Cslib.Crypto.eval_cpaOneTimeGame_etmToOneTimeCPAAdversary =>
  E.cpaOneTimeGame (etmToOneTimeCPAAdversary M adversary) bit n,
  (encryptThenMAC E M hctLen).cpaOneTimeGame adversary bit n

/-! #### Security-Notion Implication Lattice -/

scoped grind_pattern INDCPA.oneTimeINDCPA => E.INDCPA
scoped grind_pattern CiphertextIntegrity.oneTimeCiphertextIntegrity => E.CiphertextIntegrity
scoped grind_pattern CiphertextIntegrity.encForge => E.CiphertextIntegrity
scoped grind_pattern AuthenticatedEncryption.oneTimeAuthenticatedEncryption =>
  E.AuthenticatedEncryption
scoped grind_pattern AuthenticatedEncryption.indcca => E.AuthenticatedEncryption
scoped grind_pattern OneTimeAuthenticatedEncryption.oneTimeINDCCA =>
  E.OneTimeAuthenticatedEncryption
scoped grind_pattern INDCCA.indcpa => E.INDCCA
scoped grind_pattern INDCCA.oneTimeINDCCA => E.INDCCA
scoped grind_pattern INDCCA.ciphertextIntegrity => E.INDCCA, E.EncForge
scoped grind_pattern INDCCA.authenticatedEncryption => E.INDCCA, E.EncForge

scoped grind_pattern _root_.Cslib.Crypto.ciphertextIntegrity_encryptThenMAC =>
  (encryptThenMAC E M hctLen).CiphertextIntegrity
scoped grind_pattern _root_.Cslib.Crypto.indcpa_encryptThenMAC =>
  (encryptThenMAC E M hctLen).INDCPA
scoped grind_pattern _root_.Cslib.Crypto.authenticatedEncryption_encryptThenMAC =>
  (encryptThenMAC E M hctLen).AuthenticatedEncryption
scoped grind_pattern _root_.Cslib.Crypto.indcca_encryptThenMAC =>
  (encryptThenMAC E M hctLen).INDCCA
scoped grind_pattern _root_.Cslib.Crypto.oneTimeCiphertextIntegrity_encryptThenMAC =>
  (encryptThenMAC E M hctLen).OneTimeCiphertextIntegrity
scoped grind_pattern _root_.Cslib.Crypto.oneTimeINDCPA_encryptThenMAC =>
  (encryptThenMAC E M hctLen).OneTimeINDCPA
scoped grind_pattern _root_.Cslib.Crypto.oneTimeAuthenticatedEncryption_encryptThenMAC =>
  (encryptThenMAC E M hctLen).OneTimeAuthenticatedEncryption
scoped grind_pattern _root_.Cslib.Crypto.oneTimeINDCCA_encryptThenMAC =>
  (encryptThenMAC E M hctLen).OneTimeINDCCA
scoped grind_pattern _root_.Cslib.Crypto.encForge_encryptThenMAC =>
  (encryptThenMAC E M hctLen).EncForge
scoped grind_pattern _root_.Cslib.Crypto.otpLinearHashCipher_oneTimeINDCPA =>
  (otpLinearHashCipher tagLen htag).OneTimeINDCPA

/-! #### Query-Budget Preservation Patterns -/

scoped grind_pattern isEncryptionQueryBounded_of_isQueryBounded =>
  IsEncryptionQueryBounded program Q
scoped grind_pattern isDecryptionQueryBounded_of_isQueryBounded =>
  IsDecryptionQueryBounded program Q
scoped grind_pattern _root_.Cslib.Crypto.aeWithinQueries_of_withinQueries =>
  AEWithinQueries n (q, q) adversary
scoped grind_pattern isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded =>
  (ccaToCPAAdversary ctBound adversary n aux).IsQueryBounded Qe
scoped grind_pattern isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded =>
  (ccaToCIAtIndexAdversary ctBound j bit adversary n aux).IsQueryBounded Qe
scoped grind_pattern isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded =>
  (ccaToCIAdversary ctBound Qd bit adversary n aux).IsQueryBounded Qe
scoped grind_pattern isQueryBounded_ccaToCIHiddenBitAdversary_of_isEncryptionQueryBounded =>
  (ccaToCIHiddenBitAdversary ctBound Qd adversary n aux).IsQueryBounded Qe
scoped grind_pattern _root_.Cslib.Crypto.isQueryBounded_etmToMACForger =>
  (etmToMACForger E M tagBound adversary n aux).IsQueryBounded Q
scoped grind_pattern _root_.Cslib.Crypto.isQueryBounded_etmToOneTimeMACForger =>
  (etmToOneTimeMACForger E M tagBound adversary n aux).IsQueryBounded Q
scoped grind_pattern _root_.Cslib.Crypto.isQueryBounded_etmToCPAAdversary =>
  (etmToCPAAdversary M adversary n aux).IsQueryBounded Q
scoped grind_pattern _root_.Cslib.Crypto.isQueryBounded_etmToOneTimeCPAAdversary =>
  (etmToOneTimeCPAAdversary M adversary n aux).IsQueryBounded Q
scoped grind_pattern _root_.Cslib.Crypto.isQueryBounded_cpaToPrfDistinguisher =>
  (cpaToPrfDistinguisher adversary bit n aux).IsQueryBounded Q

/-! #### Concrete Advantage and Forgery Bound Patterns -/

scoped grind_pattern succProbability_encForgeGame_le_ciGame =>
  Game.succProbability (ProbComp.eval (E.encForgeGame adversary n))
scoped grind_pattern coe_succProbability_encForgeGame_le_ciGame =>
  (Game.succProbability (ProbComp.eval (E.encForgeGame adversary n)) : ℝ)
scoped grind_pattern _root_.Cslib.Crypto.succProbability_encForgeGame_encryptThenMAC_le =>
  Game.succProbability (ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame adversary n)),
  M.eufCmaGame (etmToMACForger E M tagBound adversary) n
scoped grind_pattern _root_.Cslib.Crypto.coe_succProbability_encForgeGame_encryptThenMAC_le =>
  (Game.succProbability
    (ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame adversary n)) : ℝ),
  M.eufCmaGame (etmToMACForger E M tagBound adversary) n
scoped grind_pattern succProbability_ciGame_le_encForge_add_indcca =>
  (Game.succProbability (ProbComp.eval (E.ciGame adversary n)) : ℝ),
  ciToCCAAdversary ctBound Q adversary
scoped grind_pattern advantage_ccaGame_le_two_mul =>
  (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
    (ProbComp.eval (E.ccaGame adversary true n)) : ℝ),
  ccaToCIHiddenBitAdversary ctBound Qd adversary
scoped grind_pattern advantage_ccaOneTimeGame_le_two_mul =>
  (Game.advantage (ProbComp.eval (E.ccaOneTimeGame adversary false n))
    (ProbComp.eval (E.ccaOneTimeGame adversary true n)) : ℝ),
  ccaToCIHiddenBitAdversary ctBound Qd adversary
scoped grind_pattern _root_.Cslib.Crypto.advantage_ccaGame_encryptThenMAC_le =>
  Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
    (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)),
  etmToMACForger E M tagBound (ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adv),
  IsDecryptionQueryBounded (adv n []) qd
scoped grind_pattern _root_.Cslib.Crypto.coe_advantage_ccaGame_encryptThenMAC_le =>
  (Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
    (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) : ℝ),
  etmToMACForger E M tagBound (ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adv),
  IsDecryptionQueryBounded (adv n []) qd
scoped grind_pattern _root_.Cslib.Crypto.otpLinearHashCipher_oneTimeCI_le =>
  Game.succProbability (ProbComp.eval ((otpLinearHashCipher tagLen htag).ciOneTimeGame adversary n))
scoped grind_pattern _root_.Cslib.Crypto.coe_otpLinearHashCipher_oneTimeCI_le =>
  (Game.succProbability
    (ProbComp.eval ((otpLinearHashCipher tagLen htag).ciOneTimeGame adversary n)) : ℝ)

end SymmetricCipher

end Cslib.Crypto
