/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.ParityPrediction.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.Roulette.Concrete
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Checked tests for concrete MessageRecovery, ParityPrediction, RepeatingCiphertexts, and Roulette

Exercises concrete step helpers, concrete runtime realizations, concrete-to-asymptotic bridges,
and tight refutations across:

* `CslibFrontier.Crypto.Computational.Encryption.MessageRecovery.Concrete` (XOR OTP security and
  plaintext-plus-key-tag recovery attack on `4`-bit messages);
* `CslibFrontier.Crypto.Computational.Encryption.ParityPrediction.Concrete` (XOR OTP parity
  security and prepended-parity-bit attack on `3`-bit messages);
* `CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts.Concrete` (`2`-query
  `twoZeroRepeatAdversary` winning `repeatCiphertextGame` with probability `1` against a
  deterministic expanding OTP cipher, plus CPA `detCPAAdversary` refutation at `n = 1`);
* `CslibFrontier.Crypto.Computational.Encryption.Roulette.Concrete` (constant ideal ciphertext
  security vs. unary spin-leaking cipher achieving exact probability `36 / 37` and advantage
  `18 / 37`, refuting DEM security at `width := 8`).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteMsgRecParityRepeatRoulette

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.SymmetricCipher
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section MessageRecoveryAndParityTests

/-- XOR one-time pad over `BitString.listXor` at explicit key width `keyLen n`. -/
@[expose] noncomputable def otpEncrypt (keyLen : ℕ → ℕ) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun n k m => pure (BitString.listXor (keyLen n) [k, m])

private theorem demKeyGameOn_otp_zero (msgLen : ℕ → ℕ) (n : ℕ) (B : WordAdversary) :
    Game.advantage
      (ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        msgLen (otpEncrypt msgLen) B false n))
      (ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        msgLen (otpEncrypt msgLen) B true n)) = 0 := by
  have heq :
      ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        msgLen (otpEncrypt msgLen) B false n) =
      ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        msgLen (otpEncrypt msgLen) B true n) := by
    simp only [demKeyGameOn, otpEncrypt, BitString.eval_sampleList, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
    by_cases hv : (choice.1.1.length == msgLen n && choice.1.2.length == msgLen n) = true
    · simp only [hv, ↓reduceIte, Bool.false_eq_true, ChoiceOut.msg₀, ChoiceOut.msg₁, pure_bind]
      have hmap (m : List Bool) :
          ((BitString.uniformList (msgLen n)).bind fun a =>
            ProbComp.eval (B.guess n choice.2 (BitString.listXor (msgLen n) [a, m]))) =
          (BitString.uniformList (msgLen n)).bind fun ct =>
            ProbComp.eval (B.guess n choice.2 ct) := by
        conv_rhs => rw [← BitString.uniformList_map_listXor (msgLen n) m]
        rw [PMF.bind_map]
        rfl
      rw [hmap choice.1.1, hmap choice.1.2]
    · simp [hv, PMF.bind_const]
  rw [heq, Game.advantage_self]

/-- Positive concrete instantiation: XOR one-time pad has `Game.SuccWithin` bound `(2 ^ n)⁻¹` in
`messageRecoveryWordExperiment` (e.g. `1 / 16` at `n = 4`). -/
theorem otp_messageRecovery_succWithin :
    Game.SuccWithin
      (fun A n => ProbComp.eval (messageRecoveryWordExperiment id id (otpEncrypt id) A n))
      (fun _ (_ : Unit) A =>
        ∀ m ct mHat, mHat ∈ (ProbComp.eval (A m ct)).support → mHat.length = m)
      (fun n _ => (2 ^ n : ℝ≥0)⁻¹) := by
  have hdem :
      Game.IndistinguishableWithin
        (fun B n => ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == n && m₁.length == n) id (otpEncrypt id) B false n))
        (fun B n => ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == n && m₁.length == n) id (otpEncrypt id) B true n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ B _ => (demKeyGameOn_otp_zero id n B).le
  exact (messageRecoveryWord_succWithin_of_reduction_le id id (otpEncrypt id) hdem
    (fun _ _ => ()) (fun _ _ _ _ => trivial) (fun _ _ _ hlen => hlen)).mono
    fun _ _ => by simp

/-- Positive concrete instantiation: XOR one-time pad on `BitString (n + 1)` has
`parityWordAdvantage = 0` and `Game.SuccWithin` bound `1 / 2` in `parityWordExperiment`. -/
theorem otp_parity_succWithin :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (parityWordExperiment (fun k => k + 1) (fun k => k + 1)
          (otpEncrypt fun k => k + 1) A n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hdem :
      Game.IndistinguishableWithin
        (fun B n => ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == n + 1 && m₁.length == n + 1)
          (fun k => k + 1) (otpEncrypt fun k => k + 1) B false n))
        (fun B n => ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == n + 1 && m₁.length == n + 1)
          (fun k => k + 1) (otpEncrypt fun k => k + 1) B true n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ B _ => (demKeyGameOn_otp_zero (fun k => k + 1) n B).le
  exact (parityWord_succWithin_of_reduction_le (fun k => k + 1) (fun k => k + 1)
    (otpEncrypt fun k => k + 1) (fun n => by omega) hdem (fun _ _ => ())
    (fun _ _ _ _ => trivial)).mono fun _ _ => by simp

/-- Plaintext-plus-key-tag cipher `m ++ k` deterministically leaks `m` via padded prefix. -/
@[expose] def keyTagLeakEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun _ k m => pure (m ++ k)

/-- Fixed-length prefix decoder recovering `m` when `ct.length ≥ n` and padding to length `n`. -/
@[expose] def prefixDecoder : ℕ → List Bool → List Bool :=
  fun n ct => ct.take n ++ List.replicate (n - ct.length) false

private theorem prefixDecoder_length (n : ℕ) (ct : List Bool) :
    (prefixDecoder n ct).length = n := by
  simp only [prefixDecoder, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem isPPTOn_prefixDecoderAdversary :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun p => detRecoveryAdversary prefixDecoder p.1 p.2) := by
  refine isPPTOn_detRecoveryAdversary ?_
  have hpad : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (p.1 - p.2.length) false)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd _ _)))
  have htake : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take p.1)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.bitsAppend htake hpad

/-- Tight attack check at `n = 4`: `detRecoveryAdversary prefixDecoder` achieves exact success
probability `1`, advantage `15 / 16`, and refutes `Game.SuccWithin` and `demKeyGameOn`
`Game.IndistinguishableWithin` at error threshold `1 / 2`. -/
theorem keyTagLeak_attack_and_refutations :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment id id keyTagLeakEncrypt
      (detRecoveryAdversary prefixDecoder) 4)) = 1 ∧
    messageRecoveryWordAdvantage id id keyTagLeakEncrypt
      (detRecoveryAdversary prefixDecoder) 4 = (15 / 16 : ℝ≥0) ∧
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (messageRecoveryWordExperiment id id keyTagLeakEncrypt A m))
      (fun _ (_ : Unit) A =>
        IsPPTOn (encProd encUnary encBits) encBits (fun p => A p.1 p.2))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == m && m₁.length == m)
        id keyTagLeakEncrypt B false m))
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == m && m₁.length == m)
        id keyTagLeakEncrypt B true m))
      (fun _ (_ : Unit) B => AdversaryOf.IsPPT encBits B) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hrec : ∀ m, ∀ k ∈ (ProbComp.eval (BitString.sampleList (id m))).support,
      ∀ msg, msg.length = id m → ∀ ct ∈ (ProbComp.eval (keyTagLeakEncrypt m k msg)).support,
        prefixDecoder m ct = msg := by
    intro m k _ msg hmsg ct hct
    simp only [keyTagLeakEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    have hmsg' : msg.length = m := hmsg
    simp [prefixDecoder, hmsg', List.take_left' hmsg']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_messageRecoveryWordExperiment_detRecoveryAdversary id id
      keyTagLeakEncrypt prefixDecoder (hrec 4)
  · rw [messageRecoveryWordAdvantage_detRecoveryAdversary id id keyTagLeakEncrypt prefixDecoder
      (hrec 4)]
    have hle : (2 ^ (id 4) : ℝ≥0)⁻¹ ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    apply NNReal.eq
    rw [NNReal.coe_sub hle]
    norm_num
  · exact not_succWithin_messageRecoveryWord_of_recovery id id keyTagLeakEncrypt prefixDecoder
      (fun _ (_ : Unit) A =>
        IsPPTOn (encProd encUnary encBits) encBits (fun p => A p.1 p.2))
      (fun _ _ => (1 / 2 : ℝ≥0)) () (hrec 4) isPPTOn_prefixDecoderAdversary (by norm_num)
  · have hdemPPT : AdversaryOf.IsPPT encBits
        (messageRecoveryWordToDEMAdversary id (detRecoveryAdversary prefixDecoder)) :=
      isPPT_messageRecoveryWordToDEMAdversary ComputableInPolyTime.id'
        (by simpa using isPPTOn_prefixDecoderAdversary)
    have hle : (2 ^ (id 4) : ℝ≥0)⁻¹ ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hlt : ((1 / 2 : ℝ≥0)) < 1 - (2 ^ (id 4) : ℝ≥0)⁻¹ := by
      apply NNReal.coe_lt_coe.mp
      rw [NNReal.coe_sub hle]
      norm_num
    exact not_demKeyIndistinguishableWithin_of_recovery id id keyTagLeakEncrypt prefixDecoder
      (fun _ (_ : Unit) B => AdversaryOf.IsPPT encBits B) (fun _ _ => (1 / 2 : ℝ≥0))
      (n := 4) () hrec prefixDecoder_length hdemPPT hlt

/-- Parity-leaking one-time pad cipher: masks payload bits with `k` while prepending the raw
plaintext parity bit `BitString.wordParity m`. -/
@[expose] def prependParityEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  fun _ k m => pure (BitString.wordParity m :: List.zipWith xor m k)

/-- Tight parity-prediction attack check at `n = 3`: `headParityAdversary` achieves success
probability `1`, advantage `1 / 2`, refutes `Game.SuccWithin`, fair-coin indistinguishability,
and `demKeyGameOn` semantic security. -/
theorem prependParity_attack_and_refutations :
    Game.succProbability (ProbComp.eval (parityWordExperiment id id prependParityEncrypt
      headParityAdversary 3)) = 1 ∧
    parityWordAdvantage id id prependParityEncrypt headParityAdversary 3 = (1 / 2 : ℝ≥0) ∧
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (parityWordExperiment id id prependParityEncrypt A m))
      (Game.WithinTimeUpTo encBool (fun m => m + 1)) (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (parityWordExperiment id id prependParityEncrypt A m))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool (fun m => m + 1)) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == m && m₁.length == m)
        id prependParityEncrypt B false m))
      (fun B m => ProbComp.eval (demKeyGameOn
        (fun m _ m₀ m₁ => m₀.length == m && m₁.length == m)
        id prependParityEncrypt B true m))
      (fun _ (_ : Unit) B => AdversaryOf.IsPPT encBits B) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList (id 3))).support,
      ∀ m, m.length = id 3 → ∀ ct ∈ (ProbComp.eval (prependParityEncrypt 3 k m)).support,
        ct.headD false = BitString.wordParity m := by
    intro k _ m _ ct hct
    simp only [prependParityEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    rfl
  obtain ⟨B, _, hWithin⟩ := exists_withinTimeUpTo_headParityAdversary (fun m => m + 1)
    (PolynomiallyBounded.id.add (.const 1))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact succProbability_parityWordExperiment_parityPredictor id id prependParityEncrypt _ hpar
  · exact parityWordAdvantage_parityPredictor id id prependParityEncrypt _ hpar
  · exact not_succWithin_parityWord_of_predictor id id prependParityEncrypt _
      (Game.WithinTimeUpTo encBool (fun m => m + 1)) (fun _ _ => (3 / 4 : ℝ≥0)) (B 3)
      hpar (hWithin 3) (by norm_num)
  · exact not_indistinguishableWithin_fairCoin_parityWord_of_predictor id id prependParityEncrypt _
      (Game.WithinTimeUpTo encBool (fun m => m + 1)) (fun _ _ => (1 / 4 : ℝ≥0)) (B 3)
      hpar (hWithin 3) (by norm_num)
  · have hdemPPT : AdversaryOf.IsPPT encBits
        (parityWordToDEMAdversary id (parityPredictor fun _ ct => ct.headD false)) :=
      isPPT_parityWordToDEMAdversary ComputableInPolyTime.id' isPPTOn_headParityAdversary
    exact not_demKeyIndistinguishableWithin_of_predictor id id prependParityEncrypt _
      (fun _ (_ : Unit) B => AdversaryOf.IsPPT encBits B) (fun _ _ => (1 / 2 : ℝ≥0))
      (n := 3) (by decide) () hpar hdemPPT (by norm_num)

end MessageRecoveryAndParityTests

section RepeatingCiphertextsConcreteTests

/-- Deterministic expanding one-time pad cipher prepending a `true` header bit. -/
@[expose] noncomputable def taggedOtpCipher : SymmetricCipher where
  keyGen := BitString.sampleList
  encrypt _ k msg := pure (true :: List.zipWith xor msg k)
  decrypt _ k ct := some (List.zipWith xor ct.tail k)
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    rw [BitString.eval_sampleList] at hk
    have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    congr 1
    exact List.ext_getElem (by simp [hmsg, hkLen]) fun i _ _ => by simp

/-- Query-bounded and `(t, q)` refutations on `taggedOtpCipher` via `twoZeroRepeatAdversary`
(`q = 2`, exact success probability `1`) and `detCPAAdversary` at `n = 1`. -/
theorem taggedOtpCipher_repeat_and_cpa_refutations :
    Game.succProbability (taggedOtpCipher.repeatCiphertextGame twoZeroRepeatAdversary 2) = 1 ∧
    ¬ Game.SuccWithin (taggedOtpCipher.repeatCiphertextGame (α := Unit))
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (taggedOtpCipher.repeatCiphertextGame (α := Unit))
      (Game.WithinTimeAndQueries (encFinEnum Unit)) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (taggedOtpCipher.cpaGame B false m))
      (fun B m => ProbComp.eval (taggedOtpCipher.cpaGame B true m))
      (Game.WithinTimeAndQueries encBool) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hdet (n : ℕ) : ∀ k ∈ (ProbComp.eval (taggedOtpCipher.keyGen n)).support,
      ∃ c, ProbComp.eval (taggedOtpCipher.encrypt n k (List.replicate n false)) = PMF.pure c :=
    fun k _ => ⟨_, rfl⟩
  have hctBound : taggedOtpCipher.CiphertextLengthLE 1 2 := by
    intro k hk msg hmsg ct hct
    dsimp only [taggedOtpCipher] at hk hct
    rw [BitString.eval_sampleList] at hk
    have hkLen := BitString.length_of_mem_support_uniformList hk
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    simp [hmsg, hkLen]
  obtain ⟨T, _, hTQ⟩ := exists_withinTimeAndQueries_twoZeroRepeatAdversary
  have hdetPPT : IsOraclePPT encBool (detCPAAdversary fun n => n + 1) :=
    isOraclePPT_detCPAAdversary (by fun_prop)
  obtain ⟨Tcpa, Qcpa, _, _, hcpaT, hcpaQ⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hdetPPT
  have hcpaWithin : Game.WithinTimeAndQueries encBool 1 (Tcpa 1 0, Qcpa 1 0)
      (detCPAAdversary fun n => n + 1) :=
    ⟨Game.withinOracleTime_iff.mpr ⟨Tcpa, le_rfl, hcpaT⟩, hcpaQ 1 []⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_repeatCiphertextGame_twoZeroRepeatAdversary taggedOtpCipher 2 (hdet 2)
  · exact not_succWithin_repeatCiphertextGame_of_deterministic taggedOtpCipher
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) 2 (hdet 2)
      (withinQueries_twoZeroRepeatAdversary 2 le_rfl) (by norm_num)
  · exact not_succWithin_repeatCiphertextGame_of_deterministic taggedOtpCipher
      (Game.WithinTimeAndQueries (encFinEnum Unit)) (fun _ _ => (1 / 2 : ℝ≥0)) (T 2, 2)
      (hdet 2) (hTQ 2) (by norm_num)
  · exact not_cpaIndistinguishableWithin_of_deterministic taggedOtpCipher (fun n => n + 1)
      (Game.WithinTimeAndQueries encBool) (fun _ _ => (1 / 2 : ℝ≥0)) (n := 1) le_rfl
      (Tcpa 1 0, Qcpa 1 0) hctBound (hdet 1) hcpaWithin (by norm_num)

end RepeatingCiphertextsConcreteTests

section RouletteConcreteTests

/-- Ideal spin-independent sampler encrypting every roulette pocket identically as a uniform
`6`-bit word. -/
@[expose] noncomputable def constIdealEncrypt :
    ℕ → List Bool → Fin 37 → ProbComp (List Bool) :=
  fun _ _ _ => BitString.sampleList 6

/-- Positive concrete instantiation: constant spin-independent encryption gives
`rouletteDEMAdvantage ≤ 74 / 2 ^ width n` and winning probability `≤ 74 / 2 ^ width n + 18 / 37`. -/
theorem constIdeal_rouletteDEM_succWithin (width : ℕ → ℕ) :
    Game.SuccWithin
      (fun A n => ProbComp.eval (rouletteDEMExperiment id constIdealEncrypt A n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (74 : ℝ≥0) / 2 ^ width n + (18 / 37 : ℝ≥0)) := by
  have hdem :
      Game.IndistinguishableWithin
        (fun B n => ProbComp.eval (demKeyGame id constIdealEncrypt B false n))
        (fun B n => ProbComp.eval (demKeyGame id constIdealEncrypt B true n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro n _ B _
    dsimp only
    have heq : ProbComp.eval (demKeyGame id constIdealEncrypt B false n) =
        ProbComp.eval (demKeyGame id constIdealEncrypt B true n) := by
      simp [demKeyGame, demKeyGameOn, constIdealEncrypt]
    rw [heq, Game.advantage_self]
  exact (rouletteDEM_succWithin_of_reduction_le width id constIdealEncrypt hdem
    (fun _ _ => ()) (fun _ _ _ _ => trivial)).mono fun _ _ => by simp

/-- Unary length-leaking cipher encoding the spin `r : Fin 37` directly as `encUnary r.val`. -/
@[expose] def spinUnaryEncrypt : ℕ → List Bool → Fin 37 → ProbComp (List Bool) :=
  fun _ _ r => pure (encUnary r.val)

/-- Wheel-spin decoder extracting `ct.length % 37`. -/
@[expose] def spinUnaryDecoder : ℕ → List Bool → Fin 37 :=
  fun _ ct => ⟨ct.length % 37, Nat.mod_lt _ (by decide)⟩

/-- Tight spin-recovery attack check on `spinUnaryEncrypt`: achieves exact winning probability
`36 / 37`, advantage `18 / 37`, refutes `Game.SuccWithin`, and refutes `demKeyGame`
`Game.IndistinguishableWithin` at `width := 8` and threshold `1 / 8`. -/
theorem spinUnary_attack_and_refutations :
    Game.succProbability (ProbComp.eval
      (rouletteDEMExperiment id spinUnaryEncrypt (spinBetAdversary spinUnaryDecoder) 1)) =
      (36 / 37 : ℝ≥0) ∧
    rouletteDEMAdvantage id spinUnaryEncrypt (spinBetAdversary spinUnaryDecoder) 1 =
      (18 / 37 : ℝ≥0) ∧
    ¬ Game.SuccWithin
      (fun A m => ProbComp.eval (rouletteDEMExperiment id spinUnaryEncrypt A m))
      (fun _ (_ : Unit) A => Probability.IsPPT (encFinite RouletteBet) A)
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun B m => ProbComp.eval (demKeyGame id spinUnaryEncrypt B false m))
      (fun B m => ProbComp.eval (demKeyGame id spinUnaryEncrypt B true m))
      (fun _ (_ : Unit) B => AdversaryOf.IsPPT (encFinite (Fin 37)) B)
      (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hspin (n : ℕ) : ∀ k ∈ (ProbComp.eval (BitString.sampleList (id n))).support,
      ∀ s : Fin 37, ∀ ct ∈ (ProbComp.eval (spinUnaryEncrypt n k s)).support,
        spinUnaryDecoder n ct = s := by
    intro k _ s ct hct
    simp only [spinUnaryEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    apply Fin.ext
    simp only [spinUnaryDecoder, encUnary_apply, List.length_replicate]
    exact Nat.mod_eq_of_lt s.isLt
  have hdecPPT : ComputableInPolyTime (fun p : ℕ × List Bool => spinUnaryDecoder p.1 p.2)
      (encProd encUnary encBits) (encFinite (Fin 37)) :=
    (ComputableInPolyTime.unary_finMod (by decide : 0 < 37) (encFinite (Fin 37))).comp
      (ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd _ _))
  have hbetPPT : Probability.IsPPT (encFinite RouletteBet) (spinBetAdversary spinUnaryDecoder) :=
    isPPT_spinBetAdversary (encIndex := encFinite (Fin 37)) hdecPPT
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_rouletteDEMExperiment_spinBetAdversary id spinUnaryEncrypt
      spinUnaryDecoder (hspin 1)
  · exact rouletteDEMAdvantage_spinBetAdversary id spinUnaryEncrypt spinUnaryDecoder (hspin 1)
  · exact not_succWithin_rouletteDEM_of_spinRecovery id spinUnaryEncrypt spinUnaryDecoder
      (fun _ (_ : Unit) A => Probability.IsPPT (encFinite RouletteBet) A)
      (fun _ _ => (1 / 2 : ℝ≥0)) (n := 1) () (hspin 1) hbetPPT (by norm_num)
  · have hdemPPT : AdversaryOf.IsPPT (encFinite (Fin 37))
        (rouletteToDEMAdversary (fun _ => 8) (spinBetAdversary spinUnaryDecoder)) :=
      isPPT_rouletteToDEMAdversary (ComputableInPolyTime.const 8) hbetPPT
    exact not_demKeyIndistinguishableWithin_of_spinRecovery (fun _ => 8) id spinUnaryEncrypt
      spinUnaryDecoder (fun _ (_ : Unit) B => AdversaryOf.IsPPT (encFinite (Fin 37)) B)
      (fun _ _ => (1 / 8 : ℝ≥0)) (n := 1) () (hspin 1) hdemPPT (by norm_num)

end RouletteConcreteTests

end CslibFrontierTests.Crypto.ConcreteMsgRecParityRepeatRoulette
