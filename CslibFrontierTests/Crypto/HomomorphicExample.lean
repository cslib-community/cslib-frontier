/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Homomorphic.Efficiency
import CslibFrontier.Crypto.Computational.Homomorphic.BitEncryption.Concrete
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime

/-!
An explicitly insecure bit-encryption example checks the refresh construction. A ciphertext has
a masked message bit and a tag. Fresh encryption always sets the tag to `false`, while evaluation
always sets it to `true` and deliberately returns a wrong answer on evaluated inputs.
Thus evaluation outputs lie outside every fresh-encryption support.
The public key reveals the masking bit; no security claim is made for this test scheme.
-/

namespace CslibFrontierTests.HomomorphicExample

open Cslib Cslib.Circuits Cslib.Crypto.Homomorphic Cslib.Probability Turing.MultiTapeTM

def decode (key ciphertext : List Bool) : Bool :=
  ciphertext.getD 0 false ^^ key.getD 0 false

def evaluatedBit (pk : List Bool) (C : Σ n, Circuit Boolean.signature n 1)
    (inputs : List (List Bool)) : Bool :=
  if inputs.any (fun c => c.getD 1 false) then false
  else C.2.eval Boolean.interpretation (BitString.ofList C.1 (inputs.map (decode pk))) 0

noncomputable def tagged : Scheme where
  keyGen _ := (fun b : Bool => ([b], [b])) <$> ProbComp.uniform Bool
  encrypt _ pk b := pure [b ^^ pk.getD 0 false, false]
  decrypt _ := decode
  evaluate _ pk C inputs := pure
    [evaluatedBit pk C inputs ^^ pk.getD 0 false, true]
  permitted _ _ := True

theorem decode_encrypt (pk : List Bool) (b tag : Bool) :
    decode pk [b ^^ pk.getD 0 false, tag] = b := by
  change ((b ^^ pk.getD 0 false) ^^ pk.getD 0 false) = b
  cases b <;> cases pk.getD 0 false <;> rfl

theorem decode_fresh {n : ℕ} {pk bits : List Bool} {inputs : List (List Bool)}
    (h : tagged.FreshInputs n pk bits inputs) : inputs.map (decode pk) = bits := by
  induction h with
  | nil => rfl
  | @cons b c bits inputs hc _ ih =>
    have heq : c = [b ^^ pk.getD 0 false, false] := by simpa [tagged] using hc
    subst c
    simp only [List.map_cons, decode_encrypt, ih]

theorem tags_fresh {n : ℕ} {pk bits : List Bool} {inputs : List (List Bool)}
    (h : tagged.FreshInputs n pk bits inputs) :
    inputs.any (fun c => c.getD 1 false) = false := by
  induction h with
  | nil => rfl
  | @cons b c bits inputs hc _ ih =>
    have heq : c = [b ^^ pk.getD 0 false, false] := by simpa [tagged] using hc
    subst c
    change inputs.any (fun c => c.getD 1 false) = false
    exact ih

theorem keys_supported (n : ℕ) (keys : List Bool × List Bool) :
    keys ∈ (ProbComp.eval (tagged.keyGen n)).support ↔
      ∃ b : Bool, keys = ([b], [b]) := by
  have h : (0 : ENNReal) ≠ 2⁻¹ := (ENNReal.inv_ne_zero.mpr (by norm_num)).symm
  simp [tagged, eq_comm, h]

theorem tagged_correct : tagged.Correct where
  decrypt_encrypt n keys hkeys b c hc := by
    obtain ⟨k, rfl⟩ := (keys_supported n keys).1 hkeys
    have hc' : c = [b ^^ k, false] := by simpa [tagged] using hc
    subst c
    exact decode_encrypt [k] b false
  decrypt_evaluate n keys hkeys C _ bits inputs _ hfresh c hc := by
    obtain ⟨k, rfl⟩ := (keys_supported n keys).1 hkeys
    have hc' : c = [evaluatedBit [k] C inputs ^^ k, true] := by
      simpa [tagged] using hc
    subst c
    change decode [k] [evaluatedBit [k] C inputs ^^ k, true] = _
    exact (decode_encrypt [k] (evaluatedBit [k] C inputs) true).trans (by
      simp only [evaluatedBit, tags_fresh hfresh, Bool.false_eq_true, ite_false,
        decode_fresh hfresh])

theorem tagged_width : tagged.FixedWidth (fun _ => 1) (fun _ => 2) where
  secret_length n keys hkeys := by
    obtain ⟨k, rfl⟩ := (keys_supported n keys).1 hkeys
    rfl
  encrypt_length n keys _ b c hc := by
    have hc' : c = [b ^^ keys.1.getD 0 false, false] := by simpa [tagged] using hc
    simp [hc']
  evaluate_length n keys _ C _ bits inputs _ _ c hc := by
    have hc' : c = [evaluatedBit keys.1 C inputs ^^ keys.1.getD 0 false, true] := by
      simpa [tagged] using hc
    simp [hc']

def xorCircuit : Circuit Boolean.signature 3 1 :=
  (Circuit.oneGate (σ := Boolean.signature) .and id).comp
    ((Circuit.oneGate (σ := Boolean.signature) .or ![0, 1]).append
      ((Circuit.oneGate (σ := Boolean.signature) .not (fun _ => 0)).comp
        (Circuit.oneGate (σ := Boolean.signature) .and ![0, 1])))

theorem eval_xorCircuit (x : Fin 3 → Bool) :
    xorCircuit.eval Boolean.interpretation x 0 = (x 1 ^^ x 0) := by
  change ((x 0 || x 1) && !(x 0 && x 1)) = (x 1 ^^ x 0)
  cases x 0 <;> cases x 1 <;> rfl

def decryptionCircuits : DecryptionCircuits tagged (fun _ => 1) (fun _ => 2) where
  circuit _ := xorCircuit
  correct n sk c hsk hc := by
    rw [eval_xorCircuit]
    rcases sk with _ | ⟨s, sk⟩
    · simp at hsk
    rcases sk with _ | ⟨s', sk⟩
    · cases c with
      | nil => simp at hc
      | cons b rest => rfl
    · simp at hsk

theorem tagged_bootstrappable : Scheme.Bootstrappable decryptionCircuits where
  decrypt_mem _ := trivial
  nand_mem _ := trivial

theorem decode_poly : ComputableInPolyTime
    (fun p : List Bool × List Bool => decode p.1 p.2) (encProd encBits encBits) encBool := by
  unfold decode
  fun_prop

theorem evaluatedBit_poly : ComputableInPolyTime
    (fun p : List Bool × (Σ n, Circuit Boolean.signature n 1) × List (List Bool) =>
      evaluatedBit p.1 p.2.1 p.2.2)
    (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))) encBool := by
  have hdecoded : ComputableInPolyTime
      (fun p : List Bool × (Σ n, Circuit Boolean.signature n 1) × List (List Bool) =>
        p.2.2.map (decode p.1))
      (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))) encBits := by
    apply ComputableInPolyTime.mapToBitsWithInput
    · fun_prop
    · exact decode_poly.comp (show ComputableInPolyTime
        (fun p : (List Bool × (Σ n, Circuit Boolean.signature n 1) × List (List Bool)) ×
          List Bool => (p.1.1, p.2))
        (encProd (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))) encBits)
        (encProd encBits encBits) by fun_prop)
  have heval : ComputableInPolyTime
      (fun p : List Bool × (Σ n, Circuit Boolean.signature n 1) × List (List Bool) =>
        p.2.1.2.eval Boolean.interpretation (BitString.ofList p.2.1.1 (p.2.2.map (decode p.1))) 0)
      (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))) encBool :=
    Boolean.computableInPolyTime_evalCircuit (by fun_prop) hdecoded
  unfold evaluatedBit
  fun_prop

theorem encrypt_ppt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => tagged.encrypt p.1 p.2.1 p.2.2) := by
  apply ComputableInPolyTime.isPPTOn
  change ComputableInPolyTime
    (fun p : ℕ × List Bool × Bool => [p.2.2 ^^ p.2.1.getD 0 false, false]) _ _
  fun_prop

theorem evaluate_ppt : IsPPTOn
    (encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
    encBits (fun p => tagged.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  apply ComputableInPolyTime.isPPTOn
  change ComputableInPolyTime
    (fun p : ℕ × List Bool × (Σ n, Circuit Boolean.signature n 1) × List (List Bool) =>
      [evaluatedBit p.2.1 p.2.2.1 p.2.2.2 ^^ p.2.1.getD 0 false, true]) _ _
  have heval := evaluatedBit_poly.comp
    (ComputableInPolyTime.snd encUnary
      (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits))))
  fun_prop

theorem circuits_poly : ComputableInPolyTime
    (fun n => (⟨_, decryptionCircuits.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1) :=
  ComputableInPolyTime.const
    (⟨3, xorCircuit⟩ : Σ n, Circuit Boolean.signature n 1)

-- The key sampler is one fair bit followed by finite deterministic processing.
theorem keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) tagged.keyGen :=
  (isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite _)

section BitEncryptionConcreteTests

open Cslib.Crypto Cslib.Crypto.Homomorphic.Scheme Cslib.Probability.ControlTime
open Encryption
open scoped NNReal

-- 1. Concrete `< 1` regimes and threshold sharpness on explicit parameters.
example :
    bitEncryptZeroError 4 2 (1 / 16 : ℝ≥0) < 1 ∧
      bitEncryptWordError 4 3 (1 / 32 : ℝ≥0) < 1 ∧
      1 ≤ bitEncryptWordError 4 1 (1 / 32 : ℝ≥0) ∧
      1 ≤ bitEncryptZeroError 4 1 (1 / 8 : ℝ≥0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bitEncryptZeroError_lt_one (by decide) (by norm_num)
  · exact bitEncryptWordError_lt_one (by decide) (by norm_num)
  · exact one_le_bitEncryptWordError_of_attempts_le_one (by decide) 4 (1 / 32)
  · exact one_le_bitEncryptZeroError_of_half_le_one_attempt (by norm_num)

-- 2. Hybrid game endpoints, `encBitEncryptInput`, and bounded-word admissibility on `tagged`.
example :
    encBitEncryptInput = encProd encUnary (encProd encBits encBool) ∧
      validWordBound (fun _ => 2) 1 [] [true, false] [] = true ∧
      validWordBound (fun _ => 2) 1 [] [true, false, true] [] = false ∧
      ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => validWordBound (fun _ => 2) n pk m₀ m₁)
        (encChallengePairInput encBits) encBool ∧
      ProbComp.eval
          (encryptBitsHybridGameOn (validWordBound (fun _ => 2)) tagged
            clearBitZeroAdversary 0 1) =
        ProbComp.eval
          (encryptBitsZeroGameOn (validWordBound (fun _ => 2)) tagged
            clearBitZeroAdversary false 1) ∧
      ProbComp.eval
          (encryptBitsHybridGameOn (validWordBound (fun _ => 2)) tagged
            clearBitZeroAdversary 2 1) =
        ProbComp.eval
          (encryptBitsZeroGameOn (validWordBound (fun _ => 2)) tagged
            clearBitZeroAdversary true 1) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact computableInPolyTime_validWordBound (ComputableInPolyTime.const 2)
  · exact eval_encryptBitsHybridGameOn_zero (validWordBound (fun _ => 2)) tagged
      clearBitZeroAdversary 1
  · refine eval_encryptBitsHybridGameOn_of_le (validWordBound (fun _ => 2)) tagged
      clearBitZeroAdversary (fun _ _ m₀ _ hv => ?_) le_rfl
    simpa only [validWordBound, decide_eq_true_eq] using hv

-- 3. Splice reduction, message swapping, and PPT/finite-control lifts on `tagged`.
example :
    (spliceBitAdversary (validWordBound (fun _ => 2)) tagged (fun _ => 2) (fun _ => 2)
        clearBitZeroAdversary).IsPPT ∧
      (swapWordControlProfile 1 1 2 2 ⟨⟨1, 1, fun _ => 1⟩, ⟨1, 1, fun _ => 1⟩⟩).guess =
        ⟨1, 1, fun _ => 1⟩ ∧
      (∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
        ∀ n A B, WithinStageControl encBits n B A →
          WithinStageControl encBool n (spliceBitControlProfile kC sC cC dC kG sG cG dG B)
            (spliceBitAdversary (validWordBound (fun _ => 2)) tagged (fun _ => 2) (fun _ => 2)
              A)) ∧
      (∃ kS sS cS dS : ℕ, 1 ≤ cS ∧ 1 ≤ dS ∧
        ∀ n A B, WithinStageControl encBits n B A →
          WithinStageControl encBits n (swapWordControlProfile kS sS cS dS B)
            (swapWordMessages A)) ∧
      Encryption.advantage
          (encryptBitsZeroGameOn (validWordBound (fun _ => 2)) tagged clearBitZeroAdversary) 1 ≤
        2 * Encryption.advantage (Encryption.game tagged.keyGen tagged.encrypt
          (spliceBitAdversary (validWordBound (fun _ => 2)) tagged (fun _ => 2) (fun _ => 2)
            clearBitZeroAdversary)) 1 + ((2 : ℝ≥0) ^ 2)⁻¹ := by
  have hv := computableInPolyTime_validWordBound (ComputableInPolyTime.const 2)
  have hc : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    ComputableInPolyTime.const 2
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · exact isPPT_spliceBitAdversary hv encrypt_ppt hc hc isPPT_clearBitZeroAdversary
  · exact exists_withinStageControl_spliceBitAdversary hv encrypt_ppt hc hc
  · exact exists_withinStageControl_swapWordMessages
  · exact advantage_encryptBitsZeroGameOn_le (validWordBound (fun _ => 2)) tagged
      (fun _ => 2) (fun _ => 2) clearBitZeroAdversary 1 fun _ _ m₀ _ hm => by
        simpa only [validWordBound, decide_eq_true_eq] using hm

-- 4. Non-vacuity witness (`constBitScheme`): finite-control & asymptotic `WordINDCPA` transfers.
example :
    ∃ constBitScheme : Scheme,
      (∃ _kC _sC cC dC _kG _sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
        Game.IndistinguishableWithin
          (fun A n =>
            ProbComp.eval
              (encryptBitsZeroGameOn (validWordBound (fun _ => 2)) constBitScheme A false n))
          (fun A n =>
            ProbComp.eval
              (encryptBitsZeroGameOn (validWordBound (fun _ => 2)) constBitScheme A true n))
          (WithinStageControl encBits) fun _ _ => bitEncryptZeroError 2 2 0) ∧
      (∃ _kC _sC cC dC _kG _sG cG dG _kS _sS cS dS : ℕ,
        1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧ 1 ≤ cS ∧ 1 ≤ dS ∧
        Game.IndistinguishableWithin
          (fun A n =>
            ProbComp.eval
              (Encryption.gameOn (validBoundedWords (fun _ => 2)) constBitScheme.keyGen
                (bitwiseEncrypt constBitScheme.encrypt) A false n))
          (fun A n =>
            ProbComp.eval
              (Encryption.gameOn (validBoundedWords (fun _ => 2)) constBitScheme.keyGen
                (bitwiseEncrypt constBitScheme.encrypt) A true n))
          (WithinStageControl encBits)
          fun _ _ => bitEncryptZeroError 2 2 0 + bitEncryptZeroError 2 2 0) ∧
      INDCPAOn (validBoundedWords (fun _ => 2)) encBits constBitScheme.keyGen
        (bitwiseEncrypt constBitScheme.encrypt) ∧
      WordINDCPA constBitScheme.keyGen (bitwiseEncrypt constBitScheme.encrypt) := by
  let constBitScheme : Scheme :=
    { keyGen := fun _ => pure ([], [])
      encrypt := fun _ _ _ => pure [false]
      decrypt := fun _ _ _ => false
      evaluate := fun _ _ _ _ => pure [false]
      permitted := fun _ _ => False }
  have hconst_ppt : IsPPTOn encBitEncryptInput encBits
      (fun p => constBitScheme.encrypt p.1 p.2.1 p.2.2) := by
    change IsPPTOn encBitEncryptInput encBits (fun _ => pure [false])
    apply ComputableInPolyTime.isPPTOn
    exact ComputableInPolyTime.const [false]
  have hconst_cpa :
      Game.IndistinguishableWithin
        (fun D n =>
          ProbComp.eval (Encryption.game constBitScheme.keyGen constBitScheme.encrypt D false n))
        (fun D n =>
          ProbComp.eval (Encryption.game constBitScheme.keyGen constBitScheme.encrypt D true n))
        (WithinStageControl encBool) (fun _ _ => 0) := by
    intro n B D _
    have heq :
        ProbComp.eval (Encryption.game constBitScheme.keyGen constBitScheme.encrypt D false n) =
        ProbComp.eval (Encryption.game constBitScheme.keyGen constBitScheme.encrypt D true n) := by
      simp [Encryption.game, Encryption.gameOn, constBitScheme]
    simp [Game.advantage, heq]
  have hv := computableInPolyTime_validWordBound (ComputableInPolyTime.const 2)
  have hc : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary :=
    ComputableInPolyTime.const 2
  have hneg : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun _ : ℕ => (0 : ℝ≥0) :=
    fun _ _ _ => negligible_zero
  refine ⟨constBitScheme, ?_, ?_, ?_, ?_⟩
  · simpa using encryptBitsZero_controlWithin_of_indcpa hconst_cpa hv
      hconst_ppt hc hc fun _ _ _ _ _ hm => by
        simpa only [validWordBound, decide_eq_true_eq] using hm
  · have hbv := computableInPolyTime_validBoundedWords hc
    simpa using indcpaControlWithin_bitwiseEncrypt hconst_cpa hbv
      hconst_ppt hc hc fun _ _ _ _ _ hm => by
        simpa only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hm
  · have hbv := computableInPolyTime_validBoundedWords hc
    exact indcpaOn_bitwiseEncrypt_of_controlWithin hconst_cpa hneg hbv
      hconst_ppt hc hc.polynomiallyBounded fun _ _ _ _ _ hm => by
        simpa only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hm
  · have hpk0 : ComputableInPolyTime (fun _ : ℕ => 0) encUnary encUnary :=
      ComputableInPolyTime.const 0
    exact wordINDCPA_bitwiseEncrypt_of_controlWithin
      (pkBound := fun _ => 0) hpk0.polynomiallyBounded
      (fun _ keys hk => by
        have h : keys = ([], []) := by simpa [constBitScheme] using hk
        subst h; simp)
      hconst_cpa hneg hconst_ppt

-- 5. Fixed-width splice size and saved-tape time/space bounds on `clearBitScheme`.
example {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval
      (clearBitScheme.spliceEncryptedBit 0 [] 1 [true, false] [false])).support) :
    cts.length = 1 + 1 + [true, false].length ∧ ∀ ct ∈ cts, ct.length = 1 :=
  length_and_mem_spliceEncryptedBit_of_fixedWidth clearBitScheme_fixedWidth
    (by simp [clearBitScheme] : ([], []) ∈ (ProbComp.eval (clearBitScheme.keyGen 0)).support)
    rfl hcts

example :
    ∃ P : ℕ → ℕ, PolynomiallyBounded P ∧
      ∀ (evaluate : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (T S : (ℕ × List Bool × Bool) × List Bool → ℕ),
      ComputableInO (fun p => evaluate p.1 p.2)
        (encProd (encProd encUnary (encProd encBits encBool)) encBits) encBits T S →
      (∀ a, ∀ bit ∈ List.replicate a true,
        ProbComp.eval (clearBitScheme.encrypt a [] bit) =
          (BitString.uniformList 0).map (evaluate (a, [], bit))) →
      ∀ R Q : ℕ → ℕ,
      (∀ a, ∀ row ∈ (List.replicate a true).zip
          (BitString.listRows (List.replicate a true).length 0 []),
        T ((a, [], row.1), row.2) ≤ R a) →
      (∀ a, ∀ row ∈ (List.replicate a true).zip
          (BitString.listRows (List.replicate a true).length 0 []),
        S ((a, [], row.1), row.2) ≤ Q a) →
      ComputableInO
        (fun a => encryptBitsCoins evaluate a 0 [] (List.replicate a true) [])
        encUnary (encList encBits)
        (fun a => P (encUnary a).length + ((List.replicate a true).length + 1) *
          (R a + (List.replicate a true).length * (1 + 1)))
        (fun a => P (encUnary a).length + Q a + (List.replicate a true).length * (1 + 1)) := by
  have hbits : ComputableInPolyTime (fun a : ℕ => List.replicate a true) encUnary encBits := by
    realize_ppt
  obtain ⟨P, hP, hrun⟩ := exists_encryptBitsCoins_fixedWidth_time_bound
    (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const ([] : List Bool))
    hbits
    (ComputableInPolyTime.const ([] : List Bool))
  refine ⟨P, hP, fun evaluate T S hev hlaw R Q hT hS => ?_⟩
  exact hrun clearBitScheme (fun _ => 0) (fun _ => 1) clearBitScheme_fixedWidth
    (fun _ => ⟨[], by simp [clearBitScheme]⟩) evaluate T S hev hlaw R Q hT hS

-- 6. Concrete refutations: length distinction, clear-bit scheme, and half-leakage amplification.
example :
    Encryption.advantage
        (Encryption.game tagged.keyGen (bitwiseEncrypt tagged.encrypt) lengthDiffWordAdversary) 1 =
      1 ∧
      ¬ INDCPAOf encBits tagged.keyGen (bitwiseEncrypt tagged.encrypt) ∧
      clearBitScheme.Correct ∧
      Encryption.advantage
        (encryptBitsZeroGameOn (fun _ _ _ _ => true) clearBitScheme clearBitZeroAdversary) 1 =
      1 ∧
      (∀ {B : StageControlProfile},
        WithinStageControl encBits 1 B clearBitZeroAdversary →
        ¬ Game.IndistinguishableWithin
          (fun A k =>
            ProbComp.eval (encryptBitsZeroGameOn (fun _ _ _ _ => true) clearBitScheme A false k))
          (fun A k =>
            ProbComp.eval (encryptBitsZeroGameOn (fun _ _ _ _ => true) clearBitScheme A true k))
          (WithinStageControl encBits) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      ¬ WordINDCPA clearBitScheme.keyGen (bitwiseEncrypt clearBitScheme.encrypt) ∧
      Encryption.advantage
        (encryptBitsZeroGameOn (fun _ _ _ _ => true)
          halfLeakBitScheme (halfLeakAllOnesAdversary (fun n => n))) 3 =
        1 - ((2 : ℝ≥0)⁻¹) ^ 3 ∧
      (halfLeakAllOnesAdversary (fun n => n)).IsPPT ∧
      ¬ WordINDCPA halfLeakBitScheme.keyGen (bitwiseEncrypt halfLeakBitScheme.encrypt) := by
  refine ⟨advantage_game_bitwiseEncrypt_lengthDiff_eq_one tagged 1,
    not_wordINDCPA_unrestricted_of_bitwiseEncrypt tagged,
    clearBitScheme_correct,
    advantage_encryptBitsZeroGameOn_clearBit_eq_one _ 1 rfl,
    fun hB => not_encryptBitsZero_controlWithin_clearBit
      (valid := fun _ _ _ _ => true) (ε := fun _ _ => (1 / 2 : ℝ≥0)) rfl hB (by norm_num),
    not_wordINDCPA_clearBit,
    advantage_encryptBitsZero_halfLeak_eq (fun n => n) 3,
    isPPT_halfLeakAllOnesAdversary (ComputableInPolyTime.id' (encIn := encUnary)),
    not_wordINDCPA_halfLeak⟩

end BitEncryptionConcreteTests

end CslibFrontierTests.HomomorphicExample
