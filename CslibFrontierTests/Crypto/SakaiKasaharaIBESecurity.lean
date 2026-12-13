/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.BDHI
import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Word-level Sakai–Kasahara IBE security tests

An ordinary `module` client of `CslibFrontier.Crypto.Computational.SakaiKasaharaIBE`:

1. **Concrete pairing fixture and execution:** constructs `primePairing` over `primeFields`
   (`ZMod p`) and exercises `skExtract`, `skEncryptWord`, `skDecrypt`, `skExtract_eq_encode`, and
   `skDecrypt_skEncryptWord` on `ZMod 7`.
2. **Admitted-class witness & theorem instantiation:** constructs a non-trivial input-reading
   `SelectiveIBEAdversaryOf ℕ Bool` witness and proves `.IsPPT encNat`, and instantiates
   `DecisionBDHIHard.skSelectiveROMSecure` and `DecisionBDHIHard.skSelectiveROMSecure_of_pow_le`.
3. **Nonvacuity:** proves `not_decisionBDHIHard_const` for every fixed pairing group descriptor
   `fun _ => PMF.pure d` and specializes it to `ZMod 7`.
4. **Encoding preservation:** checked `rfl` examples confirming exact nested `encProd` layouts
   for `encBDHIInput`, `encPublicKey`, `encSecretKey`, and `encCiphertextWord`.
5. **Axiom audits:** verifies `#print axioms` on `skDecrypt_skEncrypt`,
   `DecisionBDHIHard.skSelectiveROMSecure`, and `not_decisionBDHIHard_const`.
-/

noncomputable section

namespace CslibFrontierTests.Crypto.SakaiKasaharaIBESecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.PairingGroupFamily Cslib.Crypto.SakaiKasaharaIBE Cslib.Crypto.Encryption
open Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Pairing fixture over `primeFields` -/

private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

private abbrev primePairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

/-! ### Concrete execution tests on `ZMod 7` -/

-- `skExtract` with `β = 3, s = 2, idTag = 3` in `ZMod 7`: `(2 + 3)⁻¹ * 3 ≡ 3 * 3 ≡ 2 (mod 7)`.
example : skExtract primePairing ⟨d7, 3, 2⟩ 3 = (2 : ℕ).bits := by
  have hne : (((2 + 3 : ℕ) : ZMod d7.val)) ≠ 0 := by
    change ((2 + 3 : ℕ) : ZMod 7) ≠ 0; decide
  have h1 : (3 : ZMod 7) * ((2 : ZMod 7) + 3) = 1 := by decide
  have hc : ((2 : ZMod 7) + 3) ≠ 0 := by decide
  have h3 : (3 : ZMod 7) * 3 = 2 := by decide
  have hinv : ((2 : ZMod 7) + 3)⁻¹ = 3 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [← one_mul ((2 : ZMod 7) + 3)⁻¹, ← h1, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  rw [skExtract_eq_encode primePairing ⟨d7, 3, 2⟩ 3 hne]
  change primeFields.encode d7 (((2 : ZMod 7) + 3)⁻¹ * 3 • (1 : ZMod 7)) = (2 : ℕ).bits
  rw [smul_eq_mul, mul_one, mul_comm, hinv, h3]
  rfl

-- `skDecrypt` recovers `5 • 1 = 5` from `skEncryptWord` for `m = 5`, `r = 4`, `idTag = 3`.
example :
    let pk := (skKeyGenPair primePairing d7 3 2).1
    let skWord := skExtract primePairing ⟨d7, 3, 2⟩ 3
    let ct := skEncryptWord primePairing pk 3 4 (primePairing.GT.encode d7 (5 : ZMod 7))
    skDecrypt primePairing pk skWord ct = primePairing.GT.encode d7 (5 : ZMod 7) := by
  have hne1 : (((2 + 3 : ℕ) : ZMod 7)) ≠ 0 := by decide
  have hne2 : (2 : ZMod 7) + (3 : ZMod 7) ≠ 0 := by decide
  have hex := skExtract_eq_encode primePairing ⟨d7, 3, 2⟩ 3 hne1
  have hpk : (skKeyGenPair primePairing d7 3 2).1 =
      { desc := d7,
        g₁Word := primePairing.G₀.encode d7 ((3 : ZMod d7.val) • primePairing.G₀.generator d7),
        pkWord :=
          primePairing.G₁.encode d7 ((2 : ZMod d7.val) • primePairing.G₁.generator d7) } := by
    unfold skKeyGenPair
    rw [primePairing.G₀.smul_encode, primePairing.G₁.smul_encode]
    simp only [Nat.cast_ofNat]
  have h1 := skDecrypt_skEncryptWord primePairing d7 3 2 3 4 (5 : ZMod 7) hne2
  dsimp only at h1 ⊢
  simp only [Nat.cast_ofNat] at h1 hex
  rw [← hex] at h1
  rw [hpk]
  exact h1

-- Zero identity-sum boundary: `skExtract` returns the identity encoding when `s + idTag ≡ 0`.
example : skExtract primePairing ⟨d7, 3, 4⟩ 3 = (0 : ℕ).bits := by
  decide

/-! ### Non-trivial input-reading `SelectiveIBEAdversaryOf ℕ Bool` witness -/

private def inputReadingSelectiveAdv : SelectiveIBEAdversaryOf ℕ Bool where
  target n := pure (true :: encUnary n, false :: encUnary n)
  choose _ st₀ mpk := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, st₀)
    return ((mpk.length, mpk.length + reply.length + 1), reply)
  guess _ st₁ ct := do
    let reply ← List.take 16 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, ct)
    return decide (reply = st₁)

private theorem isPPT_inputReadingSelectiveAdv : inputReadingSelectiveAdv.IsPPT encNat where
  target := by
    dsimp only [inputReadingSelectiveAdv]
    have henc : ComputableInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    realize_ppt
  choose := by
    dsimp only [inputReadingSelectiveAdv]
    realize_ppt
  guess := by
    dsimp only [inputReadingSelectiveAdv]
    dsimp only [Encryption.encGuessInput]
    realize_ppt

example : inputReadingSelectiveAdv.IsPPT encNat := isPPT_inputReadingSelectiveAdv

/-! ### Theorem instantiation -/

private theorem skSelectiveROMSecure_of_bdhi (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (hbdhi : DecisionBDHIHard P setup)
    (hsetupLen : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (hpow : ∀ n, ∀ d ∈ (setup n).support, 2 ^ n ≤ P.G₀.order d) :
    SKSelectiveROMSecure P setup :=
  hbdhi.skSelectiveROMSecure_of_pow_le P setup hsetupLen hpow

/-! ### Nonvacuity of `DecisionBDHIHard` -/

private def bdhiIdentityTest (P : PairingGroupFamily) : BDHIAdversary P :=
  fun _ inp =>
    pure (inp.uWord == P.G₁.toFamily.encode inp.desc 0 &&
      inp.candWord == P.GT.toFamily.encode inp.desc 0)

private theorem bdhiIdentityTest_isPPT (P : PairingGroupFamily) :
    (bdhiIdentityTest P).IsPPT := by
  have hid := ComputableInPolyTime.id' (encIn := encProd encUnary (encBDHIInput P))
  have hd := encBDHIInput_desc_polyTime P hid.snd'
  have hu := encBDHIInput_uWord_polyTime P hid.snd'
  have hcand := encBDHIInput_candWord_polyTime P hid.snd'
  have hz₁ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero (C := P.G₁) hd
  have hzT := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_zero (C := P.GT) hd
  exact ((hu.beq hz₁).bool_and' (hcand.beq hzT)).isPPTOn

private theorem succProbability_bdhiRealGame_identityTest (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability
        (bdhiRealGame P (fun _ => 1) (fun _ => PMF.pure d) (bdhiIdentityTest P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  have hne : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [bdhiRealGame, bdhiIdentityTest, PMF.monad_bind_eq_bind,
    PMF.pure_bind, ProbComp.eval_pure, Bool.beq_eq_decide_eq,
    (P.G₁.encode_injective d).eq_iff, (P.GT.encode_injective d).eq_iff,
    smul_eq_zero, P.G₁.toFamily.generator_ne_zero, P.GT.toFamily.generator_ne_zero,
    or_false, ← Bool.decide_and]
  have hcond : ∀ α r : ZMod (P.G₀.order d),
      decide (α = 0 ∧ r * α⁻¹ = 0) = decide (α = 0) := fun α _ =>
    decide_eq_decide.mpr (and_iff_left_of_imp fun ha => by simp [ha])
  simp only [hcond, PMF.bind_const]
  rw [Game.succProbability, PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply,
    ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

private theorem succProbability_bdhiRandomGame_identityTest (P : PairingGroupFamily)
    (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability
        (bdhiRandomGame P (fun _ => 1) (fun _ => PMF.pure d) (bdhiIdentityTest P) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ ^ 2 := by
  have hne : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [bdhiRandomGame, bdhiIdentityTest, PMF.monad_bind_eq_bind,
    PMF.pure_bind, ProbComp.eval_pure, Bool.beq_eq_decide_eq,
    (P.G₁.encode_injective d).eq_iff, (P.GT.encode_injective d).eq_iff,
    smul_eq_zero, P.G₁.toFamily.generator_ne_zero, P.GT.toFamily.generator_ne_zero, or_false]
  rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv,
    ← ENNReal.toNNReal_pow]
  congr 1
  simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and, sq]

/-- **Decision `ℓ`-BDHI fails for every fixed pairing group**, since `bdhiIdentityTest`
distinguishes real tuples from random tuples with constant advantage `1 / q - 1 / q²`. -/
public theorem not_decisionBDHIHard_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ DecisionBDHIHard P fun _ => PMF.pure d := by
  intro hBDHI
  have hneg := hBDHI (fun _ => 1) (by fun_prop) (fun _ => le_rfl)
    (bdhiIdentityTest P) (bdhiIdentityTest_isPPT P)
  simp only [Game.advantage, succProbability_bdhiRealGame_identityTest,
    succProbability_bdhiRandomGame_identityTest] at hneg
  refine not_negligible_const ?_ hneg
  rw [ne_eq, nnDist_eq_zero]
  intro heq
  have hq : (2 : ℝ) ≤ P.G₀.order d := by exact_mod_cast (P.G₀.prime_order d).two_le
  have hr : ((P.G₀.order d : ℝ))⁻¹ = ((P.G₀.order d : ℝ))⁻¹ ^ 2 := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using
      congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
  field_simp at hr
  nlinarith

example : ¬ DecisionBDHIHard primePairing fun _ => PMF.pure d7 :=
  not_decisionBDHIHard_const primePairing d7

/-! ### Encoding preservation (`enc_structure`) -/

example (P : PairingGroupFamily) (x : BDHIInput P) :
    encBDHIInput P x =
      encProd P.G₀.encDesc
        (encProd (encList encBits) (encProd encBits (encProd encBits encBits)))
        (x.desc, (x.g₁Powers, (x.uWord, (x.wWord, x.candWord)))) :=
  rfl

example (P : PairingGroupFamily) (pk : PublicKey P) :
    encPublicKey P pk =
      encProd P.G₀.encDesc (encProd encBits encBits) (pk.desc, (pk.g₁Word, pk.pkWord)) :=
  rfl

example (P : PairingGroupFamily) (sk : SecretKey P) :
    encSecretKey P sk =
      encProd P.G₀.encDesc (encProd encNat encNat) (sk.desc, (sk.βNat, sk.sNat)) :=
  rfl

example (ct : CiphertextWord) :
    encCiphertextWord ct = encProd encBits encBits (ct.uWord, ct.vWord) :=
  rfl

/-! ### Axiom audits -/

/-- info: 'Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_skEncrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms skDecrypt_skEncrypt

/-- info: 'Cslib.Crypto.SakaiKasaharaIBE.DecisionBDHIHard.skSelectiveROMSecure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DecisionBDHIHard.skSelectiveROMSecure

/-- info: 'CslibFrontierTests.Crypto.SakaiKasaharaIBESecurity.not_decisionBDHIHard_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_decisionBDHIHard_const

end CslibFrontierTests.Crypto.SakaiKasaharaIBESecurity
