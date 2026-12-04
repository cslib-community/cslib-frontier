/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.WatersIBE.Scheme
public import CslibFrontier.Crypto.Computational.WatersIBE.Security
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests and axiom checks for Waters (2005) IBE IND-ID-CPA security

Exercises `Cslib.Crypto.PairingGroupFamily` Waters IBE security results over a concrete pairing
fixture (`watersPairing` on `ZMod p`) and arbitrary pairing groups:
1. Concrete multi-bit and single-bit decryption on canonical `ZMod 7` ciphertexts.
2. Negative and boundary checks: wrong-identity decryption failure, wrong-length identity and
   unequal message-length rejection, non-canonical group-word rejection, missing word tag, empty
   secret key, and corrupted component ciphertext rejection.
3. Non-vacuity of `PairingGroupFamily.DecisionBDH` for constant group parameters (`fun _ => pure d`)
   alongside an asymptotic instantiation of `DecisionBDH.ibeSemanticOn_watersWordIBE`.
4. Standalone `#guard_msgs in #print axioms` guards on `watersTypedIBE_correct`,
   `decrypt_watersEncryptEncoded`, all six headline security theorems, and
   `watersPairing_not_decisionBDH_const`, confirming only `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace CslibFrontierTests.Crypto.WatersIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Crypto.WatersIBE
open CslibFrontierTests.Crypto.PrimeFieldGroups
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Encoded field multiplication modulo `p` on binary residues. -/
def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Concrete symmetric pairing `(α, β) ↦ α * β` over `ZMod p` for prime `p`. -/
abbrev watersPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Concrete `ZMod 7` group description used for positive/negative decryption tests. -/
abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

/-- Concrete identity-length schedule `n ↦ n + 2` for asymptotic test instantiation. -/
abbrev idLen2 : ℕ → ℕ := fun n => n + 2

private abbrev isElem7 : PrimeDesc × List Bool → Bool
  | (p, bits) => (ofBits bits < p.val) && (bits == (ofBits bits).bits)

/-! ### Concrete positive and negative decryption & validity checks over `ZMod 7` -/

-- Concrete setup scalars mod 7: a = 2, b = 3, zHead = 4, zTail = [1, 5],
-- ident = [true, false] (watersScalarHash = 4 + 1 = 5), identWrong = [false, true] (hash = 2).
/-- Concrete `ZMod 7` master public key for fixed test fixture `(a, b) = (2, 3)`. -/
def mpk7 : List Bool :=
  packMPK [false, true] [true, true] [[false, false, true], [true], [true, false, true]]
    [[false, false, true], [true], [true, false, true]]

/-- Concrete `ZMod 7` master secret key matching `mpk7`. -/
def msk7 : List Bool :=
  packMSK [false, true, true] [[false, false, true], [true], [true, false, true]]

private def skGood7 : List Bool :=
  packSK (watersPairing.G₀.encode d7 4) (watersPairing.G₀.encode d7 1)

-- r = 2 on wrong identity [false, true]: d1 = (2*3 + 2*2) mod 7 = 3, d2 = 2
private def skWrong7 : List Bool :=
  packSK (watersPairing.G₀.encode d7 3) (watersPairing.G₀.encode d7 2)

-- Encryption with t = 2: a*b*t mod 7 = 5, c1 = 2, c2 = (2*5) mod 7 = 3.
-- false -> c0 = 0 + 5 = 5; true -> c0 = 1 + 5 = 6; bad plaintext 2 -> c0 = 2 + 5 = 0.
private def ctFalse7 : List Bool :=
  packCT (watersPairing.GT.encode d7 5) (watersPairing.G₁.encode d7 2)
    (watersPairing.G₁.encode d7 3)

private def ctTrue7 : List Bool :=
  packCT (watersPairing.GT.encode d7 6) (watersPairing.G₁.encode d7 2)
    (watersPairing.G₁.encode d7 3)

private def ctBadMsg7 : List Bool :=
  packCT (watersPairing.GT.encode d7 0) (watersPairing.G₁.encode d7 2)
    (watersPairing.G₁.encode d7 3)

private def ctWord7 : List Bool := true :: Encoding.encList encBits [ctFalse7, ctTrue7]

private theorem watersDecryptEncoded_on_canonical (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (d1 d2 : P.G₀.Carrier (d 0)) (c0 : P.GT.Carrier (d 0)) (c1 c2 : P.G₁.Carrier (d 0)) :
    watersDecryptEncoded P d 0
      (packSK (P.G₀.encode (d 0) d1) (P.G₀.encode (d 0) d2))
      (packCT (P.GT.encode (d 0) c0) (P.G₁.encode (d 0) c1) (P.G₁.encode (d 0) c2)) =
      some (P.GT.encode (d 0) (c0 - (P.pair (d 0) d1 c1 - P.pair (d 0) d2 c2))) := by
  have h := watersDecryptEncoded_encode P d 0 ⟨d1, d2⟩ ⟨c0, c1, c2⟩
  dsimp only [TypedSK.encode, TypedCiphertext.encode, typedDecrypt, Option.map_some] at h
  rw [h]
  congr 2
  abel

private theorem watersDecryptEncoded_mod7 (d1 d2 c0 c1 c2 : ZMod 7) :
    watersDecryptEncoded watersPairing (fun _ => d7) 0
      (packSK (watersPairing.G₀.encode d7 d1) (watersPairing.G₀.encode d7 d2))
      (packCT (watersPairing.GT.encode d7 c0) (watersPairing.G₁.encode d7 c1)
        (watersPairing.G₁.encode d7 c2)) =
      some (watersPairing.GT.encode d7 (c0 - (d1 * c1 - d2 * c2))) := by
  rw [watersDecryptEncoded_on_canonical watersPairing (fun _ => d7) d1 d2 c0 c1 c2]
  simp only [watersPairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]

/-- Concrete `ZMod 7` check linking `TypedSK.encode`, `TypedCiphertext.encode`, and
`watersDecryptEncoded_encode` directly to `(4, 1)` and `(5, 2, 3)`. -/
theorem watersTyped_encoded_mod7 :
    watersDecryptEncoded watersPairing (fun _ => d7) 0
      (TypedSK.encode (P := watersPairing) (d := d7) ⟨4, 1⟩)
      (TypedCiphertext.encode (P := watersPairing) (d := d7) ⟨5, 2, 3⟩) =
      some (watersPairing.GT.encode d7 0) := by
  rw [watersDecryptEncoded_encode, typedDecrypt]
  simp only [watersPairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply,
    Option.map_some]
  congr 2

/-- Combined typed correctness (`watersTypedIBE_correct`) and encoded refinement
(`watersDecryptEncoded_encode`) on `watersPairing` for any schedule `d` and length `ℓ`. -/
theorem watersPairing_typed_decrypt_encoded (d : ℕ → PrimeDesc) (ℓ : ℕ → ℕ) (n : ℕ)
    {keys : TypedMPK watersPairing (d n) × TypedMSK watersPairing (d n)}
    (hkeys : keys ∈ (ProbComp.eval (typedSetup watersPairing (d n) (ℓ n) n)).support)
    (ident : { w : List Bool // w.length = ℓ n }) (m : watersPairing.GT.Carrier (d n))
    {sk : TypedSK watersPairing (d n)}
    (hsk : sk ∈ (ProbComp.eval (typedKeyGen watersPairing (d n) (ℓ n) n keys.2 ident)).support)
    {ct : TypedCiphertext watersPairing (d n)}
    (hct : ct ∈ (ProbComp.eval
      (typedEncrypt watersPairing (d n) (ℓ n) n keys.1 ident m)).support) :
    watersDecryptEncoded watersPairing d n sk.encode ct.encode =
      some (watersPairing.GT.encode (d n) m) := by
  have hdec := watersTypedIBE_correct watersPairing d ℓ n keys hkeys ident m sk hsk ct hct
  dsimp only [watersTypedIBE] at hdec
  rw [watersDecryptEncoded_encode, hdec, Option.map_some]

private theorem skGood7_ne_nil : skGood7.isEmpty = false :=
  List.isEmpty_eq_false_iff.mpr (packSK_ne_nil _ _)

private theorem skWrong7_ne_nil : skWrong7.isEmpty = false :=
  List.isEmpty_eq_false_iff.mpr (packSK_ne_nil _ _)

private theorem bit7_good_false :
    watersDecryptBit watersPairing (fun _ => d7) 0 skGood7 ctFalse7 = some false := by
  rw [watersDecryptBit, skGood7, ctFalse7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem bit7_good_true :
    watersDecryptBit watersPairing (fun _ => d7) 0 skGood7 ctTrue7 = some true := by
  rw [watersDecryptBit, skGood7, ctTrue7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem bit7_wrong_false :
    watersDecryptBit watersPairing (fun _ => d7) 0 skWrong7 ctFalse7 = none := by
  rw [watersDecryptBit, skWrong7, ctFalse7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

example :
    watersDecryptBit watersPairing (fun _ => d7) 0 skWrong7 ctTrue7 = none := by
  rw [watersDecryptBit, skWrong7, ctTrue7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem bit7_bad_msg :
    watersDecryptBit watersPairing (fun _ => d7) 0 skGood7 ctBadMsg7 = none := by
  rw [watersDecryptBit, skGood7, ctBadMsg7, watersDecryptEncoded_mod7]
  simp only [bitToGTWord]
  decide

private theorem frames_encBits (l : List (List Bool)) :
    frames (Encoding.encList encBits l) = l := by
  rw [frames_encList]
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, encBits_apply, ih]

example : watersDecryptWord watersPairing (fun _ => d7) 0 skGood7 ctWord7 = some [false, true] := by
  simp only [watersDecryptWord, ctWord7, skGood7_ne_nil, Bool.false_eq_true, ↓reduceIte,
    frames_encBits, List.all_cons, List.all_nil, List.map_cons, List.map_nil, bit7_good_false,
    bit7_good_true, Option.isSome_some, Option.getD_some, Bool.and_self]

example : watersDecryptWord watersPairing (fun _ => d7) 0 skWrong7 ctWord7 = none := by
  simp only [watersDecryptWord, ctWord7, skWrong7_ne_nil, Bool.false_eq_true, ↓reduceIte,
    frames_encBits, List.all_cons, bit7_wrong_false, Option.isSome_none, Bool.false_and]

example : watersDecryptWord watersPairing (fun _ => d7) 0 skGood7
    (false :: Encoding.encList encBits [ctFalse7, ctTrue7]) = none := by
  decide

example : watersDecryptWord watersPairing (fun _ => d7) 0 [] ctWord7 = none := by
  decide

example : watersDecryptWord watersPairing (fun _ => d7) 0 skGood7
    (true :: Encoding.encList encBits [ctFalse7, []]) = none := by
  have hnil : watersDecryptBit watersPairing (fun _ => d7) 0 skGood7 [] = none := by
    simp [watersDecryptBit, watersDecryptEncoded]
  simp only [watersDecryptWord, skGood7_ne_nil, Bool.false_eq_true, ↓reduceIte, frames_encBits,
    List.all_cons, List.all_nil, bit7_good_false, hnil, Option.isSome_some, Option.isSome_none,
    Bool.and_false, Bool.and_true]

example : watersDecryptWord watersPairing (fun _ => d7) 0 skGood7
    (true :: Encoding.encList encBits [ctFalse7, ctBadMsg7]) = none := by
  simp only [watersDecryptWord, skGood7_ne_nil, Bool.false_eq_true, ↓reduceIte, frames_encBits,
    List.all_cons, List.all_nil, bit7_good_false, bit7_bad_msg, Option.isSome_some,
    Option.isSome_none, Bool.and_false, Bool.and_true]

example : watersValidWord idLen2 0 mpk7 ([true], [false]) ([true], [false]) = false := by
  decide

example : watersValidWord idLen2 0 mpk7 ([true, false], [false])
    ([true, false], [false, true]) = false := by
  decide

example : watersValidEncoded watersPairing (fun _ => d7) idLen2 isElem7 0 mpk7
    ([true, false], Nat.bits 7) ([true, false], Nat.bits 1) = false := by
  decide

theorem watersKeyGen_wrong_length_pure :
    watersKeyGen watersPairing (fun _ => d7) idLen2 0 msk7 [true] = pure [] := by
  simp [watersKeyGen]

theorem watersEncryptWord_wrong_length_pure :
    watersEncryptWord watersPairing (fun _ => d7) idLen2 0 mpk7 [true] [false, true] = pure [] := by
  simp [watersEncryptWord]

/-! ### Non-vacuity of `DecisionBDH` on constant group parameters -/

private noncomputable def zeroCheckDBDH (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ℕ → P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool → ProbComp Bool :=
  fun _ x => pure ((x.2.1 == P.G₀.encode d 0) && (x.2.2.2.2.2 == P.GT.encode d 0))

private theorem isPPT_zeroCheckDBDH (P : PairingGroupFamily) (d : P.G₀.Desc) :
    IsPPTOn P.encWordDBDHInput encBool (fun x => zeroCheckDBDH P d x.1 x.2) := by
  have hu0 : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool =>
        x.2.2.1 == P.G₀.encode d 0) P.encWordDBDHInput encBool :=
    ComputableInPolyTime.beq (by fun_prop) (ComputableInPolyTime.const (P.G₀.encode d 0))
  have hz : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool =>
        x.2.2.2.2.2.2 == P.GT.encode d 0) P.encWordDBDHInput encBool :=
    ComputableInPolyTime.beq (by fun_prop) (ComputableInPolyTime.const (P.GT.encode d 0))
  exact (hu0.bool_and' hz).isPPTOn

private theorem dbdh_zeroCheck_real (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (P.dbdhRealGame (fun _ => PMF.pure d)
      (fun n d' u₀ u₁ v₀ w₁ z => zeroCheckDBDH P d n (d', P.G₀.encode d' u₀, P.G₁.encode d' u₁,
        P.G₀.encode d' v₀, P.G₁.encode d' w₁, P.GT.encode d' z)) n) =
      (P.G₀.order d : ℝ≥0)⁻¹ := by
  have h1 : ∀ a b c : ZMod (P.G₀.order d),
      ((P.G₀.encode d (a • P.G₀.generator d) == P.G₀.encode d 0) &&
        (P.GT.encode d ((a * b * c) • P.GT.generator d) == P.GT.encode d 0)) =
        decide (a = 0) := by
    intro a b c
    by_cases ha : a = 0
    · simp [ha]
    · have hne : P.G₀.encode d (a • P.G₀.generator d) ≠ P.G₀.encode d 0 := by
        intro heq
        have hzero := (P.G₀.encode_injective d heq).trans
          (zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d)).symm
        exact ha (P.G₀.smul_generator_injective d hzero)
      simp [ha, beq_iff_eq, hne]
  have hp : (P.dbdhRealGame (fun _ => PMF.pure d)
      (fun n d' u₀ u₁ v₀ w₁ z => zeroCheckDBDH P d n (d', P.G₀.encode d' u₀, P.G₁.encode d' u₁,
        P.G₀.encode d' v₀, P.G₁.encode d' w₁, P.GT.encode d' z)) n) true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup, eval_dbdhRealExperiment,
      zeroCheckDBDH, ProbComp.eval_pure, PMF.pure_bind]
    simp_rw [h1]
    simp only [PMF.bind_const, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
      ZMod.card, mul_ite, mul_one, mul_zero]
    have heq (a : ZMod (P.G₀.order d)) : (true = decide (a = 0)) = (a = 0) := by simp
    simp_rw [heq, tsum_ite_eq]
  rw [Game.succProbability, hp]
  simp

private theorem dbdh_zeroCheck_random (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (P.dbdhRandomGame (fun _ => PMF.pure d)
      (fun n d' u₀ u₁ v₀ w₁ z => zeroCheckDBDH P d n (d', P.G₀.encode d' u₀, P.G₁.encode d' u₁,
        P.G₀.encode d' v₀, P.G₁.encode d' w₁, P.GT.encode d' z)) n) =
      ((P.G₀.order d : ℝ≥0)⁻¹) ^ 2 := by
  have h1 : ∀ a δ : ZMod (P.G₀.order d),
      ((P.G₀.encode d (a • P.G₀.generator d) == P.G₀.encode d 0) &&
        (P.GT.encode d (δ • P.GT.generator d) == P.GT.encode d 0)) =
        (decide (a = 0) && decide (δ = 0)) := by
    intro a δ
    have ha : (P.G₀.encode d (a • P.G₀.generator d) == P.G₀.encode d 0) = decide (a = 0) := by
      by_cases h : a = 0
      · simp [h]
      · have hne : P.G₀.encode d (a • P.G₀.generator d) ≠ P.G₀.encode d 0 := fun heq => h <|
          P.G₀.smul_generator_injective d ((P.G₀.encode_injective d heq).trans
            (zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d)).symm)
        simp [h, hne]
    have hδ : (P.GT.encode d (δ • P.GT.generator d) == P.GT.encode d 0) = decide (δ = 0) := by
      by_cases h : δ = 0
      · simp [h]
      · have hz : (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d :=
          (zero_smul (ZMod (P.G₀.order d)) (P.GT.generator d)).symm
        have hne : P.GT.encode d (δ • P.GT.generator d) ≠ P.GT.encode d 0 := fun heq => h <|
          P.GT.toFamily.smul_generator_injective d ((P.GT.encode_injective d heq).trans hz)
        simp [h, hne]
    rw [ha, hδ]
  have hp : (P.dbdhRandomGame (fun _ => PMF.pure d)
      (fun n d' u₀ u₁ v₀ w₁ z => zeroCheckDBDH P d n (d', P.G₀.encode d' u₀, P.G₁.encode d' u₁,
        P.G₀.encode d' v₀, P.G₁.encode d' w₁, P.GT.encode d' z)) n) true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup, eval_dbdhRandomExperiment,
      zeroCheckDBDH, ProbComp.eval_pure, PMF.pure_bind]
    simp_rw [h1]
    simp only [PMF.bind_const]
    have hinner (a : ZMod (P.G₀.order d)) :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          PMF.pure (decide (a = 0) && decide (δ = 0))) true =
          if a = 0 then (P.G₀.order d : ℝ≥0∞)⁻¹ else 0 := by
      by_cases ha : a = 0
      · simp [ha, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, ZMod.card]
      · simp [ha, PMF.bind_const]
    rw [PMF.bind_apply]
    simp_rw [hinner, mul_ite, mul_zero, tsum_ite_eq, PMF.uniformOfFintype_apply, ZMod.card]
  calc
    Game.succProbability (P.dbdhRandomGame (fun _ => PMF.pure d) _ n) =
        ((P.G₀.order d : ℝ≥0∞)⁻¹ * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := congrArg ENNReal.toNNReal hp
    _ = ((P.G₀.order d : ℝ≥0)⁻¹) ^ 2 := by simp [sq]

/-- **`DecisionBDH` is non-vacuous**: it fails for every constant group description
`fun _ => PMF.pure d`. -/
theorem not_decisionBDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ P.DecisionBDH (fun _ => PMF.pure d) := by
  intro hDBDH
  have hneg := (P.decisionBDH_iff_encoded _).mp hDBDH _ (isPPT_zeroCheckDBDH P d)
  have hq : (2 : ℝ) ≤ P.G₀.order d := by exact_mod_cast (P.G₀.prime_order d).two_le
  let advConst : ℝ≥0 := (P.G₀.order d : ℝ≥0)⁻¹ - ((P.G₀.order d : ℝ≥0)⁻¹) ^ 2
  have hle : ((P.G₀.order d : ℝ)⁻¹) ^ 2 ≤ (P.G₀.order d : ℝ)⁻¹ := by
    have hi1 : (0 : ℝ) ≤ (P.G₀.order d : ℝ)⁻¹ := by positivity
    have hi2 : (P.G₀.order d : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
    nlinarith
  have hleNN : ((P.G₀.order d : ℝ≥0)⁻¹) ^ 2 ≤ (P.G₀.order d : ℝ≥0)⁻¹ := by
    exact_mod_cast hle
  have hcoe : (advConst : ℝ) = (P.G₀.order d : ℝ)⁻¹ - ((P.G₀.order d : ℝ)⁻¹) ^ 2 := by
    simp only [advConst, NNReal.coe_sub hleNN]
    push_cast
    rfl
  have hconst (n : ℕ) :
      Game.advantage
        (P.dbdhRealGame (fun _ => PMF.pure d) (fun n d' u₀ u₁ v₀ w₁ z =>
          zeroCheckDBDH P d n (d', P.G₀.encode d' u₀, P.G₁.encode d' u₁, P.G₀.encode d' v₀,
            P.G₁.encode d' w₁, P.GT.encode d' z)) n)
        (P.dbdhRandomGame (fun _ => PMF.pure d) (fun n d' u₀ u₁ v₀ w₁ z =>
          zeroCheckDBDH P d n (d', P.G₀.encode d' u₀, P.G₁.encode d' u₁, P.G₀.encode d' v₀,
            P.G₁.encode d' w₁, P.GT.encode d' z)) n) = advConst := by
    rw [← NNReal.coe_inj, Game.coe_advantage, dbdh_zeroCheck_real, dbdh_zeroCheck_random]
    push_cast
    rw [abs_of_nonneg (sub_nonneg.mpr hle), hcoe]
  have hpos : advConst ≠ 0 := by
    intro hz
    have h0 : (advConst : ℝ) = 0 := by exact_mod_cast hz
    have hi0 : (0 : ℝ) < (P.G₀.order d : ℝ)⁻¹ := by positivity
    have hi2 : (P.G₀.order d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  exact not_negligible_const hpos (negligible_of_le hneg fun n => le_of_eq (hconst n).symm)

theorem watersPairing_not_decisionBDH_const :
    ¬ watersPairing.DecisionBDH (fun _ => PMF.pure d7) :=
  not_decisionBDH_const watersPairing d7

/-! ### Asymptotic word-level instantiation and axiom hygiene -/

theorem watersPairing_word_ibeSemanticOn (d : ℕ → PrimeDesc)
    (hd : ComputableInPolyTime d encUnary watersPairing.G₀.encDesc)
    (hDBDH : watersPairing.DecisionBDH fun n => PMF.pure (d n)) :
    Encryption.IBESemanticOn (watersValidWord idLen2) encBits
      (watersWordIBE watersPairing d idLen2) :=
  DecisionBDH.ibeSemanticOn_watersWordIBE watersPairing hDBDH hd
    ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (ComputableInPolyTime.const 2))

/--
info: 'Cslib.Crypto.WatersIBE.watersTypedIBE_correct' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.WatersIBE.watersTypedIBE_correct

/--
info: 'Cslib.Crypto.WatersIBE.decrypt_watersEncryptEncoded' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.WatersIBE.decrypt_watersEncryptEncoded

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersEncodedIBE

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersEncodedIBE' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersEncodedIBE

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersBitIBE

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersBitIBE' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersBitIBE

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSemanticOn_watersWordIBE

/--
info: 'Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersWordIBE' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Crypto.PairingGroupFamily.DecisionBDH.ibeSelectiveOn_watersWordIBE

/--
info: 'CslibFrontierTests.Crypto.WatersIBESecurity.watersPairing_not_decisionBDH_const' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms watersPairing_not_decisionBDH_const

end CslibFrontierTests.Crypto.WatersIBESecurity
