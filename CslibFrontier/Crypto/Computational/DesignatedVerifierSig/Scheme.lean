/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational word-level designated-verifier signatures in the ROM

This module supplies the word-level algorithms, `enc_structure` encodings, total decoders,
uniform strict-PPT certificates, correctness proofs, and interactive shared-ROM non-transferability
for the compact four-scalar Fiat–Shamir Schnorr OR-proof designated-verifier signature (DVS) scheme
defined algebraically in `CslibFrontier.Crypto.Protocols.DesignatedVerifierSig`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.DVSPublicKey`, `DVSSecretKey`, `DVSSigWord`, `DVSHashQuery`:
  word-level DVS key, signature, and random-oracle query structures with `enc_structure`
  encodings (`encDVSPublicKey`, `encDVSSecretKey`, `encDVSSigWord`, `encDVSHashQuery`) and total
  polynomial-time decoders (`dvsPKDecoder`, `dvsSKDecoder`, `dvsSigWordDecoder`).
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNativeKeyGen`, `dvsIdealKeyGen`: fair-coin `sampleExp`
  and ideal uniform key generators producing `(encDVSPublicKey ⟨pkS, pkV⟩, encDVSSecretKey ...)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsROMSign`, `dvsROMSimSign`, `dvsROMVerify`: native
  signing (using `skS`), designated-verifier simulation (using `skV`), and verification against
  a shared `BitString w`-valued random oracle on `encDVSHashQuery`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsEncodedROMScheme`, `dvsNativeROMScheme`:
  `ROMSignature.Scheme` realizations matching the native signing and verification algorithms.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dvsNativeKeyGen`,
  `isOraclePPTOn_dvsROMSign`, `isOraclePPTOn_dvsROMSimSign`, `isOraclePPTOn_dvsROMVerify`:
  uniform strict-PPT certificates for all algorithms.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsNativeROMScheme_correct`, `dvsROMSimSign_correct`:
  completeness of both honest signing and verifier simulation under `dvsROMVerify`, proved via
  `DesignatedVerifierSig.verify_sign` and `DesignatedVerifierSig.verify_simSign`.
* `Cslib.Crypto.PrimeOrderGroupFamily.runWith_dvsSign_ideal_eq_simSign_ideal`: exact interactive
  shared-ROM non-transferability for ideal uniform randomness (`signDist_eq_simSignDist` lifted
  to arbitrary starting random-oracle caches).
* `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_runWith_dvsROMSign_dvsROMSimSign`: computational
  interactive non-transferability of the fair-coin `dvsROMSign` and `dvsROMSimSign` within
  statistical distance `6 / 2 ^ n` per query across any stateful oracle reply handler.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.10.2, 10.5, 19.2, and 19.6.1.
* [R. Cramer, I. Damgård, B. Schoenmakers, *Proofs of Partial Knowledge and Simplified Design
  of Witness Hiding Protocols*][CramerDamgardSchoenmakers1994].
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature
  Protocols.DesignatedVerifierSig Interactive
open scoped ENNReal NNReal

/-! ### 1. Word structures, `enc_structure` encodings, and total decoders -/

/-- Word-level DVS public key `(pkSWord, pkVWord)`. -/
@[ext] structure DVSPublicKey where
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool

/-- Encoding of `DVSPublicKey` as framed `(pkSWord, pkVWord)`. -/
enc_structure encDVSPublicKey : DVSPublicKey where
  pkSWord : encBits, pkVWord : encBits

/-- Word-level DVS signing secret key `(skSWord, pkSWord, pkVWord)`. -/
@[ext] structure DVSSecretKey where
  /-- Binary-encoded signer secret scalar `skS`. -/
  skSWord : List Bool
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool

/-- Encoding of `DVSSecretKey` as framed `(skSWord, pkSWord, pkVWord)`. -/
enc_structure encDVSSecretKey : DVSSecretKey where
  skSWord : encBits, pkSWord : encBits, pkVWord : encBits

/-- Word-level compact DVS signature `(c1Word, s1Word, c2Word, s2Word)`. -/
@[ext] structure DVSSigWord where
  /-- Binary-encoded signer-branch challenge share `c₁`. -/
  c1Word : List Bool
  /-- Binary-encoded signer-branch response `s₁`. -/
  s1Word : List Bool
  /-- Binary-encoded verifier-branch challenge share `c₂`. -/
  c2Word : List Bool
  /-- Binary-encoded verifier-branch response `s₂`. -/
  s2Word : List Bool

/-- Encoding of `DVSSigWord` as framed `(c1Word, s1Word, c2Word, s2Word)`. -/
enc_structure encDVSSigWord : DVSSigWord where
  c1Word : encBits, s1Word : encBits, c2Word : encBits, s2Word : encBits

/-- Random-oracle query payload `(pkSWord, pkVWord, r1Word, r2Word, message)`. -/
@[ext] structure DVSHashQuery where
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool
  /-- Encoded signer-branch commitment `R₁`. -/
  r1Word : List Bool
  /-- Encoded verifier-branch commitment `R₂`. -/
  r2Word : List Bool
  /-- Signed message word `m`. -/
  message : List Bool

/-- Encoding of `DVSHashQuery` as framed `(pkSWord, pkVWord, r1Word, r2Word, message)`. -/
enc_structure encDVSHashQuery : DVSHashQuery where
  pkSWord : encBits, pkVWord : encBits, r1Word : encBits, r2Word : encBits, message : encBits

/-- Total polynomial-time decoder for `encDVSPublicKey`. -/
def dvsPKDecoder : Decoder encDVSPublicKey :=
  (Decoder.bits.pair Decoder.bits).map
    (fun (pkS, pkV) => ⟨pkS, pkV⟩)
    (fun pk => (pk.pkSWord, pk.pkVWord))
    (fun ⟨_, _⟩ => rfl)
    (fun ⟨_, _⟩ => rfl)

/-- Total polynomial-time decoder for `encDVSSecretKey`. -/
def dvsSKDecoder : Decoder encDVSSecretKey :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (skS, pkS, pkV) => ⟨skS, pkS, pkV⟩)
    (fun sk => (sk.skSWord, sk.pkSWord, sk.pkVWord))
    (fun ⟨_, _, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => rfl)

/-- Total polynomial-time decoder for `encDVSSigWord`. -/
def dvsSigWordDecoder : Decoder encDVSSigWord :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).map
    (fun (c1, s1, c2, s2) => ⟨c1, s1, c2, s2⟩)
    (fun sw => (sw.c1Word, sw.s1Word, sw.c2Word, sw.s2Word))
    (fun ⟨_, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _⟩ => rfl)

section PolyDecoders

@[fun_prop]
theorem computableInPolyTime_dvsPKDecode {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => dvsPKDecoder.decode (w a)) enc encDVSPublicKey :=
  dvsPKDecoder.computableInPolyTime.comp hw

@[fun_prop]
theorem computableInPolyTime_dvsSKDecode {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => dvsSKDecoder.decode (w a)) enc encDVSSecretKey :=
  dvsSKDecoder.computableInPolyTime.comp hw

@[fun_prop]
theorem computableInPolyTime_dvsSigWordDecode {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => dvsSigWordDecoder.decode (w a)) enc encDVSSigWord :=
  dvsSigWordDecoder.computableInPolyTime.comp hw

end PolyDecoders

/-! ### 2. Bridges to algebraic `DesignatedVerifierSig` -/

/-- Interpret a `DVSSigWord` as an algebraic `DVSSig q` modulo `q`. -/
def dvsSigOfWords (q : ℕ) (w : DVSSigWord) : DVSSig q :=
  ⟨ofBits w.c1Word, ofBits w.s1Word, ofBits w.c2Word, ofBits w.s2Word⟩

/-- Encode an algebraic `DVSSig q` canonically as a `DVSSigWord`. -/
def dvsSigToWords {q : ℕ} (sig : DVSSig q) : DVSSigWord :=
  ⟨sig.c₁.val.bits, sig.s₁.val.bits, sig.c₂.val.bits, sig.s₂.val.bits⟩

/-- Round-trip between `dvsSigToWords` and `dvsSigOfWords`. -/
@[simp] theorem dvsSigOfWords_toWords {q : ℕ} [NeZero q] (sig : DVSSig q) :
    dvsSigOfWords q (dvsSigToWords sig) = sig := by
  ext <;> simp [dvsSigOfWords, dvsSigToWords, ofBits_bits]

variable (F : PrimeOrderGroupFamily)

/-- Word-level recovery of the commitment pair `(R₁, R₂)` from `(pkSWord, pkVWord)` and
`DVSSigWord`: `(s₁ • g - c₁ • pkS, s₂ • g - c₂ • pkV)`. -/
def dvsCommitWords (d : F.Desc) (pkSWord pkVWord : List Bool) (w : DVSSigWord) :
    List Bool × List Bool :=
  (F.schnorrRecoverCommitBits (d, pkSWord, w.c1Word, w.s1Word),
   F.schnorrRecoverCommitBits (d, pkVWord, w.c2Word, w.s2Word))

/-- Word-level commitment recovery is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsCommitWords {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkS pkV : α → List Bool} {w : α → DVSSigWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpkS : ComputableInPolyTime pkS enc encBits)
    (hpkV : ComputableInPolyTime pkV enc encBits)
    (hw : ComputableInPolyTime w enc encDVSSigWord) :
    ComputableInPolyTime (fun a => F.dvsCommitWords (d a) (pkS a) (pkV a) (w a))
      enc (encProd encBits encBits) := by
  unfold dvsCommitWords
  fun_prop

/-- On canonical public keys, `dvsCommitWords` equals the encodings of
`DesignatedVerifierSig.commitOfSig (F.generator d) pkS pkV (dvsSigOfWords (F.order d) w)`. -/
@[simp] theorem dvsCommitWords_encode (d : F.Desc) (pkS pkV : F.Carrier d) (w : DVSSigWord) :
    F.dvsCommitWords d (F.encode d pkS) (F.encode d pkV) w =
      let c := commitOfSig (F.generator d) pkS pkV (dvsSigOfWords (F.order d) w)
      (F.encode d c.R₁, F.encode d c.R₂) := by
  simp [dvsCommitWords, commitOfSig, dvsSigOfWords]

/-! ### 3. Key generation, signing, verifier simulation, and verification -/

/-- Binary-encoded subtraction `(a % q - b % q) mod q`. -/
def dvsScalarSubBits (q a b : ℕ) : List Bool :=
  ((a % q + q - b % q) % q).bits

/-- Arithmetic interpretation of `dvsScalarSubBits` in `ZMod q`. -/
theorem ofBits_dvsScalarSubBits {q : ℕ} [NeZero q] (a b : ℕ) :
    (ofBits (dvsScalarSubBits q a b) : ZMod q) = (a : ZMod q) - b := by
  have hq : 0 < q := NeZero.pos q
  have hle : b % q ≤ a % q + q := (Nat.mod_lt _ hq).le.trans (Nat.le_add_left _ _)
  simp only [dvsScalarSubBits, ofBits_bits, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-- Word equality between `dvsScalarSubBits` and canonical `ZMod.val.bits` subtraction. -/
theorem dvsScalarSubBits_eq_zmod_sub {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) :
    dvsScalarSubBits q a b.val = ((a : ZMod q) - b).val.bits := by
  have h : (((a % q + q - b.val % q) % q : ℕ) : ZMod q) = (a : ZMod q) - b := by
    simpa [dvsScalarSubBits, ofBits_bits] using ofBits_dvsScalarSubBits (q := q) a b.val
  have hv := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_mod] at hv
  simp only [dvsScalarSubBits, hv]

@[fun_prop]
theorem computableInPolyTime_dvsScalarSubBits {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => dvsScalarSubBits (q x) (a x) (b x)) enc encBits := by
  unfold dvsScalarSubBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_dvsScalarSubWords {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {a b : α → List Bool} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => dvsScalarSubBits (q x) (ofBits (a x)) (ofBits (b x)))
      enc encBits :=
  computableInPolyTime_dvsScalarSubBits hq (ComputableInPolyTime.bitsToNat.comp ha)
    (ComputableInPolyTime.bitsToNat.comp hb)

/-- Fair-coin DVS key generation at parameter `n` and description `d`: draws `skS, skV` via
`F.sampleExp n d`, normalizes modulo `q`, and returns `(encDVSPublicKey, encDVSSecretKey)`. -/
noncomputable def dvsNativeKeyGen (n : ℕ) (d : F.Desc) : ProbComp (List Bool × List Bool) := do
  let skS ← F.sampleExp n d
  let skV ← F.sampleExp n d
  let skS' := (skS % F.order d).bits
  let skV' := (skV % F.order d).bits
  let pkS := F.schnorrCommitBits (d, skS')
  let pkV := F.schnorrCommitBits (d, skV')
  return (encDVSPublicKey ⟨pkS, pkV⟩, encDVSSecretKey ⟨skS', pkS, pkV⟩)

/-- Ideal uniform DVS key generation for description `d`: samples uniform `(skS, skV) : (ZMod q)²`
and outputs the encoded `(pkWord, skWord)` pair. -/
noncomputable def dvsIdealKeyGen (d : F.Desc) : PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun skS =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun skV =>
      let pkS := F.encode d (skS • F.generator d)
      let pkV := F.encode d (skV • F.generator d)
      (encDVSPublicKey ⟨pkS, pkV⟩, encDVSSecretKey ⟨F.encScalar d skS, pkS, pkV⟩)

/-- Output distribution of `dvsNativeKeyGen` in terms of `F.sampleExp n d`. -/
theorem eval_dvsNativeKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.dvsNativeKeyGen n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun skS =>
        ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun skV =>
          let pkS := F.encode d (skS • F.generator d)
          let pkV := F.encode d (skV • F.generator d)
          (encDVSPublicKey ⟨pkS, pkV⟩, encDVSSecretKey ⟨F.encScalar d skS, pkS, pkV⟩) := by
  have hbits (k : ℕ) : (k % F.order d).bits = F.encScalar d (k : ZMod (F.order d)) := by
    simp [encScalar, ZMod.val_natCast]
  simp only [dvsNativeKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.map_comp,
    Function.comp_def, hbits, schnorrCommitBits_encScalar]
  refine congrArg (PMF.bind _) (funext fun skS => ?_)
  rw [← PMF.bind_pure_comp]
  rfl

/-- `dvsNativeKeyGen n d` is within statistical distance `2 / 2 ^ n` of `dvsIdealKeyGen d`. -/
theorem closeTo_dvsNativeKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (F.dvsIdealKeyGen d) (ProbComp.eval (F.dvsNativeKeyGen n d)) (2 / 2 ^ n : ℝ≥0) := by
  rw [dvsIdealKeyGen, eval_dvsNativeKeyGen]
  have h1 := F.closeTo_uniform_sampleExp n d
  have h2 : ∀ skS : ZMod (F.order d), CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun skV =>
        (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩,
          encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩))
      (((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun skV =>
        (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩,
          encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩))
      (1 / 2 ^ n : ℝ≥0) := fun skS => h1.map _
  have h12 := h1.bind (δ := (1 / 2 ^ n : ℝ≥0)) fun skS _ => h2 skS
  have hsum : (1 / 2 ^ n : ℝ≥0) + 1 / 2 ^ n = 2 / 2 ^ n := by
    rw [← add_div, one_add_one_eq_two]
  simpa only [← ENNReal.coe_add, hsum] using h12

/-- **DVS key generation is uniform strict PPT** in `(n, d)`. -/
theorem isPPTOn_dvsNativeKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun input => F.dvsNativeKeyGen input.1 input.2) := by
  ppt [dvsNativeKeyGen]

/-- Deterministic word arithmetic for real DVS signing given `(d, sk, msg, rand, roOut)`. -/
def dvsSignWords (d : F.Desc) (sk : DVSSecretKey) (_msg : List Bool) (rand : Rand (F.order d))
    (roOut : List Bool) : List Bool :=
  let cSim' := F.encScalar d rand.cSim
  let sSim' := F.encScalar d rand.sSim
  let r' := F.encScalar d rand.r
  let c1 := dvsScalarSubBits (F.order d) (ofBits roOut) rand.cSim.val
  let s1 := F.schnorrRespondBits (d, sk.skSWord, r', c1)
  encDVSSigWord ⟨c1, s1, cSim', sSim'⟩

/-- Word arithmetic for designated-verifier simulation given `(d, skV, pkS, rand, roOut)`. -/
def dvsSimSignWords (d : F.Desc) (skVWord : List Bool) (rand : Rand (F.order d))
    (roOut : List Bool) : List Bool :=
  let cSim' := F.encScalar d rand.cSim
  let sSim' := F.encScalar d rand.sSim
  let r' := F.encScalar d rand.r
  let c2 := dvsScalarSubBits (F.order d) (ofBits roOut) rand.cSim.val
  let s2 := F.schnorrRespondBits (d, skVWord, r', c2)
  encDVSSigWord ⟨cSim', sSim', c2, s2⟩

/-- On canonical keys `skS, pkS = skS • g, pkV`, `dvsSignWords` decodes to
`DesignatedVerifierSig.sign`. -/
@[simp] theorem dvsSigOfWords_dvsSignWords (d : F.Desc) (skS : ZMod (F.order d))
    (pkV : F.Carrier d) (msg : List Bool) (rand : Rand (F.order d)) (roOut : List Bool) :
    dvsSigOfWords (F.order d)
        (dvsSigWordDecoder.decode (F.dvsSignWords d
          ⟨F.encScalar d skS, F.encode d (skS • F.generator d), F.encode d pkV⟩
          msg rand roOut)) =
      sign (F.generator d) (fun _ _ _ _ _ => (ofBits roOut : ZMod (F.order d)))
        skS pkV msg rand := by
  have hv : ∀ x : ZMod (F.order d), x.val.bits = F.encScalar d x := fun _ => rfl
  simp only [dvsSignWords, dvsSigWordDecoder.decode_enc, dvsSigOfWords, sign]
  ext
  · simpa [ZMod.natCast_zmod_val] using
      ofBits_dvsScalarSubBits (q := F.order d) (ofBits roOut) rand.cSim.val
  · rw [dvsScalarSubBits_eq_zmod_sub, hv, schnorrRespondBits_encScalar]
    simp [encScalar, ofBits_bits]
  · simp [encScalar, ofBits_bits]
  · simp [encScalar, ofBits_bits]

/-- On canonical verifier secret key `skV`, `dvsSimSignWords` decodes to
`DesignatedVerifierSig.simSign`. -/
theorem dvsSigOfWords_dvsSimSignWords (d : F.Desc) (pkS : F.Carrier d)
    (skV : ZMod (F.order d)) (msg : List Bool) (rand : Rand (F.order d)) (roOut : List Bool) :
    dvsSigOfWords (F.order d)
        (dvsSigWordDecoder.decode (F.dvsSimSignWords d (F.encScalar d skV) rand roOut)) =
      simSign (F.generator d) (fun _ _ _ _ _ => (ofBits roOut : ZMod (F.order d)))
        pkS skV msg rand := by
  have hv : ∀ x : ZMod (F.order d), x.val.bits = F.encScalar d x := fun _ => rfl
  simp only [dvsSimSignWords, dvsSigWordDecoder.decode_enc, dvsSigOfWords, simSign]
  ext
  · simp [encScalar, ofBits_bits]
  · simp [encScalar, ofBits_bits]
  · simpa [ZMod.natCast_zmod_val] using
      ofBits_dvsScalarSubBits (q := F.order d) (ofBits roOut) rand.cSim.val
  · rw [dvsScalarSubBits_eq_zmod_sub, hv, schnorrRespondBits_encScalar]
    simp [encScalar, ofBits_bits]

private def dvsROMSignQuery (d : F.Desc) (pkS pkV msg : List Bool) (r cSim sSim : ℕ) :
    List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let r1 := F.schnorrCommitBits (d, r')
  let r2 := F.schnorrRecoverCommitBits (d, pkV, cSim', sSim')
  encDVSHashQuery ⟨pkS, pkV, r1, r2, msg⟩

@[fun_prop]
private theorem computableInPolyTime_dvsROMSignQuery {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkS pkV msg : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpkS : ComputableInPolyTime pkS enc encBits)
    (hpkV : ComputableInPolyTime pkV enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSignQuery (d a) (pkS a) (pkV a) (msg a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  unfold dvsROMSignQuery
  fun_prop

private def dvsROMSimSignQuery (d : F.Desc) (pkS pkV msg : List Bool) (r cSim sSim : ℕ) :
    List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let r1 := F.schnorrRecoverCommitBits (d, pkS, cSim', sSim')
  let r2 := F.schnorrCommitBits (d, r')
  encDVSHashQuery ⟨pkS, pkV, r1, r2, msg⟩

@[fun_prop]
private theorem computableInPolyTime_dvsROMSimSignQuery {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {pkS pkV msg : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpkS : ComputableInPolyTime pkS enc encBits)
    (hpkV : ComputableInPolyTime pkV enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSimSignQuery (d a) (pkS a) (pkV a) (msg a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  unfold dvsROMSimSignQuery
  fun_prop

private def dvsROMSigFinish (d : F.Desc) (skWord c : List Bool) (r cSim sSim : ℕ) : List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let c1 := dvsScalarSubBits (F.order d) (ofBits c) (ofBits cSim')
  let s1 := F.schnorrRespondBits (d, skWord, r', c1)
  encDVSSigWord ⟨c1, s1, cSim', sSim'⟩

@[fun_prop]
private theorem computableInPolyTime_dvsROMSigFinish {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {skWord c : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsk : ComputableInPolyTime skWord enc encBits)
    (hc : ComputableInPolyTime c enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSigFinish (d a) (skWord a) (c a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  unfold dvsROMSigFinish
  fun_prop

private def dvsROMSimFinish (d : F.Desc) (skVWord c : List Bool) (r cSim sSim : ℕ) : List Bool :=
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let c2 := dvsScalarSubBits (F.order d) (ofBits c) (ofBits cSim')
  let s2 := F.schnorrRespondBits (d, skVWord, r', c2)
  encDVSSigWord ⟨cSim', sSim', c2, s2⟩

@[fun_prop]
private theorem computableInPolyTime_dvsROMSimFinish {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {skVWord c : α → List Bool} {r cSim sSim : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hskV : ComputableInPolyTime skVWord enc encBits)
    (hc : ComputableInPolyTime c enc encBits)
    (hr : ComputableInPolyTime r enc encNat)
    (hcSim : ComputableInPolyTime cSim enc encNat)
    (hsSim : ComputableInPolyTime sSim enc encNat) :
    ComputableInPolyTime (fun a => F.dvsROMSimFinish (d a) (skVWord a) (c a)
        (r a) (cSim a) (sSim a)) enc encBits := by
  unfold dvsROMSimFinish
  fun_prop

/-- Native DVS signing against the shared hash oracle (channel `()`). Reads at most `w` bits of
the oracle reply. -/
noncomputable def dvsROMSign (n : ℕ) (d : F.Desc) (w : ℕ) (skWord msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let sk := dvsSKDecoder.decode skWord
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let cSim ← ProbOracleComp.sample (F.sampleExp n d)
  let sSim ← ProbOracleComp.sample (F.sampleExp n d)
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let r1 := F.schnorrCommitBits (d, r')
  let r2 := F.schnorrRecoverCommitBits (d, sk.pkVWord, cSim', sSim')
  let c ← List.take w <$>
    ProbOracleComp.query ((), encDVSHashQuery ⟨sk.pkSWord, sk.pkVWord, r1, r2, msg⟩)
  let c1 := dvsScalarSubBits (F.order d) (ofBits c) (ofBits cSim')
  let s1 := F.schnorrRespondBits (d, sk.skSWord, r', c1)
  return encDVSSigWord ⟨c1, s1, cSim', sSim'⟩

/-- Native designated-verifier simulation using `skVWord` and `pkWord` (without `skS`). -/
noncomputable def dvsROMSimSign (n : ℕ) (d : F.Desc) (w : ℕ) (skVWord pkWord msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let pk := dvsPKDecoder.decode pkWord
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let cSim ← ProbOracleComp.sample (F.sampleExp n d)
  let sSim ← ProbOracleComp.sample (F.sampleExp n d)
  let r' := (r % F.order d).bits
  let cSim' := (cSim % F.order d).bits
  let sSim' := (sSim % F.order d).bits
  let r1 := F.schnorrRecoverCommitBits (d, pk.pkSWord, cSim', sSim')
  let r2 := F.schnorrCommitBits (d, r')
  let c ← List.take w <$>
    ProbOracleComp.query ((), encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r1, r2, msg⟩)
  let c2 := dvsScalarSubBits (F.order d) (ofBits c) (ofBits cSim')
  let s2 := F.schnorrRespondBits (d, skVWord, r', c2)
  return encDVSSigWord ⟨cSim', sSim', c2, s2⟩

/-- Pure word verification arithmetic after receiving the random-oracle challenge `roOut`. -/
def dvsVerifyBits (d : F.Desc) (sigWord roOut : List Bool) : Bool :=
  let sw := dvsSigWordDecoder.decode sigWord
  (ofBits sw.c1Word + ofBits sw.c2Word) % F.order d == ofBits roOut % F.order d

/-- `dvsVerifyBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dvsVerifyBits {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {sigWord roOut : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsig : ComputableInPolyTime sigWord enc encBits)
    (hro : ComputableInPolyTime roOut enc encBits) :
    ComputableInPolyTime (fun a => F.dvsVerifyBits (d a) (sigWord a) (roOut a)) enc encBool := by
  unfold dvsVerifyBits
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hc1 : ComputableInPolyTime (fun a => ofBits (dvsSigWordDecoder.decode (sigWord a)).c1Word)
      enc encNat := ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hc2 : ComputableInPolyTime (fun a => ofBits (dvsSigWordDecoder.decode (sigWord a)).c2Word)
      enc encNat := ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hro' : ComputableInPolyTime (fun a => ofBits (roOut a)) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp hro
  realize_ppt

/-- Native DVS verification against the shared hash oracle (channel `()`). -/
def dvsROMVerify (d : F.Desc) (w : ℕ) (pkWord msg sigWord : List Bool) :
    FunctionOracleComp Unit Bool := do
  let pk := dvsPKDecoder.decode pkWord
  let sw := dvsSigWordDecoder.decode sigWord
  let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
  let c ← List.take w <$>
    ProbOracleComp.query ((), encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩)
  return F.dvsVerifyBits d sigWord c

private noncomputable def dvsROMSignAux (n : ℕ) (d : F.Desc) (w : ℕ) (skWord msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let sk := dvsSKDecoder.decode skWord
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let cSim ← ProbOracleComp.sample (F.sampleExp n d)
  let sSim ← ProbOracleComp.sample (F.sampleExp n d)
  let c ← List.take w <$>
    ProbOracleComp.query ((), F.dvsROMSignQuery d sk.pkSWord sk.pkVWord msg r cSim sSim)
  return F.dvsROMSigFinish d sk.skSWord c r cSim sSim

private noncomputable def dvsROMSimSignAux (n : ℕ) (d : F.Desc) (w : ℕ)
    (skVWord pkWord msg : List Bool) : FunctionOracleComp Unit (List Bool) := do
  let pk := dvsPKDecoder.decode pkWord
  let r ← ProbOracleComp.sample (F.sampleExp n d)
  let cSim ← ProbOracleComp.sample (F.sampleExp n d)
  let sSim ← ProbOracleComp.sample (F.sampleExp n d)
  let c ← List.take w <$>
    ProbOracleComp.query ((), F.dvsROMSimSignQuery d pk.pkSWord pk.pkVWord msg r cSim sSim)
  return F.dvsROMSimFinish d skVWord c r cSim sSim

/-- `dvsROMSign` is uniformly strict oracle-PPT in `(n, d, w, skWord, msg)`. -/
theorem isOraclePPTOn_dvsROMSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary (encProd encBits encBits)))) encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool =>
        F.dvsROMSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have h : (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool =>
      F.dvsROMSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
      fun p => F.dvsROMSignAux p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := rfl
  rw [h]
  ppt [PrimeOrderGroupFamily.dvsROMSignAux]

/-- `dvsROMSimSign` is uniformly strict oracle-PPT in `(n, d, w, skVWord, pkWord, msg)`. -/
theorem isOraclePPTOn_dvsROMSimSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc
        (encProd encUnary (encProd encBits (encProd encBits encBits))))) encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.dvsROMSimSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have h : (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
      F.dvsROMSimSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) =
      fun p => F.dvsROMSimSignAux p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := rfl
  rw [h]
  ppt [PrimeOrderGroupFamily.dvsROMSimSignAux]

/-- `dvsROMVerify` is uniformly strict oracle-PPT in `(d, w, pkWord, msg, sigWord)`. -/
theorem isOraclePPTOn_dvsROMVerify :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits)))) encBool
      (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.dvsROMVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  ppt [PrimeOrderGroupFamily.dvsROMVerify]

/-! ### 4. `ROMSignature.Scheme` realizations, completeness, and non-transferability -/

/-- Sample `Rand q` from three independent `F.sampleExp n d` draws modulo `F.order d`. -/
noncomputable def dvsSampledRand (n : ℕ) (d : F.Desc) : PMF (Rand (F.order d)) :=
  ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun r =>
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun cSim =>
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun sSim =>
        ⟨r, cSim, sSim⟩

private theorem uniformOfFintype_rand_eq {q : ℕ} [NeZero q] :
    PMF.uniformOfFintype (Rand q) =
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun cSim =>
          (PMF.uniformOfFintype (ZMod q)).map fun sSim => ⟨r, cSim, sSim⟩ := by
  let e : ZMod q × ZMod q × ZMod q ≃ Rand q :=
    { toFun := fun (r, cSim, sSim) => ⟨r, cSim, sSim⟩
      invFun := fun r => (r.r, r.cSim, r.sSim)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  relabel_uniform e

/-- `dvsSampledRand n d` is within statistical distance `3 / 2 ^ n` of uniform `Rand q`. -/
theorem closeTo_dvsSampledRand (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (Rand (F.order d))) (F.dvsSampledRand n d)
      (3 / 2 ^ n : ℝ≥0) := by
  rw [uniformOfFintype_rand_eq, dvsSampledRand]
  have h1 := F.closeTo_uniform_sampleExp n d
  have h23 : ∀ r : ZMod (F.order d), CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun cSim =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun sSim =>
          (⟨r, cSim, sSim⟩ : Rand (F.order d)))
      (((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
        fun cSim => ((ProbComp.eval (F.sampleExp n d)).map
          (Nat.cast : ℕ → ZMod (F.order d))).map fun sSim =>
          (⟨r, cSim, sSim⟩ : Rand (F.order d)))
      (2 / 2 ^ n : ℝ≥0) := fun r => by
    have h := h1.bind (δ := (1 / 2 ^ n : ℝ≥0)) fun cSim _ => h1.map fun sSim =>
      (⟨r, cSim, sSim⟩ : Rand (F.order d))
    have hsum₁ : (1 / 2 ^ n : ℝ≥0) + 1 / 2 ^ n = 2 / 2 ^ n := by
      rw [← add_div, one_add_one_eq_two]
    simpa only [← ENNReal.coe_add, hsum₁] using h
  have h123 := h1.bind (δ := (2 / 2 ^ n : ℝ≥0)) fun r _ => h23 r
  have hsum₂ : (1 / 2 ^ n : ℝ≥0) + 2 / 2 ^ n = 3 / 2 ^ n := by
    rw [← add_div]; norm_num
  simpa only [← ENNReal.coe_add, hsum₂] using h123

/-- Word-level DVS `ROMSignature.Scheme` parameterized by explicit key and randomness laws. -/
noncomputable def dvsEncodedROMScheme (d : F.Desc) (w : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (randLaw : PMF (Rand (F.order d))) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString w) where
  keyGen := keyLaw
  SignCoins := Rand (F.order d)
  signCoins _ _ := randLaw
  sign skWord msg rand :=
    let sk := dvsSKDecoder.decode skWord
    let r1 := F.schnorrCommitBits (d, F.encScalar d rand.r)
    let r2 := F.schnorrRecoverCommitBits (d, sk.pkVWord, F.encScalar d rand.cSim,
      F.encScalar d rand.sSim)
    (fun c => F.dvsSignWords d sk msg rand (List.ofFn c)) <$>
      OracleComp.query (encDVSHashQuery ⟨sk.pkSWord, sk.pkVWord, r1, r2, msg⟩)
  verify pkWord msg sigWord :=
    let pk := dvsPKDecoder.decode pkWord
    let sw := dvsSigWordDecoder.decode sigWord
    let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
    (fun c => F.dvsVerifyBits d sigWord (List.ofFn c)) <$>
      OracleComp.query (encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩)

/-- **The native DVS signature scheme in the random-oracle model**: keys come from `dvsNativeKeyGen`
and signing coins come from `dvsSampledRand`. -/
noncomputable def dvsNativeROMScheme (n : ℕ) (d : F.Desc) (w : ℕ) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString w) :=
  F.dvsEncodedROMScheme d w (ProbComp.eval (F.dvsNativeKeyGen n d)) (F.dvsSampledRand n d)

private theorem runWith_dvsSampled_query (n : ℕ) (d : F.Desc) (w : ℕ) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store)
    (mkQuery : List Bool → List Bool → List Bool → List Bool)
    (mkSig : List Bool → List Bool → List Bool → List Bool → List Bool) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (do
          let r ← ProbOracleComp.sample (F.sampleExp n d)
          let cSim ← ProbOracleComp.sample (F.sampleExp n d)
          let sSim ← ProbOracleComp.sample (F.sampleExp n d)
          let r' := (r % F.order d).bits
          let cSim' := (cSim % F.order d).bits
          let sSim' := (sSim % F.order d).bits
          let c ← List.take w <$> ProbOracleComp.query ((), mkQuery r' cSim' sSim')
          return mkSig r' cSim' sSim' c) state =
      (F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          ((fun c => mkSig (F.encScalar d rand.r) (F.encScalar d rand.cSim)
              (F.encScalar d rand.sSim) (List.ofFn c)) <$>
            OracleComp.query (mkQuery (F.encScalar d rand.r) (F.encScalar d rand.cSim)
              (F.encScalar d rand.sSim))) state := by
  unfold dvsSampledRand
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun cSim =>
    congrArg (PMF.bind _) (funext fun sSim => ?_)))
  have hbits : ∀ x : ℕ, (x % F.order d).bits = F.encScalar d (x : ZMod (F.order d)) := fun x => by
    simp [encScalar, ZMod.val_natCast]
  simp only [hbits, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, pmf_norm, OracleComp.runWith_map, OracleComp.runWith_query]
  congr 1 with ans : 1
  rcases ans with ⟨c, st⟩
  have htake : (List.ofFn c).take w = List.ofFn c := List.take_of_length_le (by simp)
  simp [htake, Prod.map_apply]

/-- Exact realization of `dvsROMSign` under any stateful `BitString w` hash handler. -/
theorem runWith_dvsROMSign (n : ℕ) (d : F.Desc) (w : ℕ) (keyLaw : PMF (List Bool × List Bool))
    (skWord msg : List Bool) {Store : Type} (reply : List Bool → StateT Store PMF (BitString w))
    (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSign n d w skWord msg) state =
      (F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          ((F.dvsEncodedROMScheme d w keyLaw (F.dvsSampledRand n d)).sign skWord msg rand)
          state := by
  let sk := dvsSKDecoder.decode skWord
  rw [dvsROMSign, F.runWith_dvsSampled_query n d w reply state
    (fun r' cSim' sSim' => encDVSHashQuery
      ⟨sk.pkSWord, sk.pkVWord, F.schnorrCommitBits (d, r'),
        F.schnorrRecoverCommitBits (d, sk.pkVWord, cSim', sSim'), msg⟩)
    (fun r' cSim' sSim' c =>
      let c1 := dvsScalarSubBits (F.order d) (ofBits c) (ofBits cSim')
      encDVSSigWord ⟨c1, F.schnorrRespondBits (d, sk.skSWord, r', c1), cSim', sSim'⟩)]
  refine congrArg (PMF.bind _) (funext fun rand => ?_)
  have hcSimVal : ofBits (F.encScalar d rand.cSim) = rand.cSim.val := by
    simp [encScalar, ofBits_bits]
  simp only [dvsEncodedROMScheme, dvsSignWords, sk, hcSimVal]

/-- Exact realization of `dvsROMVerify` under any stateful `BitString w` hash handler. -/
theorem runWith_dvsROMVerify (d : F.Desc) (w : ℕ) (keyLaw : PMF (List Bool × List Bool))
    (randLaw : PMF (Rand (F.order d))) (pkWord msg sigWord : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMVerify d w pkWord msg sigWord) state =
      OracleComp.runWith reply
        ((F.dvsEncodedROMScheme d w keyLaw randLaw).verify pkWord msg sigWord) state := by
  simp only [dvsROMVerify, dvsEncodedROMScheme, Function.comp_def, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.bind_map, PMF.map_comp, OracleComp.runWith_map, OracleComp.runWith_query]
  congr 1 with ans : 1
  rcases ans with ⟨c, st⟩
  have htake : (List.ofFn c).take w = List.ofFn c := List.take_of_length_le (by simp)
  simp [htake, Prod.map_apply]

/-- Ideal-randomness simulation algorithm matching `dvsROMSimSign` on canonical keys. -/
noncomputable def dvsSimSignIdeal (d : F.Desc) (w : ℕ) (skVWord pkWord msg : List Bool)
    (rand : Rand (F.order d)) : OracleComp (fun _ : List Bool => BitString w) (List Bool) :=
  let pk := dvsPKDecoder.decode pkWord
  let r1 := F.schnorrRecoverCommitBits (d, pk.pkSWord, F.encScalar d rand.cSim,
    F.encScalar d rand.sSim)
  let r2 := F.schnorrCommitBits (d, F.encScalar d rand.r)
  (fun c => F.dvsSimSignWords d skVWord rand (List.ofFn c)) <$>
    OracleComp.query (encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r1, r2, msg⟩)

/-- Exact realization of `dvsROMSimSign` in terms of `dvsSimSignIdeal` and `dvsSampledRand`. -/
theorem runWith_dvsROMSimSign (n : ℕ) (d : F.Desc) (w : ℕ) (skVWord pkWord msg : List Bool)
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSimSign n d w skVWord pkWord msg) state =
      (F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply (F.dvsSimSignIdeal d w skVWord pkWord msg rand) state := by
  let pk := dvsPKDecoder.decode pkWord
  rw [dvsROMSimSign, F.runWith_dvsSampled_query n d w reply state
    (fun r' cSim' sSim' => encDVSHashQuery
      ⟨pk.pkSWord, pk.pkVWord, F.schnorrRecoverCommitBits (d, pk.pkSWord, cSim', sSim'),
        F.schnorrCommitBits (d, r'), msg⟩)
    (fun r' cSim' sSim' c =>
      let c2 := dvsScalarSubBits (F.order d) (ofBits c) (ofBits cSim')
      encDVSSigWord ⟨cSim', sSim', c2, F.schnorrRespondBits (d, skVWord, r', c2)⟩)]
  refine congrArg (PMF.bind _) (funext fun rand => ?_)
  have hcSimVal : ofBits (F.encScalar d rand.cSim) = rand.cSim.val := by
    simp [encScalar, ofBits_bits]
  simp only [dvsSimSignIdeal, dvsSimSignWords, pk, hcSimVal]

/-- On canonical keys, verification in the shared oracle agrees with
`DesignatedVerifierSig.verify`. -/
theorem dvsVerifyBits_eq_verify (d : F.Desc) (pkS pkV : F.Carrier d) (msg sigWord : List Bool)
    (roOut : List Bool) :
    F.dvsVerifyBits d sigWord roOut =
      decide (verify (F.generator d) (fun _ _ _ _ _ => (ofBits roOut : ZMod (F.order d)))
        pkS pkV msg (dvsSigOfWords (F.order d) (dvsSigWordDecoder.decode sigWord))) := by
  simp only [dvsVerifyBits, verify, dvsSigOfWords, beq_eq_decide]
  congr 1
  rw [propext_iff]
  simp only [← ZMod.natCast_eq_natCast_iff', Nat.cast_add]

/-- **Completeness of `dvsNativeROMScheme`**: every honest signature emitted by
`dvsNativeROMScheme` verifies with probability `1` in the shared random oracle, via
`DesignatedVerifierSig.verify_sign`. -/
theorem dvsNativeROMScheme_correct (n : ℕ) (d : F.Desc) (w : ℕ) :
    (F.dvsNativeROMScheme n d w).Correct := by
  rintro ⟨pkWord, skWord⟩ hkeys msg rand _ cache ⟨sig₁, st₁⟩ hsigned ⟨v, st₂⟩ hverified
  supp_cases hkeys [dvsNativeROMScheme, dvsEncodedROMScheme, eval_dvsNativeKeyGen]
    with ⟨skS, -, skV, -, rfl, rfl⟩
  simp only [← OracleComp.runWith_eq_run_interpret, dvsNativeROMScheme, dvsEncodedROMScheme,
    dvsSKDecoder.decode_enc, dvsPKDecoder.decode_enc, OracleComp.runWith_map,
    OracleComp.runWith_query] at hsigned hverified
  supp_cases hsigned with ⟨⟨c₁, st₁'⟩, hc₁, rfl, rfl⟩
  supp_cases hverified with ⟨⟨c₂, st₂'⟩, hc₂, rfl, rfl⟩
  have hsig : dvsSigOfWords (F.order d) (dvsSigWordDecoder.decode
      (F.dvsSignWords d ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
        F.encode d (skV • F.generator d)⟩ msg rand (List.ofFn c₁))) =
      sign (F.generator d) (fun _ _ _ _ _ => (ofBits (List.ofFn c₁) : ZMod (F.order d)))
        skS (skV • F.generator d) msg rand :=
    F.dvsSigOfWords_dvsSignWords d skS (skV • F.generator d) msg rand (List.ofFn c₁)
  change (c₂, st₂') ∈ (oracle (BitString w) _ st₁').support at hc₂
  have hcEq : c₂ = c₁ := by
    have hcomm := commitOfSig_sign (F.generator d)
      (fun _ _ _ _ _ => (ofBits (List.ofFn c₁) : ZMod (F.order d)))
      skS (skV • F.generator d) msg rand
    rw [dvsCommitWords_encode, hsig] at hc₂
    dsimp only at hc₂
    rw [hcomm] at hc₂
    have hr1 : F.schnorrCommitBits (d, F.encScalar d rand.r) =
        F.encode d (rand.r • F.generator d) :=
      schnorrCommitBits_encScalar F d rand.r
    have hr2 : F.schnorrRecoverCommitBits (d, F.encode d (skV • F.generator d),
        F.encScalar d rand.cSim, F.encScalar d rand.sSim) =
        F.encode d (rand.sSim • F.generator d - rand.cSim • (skV • F.generator d)) := by
      simp [schnorrRecoverCommitBits_encode, encScalar, ofBits_bits]
    rw [hr1, hr2] at hc₁
    dsimp only [oracle] at hc₁
    have hl :=
      (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₁).1
    change (c₂, st₂') ∈ ((oracle (BitString w) _).run st₁').support at hc₂
    rw [run_oracle_of_lookup_eq_some hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₂
    exact hc₂.1
  subst hcEq
  dsimp only
  rw [F.dvsVerifyBits_eq_verify d (skS • F.generator d) (skV • F.generator d) msg, hsig]
  exact decide_eq_true (verify_sign (F.generator d) _ skS (skV • F.generator d) msg rand)

/-- **Completeness of verifier simulation (`dvsROMSimSign`)**: under canonical `(pkS, skV)`,
a simulated signature followed by `dvsROMVerify` passes with probability `1`. -/
theorem dvsROMSimSign_correct (n : ℕ) (d : F.Desc) (w : ℕ) (pkS : F.Carrier d)
    (skV : ZMod (F.order d)) (msg : List Bool) (state : List (List Bool × BitString w)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (oracle (BitString w) q.2 st).map (Prod.map List.ofFn id))
      (do
        let sig ← F.dvsROMSimSign n d w (F.encScalar d skV)
          (encDVSPublicKey ⟨F.encode d pkS, F.encode d (skV • F.generator d)⟩) msg
        F.dvsROMVerify d w
          (encDVSPublicKey ⟨F.encode d pkS, F.encode d (skV • F.generator d)⟩) msg sig)
      state).bind (fun res => PMF.pure res.1) true = 1 := by
  let pkWord := encDVSPublicKey ⟨F.encode d pkS, F.encode d (skV • F.generator d)⟩
  rw [ProbOracleComp.runWith_bind, runWith_dvsROMSimSign]
  simp only [PMF.bind_bind]
  refine le_antisymm (PMF.coe_le_one _ _)
    (Probability.PMF.le_bind_apply_on_support _ fun rand _ => ?_)
  rw [dvsSimSignIdeal]
  dsimp only
  rw [OracleComp.runWith_map, OracleComp.runWith_query, PMF.bind_map]
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨c₁, st₁⟩ hc₁ => ?_
  simp only [Function.comp_def, Prod.map, dvsPKDecoder.decode_enc] at hc₁ ⊢
  rw [runWith_dvsROMVerify (keyLaw := PMF.pure ([], [])) (randLaw := PMF.pure rand)]
  simp only [dvsEncodedROMScheme, dvsPKDecoder.decode_enc, OracleComp.runWith_map,
    OracleComp.runWith_query, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.le_bind_apply_on_support _ fun ⟨c₂, st₂⟩ hc₂ => ?_
  simp only [PMF.pure_apply, Prod.map]
  have hcomm := commitOfSig_simSign (F.generator d)
    (fun _ _ _ _ _ => (ofBits (List.ofFn c₁) : ZMod (F.order d))) pkS skV msg rand
  rw [← dvsSigOfWords_dvsSimSignWords F d pkS skV msg rand (List.ofFn c₁)] at hcomm
  have hr : F.dvsCommitWords d (F.encode d pkS) (F.encode d (skV • F.generator d))
      (dvsSigWordDecoder.decode (F.dvsSimSignWords d (F.encScalar d skV) rand (List.ofFn c₁))) =
      (F.schnorrRecoverCommitBits (d, F.encode d pkS, F.encScalar d rand.cSim,
        F.encScalar d rand.sSim), F.schnorrCommitBits (d, F.encScalar d rand.r)) := by
    rw [dvsCommitWords_encode, hcomm]
    dsimp only
    exact Prod.ext (by simp [schnorrRecoverCommitBits_encode, encScalar, ofBits_bits])
      (F.schnorrCommitBits_encScalar d rand.r).symm
  change (c₂, st₂) ∈ ((oracle (BitString w) _).run st₁).support at hc₂
  rw [hr] at hc₂
  dsimp only [oracle] at hc₁
  have hl :=
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₁).1
  rw [run_oracle_of_lookup_eq_some hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hc₂
  have hcEq : c₂ = c₁ := hc₂.1
  subst hcEq
  rw [F.dvsVerifyBits_eq_verify d pkS (skV • F.generator d) msg,
    F.dvsSigOfWords_dvsSimSignWords d pkS skV msg rand]
  simp [verify_simSign]

/-- Change of variables inside the shared random oracle: ideal real signing (`skS`) equals ideal
verifier simulation (`skV`) identically across all starting oracle caches. -/
theorem runWith_dvsSign_ideal_eq_simSign_ideal (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) (msg : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          ((F.dvsEncodedROMScheme d w (PMF.pure ([], [])) (PMF.uniformOfFintype _)).sign
            (encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state) =
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV)
            (encDVSPublicKey ⟨F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩)
            msg rand) state) := by
  let pkSWord := F.encode d (skS • F.generator d)
  let pkVWord := F.encode d (skV • F.generator d)
  let skWord := encDVSSecretKey ⟨F.encScalar d skS, pkSWord, pkVWord⟩
  let pkWord := encDVSPublicKey ⟨pkSWord, pkVWord⟩
  let eL : (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) ≃ Rand (F.order d) :=
    { toFun := fun ((r₁, r₂), cSim) => ⟨r₁, cSim, r₂ + cSim * skV⟩
      invFun := fun rand => ((rand.r, rand.sSim - rand.cSim * skV), rand.cSim)
      left_inv := fun ((_, _), _) => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  let eR : (ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d) ≃ Rand (F.order d) :=
    { toFun := fun ((r₁, r₂), cSim) => ⟨r₂, cSim, r₁ + cSim * skS⟩
      invFun := fun rand => ((rand.sSim - rand.cSim * skS, rand.r), rand.cSim)
      left_inv := fun ((_, _), _) => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  have hL :
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          ((F.dvsEncodedROMScheme d w (PMF.pure ([], [])) (PMF.uniformOfFintype _)).sign
            skWord msg rand) state) =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cSim =>
          OracleComp.runWith reply
            ((F.dvsEncodedROMScheme d w (PMF.pure ([], [])) (PMF.uniformOfFintype _)).sign
              skWord msg (eL (p, cSim))) state := by
    relabel_uniform eL
  have hR :
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV) pkWord msg rand) state) =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cSim =>
          OracleComp.runWith reply
            (F.dvsSimSignIdeal d w (F.encScalar d skV) pkWord msg (eR (p, cSim))) state := by
    relabel_uniform eR
  rw [show (PMF.uniformOfFintype (Rand (F.order d))).bind _ = _ from hL,
    show (PMF.uniformOfFintype (Rand (F.order d))).bind _ = _ from hR]
  have hpt : ∀ (s c r : ZMod (F.order d)),
      F.schnorrRecoverCommitBits (d, F.encode d (s • F.generator d), F.encScalar d c,
        F.encScalar d (r + c * s)) = F.encode d (r • F.generator d) := fun s c r => by
    simp [schnorrRecoverCommitBits_encode, encScalar, ofBits_bits, add_smul, mul_smul]
  simp only [dvsEncodedROMScheme, dvsSimSignIdeal, skWord, pkWord, pkSWord, pkVWord,
    dvsSKDecoder.decode_enc, dvsPKDecoder.decode_enc, eL, eR, Equiv.coe_fn_mk,
    hpt skV, hpt skS, schnorrCommitBits_encScalar, OracleComp.runWith_map,
    OracleComp.runWith_query]
  pmf_swap with p
  rcases p with ⟨r₁, r₂⟩
  pmf_hoist (reply _ state)
  pmf_swap with ans
  rcases ans with ⟨c, st⟩
  relabel_uniform (Equiv.subLeft (ofBits (List.ofFn c) : ZMod (F.order d))) with c₁
  congr 1
  refine Prod.ext ?_ rfl
  have hv : ∀ x : ZMod (F.order d), x.val.bits = F.encScalar d x := fun _ => rfl
  have hof (x : ZMod (F.order d)) : (ofBits (F.encScalar d x) : ZMod (F.order d)) = x := by
    simp [encScalar, ofBits_bits]
  simp only [dvsSignWords, dvsSimSignWords, Equiv.subLeft_apply, dvsScalarSubBits_eq_zmod_sub,
    sub_sub_cancel, hv, hof, schnorrRespondBits_encScalar, mul_comm, Prod.map_apply]

/-- **Computational interactive non-transferability**: under any stateful `BitString w` hash handler
and any starting cache `state`, native signing (`dvsROMSign` with `skS`) and native verifier
simulation (`dvsROMSimSign` with `skV`) are within statistical distance `6 / 2 ^ n`. -/
theorem closeTo_runWith_dvsROMSign_dvsROMSimSign (n : ℕ) (d : F.Desc) (w : ℕ)
    (skS skV : ZMod (F.order d)) (msg : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString w)) (state : Store) :
    CloseTo
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSign n d w (encDVSSecretKey ⟨F.encScalar d skS,
          F.encode d (skS • F.generator d), F.encode d (skV • F.generator d)⟩) msg) state)
      (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
        (F.dvsROMSimSign n d w (F.encScalar d skV)
          (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
            F.encode d (skV • F.generator d)⟩) msg) state)
      (6 / 2 ^ n : ℝ≥0) := by
  rw [F.runWith_dvsROMSign n d w (PMF.pure ([], [])), F.runWith_dvsROMSimSign]
  have hL : CloseTo
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          ((F.dvsEncodedROMScheme d w (PMF.pure ([], [])) (PMF.uniformOfFintype _)).sign
            (encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      ((F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          ((F.dvsEncodedROMScheme d w (PMF.pure ([], [])) (F.dvsSampledRand n d)).sign
            (encDVSSecretKey ⟨F.encScalar d skS, F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      (3 / 2 ^ n : ℝ≥0) := (F.closeTo_dvsSampledRand n d).bind_left _
  have hR : CloseTo
      ((PMF.uniformOfFintype (Rand (F.order d))).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV)
            (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      ((F.dvsSampledRand n d).bind fun rand =>
        OracleComp.runWith reply
          (F.dvsSimSignIdeal d w (F.encScalar d skV)
            (encDVSPublicKey ⟨F.encode d (skS • F.generator d),
              F.encode d (skV • F.generator d)⟩) msg rand) state)
      (3 / 2 ^ n : ℝ≥0) := (F.closeTo_dvsSampledRand n d).bind_left _
  rw [← F.runWith_dvsSign_ideal_eq_simSign_ideal d w skS skV msg reply state] at hR
  have hsum : (3 / 2 ^ n : ℝ≥0) + 3 / 2 ^ n = 6 / 2 ^ n := by
    rw [← add_div]; norm_num
  simpa only [← ENNReal.coe_add, hsum] using hL.symm.trans hR

end Cslib.Crypto.PrimeOrderGroupFamily
