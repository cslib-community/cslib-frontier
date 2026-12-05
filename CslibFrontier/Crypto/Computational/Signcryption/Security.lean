/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signcryption.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
public import CslibFrontier.Languages.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Outsider IND-CPA security of Zheng signcryption in the random oracle model

This module formalizes outsider chosen-plaintext security (`SigncryptROMINDCPA`) for the word-level
Zheng signcryption schemes `SDSS1` and `SDSS2` (`CslibFrontier/Crypto/Computational/Signcryption/
Scheme.lean`) in the random oracle model, and proves security under the standard Computational
Diffie–Hellman assumption (`PrimeOrderGroupFamily.CDH`), with an immediate corollary under `DDH`.

Outsider security gives the adversary `(d, yA, yB)` while keeping both `xA` and `xB` secret;
insider confidentiality (exposing `xA`) is false for `SDSS1`/`SDSS2` because `xA` recovers `k` and
`K = k • yB` directly from `(r, s)`.

The reduction follows the algebraic key-simulation technique for Schnorr-like signcryption: given a
CDH challenge `(u = a • g, yB = b • g)`, it samples random `s*, r*, ct*`, sets
`yA := s*⁻¹ • u - r* • g` (`SDSS1`) or `yA := r*⁻¹ • (s*⁻¹ • u - g)` (`SDSS2`), answers `.kdf`
and `.hash` queries consistently using a lazy list cache (`memoize`), and selects a uniform
candidate `K` from the recorded query list using `sampleModIndex`.

Note that these theorems formalize steps toward the full ROM security of Zheng signcryption
(modeled after Zheng, CRYPTO 1997, and Baek–Steinfeld–Zheng, PKC 2002; neither paper nor its
locators are verified or registered in `references.bib`), specifically outsider IND-CPA
confidentiality under CDH in our fair-coin word-level model; ROM EUF-CMA unforgeability is left
for future work.

## Main definitions

* `Cslib.Crypto.Signcryption.SigncryptChoice`, `Cslib.Crypto.Signcryption.SigncryptGuessInput`:
  two-stage IND-CPA challenge and guess records with framed wire encodings.
* `Cslib.Crypto.Signcryption.WordSigncryptAdversary`: two-stage ROM adversary (`choose`, `guess`)
  and its uniform strict oracle-PPT predicate `WordSigncryptAdversary.IsPPT`.
* `Cslib.Crypto.Signcryption.signcryptROMGame`, `Cslib.Crypto.Signcryption.SigncryptROMINDCPA`:
  outsider ROM IND-CPA experiment and asymptotic indistinguishability definition.
* `Cslib.Crypto.Signcryption.signcryptToCDHAdversary`: explicit PPT CDH reduction for both `SDSS1`
  and `SDSS2`.

## Main results

* `Cslib.Crypto.Signcryption.isPPT_signcryptToCDHAdversary`: uniform strict-PPT certificate for
  `signcryptToCDHAdversary`.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le`: concrete finite-`n` advantage bound.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.signcryptROMINDCPA`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.signcryptROMINDCPA`: outsider ROM IND-CPA
  security of `SDSS1` and `SDSS2` under `CDH` and `DDH` over a `DecodablePrimeOrderGroupFamily`.
-/

@[expose] public section

namespace Cslib.Crypto.Signcryption

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Two-stage ROM IND-CPA adversary and security experiment -/

/-- Challenge-selection output of a two-stage signcryption IND-CPA adversary. -/
structure SigncryptChoice where
  /-- First challenge message word. -/
  leftMessage : List Bool
  /-- Second challenge message word. -/
  rightMessage : List Bool
  /-- Adversary state passed from `choose` to `guess`. -/
  state : List Bool
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptChoice`. -/
enc_structure encSigncryptChoice : SigncryptChoice where
  leftMessage : encBits, rightMessage : encBits, state : encBits

/-- Input passed to the second stage `guess` of a signcryption IND-CPA adversary. -/
structure SigncryptGuessInput (F : PrimeOrderGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public group description and `(yA, yB)`. -/
  publicKeys : SigncryptPublicKeys F
  /-- Challenge signcryption ciphertext `(ct*, r*, s*)`. -/
  ciphertext : SigncryptCiphertext
  /-- State returned by `choose`. -/
  state : List Bool

/-- Framed wire encoding of `SigncryptGuessInput`. -/
enc_structure encSigncryptGuessInput (F : PrimeOrderGroupFamily) : SigncryptGuessInput F where
  secParam : encUnary,
  publicKeys : (encSigncryptPublicKeys F),
  ciphertext : encSigncryptCiphertext,
  state : encBits

/-- A two-stage word-level ROM adversary for signcryption IND-CPA. -/
structure WordSigncryptAdversary (F : PrimeOrderGroupFamily) where
  /-- Choose two equal-length challenge messages `(m₀, m₁)` and state using RO queries. -/
  choose : ℕ → SigncryptPublicKeys F → WordOracleComp SigncryptOp SigncryptChoice
  /-- Distinguish `m₀` from `m₁` given `(n, pks, c*, st)` using RO queries. -/
  guess : SigncryptGuessInput F → WordOracleComp SigncryptOp Bool

/-- Both stages of `WordSigncryptAdversary` are uniform strict oracle PPT. -/
def WordSigncryptAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : WordSigncryptAdversary F) : Prop :=
  IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
    (fun x => A.choose x.1 x.2) ∧
  IsOraclePPTOn (encSigncryptGuessInput F) encBool A.guess

/-- Mathematical random-oracle distribution for `.kdf` (`msgLen n`-bit masks) and `.hash`
(uniform residues in `ZMod (F.order d)` encoded with `encNat`). -/
noncomputable def romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : SigncryptOp × List Bool → PMF (List Bool)
  | (.kdf, _) => ProbComp.eval (BitString.sampleList (msgLen n))
  | (.hash, _) => (PMF.uniformOfFintype (ZMod (F.order d))).map fun r => encNat r.val

/-- Outsider ROM IND-CPA experiment for Zheng signcryption (`SDSS1` or `SDSS2`): honest sender and
receiver keypairs are generated with `signcryptKeyGenProb`, and the challenge is encrypted via
`signcryptOracleProb` under a shared lazy random oracle (`RandomOracle.answer`). -/
noncomputable def signcryptROMGame (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
    let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
    let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
    let dist := romDist F msgLen n d
    let (choice, cache₁) ←
      ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      let mBit := if bit then choice.rightMessage else choice.leftMessage
      let (cStar, cache₂) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
      let (guessBit, _) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
      return guessBit
    else
      PMF.pure false

/-- Outsider IND-CPA security of Zheng signcryption in the random oracle model. -/
def SigncryptROMINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : WordSigncryptAdversary F, A.IsPPT →
    Negligible fun n =>
      Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n)

/-! ### 2. Explicit CDH reduction and uniform strict-PPT certificate -/

/-- Fair-coin oracle reply sampler used inside the PPT reduction: `.kdf` returns `msgLen n`
fair bits, and `.hash` returns `encNat <$> F.sampleExp n d`. -/
noncomputable def simWordReply (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) : ProbComp (List Bool) :=
  match req.1 with
  | .kdf => BitString.sampleList (msgLen n)
  | .hash => encNat <$> F.sampleExp n d

/-- Word-level simulated sender public key `yA` from CDH left element word `uWord` and scalars
`(s*, r*)`: `s*⁻¹ • u - r* • g` for `SDSS1` and `r*⁻¹ • (s*⁻¹ • u - g)` for `SDSS2`. -/
def simPubKeyWord (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (uWord : List Bool) (sStar rStar : ℕ) : List Bool :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let sInvU := F.smul (d, BinaryGcd.modInv (sStar % q) q, uWord)
  match v with
  | .sdss1 => wordSub F d sInvU (F.smul (d, rStar % q, gWord))
  | .sdss2 => F.smul (d, BinaryGcd.modInv (rStar % q) q, wordSub F d sInvU gWord)

@[fun_prop] theorem computableInPolyTime_simPubKeyWord (F : PrimeOrderGroupFamily) (v : Variant)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {uWord : α → List Bool} {sStar rStar : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hs : ComputableInPolyTime sStar enc encNat)
    (hr : ComputableInPolyTime rStar enc encNat) :
    ComputableInPolyTime (fun a => simPubKeyWord F v (d a) (uWord a) (sStar a) (rStar a))
      enc encBits := by
  unfold simPubKeyWord
  have hq := F.computableInPolyTime_order_comp hd
  have hsMod := ComputableInPolyTime.binary_mod' hs hq
  have hrMod := ComputableInPolyTime.binary_mod' hr hq
  have hsInv := ComputableInPolyTime.binary_modInv' hsMod hq
  have hsInvU := F.computableInPolyTime_smul_comp hd hsInv hu
  have hg := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  cases v
  · exact computableInPolyTime_wordSub hd hsInvU
      (F.computableInPolyTime_smul_comp hd hrMod hg)
  · exact F.computableInPolyTime_smul_comp hd (ComputableInPolyTime.binary_modInv' hrMod hq)
      (computableInPolyTime_wordSub hd hsInvU hg)

/-- Decode the candidate shared group element from a recorded `.kdf` or `.hash` cache entry,
falling back to `0` on malformed words. -/
def candidateCarrierOfEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (SigncryptOp × List Bool) × List Bool → F.Carrier d
  | ((.kdf, w), _) => (F.decode d w).getD 0
  | ((.hash, w), _) => ((decodeHashQuery F d w).map Prod.fst).getD 0

/-- Bit-string image `F.encode d (candidateCarrierOfEntry F d entry)` computed directly without
requiring a polynomial-time decoder. -/
def candidateWordOfEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (SigncryptOp × List Bool) × List Bool → List Bool
  | ((.kdf, w), _) => if F.isElem (d, w) then w else F.encode d 0
  | ((.hash, w), _) => if isHashQuery F d w then undelimit w else F.encode d 0

theorem encode_candidateCarrierOfEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (entry : (SigncryptOp × List Bool) × List Bool) :
    F.encode d (candidateCarrierOfEntry F d entry) = candidateWordOfEntry F d entry := by
  rcases entry with ⟨⟨op, w⟩, _⟩
  cases op <;> simp only [candidateCarrierOfEntry, candidateWordOfEntry]
  · by_cases he : F.isElem (d, w)
    · obtain ⟨K, hK⟩ := (F.isElem_eq_true_iff d w).mp he
      rw [ite_eq_left he, ← hK, F.decode_encode, Option.getD_some]
    · have hne : F.isElem (d, w) = false := Bool.eq_false_iff.mpr he
      have hnone : F.decode d w = none :=
        F.decode_eq_none_iff.mpr ((F.isElem_eq_false_iff d w).mp hne)
      rw [ite_eq_right he, hnone, Option.getD_none]
  · by_cases hq : isHashQuery F d w
    · rw [ite_eq_left hq]
      have hsome : (decodeHashQuery F d w).isSome = true :=
        (isHashQuery_eq_isSome_decode d w).symm.trans hq
      obtain ⟨⟨K, m⟩, hdec⟩ := Option.isSome_iff_exists.mp hsome
      have hfmt := (decodeHashQuery_eq_some_iff).mp hdec
      rw [hdec]
      simp [hfmt, encSigncryptHashQuery_apply]
    · rw [ite_eq_right hq]
      have hnone : decodeHashQuery F d w = none :=
        Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
          ((isHashQuery_eq_isSome_decode d w).symm.trans (Bool.eq_false_iff.mpr hq)))
      rw [hnone, Option.map_none, Option.getD_none]

@[fun_prop] theorem computableInPolyTime_candidateWordOfEntry
    (F : DecodablePrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {entry : α → (SigncryptOp × List Bool) × List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (he : ComputableInPolyTime entry enc
      (encProd (encProd (encFinEnum SigncryptOp) encBits) encBits)) :
    ComputableInPolyTime (fun a => candidateWordOfEntry F (d a) (entry a)) enc encBits := by
  have hop : ComputableInPolyTime (fun a => (entry a).1.1) enc (encFinEnum SigncryptOp) := by
    fun_prop
  have hw : ComputableInPolyTime (fun a => (entry a).1.2) enc encBits := by fun_prop
  have hisKdf : ComputableInPolyTime (fun a => (entry a).1.1 == .kdf) enc encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum SigncryptOp) (encOut := encBool)
      fun op : SigncryptOp => op == .kdf).comp hop
  have hkdfBranch : ComputableInPolyTime
      (fun a => if F.isElem (d a, (entry a).1.2) then (entry a).1.2 else F.encode (d a) 0)
      enc encBits :=
    (F.computableInPolyTime_isElem_app hd hw).ite hw
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)
  have hhashBranch : ComputableInPolyTime
      (fun a => if isHashQuery F (d a) (entry a).1.2 then undelimit (entry a).1.2
        else F.encode (d a) 0) enc encBits :=
    (computableInPolyTime_isHashQuery hd hw).ite (ComputableInPolyTime.undelimit.comp hw)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)
  exact (hisKdf.ite hkdfBranch hhashBranch).of_enc_eq fun a => by
    rcases entry a with ⟨⟨op, w⟩, _⟩
    cases op <;> simp [candidateWordOfEntry]

/-- Run both stages of `A` against lazy fair-coin `memoize (simWordReply F msgLen n d)` on a
simulated public key and challenge ciphertext `(ct*, r*, s*)`, returning the final query cache. -/
noncomputable def signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (uWord yBWord : List Bool) (sStar rStar : ℕ) (ctStar : List Bool) :
    ProbComp (List ((SigncryptOp × List Bool) × List Bool)) := do
  let bc ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen n d)))
    (A.choose n ⟨d, simPubKeyWord F v d uWord sStar rStar, yBWord⟩)).run []
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen n d)))
    (A.guess ⟨n, ⟨d, simPubKeyWord F v d uWord sStar rStar, yBWord⟩,
      ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)).run bc.2

/-- Explicit word-level CDH adversary reducing from outsider ROM IND-CPA of Zheng signcryption
(`SDSS1` or `SDSS2`) over a `DecodablePrimeOrderGroupFamily`. -/
noncomputable def signcryptToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) : F.Desc × List Bool × List Bool → ProbComp (List Bool)
  | (d, uWord, yBWord) => do
    let sStar ← F.toPrimeOrderGroupFamily.sampleExp n d
    let rStar ← F.toPrimeOrderGroupFamily.sampleExp n d
    let ctStar ← BitString.sampleList (msgLen n)
    let cache₂ ← signcryptTwoStageSim F.toPrimeOrderGroupFamily v msgLen A n d uWord yBWord
      sStar rStar ctStar
    let idx ← ProbComp.sampleModIndex (n + cache₂.length) cache₂.length
    return candidateWordOfEntry F d (cache₂.getD idx ((SigncryptOp.kdf, []), []))

/-- Typed CDH adversary wrapper obtained via `F.wordToTypedCDHAdversary`. -/
noncomputable def signcryptToCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.CDHAdversary :=
  F.wordToTypedCDHAdversary (signcryptToWordCDHAdversary F v msgLen A)

/-! #### Modular strict-PPT certificates for `signcryptToCDHAdversary` -/

private abbrev SimCache : Type := List ((SigncryptOp × List Bool) × List Bool)

private abbrev encSimOp : SigncryptOp × List Bool ↪ List Bool :=
  encProd (encFinEnum SigncryptOp) encBits

private abbrev encSimCache : SimCache ↪ List Bool :=
  encMemoCache encSimOp encBits

private theorem isPPTOn_simWordReply (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {req : γ → SigncryptOp × List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hreq : ComputableInPolyTime req enc encSimOp) :
    IsPPTOn enc encBits (fun a => simWordReply F msgLen (n a) (d a) (req a)) := by
  have hkdfTag : ComputableInPolyTime (fun a => (req a).1 == .kdf) enc encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum SigncryptOp) (encOut := encBool)
      fun op : SigncryptOp => op == .kdf).comp (ComputableInPolyTime.fst _ _ |>.comp hreq)
  have hkdf : IsPPTOn enc encBits (fun a => BitString.sampleList (msgLen (n a))) := by
    have : ComputableInPolyTime (fun a => msgLen (n a)) enc encUnary := hmsgLen.comp hn
    fun_prop
  have hhash : IsPPTOn enc encBits (fun a => encNat <$> F.sampleExp (n a) (d a)) :=
    (F.isPPTOn_sampleExp hn hd).map
      ((ComputableInPolyTime.id' (encIn := encNat)).encoding_comp)
  have hcond := IsOraclePPTOn.cond (Operation := Empty) hkdfTag
    (hkdf.isOraclePPTOn (Operation := Empty)) (hhash.isOraclePPTOn (Operation := Empty))
  exact (hcond.congr fun a _ _ _ => by
    cases h : (req a).1 <;> simp [simWordReply, h]).isPPTOn

private theorem simWordReply_length_le (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool)
    {w : List Bool} (hw : w ∈ (ProbComp.eval (simWordReply F msgLen n d req)).support) :
    w.length ≤ msgLen n + (encNat (F.order d)).length := by
  cases h : req.1
  · simp only [simWordReply, h, BitString.eval_sampleList] at hw
    rw [BitString.length_of_mem_support_uniformList hw]
    exact Nat.le_add_right _ _
  · simp only [simWordReply, h, ProbComp.eval_map, PMF.mem_support_map_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hr
    obtain ⟨x, _, rfl⟩ := hr
    exact (length_encNat_mono (Nat.mod_lt x (F.prime_order d).pos).le).trans
      (Nat.le_add_left _ _)

private theorem isPPTOn_simCacheHandler (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {Caller : Type} {encC : Caller ↪ List Bool} {n : Caller → ℕ} {d : Caller → F.Desc}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc) :
    IsPPTOn (encHandlerCall encC (encFinEnum SigncryptOp) encSimCache)
      (encProd encBits encSimCache)
      (fun ⟨c, req, cache⟩ => memoize (simWordReply F msgLen (n c) (d c)) req cache) := by
  let E := encHandlerCall encC (encFinEnum SigncryptOp) encSimCache
  have hn' : ComputableInPolyTime (fun x : Caller × (SigncryptOp × List Bool) × SimCache => n x.1)
      E encUnary := hn.comp (.fst _ _)
  have hd' : ComputableInPolyTime (fun x : Caller × (SigncryptOp × List Bool) × SimCache => d x.1)
      E F.encDesc := hd.comp (.fst _ _)
  have hq' : ComputableInPolyTime
      (fun x : Caller × (SigncryptOp × List Bool) × SimCache => x.2.1) E encSimOp :=
    (ComputableInPolyTime.fst encSimOp encSimCache).comp
      (ComputableInPolyTime.snd encC (encProd encSimOp encSimCache))
  have hc' : ComputableInPolyTime
      (fun x : Caller × (SigncryptOp × List Bool) × SimCache => x.2.2) E encSimCache :=
    (ComputableInPolyTime.snd encSimOp encSimCache).comp
      (ComputableInPolyTime.snd encC (encProd encSimOp encSimCache))
  exact IsPPTOn.memoize (compute := fun x _ => simWordReply F msgLen (n x.1) (d x.1) x.2.1)
    (isPPTOn_simWordReply F hmsgLen hn' hd' hq') hq' hc'

private theorem polyBounded_unary_comp {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    PolyBounded (fun a => (enc a).length) f := by
  obtain ⟨t, _, ht, _, hmach⟩ := hf
  exact ⟨t, ht, fun a => by
    simpa only [encUnary_apply, List.length_replicate] using hmach.length_le a⟩

private theorem simCache_preserve (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    {Caller : Type} {encC : Caller ↪ List Bool} (n : Caller → ℕ) (d : Caller → F.Desc)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc) :
    ∃ (growth : Caller → List Bool → ℕ),
      PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => growth p.1 p.2) ∧
      ∀ c req cache,
        (∀ e ∈ cache, e.2.length ≤ msgLen (n c) + (encNat (F.order (d c))).length) →
        ∀ res ∈ (ProbComp.eval (memoize (simWordReply F msgLen (n c) (d c)) req cache)).support,
          (∀ e ∈ res.2, e.2.length ≤ msgLen (n c) + (encNat (F.order (d c))).length) ∧
          (encSimCache res.2).length ≤ (encSimCache cache).length + growth c req.2 := by
  let growth (c : Caller) (w : List Bool) : ℕ :=
    4 * (2 * 8 + w.length + 1) + 2 * (msgLen (n c) + (encNat (F.order (d c))).length) + 3
  have hg : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
      (fun p => growth p.1 p.2) := by
    have hmPoly : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => msgLen (n p.1)) :=
      polyBounded_unary_comp (hmsgLen.comp (hn.comp (.fst _ _)))
    have hordPoly : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => (encNat (F.order (d p.1))).length) :=
      polyBounded_unary_comp ((ComputableInPolyTime.encoding_length encNat).comp
        (F.computableInPolyTime_order_comp (hd.comp (.fst _ _))))
    growth_poly
  refine ⟨growth, hg, fun c req cache hinv res hres => ?_⟩
  have hcall := memoize_call_size_le encSimOp encBits
    (fun r => ProbComp.eval (simWordReply F msgLen (n c) (d c) r)) req cache
    (msgLen (n c) + (encNat (F.order (d c))).length) hinv
    (fun _ hw => simWordReply_length_le F msgLen (n c) (d c) req hw)
    res (by simpa only [ProbComp.eval_memoize] using hres)
  have hopLen : (encFinEnum SigncryptOp req.1).length ≤ 8 := by
    cases req.1 <;> decide
  have hreqLen : (encSimOp req).length ≤ 2 * 8 + req.2.length + 1 := by
    simp only [encSimOp, length_encProd, encBits_apply]
    omega
  refine ⟨hcall.2.1, hcall.2.2.trans ?_⟩
  dsimp only [growth, encSimCache]
  omega

private theorem isPPTOn_chooseStage (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hchoose : IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
      (fun x => A.choose x.1 x.2)) :
    IsPPTOn (encProd encUnary (encSigncryptPublicKeys F)) (encProd encSigncryptChoice encSimCache)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen a.1 a.2.groupParameters)))
        (A.choose a.1 a.2)).run []) := by
  have hn : ComputableInPolyTime (fun a : ℕ × SigncryptPublicKeys F => a.1)
      (encProd encUnary (encSigncryptPublicKeys F)) encUnary := .fst _ _
  have hd : ComputableInPolyTime (fun a : ℕ × SigncryptPublicKeys F => a.2.groupParameters)
      (encProd encUnary (encSigncryptPublicKeys F)) F.encDesc := by fun_prop
  obtain ⟨growth, hg, hpres⟩ := simCache_preserve F msgLen
    (fun a : ℕ × SigncryptPublicKeys F => a.1) (fun a => a.2.groupParameters) hmsgLen hn hd
  refine (hchoose.run_interpret_preprocess_of_bounded_growth
    (prepare := id) (handler := fun a => memoize (simWordReply F msgLen a.1 a.2.groupParameters))
    (operationEncoding := encFinEnum SigncryptOp) (stateEncoding := encSimCache)
    .id' (isPPTOn_simCacheHandler F (n := fun a : ℕ × SigncryptPublicKeys F => a.1)
      (d := fun a => a.2.groupParameters) hmsgLen hn hd)
    (ComputableInPolyTime.const ([] : SimCache))
    (fun a cache => ∀ e ∈ cache,
      e.2.length ≤ msgLen a.1 + (encNat (F.order a.2.groupParameters)).length)
    (fun _ _ h => absurd h List.not_mem_nil) hg hpres).congr fun a => rfl

private theorem isPPTOn_guessStage (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hguess : IsOraclePPTOn (encSigncryptGuessInput F) encBool A.guess) :
    IsPPTOn (encProd (encSigncryptGuessInput F) encSimCache) (encProd encBool encSimCache)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen a.1.secParam a.1.publicKeys.groupParameters)))
        (A.guess a.1)).run (a.2.filter fun e => decide (e.2.length ≤
          msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length))) := by
  have hn : ComputableInPolyTime (fun a : SigncryptGuessInput F × SimCache => a.1.secParam)
      (encProd (encSigncryptGuessInput F) encSimCache) encUnary := by fun_prop
  have hd : ComputableInPolyTime
      (fun a : SigncryptGuessInput F × SimCache => a.1.publicKeys.groupParameters)
      (encProd (encSigncryptGuessInput F) encSimCache) F.encDesc := by fun_prop
  have hbound : ComputableInPolyTime
      (fun a : SigncryptGuessInput F × SimCache =>
        msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length)
      (encProd (encSigncryptGuessInput F) encSimCache) encUnary :=
    ComputableInPolyTime.unary_add.comp ((hmsgLen.comp hn).prod
      ((ComputableInPolyTime.encoding_length encNat).comp
        (F.computableInPolyTime_order_comp hd)))
  have hinit : ComputableInPolyTime
      (fun a : SigncryptGuessInput F × SimCache => a.2.filter fun e => decide (e.2.length ≤
        msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length))
      (encProd (encSigncryptGuessInput F) encSimCache) encSimCache := by
    refine ComputableInPolyTime.filterWithInput (.snd _ _) ?_
    have hel : ComputableInPolyTime
        (fun p : (SigncryptGuessInput F × SimCache) × ((SigncryptOp × List Bool) × List Bool) =>
          p.2.2.length)
        (encProd (encProd (encSigncryptGuessInput F) encSimCache) (encProd encSimOp encBits))
        encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp (by fun_prop)
    exact ComputableInPolyTime.unary_le' hel (hbound.comp (.fst _ _))
  obtain ⟨growth, hg, hpres⟩ := simCache_preserve F msgLen
    (fun a : SigncryptGuessInput F × SimCache => a.1.secParam)
    (fun a => a.1.publicKeys.groupParameters) hmsgLen hn hd
  refine (hguess.run_interpret_preprocess_of_bounded_growth
    (prepare := Prod.fst) (handler := fun a =>
      memoize (simWordReply F msgLen a.1.secParam a.1.publicKeys.groupParameters))
    (operationEncoding := encFinEnum SigncryptOp) (stateEncoding := encSimCache)
    (.fst _ _) (isPPTOn_simCacheHandler F
      (n := fun a : SigncryptGuessInput F × SimCache => a.1.secParam)
      (d := fun a => a.1.publicKeys.groupParameters) hmsgLen hn hd) hinit
    (fun a cache => ∀ e ∈ cache, e.2.length ≤
      msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length)
    (fun a e he => by
      simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp he).2)
    hg hpres).congr fun a => rfl

private theorem mem_support_memoize_invariant_len {Key : Type} [BEq Key] {α : Type}
    (dist : Key → PMF (List Bool)) (M : ℕ)
    (hdist : ∀ q, ∀ w ∈ (dist q).support, w.length ≤ M)
    (program : ProbOracleComp (fun _ : Key => List Bool) α) (cache : List (Key × List Bool))
    (hinit : ∀ e ∈ cache, e.2.length ≤ M) {res : α × List (Key × List Bool)}
    (hres : res ∈ (ProbOracleComp.runWith (memoize dist) program cache).support) :
    ∀ e ∈ res.2, e.2.length ≤ M := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hres
  rcases res with ⟨res₁, res₂⟩
  refine OracleComp.run_interpret_invariant _ (fun c => ∀ e ∈ c, e.2.length ≤ M)
    (fun q c hc a c' ha => ?_) program cache hinit res₁ res₂ hres
  cases q with
  | inl n =>
    simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
    rcases ha with ⟨_, _, h⟩
    cases h
    exact hc
  | inr req =>
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp ha with
      ⟨_, hnext⟩ | ⟨_, hw, hnext⟩
    · dsimp only at hnext; subst hnext; exact hc
    · intro e he
      dsimp only at hnext
      rw [hnext] at he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hdist req _ hw
      · exact hc e he'

private abbrev SimCoins : Type := ℕ × ℕ × List Bool

private abbrev encSimCoins : SimCoins ↪ List Bool :=
  encProd encNat (encProd encNat encBits)

private noncomputable def twoStageChooseStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins) :
    ProbComp (SigncryptChoice × SimCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
    (A.choose p.1.1 ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
      p.1.2.2.2⟩)).run []

private noncomputable def twoStageGuessRaw (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins)
    (st : List Bool) (cache : SimCache) : ProbComp SimCache :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
    (A.guess ⟨p.1.1, ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
      p.1.2.2.2⟩, ⟨p.2.2.2, p.2.2.1, p.2.1⟩, st⟩)).run cache

private noncomputable def twoStageGuessStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins) (bc : SigncryptChoice × SimCache) :
    ProbComp SimCache :=
  twoStageGuessRaw F v msgLen A p bc.1.state
    (bc.2.filter fun e => decide (e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length))

private theorem eval_twoStageStep_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins) :
    ProbComp.eval (twoStageChooseStep F v msgLen A p >>= twoStageGuessStep F v msgLen A p) =
      ProbComp.eval (signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2.1 p.2.2.2) := by
  rw [twoStageChooseStep, signcryptTwoStageSim, ProbComp.eval_bind, ProbComp.eval_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ hmem => ?_
  have hrun : (choice, cache₁) ∈ (ProbOracleComp.runWith
      (memoize fun r => ProbComp.eval (simWordReply F msgLen p.1.1 p.1.2.1 r))
      (A.choose p.1.1 ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
        p.1.2.2.2⟩) []).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hmem
  have hlen : ∀ e ∈ cache₁,
      e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length :=
    mem_support_memoize_invariant_len _ _ (fun _ _ hw => simWordReply_length_le _ _ _ _ _ hw) _ _
      (fun _ h => absurd h List.not_mem_nil) hrun
  have hfilt : cache₁.filter (fun e =>
      decide (e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length)) = cache₁ :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hlen e he)
  change ProbComp.eval (twoStageGuessRaw F v msgLen A p choice.state _) =
    ProbComp.eval (twoStageGuessRaw F v msgLen A p choice.state cache₁)
  exact congrArg (fun c => ProbComp.eval (twoStageGuessRaw F v msgLen A p choice.state c)) hfilt

private theorem isPPTOn_signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) (hA : A.IsPPT) :
    IsPPTOn (encProd F.encWordCDHInput encSimCoins) encSimCache
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins =>
        signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2.1 p.2.2.2) := by
  have hn : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.1.1)
      (encProd F.encWordCDHInput encSimCoins) encUnary := ComputableInPolyTime.id'.fst'.fst'
  have hd : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.1.2.1)
      (encProd F.encWordCDHInput encSimCoins) F.encDesc :=
    ComputableInPolyTime.id'.fst'.snd'.fst'
  have hu : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.1.2.2.1)
      (encProd F.encWordCDHInput encSimCoins) encBits :=
    ComputableInPolyTime.id'.fst'.snd'.snd'.fst'
  have hyB : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.1.2.2.2)
      (encProd F.encWordCDHInput encSimCoins) encBits :=
    ComputableInPolyTime.id'.fst'.snd'.snd'.snd'
  have hs : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.2.1)
      (encProd F.encWordCDHInput encSimCoins) encNat := ComputableInPolyTime.id'.snd'.fst'
  have hr : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.2.2.1)
      (encProd F.encWordCDHInput encSimCoins) encNat :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hct : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins => p.2.2.2)
      (encProd F.encWordCDHInput encSimCoins) encBits :=
    ComputableInPolyTime.id'.snd'.snd'.snd'
  have hpks : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins =>
      (⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1, p.1.2.2.2⟩ :
        SigncryptPublicKeys F))
      (encProd F.encWordCDHInput encSimCoins) (encSigncryptPublicKeys F) :=
    encSigncryptPublicKeys_mk_polyTime F hd
      (computableInPolyTime_simPubKeyWord F v hd hu hs hr) hyB
  have h1 : IsPPTOn (encProd F.encWordCDHInput encSimCoins)
      (encProd encSigncryptChoice encSimCache) (twoStageChooseStep F v msgLen A) :=
    ((isPPTOn_chooseStage F hmsgLen hA.1).preprocess
      (input := encProd F.encWordCDHInput encSimCoins)
      (prepare := fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins =>
        (p.1.1, (⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1, p.1.2.2.2⟩ :
          SigncryptPublicKeys F))) (hn.prod hpks)).congr fun _ => rfl
  have hguessPrep : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool × List Bool) × SimCoins) ×
          (SigncryptChoice × SimCache) =>
        (⟨q.1.1.1, ⟨q.1.1.2.1, simPubKeyWord F v q.1.1.2.1 q.1.1.2.2.1 q.1.2.1 q.1.2.2.1,
            q.1.1.2.2.2⟩,
          ⟨q.1.2.2.2, q.1.2.2.1, q.1.2.1⟩, q.2.1.state⟩, q.2.2))
      (encProd (encProd F.encWordCDHInput encSimCoins) (encProd encSigncryptChoice encSimCache))
      (encProd (encSigncryptGuessInput F) encSimCache) :=
    (encSigncryptGuessInput_mk_polyTime F (hn.comp (.fst _ _)) (hpks.comp (.fst _ _))
      (encSigncryptCiphertext_mk_polyTime (hct.comp (.fst _ _)) (hr.comp (.fst _ _))
        (hs.comp (.fst _ _)))
      ((by fun_prop : ComputableInPolyTime SigncryptChoice.state encSigncryptChoice encBits).comp
        ComputableInPolyTime.id'.snd'.fst')).prod ComputableInPolyTime.id'.snd'.snd'
  have h2 : IsPPTOn
      (encProd (encProd F.encWordCDHInput encSimCoins) (encProd encSigncryptChoice encSimCache))
      encSimCache (fun q => twoStageGuessStep F v msgLen A q.1 q.2) :=
    (((isPPTOn_guessStage F hmsgLen hA.2).preprocess
      (input := encProd (encProd F.encWordCDHInput encSimCoins)
        (encProd encSigncryptChoice encSimCache)) hguessPrep).map
      (ComputableInPolyTime.snd _ _)).congr fun _ => rfl
  exact (h1.bind_with h2).congr (eval_twoStageStep_eq F v msgLen A)

/-- `signcryptToWordCDHAdversary` is a uniform strict-PPT word-level CDH adversary whenever
`msgLen` is computable in unary polynomial time and `A` is uniform strict oracle PPT. -/
theorem isPPT_signcryptToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => signcryptToWordCDHAdversary F v msgLen A x.1 x.2) := by
  let E0 := F.toPrimeOrderGroupFamily.encWordCDHInput
  let E1 := encProd E0 encNat
  let E2 := encProd E1 encNat
  let E3 := encProd E2 encBits
  let E4 := encProd E3 encSimCache
  let E5 := encProd E4 encUnary
  have hs : IsPPTOn E0 encNat (fun x => F.toPrimeOrderGroupFamily.sampleExp x.1 x.2.1) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleExp
      ComputableInPolyTime.id'.fst' ComputableInPolyTime.id'.snd'.fst'
  have hr : IsPPTOn E1 encNat (fun p => F.toPrimeOrderGroupFamily.sampleExp p.1.1 p.1.2.1) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleExp
      ComputableInPolyTime.id'.fst'.fst' ComputableInPolyTime.id'.fst'.snd'.fst'
  have hct : IsPPTOn E2 encBits (fun q => BitString.sampleList (msgLen q.1.1.1)) :=
    ComputableInPolyTime.sampleList (hmsgLen.comp ComputableInPolyTime.id'.fst'.fst'.fst')
  have hStagePrep : ComputableInPolyTime
      (fun z : (((ℕ × F.Desc × List Bool × List Bool) × ℕ) × ℕ) × List Bool =>
        (z.1.1.1, (z.1.1.2, z.1.2, z.2))) E3 (encProd E0 encSimCoins) :=
    ComputableInPolyTime.id'.fst'.fst'.fst'.prod
      (ComputableInPolyTime.id'.fst'.fst'.snd'.prod
        (ComputableInPolyTime.id'.fst'.snd'.prod ComputableInPolyTime.id'.snd'))
  have hStage2 := (isPPTOn_signcryptTwoStageSim F.toPrimeOrderGroupFamily v hmsgLen hA).preprocess
    hStagePrep
  have hn4 : ComputableInPolyTime
      (fun p : ((((ℕ × F.Desc × List Bool × List Bool) × ℕ) × ℕ) × List Bool) × SimCache =>
        p.1.1.1.1.1) E4 encUnary :=
    ComputableInPolyTime.id'.fst'.fst'.fst'.fst'.fst'
  have hlen4 : ComputableInPolyTime
      (fun p : ((((ℕ × F.Desc × List Bool × List Bool) × ℕ) × ℕ) × List Bool) × SimCache =>
        p.2.length) E4 encUnary :=
    ComputableInPolyTime.length_list' ComputableInPolyTime.id'.snd'
  have hidx := isPPTOn_sampleModIndex (input := E4)
    (width := fun p => p.1.1.1.1.1 + p.2.length) (bound := fun p => p.2.length)
    (ComputableInPolyTime.unary_add.comp (hn4.prod hlen4)) hlen4
  have hget5 : ComputableInPolyTime
      (fun p : (((((ℕ × F.Desc × List Bool × List Bool) × ℕ) × ℕ) × List Bool) × SimCache) × ℕ =>
        p.1.2.getD p.2 ((SigncryptOp.kdf, []), [])) E5 (encProd encSimOp encBits) :=
    ComputableInPolyTime.listGetDWithInput
      ComputableInPolyTime.id'.fst'.snd' ComputableInPolyTime.id'.snd' ((SigncryptOp.kdf, []), [])
  have hd5 : ComputableInPolyTime
      (fun p : (((((ℕ × F.Desc × List Bool × List Bool) × ℕ) × ℕ) × List Bool) × SimCache) × ℕ =>
        p.1.1.1.1.1.2.1) E5 F.encDesc :=
    ComputableInPolyTime.id'.fst'.fst'.fst'.fst'.fst'.snd'.fst'
  have hret := computableInPolyTime_candidateWordOfEntry F hd5 hget5
  have hcomp : IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => do
        let sStar ← F.toPrimeOrderGroupFamily.sampleExp x.1 x.2.1
        let rStar ← F.toPrimeOrderGroupFamily.sampleExp x.1 x.2.1
        let ctStar ← BitString.sampleList (msgLen x.1)
        let cache₂ ← signcryptTwoStageSim F.toPrimeOrderGroupFamily v msgLen A x.1 x.2.1
          x.2.2.1 x.2.2.2 sStar rStar ctStar
        let idx ← ProbComp.sampleModIndex (x.1 + cache₂.length) cache₂.length
        return candidateWordOfEntry F x.2.1
          (cache₂.getD idx ((SigncryptOp.kdf, []), []))) := by
    refine hs.bind_with ?_
    refine hr.bind_with ?_
    refine hct.bind_with ?_
    refine hStage2.bind_with ?_
    refine hidx.bind_with ?_
    exact hret.isPPTOn
  exact hcomp.congr fun ⟨_, _, _, _⟩ => rfl

/-- `signcryptToCDHAdversary` is a uniform strict-PPT CDH adversary whenever `msgLen` is computable
in unary polynomial time and `A` is uniform strict oracle PPT. -/
theorem isPPT_signcryptToCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    PrimeOrderGroupFamily.CDHAdversary.IsPPT (signcryptToCDHAdversary F v msgLen A) :=
  F.isPPT_wordToTypedCDHAdversary (isPPT_signcryptToWordCDHAdversary F v hmsgLen hA)

/-! ### 3. Algebraic key simulation and concrete CDH reduction bound -/

private def signcryptScalarZMod (v : Variant) {q : ℕ} (k r xA : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => k * (r + xA)⁻¹
  | .sdss2 => k * (1 + xA * r)⁻¹

private theorem signcryptScalar_eq_zmod_val (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (k r xA : ℕ) :
    signcryptScalar F v d k r xA =
      (signcryptScalarZMod v (k : ZMod (F.order d)) (r : ZMod (F.order d))
        (xA : ZMod (F.order d))).val := by
  have hcast := congrArg ZMod.val (signcryptScalar_cast_eq F v d k r xA)
  rw [ZMod.val_natCast_of_lt (signcryptScalar_lt F v d k r xA)] at hcast
  exact hcast

private def simZModSecret (v : Variant) {q : ℕ} (a s r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => s⁻¹ * a - r
  | .sdss2 => r⁻¹ * (s⁻¹ * a - 1)

private theorem modInv_zmod_cast_eq_inv {q : ℕ} [Fact q.Prime] (x : ℕ)
    (hx : (x : ZMod q) ≠ 0) :
    ((BinaryGcd.modInv (x % q) q : ℕ) : ZMod q) = (x : ZMod q)⁻¹ := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hcast : ((x % q : ℕ) : ZMod q) ≠ 0 := by
    simpa only [ZMod.natCast_mod] using hx
  have hndvd : ¬ q ∣ (x % q) := by
    intro hdvd
    exact hcast ((ZMod.natCast_eq_zero_iff (x % q) q).mpr hdvd)
  have hcop : Nat.Coprime (x % q) q :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : q.Prime)).mpr hndvd |>.symm
  rw [BinaryGcd.modInv_eq_zmod_inv_val hq hcop, ZMod.natCast_zmod_val, ZMod.natCast_mod]

private theorem simPubKeyWord_encode (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (a s r : ZMod (F.order d)) (hs : s ≠ 0) (hr : v = .sdss1 ∨ r ≠ 0) :
    simPubKeyWord F v d (F.encode d (a • F.generator d)) s.val r.val =
      F.encode d (simZModSecret v a s r • F.generator d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hsVal : ((s.val : ℕ) : ZMod (F.order d)) ≠ 0 := by
    simpa only [ZMod.natCast_zmod_val] using hs
  have hsInv := modInv_zmod_cast_eq_inv s.val hsVal
  simp only [ZMod.natCast_zmod_val] at hsInv
  cases v
  · simp only [simPubKeyWord, F.smul_encode, ZMod.natCast_mod, ZMod.natCast_zmod_val, hsInv,
      wordSub_encode, simZModSecret, smul_smul, sub_smul]
  · have hrNe : r ≠ 0 := hr.resolve_left (by decide)
    have hrVal : ((r.val : ℕ) : ZMod (F.order d)) ≠ 0 := by
      simpa only [ZMod.natCast_zmod_val] using hrNe
    have hrInv := modInv_zmod_cast_eq_inv r.val hrVal
    simp only [ZMod.natCast_zmod_val] at hrInv
    simp only [simPubKeyWord, F.smul_encode, hsInv, hrInv, wordSub_encode, simZModSecret]
    rw [smul_smul]
    congr 1
    calc r⁻¹ • ((s⁻¹ * a) • F.generator d - F.generator d)
        = r⁻¹ • ((s⁻¹ * a) • F.generator d - (1 : ZMod (F.order d)) • F.generator d) := by
            rw [one_smul]
      _ = r⁻¹ • ((s⁻¹ * a - 1) • F.generator d) := by rw [← sub_smul]
      _ = (r⁻¹ * (s⁻¹ * a - 1)) • F.generator d := by rw [smul_smul]

private def RealGood (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) : Prop :=
  t.2.1 ≠ 0 ∧ match v with
  | .sdss1 => t.2.2 + t.1 ≠ 0
  | .sdss2 => 1 + t.1 * t.2.2 ≠ 0 ∧ t.2.2 ≠ 0

private def realToSim (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) :
    ZMod q × ZMod q × ZMod q :=
  (t.2.1, signcryptScalarZMod v t.2.1 t.2.2 t.1, t.2.2)

private def simToReal (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) :
    ZMod q × ZMod q × ZMod q :=
  (simZModSecret v t.1 t.2.1 t.2.2, t.1, t.2.2)

private theorem simToReal_realToSim (v : Variant) {q : ℕ} [Fact q.Prime]
    {t : ZMod q × ZMod q × ZMod q} (ht : RealGood v t) : simToReal v (realToSim v t) = t := by
  rcases t with ⟨α, κ, r⟩
  rcases ht with ⟨hκ, hden⟩
  cases v <;> simp only [realToSim, simToReal, signcryptScalarZMod, simZModSecret]
  · have hinv : (κ * (r + α)⁻¹)⁻¹ * κ = r + α := by
      rw [mul_inv, inv_inv, mul_assoc, mul_comm _ κ, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [hinv]
    ext <;> ring_nf
  · have hinv : (κ * (1 + α * r)⁻¹)⁻¹ * κ = 1 + α * r := by
      rw [mul_inv, inv_inv, mul_assoc, mul_comm _ κ, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [hinv]
    have hr' : r ≠ 0 := hden.2
    ext <;> try rfl
    calc r⁻¹ * (1 + α * r - 1) = r⁻¹ * (r * α) := by ring_nf
      _ = (r⁻¹ * r) * α := by rw [← mul_assoc]
      _ = α := by rw [inv_mul_cancel₀ hr', one_mul]

private theorem card_realGood_sdss1_bad_le (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => t.2.2 + t.1 = 0).card ≤ q ^ 2 := by
  have hinj : (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => t.2.2 + t.1 = 0) ⊆
      Finset.image (fun p : ZMod q × ZMod q => (p.1, p.2, -p.1)) Finset.univ := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hr : t.2.2 = -t.1 := eq_neg_of_add_eq_zero_left ht
    exact Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_univ _, by ext <;> simp [hr]⟩
  exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
    nlinarith))

private instance instDecidablePredRealGood (v : Variant) (q : ℕ) :
    DecidablePred (RealGood v (q := q)) := fun t => by
  cases v <;> unfold RealGood <;> infer_instance

private theorem card_realGood_sdss2_bad_le (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q =>
      1 + t.1 * t.2.2 = 0 ∨ t.2.2 = 0).card ≤ 2 * q ^ 2 := by
  let S2a := Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => 1 + t.1 * t.2.2 = 0
  let S2b := Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => t.2.2 = 0
  have hS2a : S2a.card ≤ q ^ 2 := by
    have hinj : S2a ⊆ Finset.image
        (fun p : ZMod q × ZMod q => (-p.2⁻¹, p.1, p.2)) Finset.univ := by
      intro t ht
      simp only [S2a, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hmul : t.1 * t.2.2 = -1 := eq_neg_of_add_eq_zero_right ht
      have ht2 : t.2.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        simp at hmul
      have ht1 : t.1 = -t.2.2⁻¹ := by
        calc t.1 = t.1 * (t.2.2 * t.2.2⁻¹) := by rw [mul_inv_cancel₀ ht2, mul_one]
          _ = (t.1 * t.2.2) * t.2.2⁻¹ := by rw [← mul_assoc]
          _ = (-1) * t.2.2⁻¹ := by rw [hmul]
          _ = -t.2.2⁻¹ := by ring
      exact Finset.mem_image.mpr ⟨(t.2.1, t.2.2), Finset.mem_univ _, by ext <;> simp [ht1]⟩
    exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp [sq]))
  have hS2b : S2b.card ≤ q ^ 2 := by
    have hinj : S2b ⊆ Finset.image (fun p : ZMod q × ZMod q => (p.1, p.2, 0)) Finset.univ := by
      intro t ht
      simp only [S2b, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_univ _, by ext <;> simp [ht]⟩
    exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp [sq]))
  have hsub : (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q =>
      1 + t.1 * t.2.2 = 0 ∨ t.2.2 = 0) ⊆ S2a ∪ S2b := by
    intro t ht
    simp only [S2a, S2b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
    exact ht
  calc _ ≤ (S2a ∪ S2b).card := Finset.card_le_card hsub
    _ ≤ S2a.card + S2b.card := Finset.card_union_le _ _
    _ ≤ q ^ 2 + q ^ 2 := Nat.add_le_add hS2a hS2b
    _ = 2 * q ^ 2 := by ring

private theorem card_not_realGood_le (v : Variant) (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t).card ≤ 3 * q ^ 2 := by
  let S1 : Finset (ZMod q × ZMod q × ZMod q) := Finset.univ.filter fun t => t.2.1 = 0
  let S2 : Finset (ZMod q × ZMod q × ZMod q) := match v with
    | .sdss1 => Finset.univ.filter fun t => t.2.2 + t.1 = 0
    | .sdss2 => Finset.univ.filter fun t => 1 + t.1 * t.2.2 = 0 ∨ t.2.2 = 0
  have hsub : Finset.univ.filter (fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t) ⊆
      S1 ∪ S2 := by
    intro t ht
    cases v <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, RealGood, not_and,
      not_ne_iff, Finset.mem_union, S1, S2] at ht ⊢
    · exact or_iff_not_imp_left.mpr ht
    · by_cases hκ : t.2.1 = 0
      · exact Or.inl hκ
      · by_cases h1 : 1 + t.1 * t.2.2 = 0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (ht hκ h1))
  have hS1 : S1.card ≤ q ^ 2 := by
    have hinj : S1 ⊆ Finset.image (fun p : ZMod q × ZMod q => (p.1, (0 : ZMod q), p.2))
        Finset.univ := by
      intro t ht
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_image.mpr ⟨(t.1, t.2.2), Finset.mem_univ _, by ext <;> simp [ht]⟩
    exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp [sq]))
  have hS2 : S2.card ≤ 2 * q ^ 2 := by
    cases v <;> simp only [S2]
    · exact (card_realGood_sdss1_bad_le q).trans (Nat.le_mul_of_pos_left (q ^ 2) (by norm_num))
    · exact card_realGood_sdss2_bad_le q
  calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ q ^ 2 + 2 * q ^ 2 := Nat.add_le_add hS1 hS2
    _ = 3 * q ^ 2 := by ring

private theorem uniform_not_realGood_le (v : Variant) (q : ℕ) [Fact q.Prime] :
    (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)).toOuterMeasure {t | ¬ RealGood v t} ≤
      (3 : ℝ≥0∞) / q := by
  have hqPos : 0 < q := (Fact.out : q.Prime).pos
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : (∑ t : ZMod q × ZMod q × ZMod q,
      {t | ¬ RealGood v t}.indicator (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)) t) =
      ((Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t).card : ℝ≥0∞) /
        (q : ℝ≥0∞) ^ 3 := by
    simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← div_eq_mul_inv]
    congr 1
    ring
  rw [hsum]
  have hle : ((Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q =>
      ¬ RealGood v t).card : ℝ≥0∞) ≤ (3 : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2 := by
    exact_mod_cast card_not_realGood_le v q
  calc ((Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q =>
        ¬ RealGood v t).card : ℝ≥0∞) / (q : ℝ≥0∞) ^ 3
      ≤ ((3 : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2) / (q : ℝ≥0∞) ^ 3 := ENNReal.div_le_div_right hle _
    _ = (3 : ℝ≥0∞) / q := by
        have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hqPos.ne'
        have hqTop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
        rw [show (q : ℝ≥0∞) ^ 3 = q * q ^ 2 by ring,
          ENNReal.mul_div_mul_right _ _ (pow_ne_zero 2 hq0) (ENNReal.pow_ne_top hqTop)]

private theorem map_uniform_sub_le_good {T γ : Type} [Fintype T] [Nonempty T]
    (Good₁ : T → Prop) (φ ψ : T → T) (f g : T → γ)
    (hψ_left : ∀ t, Good₁ t → ψ (φ t) = t) (hfg : ∀ t, Good₁ t → g (φ t) = f t) (y : γ) :
    (PMF.uniformOfFintype T).map f y - (PMF.uniformOfFintype T).map g y ≤
      ∑' t : T, (by
        classical exact if ¬ Good₁ t ∧ y = f t then PMF.uniformOfFintype T t else 0) := by
  classical
  let μ := PMF.uniformOfFintype T
  rw [PMF.map_apply, PMF.map_apply]
  have hsplit : (∑' t : T, if y = f t then μ t else 0) =
      (∑' t : T, if Good₁ t ∧ y = f t then μ t else 0) +
      (∑' t : T, if ¬ Good₁ t ∧ y = f t then μ t else 0) := by
    rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_congr fun t => ?_
    by_cases hg : Good₁ t <;> by_cases hf : y = f t <;> simp [hg, hf]
  have hinjSum : (∑' t : T, if Good₁ t ∧ y = f t then μ t else 0) ≤
      (∑' u : T, if y = g u then μ u else 0) := by
    let S := Finset.univ.filter fun t : T => Good₁ t ∧ y = f t
    let U := Finset.univ.filter fun u : T => y = g u
    have hSU : S.image φ ⊆ U := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hfg t ht.1, ht.2]
    have hinjOn : Set.InjOn φ S := fun t₁ ht₁ t₂ ht₂ heq => by
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have h := congrArg ψ heq
      simpa [hψ_left t₁ ht₁.1, hψ_left t₂ ht₂.1] using h
    have hcardLe : S.card ≤ U.card := by
      calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinjOn).symm
        _ ≤ U.card := Finset.card_le_card hSU
    rw [tsum_fintype, tsum_fintype, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, μ, PMF.uniformOfFintype_apply]
    change S.card * ((Fintype.card T : ℝ≥0∞)⁻¹) ≤ U.card * ((Fintype.card T : ℝ≥0∞)⁻¹)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardLe) (zero_le)
  rw [hsplit]
  exact tsub_le_iff_left.mpr (by gcongr)

private theorem closeTo_map_uniform_of_bijOn_good {T γ : Type} [Fintype T] [Nonempty T]
    (Good₁ : T → Prop) (φ ψ : T → T) (f g : T → γ)
    (hψ_left : ∀ t, Good₁ t → ψ (φ t) = t) (hfg : ∀ t, Good₁ t → g (φ t) = f t) :
    CloseTo ((PMF.uniformOfFintype T).map f) ((PMF.uniformOfFintype T).map g)
      ((PMF.uniformOfFintype T).toOuterMeasure {t | ¬ Good₁ t}) := by
  classical
  let μ := PMF.uniformOfFintype T
  refine Probability.closeTo_iff_tsum_tsub_le.mpr ?_
  calc (∑' y : γ, (μ.map f y - μ.map g y))
      ≤ ∑' y : γ, ∑' t : T, (if ¬ Good₁ t ∧ y = f t then μ t else 0) :=
        tsum_le_tsum (map_uniform_sub_le_good Good₁ φ ψ f g hψ_left hfg)
    _ = ∑' t : T, ∑' y : γ, (if ¬ Good₁ t ∧ y = f t then μ t else 0) := tsum_comm
    _ = ∑' t : T, (if ¬ Good₁ t then μ t else 0) := by
        refine tsum_congr fun t => ?_
        by_cases hg : Good₁ t
        · simp [hg]
        · simp only [hg, not_false_eq_true, true_and]
          rw [tsum_eq_single (f t)]
          · simp
          · intro y hy
            simp [hy]
    _ = μ.toOuterMeasure {t | ¬ Good₁ t} := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun t => ?_
        by_cases hg : Good₁ t <;> simp [Set.indicator, hg]

private def realTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d × F.Carrier d × F.Carrier d × ℕ × ℕ :=
  (t.1 • F.generator d, β • F.generator d, t.2.1 • F.generator d, (t.2.1 * β) • F.generator d,
    (signcryptScalarZMod v t.2.1 t.2.2 t.1).val, t.2.2.val)

private def simTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d × F.Carrier d × F.Carrier d × ℕ × ℕ :=
  (simZModSecret v t.1 t.2.1 t.2.2 • F.generator d, β • F.generator d, t.1 • F.generator d,
    (t.1 * β) • F.generator d, t.2.1.val, t.2.2.val)

private theorem closeTo_realTuple_simTuple (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (β : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        (fun t => realTupleOfZMod F v d t β))
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        (fun t => simTupleOfZMod F v d t β))
      ((3 : ℝ≥0∞) / F.order d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (closeTo_map_uniform_of_bijOn_good (RealGood v) (realToSim v) (simToReal v)
    (fun t => realTupleOfZMod F v d t β) (fun t => simTupleOfZMod F v d t β)
    (fun _ => simToReal_realToSim v) fun t ht => ?_).mono
      (uniform_not_realGood_le v (F.order d))
  rcases t with ⟨α, κ, r⟩
  have hleft : simZModSecret v κ (signcryptScalarZMod v κ r α) r = α := by
    have h := congrArg Prod.fst (simToReal_realToSim v ht)
    simpa [realToSim, simToReal] using h
  simp only [realTupleOfZMod, simTupleOfZMod, realToSim, hleft]

/-! #### Lazy ROM closeness and `IdenticalUntilBad` cache-hit reduction -/

private abbrev ROCache : Type :=
  RandomOracle.Cache (fun _ : SigncryptOp × List Bool => List Bool)

private def CacheHitK (F : PrimeOrderGroupFamily) (d : F.Desc) (K : F.Carrier d)
    (c : ROCache) : Prop :=
  (c (.kdf, F.encode d K)).isSome ∨
    ∃ m, (c (.hash, encSigncryptHashQuery ⟨F.encode d K, m⟩)).isSome

private theorem cacheHitK_update_mono (F : PrimeOrderGroupFamily) (d : F.Desc) (K : F.Carrier d)
    (c : ROCache) (req : SigncryptOp × List Bool) (v : List Bool) (hc : CacheHitK F d K c) :
    CacheHitK F d K (Function.update c req (some v)) := by
  rcases hc with hk | ⟨m, hm⟩
  · left
    by_cases hreq : (.kdf, F.encode d K) = req
    · rw [← hreq, Function.update_self]; rfl
    · rw [Function.update_of_ne hreq]; exact hk
  · right
    refine ⟨m, ?_⟩
    by_cases hreq : (.hash, encSigncryptHashQuery ⟨F.encode d K, m⟩) = req
    · rw [← hreq, Function.update_self]; rfl
    · rw [Function.update_of_ne hreq]; exact hm

private theorem cacheHitK_of_mem_support_answer (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (req : SigncryptOp × List Bool) (c c' : ROCache) (res : List Bool)
    (hres : (res, c') ∈ (RandomOracle.answer dist req c).support) (hc : CacheHitK F d K c) :
    CacheHitK F d K c' := by
  cases hcur : c req with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hcur, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨val, _, h⟩
    cases h
    exact cacheHitK_update_mono F d K c req res hc
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hcur, PMF.mem_support_pure_iff] at hres
    cases hres
    exact hc

private theorem cacheHitK_runWith_answer_mono (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (prog : WordOracleComp SigncryptOp α) (c c' : ROCache) (a : α)
    (hmem : (a, c') ∈ (ProbOracleComp.runWith (RandomOracle.answer dist) prog c).support)
    (hc : CacheHitK F d K c) :
    CacheHitK F d K c' := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  refine OracleComp.run_interpret_invariant _ (CacheHitK F d K) (fun q s hs x s' hq => ?_)
    prog c hc a c' hmem
  cases q with
  | inl m =>
    simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hq
    rcases hq with ⟨_, _, h⟩
    cases h
    exact hs
  | inr req =>
    exact cacheHitK_of_mem_support_answer F d K dist req s s' x hq hs

private theorem closeTo_simWordReply_romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) :
    CloseTo (ProbComp.eval (simWordReply F msgLen n d req)) (romDist F msgLen n d req)
      (1 / 2 ^ n) := by
  rcases req with ⟨_ | _, word⟩
  · simp only [simWordReply, BitString.eval_sampleList, romDist]
    exact (CloseTo.refl _).mono zero_le
  · simp only [simWordReply, ProbComp.eval_map, romDist]
    have hEq : (ProbComp.eval (F.sampleExp n d)).map encNat =
        ((ProbComp.eval (F.sampleExp n d)).map (fun k : ℕ => (k : ZMod (F.order d)))).map
          (fun r : ZMod (F.order d) => encNat r.val) := by
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun k hk => ?_
      have hlt : k < F.order d := by
        simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
          PMF.mem_support_map_iff] at hk
        rcases hk with ⟨x, _, rfl⟩
        exact Nat.mod_lt x (F.prime_order d).pos
      simp [ZMod.val_natCast_of_lt hlt]
    rw [hEq]
    exact ((F.closeTo_uniform_sampleExp n d).symm.map _).mono (by simp)

private theorem closeTo_answer_simWordReply_romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) (c : ROCache) :
    CloseTo (RandomOracle.answer (fun r => ProbComp.eval (simWordReply F msgLen n d r)) req c)
      (RandomOracle.answer (romDist F msgLen n d) req c) (1 / 2 ^ n) := by
  cases hc : c req with
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc, RandomOracle.answer_of_some _ _ _ _ hc]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc, RandomOracle.answer_of_none _ _ _ hc]
    exact (closeTo_simWordReply_romDist F msgLen n d req).map _

private theorem closeTo_runWith_answer_simWordReply_romDist (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) {α : Type}
    (prog : WordOracleComp SigncryptOp α) {Q : ℕ} (hQ : prog.IsQueryBounded Q) (s : ROCache) :
    CloseTo
      (ProbOracleComp.runWith
        (RandomOracle.answer fun r => ProbComp.eval (simWordReply F msgLen n d r)) prog s)
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d)) prog s)
      ((Q : ℝ≥0∞) / 2 ^ n) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (Sum.elim (fun _ : ℕ => 0) (fun _ : SigncryptOp × List Bool => 1))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (RandomOracle.answer fun r => ProbComp.eval (simWordReply F msgLen n d r)))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (RandomOracle.answer (romDist F msgLen n d)))
    PMF.pure ((1 : ℝ≥0∞) / 2 ^ n) (fun q s => by
      cases q with
      | inl m =>
        simp only [OracleComp.sumHandler, Sum.elim_inl, Nat.cast_zero, zero_mul, PMF.map,
          Function.comp_def, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind]
        exact (CloseTo.refl _).mono zero_le
      | inr req =>
        simp only [OracleComp.sumHandler, Sum.elim_inr, Nat.cast_one, one_mul, PMF.map,
          Function.comp_def, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind]
        exact closeTo_answer_simWordReply_romDist F msgLen n d req s)
    prog hQ s
  simpa [PMF.map, Function.comp_def, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind,
    div_eq_mul_inv] using hsim

private noncomputable def seedCache (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (c : ROCache) : ROCache :=
  Function.update (Function.update c kKey (some pad)) hKey (some rEnc)

private noncomputable def seededAnswer (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (req : SigncryptOp × List Bool) : StateT ROCache PMF (List Bool) := fun c =>
  if req = kKey then
    match c req with
    | some v => PMF.pure (v, c)
    | none => PMF.pure (pad, Function.update c req (some pad))
  else if req = hKey then
    match c req with
    | some v => PMF.pure (v, c)
    | none => PMF.pure (rEnc, Function.update c req (some rEnc))
  else
    RandomOracle.answer dist req c

private theorem seedCache_update_other {kKey hKey req : SigncryptOp × List Bool}
    (pad rEnc val : List Bool) (c : ROCache) (hk : req ≠ kKey) (hh : req ≠ hKey) :
    seedCache kKey hKey pad rEnc (Function.update c req (some val)) =
      Function.update (seedCache kKey hKey pad rEnc c) req (some val) := by
  funext q
  simp only [seedCache, Function.update]
  split_ifs <;> subst_vars <;> simp_all

private theorem seedCache_update_self_k {kKey hKey : SigncryptOp × List Bool}
    (pad rEnc : List Bool) (c : ROCache) (_hne : kKey ≠ hKey) :
    seedCache kKey hKey pad rEnc (Function.update c kKey (some pad)) =
      seedCache kKey hKey pad rEnc c := by
  funext q
  simp only [seedCache, Function.update]
  split_ifs with h1 h2 <;> simp_all

private theorem seedCache_update_self_h {kKey hKey : SigncryptOp × List Bool}
    (pad rEnc : List Bool) (c : ROCache) :
    seedCache kKey hKey pad rEnc (Function.update c hKey (some rEnc)) =
      seedCache kKey hKey pad rEnc c := by
  funext q
  simp only [seedCache, Function.update]
  split_ifs with h1 <;> simp_all

private theorem run_interpret_seedCache_kdf (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (cont : List Bool → WordOracleComp SigncryptOp α) (c : ROCache)
    (hcK : c kKey = none ∨ c kKey = some pad) (hcH : c hKey = none ∨ c hKey = some rEnc)
    (ih : ∀ u c', c' kKey = none ∨ c' kKey = some pad → c' hKey = none ∨ c' hKey = some rEnc →
      ((ProbOracleComp.runWith (RandomOracle.answer dist) (cont u)
          (seedCache kKey hKey pad rEnc c')).bind fun x => PMF.pure x.1) =
        ((ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) (cont u) c').bind
          fun x => PMF.pure x.1)) :
    ((RandomOracle.answer dist kKey (seedCache kKey hKey pad rEnc c)).bind fun x =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) (cont x.1) x.2).bind fun y =>
          PMF.pure y.1) =
      ((seededAnswer kKey hKey pad rEnc dist kKey c).bind fun x =>
        (ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) (cont x.1) x.2).bind
          fun y => PMF.pure y.1) := by
  have hsc : seedCache kKey hKey pad rEnc c kKey = some pad := by
    simp [seedCache, Function.update, hne]
  rw [RandomOracle.answer_of_some _ _ _ _ hsc, PMF.pure_bind]
  cases hck : c kKey with
  | some v =>
    have hv : v = pad := by simpa [hck] using hcK
    subst hv
    simp only [seededAnswer, ↓reduceIte, hck, PMF.pure_bind]
    exact ih v c hcK hcH
  | none =>
    simp only [seededAnswer, ↓reduceIte, hck, PMF.pure_bind]
    rw [← seedCache_update_self_k pad rEnc c hne]
    refine ih pad (Function.update c kKey (some pad)) (by simp) ?_
    simpa [Function.update, hne.symm] using hcH

private theorem run_interpret_seedCache_hash (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (cont : List Bool → WordOracleComp SigncryptOp α) (c : ROCache)
    (hcK : c kKey = none ∨ c kKey = some pad) (hcH : c hKey = none ∨ c hKey = some rEnc)
    (ih : ∀ u c', c' kKey = none ∨ c' kKey = some pad → c' hKey = none ∨ c' hKey = some rEnc →
      ((ProbOracleComp.runWith (RandomOracle.answer dist) (cont u)
          (seedCache kKey hKey pad rEnc c')).bind fun x => PMF.pure x.1) =
        ((ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) (cont u) c').bind
          fun x => PMF.pure x.1)) :
    ((RandomOracle.answer dist hKey (seedCache kKey hKey pad rEnc c)).bind fun x =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) (cont x.1) x.2).bind fun y =>
          PMF.pure y.1) =
      ((seededAnswer kKey hKey pad rEnc dist hKey c).bind fun x =>
        (ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) (cont x.1) x.2).bind
          fun y => PMF.pure y.1) := by
  have hsc : seedCache kKey hKey pad rEnc c hKey = some rEnc := by
    simp [seedCache, Function.update]
  rw [RandomOracle.answer_of_some _ _ _ _ hsc, PMF.pure_bind]
  cases hch : c hKey with
  | some v =>
    have hv : v = rEnc := by simpa [hch] using hcH
    subst hv
    simp only [seededAnswer, hne.symm, ↓reduceIte, hch, PMF.pure_bind]
    exact ih v c hcK hcH
  | none =>
    simp only [seededAnswer, hne.symm, ↓reduceIte, hch, PMF.pure_bind]
    rw [← seedCache_update_self_h pad rEnc c]
    refine ih rEnc (Function.update c hKey (some rEnc)) ?_ (by simp)
    simpa [Function.update, hne] using hcK

private theorem run_interpret_seedCache_other (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (req : SigncryptOp × List Bool) (hqk : req ≠ kKey) (hqh : req ≠ hKey)
    (cont : List Bool → WordOracleComp SigncryptOp α) (c : ROCache)
    (hcK : c kKey = none ∨ c kKey = some pad) (hcH : c hKey = none ∨ c hKey = some rEnc)
    (ih : ∀ u c', c' kKey = none ∨ c' kKey = some pad → c' hKey = none ∨ c' hKey = some rEnc →
      ((ProbOracleComp.runWith (RandomOracle.answer dist) (cont u)
          (seedCache kKey hKey pad rEnc c')).bind fun x => PMF.pure x.1) =
        ((ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) (cont u) c').bind
          fun x => PMF.pure x.1)) :
    ((RandomOracle.answer dist req (seedCache kKey hKey pad rEnc c)).bind fun x =>
        (ProbOracleComp.runWith (RandomOracle.answer dist) (cont x.1) x.2).bind fun y =>
          PMF.pure y.1) =
      ((seededAnswer kKey hKey pad rEnc dist req c).bind fun x =>
        (ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) (cont x.1) x.2).bind
          fun y => PMF.pure y.1) := by
  have hsc : seedCache kKey hKey pad rEnc c req = c req := by
    simp [seedCache, Function.update, hqk, hqh]
  have hstep : seededAnswer kKey hKey pad rEnc dist req c = RandomOracle.answer dist req c := by
    simp [seededAnswer, hqk, hqh]
  rw [hstep]
  cases hcr : c req with
  | some v =>
    have hsc' : seedCache kKey hKey pad rEnc c req = some v := hsc.trans hcr
    rw [RandomOracle.answer_of_some _ _ _ _ hcr,
      RandomOracle.answer_of_some _ _ _ _ hsc', PMF.pure_bind, PMF.pure_bind]
    exact ih v c hcK hcH
  | none =>
    have hsc' : seedCache kKey hKey pad rEnc c req = none := hsc.trans hcr
    rw [RandomOracle.answer_of_none _ _ _ hcr,
      RandomOracle.answer_of_none _ _ _ hsc', PMF.bind_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    simp only [Function.comp_def]
    rw [← seedCache_update_other pad rEnc v c hqk hqh]
    exact ih v (Function.update c req (some v))
      (by simpa [Function.update, Ne.symm hqk] using hcK)
      (by simpa [Function.update, Ne.symm hqh] using hcH)

private theorem run_interpret_seedCache_eq_seededAnswer (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (prog : WordOracleComp SigncryptOp α) (c : ROCache)
    (hcK : c kKey = none ∨ c kKey = some pad) (hcH : c hKey = none ∨ c hKey = some rEnc) :
    ((ProbOracleComp.runWith (RandomOracle.answer dist) prog
        (seedCache kKey hKey pad rEnc c)).bind fun x => PMF.pure x.1) =
      ((ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) prog c).bind
        fun x => PMF.pure x.1) := by
  induction prog using OracleComp.induction generalizing c with
  | pure a => simp [ProbOracleComp.runWith_pure, PMF.pure_bind]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | req
    · rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, OracleComp.run_interpret_query]
      simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
      simp only [← ProbOracleComp.runWith_eq_run_interpret]
      exact ih u c hcK hcH
    · rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, OracleComp.run_interpret_query]
      simp only [OracleComp.sumHandler, PMF.monad_bind_eq_bind, PMF.bind_bind,
        ← ProbOracleComp.runWith_eq_run_interpret]
      by_cases hqk : req = kKey
      · subst hqk
        exact run_interpret_seedCache_kdf req hKey hne pad rEnc dist cont c hcK hcH ih
      · by_cases hqh : req = hKey
        · subst hqh
          exact run_interpret_seedCache_hash kKey req hne pad rEnc dist cont c hcK hcH ih
        · exact run_interpret_seedCache_other kKey hKey pad rEnc dist req hqk hqh cont c hcK hcH ih

private theorem identicalUntilBad_seededAnswer_step (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (q : ℕ ⊕ SigncryptOp × List Bool) (s : ROCache) (hs : ¬ CacheHitK F d K s)
    (a : probOracleSpec (fun _ : SigncryptOp × List Bool => List Bool) q)
    (s' : ROCache) (hs' : ¬ CacheHitK F d K s') :
    OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (seededAnswer (.kdf, F.encode d K)
          (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist) q s (a, s') =
      OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (RandomOracle.answer dist) q s (a, s') := by
  rcases q with m | req
  · rfl
  · dsimp only [OracleComp.sumHandler]
    rw [seededAnswer]
    split_ifs with hqk hqh
    · subst hqk
      have hnone : s (.kdf, F.encode d K) = none :=
        Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
          (Bool.eq_false_iff.mpr fun hsome => hs (Or.inl hsome)))
      rw [hnone, RandomOracle.answer_of_none _ _ _ hnone]
      have hL : (PMF.pure (pad, Function.update s (.kdf, F.encode d K) (some pad)))
          (a, s') = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hs' (Or.inl (by simp [hmem.2]))
      have hR : (PMF.map (fun val => (val, Function.update s (.kdf, F.encode d K) (some val)))
          (dist (.kdf, F.encode d K))) (a, s') = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        rw [PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨val, _, h⟩; cases h
        exact hs' (Or.inl (by simp [Function.update]))
      exact hL.trans hR.symm
    · subst hqh
      have hnone : s (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) = none :=
        Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
          (Bool.eq_false_iff.mpr fun hsome => hs (Or.inr ⟨mBit, hsome⟩)))
      rw [hnone, RandomOracle.answer_of_none _ _ _ hnone]
      have hL : (PMF.pure (rEnc, Function.update s
          (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) (some rEnc))) (a, s') = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
        exact hs' (Or.inr ⟨mBit, by simp [hmem.2]⟩)
      have hR : (PMF.map (fun val => (val, Function.update s
          (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) (some val)))
          (dist (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩))) (a, s') = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hmem
        rw [PMF.mem_support_map_iff] at hmem
        rcases hmem with ⟨val, _, h⟩; cases h
        exact hs' (Or.inr ⟨mBit, by simp [Function.update]⟩)
      exact hL.trans hR.symm
    · rfl

private theorem identicalUntilBad_seededAnswer_badL (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (q : ℕ ⊕ SigncryptOp × List Bool) (s : ROCache) (hs : CacheHitK F d K s)
    (x : probOracleSpec (fun _ : SigncryptOp × List Bool => List Bool) q × ROCache)
    (hx : x ∈ (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (seededAnswer (.kdf, F.encode d K)
        (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist) q s).support) :
    CacheHitK F d K x.2 := by
  rcases q with m | req
  · simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    rcases hx with ⟨_, _, h⟩; cases h; exact hs
  · dsimp only [OracleComp.sumHandler] at hx
    rw [seededAnswer] at hx
    split_ifs at hx with hqk hqh
    · subst hqk
      cases hsr : s (.kdf, F.encode d K) with
      | some v => rw [hsr, PMF.mem_support_pure_iff] at hx; cases hx; exact hs
      | none =>
        rw [hsr, PMF.mem_support_pure_iff] at hx; cases hx
        exact cacheHitK_update_mono F d K s (.kdf, F.encode d K) pad hs
    · subst hqh
      cases hsr : s (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) with
      | some v => rw [hsr, PMF.mem_support_pure_iff] at hx; cases hx; exact hs
      | none =>
        rw [hsr, PMF.mem_support_pure_iff] at hx; cases hx
        exact cacheHitK_update_mono F d K s
          (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) rEnc hs
    · exact cacheHitK_of_mem_support_answer F d K dist req s x.2 x.1 hx hs

private theorem identicalUntilBad_seededAnswer (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (seededAnswer (.kdf, F.encode d K)
          (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist))
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (RandomOracle.answer dist))
      (CacheHitK F d K) := by
  refine ⟨identicalUntilBad_seededAnswer_step F d K mBit pad rEnc dist,
    identicalUntilBad_seededAnswer_badL F d K mBit pad rEnc dist,
    fun q s hs x hx => ?_⟩
  rcases q with m | req
  · simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
    rcases hx with ⟨_, _, h⟩; cases h; exact hs
  · exact cacheHitK_of_mem_support_answer F d K dist req s x.2 x.1 hx hs

/-! #### Challenge oracle evaluation, game hops, and CDH extraction -/

private noncomputable def signcryptOracleAfterK (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ)
    (m : List Bool) (k : ℕ) : WordOracleComp SigncryptOp SigncryptCiphertext := do
  let shared : List Bool := F.smul (d, k, yBWord)
  let pad ← List.take (msgLen n) <$> ProbOracleComp.query (SigncryptOp.kdf, shared)
  let rWord ← List.take (encNat (F.order d)).length <$>
    ProbOracleComp.query
      (SigncryptOp.hash, encSigncryptHashQuery { keyElem := shared, message := m })
  pure (signcryptWithCoinsDet F v (msgLen n) d xA k pad (ofBits rWord) m)

private theorem signcryptOracleProb_eq_sample_bind (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ) (m : List Bool) :
    signcryptOracleProb F v msgLen n d yBWord xA m =
      ProbOracleComp.sample (F.sampleExp n d) >>=
        signcryptOracleAfterK F v msgLen n d yBWord xA m := by
  rw [signcryptOracleProb.eq_1]
  rfl

private theorem runWith_signcryptOracleAfterK_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (α β κ : ZMod (F.order d))
    (mBit : List Bool) (_hm : mBit.length = msgLen n) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (signcryptOracleAfterK F v msgLen n d (F.encode d (β • F.generator d)) α.val mBit κ.val)
        cache₁ =
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun r =>
          ({ ct := BitString.listXor (msgLen n) [mBit, pad], r := r.val,
              s := (signcryptScalarZMod v κ r α).val },
            seedCache (.kdf, F.encode d ((κ * β) • F.generator d))
              (.hash, encSigncryptHashQuery ⟨F.encode d ((κ * β) • F.generator d), mBit⟩)
              pad (encNat r.val) cache₁) := by
  let K := (κ * β) • F.generator d
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  have hshared : F.smul (d, κ.val, F.encode d (β • F.generator d)) = F.encode d K := by
    rw [F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  have hcK : cache₁ kKey = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
      (Bool.eq_false_iff.mpr fun hsome => hmiss (Or.inl hsome)))
  have hcH : cache₁ hKey = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
      (Bool.eq_false_iff.mpr fun hsome => hmiss (Or.inr ⟨mBit, hsome⟩)))
  have hne : hKey ≠ kKey := by simp [kKey, hKey]
  rw [signcryptOracleAfterK]
  simp only [hshared, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  rw [RandomOracle.answer_of_none _ _ _ hcK]
  dsimp only [kKey, romDist]
  rw [BitString.eval_sampleList, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
  have hlen : pad.length = msgLen n := BitString.length_of_mem_support_uniformList hpad
  have hcH' : Function.update cache₁ kKey (some pad) hKey = none := by
    rw [Function.update_of_ne hne]; exact hcH
  dsimp only [Function.comp_def]
  unfold Prod.map
  dsimp only
  simp only [id_eq]
  rw [List.take_of_length_le hlen.le]
  dsimp only [hKey] at hcH'
  rw [RandomOracle.answer_of_none _ _ _ hcH']
  dsimp only [hKey, romDist]
  rw [PMF.bind_map, PMF.bind_map]
  simp only [PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hrlen : (encNat r.val).length ≤ (encNat (F.order d)).length :=
    Turing.MultiTapeTM.length_encNat_mono (ZMod.val_lt r).le
  rw [List.take_of_length_le hrlen, ofBits_encNat, signcryptWithCoinsDet.eq_1,
    Nat.mod_eq_of_lt (ZMod.val_lt r), signcryptScalar_eq_zmod_val]
  congr 1
  simp only [ZMod.natCast_zmod_val, seedCache, kKey, K]

private noncomputable def signcryptROMGameD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
  let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
  let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private noncomputable def realZModAfterK (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) : Game := do
  let yAWord := F.encode d (α • F.generator d)
  let yBWord := F.encode d (β • F.generator d)
  let pks : SigncryptPublicKeys F := ⟨d, yAWord, yBWord⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleAfterK F v msgLen n d yBWord α.val mBit κ.val) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private noncomputable def realZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))
  realZModAfterK F v msgLen A bit n d α β κ

private noncomputable def unmaskedRunAfterChoice (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α _β κ r : ZMod (F.order d)) (ctStar : List Bool) (pks : SigncryptPublicKeys F)
    (choice : SigncryptChoice) (cache₁ : ROCache) : PMF (Bool × ROCache) :=
  let cStar : SigncryptCiphertext :=
    ⟨ctStar, r.val, (signcryptScalarZMod v κ r α).val⟩
  ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
    (A.guess ⟨n, pks, cStar, choice.state⟩) cache₁

private noncomputable def unmaskedZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let ctStar ← BitString.uniformList (msgLen n)
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let (guessBit, _) ← unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁
    return guessBit
  else
    PMF.pure false

open Classical in
private noncomputable def unmaskedCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let ctStar ← BitString.uniformList (msgLen n)
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let (_, cache₂) ← unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁
    return decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂)
  else
    PMF.pure false

private noncomputable def realZModKeyD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d (F.encode d (β • F.generator d)) α.val mBit) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private theorem closeTo_keyGen_zmod (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo
      ((ProbComp.eval (signcryptKeyGenProb F n d)).map fun kp =>
        ((kp.secretKey : ZMod (F.order d)), kp.publicKey))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
        (α, F.encode d (α • F.generator d)))
      (1 / 2 ^ n) := by
  have heq1 : ((ProbComp.eval (signcryptKeyGenProb F n d)).map fun kp =>
      ((kp.secretKey : ZMod (F.order d)), kp.publicKey)) =
      ((ProbComp.eval (F.sampleExp n d)).map (fun k : ℕ => (k : ZMod (F.order d)))).map
        fun α => (α, F.encode d (α • F.generator d)) := by
    rw [signcryptKeyGenProb.eq_1, ProbComp.eval_bind, PMF.map_bind]
    simp only [ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.pure_bind, F.smul_encode,
      PMF.bind_bind]
  rw [heq1]
  exact ((F.closeTo_uniform_sampleExp n d).symm.map _).mono (by simp)

private theorem closeTo_realExpD_realZModKeyD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    CloseTo (signcryptROMGameD F v msgLen A bit n d) (realZModKeyD F v msgLen A bit n d)
      ((2 : ℝ≥0∞) / 2 ^ n) := by
  let rest := fun (pA : ZMod (F.order d) × List Bool) (pB : ZMod (F.order d) × List Bool) =>
    let pks : SigncryptPublicKeys F := ⟨d, pA.2, pB.2⟩
    let dist := romDist F msgLen n d
    (ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)).bind
      fun ⟨choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          let mBit := if bit then choice.rightMessage else choice.leftMessage
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (signcryptOracleProb F v msgLen n d pB.2 pA.1.val mBit) cache₁).bind
              fun ⟨cStar, cache₂⟩ =>
            (ProbOracleComp.runWith (RandomOracle.answer dist)
              (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ => PMF.pure gb
        else PMF.pure false
  have hA := (closeTo_keyGen_zmod F n d).bind_left fun pA =>
    (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
      rest pA ((kpB.secretKey : ZMod (F.order d)), kpB.publicKey)
  have hB := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun α _ =>
    (closeTo_keyGen_zmod F n d).bind_left fun pB => rest (α, F.encode d (α • F.generator d)) pB
  simp only [PMF.bind_map, Function.comp_def] at hA hB
  have hL : signcryptROMGameD F v msgLen A bit n d =
      (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpA =>
        (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
          rest ((kpA.secretKey : ZMod (F.order d)), kpA.publicKey)
            ((kpB.secretKey : ZMod (F.order d)), kpB.publicKey) := by
    simp only [signcryptROMGameD, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.bind_congr_on_support _ _ _ fun kpA hkpA =>
      PMF.bind_congr_on_support _ _ _ fun kpB _ => ?_
    have hlt : kpA.secretKey < F.order d := by
      rw [signcryptKeyGenProb.eq_1, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hkpA
      rcases hkpA with ⟨x, hx, h⟩
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h; cases h
      simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
        PMF.mem_support_map_iff] at hx
      rcases hx with ⟨y, _, rfl⟩
      exact Nat.mod_lt y (F.prime_order d).pos
    simp [rest, ZMod.val_natCast_of_lt hlt]
  have hR : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        rest (α, F.encode d (α • F.generator d)) (β, F.encode d (β • F.generator d))) =
      realZModKeyD F v msgLen A bit n d := by
    simp [realZModKeyD, rest]
  rw [hL]; rw [hR] at hB
  refine (hA.trans hB).mono (le_of_eq ?_)
  rw [← ENNReal.add_div]; norm_num

private theorem closeTo_realZModKeyD_realZModD_inner (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α β : ZMod (F.order d)) (choice : SigncryptChoice) (cache₁ : ROCache) :
    CloseTo
      (let mBit := if bit then choice.rightMessage else choice.leftMessage
       let pks : SigncryptPublicKeys F :=
         ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
       let dist := romDist F msgLen n d
       (ProbOracleComp.runWith (RandomOracle.answer dist)
         (signcryptOracleProb F v msgLen n d (F.encode d (β • F.generator d)) α.val mBit)
         cache₁).bind fun ⟨cStar, cache₂⟩ =>
         (ProbOracleComp.runWith (RandomOracle.answer dist)
           (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ => PMF.pure gb)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
        let mBit := if bit then choice.rightMessage else choice.leftMessage
        let pks : SigncryptPublicKeys F :=
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
        let dist := romDist F msgLen n d
        (ProbOracleComp.runWith (RandomOracle.answer dist)
          (signcryptOracleAfterK F v msgLen n d (F.encode d (β • F.generator d)) α.val mBit κ.val)
          cache₁).bind fun ⟨cStar, cache₂⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer dist)
            (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ =>
              PMF.pure gb)
      (1 / 2 ^ n) := by
  have hEq : ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (signcryptOracleProb F v msgLen n d (F.encode d (β • F.generator d)) α.val
        (if bit then choice.rightMessage else choice.leftMessage)) cache₁ =
      ((ProbComp.eval (F.sampleExp n d)).map (fun k : ℕ => (k : ZMod (F.order d)))).bind
        fun κ => ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (signcryptOracleAfterK F v msgLen n d (F.encode d (β • F.generator d)) α.val
            (if bit then choice.rightMessage else choice.leftMessage) κ.val) cache₁ := by
    rw [signcryptOracleProb_eq_sample_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.run_interpret_sample,
      PMF.bind_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hlt : k < F.order d := by
      simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
        PMF.mem_support_map_iff] at hk
      rcases hk with ⟨y, _, rfl⟩
      exact Nat.mod_lt y (F.prime_order d).pos
    dsimp only [Function.comp_def]
    rw [ZMod.val_natCast_of_lt hlt]
  dsimp only
  rw [hEq, PMF.bind_bind]
  exact (((F.closeTo_uniform_sampleExp n d).symm).bind_left _).mono (by simp)

private theorem closeTo_realZModKeyD_realZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    CloseTo (realZModKeyD F v msgLen A bit n d) (realZModD F v msgLen A bit n d)
      (1 / 2 ^ n) := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hinner : ∀ α β : ZMod (F.order d), ∀ choice : SigncryptChoice, ∀ cache₁,
      choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n → _ :=
    fun α β choice cache₁ _ => closeTo_realZModKeyD_realZModD_inner F v msgLen A bit n d α β
      choice cache₁
  have h1 : CloseTo (realZModKeyD F v msgLen A bit n d)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          let pks : SigncryptPublicKeys F :=
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          let dist := romDist F msgLen n d
          (ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)).bind
            fun ⟨choice, cache₁⟩ =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
                if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
                then
                  let mBit := if bit then choice.rightMessage else choice.leftMessage
                  (ProbOracleComp.runWith (RandomOracle.answer dist)
                    (signcryptOracleAfterK F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
                    cache₁).bind fun ⟨cStar, cache₂⟩ =>
                    (ProbOracleComp.runWith (RandomOracle.answer dist)
                      (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ =>
                        PMF.pure gb
                else PMF.pure false)
      (1 / 2 ^ n) := by
    refine CloseTo.bind_right _ fun α _ => CloseTo.bind_right _ fun β _ =>
      CloseTo.bind_right _ fun ⟨choice, cache₁⟩ _ => ?_
    by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hval, and_self, ↓reduceIte]
      exact hinner α β choice cache₁ hval
    · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hval]
      simp only [PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le
  have hEqR : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          let pks : SigncryptPublicKeys F :=
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          let dist := romDist F msgLen n d
          (ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)).bind
            fun ⟨choice, cache₁⟩ =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
                if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
                then
                  let mBit := if bit then choice.rightMessage else choice.leftMessage
                  (ProbOracleComp.runWith (RandomOracle.answer dist)
                    (signcryptOracleAfterK F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
                    cache₁).bind fun ⟨cStar, cache₂⟩ =>
                    (ProbOracleComp.runWith (RandomOracle.answer dist)
                      (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ =>
                        PMF.pure gb
                else PMF.pure false) = realZModD F v msgLen A bit n d := by
    simp only [realZModD, realZModAfterK]
    refine PMF.bind_congr_on_support _ _ _ fun α _ =>
      PMF.bind_congr_on_support _ _ _ fun β _ => ?_
    rw [PMF.bind_comm]
    rfl
  rwa [← hEqR]

private theorem closeTo_realExpD_realZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    CloseTo (signcryptROMGameD F v msgLen A bit n d) (realZModD F v msgLen A bit n d)
      ((3 : ℝ≥0∞) / 2 ^ n) := by
  refine ((closeTo_realExpD_realZModKeyD F v msgLen A bit n d).trans
    (closeTo_realZModKeyD_realZModD F v msgLen A bit n d)).mono (le_of_eq ?_)
  rw [← ENNReal.add_div]; norm_num

private theorem unmaskedRun_eq_pad_xor (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (mBit : List Bool)
    (pks : SigncryptPublicKeys F) (choice : SigncryptChoice) (cache₁ : ROCache) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun pad =>
          unmaskedRunAfterChoice F v msgLen A n d α β κ r
            (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁) := by
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hxor : PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
      (BitString.uniformList (msgLen n)) = BitString.uniformList (msgLen n) := by
    calc PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
          (BitString.uniformList (msgLen n))
        = PMF.map (fun pad => BitString.listXor (msgLen n) [pad, mBit])
            (BitString.uniformList (msgLen n)) := by
            refine PMF.map_congr_on_support _ _ _ fun pad _ => ?_
            simp [BitString.listXor, Bool.xor_comm]
      _ = BitString.uniformList (msgLen n) := BitString.uniformList_map_listXor (msgLen n) mBit
  conv_rhs => rw [← hxor, PMF.bind_map]
  rfl

private theorem toOuterMeasure_eq_bind_decide {α : Type} (p : PMF α) (P : α → Prop)
    [DecidablePred P] :
    p.toOuterMeasure {x | P x} = (p.bind fun x => PMF.pure (decide (P x))) true := by
  rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : P x <;> simp [Set.indicator, hx, PMF.pure_apply]

open Classical in
private theorem realGuessHitBound_pt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (prog : WordOracleComp SigncryptOp Bool) (cache₁ : ROCache) :
    let seeded := (ProbOracleComp.runWith (seededAnswer (.kdf, F.encode d K)
      (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist) prog cache₁).bind
        fun ⟨gb, _⟩ => PMF.pure gb
    let unmasked := (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁).bind
      fun ⟨gb, _⟩ => PMF.pure gb
    let hit := (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁).bind
      fun ⟨_, cache₂⟩ => PMF.pure (decide (@CacheHitK F d K cache₂))
    seeded true ≤ unmasked true + hit true ∧ unmasked true ≤ seeded true + hit true := by
  intro seeded unmasked hit
  have hub := identicalUntilBad_seededAnswer F d K mBit pad rEnc dist
  have habs := hub.abs_sub_le prog cache₁ (fun x => PMF.pure x.1) true
  have hbad := hub.bad_eq prog cache₁
  have hhitEq : ((OracleComp.interpret (OracleComp.sumHandler
      (fun m => StateT.lift (ProbComp.unifOracle m))
      (seededAnswer (.kdf, F.encode d K)
        (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist))
      prog).run cache₁).toOuterMeasure {x | CacheHitK F d K x.2} = hit true := by
    rw [hbad, ← ProbOracleComp.runWith_eq_run_interpret]
    exact toOuterMeasure_eq_bind_decide
      (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁) (fun x => CacheHitK F d K x.2)
  have hbound : |(seeded true).toReal - (unmasked true).toReal| ≤ (hit true).toReal := by
    rw [← congrArg ENNReal.toReal hhitEq]
    simpa [seeded, unmasked, ProbOracleComp.runWith_eq_run_interpret] using habs
  have hne : seeded true ≠ ⊤ ∧ unmasked true ≠ ⊤ ∧ hit true ≠ ⊤ :=
    ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
  rw [abs_sub_le_iff] at hbound
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.toReal_le_toReal hne.1 (ENNReal.add_ne_top.mpr ⟨hne.2.1, hne.2.2⟩),
      ENNReal.toReal_add hne.2.1 hne.2.2]
    linarith
  · rw [← ENNReal.toReal_le_toReal hne.2.1 (ENNReal.add_ne_top.mpr ⟨hne.1, hne.2.2⟩),
      ENNReal.toReal_add hne.1 hne.2.2]
    linarith

open Classical in
private theorem realGuessHitBound_of_miss (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (mBit : List Bool) (hm : mBit.length = msgLen n)
    (pks : SigncryptPublicKeys F) (hpks : pks = ⟨d, F.encode d (α • F.generator d),
      F.encode d (β • F.generator d)⟩)
    (choice : SigncryptChoice) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    let dist := romDist F msgLen n d
    let realG : Game :=
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleAfterK F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
        cache₁).bind fun ⟨cStar, cache₂⟩ =>
        (ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ => PMF.pure gb
    let unmaskedG : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁).bind
            fun ⟨gb, _⟩ => PMF.pure gb
    let hitG : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁).bind
            fun ⟨_, cache₂⟩ => PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂))
    realG true ≤ unmaskedG true + hitG true ∧ unmaskedG true ≤ realG true + hitG true := by
  classical
  intro dist realG unmaskedG hitG
  let K := (κ * β) • F.generator d
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  have hne : kKey ≠ hKey := by simp [kKey, hKey]
  have hcK : cache₁ kKey = none := Option.isNone_iff_eq_none.mp
    (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr fun hs => hmiss (Or.inl hs)))
  have hcH : cache₁ hKey = none := Option.isNone_iff_eq_none.mp
    (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr fun hs => hmiss (Or.inr ⟨mBit, hs⟩)))
  have hreal : realG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (ProbOracleComp.runWith (seededAnswer kKey hKey pad (encNat r.val) dist)
          (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
            (signcryptScalarZMod v κ r α).val⟩, choice.state⟩) cache₁).bind
          fun ⟨gb, _⟩ => PMF.pure gb := by
    dsimp [realG]
    rw [hpks, runWith_signcryptOracleAfterK_eq F v msgLen n d α β κ mBit hm cache₁ hmiss]
    simp only [PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind]
    rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
    refine PMF.bind_congr_on_support _ _ _ fun r _ =>
      PMF.bind_congr_on_support _ _ _ fun pad _ => ?_
    exact run_interpret_seedCache_eq_seededAnswer kKey hKey hne pad (encNat r.val) dist
      (A.guess _) cache₁ (Or.inl hcK) (Or.inl hcH)
  have hunm : unmaskedG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (unmaskedRunAfterChoice F v msgLen A n d α β κ r
          (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁).bind
          fun ⟨gb, _⟩ => PMF.pure gb := by
    dsimp [unmaskedG]
    have h := congrArg (·.bind fun x : Bool × ROCache => PMF.pure x.1)
      (unmaskedRun_eq_pad_xor F v msgLen A n d α β κ mBit pks choice cache₁)
    simpa [PMF.bind_bind] using h.symm
  have hhit : hitG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (unmaskedRunAfterChoice F v msgLen A n d α β κ r
          (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁).bind
          fun ⟨_, cache₂⟩ => PMF.pure (decide (CacheHitK F d K cache₂)) := by
    dsimp [hitG]
    have h := congrArg
      (·.bind fun x : Bool × ROCache => PMF.pure (decide (CacheHitK F d K x.2)))
      (unmaskedRun_eq_pad_xor F v msgLen A n d α β κ mBit pks choice cache₁)
    simpa [PMF.bind_bind] using h.symm
  rw [hreal, hunm, hhit]
  simp only [PMF.bind_apply]
  constructor <;>
  · conv_rhs => rw [← tsum_add]
    refine tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    conv_rhs => rw [← tsum_add]
    refine tsum_le_tsum fun pad => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hpt := realGuessHitBound_pt F d K mBit pad (encNat r.val) dist
      (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
        (signcryptScalarZMod v κ r α).val⟩, choice.state⟩) cache₁
    first | exact hpt.1 | exact hpt.2

private noncomputable def unmaskedChooseDist (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × SigncryptChoice × ROCache) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
        let pks : SigncryptPublicKeys F :=
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.choose n pks) (fun _ => none)).map fun ⟨ch, c₁⟩ => (α, β, κ, ch, c₁)

private theorem unmaskedZModD_eq_bind_choose (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedZModD F v msgLen A n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (BitString.uniformList (msgLen n)).bind fun ctStar =>
              (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar
                ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
                choice cache₁).bind fun ⟨gb, _⟩ => PMF.pure gb
        else PMF.pure false := by
  simp only [unmaskedZModD, unmaskedChooseDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ =>
    PMF.bind_congr_on_support _ _ _ fun κ _ => ?_
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  trans ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n pks) (fun _ => none)).bind fun x =>
          (BitString.uniformList (msgLen n)).bind fun ctStar =>
            if x.1.leftMessage.length = msgLen n ∧ x.1.rightMessage.length = msgLen n then
              (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks x.1 x.2).bind
                fun y => PMF.pure y.1
            else PMF.pure false)
  · exact PMF.bind_congr_on_support _ _ _ fun r _ => PMF.bind_comm _ _ _
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
  dsimp only
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte]
    rfl
  · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hval]
    simp only [PMF.bind_const]

open Classical in
private theorem unmaskedCacheHitD_eq_bind_choose (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (BitString.uniformList (msgLen n)).bind fun ctStar =>
              (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar
                ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
                choice cache₁).bind fun ⟨_, cache₂⟩ =>
                  PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂))
        else PMF.pure false := by
  simp only [unmaskedCacheHitD, unmaskedChooseDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ =>
    PMF.bind_congr_on_support _ _ _ fun κ _ => ?_
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  trans ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n pks) (fun _ => none)).bind fun x =>
          (BitString.uniformList (msgLen n)).bind fun ctStar =>
            if x.1.leftMessage.length = msgLen n ∧ x.1.rightMessage.length = msgLen n then
              (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks x.1 x.2).bind
                fun y => PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) y.2))
            else PMF.pure false)
  · exact PMF.bind_congr_on_support _ _ _ fun r _ => PMF.bind_comm _ _ _
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
  dsimp only
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte]
    rfl
  · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hval]
    simp only [PMF.bind_const]

open Classical in
private theorem unmaskedHitAfterChoice_eq_one (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (choice : SigncryptChoice) (cache₁ : ROCache)
    (hhit : CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun ctStar =>
        (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          choice cache₁).bind fun ⟨_, cache₂⟩ =>
            PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂))) true = 1 := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  simp only [PMF.bind_apply]
  calc ∑' r : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) r *
          ∑' ctStar : List Bool, BitString.uniformList (msgLen n) ctStar *
            ∑' x : Bool × ROCache,
              unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁ x *
                (PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) x.2))) true
      = ∑' r : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) r *
          ∑' ctStar : List Bool, BitString.uniformList (msgLen n) ctStar * 1 := by
          refine tsum_congr fun r => congrArg _ (tsum_congr fun ctStar => congrArg _ ?_)
          calc ∑' x : Bool × ROCache,
                unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁ x *
                  (PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) x.2))) true
              = ∑' x : Bool × ROCache,
                  unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks choice cache₁ x := by
                refine tsum_congr fun ⟨gb, cache₂⟩ => ?_
                by_cases hz : unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar pks
                    choice cache₁ (gb, cache₂) = 0
                · simp [hz]
                · have hc2 := cacheHitK_runWith_answer_mono F d ((κ * β) • F.generator d)
                    (romDist F msgLen n d) (A.guess _) cache₁ cache₂ gb hz hhit
                  simp [hc2, PMF.pure_apply]
            _ = 1 := PMF.tsum_coe _
    _ = 1 := by
      simp only [mul_one, PMF.tsum_coe, tsum_fintype, Finset.sum_const, Finset.card_univ,
        ZMod.card, PMF.uniformOfFintype_apply, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
        (ENNReal.natCast_ne_top _)

open Classical in
private theorem advantage_realZModD_unmaskedZModD_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    Game.advantage (realZModD F v msgLen A bit n d) (unmaskedZModD F v msgLen A n d) ≤
      (unmaskedCacheHitD F v msgLen A n d).succProbability := by
  classical
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hμ : realZModD F v msgLen A bit n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          let mBit := if bit then choice.rightMessage else choice.leftMessage
          let pks : SigncryptPublicKeys F :=
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (signcryptOracleAfterK F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
            cache₁).bind fun ⟨cStar, cache₂⟩ =>
            (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
              (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ => PMF.pure gb
        else PMF.pure false := by
    simp [realZModD, realZModAfterK, unmaskedChooseDist, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
  rw [hμ, unmaskedZModD_eq_bind_choose, unmaskedCacheHitD_eq_bind_choose]
  refine Game.advantage_bind_le_succProbability_bind (unmaskedChooseDist F msgLen A n d)
    _ _ _ fun ⟨α, β, κ, choice, cache₁⟩ => ?_
  dsimp only
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte]
    by_cases hhit : CacheHitK F d ((κ * β) • F.generator d) cache₁
    · rw [unmaskedHitAfterChoice_eq_one F v msgLen A n d α β κ choice cache₁ hhit]
      exact ⟨le_trans (PMF.coe_le_one _ _) (le_add_self),
        le_trans (PMF.coe_le_one _ _) (le_add_self)⟩
    · refine realGuessHitBound_of_miss F v msgLen A n d α β κ
        (if bit then choice.rightMessage else choice.leftMessage)
        (by cases bit <;> simp [hval]) _ rfl choice cache₁ hhit
  · simp [hval]

open Classical in
private noncomputable def hitGameOfTuple (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (yAWord yBWord : List Bool) (K : F.Carrier d) (sStar rStar : ℕ) : Game := do
  let ctStar ← BitString.uniformList (msgLen n)
  let pks : SigncryptPublicKeys F := ⟨d, yAWord, yBWord⟩
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)
  let (_, cache₂) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁
  return decide (@CacheHitK F d K cache₂)

open Classical in
private noncomputable def simIdealCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let sStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let rStar ← PMF.uniformOfFintype (ZMod (F.order d))
  hitGameOfTuple F msgLen A n d (F.encode d (simZModSecret v a sStar rStar • F.generator d))
    (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val

open Classical in
private noncomputable def simWordZModHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let sStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let rStar ← PMF.uniformOfFintype (ZMod (F.order d))
  hitGameOfTuple F msgLen A n d
    (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
    (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val

private noncomputable def simWordExpCacheD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) : PMF SimCache := do
  let sStar ← ProbComp.eval (F.sampleExp n d)
  let rStar ← ProbComp.eval (F.sampleExp n d)
  let ctStar ← BitString.uniformList (msgLen n)
  ProbComp.eval (signcryptTwoStageSim F v msgLen A n d
    (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d)) sStar rStar ctStar)

open Classical in
private noncomputable def simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let cache₂ ← simWordExpCacheD F v msgLen A n d a b
  return decide (@CacheHitK F d ((a * b) • F.generator d) (RandomOracle.ofList cache₂))

private theorem closeTo_apply_true_le {g₁ g₂ : Game} {ε : ℝ≥0∞} (h : CloseTo g₁ g₂ ε) :
    g₁ true ≤ g₂ true + ε := by
  simpa [PMF.toOuterMeasure_apply_singleton] using h {true}

open Classical in
private theorem unmaskedChoice_le_hitGameOfTuple (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ r : ZMod (F.order d)) :
    ((BitString.uniformList (msgLen n)).bind fun ctStar =>
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩)
        fun _ => none).bind fun x =>
          if x.1.leftMessage.length = msgLen n ∧ x.1.rightMessage.length = msgLen n then
            (unmaskedRunAfterChoice F v msgLen A n d α β κ r ctStar
              ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
              x.1 x.2).bind fun x' =>
                PMF.pure (decide (CacheHitK F d ((κ * β) • F.generator d) x'.2))
          else PMF.pure false) true ≤
      hitGameOfTuple F msgLen A n d (F.encode d (α • F.generator d))
        (F.encode d (β • F.generator d)) ((κ * β) • F.generator d)
        (signcryptScalarZMod v κ r α).val r.val true := by
  simp only [hitGameOfTuple, unmaskedRunAfterChoice, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  conv_rhs => rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
  rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun ⟨choice, cache₁⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun ctStar => mul_le_mul_of_nonneg_left ?_ zero_le
  split_ifs <;> simp [PMF.pure_apply]

open Classical in
private theorem unmaskedCacheHitD_noGuard_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d true ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := realTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.2.1
              tup.2.2.2.2.1 tup.2.2.2.2.2) true := by
  have hR :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := realTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.2.1
              tup.2.2.2.2.1 tup.2.2.2.2.2) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              hitGameOfTuple F msgLen A n d (F.encode d (α • F.generator d))
                (F.encode d (β • F.generator d)) ((κ * β) • F.generator d)
                (signcryptScalarZMod v κ r α).val r.val := by
    refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rfl
  rw [hR]
  simp only [unmaskedCacheHitD, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun β => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun α => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun κ => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
  exact unmaskedChoice_le_hitGameOfTuple F v msgLen A n d α β κ r

open Classical in
private theorem unmaskedCacheHitD_le_simIdealHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d true ≤
      simIdealCacheHitD F v msgLen A n d true + (3 : ℝ≥0∞) / F.order d := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have h2 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := realTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.2.1
              tup.2.2.2.2.1 tup.2.2.2.2.2)
      (simIdealCacheHitD F v msgLen A n d) ((3 : ℝ≥0∞) / F.order d) := by
    have hstep := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun β _ =>
      (closeTo_realTuple_simTuple F v d β).bind_left fun tup =>
        hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.2.1
          tup.2.2.2.2.1 tup.2.2.2.2.2
    simp only [PMF.bind_map, Function.comp_def] at hstep
    have hEqR : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := simTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.2.1
              tup.2.2.2.2.1 tup.2.2.2.2.2) = simIdealCacheHitD F v msgLen A n d := by
      simp only [simIdealCacheHitD, simTupleOfZMod, PMF.monad_bind_eq_bind]
      refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
      rw [← PMF.uniformOfFintype_prod]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [← PMF.uniformOfFintype_prod]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
    simpa [hEqR] using hstep
  exact le_trans (unmaskedCacheHitD_noGuard_le F v msgLen A n d) (closeTo_apply_true_le h2)

open Classical in
private theorem hitGameOfTuple_zmod_swap_inner_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a β sStar : ZMod (F.order d)) :
    ∑' rStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) rStar *
        hitGameOfTuple F msgLen A n d
          (F.encode d (simZModSecret v a sStar rStar • F.generator d))
          (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val true ≤
      (∑' rStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) rStar *
          hitGameOfTuple F msgLen A n d
            (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
            (F.encode d (β • F.generator d)) ((a * β) • F.generator d)
            sStar.val rStar.val true) +
        (if sStar = 0 then (1 : ℝ≥0∞) else if v = .sdss2 then 1 / F.order d else 0) := by
  by_cases hs : sStar = 0
  · simp only [hs, ↓reduceIte]
    refine le_trans ?_ le_add_self
    calc ∑' rStar, _ ≤ ∑' rStar : ZMod (F.order d),
          PMF.uniformOfFintype (ZMod (F.order d)) rStar * 1 :=
            tsum_le_tsum fun rStar => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
      _ = 1 := by
        simp [PMF.uniformOfFintype_apply, ZMod.card, mul_one,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
            (ENNReal.natCast_ne_top _)]
  · simp only [hs, ↓reduceIte]
    by_cases hv : v = .sdss2
    · subst hv
      simp only [↓reduceIte]
      calc _ ≤ ∑' rStar : ZMod (F.order d),
            (PMF.uniformOfFintype (ZMod (F.order d)) rStar *
              hitGameOfTuple F msgLen A n d
                (simPubKeyWord F .sdss2 d (F.encode d (a • F.generator d)) sStar.val rStar.val)
                (F.encode d (β • F.generator d)) ((a * β) • F.generator d)
                sStar.val rStar.val true +
              (if rStar = 0 then (1 : ℝ≥0∞) / F.order d else 0)) := by
            refine tsum_le_tsum fun rStar => ?_
            by_cases hr : rStar = 0
            · simp only [hr, ↓reduceIte]
              refine le_trans ?_ le_add_self
              calc PMF.uniformOfFintype (ZMod (F.order d)) 0 * _
                  ≤ PMF.uniformOfFintype (ZMod (F.order d)) 0 * 1 :=
                    mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
                _ = 1 / F.order d := by simp [PMF.uniformOfFintype_apply, ZMod.card, one_div]
            · rw [simPubKeyWord_encode F .sdss2 d a sStar rStar hs (Or.inr hr)]
              simp [hr]
        _ = _ := by
          simp only [tsum_fintype, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
    · have hv1 : v = .sdss1 := by cases v <;> simp_all
      subst hv1
      have hne : (Variant.sdss1 = Variant.sdss2) ↔ False := by decide
      simp only [hne, ↓reduceIte, add_zero]
      refine tsum_le_tsum fun rStar => ?_
      rw [simPubKeyWord_encode F .sdss1 d a sStar rStar hs (Or.inl rfl)]

open Classical in
private theorem hitGameOfTuple_zmod_swap_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a β : ZMod (F.order d)) :
    ∑' sStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) sStar *
        ∑' rStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) rStar *
          hitGameOfTuple F msgLen A n d
            (F.encode d (simZModSecret v a sStar rStar • F.generator d))
            (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val true ≤
      (∑' sStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) sStar *
        ∑' rStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) rStar *
          hitGameOfTuple F msgLen A n d
            (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
            (F.encode d (β • F.generator d)) ((a * β) • F.generator d)
            sStar.val rStar.val true) +
        ((1 : ℝ≥0∞) / F.order d + 1 / F.order d) := by
  calc _ ≤ ∑' sStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) sStar *
        ((∑' rStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) rStar *
            hitGameOfTuple F msgLen A n d
              (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
              (F.encode d (β • F.generator d)) ((a * β) • F.generator d)
              sStar.val rStar.val true) +
          (if sStar = 0 then (1 : ℝ≥0∞) else if v = .sdss2 then 1 / F.order d else 0)) :=
      tsum_le_tsum fun sStar =>
        mul_le_mul_of_nonneg_left (hitGameOfTuple_zmod_swap_inner_le F v msgLen A n d a β sStar)
          zero_le
    _ ≤ _ := by
      have hrem :
          (∑ sStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) sStar *
            (if sStar = 0 then 1 else if v = .sdss2 then (1 : ℝ≥0∞) / F.order d else 0)) ≤
            (1 : ℝ≥0∞) / F.order d + 1 / F.order d := by
        have hsum :
            (∑ sStar : ZMod (F.order d),
              (PMF.uniformOfFintype (ZMod (F.order d)) sStar * (if sStar = 0 then 1 else 0) +
                PMF.uniformOfFintype (ZMod (F.order d)) sStar * ((1 : ℝ≥0∞) / F.order d))) =
              (1 : ℝ≥0∞) / F.order d + 1 / F.order d := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, PMF.uniformOfFintype_apply, one_div]
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]
        refine le_trans (Finset.sum_le_sum fun sStar _ => ?_) (le_of_eq hsum)
        by_cases hs : sStar = 0
        · simp only [hs, ↓reduceIte]; exact le_self_add
        · simp only [hs, ↓reduceIte, mul_zero, zero_add]; split_ifs <;> simp
      simp only [tsum_fintype, mul_add, Finset.sum_add_distrib]
      gcongr

open Classical in
private theorem simIdealCacheHitD_le_simWordZModHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    simIdealCacheHitD F v msgLen A n d true ≤
      simWordZModHitD F v msgLen A n d true + (2 : ℝ≥0∞) / F.order d := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have h1 : simIdealCacheHitD F v msgLen A n d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
              hitGameOfTuple F msgLen A n d
                (F.encode d (simZModSecret v a sStar rStar • F.generator d))
                (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val := by
    simp only [simIdealCacheHitD, PMF.monad_bind_eq_bind]
    have hswap : ∀ β : ZMod (F.order d),
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
              hitGameOfTuple F msgLen A n d
                (F.encode d (simZModSecret v a sStar rStar • F.generator d))
                (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val) =
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
                hitGameOfTuple F msgLen A n d
                  (F.encode d (simZModSecret v a sStar rStar • F.generator d))
                  (F.encode d (β • F.generator d)) ((a * β) • F.generator d)
                  sStar.val rStar.val := by
      intro β
      exact PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) _ _
    simp_rw [hswap]
    exact PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) _ _
  rw [h1]
  simp only [simWordZModHitD, PMF.monad_bind_eq_bind, PMF.bind_apply]
  have h2 : (2 : ℝ≥0∞) / F.order d = (1 : ℝ≥0∞) / F.order d + 1 / F.order d := by
    rw [← one_add_one_eq_two, ENNReal.add_div]
  rw [h2]
  calc _ ≤ ∑' a : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) a *
        ∑' β : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) β *
          ((∑' sStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) sStar *
              ∑' rStar : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) rStar *
                hitGameOfTuple F msgLen A n d
                  (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
                  (F.encode d (β • F.generator d)) ((a * β) • F.generator d)
                  sStar.val rStar.val true) +
            ((1 : ℝ≥0∞) / F.order d + 1 / F.order d)) :=
      tsum_le_tsum fun a => mul_le_mul_of_nonneg_left
        (tsum_le_tsum fun β => mul_le_mul_of_nonneg_left
          (hitGameOfTuple_zmod_swap_le F v msgLen A n d a β) zero_le) zero_le
    _ = _ := by
      have hsum : ∑ _ : ZMod (F.order d), ((F.order d : ℝ≥0∞))⁻¹ = 1 := by
        simp [Finset.sum_const, ZMod.card, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
            (ENNReal.natCast_ne_top _)]
      simp only [tsum_fintype, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        PMF.uniformOfFintype_apply, ZMod.card, one_div, hsum, mul_one]

private theorem simTwoStage_eq_runWith (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool) :
    let pks : SigncryptPublicKeys F :=
      ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩
    let simDist := fun r => ProbComp.eval (simWordReply F msgLen n d r)
    ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
      (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList) =
      (ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
        fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer simDist)
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd := by
  intro pks simDist
  rw [signcryptTwoStageSim, ProbComp.eval_bind, PMF.map_bind]
  have hinner : ∀ bc : SigncryptChoice × SimCache,
      PMF.map RandomOracle.ofList (ProbComp.eval (Prod.snd <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen n d)))
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)).run bc.2)) =
      (ProbOracleComp.runWith (RandomOracle.answer simDist)
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)
        (RandomOracle.ofList bc.2)).map Prod.snd := by
    intro bc
    rw [ProbComp.eval_map, PMF.map_comp]
    have hEv := congrArg (PMF.map Prod.snd)
      (RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, bc.1.state⟩) bc.2)
    simpa [Function.comp_def, PMF.map_comp] using hEv
  have hstep :
      (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m)) (memoize (simWordReply F msgLen n d)))
        (A.choose n pks)).run [])).bind (fun ⟨choice, cache₁⟩ =>
          PMF.map RandomOracle.ofList (ProbComp.eval (Prod.snd <$> (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (memoize (simWordReply F msgLen n d)))
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩)).run cache₁))) =
      (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m)) (memoize (simWordReply F msgLen n d)))
        (A.choose n pks)).run [])).bind (fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer simDist)
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩)
            (RandomOracle.ofList cache₁)).map Prod.snd) :=
    PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => hinner (choice, cache₁)
  dsimp only [pks] at hstep ⊢
  rw [hstep]
  have hEv1 := RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
    (A.choose n pks) []
  rw [show (fun x => match x with | (result, cache') => (result, RandomOracle.ofList cache')) =
    (fun x : SigncryptChoice × SimCache => (x.1, RandomOracle.ofList x.2)) from by
      funext ⟨_, _⟩; rfl] at hEv1
  symm
  rw [show (fun _ => none) = RandomOracle.ofList ([] : SimCache) from rfl, ← hEv1, PMF.bind_map]
  rfl

private theorem simTwoStage_closeTo_rom (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool) (Q₁ Q₂ : ℕ)
    (hQ₁ : (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
      F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    let pks : SigncryptPublicKeys F :=
      ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩
    CloseTo
      ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
        (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList)
      ((ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n pks) (fun _ => none)).bind fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd)
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  intro pks
  let simDist := fun r => ProbComp.eval (simWordReply F msgLen n d r)
  rw [simTwoStage_eq_runWith]
  have hc1 := (closeTo_runWith_answer_simWordReply_romDist F msgLen n d (A.choose n pks) hQ₁
    (fun _ => none)).bind_left fun ⟨choice, cache₁⟩ =>
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd
  have hc2 : CloseTo
      ((ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
        fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer simDist)
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd)
      ((ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
        fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd)
      ((Q₂ : ℝ≥0∞) / 2 ^ n) := by
    refine CloseTo.bind_right _ fun ⟨choice, cache₁⟩ hsup => ?_
    exact (closeTo_runWith_answer_simWordReply_romDist F msgLen n d _
      (hQ₂ (RandomOracle.answer simDist) choice cache₁ hsup) cache₁).map Prod.snd
  refine (hc2.trans hc1).mono (le_of_eq ?_)
  rw [add_comm ((Q₂ : ℝ≥0∞) / _), ← ENNReal.add_div, Nat.cast_add]

open Classical in
private noncomputable def hitRomFunD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) : PMF Bool :=
  (BitString.uniformList (msgLen n)).bind fun ctStar =>
    let pks : SigncryptPublicKeys F :=
      ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩
    ((ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)).bind fun ⟨choice, cache₁⟩ =>
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd).map
      fun cache₂ => decide (@CacheHitK F d ((a * b) • F.generator d) cache₂)

open Classical in
private theorem simWordZModHitD_romFun_closeTo_exp (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
          hitGameOfTuple F msgLen A n d
            (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
            (F.encode d (b • F.generator d)) ((a * b) • F.generator d) sStar.val rStar.val)
      ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
          hitRomFunD F v msgLen A n d a b sStar rStar)
      ((2 : ℝ≥0∞) / 2 ^ n) := by
  have ha := (F.closeTo_uniform_sampleExp n d).bind_left fun sStar =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
      hitRomFunD F v msgLen A n d a b sStar.val rStar.val
  have hb := CloseTo.bind_right ((ProbComp.eval (F.sampleExp n d)).map
    (fun k : ℕ => (k : ZMod (F.order d)))) fun sStar _ =>
      (F.closeTo_uniform_sampleExp n d).bind_left fun rStar =>
        hitRomFunD F v msgLen A n d a b sStar.val rStar.val
  simp only [PMF.bind_map, Function.comp_def] at ha hb
  have heq : ((ProbComp.eval (F.sampleExp n d)).bind fun s =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        hitRomFunD F v msgLen A n d a b (s : ZMod (F.order d)).val (r : ZMod (F.order d)).val) =
      ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
          hitRomFunD F v msgLen A n d a b sStar rStar) := by
    refine PMF.bind_congr_on_support _ _ _ fun s hs =>
      PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hsl : s < F.order d := by
      simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
        PMF.mem_support_map_iff] at hs
      rcases hs with ⟨y, _, rfl⟩; exact Nat.mod_lt y (F.prime_order d).pos
    have hrl : r < F.order d := by
      simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
        PMF.mem_support_map_iff] at hr
      rcases hr with ⟨y, _, rfl⟩; exact Nat.mod_lt y (F.prime_order d).pos
    rw [ZMod.val_natCast_of_lt hsl, ZMod.val_natCast_of_lt hrl]
  have hL : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
        hitRomFunD F v msgLen A n d a b sStar.val rStar.val) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
          hitGameOfTuple F msgLen A n d
            (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
            (F.encode d (b • F.generator d)) ((a * b) • F.generator d) sStar.val rStar.val) := by
    refine PMF.bind_congr_on_support _ _ _ fun sStar _ =>
      PMF.bind_congr_on_support _ _ _ fun rStar _ => ?_
    simp [hitRomFunD, hitGameOfTuple, PMF.map, Function.comp_def]
  rw [hL] at ha
  rw [heq] at hb
  refine (ha.trans hb).mono (le_of_eq ?_)
  push_cast; rw [← ENNReal.add_div, one_add_one_eq_two]

open Classical in
private theorem simWordZModHitD_le_simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ, sStar < F.order d → rStar < F.order d →
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    simWordZModHitD F v msgLen A n d true ≤
      simWordExpHitD F v msgLen A n d true + ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  have hSR : ∀ a b : ZMod (F.order d),
      CloseTo
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
            hitGameOfTuple F msgLen A n d
              (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
              (F.encode d (b • F.generator d)) ((a * b) • F.generator d) sStar.val rStar.val)
        ((simWordExpCacheD F v msgLen A n d a b).bind fun cache₂ =>
          PMF.pure (decide (@CacheHitK F d ((a * b) • F.generator d)
            (RandomOracle.ofList cache₂))))
        (((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
    intro a b
    have h1 := simWordZModHitD_romFun_closeTo_exp F v msgLen A n d a b
    have h2 : CloseTo
        ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
          (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
            hitRomFunD F v msgLen A n d a b sStar rStar)
        ((simWordExpCacheD F v msgLen A n d a b).bind fun cache₂ =>
          PMF.pure (decide (@CacheHitK F d ((a * b) • F.generator d)
            (RandomOracle.ofList cache₂))))
        (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
      simp only [simWordExpCacheD, PMF.monad_bind_eq_bind, PMF.bind_bind]
      refine CloseTo.bind_right _ fun sStar hs => CloseTo.bind_right _ fun rStar hr =>
        CloseTo.bind_right _ fun ctStar hct => ?_
      have hsl : sStar < F.order d := by
        simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
          PMF.mem_support_map_iff] at hs
        rcases hs with ⟨y, _, rfl⟩; exact Nat.mod_lt y (F.prime_order d).pos
      have hrl : rStar < F.order d := by
        simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
          PMF.mem_support_map_iff] at hr
        rcases hr with ⟨y, _, rfl⟩; exact Nat.mod_lt y (F.prime_order d).pos
      have hctlen : ctStar.length = msgLen n := BitString.length_of_mem_support_uniformList hct
      have hc := (simTwoStage_closeTo_rom F v msgLen A n d a b sStar rStar ctStar Q₁ Q₂
        (hQ₁ a b sStar rStar hsl hrl)
        (fun o ch c₁ => hQ₂ a b sStar rStar ctStar o ch c₁ hsl hrl hctlen)).symm.map
          (fun cache₂ => decide (@CacheHitK F d ((a * b) • F.generator d) cache₂))
      simpa [hitRomFunD, PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind] using hc
    refine (h1.trans h2).mono (le_of_eq ?_)
    rw [add_comm ((2 : ℝ≥0∞) / _), ← ENNReal.add_div]
    push_cast; rfl
  have hAll := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun a _ =>
    CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun b _ => hSR a b
  simpa [simWordZModHitD, simWordExpHitD, PMF.monad_bind_eq_bind] using closeTo_apply_true_le hAll

private theorem cacheHitK_lookup_idx {q : SigncryptOp × List Bool} {cache₂ : SimCache}
    (hsome : (RandomOracle.ofList cache₂ q).isSome = true) :
    ∃ idx < cache₂.length, ∃ val, cache₂.getD idx ((.kdf, []), []) = (q, val) := by
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hsome
  change List.lookup q cache₂ = some val at hval
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hval
  refine ⟨l₁.length, by simp, val, ?_⟩
  simp

private theorem cacheHitK_ofList_implies_exists_idx (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (K : F.Carrier d) (cache₂ : SimCache)
    (hhit : CacheHitK F.toPrimeOrderGroupFamily d K (RandomOracle.ofList cache₂)) :
    0 < cache₂.length ∧ ∃ idx < cache₂.length,
      candidateWordOfEntry F d (cache₂.getD idx ((.kdf, []), [])) = F.encode d K := by
  rcases hhit with hk | ⟨m, hh⟩
  · obtain ⟨idx, hlt, val, hget⟩ := cacheHitK_lookup_idx hk
    refine ⟨Nat.zero_lt_of_lt hlt, idx, hlt, ?_⟩
    have helem : F.isElem (d, F.encode d K) = true :=
      (F.isElem_eq_true_iff d (F.encode d K)).mpr ⟨K, rfl⟩
    rw [hget]
    simp [candidateWordOfEntry, helem]
  · obtain ⟨idx, hlt, val, hget⟩ := cacheHitK_lookup_idx hh
    refine ⟨Nat.zero_lt_of_lt hlt, idx, hlt, ?_⟩
    have hdec : decodeHashQuery F d (encSigncryptHashQuery ⟨F.encode d K, m⟩) = some (K, m) :=
      (decodeHashQuery_eq_some_iff).mpr rfl
    have hish : isHashQuery F d (encSigncryptHashQuery ⟨F.encode d K, m⟩) = true := by
      rw [isHashQuery_eq_isSome_decode, hdec, Option.isSome_some]
    rw [hget]
    dsimp only [candidateWordOfEntry]
    rw [hish]
    simp

private theorem card_mod_eq_ge_div {w Q idx : ℕ} (hQ : 0 < Q) (hidx : idx < Q) :
    2 ^ w / Q ≤ (Finset.univ.filter fun x : Fin (2 ^ w) => x.val % Q = idx).card := by
  let f : ℕ → Fin (2 ^ w) := fun j =>
    if hj : j < 2 ^ w / Q then ⟨j * Q + idx, by
      have hmul : (j + 1) * Q ≤ (2 ^ w / Q) * Q := Nat.mul_le_mul_right Q hj
      have hdiv : (2 ^ w / Q) * Q ≤ 2 ^ w := Nat.div_mul_le_self _ _
      linarith⟩ else ⟨0, Nat.two_pow_pos w⟩
  have hsub : (Finset.range (2 ^ w / Q)).image f ⊆
      Finset.univ.filter fun x : Fin (2 ^ w) => x.val % Q = idx := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' : j < 2 ^ w / Q := Finset.mem_range.mp hj
    have hval : (f j).val = j * Q + idx := by dsimp [f]; simp [hj']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hidx]
  have hinj : Set.InjOn f (Finset.range (2 ^ w / Q)) := by
    intro a ha b hb hab
    have ha' : a < 2 ^ w / Q := Finset.mem_range.mp ha
    have hb' : b < 2 ^ w / Q := Finset.mem_range.mp hb
    have hfa : (f a).val = a * Q + idx := by dsimp [f]; simp [ha']
    have hfb : (f b).val = b * Q + idx := by dsimp [f]; simp [hb']
    have hveq : a * Q + idx = b * Q + idx := hfa.symm.trans ((congrArg Fin.val hab).trans hfb)
    exact Nat.eq_of_mul_eq_mul_right hQ (Nat.add_right_cancel hveq)
  calc 2 ^ w / Q = (Finset.range (2 ^ w / Q)).card := (Finset.card_range _).symm
    _ = ((Finset.range (2 ^ w / Q)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

private theorem one_le_mul_eval_sampleModIndex_add {w Q idx M n : ℕ}
    (hQ : 0 < Q) (hidx : idx < Q) (hQM : Q ≤ M) (hnw : n ≤ w) :
    (1 : ℝ≥0∞) ≤ (M : ℝ≥0∞) * ProbComp.eval (ProbComp.sampleModIndex w Q) idx +
      (M : ℝ≥0∞) / 2 ^ n := by
  have hcard := card_mod_eq_ge_div (w := w) hQ hidx
  set c := (Finset.univ.filter fun x : Fin (2 ^ w) => x.val % Q = idx).card
  have hnat : 2 ^ w ≤ M * c + M * 2 ^ (w - n) := by
    have h1 : 2 ^ w ≤ Q * (2 ^ w / Q) + Q := by
      have hdm := Nat.div_add_mod (2 ^ w) Q
      have hmod := Nat.mod_lt (2 ^ w) hQ
      linarith
    have h2 : Q * (2 ^ w / Q) + Q ≤ M * c + M :=
      Nat.add_le_add (Nat.mul_le_mul hQM hcard) hQM
    have h3 : M ≤ M * 2 ^ (w - n) := Nat.le_mul_of_pos_right M (Nat.two_pow_pos _)
    linarith
  have heval : ProbComp.eval (ProbComp.sampleModIndex w Q) idx = (c : ℝ≥0∞) / 2 ^ w := by
    rw [ProbComp.sampleModIndex_eq_sampleModNat w hQ, ProbComp.eval_sampleModNat, PMF.map_apply]
    simp only [tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hsum : (∑ x : Fin (2 ^ w), if idx = x.val % Q then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        (c : ℝ≥0∞) * ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
      simp only [c, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine congrArg (· * _) (congrArg Nat.cast ?_)
      congr 1; ext x; simp [eq_comm]
    rw [hsum, div_eq_mul_inv]
    norm_cast
  have hpow : (2 ^ w : ℝ≥0∞) ≠ 0 := by positivity
  have htop : (2 ^ w : ℝ≥0∞) ≠ ⊤ := by simp
  have hpow_split : (2 ^ w : ℝ≥0∞) = (2 ^ n : ℝ≥0∞) * 2 ^ (w - n) := by
    norm_cast; rw [← pow_add, Nat.add_sub_of_le hnw]
  have hcast : (2 ^ w : ℝ≥0∞) ≤ (M : ℝ≥0∞) * c + M * 2 ^ (w - n) := by exact_mod_cast hnat
  calc (1 : ℝ≥0∞) = (2 ^ w : ℝ≥0∞) / 2 ^ w := (ENNReal.div_self hpow htop).symm
    _ ≤ ((M : ℝ≥0∞) * c + M * 2 ^ (w - n)) / 2 ^ w := ENNReal.div_le_div_right hcast _
    _ = (M : ℝ≥0∞) * (c / 2 ^ w) + (M * 2 ^ (w - n)) / (2 ^ n * 2 ^ (w - n)) := by
      rw [ENNReal.add_div, mul_div_assoc, ← hpow_split]
    _ = (M : ℝ≥0∞) * ProbComp.eval (ProbComp.sampleModIndex w Q) idx + (M : ℝ≥0∞) / 2 ^ n := by
      rw [heval]; congr 1
      have h2n0 : (2 ^ (w - n) : ℝ≥0∞) ≠ 0 := by positivity
      have h2nt : (2 ^ (w - n) : ℝ≥0∞) ≠ ⊤ := by simp
      rw [ENNReal.mul_div_mul_right _ _ h2n0 h2nt]

private theorem simWordExpCacheD_length_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ, sStar < F.order d → rStar < F.order d →
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F v msgLen A n d a b).support) :
    c₂.length ≤ Q₁ + Q₂ := by
  simp only [simWordExpCacheD, signcryptTwoStageSim, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc₂
  rcases hc₂ with ⟨sStar, hs, rStar, hr, ctStar, hct, ⟨choice, c₁⟩, hbc, gRes, hc2, rfl⟩
  have hsl : sStar < F.order d := by
    simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hs
    rcases hs with ⟨y, _, rfl⟩; exact Nat.mod_lt y (F.prime_order d).pos
  have hrl : rStar < F.order d := by
    simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.sampleModNat, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hr
    rcases hr with ⟨y, _, rfl⟩; exact Nat.mod_lt y (F.prime_order d).pos
  have hctlen : ctStar.length = msgLen n := BitString.length_of_mem_support_uniformList hct
  have hbc' : (choice, c₁) ∈ (ProbOracleComp.runWith (memoize fun q =>
      ProbComp.eval (simWordReply F msgLen n d q))
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩) []).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hbc
  have hc1Len : c₁.length ≤ Q₁ := by
    simpa using (RandomOracle.memoize_cache_bounds_prob _ _ (fun _ => 0) Q₁ 0
      (hQ₁ a b sStar rStar hsl hrl) (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _)
      [] c₁ choice hbc').1
  have hsup : (choice, RandomOracle.ofList c₁) ∈ (ProbOracleComp.runWith
      (RandomOracle.answer fun q => ProbComp.eval (simWordReply F msgLen n d q))
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩) (fun _ => none)).support := by
    have hEv := RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩) []
    rw [show (RandomOracle.ofList ([] : SimCache)) = (fun _ => none) from rfl] at hEv
    rw [← hEv, PMF.mem_support_map_iff]
    exact ⟨(choice, c₁), hbc, rfl⟩
  have hq2 := hQ₂ a b sStar rStar ctStar _ choice (RandomOracle.ofList c₁) hsl hrl hctlen hsup
  have hc2' : gRes ∈ (ProbOracleComp.runWith (memoize fun q =>
      ProbComp.eval (simWordReply F msgLen n d q))
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩) c₁).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hc2
  have hc2Len : gRes.2.length ≤ c₁.length + Q₂ :=
    (RandomOracle.memoize_cache_bounds_prob _ _ (fun _ => 0) Q₂ 0 hq2
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) c₁ gRes.2 gRes.1 hc2').1
  omega

open Classical in
private theorem simWordExpHitD_pointwise_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ, sStar < F.order d → rStar < F.order d →
      (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b).support) :
    PMF.pure (decide (@CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
      (RandomOracle.ofList c₂))) true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length)
        c₂.length)).bind fun idx => PMF.pure (decide (candidateWordOfEntry F d
          (c₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d)))) true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  by_cases hhit : @CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
      (RandomOracle.ofList c₂)
  · obtain ⟨hpos, idx, hidx, hcand⟩ := cacheHitK_ofList_implies_exists_idx F d _ c₂ hhit
    have hlen := simWordExpCacheD_length_le F.toPrimeOrderGroupFamily v msgLen A n d Q₁ Q₂
      hQ₁ hQ₂ a b hc₂
    have h1 := one_le_mul_eval_sampleModIndex_add hpos hidx hlen (Nat.le_add_right n c₂.length)
    have hle : ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx ≤
        ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length)).bind fun i =>
          PMF.pure (decide (candidateWordOfEntry F d (c₂.getD i ((.kdf, []), [])) =
            F.encode d ((a * b) • F.generator d)))) true := by
      rw [PMF.bind_apply]
      have hpt : ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx *
          PMF.pure (decide (candidateWordOfEntry F d (c₂.getD idx ((.kdf, []), [])) =
            F.encode d ((a * b) • F.generator d))) true =
          ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx := by
        rw [hcand]; simp [PMF.pure_apply]
      rw [← hpt]
      have hsum : Summable (fun i : ℕ =>
          ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) i *
            PMF.pure (decide (candidateWordOfEntry F d (c₂.getD i ((.kdf, []), [])) =
              F.encode d ((a * b) • F.generator d))) true) :=
        CompleteLattice.summable
      exact hsum.le_tsum idx fun _ _ => zero_le
    simp only [hhit, decide_true, PMF.pure_apply, ↓reduceIte]
    exact h1.trans (by gcongr)
  · simp [hhit, PMF.pure_apply]

private theorem tsum_pmf_mul_add_const_mul {α : Type*} (p : PMF α) (c d : ℝ≥0∞)
    (f : α → ℝ≥0∞) :
    (∑' x : α, p x * (c * f x + d)) = c * (∑' x : α, p x * f x) + d := by
  have hpt : ∀ x : α, p x * (c * f x + d) = c * (p x * f x) + p x * d :=
    fun x => by rw [mul_add, mul_left_comm]
  simp_rw [hpt]
  simp only [tsum_add, ← ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open Classical in
private theorem simWordExpHitD_le_cdhWord (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ, sStar < F.order d → rStar < F.order d →
      (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  have hCDH_eq : F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
      (signcryptToWordCDHAdversary F v msgLen A) n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b).bind fun cache₂ =>
            (ProbComp.eval (ProbComp.sampleModIndex (n + cache₂.length) cache₂.length)).bind
              fun idx => PMF.pure (decide (candidateWordOfEntry F d
                (cache₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d))) := by
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind,
      signcryptToWordCDHAdversary, simWordExpCacheD, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, BitString.eval_sampleList, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hCDH_eq]
  simp only [simWordExpHitD, PMF.monad_bind_eq_bind, PMF.bind_apply]
  have hle : (∑' a : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) a *
      ∑' b : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) b *
        ∑' c₂ : SimCache, simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b c₂ *
          PMF.pure (decide (@CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
            (RandomOracle.ofList c₂))) true) ≤
      ∑' a : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) a *
        ∑' b : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) b *
          ∑' c₂ : SimCache, simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b c₂ *
            (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length)
              c₂.length)).bind fun idx => PMF.pure (decide (candidateWordOfEntry F d
                (c₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d)))) true +
              ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
    refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun c₂ => ?_
    by_cases hs : simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b c₂ = 0
    · simp [hs]
    · exact mul_le_mul_of_nonneg_left (simWordExpHitD_pointwise_le F v msgLen A n d Q₁ Q₂ hQ₁ hQ₂
        a b ((PMF.mem_support_iff _ _).mpr hs)) zero_le
  refine hle.trans (le_of_eq ?_)
  simp_rw [tsum_pmf_mul_add_const_mul]
  congr 1

private theorem advantage_signcryptROMGameD_bit_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ, sStar < F.order d → rStar < F.order d →
      (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((2 * (Q₁ + Q₂) + 5 : ℕ) : ℝ≥0∞) / 2 ^ n + (5 : ℝ≥0∞) / F.order d := by
  have htri : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
          (realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)) +
        ↑((realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
          (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) :=
    (ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ _ _)).trans (le_of_eq (ENNReal.coe_add _ _))
  have h1 : ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)) ≤ (3 : ℝ≥0∞) / 2 ^ n :=
    Game.closeTo_iff_coe_advantage_le.mp
      (closeTo_realExpD_realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)
  have h2 : ↑((realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) ≤
      unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true := by
    have hadv := advantage_realZModD_unmaskedZModD_le F.toPrimeOrderGroupFamily v msgLen A bit n d
    have hcoe : (↑((unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d).succProbability) :
        ℝ≥0∞) = unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true :=
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
    simpa [hcoe] using (ENNReal.coe_le_coe.mpr hadv)
  have h3 := unmaskedCacheHitD_le_simIdealHitD F.toPrimeOrderGroupFamily v msgLen A n d
  have h4 := simIdealCacheHitD_le_simWordZModHitD F.toPrimeOrderGroupFamily v msgLen A n d
  have h5 := simWordZModHitD_le_simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d Q₁ Q₂
    hQ₁ hQ₂
  have h6 := simWordExpHitD_le_cdhWord F v msgLen A n d Q₁ Q₂ hQ₁ hQ₂
  have hmain : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      (3 : ℝ≥0∞) / 2 ^ n + (((((Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (signcryptToWordCDHAdversary F v msgLen A) n true +
          ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) + ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) +
            (2 : ℝ≥0∞) / F.order d + (3 : ℝ≥0∞) / F.order d) :=
    calc _ ≤ (3 : ℝ≥0∞) / 2 ^ n + unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true :=
          htri.trans (add_le_add h1 h2)
      _ ≤ (3 : ℝ≥0∞) / 2 ^ n + (simIdealCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true +
            (3 : ℝ≥0∞) / F.order d) := by gcongr
      _ ≤ (3 : ℝ≥0∞) / 2 ^ n + ((simWordZModHitD F.toPrimeOrderGroupFamily v msgLen A n d true +
            (2 : ℝ≥0∞) / F.order d) + (3 : ℝ≥0∞) / F.order d) := by gcongr
      _ ≤ (3 : ℝ≥0∞) / 2 ^ n + (((simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d true +
            ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) + (2 : ℝ≥0∞) / F.order d) +
              (3 : ℝ≥0∞) / F.order d) := by gcongr
      _ ≤ _ := by gcongr
  refine hmain.trans_eq ?_
  push_cast; simp only [div_eq_mul_inv]; ring

private theorem advantage_signcryptROMGameD_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ, sStar < F.order d → rStar < F.order d →
      (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / F.order d := by
  have htri : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) : ℝ≥0∞) ≤
      ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
          (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) +
        ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d).advantage
          (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) := by
    rw [Game.advantage_comm (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d)]
    exact (ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ _ _)).trans
      (le_of_eq (ENNReal.coe_add _ _))
  have hF := advantage_signcryptROMGameD_bit_le F v msgLen A false n d Q₁ Q₂ hQ₁ hQ₂
  have hT := advantage_signcryptROMGameD_bit_le F v msgLen A true n d Q₁ Q₂ hQ₁ hQ₂
  calc _ ≤ _ := htri.trans (add_le_add hF hT)
    _ = _ := by
      push_cast
      simp only [div_eq_mul_inv]
      ring

private theorem advantage_bind_bound_le {P : Type} (setup : PMF P)
    (exp₀ exp₁ : P → Game) (f : P → ℝ≥0∞)
    (h : ∀ p ∈ setup.support, ((exp₀ p).advantage (exp₁ p) : ℝ≥0∞) ≤ f p) :
    (Game.advantage (setup.bind exp₀) (setup.bind exp₁) : ℝ≥0∞) ≤
      ∑' p : P, setup p * f p := by
  have hpt : ∀ p ∈ setup.support,
      exp₀ p true ≤ exp₁ p true + f p ∧ exp₁ p true ≤ exp₀ p true + f p := fun p hp => by
    have hle := Game.apply_true_le_of_advantage_le (g₁ := exp₀ p) (g₂ := exp₁ p) le_rfl
    exact ⟨hle.1.trans (add_le_add_right (h p hp) _), hle.2.trans (add_le_add_right (h p hp) _)⟩
  have hsum₀ : (setup.bind exp₀) true ≤ (setup.bind exp₁) true + ∑' p : P, setup p * f p := by
    simp only [PMF.bind_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : setup p = 0
    · simp [hp]
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt p ((PMF.mem_support_iff _ _).mpr hp)).1 zero_le
  have hsum₁ : (setup.bind exp₁) true ≤ (setup.bind exp₀) true + ∑' p : P, setup p * f p := by
    simp only [PMF.bind_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : setup p = 0
    · simp [hp]
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpt p ((PMF.mem_support_iff _ _).mpr hp)).2 zero_le
  rcases eq_or_ne (∑' p : P, setup p * f p) ⊤ with htop | htop
  · simp [htop]
  · let r := (∑' p : P, setup p * f p).toNNReal
    have hr : (r : ℝ≥0∞) = ∑' p : P, setup p * f p := ENNReal.coe_toNNReal htop
    rw [← hr] at hsum₀ hsum₁ ⊢
    let x := Game.succProbability (setup.bind exp₀)
    let y := Game.succProbability (setup.bind exp₁)
    have hx : (x : ℝ≥0∞) = (setup.bind exp₀) true := ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
    have hy : (y : ℝ≥0∞) = (setup.bind exp₁) true := ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
    have hxR : (x : ℝ) ≤ y + r := by
      have h' : ((x : ℝ≥0∞)) ≤ ((y + r : ℝ≥0) : ℝ≥0∞) := by simpa [hx, hy] using hsum₀
      exact_mod_cast ENNReal.coe_le_coe.mp h'
    have hyR : (y : ℝ) ≤ x + r := by
      have h' : ((y : ℝ≥0∞)) ≤ ((x + r : ℝ≥0) : ℝ≥0∞) := by simpa [hx, hy] using hsum₁
      exact_mod_cast ENNReal.coe_le_coe.mp h'
    have hnn : nndist x y ≤ r := by
      rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq, abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add'.mpr (by linarith), sub_le_iff_le_add'.mpr (by linarith)⟩
    exact ENNReal.coe_le_coe.mpr hnn

private theorem advantage_signcryptROMGame_bind_sum_eq (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ M : ℕ) :
    (∑' d : F.Desc, setup n d *
      ((2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / M)) =
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame setup
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / M := by
  have hpt : ∀ d : F.Desc, setup n d *
      ((2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / M) =
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (setup n d *
        F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (signcryptToWordCDHAdversary F v msgLen A) n true) +
        setup n d * (((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n) +
        setup n d * ((10 : ℝ≥0∞) / M) := fun d => by rw [mul_add, mul_add, mul_left_comm]
  simp_rw [hpt]
  simp only [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  congr 2
  simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind,
    PMF.bind_apply, ← ENNReal.tsum_mul_left]

/-- Concrete security bound for Zheng signcryption (`SDSS1` and `SDSS2`): the outsider ROM
IND-CPA distinguishing advantage is bounded by `2 * (Q₁ + Q₂)` times the CDH success probability
of `signcryptToCDHAdversary`, plus statistical distance terms in `2 ^ (-n)` and `(F.order d)⁻¹`. -/
theorem advantage_signcryptROMGame_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (Q₁ Q₂ M : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ,
      sStar < F.order d → rStar < F.order d →
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂)
    (hM : ∀ d ∈ (setup n).support, M ≤ F.order d) :
    ((signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n).advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        (F.toPrimeOrderGroupFamily.cdhGame setup
          (signcryptToCDHAdversary F v msgLen A) n).succProbability +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / M := by
  have hsetup0 : signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n =
      (setup n).bind
        (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d) := rfl
  have hsetup1 : signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n =
      (setup n).bind
        (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) := rfl
  rw [hsetup0, hsetup1]
  refine (advantage_bind_bound_le (setup n) _ _
    (fun d => (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
      F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / M)
    fun d hd => ?_).trans ?_
  · have hD := advantage_signcryptROMGameD_le F v msgLen A n d Q₁ Q₂ (hQ₁ d hd) (hQ₂ d hd)
    refine hD.trans ?_
    gcongr
    exact hM d hd
  · rw [advantage_signcryptROMGame_bind_sum_eq]
    have hcdh := DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame F setup
      (signcryptToWordCDHAdversary F v msgLen A) n
    have hcoe : (↑((F.toPrimeOrderGroupFamily.cdhWordGame setup
        (signcryptToWordCDHAdversary F v msgLen A) n).succProbability) : ℝ≥0∞) =
        F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n true :=
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
    have hword_le : F.toPrimeOrderGroupFamily.cdhWordGame setup
        (signcryptToWordCDHAdversary F v msgLen A) n true ≤
        (F.toPrimeOrderGroupFamily.cdhGame setup
          (signcryptToCDHAdversary F v msgLen A) n).succProbability := by
      rw [← hcoe]
      exact ENNReal.coe_le_coe.mpr hcdh
    gcongr

/-! ### 4. Asymptotic ROM IND-CPA security under CDH and DDH -/

private theorem polynomiallyBounded_const_mul_add_one_pow {L : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (c d : ℕ) :
    PolynomiallyBounded (fun n => c * (L n + 1) ^ d) :=
  (PolynomiallyBounded.const c).mul ((hL.add (PolynomiallyBounded.const 1)).pow d)

private theorem length_encBits_eq (xs : List Bool) : (encBits xs).length = xs.length := rfl

private theorem exists_signcryptChoose_input_bound (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n) :
    ∃ E O Pk L₁ : ℕ → ℕ,
      PolynomiallyBounded E ∧ PolynomiallyBounded O ∧
        PolynomiallyBounded Pk ∧ PolynomiallyBounded L₁ ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ E n) ∧
      (∀ n, ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ O n) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), ∀ sStar rStar : ℕ,
        sStar < F.order d → rStar < F.order d →
          (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar).length ≤ Pk n) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ,
        sStar < F.order d → rStar < F.order d →
          ((encProd encUnary (encSigncryptPublicKeys F))
            (n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
              F.encode d (b • F.generator d)⟩)).length ≤ L₁ n) := by
  obtain ⟨cE, kE, hE⟩ := F.exists_length_encode_le
  obtain ⟨cO, kO, hO⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  have hSimPoly : ComputableInPolyTime
      (fun p : F.Desc × List Bool × ℕ × ℕ => simPubKeyWord F v p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd F.encDesc (encProd encBits (encProd encNat encNat))) encBits :=
    computableInPolyTime_simPubKeyWord F v (.fst _ _)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  obtain ⟨cP, kP, hP⟩ := hSimPoly.polyBounded_length.exists_le
  let E : ℕ → ℕ := fun n => cE * (B n + 1) ^ kE
  let O : ℕ → ℕ := fun n => cO * (B n + 1) ^ kO
  let PIn : ℕ → ℕ := fun n => 2 * B n + 1 + (2 * E n + 1 + (2 * O n + 1 + O n))
  let Pk : ℕ → ℕ := fun n => cP * (PIn n + 1) ^ kP
  let L₁ : ℕ → ℕ := fun n => 2 * n + 1 + (2 * B n + 1 + (2 * Pk n + 1 + E n))
  have hEPoly : PolynomiallyBounded E := polynomiallyBounded_const_mul_add_one_pow hBPoly cE kE
  have hOPoly : PolynomiallyBounded O := polynomiallyBounded_const_mul_add_one_pow hBPoly cO kO
  have hPInPoly : PolynomiallyBounded PIn := by
    refine ((((PolynomiallyBounded.const 2).mul hBPoly).add (.const 1)).add ?_)
    exact ((((PolynomiallyBounded.const 2).mul hEPoly).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hOPoly).add (.const 1)).add hOPoly))
  have hPkPoly : PolynomiallyBounded Pk := polynomiallyBounded_const_mul_add_one_pow hPInPoly cP kP
  have hL₁Poly : PolynomiallyBounded L₁ := by
    refine ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 1)).add ?_)
    exact ((((PolynomiallyBounded.const 2).mul hBPoly).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hPkPoly).add (.const 1)).add hEPoly))
  have hEBnd : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ E n :=
    fun n d hd x => (hE d x).trans (Nat.mul_le_mul_left cE
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hB n d hd) 1) kE))
  have hOBnd : ∀ n, ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ O n :=
    fun n d hd => (hO d).trans (Nat.mul_le_mul_left cO
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hB n d hd) 1) kO))
  have hPkBnd : ∀ n, ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), ∀ sStar rStar : ℕ,
      sStar < F.order d → rStar < F.order d →
        (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar).length ≤ Pk n := by
    intro n d hd a sStar rStar hs hr
    have hbD := hB n d hd
    have hbE := hEBnd n d hd (a • F.generator d)
    have hbS := (length_encNat_mono hs.le).trans (hOBnd n d hd)
    have hbR := (length_encNat_mono hr.le).trans (hOBnd n d hd)
    have hin : ((encProd F.encDesc (encProd encBits (encProd encNat encNat)))
        (d, F.encode d (a • F.generator d), sStar, rStar)).length ≤ PIn n := by
      simp only [Cslib.Encoding.length_encProd, length_encBits_eq, PIn]
      omega
    have hpk := hP (d, F.encode d (a • F.generator d), sStar, rStar)
    simp only [length_encBits_eq] at hpk
    exact hpk.trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) kP))
  refine ⟨E, O, Pk, L₁, hEPoly, hOPoly, hPkPoly, hL₁Poly, hEBnd, hOBnd, hPkBnd, ?_⟩
  intro n d hd a b sStar rStar hs hr
  have hbD := hB n d hd
  have hbPk := hPkBnd n d hd a sStar rStar hs hr
  have hbE := hEBnd n d hd (b • F.generator d)
  simp only [Cslib.Encoding.length_encProd, encSigncryptPublicKeys_apply,
    _root_.Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
    length_encBits_eq, L₁]
  omega

private theorem exists_signcryptGuess_input_bound (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (A : WordSigncryptAdversary F)
    (hA1 : IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
      (fun x => A.choose x.1 x.2))
    {B E O Pk L₁ : ℕ → ℕ} (hBPoly : PolynomiallyBounded B) (hEPoly : PolynomiallyBounded E)
    (hOPoly : PolynomiallyBounded O) (hPkPoly : PolynomiallyBounded Pk)
    (hL₁Poly : PolynomiallyBounded L₁)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n)
    (hE : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ E n)
    (hO : ∀ n, ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ O n)
    (hPk : ∀ n, ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), ∀ sStar rStar : ℕ,
      sStar < F.order d → rStar < F.order d →
        (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar).length ≤ Pk n)
    (hL₁ : ∀ n, ∀ d ∈ (setup n).support, ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ,
      sStar < F.order d → rStar < F.order d →
        ((encProd encUnary (encSigncryptPublicKeys F))
          (n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
            F.encode d (b • F.generator d)⟩)).length ≤ L₁ n) :
    ∃ L₂ : ℕ → ℕ, PolynomiallyBounded L₂ ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ)
        (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
        choice cache₁,
        sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
          (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
            F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
        (encSigncryptGuessInput F ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d))
          sStar rStar, F.encode d (b • F.generator d)⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).length ≤ L₂ n := by
  obtain ⟨cM, kM, hM⟩ := hmsgLen.polyBounded_length.exists_le
  obtain ⟨cS, kS, hS⟩ := hA1.length_le
  let M_len : ℕ → ℕ := fun n => cM * (n + 1) ^ kM
  let S_len : ℕ → ℕ := fun n => cS * (L₁ n + 1) ^ kS
  let Ct_len : ℕ → ℕ := fun n => 2 * M_len n + 1 + (2 * O n + 1 + O n)
  let L₂ : ℕ → ℕ := fun n =>
    2 * n + 1 + (2 * (2 * B n + 1 + (2 * Pk n + 1 + E n)) + 1 + (2 * Ct_len n + 1 + S_len n))
  have hMPoly : PolynomiallyBounded M_len :=
    polynomiallyBounded_const_mul_add_one_pow PolynomiallyBounded.id cM kM
  have hSPoly : PolynomiallyBounded S_len := polynomiallyBounded_const_mul_add_one_pow hL₁Poly cS kS
  have hCtPoly : PolynomiallyBounded Ct_len :=
    ((((PolynomiallyBounded.const 2).mul hMPoly).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hOPoly).add (.const 1)).add hOPoly))
  have hL₂Poly : PolynomiallyBounded L₂ := by
    refine ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 1)).add ?_)
    have hPks : PolynomiallyBounded (fun n => 2 * B n + 1 + (2 * Pk n + 1 + E n)) :=
      ((((PolynomiallyBounded.const 2).mul hBPoly).add (.const 1)).add
        ((((PolynomiallyBounded.const 2).mul hPkPoly).add (.const 1)).add hEPoly))
    exact ((((PolynomiallyBounded.const 2).mul hPks).add (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hCtPoly).add (.const 1)).add hSPoly))
  refine ⟨L₂, hL₂Poly, ?_⟩
  intro n d hd a b sStar rStar ctStar oracle choice cache₁ hs hr hct hsup
  have hmsg : msgLen n ≤ M_len n := by
    simpa [_root_.Turing.MultiTapeTM.encUnary_apply, List.length_replicate, M_len] using hM n
  have hch := hS (n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
    F.encode d (b • F.generator d)⟩) _ oracle (fun _ => none) cache₁ choice hsup
  have hch' : (encSigncryptChoice choice).length ≤ S_len n :=
    hch.trans (Nat.mul_le_mul_left cS
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hL₁ n d hd a b sStar rStar hs hr) 1) kS))
  have hstate : choice.state.length ≤ S_len n := by
    simp only [encSigncryptChoice_apply, Cslib.Encoding.length_encProd,
      length_encBits_eq] at hch'
    omega
  have hbD := hB n d hd
  have hbPk := hPk n d hd a sStar rStar hs hr
  have hbE := hE n d hd (b • F.generator d)
  have hbR := (length_encNat_mono hr.le).trans (hO n d hd)
  have hbS := (length_encNat_mono hs.le).trans (hO n d hd)
  simp only [encSigncryptGuessInput_apply, encSigncryptPublicKeys_apply,
    encSigncryptCiphertext_apply, Cslib.Encoding.length_encProd,
    _root_.Turing.MultiTapeTM.encUnary_apply, List.length_replicate,
    length_encBits_eq, L₂, Ct_len]
  omega

private theorem signcryptROMINDCPA_of_cdh_bound (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (hCDHAdv : Negligible fun n => Game.succProbability
      (F.toPrimeOrderGroupFamily.cdhGame setup (signcryptToCDHAdversary F v msgLen A) n))
    (Q₁ Q₂ m : ℕ → ℕ) (hQ₁Poly : PolynomiallyBounded Q₁) (hQ₂Poly : PolynomiallyBounded Q₂)
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hmNeg : Negligible fun n => (1 / m n : ℝ≥0))
    (hQ₁ : ∀ n, ∀ d ∈ (setup n).support, ∀ a b : ZMod (F.order d), ∀ sStar rStar : ℕ,
      sStar < F.order d → rStar < F.order d →
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩).IsQueryBounded (Q₁ n))
    (hQ₂ : ∀ n, ∀ d ∈ (setup n).support, ∀ (a b : ZMod (F.order d)) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
          (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F.toPrimeOrderGroupFamily v d
        (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded
          (Q₂ n)) :
    Negligible fun n =>
      Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) := by
  let rhs : ℕ → ℝ≥0 := fun n =>
    ((2 * (Q₁ n + Q₂ n) : ℕ) : ℝ≥0) * (F.toPrimeOrderGroupFamily.cdhGame setup
      (signcryptToCDHAdversary F v msgLen A) n).succProbability +
      ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
      (10 : ℝ≥0) * (1 / (m n : ℝ≥0))
  have hle : ∀ n, Game.advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤ rhs n := by
    intro n
    have hconc := advantage_signcryptROMGame_le F v setup msgLen A n (Q₁ n) (Q₂ n) (m n)
      (hQ₁ n) (hQ₂ n) (hm n)
    have hmNe : (m n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (hm0 n).ne'
    have h2Ne : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hrhs : (rhs n : ℝ≥0∞) =
        (2 * (Q₁ n + Q₂ n : ℕ) : ℝ≥0∞) *
          (F.toPrimeOrderGroupFamily.cdhGame setup
            (signcryptToCDHAdversary F v msgLen A) n).succProbability +
          ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / m n := by
      simp only [rhs, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div h2Ne,
        ENNReal.coe_div hmNe, ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_one,
        ENNReal.coe_pow]
      push_cast
      rw [mul_one_div]
    exact ENNReal.coe_le_coe.mp (hconc.trans_eq hrhs.symm)
  have hPoly1 : PolynomiallyBounded (fun n => 2 * (Q₁ n + Q₂ n)) :=
    (PolynomiallyBounded.const 2).mul (hQ₁Poly.add hQ₂Poly)
  have hPoly2 : PolynomiallyBounded (fun n => 4 * (Q₁ n + Q₂ n) + 10) :=
    ((PolynomiallyBounded.const 4).mul (hQ₁Poly.add hQ₂Poly)).add (.const 10)
  have hNeg1 : Negligible (fun n => ((2 * (Q₁ n + Q₂ n) : ℕ) : ℝ≥0) *
      (F.toPrimeOrderGroupFamily.cdhGame setup
        (signcryptToCDHAdversary F v msgLen A) n).succProbability) :=
    hCDHAdv.polynomiallyBounded_mul hPoly1
  have hNeg2 : Negligible (fun n => ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) :=
    hPoly2.negligible_div_two_pow
  have hNeg3 : Negligible (fun n => (10 : ℝ≥0) * (1 / (m n : ℝ≥0))) := hmNeg.const_mul 10
  exact negligible_of_le ((hNeg1.add hNeg2).add hNeg3) hle

end Cslib.Crypto.Signcryption

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Signcryption
open scoped NNReal

/-- **Asymptotic CDH security of Zheng signcryption (`SDSS1` and `SDSS2`):**
over any `DecodablePrimeOrderGroupFamily`, if `CDH` is hard relative to `setup`, `msgLen` is
computable in polynomial time in unary, group descriptions supported by `setup n` have bit-length
bounded by a polynomial `B n`, and every supported group order is bounded below by `m n > 0` with
`(m n)⁻¹` negligible, then `signcryptROMGame` is outsider ROM IND-CPA secure
(`SigncryptROMINDCPA`). -/
theorem DecodablePrimeOrderGroupFamily.CDH.signcryptROMINDCPA
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hmNeg : Negligible fun n => (1 / m n : ℝ≥0)) :
    SigncryptROMINDCPA F.toPrimeOrderGroupFamily v setup msgLen := by
  intro A hA
  obtain ⟨E, O, Pk, L₁, hEPoly, hOPoly, hPkPoly, hL₁Poly, hE, hO, hPk, hL₁⟩ :=
    exists_signcryptChoose_input_bound F.toPrimeOrderGroupFamily v setup hBPoly hB
  obtain ⟨L₂, hL₂Poly, hL₂⟩ := exists_signcryptGuess_input_bound F.toPrimeOrderGroupFamily v setup
    hmsgLen A hA.1 hBPoly hEPoly hOPoly hPkPoly hL₁Poly hB hE hO hPk hL₁
  obtain ⟨c₁, d₁, hq₁⟩ := hA.1.query_bounds
  obtain ⟨c₂, d₂, hq₂⟩ := hA.2.query_bounds
  let Q₁ : ℕ → ℕ := fun n => c₁ * (L₁ n + 1) ^ d₁
  let Q₂ : ℕ → ℕ := fun n => c₂ * (L₂ n + 1) ^ d₂
  have hQ₁Poly : PolynomiallyBounded Q₁ :=
    (PolynomiallyBounded.const c₁).mul ((hL₁Poly.add (.const 1)).pow d₁)
  have hQ₂Poly : PolynomiallyBounded Q₂ :=
    (PolynomiallyBounded.const c₂).mul ((hL₂Poly.add (.const 1)).pow d₂)
  have hCDHAdv := hCDH (signcryptToCDHAdversary F v msgLen A)
    (isPPT_signcryptToCDHAdversary F v hmsgLen hA)
  refine signcryptROMINDCPA_of_cdh_bound F v setup msgLen A hCDHAdv Q₁ Q₂ m hQ₁Poly hQ₂Poly
    hm0 hm hmNeg ?_ ?_
  · intro n d hd a b sStar rStar hs hr
    exact (hq₁ _).1.mono (Nat.mul_le_mul_left c₁
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hL₁ n d hd a b sStar rStar hs hr) 1) d₁))
  · intro n d hd a b sStar rStar ctStar oracle choice cache₁ hs hr hct hsup
    exact (hq₂ _).1.mono (Nat.mul_le_mul_left c₂
      (Nat.pow_le_pow_left
        (Nat.add_le_add_right (hL₂ n d hd a b sStar rStar ctStar oracle choice cache₁ hs hr hct
          hsup) 1) d₂))

/-- **Asymptotic DDH security of Zheng signcryption (`SDSS1` and `SDSS2`):**
since `DDH` implies `CDH` on prime-order groups with negligible `1 / order`
(`PrimeOrderGroupFamily.DDH.cdh`), `DDH` implies `SigncryptROMINDCPA` under the same
setup hypotheses. -/
theorem DecodablePrimeOrderGroupFamily.DDH.signcryptROMINDCPA
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hmNeg : Negligible fun n => (1 / m n : ℝ≥0)) :
    SigncryptROMINDCPA F.toPrimeOrderGroupFamily v setup msgLen :=
  DecodablePrimeOrderGroupFamily.CDH.signcryptROMINDCPA (hDDH.cdh hm0 hm hmNeg)
    hmsgLen hBPoly hB hm0 hm hmNeg

end Cslib.Crypto
