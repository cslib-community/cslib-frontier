/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Word-level Camenisch–Lysyanskaya signatures (Scheme A)

Word-level key generation, signing, re-randomization, and pairing-based verification for the
asymmetric `(G₀, G₁, GT)` Camenisch–Lysyanskaya Scheme A signature scheme over any
`DecodablePairingGroupFamily` `P`, together with uniform strict-PPT / polynomial-time
certificates, perfect completeness, message binding, and statistical re-randomization
unlinkability.

Here `P.G₀` is the first source group carrying signatures `(a, b, c)` (with polytime canonical
membership via `P.decode₀`), `P.G₁` is the second source group carrying public keys `(X, Y)`, and
`P.GT` is the target group. Canonical scalar messages are little-endian bit strings `msg` such
that `encNat (ofBits msg) = msg` and `ofBits msg < P.G₀.order d`.

## Main definitions

* `Cslib.Crypto.CamenischLysyanskayaSig.toParams`: instantiate algebraic `Params` from a
  `PairingGroupFamily`.
* `Cslib.Crypto.CamenischLysyanskayaSig.WordPublicKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordPublicKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.WordSecretKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordSecretKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.WordKeyPair`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordKeyPair`,
  `Cslib.Crypto.CamenischLysyanskayaSig.WordSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSigDecoder`: word-level Scheme A key/signature records,
  structure encodings, and total signature decoder.
* `Cslib.Crypto.CamenischLysyanskayaSig.isValidMsg`,
  `Cslib.Crypto.CamenischLysyanskayaSig.decodeMsg`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encodeSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.decodeSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encodePK`: canonical word codecs for messages, signatures,
  and public keys.
* `Cslib.Crypto.CamenischLysyanskayaSig.clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord`: word-level Scheme A algorithms.

## Main results

* `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.computableInPolyTime_clVerifyWord`: uniform strict-PPT
  and polynomial-time certificates.
* `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_iff_verify`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_message_binding`,
  `Cslib.Crypto.CamenischLysyanskayaSig.closeTo_clRerandWord_unlinkable`: soundness, completeness,
  re-randomization invariance, message binding, and `2 / 2 ^ n` statistical unlinkability.

## Scope

Matches `Cslib.Crypto.CamenischLysyanskayaSig` by admitting all canonical scalars `0 ≤ m < q`
(including `m = 0`) in `isValidMsg`, `decodeMsg`, `clSignWord`, and `clVerifyWord`. Excluding
`m = 0` for security over symmetric pairing families (`G₁ = G₀`, where `sign ⟨x, y⟩ 0 g =
⟨g, y • g, x • g⟩` allows trivial forgery from public key elements) stays open in `#5293`.
-/

public section

namespace Cslib.Crypto.CamenischLysyanskayaSig

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Pairing-family instantiation and word records -/

/-- Instantiate algebraic Scheme A parameters from a `PairingGroupFamily` at descriptor `d`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Word-level Camenisch–Lysyanskaya Scheme A public key `(d, pubX, pubY)`. -/
structure WordPublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Encoded public key element `X = x • g₁ ∈ G₁`. -/
  pubX : List Bool
  /-- Encoded public key element `Y = y • g₁ ∈ G₁`. -/
  pubY : List Bool

/-- Encoding of `WordPublicKey P` as the framed tuple `(groupParameters, pubX, pubY)`. -/
enc_structure encWordPublicKey (P : PairingGroupFamily) : WordPublicKey P where
  groupParameters : P.G₀.encDesc, pubX : encBits, pubY : encBits

/-- Word-level Camenisch–Lysyanskaya Scheme A secret key `(d, expX, expY)`. -/
structure WordSecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Primary secret exponent residue `x`. -/
  expX : ℕ
  /-- Secondary secret exponent residue `y`. -/
  expY : ℕ

/-- Encoding of `WordSecretKey P` as the framed tuple `(groupParameters, expX, expY)` with binary
exponents. -/
enc_structure encWordSecretKey (P : PairingGroupFamily) : WordSecretKey P where
  groupParameters : P.G₀.encDesc, expX : encNat, expY : encNat

/-- Paired word-level Scheme A public and secret keys generated by `clKeyGenWord`. -/
structure WordKeyPair (P : PairingGroupFamily) where
  /-- Word-level public key. -/
  publicKey : WordPublicKey P
  /-- Word-level secret key. -/
  secretKey : WordSecretKey P

/-- Encoding of `WordKeyPair P` as `(publicKey, secretKey)`. -/
enc_structure encWordKeyPair (P : PairingGroupFamily) : WordKeyPair P where
  publicKey : (encWordPublicKey P), secretKey : (encWordSecretKey P)

/-- Decoded word-level Camenisch–Lysyanskaya Scheme A signature triple `(a, b, c)`. -/
structure WordSig where
  /-- Encoded base element `a`. -/
  a : List Bool
  /-- Encoded element `b = y • a`. -/
  b : List Bool
  /-- Encoded element `c = (x + m * x * y) • a`. -/
  c : List Bool
  deriving DecidableEq

/-- Encoding of `WordSig` as the framed triple `(a, b, c)`. -/
enc_structure encWordSig : WordSig where
  a : encBits, b : encBits, c : encBits

/-- Total polynomial-time decoder for a framed signature triple `WordSig`. -/
@[expose] def clSigDecoder : Decoder encWordSig :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (a, b, c) => ⟨a, b, c⟩) (fun s => (s.a, s.b, s.c)) (fun _ => rfl)
    (fun (a, b, c) => (encWordSig_apply ⟨a, b, c⟩).symm)

/-! ### Canonical message, signature, and public-key codecs -/

/-- Boolean test checking whether `msg` is the canonical binary encoding of a natural `< q`. -/
@[expose] def isValidMsg (F : PrimeOrderGroupFamily) (d : F.Desc) (msg : List Bool) : Bool :=
  (encNat (ofBits msg) == msg) && decide (ofBits msg < F.order d)

/-- Partial decoder for canonical scalar messages in `ZMod q`. -/
@[expose] def decodeMsg (F : PrimeOrderGroupFamily) (d : F.Desc) (msg : List Bool) :
    Option (ZMod (F.order d)) :=
  if isValidMsg F d msg then some (ofBits msg : ZMod (F.order d)) else none

/-- `isValidMsg` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValidMsg (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × List Bool => isValidMsg F p.1 p.2)
      (encProd F.encDesc encBits) encBool := by
  have hd := ComputableInPolyTime.fst F.encDesc encBits
  have hmsg := ComputableInPolyTime.snd F.encDesc encBits
  have hval := ComputableInPolyTime.bitsToNat.comp hmsg
  have hcanon := (ComputableInPolyTime.natBits.comp hval).beq hmsg
  have hlt := ComputableInPolyTime.binary_lt' hval (F.computableInPolyTime_order.comp hd)
  exact hcanon.bool_and' hlt

/-- Decoding `encNat m` for `m < q` recovers `(m : ZMod q)`. -/
theorem decodeMsg_encNat (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} (hm : m < F.order d) :
    decodeMsg F d (encNat m) = some (m : ZMod (F.order d)) := by
  simp [decodeMsg, isValidMsg, hm]

/-- Canonical message decoding is injective on accepted words. -/
theorem decodeMsg_injective (F : PrimeOrderGroupFamily) (d : F.Desc)
    {msg₁ msg₂ : List Bool} {m : ZMod (F.order d)}
    (h₁ : decodeMsg F d msg₁ = some m) (h₂ : decodeMsg F d msg₂ = some m) :
    msg₁ = msg₂ := by
  simp only [decodeMsg, isValidMsg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₁ h₂
  split_ifs at h₁ with hv₁
  · split_ifs at h₂ with hv₂
    · have hcast : (ofBits msg₁ : ZMod (F.order d)) = (ofBits msg₂ : ZMod (F.order d)) := by
        have := Option.some.inj h₁; have := Option.some.inj h₂; exact this ▸ ‹_›
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv₁.2,
        Nat.mod_eq_of_lt hv₂.2] at hval
      rw [← hv₁.1, ← hv₂.1, hval]

/-- Encode a Scheme A signature `(a, b, c)` as a framed word. -/
@[expose] def encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) : List Bool :=
  encWordSig ⟨P.G₀.encode d σ.a, P.G₀.encode d σ.b, P.G₀.encode d σ.c⟩

/-- Canonical partial decoder for Scheme A signatures over a `DecodablePairingGroupFamily`. -/
@[expose] def decodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : List Bool) : Option (Sig (P.G₀.Carrier d)) :=
  let ws := clSigDecoder.decode sig
  if encWordSig ws == sig then
    match P.decode₀ d ws.a, P.decode₀ d ws.b, P.decode₀ d ws.c with
    | some a, some b, some c => some ⟨a, b, c⟩
    | _, _, _ => none
  else none

/-- Decoding an encoded signature recovers it. -/
theorem decodeSig_encodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) :
    decodeSig P d (encodeSig P.toPairingGroupFamily d σ) = some σ := by
  unfold decodeSig encodeSig
  rw [clSigDecoder.decode_enc]
  simp [P.decode₀_encode]

/-- Canonical signature decoding implies the input word equals `encodeSig`. -/
theorem encodeSig_eq_of_decodeSig_eq_some (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {sig : List Bool} {σ : Sig (P.G₀.Carrier d)} (h : decodeSig P d sig = some σ) :
    sig = encodeSig P.toPairingGroupFamily d σ := by
  unfold decodeSig at h
  rcases hdec : clSigDecoder.decode sig with ⟨aW, bW, cW⟩
  rw [hdec] at h
  dsimp only at h
  split_ifs at h with hframe
  · cases ha : P.decode₀ d aW <;> cases hb : P.decode₀ d bW <;> cases hc : P.decode₀ d cW <;>
      simp only [ha, hb, hc, reduceCtorEq, Option.some.injEq] at h
    subst h
    have heq := beq_iff_eq.mp hframe
    rw [← heq, encodeSig, P.encode_eq_of_decode₀_eq_some ha, P.encode_eq_of_decode₀_eq_some hb,
      P.encode_eq_of_decode₀_eq_some hc]

/-- Encode a Scheme A public key together with its group descriptor `d`. -/
@[expose] def encodePK (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) : WordPublicKey P :=
  ⟨d, P.G₁.encode d pk.X, P.G₁.encode d pk.Y⟩

/-! ### Word-level Scheme A algorithms and efficiency certificates -/

/-- Word-level Scheme A key generation: sample `x, y` via `sampleExp` and return
`⟨⟨d, x • g₁, y • g₁⟩, ⟨d, x, y⟩⟩`. -/
@[expose] noncomputable def clKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (WordKeyPair P) := do
  let x ← P.G₀.sampleExp n d
  let y ← P.G₀.sampleExp n d
  let g₁ := P.G₁.encode d (P.G₁.generator d)
  return ⟨⟨d, P.G₁.smul (d, x, g₁), P.G₁.smul (d, y, g₁)⟩, ⟨d, x, y⟩⟩

/-- Word-level Scheme A signing: sample nonzero `r ← sampleNonzeroExp` and compute
`(r • g₀, y • (r • g₀), ((x + m * x * y) % q) • (r • g₀))`. -/
@[expose] noncomputable def clSignWord (P : PairingGroupFamily) (n : ℕ)
    (sk : WordSecretKey P) (msg : List Bool) : ProbComp (List Bool) := do
  let d := sk.groupParameters
  let r ← P.G₀.sampleNonzeroExp n d
  let m := ofBits msg
  let q := P.G₀.order d
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let aW := P.G₀.smul (d, r, g₀)
  let bW := P.G₀.smul (d, sk.expY % q, aW)
  let e := (sk.expX + m * sk.expX * sk.expY) % q
  let cW := P.G₀.smul (d, e, aW)
  return encWordSig ⟨aW, bW, cW⟩

/-- Word-level Scheme A signature re-randomization: scale each component by nonzero `t`. -/
@[expose] noncomputable def clRerandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (sig : List Bool) : ProbComp (List Bool) := do
  let t ← P.G₀.sampleNonzeroExp n d
  let ws := clSigDecoder.decode sig
  return encWordSig ⟨P.G₀.smul (d, t, ws.a), P.G₀.smul (d, t, ws.b), P.G₀.smul (d, t, ws.c)⟩

/-- Word-level Scheme A pairing verification on `(pk, msg, sig)`. -/
@[expose] def clVerifyWord (P : DecodablePairingGroupFamily)
    (pk : WordPublicKey P.toPairingGroupFamily) (msg sig : List Bool) : Bool :=
  let d := pk.groupParameters
  let ws := clSigDecoder.decode sig
  let g₁ := P.G₁.encode d (P.G₁.generator d)
  let m := ofBits msg
  isValidMsg P.G₀ d msg &&
    (encWordSig ws == sig) &&
    P.isElem₀ (d, ws.a) && P.isElem₀ (d, ws.b) && P.isElem₀ (d, ws.c) &&
    (ws.a != P.G₀.encode d 0) &&
    (P.pairEncoded (d, ws.a, pk.pubY) == P.pairEncoded (d, ws.b, g₁)) &&
    (P.pairEncoded (d, P.G₀.add (d, ws.a, P.G₀.smul (d, m, ws.b)), pk.pubX) ==
      P.pairEncoded (d, ws.c, g₁))

/-- `clKeyGenWord` is uniformly strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_clKeyGenWord (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn (encWordKeyPair P) (fun a => clKeyGenWord P (n a) (d a)) := by
  let E1 := encProd encIn encNat
  let E2 := encProd E1 encNat
  have h1 : IsPPTOn encIn encNat (fun a => P.G₀.sampleExp (n a) (d a)) :=
    P.G₀.isPPTOn_sampleExp hn hd
  have hfst1 : ComputableInPolyTime Prod.fst E1 encIn := .fst _ _
  have h2 : IsPPTOn E1 encNat (fun q => P.G₀.sampleExp (n q.1) (d q.1)) :=
    P.G₀.isPPTOn_sampleExp (hn.comp hfst1) (hd.comp hfst1)
  have hd2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => d p.1.1) E2 P.G₀.encDesc :=
    hd.comp (hfst1.comp (ComputableInPolyTime.fst E1 encNat))
  have hx2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.2) E2 encNat :=
    (ComputableInPolyTime.fst E1 encNat).snd'
  have hy2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.2) E2 encNat :=
    ComputableInPolyTime.snd E1 encNat
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd2
  have hX := P.G₁.computableInPolyTime_smul.comp (hd2.prod (hx2.prod hg₁))
  have hY := P.G₁.computableInPolyTime_smul.comp (hd2.prod (hy2.prod hg₁))
  let outFn (q : γ × ℕ) (y : ℕ) : WordKeyPair P :=
    let g₁ := P.G₁.encode (d q.1) (P.G₁.generator (d q.1))
    ⟨⟨d q.1, P.G₁.smul (d q.1, q.2, g₁), P.G₁.smul (d q.1, y, g₁)⟩, ⟨d q.1, q.2, y⟩⟩
  have hout : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => outFn p.1 p.2)
      E2 (encWordKeyPair P) := by
    refine encWordKeyPair_mk_polyTime P
      (encWordPublicKey_mk_polyTime P hd2 hX hY) (encWordSecretKey_mk_polyTime P hd2 hx2 hy2)
  have hmain := h1.bind_with (second := fun a x => outFn (a, x) <$> P.G₀.sampleExp (n a) (d a))
    (h2.map_with hout)
  refine hmain.congr fun a => ?_
  simp [clKeyGenWord, outFn, bind_pure_comp]

/-- `clSignWord` is uniformly strict PPT whenever `n`, `sk`, and `msg` are computable in
polynomial time. -/
@[program_certificate] theorem isPPTOn_clSignWord (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {sk : γ → WordSecretKey P} {msg : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hsk : ComputableInPolyTime sk encIn (encWordSecretKey P))
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsPPTOn encIn encBits (fun a => clSignWord P (n a) (sk a) (msg a)) := by
  let E1 := encProd encIn encNat
  have hsamp : IsPPTOn encIn encNat
      (fun a => P.G₀.sampleNonzeroExp (n a) (sk a).groupParameters) :=
    P.G₀.isPPTOn_sampleNonzeroExp hn (encWordSecretKey_groupParameters_polyTime P hsk)
  have h1_0 : ComputableInPolyTime Prod.fst E1 encIn := .fst _ _
  have hr : ComputableInPolyTime Prod.snd E1 encNat := .snd _ _
  have hsk1 := hsk.comp h1_0
  have hd := encWordSecretKey_groupParameters_polyTime P hsk1
  have hx := encWordSecretKey_expX_polyTime P hsk1
  have hy := encWordSecretKey_expY_polyTime P hsk1
  have hm := ComputableInPolyTime.bitsToNat.comp (hmsg.comp h1_0)
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have ha := P.G₀.computableInPolyTime_smul_comp hd hr hg₀
  have hyq := ComputableInPolyTime.binary_mod' hy hq
  have hb := P.G₀.computableInPolyTime_smul_comp hd hyq ha
  have hmxy := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.binary_mul.comp
    (hm.prod hx)).prod hy)
  have he := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx hmxy) hq
  have hc := P.G₀.computableInPolyTime_smul_comp hd he ha
  let outFn (a : γ) (r : ℕ) : List Bool :=
    let d := (sk a).groupParameters; let q := P.G₀.order d
    let aW := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    encWordSig ⟨aW, P.G₀.smul (d, (sk a).expY % q, aW),
      P.G₀.smul (d, ((sk a).expX + ofBits (msg a) * (sk a).expX * (sk a).expY) % q, aW)⟩
  have hout : ComputableInPolyTime (fun p : γ × ℕ => outFn p.1 p.2) E1 encBits :=
    (encWordSig_mk_polyTime ha hb hc).encoding_comp
  exact (hsamp.map_with hout).congr fun a => by simp [clSignWord, outFn, bind_pure_comp]

/-- `clRerandWord` is uniformly strict PPT whenever `n`, `d`, and `sig` are computable in
polynomial time. -/
@[program_certificate] theorem isPPTOn_clRerandWord (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc} {sig : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    IsPPTOn encIn encBits (fun a => clRerandWord P (n a) (d a) (sig a)) := by
  let E1 := encProd encIn encNat
  have hsamp : IsPPTOn encIn encNat (fun a => P.G₀.sampleNonzeroExp (n a) (d a)) :=
    P.G₀.isPPTOn_sampleNonzeroExp hn hd
  have h1_0 : ComputableInPolyTime Prod.fst E1 encIn := .fst _ _
  have ht : ComputableInPolyTime Prod.snd E1 encNat := .snd _ _
  have hd1 := hd.comp h1_0
  have hdec : ComputableInPolyTime (fun p : γ × ℕ => clSigDecoder.decode (sig p.1)) E1
      encWordSig := clSigDecoder.computableInPolyTime.comp (hsig.comp h1_0)
  have ha := P.G₀.computableInPolyTime_smul_comp hd1 ht (encWordSig_a_polyTime hdec)
  have hb := P.G₀.computableInPolyTime_smul_comp hd1 ht (encWordSig_b_polyTime hdec)
  have hc := P.G₀.computableInPolyTime_smul_comp hd1 ht (encWordSig_c_polyTime hdec)
  let outFn (a : γ) (t : ℕ) : List Bool :=
    let ws := clSigDecoder.decode (sig a)
    encWordSig ⟨P.G₀.smul (d a, t, ws.a), P.G₀.smul (d a, t, ws.b), P.G₀.smul (d a, t, ws.c)⟩
  have hout : ComputableInPolyTime (fun p : γ × ℕ => outFn p.1 p.2) E1 encBits :=
    (encWordSig_mk_polyTime ha hb hc).encoding_comp
  exact (hsamp.map_with hout).congr fun a => by simp [clRerandWord, outFn, bind_pure_comp]

/-- `clVerifyWord` is computable in plain polynomial time whenever `pk`, `msg`, and `sig` are
computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_clVerifyWord
    (P : DecodablePairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {pk : γ → WordPublicKey P.toPairingGroupFamily} {msg sig : γ → List Bool}
    (hpk : ComputableInPolyTime pk encIn (encWordPublicKey P.toPairingGroupFamily))
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => clVerifyWord P (pk a) (msg a) (sig a)) encIn encBool := by
  have hd := encWordPublicKey_groupParameters_polyTime P.toPairingGroupFamily hpk
  have hxW := encWordPublicKey_pubX_polyTime P.toPairingGroupFamily hpk
  have hyW := encWordPublicKey_pubY_polyTime P.toPairingGroupFamily hpk
  have hdec : ComputableInPolyTime (fun a => clSigDecoder.decode (sig a)) encIn encWordSig :=
    clSigDecoder.computableInPolyTime.comp hsig
  have haW := encWordSig_a_polyTime hdec
  have hbW := encWordSig_b_polyTime hdec
  have hcW := encWordSig_c_polyTime hdec
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hm := ComputableInPolyTime.bitsToNat.comp hmsg
  have hvMsg := (computableInPolyTime_isValidMsg P.G₀).comp (hd.prod hmsg)
  have hvFrame := hdec.encoding_comp.beq hsig
  have hvA := P.computableInPolyTime_isElem₀_app hd haW
  have hvB := P.computableInPolyTime_isElem₀_app hd hbW
  have hvC := P.computableInPolyTime_isElem₀_app hd hcW
  have hvNz := ComputableInPolyTime.bool_not.comp
    (haW.beq (P.G₀.computableInPolyTime_encode_zero hd))
  have hp1 := (P.computableInPolyTime_pairEncoded.comp (hd.prod (haW.prod hyW))).beq
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (hbW.prod hg₁)))
  have hamb := P.G₀.computableInPolyTime_add_comp hd haW
    (P.G₀.computableInPolyTime_smul_comp hd hm hbW)
  have hp2 := (P.computableInPolyTime_pairEncoded.comp (hd.prod (hamb.prod hxW))).beq
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (hcW.prod hg₁)))
  exact ((((((hvMsg.bool_and' hvFrame).bool_and' hvA).bool_and' hvB).bool_and' hvC).bool_and'
    hvNz).bool_and' hp1).bool_and' hp2

/-! ### Correctness, soundness, binding, and statistical unlinkability -/

/-- Word-level verification holds iff `msg` and `sig` decode canonically and satisfy algebraic
`Params.Verify`. -/
theorem clVerifyWord_iff_verify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) (msg sig : List Bool) :
    clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig = true ↔
      ∃ m σ, decodeMsg P.G₀ d msg = some m ∧ decodeSig P d sig = some σ ∧
        (toParams P.toPairingGroupFamily d).Verify pk m σ := by
  rcases hdec : clSigDecoder.decode sig with ⟨aW, bW, cW⟩
  simp only [clVerifyWord, encodePK, hdec, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hvMsg, hframe⟩, haE⟩, hbE⟩, hcE⟩, haNz⟩, hp1⟩, hp2⟩
    dsimp only [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀] at haE hbE hcE
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp haE
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbE
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcE
    have haW : aW = P.G₀.encode d a := P.encode_eq_of_decode₀_eq_some ha
    have hbW : bW = P.G₀.encode d b := P.encode_eq_of_decode₀_eq_some hb
    have hcW : cW = P.G₀.encode d c := P.encode_eq_of_decode₀_eq_some hc
    refine ⟨(ofBits msg : ZMod (P.G₀.order d)), ⟨a, b, c⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [decodeMsg, hvMsg]
    · simp [decodeSig, hdec, hframe, ha, hb, hc]
    · intro h0; exact haNz (haW.trans (congrArg (P.G₀.encode d) h0))
    · rw [haW, hbW, P.pairEncoded_encode, P.pairEncoded_encode] at hp1
      exact P.GT.encode_injective d hp1
    · rw [haW, hbW, hcW, P.G₀.smul_encode, P.G₀.add_encode, P.pairEncoded_encode,
        P.pairEncoded_encode] at hp2
      exact P.GT.encode_injective d hp2
  · rintro ⟨m, ⟨a, b, c⟩, hm, hσ, haNz, hp1, hp2⟩
    have hvMsg : isValidMsg P.G₀ d msg = true := by
      simp only [decodeMsg] at hm; split_ifs at hm with hv; exact hv
    have hmEq : (ofBits msg : ZMod (P.G₀.order d)) = m := by
      simp only [decodeMsg, hvMsg, ↓reduceIte, Option.some.injEq] at hm; exact hm
    have hsigEq : sig = encodeSig P.toPairingGroupFamily d ⟨a, b, c⟩ :=
      encodeSig_eq_of_decodeSig_eq_some P d hσ
    have htrip : WordSig.mk aW bW cW =
        ⟨P.G₀.encode d a, P.G₀.encode d b, P.G₀.encode d c⟩ := by
      rw [← hdec, hsigEq, encodeSig, clSigDecoder.decode_enc]
    obtain ⟨rfl, rfl, rfl⟩ := WordSig.mk.inj htrip
    refine ⟨⟨⟨⟨⟨⟨⟨hvMsg, hsigEq.symm⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]
    · simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]
    · simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]
    · intro h0; exact haNz (P.G₀.encode_injective d h0)
    · rw [P.pairEncoded_encode, P.pairEncoded_encode]; exact congrArg (P.GT.encode d) hp1
    · rw [P.G₀.smul_encode, P.G₀.add_encode, P.pairEncoded_encode, P.pairEncoded_encode, hmEq]
      exact congrArg (P.GT.encode d) hp2

/-- `clSignWord` outputs the exact encoding of algebraic `sign` with base `r • g₀`. -/
theorem eval_clSignWord_eq (P : PairingGroupFamily) (n : ℕ) (sk : WordSecretKey P)
    (msg : List Bool) :
    ProbComp.eval (clSignWord P n sk msg) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n sk.groupParameters)).map fun (r : ℕ) =>
        encodeSig P sk.groupParameters
          (sign ⟨(sk.expX : ZMod (P.G₀.order sk.groupParameters)),
              (sk.expY : ZMod (P.G₀.order sk.groupParameters))⟩
            (ofBits msg : ZMod (P.G₀.order sk.groupParameters))
            ((r : ZMod (P.G₀.order sk.groupParameters)) •
              P.G₀.generator sk.groupParameters)) := by
  simp only [clSignWord, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext r
  let d := sk.groupParameters
  have ha : P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d) := P.G₀.smul_encode _ _ _
  have hb : P.G₀.smul (d, sk.expY % P.G₀.order d,
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) =
      P.G₀.encode d ((sk.expY : ZMod (P.G₀.order d)) •
        ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    rw [P.G₀.smul_encode, ZMod.natCast_mod]
  have hc : P.G₀.smul (d, (sk.expX + ofBits msg * sk.expX * sk.expY) % P.G₀.order d,
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) =
      P.G₀.encode d (((sk.expX : ZMod (P.G₀.order d)) +
        (ofBits msg : ZMod (P.G₀.order d)) *
        (sk.expX : ZMod (P.G₀.order d)) * (sk.expY : ZMod (P.G₀.order d))) •
          ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    rw [P.G₀.smul_encode, ZMod.natCast_mod]; push_cast; rfl
  simp only [Function.comp_apply, ha, hb, hc, encodeSig, sign, d]

/-- Perfect completeness: every signature produced by `clSignWord` on a canonical message verifies
under the corresponding public key. -/
theorem clVerifyWord_clSignWord (P : DecodablePairingGroupFamily) (n : ℕ)
    (sk : WordSecretKey P.toPairingGroupFamily) (msg : List Bool)
    (hmsg : isValidMsg P.G₀ sk.groupParameters msg = true)
    {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval (clSignWord P.toPairingGroupFamily n sk msg)).support) :
    clVerifyWord P (encodePK P.toPairingGroupFamily sk.groupParameters
      ((toParams P.toPairingGroupFamily sk.groupParameters).publicKey
        ⟨(sk.expX : ZMod (P.G₀.order sk.groupParameters)),
          (sk.expY : ZMod (P.G₀.order sk.groupParameters))⟩)) msg sig = true := by
  have : Fact (P.G₀.order sk.groupParameters).Prime := ⟨P.G₀.prime_order sk.groupParameters⟩
  rw [eval_clSignWord_eq, PMF.mem_support_map_iff] at hsig
  rcases hsig with ⟨r, hr, rfl⟩
  rw [clVerifyWord_iff_verify]
  refine ⟨(ofBits msg : ZMod (P.G₀.order sk.groupParameters)), _, by simp [decodeMsg, hmsg],
    decodeSig_encodeSig P sk.groupParameters _,
    (toParams P.toPairingGroupFamily sk.groupParameters).verify_sign _ _ ?_⟩
  exact smul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n sk.groupParameters hr)
    (P.G₀.generator_ne_zero sk.groupParameters)

/-- `clRerandWord` on an encoded signature scales all three components by `t ← sampleNonzeroExp`. -/
theorem eval_clRerandWord_encodeSig (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) :
    ProbComp.eval (clRerandWord P n d (encodeSig P d σ)) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map fun (t : ℕ) =>
        encodeSig P d (rerand (t : ZMod (P.G₀.order d)) σ) := by
  simp only [clRerandWord, encodeSig, clSigDecoder.decode_enc, ProbComp.eval_bind,
    ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext t
  simp only [Function.comp_apply, P.G₀.smul_encode, rerand]

/-- Perfect re-randomization invariance: every re-randomized output of an accepted signature is
still accepted by `clVerifyWord`. -/
theorem clVerifyWord_clRerandWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) (msg sig : List Bool)
    (hver : clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig = true)
    {sig' : List Bool}
    (hsig' : sig' ∈ (ProbComp.eval (clRerandWord P.toPairingGroupFamily n d sig)).support) :
    clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig' = true := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨m, σ, hm, hσ, hv⟩ := (clVerifyWord_iff_verify P d pk msg sig).mp hver
  have hsigEq := encodeSig_eq_of_decodeSig_eq_some P d hσ
  rw [hsigEq, eval_clRerandWord_encodeSig, PMF.mem_support_map_iff] at hsig'
  rcases hsig' with ⟨t, ht, rfl⟩
  rw [clVerifyWord_iff_verify]
  exact ⟨m, rerand (t : ZMod (P.G₀.order d)) σ, hm, decodeSig_encodeSig P d _,
    ((toParams P.toPairingGroupFamily d).verify_rerand_iff
      (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht) pk m σ).mpr hv⟩

/-- Non-degeneracy of `(toParams P d).pair _ g₂` on `P.G₀.Carrier d`. -/
private theorem pair_right_g₂_zero (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₀.Carrier d)
    (hu : (toParams P d).pair u (toParams P d).g₂ = 0) : u = 0 :=
  P.pair_right_generator_injective d (by simpa [toParams] using hu)

/-- Message binding for word-level verification under nonzero secret exponents `x, y`. -/
theorem clVerifyWord_message_binding (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {sk : SecretKey (P.G₀.order d)} (hx : sk.x ≠ 0) (hy : sk.y ≠ 0)
    {msg₁ msg₂ sig : List Bool}
    (h₁ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg₁ sig = true)
    (h₂ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg₂ sig = true) :
    msg₁ = msg₂ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨m₁, σ₁, hm₁, hσ₁, hv₁⟩ := (clVerifyWord_iff_verify P d _ msg₁ sig).mp h₁
  obtain ⟨m₂, σ₂, hm₂, hσ₂, hv₂⟩ := (clVerifyWord_iff_verify P d _ msg₂ sig).mp h₂
  have hσEq : σ₁ = σ₂ := Option.some.inj (hσ₁.symm.trans hσ₂)
  subst hσEq
  obtain ⟨_, hsign⟩ := ((toParams P.toPairingGroupFamily d).verify_iff_eq_sign
    (pair_right_g₂_zero P.toPairingGroupFamily d) sk m₁ σ₁).mp hv₁
  rw [hsign] at hv₂
  have hmEq : m₂ = m₁ := (toParams P.toPairingGroupFamily d).eq_of_verify_sign
    (pair_right_g₂_zero P.toPairingGroupFamily d) hx hy hv₂
  exact decodeMsg_injective P.G₀ d hm₁ (hmEq ▸ hm₂)

/-- Statistical unlinkability: re-randomizing any two accepted signatures on `msg` yields
distributions within statistical distance `2 / 2 ^ n`. -/
theorem closeTo_clRerandWord_unlinkable (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (msg sig₁ sig₂ : List Bool)
    (h₁ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg sig₁ = true)
    (h₂ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg sig₂ = true) :
    CloseTo (ProbComp.eval (clRerandWord P.toPairingGroupFamily n d sig₁))
      (ProbComp.eval (clRerandWord P.toPairingGroupFamily n d sig₂)) (2 / 2 ^ n : ℝ≥0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨m₁, σ₁, hm₁, hσ₁, hv₁⟩ := (clVerifyWord_iff_verify P d _ msg sig₁).mp h₁
  obtain ⟨m₂, σ₂, hm₂, hσ₂, hv₂⟩ := (clVerifyWord_iff_verify P d _ msg sig₂).mp h₂
  have hmEq : m₁ = m₂ := Option.some.inj (hm₁.symm.trans hm₂)
  subst hmEq
  rw [encodeSig_eq_of_decodeSig_eq_some P d hσ₁, encodeSig_eq_of_decodeSig_eq_some P d hσ₂,
    eval_clRerandWord_encodeSig, eval_clRerandWord_encodeSig]
  have hstep : ∀ σ : Sig (P.G₀.Carrier d),
      CloseTo ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map
        fun (t : ℕ) => encodeSig P.toPairingGroupFamily d (rerand (t : ZMod (P.G₀.order d)) σ))
      (((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map
        fun t : (ZMod (P.G₀.order d))ˣ => rerand (t : ZMod (P.G₀.order d)) σ).map
          (encodeSig P.toPairingGroupFamily d)) (1 / 2 ^ n : ℝ≥0) := fun σ => by
    have h := (P.G₀.closeTo_sampleNonzeroExp_units n d).map
      (fun t => encodeSig P.toPairingGroupFamily d (rerand t σ))
    simpa only [PMF.map_comp, Function.comp_def] using h
  have hc₁ := hstep σ₁
  have hc₂ := hstep σ₂
  have heq := (toParams P.toPairingGroupFamily d).map_rerand_eq_map_rerand
    (pair_right_g₂_zero P.toPairingGroupFamily d)
    (fun u => (P.G₀.smul_generator_surjective d u).imp fun _ h => h.symm) sk m₁ hv₁ hv₂
  rw [heq] at hc₁
  have htri := hc₁.trans hc₂.symm
  have hsum : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]
  exact hsum ▸ htri

end Cslib.Crypto.CamenischLysyanskayaSig
