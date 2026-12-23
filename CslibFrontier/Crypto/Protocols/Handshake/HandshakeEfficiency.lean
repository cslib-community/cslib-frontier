/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseXX
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Computational.DiffieHellman.CyclicGroupFamily
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Efficiency Certificates for TLS 1.3 and Noise XX Reductions

Uniform `(1^n, d)`-indexed strict-PPT (`IsPPTOn`, `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`)
and strict oracle-PPT (`IsOraclePPTOn`, lowered to word oracles via `Cslib.OracleCodec.toWord`
with unary-polynomial reply caps) efficiency certificates for every explicit security reduction
defined in `CslibFrontier.Crypto.Protocols.Handshake.TLS13Core` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseXX` over an arbitrary
`PrimeOrderGroupFamily`, drawing exponents via `familySampleExp` (casting
`PrimeOrderGroupFamily.sampleExp n d` modulo `F.order d`, within statistical distance `1 / 2 ^ n`
of exact uniform on `ZMod (F.order d)`).

Each certificate constructs one uniform strict-(oracle-)PPT Turing machine reading the unary
security parameter `1^n` and public group parameters `d` (`encHandshakeParam F`, `encParamInput`,
or `PrimeOrderGroupFamily.encDDHInput`) rather than fixing finite instances outside the machine
clock. The three DDH reductions directly discharge `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`
and yield `Negligible` DDH advantage under `PrimeOrderGroupFamily.DDH`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.HandshakeParam`,
  `Cslib.Crypto.Protocols.Handshake.encHandshakeParam`,
  `Cslib.Crypto.Protocols.Handshake.ParamInput`,
  `Cslib.Crypto.Protocols.Handshake.encParamInput`,
  `Cslib.Crypto.Protocols.Handshake.encGroupElem`,
  `Cslib.Crypto.Protocols.Handshake.encGroupScalar`: uniform `(1^n, d)` parameter and dependent
  input encodings over a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.Handshake.familySampleExp`: fair-coin approximate exponent sampler
  casting `PrimeOrderGroupFamily.sampleExp n d` into `ZMod (F.order d)`.
* `Cslib.Crypto.Protocols.Handshake.TLS13EncCtx`: uniform `(1^n, d)`-indexed encoding and
  primitive-PPT context for a family of `TLS13Scheme` instances.
* `Cslib.Crypto.Protocols.Handshake.NoiseXXEncCtx`: uniform `(1^n, d)`-indexed encoding and
  primitive-PPT context for a family of `NoiseXXScheme` instances.

## Main results

* `Cslib.Crypto.Protocols.Handshake.isPPTOn_familySampleExp`,
  `Cslib.Crypto.Protocols.Handshake.closeTo_uniform_familySampleExp`: uniform strict-PPT
  realization and `1 / 2 ^ n` `CloseTo` distance for `familySampleExp`.
* Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates for all 14 TLS 1.3 reductions
  (`isPPTOn_tls13FSCont`, `isPPTOn_tls13FSIdealCont`, `isPPTOn_tls13BindCont`,
  `isPPT_tls13ToDDH`, `isPPTOn_tls13ToHsExtractKDF`, `isOraclePPTOn_tls13ToHsExpandPRF`,
  `isPPTOn_tls13FSToMsExtractKDF`, `isOraclePPTOn_tls13FSToApExpandPRF`,
  `isOraclePPTOn_tls13ToSigForger`, `isPPTOn_tls13ToCVCRHF`, `isPPTOn_tls13ToBindCRHF`,
  `isPPTOn_tls13BindToFkKDF`, `isPPTOn_tls13BindToMACChoose`, `isPPTOn_tls13BindToMACGuess`)
  and `negligible_tls13ToDDH_of_ddh`.
* Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates for all 8 parameterized Noise XX
  reductions (`isPPT_noiseXXFSToDDH`, `isPPTOn_noiseXXFSToEeKDF`,
  `isOraclePPTOn_noiseXXFSToEsPRF`, `isOraclePPTOn_noiseXXFSToSePRF`,
  `isPPTOn_noiseXXFSToSplitKDF`, `isPPT_noiseXXKCIToDDH`, `isOraclePPTOn_noiseXXKCIToDualPRF`,
  `isPPTOn_noiseXXKCIToAEADForge`) and `negligible_noiseXXFSToDDH_of_ddh`,
  `negligible_noiseXXKCIToDDH_of_ddh`.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Structure/inductive encodings -/

section Encodings

variable {G R Aux K D PK SK Sig St₁ St₂ CTStatic CTEmpty : Type} {q : ℕ}

/-- Polynomial-time encoding of `TLS13Label`. -/
abbrev encTLS13Label : TLS13Label ↪ List Bool :=
  encFinEnum TLS13Label

/-- Polynomial-time encoding of `TLS13ClientHello`. -/
enc_structure encTLS13ClientHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ClientHello G R where
  clientRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerHello`. -/
enc_structure encTLS13ServerHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ServerHello G R where
  serverRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerFlight`. -/
enc_structure encTLS13ServerFlight (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13ServerFlight G R Aux Sig K where
  sh : (encTLS13ServerHello encG encR), ee : encAux, cert : encAux,
  certVerify : encSig, finished : encK

/-- Polynomial-time encoding of `TLS13CVTranscript`. -/
enc_structure encTLS13CVTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) :
    TLS13CVTranscript G R Aux where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  ee : encAux, cert : encAux

/-- Polynomial-time encoding of `TLS13FinTranscript`. -/
enc_structure encTLS13FinTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) :
    TLS13FinTranscript G R Aux Sig where
  cv : (encTLS13CVTranscript encG encR encAux), certVerify : encSig

/-- Polynomial-time encoding of `TLS13FullTranscript`. -/
enc_structure encTLS13FullTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13FullTranscript G R Aux Sig K where
  fin : (encTLS13FinTranscript encG encR encAux encSig), finished : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13MatchedInput`. -/
enc_structure encTLS13MatchedInput (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool)
    (encSK : SK ↪ List Bool) (encSt₂ : St₂ ↪ List Bool) :
    TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ where
  state : encSt₂, sk : encSK,
  serverTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  clientTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  sigValid : encBool, finishedKey : encK, derivedHandshake : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13BindMACState`. -/
enc_structure encTLS13BindMACState (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encSt₁ : St₁ ↪ List Bool) :
    TLS13Scheme.TLS13BindMACState G R Sig St₁ where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  sig : encSig, st₁ : encSt₁

/-- Polynomial-time encoding of `NoiseXXMsg1`. -/
enc_structure encNoiseXXMsg1 (encG : G ↪ List Bool) :
    NoiseXXMsg1 G where
  ephemeral : encG

/-- Polynomial-time encoding of `NoiseXXMsg2`. -/
enc_structure encNoiseXXMsg2 (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg2 G CTStatic CTEmpty where
  ephemeral : encG, encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXMsg3`. -/
enc_structure encNoiseXXMsg3 (encS : CTStatic ↪ List Bool) (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg3 CTStatic CTEmpty where
  encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXTranscript`. -/
enc_structure encNoiseXXTranscript (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXTranscript G CTStatic CTEmpty where
  msg1 : (encNoiseXXMsg1 encG), msg2 : (encNoiseXXMsg2 encG encS encE),
  msg3 : (encNoiseXXMsg3 encS encE)

/-- Polynomial-time encoding of `NoiseXXScheme.NoiseXXFSView`. -/
enc_structure encNoiseXXFSView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXScheme.NoiseXXFSView G q K D CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp,
  transcript : (encNoiseXXTranscript encG encS encE),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

/-- Polynomial-time encoding of a DDH group-element triple `(X, Y, Z)`: right-nested `encProd`
framing `X` via `encG`, then framing `Y` via `encG`, followed by unframed trailing `Z` via
`encG`. -/
abbrev encDDHTriple (encG : G ↪ List Bool) : (G × G × G) ↪ List Bool :=
  encProd encG (encProd encG encG)

/-- Polynomial-time encoding of a 4-argument nonce-bearing `NonceCipher` input `(k, x, ad, n)`:
right-nested `encProd` framing key `k` (`encK`), then payload or ciphertext `x` (`encX`), then
associated data `ad` (`encD`), followed by unframed trailing binary nonce `n` (`encNat`). -/
abbrev encAEADNonceIn {X : Type} (encK : K ↪ List Bool) (encX : X ↪ List Bool)
    (encD : D ↪ List Bool) : (K × X × D × ℕ) ↪ List Bool :=
  encProd encK (encProd encX (encProd encD encNat))

end Encodings

/-! ### 2. Uniform `(1^n, d)` family encodings and exponent sampling -/

/-- Uniform `(1^n, d)` parameter bundle for a handshake protocol family over a
`PrimeOrderGroupFamily`: unary security parameter `secParam` and public group parameters
`groupParameters`. -/
structure HandshakeParam (F : PrimeOrderGroupFamily) : Type where
  /-- Security parameter `n`, encoded in unary (`1^n`). -/
  secParam : ℕ
  /-- Public prime-order group parameters `d`, encoded via `F.encDesc`. -/
  groupParameters : F.Desc

/-- Encoding of `HandshakeParam F` framing unary `1^n` before `F.encDesc d`. -/
enc_structure encHandshakeParam (F : PrimeOrderGroupFamily) : HandshakeParam F where
  secParam : encUnary, groupParameters : F.encDesc

/-- Dependent input pairing uniform `(1^n, d)` parameters with a parameter-indexed value `V p`. -/
structure ParamInput (F : PrimeOrderGroupFamily) (V : HandshakeParam F → Type) : Type where
  /-- Uniform `(1^n, d)` parameter bundle. -/
  param : HandshakeParam F
  /-- Parameter-indexed value. -/
  val : V param

/-- Encoding of `ParamInput F V` framing `(1^n, d)` before the encoded `V p` value. -/
enc_structure encParamInput (F : PrimeOrderGroupFamily) (V : HandshakeParam F → Type)
    (encV : ∀ p, V p ↪ List Bool) : ParamInput F V where
  param : (encHandshakeParam F),
  val : (encV param) using (encV param).injective

/-- Encoding of group elements in `F.Carrier d` via `F.encode d`. -/
@[expose] def encGroupElem (F : PrimeOrderGroupFamily) (d : F.Desc) :
    F.Carrier d ↪ List Bool :=
  ⟨F.encode d, F.encode_injective d⟩

/-- Encoding of canonical scalar residues in `ZMod (F.order d)` via their binary natural value
`ZMod.val`. -/
@[expose] def encGroupScalar (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ZMod (F.order d) ↪ List Bool :=
  ⟨fun x => encNat x.val, fun _ _ h => ZMod.val_injective _ (encNat.injective h)⟩

/-- Uniform fair-coin approximate exponent sampler in `ZMod (F.order d)` obtained by casting
`PrimeOrderGroupFamily.sampleExp n d` modulo `F.order d`. -/
@[expose] noncomputable def familySampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (ZMod (F.order d)) :=
  (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d

/-- `familySampleExp` is uniform strict PPT on `(1^n, d)`. -/
theorem isPPTOn_familySampleExp (F : PrimeOrderGroupFamily) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encGroupScalar F p.groupParameters <$> familySampleExp F p.secParam p.groupParameters) := by
  have hraw : IsPPTOn (encHandshakeParam F) encBits
      (fun p => encNat <$> F.sampleExp p.secParam p.groupParameters) :=
    isPPTOn_iff_encoded.mp (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
  refine hraw.congr fun p => ?_
  simp only [familySampleExp, ProbComp.eval_map, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun a ha => ?_
  have hlt : a < F.order p.groupParameters := F.lt_order_of_mem_support_sampleExp ha
  change encNat a = encNat (a : ZMod (F.order p.groupParameters)).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- `familySampleExp F n d` lies within statistical distance `1 / 2 ^ n` of exact uniform on
`ZMod (F.order d)`. -/
-- game-spelling: exempt[ennreal-in-signature] (CloseTo takes ℝ≥0∞, matching SampleExp)
theorem closeTo_uniform_familySampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d)))
      (ProbComp.eval (familySampleExp F n d)) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simpa only [familySampleExp, ProbComp.eval_map] using F.closeTo_uniform_sampleExp n d

/-! #### Private dependent-PPT combinators -/

section DependentCombinators

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

private abbrev sfst {ι : Type} {β : ι → Type}
    {encI : ι ↪ List Bool} {enc : ∀ i, β i ↪ List Bool} :
    ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encI enc) encI :=
  ComputableInPolyTime.sigmaFst encI enc

private abbrev sparam {F : PrimeOrderGroupFamily}
    {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (ParamInput.param (F := F) (V := V))
      (encParamInput F V encV) (encHandshakeParam F) :=
  (ComputableInPolyTime.fst (encHandshakeParam F) encBits).comp
    (ComputableInPolyTime.of_eq (f := fun x : ParamInput F V => (x.param, encV x.param x.val))
      fun _ => rfl)

private theorem computable_param_sec {F : PrimeOrderGroupFamily} :
    ComputableInPolyTime (HandshakeParam.secParam (F := F))
      (encHandshakeParam F) encUnary := by fun_prop

private theorem computable_param_desc {F : PrimeOrderGroupFamily} :
    ComputableInPolyTime (HandshakeParam.groupParameters (F := F))
      (encHandshakeParam F) F.encDesc := by fun_prop

@[local fun_prop]
private theorem computable_sigmaSnd {ι : Type} {β : ι → Type}
    {encI : ι ↪ List Bool} {enc : ∀ i, β i ↪ List Bool} :
    ComputableInPolyTime (fun x : Σ i, β i => enc x.1 x.2) (encSigma encI enc) encBits :=
  (ComputableInPolyTime.sigmaView encI encBits (fun i b => enc i b) fun _ _ => rfl).snd'

@[local fun_prop]
private theorem computable_paramInput_val {F : PrimeOrderGroupFamily}
    {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (fun x : ParamInput F V => encV x.param x.val)
      (encParamInput F V encV) encBits :=
  (ComputableInPolyTime.snd (encHandshakeParam F) encBits).comp
    (ComputableInPolyTime.of_eq (f := fun x : ParamInput F V => (x.param, encV x.param x.val))
      fun _ => rfl)

private theorem computable_encProd_mk {α : Type} {A B : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {encB : ∀ a, B a ↪ List Bool}
    {u : ∀ a, A a} {v : ∀ a, B a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encB a (v a)) enc encBits) :
    ComputableInPolyTime (fun a => encProd (encA a) (encB a) (u a, v a)) enc encBits :=
  (hu.prod hv).of_enc_eq fun _ => rfl

private theorem computable_encProd_fst {α : Type} {A B : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {encB : ∀ a, B a ↪ List Bool} {f : ∀ a, A a × B a}
    (hf : ComputableInPolyTime (fun a => encProd (encA a) (encB a) (f a)) enc encBits) :
    ComputableInPolyTime (fun a => encA a (f a).1) enc encBits := by
  have hp : ComputableInPolyTime (fun a => (encA a (f a).1, encB a (f a).2))
      enc (encProd encBits encBits) := hf.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encBits encBits).comp hp

private theorem computable_encProd_snd {α : Type} {A B : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {encB : ∀ a, B a ↪ List Bool} {f : ∀ a, A a × B a}
    (hf : ComputableInPolyTime (fun a => encProd (encA a) (encB a) (f a)) enc encBits) :
    ComputableInPolyTime (fun a => encB a (f a).2) enc encBits := by
  have hp : ComputableInPolyTime (fun a => (encA a (f a).1, encB a (f a).2))
      enc (encProd encBits encBits) := hf.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encBits encBits).comp hp

private theorem computable_encOption_none {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} :
    ComputableInPolyTime (fun a => encOption (encA a) none) enc encBits :=
  (ComputableInPolyTime.const (encOption encBits none)).of_enc_eq fun _ => rfl

private theorem computable_encOption_some {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {u : ∀ a, A a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits) :
    ComputableInPolyTime (fun a => encOption (encA a) (some (u a))) enc encBits :=
  ((ComputableInPolyTime.optionSome encBits).comp hu).of_enc_eq fun _ => rfl

private theorem computable_decide_eq_of_enc {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    [∀ a, DecidableEq (A a)] {encA : ∀ a, A a ↪ List Bool} {u v : ∀ a, A a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encA a (v a)) enc encBits) :
    ComputableInPolyTime (fun a => decide (u a = v a)) enc encBool := by
  have h : ComputableInPolyTime (fun a => decide (encA a (u a) = encA a (v a))) enc encBool := by
    realize_ppt
  exact h.of_enc_eq fun a => congrArg encBool (decide_eq_decide.mpr (encA a).injective.eq_iff.symm)

private theorem computable_decide_ne_of_enc {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    [∀ a, DecidableEq (A a)] {encA : ∀ a, A a ↪ List Bool} {u v : ∀ a, A a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encA a (v a)) enc encBits) :
    ComputableInPolyTime (fun a => decide (u a ≠ v a)) enc encBool := by
  have h : ComputableInPolyTime (fun a => decide (encA a (u a) ≠ encA a (v a))) enc encBool := by
    realize_ppt
  exact h.of_enc_eq fun a =>
    congrArg encBool (decide_eq_decide.mpr (not_congr (encA a).injective.eq_iff.symm))

private def sigmaOptionToOptionSigma {α : Type} {β : α → Type} :
    (Σ a, Option (β a)) → Option (Σ a, β a)
  | ⟨_, none⟩ => none
  | ⟨a, some b⟩ => some ⟨a, b⟩

private theorem computable_sigmaOptionToOptionSigma {α : Type} {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} :
    ComputableInPolyTime (sigmaOptionToOptionSigma (α := α) (β := β))
      (encSigma encA (fun a => encOption (encB a)))
      (encOption (encSigma encA encB)) := by
  have hview : ComputableInPolyTime
      (fun x : Σ a, Option (β a) => (x.1, x.2.map (encB x.1)))
      (encSigma encA (fun a => encOption (encB a)))
      (encProd encA (encOption encBits)) :=
    ComputableInPolyTime.sigmaView (β := fun a => Option (β a))
      (enc := fun a => encOption (encB a)) encA (encOption encBits)
      (fun a o => o.map (encB a)) fun a o => by cases o <;> rfl
  have hmap : ComputableInPolyTime
      (fun p : α × Option (List Bool) => p.2.map fun w => (p.1, w))
      (encProd encA (encOption encBits)) (encOption (encProd encA encBits)) := by
    realize_ppt
  exact (hmap.comp hview).of_enc_eq fun ⟨a, o⟩ => by cases o <;> rfl

private theorem IsPPTOn.dbind {α γ : Type} {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, ProbComp (β a)} {second : ∀ a, β a → ProbComp γ}
    (hfirst : IsPPTOn encA encBits (fun a => encB a <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsPPTOn (encSigma encA encB) encC (fun x => second x.1 x.2)) :
    IsPPTOn encA encC (fun a => first a >>= second a) := by
  have hpair : IsPPTOn encA (encSigma encA encB)
      (fun a => (⟨a, ·⟩ : β a → Sigma β) <$> first a) := by
    have hprod : IsPPTOn encA (encProd encA encBits)
        (fun a => (fun w => (a, w)) <$> (encB a <$> first a)) := by
      fun_prop
    refine hprod.congr_enc id (fun _ => rfl) fun a => ?_
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, encSigma_apply, encProd_apply,
      encBits_apply, id_eq]
  refine (hpair.bind (hsecond sfst computable_sigmaSnd)).congr fun a => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  rfl

private theorem IsOraclePPTOn.dbind {Op α γ : Type} [DecidableEq Op] {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, FunctionOracleComp Op (β a)} {second : ∀ a, β a → FunctionOracleComp Op γ}
    (hfirst : IsOraclePPTOn encA encBits (fun a => encB a <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsOraclePPTOn (encSigma encA encB) encC (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => first a >>= second a) := by
  have hpair : IsOraclePPTOn encA (encSigma encA encB)
      (fun a => (⟨a, ·⟩ : β a → Sigma β) <$> first a) := by
    refine hfirst.keep_input.congr_enc id (fun _ => rfl) fun a State oracle s => ?_
    simp only [ProbOracleComp.runWith_map, PMF.map_comp]
    congr 1
  refine (hpair.bind (hsecond sfst computable_sigmaSnd)).congr fun a State oracle s => ?_
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.bind_map]
  rfl

private theorem IsPPTOn.dbind_param {F : PrimeOrderGroupFamily} {α γ : Type}
    {B : HandshakeParam F → Type} {encA : α ↪ List Bool} {encB : ∀ p, B p ↪ List Bool}
    {encC : γ ↪ List Bool} {p : α → HandshakeParam F}
    {first : ∀ p, ProbComp (B p)} {second : ∀ a, B (p a) → ProbComp γ}
    (hp : ComputableInPolyTime p encA (encHandshakeParam F))
    (hfirst : IsPPTOn (encHandshakeParam F) encBits (fun q => encB q <$> first q))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := fun a => B (p a)))
        (encSigma encA (fun a => encB (p a))) encA →
      ComputableInPolyTime (fun x : Σ a, B (p a) => encB (p x.1) x.2)
        (encSigma encA (fun a => encB (p a))) encBits →
      IsPPTOn (encSigma encA (fun a => encB (p a))) encC (fun x => second x.1 x.2)) :
    IsPPTOn encA encC (fun a => first (p a) >>= second a) :=
  IsPPTOn.dbind (hfirst.preprocess hp) hsecond

private theorem IsOraclePPTOn.dsample {Op α γ : Type} [DecidableEq Op] [Finite Op] {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, ProbComp (β a)} {second : ∀ a, β a → FunctionOracleComp Op γ}
    (hfirst : IsPPTOn encA encBits (fun a => encB a <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsOraclePPTOn (encSigma encA encB) encC (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => ProbOracleComp.sample (first a) >>= second a) :=
  IsOraclePPTOn.dbind
    (by simpa only [ProbOracleComp.sample_map] using hfirst.isOraclePPTOn (Operation := Op))
    hsecond

private theorem IsOraclePPTOn.dsample_param {F : PrimeOrderGroupFamily} {Op α γ : Type}
    [DecidableEq Op] [Finite Op] {B : HandshakeParam F → Type} {encA : α ↪ List Bool}
    {encB : ∀ p, B p ↪ List Bool} {encC : γ ↪ List Bool} {p : α → HandshakeParam F}
    {first : ∀ p, ProbComp (B p)} {second : ∀ a, B (p a) → FunctionOracleComp Op γ}
    (hp : ComputableInPolyTime p encA (encHandshakeParam F))
    (hfirst : IsPPTOn (encHandshakeParam F) encBits (fun q => encB q <$> first q))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := fun a => B (p a)))
        (encSigma encA (fun a => encB (p a))) encA →
      ComputableInPolyTime (fun x : Σ a, B (p a) => encB (p x.1) x.2)
        (encSigma encA (fun a => encB (p a))) encBits →
      IsOraclePPTOn (encSigma encA (fun a => encB (p a))) encC (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => ProbOracleComp.sample (first (p a)) >>= second a) :=
  IsOraclePPTOn.dsample (hfirst.preprocess hp) hsecond

private theorem IsPPTOn.dbind_option_false {α : Type} {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool}
    {first : ∀ a, ProbComp (Option (β a))} {second : ∀ a, β a → Experiment}
    (hfirst : IsPPTOn encA encBits (fun a => encOption (encB a) <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsPPTOn (encSigma encA encB) encBool (fun x => second x.1 x.2)) :
    IsPPTOn encA encBool (fun a => do
      match ← first a with
      | none => return false
      | some b => second a b) := by
  refine IsPPTOn.dbind hfirst fun _ _ => ?_
  have hmatch : IsPPTOn (encOption (encSigma encA encB)) encBool (fun o =>
      match o with
      | none => pure false
      | some z => second z.1 z.2) := by
    have hsome := hsecond sfst computable_sigmaSnd
    realize_ppt
  exact (hmatch.preprocess computable_sigmaOptionToOptionSigma).congr fun ⟨_, o⟩ => by
    cases o <;> rfl

private theorem IsOraclePPTOn.dsample_option_false {Op α : Type} [DecidableEq Op] [Finite Op]
    {β : α → Type} {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool}
    {first : ∀ a, ProbComp (Option (β a))} {second : ∀ a, β a → FunctionOracleComp Op Bool}
    (hfirst : IsPPTOn encA encBits (fun a => encOption (encB a) <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsOraclePPTOn (encSigma encA encB) encBool (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encBool (fun a => do
      match ← ProbOracleComp.sample (first a) with
      | none => return false
      | some b => second a b) := by
  refine IsOraclePPTOn.dsample hfirst fun _ _ => ?_
  have hmatch : IsOraclePPTOn (encOption (encSigma encA encB)) encBool (fun o =>
      match o with
      | none => pure false
      | some z => second z.1 z.2) := by
    have hsome := hsecond sfst computable_sigmaSnd
    realize_ppt
  exact (hmatch.preprocess computable_sigmaOptionToOptionSigma).congr fun ⟨_, o⟩ _ _ _ => by
    cases o <;> rfl

private theorem ComputableInPolyTime.of_paramInput {F : PrimeOrderGroupFamily}
    {V : HandshakeParam F → Type} {γ : Type}
    {encV : ∀ p, V p ↪ List Bool} {encC : γ ↪ List Bool}
    {f : ParamInput F V → γ}
    (h : ComputableInPolyTime (ParamInput.param (F := F) (V := V))
        (encParamInput F V encV) (encHandshakeParam F) →
      ComputableInPolyTime (fun x : ParamInput F V => encV x.param x.val)
        (encParamInput F V encV) encBits →
      ComputableInPolyTime f (encParamInput F V encV) encC) :
    ComputableInPolyTime f (encParamInput F V encV) encC :=
  h sparam computable_paramInput_val

private theorem computable_byteList_bits {α : Type} {enc : α ↪ List Bool} {f : α → List Byte}
    (hf : ComputableInPolyTime f enc encByteList) :
    ComputableInPolyTime (fun a => encByteList (f a)) enc encBits :=
  hf.of_enc_eq fun _ => rfl

private theorem map_ite_prob {α β : Type} (f : α → β) (p : Prop) [Decidable p]
    (x y : ProbComp α) : (f <$> if p then x else y) = if p then f <$> x else f <$> y := by
  split_ifs <;> rfl

private theorem ite_eval_pure_eq {α : Type} (p : Prop) (d₁ d₂ : Decidable p) (a b : α) :
    @ite (PMF α) p d₁ (PMF.pure a) (PMF.pure b) =
      ProbComp.eval (@ite (ProbComp α) p d₂ (pure a) (pure b)) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, ProbComp.eval_pure]

private theorem computable_ddhInput_param (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.DDHInput => HandshakeParam.mk x.secParam x.groupParameters)
      F.encDDHInput (encHandshakeParam F) :=
  encHandshakeParam_mk_polyTime F
    (F.encDDHInput_secParam_polyTime ComputableInPolyTime.id')
    (F.encDDHInput_groupParameters_polyTime ComputableInPolyTime.id')

private theorem isOraclePPTOn_queryWord_family {F : PrimeOrderGroupFamily}
    {Op : Type} [DecidableEq Op] [Finite Op] {opEncoding : Op ↪ List Bool}
    {Q Out : HandshakeParam F → Type}
    {encQ : ∀ p, Q p ↪ List Bool} {encOut : ∀ p, Out p ↪ List Bool}
    (c : ∀ p, OracleCodec Op (Q p) fun _ => Out p)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (decOut : ∀ p, List Bool → Out p)
    (hDecOut : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => encOut x.1 (decOut x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encParamInput F Q encQ) encBits (fun x =>
      encOut x.param <$>
        (c x.param).queryWord (fun _ => maxReply x.param) (fun _ => decOut x.param) x.val) := by
  have hq : IsOraclePPTOn (encParamInput F Q encQ) encBits (fun x =>
      List.take (maxReply x.param) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool)
          ((c x.param).encodeQuery x.val)) :=
    IsOraclePPTOn.query_take_with hEncQ.fst' hEncQ.snd' (hMaxReply.comp sparam)
  have hmap := hq.map_with (f := fun x w => encOut x.param (decOut x.param w)) (by
    have hpair : ComputableInPolyTime (fun z : ParamInput F Q × List Bool => (z.1.param, z.2))
        (encProd (encParamInput F Q encQ) encBits)
        (encProd (encHandshakeParam F) encBits) := by
      realize_ppt
    exact hDecOut.comp hpair)
  simpa only [OracleCodec.queryWord, Functor.map_map] using hmap

private theorem computable_groupSmul {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc}
    {k : ∀ a, ZMod (F.order (d a))} {x : ∀ a, F.Carrier (d a)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hk : ComputableInPolyTime (fun a => encGroupScalar F (d a) (k a)) enc encBits)
    (hx : ComputableInPolyTime (fun a => encGroupElem F (d a) (x a)) enc encBits) :
    ComputableInPolyTime (fun a => encGroupElem F (d a) (k a • x a)) enc encBits := by
  have hkNat : ComputableInPolyTime (fun a => (k a).val) enc encNat :=
    hk.of_enc_eq fun _ => rfl
  refine (F.computableInPolyTime_encode_natCast_smul hd hkNat hx).of_enc_eq fun a => ?_
  simp only [encGroupElem, Function.Embedding.coeFn_mk, ZMod.natCast_zmod_val]

private theorem computable_groupGenSmul {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc}
    {k : ∀ a, ZMod (F.order (d a))}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hk : ComputableInPolyTime (fun a => encGroupScalar F (d a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => encGroupElem F (d a) (k a • F.generator (d a))) enc encBits :=
  computable_groupSmul hd hk (F.computableInPolyTime_encode_generator hd)

private theorem computable_encParamInput_mk {F : PrimeOrderGroupFamily} {α : Type}
    {V : HandshakeParam F → Type} {enc : α ↪ List Bool} {encV : ∀ p, V p ↪ List Bool}
    {p : α → HandshakeParam F} {v : ∀ a, V (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hv : ComputableInPolyTime (fun a => encV (p a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => ParamInput.mk (V := V) (p a) (v a)) enc
      (encParamInput F V encV) := by
  fun_prop

end DependentCombinators

/-! ### 3. Uniform `(1^n, d)`-indexed TLS 1.3 PPT reduction certificates -/

/-- Uniform `(1^n, d)`-indexed encoding and primitive-PPT context for a family of `TLS13Scheme`
instances over a `PrimeOrderGroupFamily`. Exponents are drawn via `familySampleExp`, and byte lists
use `Turing.MultiTapeTM.encByteList`. -/
structure TLS13EncCtx (F : PrimeOrderGroupFamily)
    {R Aux K D PK SK Sig : HandshakeParam F → Type}
    [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (St₁ St₂ : HandshakeParam F → Type) where
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  hGen : ∀ p, (S p).g = F.generator p.groupParameters
  /-- Encoding of handshake nonces at `p`. -/
  encR : ∀ p, R p ↪ List Bool
  /-- Encoding of `EncryptedExtensions`/`Certificate` payloads at `p`. -/
  encAux : ∀ p, Aux p ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags at `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Encoding of transcript digests at `p`. -/
  encD : ∀ p, D p ↪ List Bool
  /-- Encoding of server verification keys at `p`. -/
  encPK : ∀ p, PK p ↪ List Bool
  /-- Encoding of server signing keys at `p`. -/
  encSK : ∀ p, SK p ↪ List Bool
  /-- Encoding of signatures at `p`. -/
  encSig : ∀ p, Sig p ↪ List Bool
  /-- Encoding of adversary phase-1 state at `p`. -/
  encSt₁ : ∀ p, St₁ p ↪ List Bool
  /-- Encoding of adversary phase-2 state at `p`. -/
  encSt₂ : ∀ p, St₂ p ↪ List Bool
  /-- Uniform strict-PPT nonce sampler on `(1^n, d)`. -/
  hUnifR : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encR p <$> ProbComp.uniform (R p))
  /-- Uniform strict-PPT key sampler on `(1^n, d)`. -/
  hUnifK : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform poly-time `earlySecret` constant on `(1^n, d)`. -/
  hEarlySecret : ComputableInPolyTime (fun p => encK p (S p).earlySecret)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `emptyHash` constant on `(1^n, d)`. -/
  hEmptyHash : ComputableInPolyTime (fun p => encD p (S p).emptyHash)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `serverEE` constant on `(1^n, d)`. -/
  hServerEE : ComputableInPolyTime (fun p => encAux p (S p).serverEE)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `serverCert` constant on `(1^n, d)`. -/
  hServerCert : ComputableInPolyTime (fun p => encAux p (S p).serverCert)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `extractDH derivedEarly` on `(1^n, d, z)`. -/
  hExtractDH : ComputableInPolyTime
    (fun x : ParamInput F (fun p => F.Carrier p.groupParameters) =>
      encK x.param ((S x.param).extractDH (S x.param).derivedEarly x.val))
    (encParamInput F _ (fun p => encGroupElem F p.groupParameters)) encBits
  /-- Uniform poly-time `extractZero` on `(1^n, d, k)`. -/
  hExtractZero : ComputableInPolyTime
    (fun x : ParamInput F K => encK x.param ((S x.param).extractZero x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time RFC 8446 §4.4.4 `deriveFinishedKey` on `(1^n, d, k)`. -/
  hDeriveFinishedKey : ComputableInPolyTime
    (fun x : ParamInput F K => encK x.param ((S x.param).deriveFinishedKey x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time `expand` on `(1^n, d, (k, lbl, dig))`. -/
  hExpand : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × TLS13Label × D p) =>
      let (k, lbl, dig) := x.val
      encK x.param ((S x.param).expand k lbl dig))
    (encParamInput F _ (fun p => encProd (encK p) (encProd encTLS13Label (encD p)))) encBits
  /-- Uniform poly-time `hsHash` on `(1^n, d, (ch, sh))`. -/
  hHsHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13ClientHello (F.Carrier p.groupParameters) (R p) ×
        TLS13ServerHello (F.Carrier p.groupParameters) (R p)) =>
      let (ch, sh) := x.val
      encD x.param ((S x.param).hsHash ch sh))
    (encParamInput F _ (fun p =>
      encProd (encTLS13ClientHello (encGroupElem F p.groupParameters) (encR p))
        (encTLS13ServerHello (encGroupElem F p.groupParameters) (encR p)))) encBits
  /-- Uniform poly-time `cvSignMsg` on `(1^n, d, tCV)`. -/
  hCVSignMsg : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p)) =>
      (S x.param).cvSignMsg x.val)
    (encParamInput F _ (fun p =>
      encTLS13CVTranscript (encGroupElem F p.groupParameters) (encR p) (encAux p))) encByteList
  /-- Uniform poly-time `finHash` on `(1^n, d, tFin)`. -/
  hFinHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)) =>
      encD x.param ((S x.param).finHash x.val))
    (encParamInput F _ (fun p =>
      encTLS13FinTranscript (encGroupElem F p.groupParameters) (encR p) (encAux p) (encSig p)))
    encBits
  /-- Uniform poly-time `apHash` on `(1^n, d, tFull)`. -/
  hApHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p)) =>
      encD x.param ((S x.param).apHash x.val))
    (encParamInput F _ (fun p =>
      encTLS13FullTranscript (encGroupElem F p.groupParameters) (encR p) (encAux p)
        (encSig p) (encK p))) encBits
  /-- Uniform poly-time `encodeCVTranscript` on `(1^n, d, tCV)`. -/
  hEncodeCV : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p)) =>
      (S x.param).wire.encodeCVTranscript x.val)
    (encParamInput F _ (fun p =>
      encTLS13CVTranscript (encGroupElem F p.groupParameters) (encR p) (encAux p))) encByteList
  /-- Uniform poly-time `encodeFinTranscript` on `(1^n, d, tFin)`. -/
  hEncodeFin : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)) =>
      (S x.param).wire.encodeFinTranscript x.val)
    (encParamInput F _ (fun p =>
      encTLS13FinTranscript (encGroupElem F p.groupParameters) (encR p) (encAux p) (encSig p)))
    encByteList
  /-- Uniform poly-time `Finished` MAC on `(1^n, d, (k, dig))`. -/
  hMac : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p) =>
      let (k, dig) := x.val
      encK x.param ((S x.param).mac k dig))
    (encParamInput F _ (fun p => encProd (encK p) (encD p))) encBits
  /-- Uniform strict-PPT signature key generation on `(1^n, d)`. -/
  hSigKeyGen : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encProd (encPK p) (encSK p) <$> (S p).sigKeyGen)
  /-- Uniform strict-PPT signing algorithm on `(1^n, d, (sk, m))`. -/
  hSigSign : IsPPTOn
    (encParamInput F (fun p => SK p × List Byte) (fun p => encProd (encSK p) encByteList)) encBits
    (fun x => let (sk, m) := x.val; encSig x.param <$> (S x.param).sigSign sk m)
  /-- Uniform poly-time signature verification on `(1^n, d, (pk, m, σ))`. -/
  hSigVerify : ComputableInPolyTime
    (fun x : ParamInput F (fun p => PK p × List Byte × Sig p) =>
      let (pk, m, σ) := x.val
      (S x.param).sigVerify pk m σ)
    (encParamInput F _ (fun p => encProd (encPK p) (encProd encByteList (encSig p)))) encBool

section TLS13AuxStructs

variable {G R K PK SK : Type} {q : ℕ}

private structure TLS13StageArgs (G R K PK SK : Type) where
  pk : PK
  sk : SK
  rC : R
  rS : R
  shareC : G
  shareS : G
  fk : K
  dHS : K

private enc_structure encTLS13StageArgs
    (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encK : K ↪ List Bool) (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    TLS13StageArgs G R K PK SK where
  pk : encPK, sk : encSK, rC : encR, rS : encR,
  shareC : encG, shareS : encG, fk : encK, dHS : encK

private structure TLS13BaseDraws (q : ℕ) (R PK SK : Type) where
  pk : PK
  sk : SK
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R

private enc_structure encTLS13BaseDraws
    (encExp : ZMod q ↪ List Bool) (encR : R ↪ List Bool)
    (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    TLS13BaseDraws q R PK SK where
  pk : encPK, sk : encSK, x : encExp, y : encExp, rC : encR, rS : encR

end TLS13AuxStructs

section TLS13Certs

variable {F : PrimeOrderGroupFamily}
  {R Aux K D PK SK Sig St₁ St₂ : HandshakeParam F → Type}
  [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  {S : ∀ p : HandshakeParam F,
    TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p)}
  (ctx : TLS13EncCtx F S St₁ St₂)

/-- Group-element encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encG (_ : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encGroupElem F p.groupParameters
/-- Scalar encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encExp (_ : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encGroupScalar F p.groupParameters
/-- `ClientHello` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encCH (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13ClientHello (ctx.encG p) (ctx.encR p)
/-- `ServerHello` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encSH (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13ServerHello (ctx.encG p) (ctx.encR p)
/-- `ServerFlight` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encFl (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13ServerFlight (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p) (ctx.encK p)
/-- `TLS13MatchedInput` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encMI (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13MatchedInput (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p) (ctx.encK p)
    (ctx.encSK p) (ctx.encSt₂ p)
/-- `TLS13BindMACState` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encMS (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13BindMACState (ctx.encG p) (ctx.encR p) (ctx.encSig p) (ctx.encSt₁ p)
/-- Parameter-indexed MITM phase-1 input `(1^n, d, (pk, ch))`. -/
abbrev TLS13EncCtx.encPhase1In (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun p => PK p × TLS13ClientHello (F.Carrier p.groupParameters) (R p))
    (fun p => encProd (ctx.encPK p) (ctx.encCH p))
/-- MITM phase-1 output `(ch', st₁)` encoding at `p`. -/
abbrev TLS13EncCtx.encPhase1Out (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encProd (ctx.encCH p) (ctx.encSt₁ p)
/-- Parameter-indexed MITM phase-2 input `(1^n, d, (st₁, fl))`. -/
abbrev TLS13EncCtx.encPhase2In (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F
    (fun p => St₁ p × TLS13ServerFlight (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p))
    (fun p => encProd (ctx.encSt₁ p) (ctx.encFl p))
/-- MITM phase-2 output `(fl', st₂)` encoding at `p`. -/
abbrev TLS13EncCtx.encPhase2Out (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encProd (ctx.encFl p) (ctx.encSt₂ p)
/-- Parameter-indexed forward-secrecy phase-3 input `(1^n, d, (st₂, sk, out))`: frames `(1^n, d)`,
then `st₂`, then `sk`, followed by `encOption (encProd (ctx.encK p) (ctx.encK p))`. -/
abbrev TLS13EncCtx.encFSPhase3In (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun p => St₂ p × SK p × Option (K p × K p))
    (fun p => encProd (ctx.encSt₂ p)
      (encProd (ctx.encSK p) (encOption (encProd (ctx.encK p) (ctx.encK p)))))
/-- Parameter-indexed `TLS13MatchedInput` input `(1^n, d, inp)`. -/
abbrev TLS13EncCtx.encMatchedIn (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F
    (fun p => TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p))
    ctx.encMI
/-- Parameter-indexed key input `(1^n, d, k)`. -/
abbrev TLS13EncCtx.encKeyIn (ctx : TLS13EncCtx F S St₁ St₂) := encParamInput F K ctx.encK
/-- Parameter-indexed verification-key input `(1^n, d, pk)`. -/
abbrev TLS13EncCtx.encPKIn (ctx : TLS13EncCtx F S St₁ St₂) := encParamInput F PK ctx.encPK
/-- Parameter-indexed MAC-guess input `(1^n, d, (st, tag))`. -/
abbrev TLS13EncCtx.encMACGuessIn (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F
    (fun p => TLS13Scheme.TLS13BindMACState (F.Carrier p.groupParameters) (R p) (Sig p) (St₁ p) ×
      K p)
    (fun p => encProd (ctx.encMS p) (ctx.encK p))
/-- Parameter-indexed `expand` PRF oracle query `(1^n, d, (lbl, dig))`. -/
abbrev TLS13EncCtx.encExpandQueryIn (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun p => TLS13Label × D p) (fun p => encProd encTLS13Label (ctx.encD p))
/-- Parameter-indexed signing oracle query `(1^n, d, msg)`. -/
abbrev TLS13EncCtx.encSigQueryIn (_ : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun _ => List Byte) (fun _ => encByteList)

/-! #### Private TLS 1.3 dependent helpers -/

private abbrev encStage (p : HandshakeParam F) :=
  encTLS13StageArgs (ctx.encG p) (ctx.encR p) (ctx.encK p) (ctx.encPK p) (ctx.encSK p)

private abbrev encDraws (p : HandshakeParam F) :=
  encTLS13BaseDraws (ctx.encExp p) (ctx.encR p) (ctx.encPK p) (ctx.encSK p)

private noncomputable def tls13NonceDraws
    (F : PrimeOrderGroupFamily) (R : HandshakeParam F → Type) [∀ p, Fintype (R p)]
    [∀ p, Nonempty (R p)] (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      R p × R p) := do
  let x ← familySampleExp F p.secParam p.groupParameters
  let y ← familySampleExp F p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return (x, y, rC, rS)

private noncomputable def tls13BaseDraws
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (p : HandshakeParam F) :
    ProbComp (TLS13BaseDraws (F.order p.groupParameters) (R p) (PK p) (SK p)) := do
  let (pk, sk) ← (S p).sigKeyGen
  let x ← familySampleExp F p.secParam p.groupParameters
  let y ← familySampleExp F p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return ⟨pk, sk, x, y, rC, rS⟩

private theorem computable_tls13GenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encExp (p a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (k a • (S (p a)).g)) enc encBits :=
  (computable_groupGenSmul (computable_param_desc.comp hp) hk).of_enc_eq fun a => by
    rw [ctx.hGen]; rfl

private theorem isPPTOn_tls13NonceDraws :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encExp p) (encProd (ctx.encExp p) (encProd (ctx.encR p) (ctx.encR p))) <$>
        tls13NonceDraws F R p) := by
  unfold tls13NonceDraws
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_familySampleExp F) fun s1 hx => ?_
  refine IsPPTOn.dbind_param s1 (isPPTOn_familySampleExp F) fun s2 hy => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) ctx.hUnifR fun s3 hrC => ?_
  refine IsPPTOn.dbind_param (s1.comp (s2.comp s3)) ctx.hUnifR fun s4 hrS => ?_
  exact (computable_encProd_mk (hx.comp (s2.comp (s3.comp s4)))
    (computable_encProd_mk (hy.comp (s3.comp s4))
      (computable_encProd_mk (hrC.comp s4) hrS))).isPPTOn

private theorem isPPTOn_tls13BaseDraws :
    IsPPTOn (encHandshakeParam F) encBits (fun p => encDraws ctx p <$> tls13BaseDraws S p) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (pk, sk) ← (S p).sigKeyGen
      let (x, y, rC, rS) ← tls13NonceDraws F R p
      return encDraws ctx p ⟨pk, sk, x, y, rC, rS⟩) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hSigKeyGen fun s1 hkeys => ?_
    refine IsPPTOn.dbind_param s1 (isPPTOn_tls13NonceDraws ctx) fun s2 hnr => ?_
    have hkeys' := hkeys.comp s2
    exact ((computable_encProd_mk (computable_encProd_fst hkeys')
      (computable_encProd_mk (computable_encProd_snd hkeys') hnr)).of_enc_eq fun _ => rfl).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [tls13BaseDraws, tls13NonceDraws, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]

private theorem computable_tls13CV {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ch : ∀ a, TLS13ClientHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    {ee cert : ∀ a, Aux (p a)}
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hee : ComputableInPolyTime (fun a => ctx.encAux (p a) (ee a)) enc encBits)
    (hcert : ComputableInPolyTime (fun a => ctx.encAux (p a) (cert a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) ⟨ch a, sh a, ee a, cert a⟩) enc encBits :=
  (computable_encProd_mk hch (computable_encProd_mk hsh
    (computable_encProd_mk hee hcert))).of_enc_eq fun _ => rfl

private theorem computable_tls13Fin {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {cv : ∀ a, TLS13CVTranscript (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {sig : ∀ a, Sig (p a)}
    (hcv : ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (cv a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) ⟨cv a, sig a⟩) enc encBits :=
  (computable_encProd_mk hcv hsig).of_enc_eq fun _ => rfl

private theorem computable_tls13Full {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {fin : ∀ a, TLS13FinTranscript (F.Carrier (p a).groupParameters)
      (R (p a)) (Aux (p a)) (Sig (p a))}
    {tag : ∀ a, K (p a)}
    (hfin : ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (fin a)) enc encBits)
    (htag : ComputableInPolyTime (fun a => ctx.encK (p a) (tag a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) ⟨fin a, tag a⟩) enc encBits :=
  (computable_encProd_mk hfin htag).of_enc_eq fun _ => rfl

private theorem computable_tls13CVSignMsg_bits {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {tCV : ∀ a, TLS13CVTranscript (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (htCV : ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (tCV a)) enc encBits) :
    ComputableInPolyTime (fun a => encByteList ((S (p a)).cvSignMsg (tCV a))) enc encBits :=
  computable_byteList_bits (ctx.hCVSignMsg.comp (computable_encParamInput_mk hp htCV))

private theorem computable_tls13ServerCV {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ch : ∀ a, TLS13ClientHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) ⟨ch a, sh a, (S (p a)).serverEE, (S (p a)).serverCert⟩) enc encBits :=
  computable_tls13CV ctx hch hsh (ctx.hServerEE.comp hp) (ctx.hServerCert.comp hp)

private theorem computable_tls13ServerFlight {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sig : ∀ a, Sig (p a)} {fin : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits)
    (hfin : ComputableInPolyTime (fun a => ctx.encK (p a) (fin a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encFl (p a)
      ⟨sh a, (S (p a)).serverEE, (S (p a)).serverCert, sig a, fin a⟩) enc encBits :=
  (computable_encProd_mk hsh (computable_encProd_mk (ctx.hServerEE.comp hp)
    (computable_encProd_mk (ctx.hServerCert.comp hp)
      (computable_encProd_mk hsig hfin)))).of_enc_eq fun _ => rfl

private theorem computable_tls13ServerFinTag {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ch' : ∀ a, TLS13ClientHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    {y : ∀ a, ZMod (F.order (p a).groupParameters)}
    {tCV : ∀ a, TLS13CVTranscript (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {sig : ∀ a, Sig (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hch' : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch' a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => ctx.encExp (p a) (y a)) enc encBits)
    (htCV : ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (tCV a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).mac ((S (p a)).deriveFinishedKey ((S (p a)).expand
        ((S (p a)).extractDH (S (p a)).derivedEarly (y a • (ch' a).ephemeralShare))
        .sHsTraffic ((S (p a)).hsHash (ch' a) (sh a))))
        ((S (p a)).finHash ⟨tCV a, sig a⟩))) enc encBits := by
  have hshC' : ComputableInPolyTime (fun a => ctx.encG (p a) (ch' a).ephemeralShare) enc encBits :=
    computable_encProd_snd (hch'.of_enc_eq fun _ => rfl)
  have hhs := ctx.hExtractDH.comp (computable_encParamInput_mk hp
    (computable_groupSmul (computable_param_desc.comp hp) hy hshC'))
  have hsHTS := ctx.hExpand.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hhs (computable_encProd_mk
      (ComputableInPolyTime.const (encTLS13Label .sHsTraffic))
      (ctx.hHsHash.comp (computable_encParamInput_mk hp (computable_encProd_mk hch' hsh))))))
  have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS)
  have htFin := computable_tls13Fin ctx htCV hsig
  exact ctx.hMac.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hfk (ctx.hFinHash.comp (computable_encParamInput_mk hp htFin))))

private theorem computable_tls13HsKeyPair {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {hs : ∀ a, K (p a)} {rC rS : ∀ a, R (p a)}
    {X Y : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hhs : ComputableInPolyTime (fun a => ctx.encK (p a) (hs a)) enc encBits)
    (hrC : ComputableInPolyTime (fun a => ctx.encR (p a) (rC a)) enc encBits)
    (hX : ComputableInPolyTime (fun a => ctx.encG (p a) (X a)) enc encBits)
    (hrS : ComputableInPolyTime (fun a => ctx.encR (p a) (rS a)) enc encBits)
    (hY : ComputableInPolyTime (fun a => ctx.encG (p a) (Y a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).deriveFinishedKey ((S (p a)).expand (hs a) .sHsTraffic
        ((S (p a)).hsHash ⟨rC a, X a⟩ ⟨rS a, Y a⟩)))) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).expand (hs a) .derived (S (p a)).emptyHash)) enc encBits := by
  have hch : ComputableInPolyTime (fun a => ctx.encCH (p a) ⟨rC a, X a⟩) enc encBits :=
    (computable_encProd_mk hrC hX).of_enc_eq fun _ => rfl
  have hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) ⟨rS a, Y a⟩) enc encBits :=
    (computable_encProd_mk hrS hY).of_enc_eq fun _ => rfl
  have hth := ctx.hHsHash.comp (computable_encParamInput_mk hp (computable_encProd_mk hch hsh))
  have hsHTS := ctx.hExpand.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hhs (computable_encProd_mk
      (ComputableInPolyTime.const (encTLS13Label .sHsTraffic)) hth)))
  have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS)
  have hdHS := ctx.hExpand.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hhs (computable_encProd_mk
      (ComputableInPolyTime.const (encTLS13Label .derived)) (ctx.hEmptyHash.comp hp))))
  exact ⟨hfk, hdHS⟩

private theorem computable_tls13Matched_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {inp : ∀ a, TLS13Scheme.TLS13MatchedInput (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a)) (SK (p a)) (St₂ (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSt₂ (p a) (inp a).state) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSK (p a) (inp a).sk) enc encBits ∧
    ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) (inp a).serverTranscript) enc encBits ∧
    ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) (inp a).clientTranscript) enc encBits ∧
    ComputableInPolyTime (fun a => (inp a).sigValid) enc encBool ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (inp a).finishedKey) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (inp a).derivedHandshake) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encSt₂ (p a)) (encProd (ctx.encSK (p a))
      (encProd (encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a)) (ctx.encAux (p a))
          (ctx.encSig (p a)) (ctx.encK (p a)))
        (encProd (encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a)) (ctx.encAux (p a))
            (ctx.encSig (p a)) (ctx.encK (p a)))
          (encProd encBool (encProd (ctx.encK (p a)) (ctx.encK (p a)))))))
      ((inp a).state, (inp a).sk, (inp a).serverTranscript, (inp a).clientTranscript,
        (inp a).sigValid, (inp a).finishedKey, (inp a).derivedHandshake)) fun _ => rfl
  have r1 := computable_encProd_snd h1
  have r2 := computable_encProd_snd r1
  have r3 := computable_encProd_snd r2
  have r4 := computable_encProd_snd r3
  have r5 := computable_encProd_snd r4
  exact ⟨computable_encProd_fst h1, computable_encProd_fst r1, computable_encProd_fst r2,
    computable_encProd_fst r3, (computable_encProd_fst r4).of_enc_eq fun _ => rfl,
    computable_encProd_fst r5, computable_encProd_snd r5⟩

private theorem computable_tls13Full_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {t : ∀ a, TLS13FullTranscript (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (t a).fin) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (t a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd
      (encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
        (ctx.encAux (p a)) (ctx.encSig (p a)))
      (ctx.encK (p a)) ((t a).fin, (t a).finished)) fun _ => rfl
  exact ⟨computable_encProd_fst h1, computable_encProd_snd h1⟩

private theorem computable_tls13Flight_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {fl : ∀ a, TLS13ServerFlight (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encFl (p a) (fl a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSH (p a) (fl a).sh) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encAux (p a) (fl a).ee) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encAux (p a) (fl a).cert) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSig (p a) (fl a).certVerify) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (fl a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encSH (p a)) (encProd (ctx.encAux (p a))
      (encProd (ctx.encAux (p a)) (encProd (ctx.encSig (p a)) (ctx.encK (p a)))))
      ((fl a).sh, (fl a).ee, (fl a).cert, (fl a).certVerify, (fl a).finished)) fun _ => rfl
  have r1 := computable_encProd_snd h1
  have r2 := computable_encProd_snd r1
  have r3 := computable_encProd_snd r2
  exact ⟨computable_encProd_fst h1, computable_encProd_fst r1, computable_encProd_fst r2,
    computable_encProd_fst r3, computable_encProd_snd r3⟩

private theorem computable_tls13MatchedCheck {α : Type} {enc : α ↪ List Bool}
    [∀ p, DecidableEq (K p)] {p : α → HandshakeParam F}
    {inp : ∀ a, TLS13Scheme.TLS13MatchedInput (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a)) (SK (p a)) (St₂ (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (h : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    ComputableInPolyTime (fun a => (inp a).sigValid &&
      decide ((inp a).clientTranscript.finished =
        (S (p a)).mac (inp a).finishedKey ((S (p a)).finHash (inp a).clientTranscript.fin)))
      enc encBool := by
  obtain ⟨_, _, _, hct, hsig, hfk, _⟩ := computable_tls13Matched_fields ctx h
  obtain ⟨hfin, htag⟩ := computable_tls13Full_fields ctx hct
  have hfh : ComputableInPolyTime
      (fun a => ctx.encD (p a) ((S (p a)).finHash (inp a).clientTranscript.fin))
      enc encBits := ctx.hFinHash.comp (computable_encParamInput_mk hp hfin)
  have hmac : ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).mac (inp a).finishedKey ((S (p a)).finHash (inp a).clientTranscript.fin)))
      enc encBits := ctx.hMac.comp (computable_encParamInput_mk hp (computable_encProd_mk hfk hfh))
  have hdec := computable_decide_eq_of_enc htag hmac
  realize_ppt

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13FSCont`**. -/
theorem isPPTOn_tls13FSCont [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).tls13FSCont (A x.param) x.val) := by
  have hp : ComputableInPolyTime ParamInput.param ctx.encMatchedIn (encHandshakeParam F) := by
    fun_prop
  have hmi : ComputableInPolyTime (fun x => ctx.encMI x.param x.val) ctx.encMatchedIn encBits :=
    computable_paramInput_val
  obtain ⟨hst, hsk, _, hct, _, _, hdhs⟩ := computable_tls13Matched_fields ctx hmi
  have hcond := computable_tls13MatchedCheck ctx hp hmi
  have hms : ComputableInPolyTime
      (fun x => ctx.encK x.param ((S x.param).extractZero x.val.derivedHandshake))
      ctx.encMatchedIn encBits := ctx.hExtractZero.comp (computable_encParamInput_mk hp hdhs)
  have hth : ComputableInPolyTime
      (fun x => ctx.encD x.param ((S x.param).apHash x.val.clientTranscript))
      ctx.encMatchedIn encBits := ctx.hApHash.comp (computable_encParamInput_mk hp hct)
  have hkc : ComputableInPolyTime (fun x => ctx.encK x.param
      ((S x.param).expand ((S x.param).extractZero x.val.derivedHandshake) .cApTraffic
        ((S x.param).apHash x.val.clientTranscript))) ctx.encMatchedIn encBits :=
    ctx.hExpand.comp (computable_encParamInput_mk hp
      (computable_encProd_mk hms (computable_encProd_mk
        (ComputableInPolyTime.const (encTLS13Label .cApTraffic)) hth)))
  have hks : ComputableInPolyTime (fun x => ctx.encK x.param
      ((S x.param).expand ((S x.param).extractZero x.val.derivedHandshake) .sApTraffic
        ((S x.param).apHash x.val.clientTranscript))) ctx.encMatchedIn encBits :=
    ctx.hExpand.comp (computable_encParamInput_mk hp
      (computable_encProd_mk hms (computable_encProd_mk
        (ComputableInPolyTime.const (encTLS13Label .sApTraffic)) hth)))
  have hYes := hP3.preprocess (computable_encParamInput_mk hp
    (computable_encProd_mk hst (computable_encProd_mk hsk
      (computable_encOption_some (computable_encProd_mk hkc hks)))))
  have hNo := hP3.preprocess (computable_encParamInput_mk hp
    (computable_encProd_mk hst (computable_encProd_mk hsk computable_encOption_none)))
  unfold TLS13Scheme.tls13FSCont
  exact IsPPTOn.cond hcond hYes hNo

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13FSIdealCont`**. -/
theorem isPPTOn_tls13FSIdealCont [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).tls13FSIdealCont (A x.param) x.val) := by
  have hp := sparam (F := F) (encV := ctx.encMI)
  have hmi : ComputableInPolyTime (fun x => ctx.encMI x.param x.val) ctx.encMatchedIn encBits :=
    computable_paramInput_val
  obtain ⟨hst, hsk, _, _, _, _, _⟩ := computable_tls13Matched_fields ctx hmi
  have hcond := computable_tls13MatchedCheck ctx hp hmi
  have hYes : IsPPTOn ctx.encMatchedIn encBool (fun x => do
      let kc ← $ᵗ K x.param
      let ks ← $ᵗ K x.param
      (A x.param).phase3 x.val.state x.val.sk (some (kc, ks))) := by
    refine IsPPTOn.dbind_param hp ctx.hUnifK fun s1 hkc => ?_
    refine IsPPTOn.dbind_param (hp.comp s1) ctx.hUnifK fun s2 hks => ?_
    exact hP3.preprocess (computable_encParamInput_mk (hp.comp (s1.comp s2))
      (computable_encProd_mk (hst.comp (s1.comp s2)) (computable_encProd_mk (hsk.comp (s1.comp s2))
        (computable_encOption_some (computable_encProd_mk (hkc.comp s2) hks)))))
  have hNo := hP3.preprocess (computable_encParamInput_mk hp
    (computable_encProd_mk hst (computable_encProd_mk hsk computable_encOption_none)))
  unfold TLS13Scheme.tls13FSIdealCont
  exact IsPPTOn.cond hcond hYes hNo

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindCont`**. -/
theorem isPPTOn_tls13BindCont [∀ p, DecidableEq (K p)] [∀ p, DecidableEq (D p)] :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).tls13BindCont x.val) := by
  have hp : ComputableInPolyTime ParamInput.param ctx.encMatchedIn (encHandshakeParam F) := by
    fun_prop
  have hmi : ComputableInPolyTime (fun x => ctx.encMI x.param x.val) ctx.encMatchedIn encBits :=
    computable_paramInput_val
  obtain ⟨_, _, hst, hct, hsig, hfk, _⟩ := computable_tls13Matched_fields ctx hmi
  obtain ⟨hsfin, _⟩ := computable_tls13Full_fields ctx hst
  obtain ⟨hcfin, hctag⟩ := computable_tls13Full_fields ctx hct
  have hcfh := ctx.hFinHash.comp (computable_encParamInput_mk hp hcfin)
  have hsfh := ctx.hFinHash.comp (computable_encParamInput_mk hp hsfin)
  have hmac := ctx.hMac.comp (computable_encParamInput_mk hp (computable_encProd_mk hfk hcfh))
  have hne := computable_decide_ne_of_enc hcfh hsfh
  have heq := computable_decide_eq_of_enc hctag hmac
  unfold TLS13Scheme.tls13BindCont
  realize_ppt

private theorem computable_tls13Stage_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {a : ∀ z, TLS13StageArgs (F.Carrier (p z).groupParameters) (R (p z))
      (K (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encStage ctx (p z) (a z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (a z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (a z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (a z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (a z).rS) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encG (p z) (a z).shareC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encG (p z) (a z).shareS) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encK (p z) (a z).fk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encK (p z) (a z).dHS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
      (encProd (ctx.encR (p z)) (encProd (ctx.encR (p z)) (encProd (ctx.encG (p z))
        (encProd (ctx.encG (p z)) (encProd (ctx.encK (p z)) (ctx.encK (p z))))))))
      ((a z).pk, (a z).sk, (a z).rC, (a z).rS, (a z).shareC, (a z).shareS, (a z).fk, (a z).dHS))
      fun _ => rfl
  have r1 := computable_encProd_snd h1
  have r2 := computable_encProd_snd r1
  have r3 := computable_encProd_snd r2
  have r4 := computable_encProd_snd r3
  have r5 := computable_encProd_snd r4
  have r6 := computable_encProd_snd r5
  exact ⟨computable_encProd_fst h1, computable_encProd_fst r1, computable_encProd_fst r2,
    computable_encProd_fst r3, computable_encProd_fst r4, computable_encProd_fst r5,
    computable_encProd_fst r6, computable_encProd_snd r6⟩

private theorem computable_tls13Draws_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {b : ∀ z, TLS13BaseDraws (F.order (p z).groupParameters) (R (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encDraws ctx (p z) (b z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (b z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (b z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encExp (p z) (b z).x) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encExp (p z) (b z).y) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
      (encProd (ctx.encExp (p z)) (encProd (ctx.encExp (p z))
        (encProd (ctx.encR (p z)) (ctx.encR (p z))))))
      ((b z).pk, (b z).sk, (b z).x, (b z).y, (b z).rC, (b z).rS)) fun _ => rfl
  have r1 := computable_encProd_snd h1
  have r2 := computable_encProd_snd r1
  have r3 := computable_encProd_snd r2
  have r4 := computable_encProd_snd r3
  exact ⟨computable_encProd_fst h1, computable_encProd_fst r1, computable_encProd_fst r2,
    computable_encProd_fst r3, computable_encProd_fst r4, computable_encProd_snd r4⟩

private theorem computable_tls13Draws_hellos {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {b : ∀ z, TLS13BaseDraws (F.order (p z).groupParameters) (R (p z)) (PK (p z)) (SK (p z))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (h : ComputableInPolyTime (fun z => encDraws ctx (p z) (b z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encCH (p z) ⟨(b z).rC, (b z).x • (S (p z)).g⟩)
      enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSH (p z) ⟨(b z).rS, (b z).y • (S (p z)).g⟩)
      enc encBits := by
  obtain ⟨_, _, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx h
  exact ⟨(computable_encProd_mk hrC (computable_tls13GenSmul ctx hp hx)).of_enc_eq
      (g := fun z => ctx.encCH (p z) ⟨(b z).rC, (b z).x • (S (p z)).g⟩) fun _ => rfl,
    (computable_encProd_mk hrS (computable_tls13GenSmul ctx hp hy)).of_enc_eq
      (g := fun z => ctx.encSH (p z) ⟨(b z).rS, (b z).y • (S (p z)).g⟩) fun _ => rfl⟩

private theorem computable_tls13Stage_mk {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {pk : ∀ z, PK (p z)} {sk : ∀ z, SK (p z)} {rC rS : ∀ z, R (p z)}
    {shareC shareS : ∀ z, F.Carrier (p z).groupParameters} {fk dHS : ∀ z, K (p z)}
    (hpk : ComputableInPolyTime (fun z => ctx.encPK (p z) (pk z)) enc encBits)
    (hsk : ComputableInPolyTime (fun z => ctx.encSK (p z) (sk z)) enc encBits)
    (hrC : ComputableInPolyTime (fun z => ctx.encR (p z) (rC z)) enc encBits)
    (hrS : ComputableInPolyTime (fun z => ctx.encR (p z) (rS z)) enc encBits)
    (hC : ComputableInPolyTime (fun z => ctx.encG (p z) (shareC z)) enc encBits)
    (hS : ComputableInPolyTime (fun z => ctx.encG (p z) (shareS z)) enc encBits)
    (hfk : ComputableInPolyTime (fun z => ctx.encK (p z) (fk z)) enc encBits)
    (hdHS : ComputableInPolyTime (fun z => ctx.encK (p z) (dHS z)) enc encBits) :
    ComputableInPolyTime
      (fun z => encStage ctx (p z) ⟨pk z, sk z, rC z, rS z, shareC z, shareS z, fk z, dHS z⟩)
      enc encBits :=
  (computable_encProd_mk hpk (computable_encProd_mk hsk (computable_encProd_mk hrC
    (computable_encProd_mk hrS (computable_encProd_mk hC (computable_encProd_mk hS
      (computable_encProd_mk hfk hdHS))))))).of_enc_eq fun _ => rfl

private abbrev encStageIn :=
  encParamInput F
    (fun p => TLS13StageArgs (F.Carrier p.groupParameters) (R p) (K p) (PK p) (SK p))
    (encStage ctx)

private theorem isPPTOn_tls13RunMatchedInput
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encStageIn ctx) encBits (fun x =>
      encOption (ctx.encMI x.param) <$> (S x.param).tls13RunMatchedInput (M x.param)
        x.val.pk x.val.sk x.val.rC x.val.rS x.val.shareC x.val.shareS x.val.fk x.val.dHS) := by
  have hp0 := sparam (F := F) (encV := encStage ctx)
  have ha0 : ComputableInPolyTime (fun x => encStage ctx x.param x.val) (encStageIn ctx) encBits :=
    computable_paramInput_val
  obtain ⟨hpk0, _, hrC0, _, hC0, _, _, _⟩ := computable_tls13Stage_fields ctx ha0
  have hch0 := (computable_encProd_mk hrC0 hC0).of_enc_eq (g := fun x =>
    ctx.encCH x.param ⟨x.val.rC, x.val.shareC⟩) fun _ => rfl
  unfold TLS13Scheme.tls13RunMatchedInput
  simp only [map_bind]
  refine IsPPTOn.dbind (hP1.preprocess
    (computable_encParamInput_mk hp0 (computable_encProd_mk hpk0 hch0))) fun s1 hv1 => ?_
  have hp1 := hp0.comp s1
  obtain ⟨_, hsk1, hrC1, hrS1, hC1, hS1, hfk1, _⟩ :=
    computable_tls13Stage_fields ctx (ha0.comp s1)
  have hch1 := hch0.comp s1
  have hch'1 := computable_encProd_fst hv1
  have hst₁1 := computable_encProd_snd hv1
  have hsh1 := (computable_encProd_mk hrS1 hS1).of_enc_eq (g := fun z =>
    ctx.encSH z.1.param ⟨z.1.val.rS, z.1.val.shareS⟩) fun _ => rfl
  have hcvS1 := computable_tls13ServerCV ctx hp1 hch1 hsh1
  simp only [map_ite_prob, map_pure]
  refine IsPPTOn.ite (computable_decide_ne_of_enc hch'1 hch1)
    (computable_encOption_none (encA := fun z => ctx.encMI z.1.param)).isPPTOn ?_
  simp only [map_bind]
  refine IsPPTOn.dbind (ctx.hSigSign.preprocess (computable_encParamInput_mk hp1
    (computable_encProd_mk hsk1 (computable_tls13CVSignMsg_bits ctx hp1 hcvS1))))
    fun s2 hsig2 => ?_
  have hp2 := hp1.comp s2
  have hcvS2 := hcvS1.comp s2
  have htFinS2 := computable_tls13Fin ctx hcvS2 hsig2
  have hfin2 := ctx.hMac.comp (computable_encParamInput_mk hp2
    (computable_encProd_mk (hfk1.comp s2)
      (ctx.hFinHash.comp (computable_encParamInput_mk hp2 htFinS2))))
  have hflS2 := computable_tls13ServerFlight ctx hp2 (hsh1.comp s2) hsig2 hfin2
  refine IsPPTOn.dbind (hP2.preprocess
    (computable_encParamInput_mk hp2 (computable_encProd_mk (hst₁1.comp s2) hflS2)))
    fun s3 hv3 => ?_
  have hp3 := hp2.comp s3
  obtain ⟨hpk3, hsk3, _, _, _, _, hfk3, hdhs3⟩ :=
    computable_tls13Stage_fields ctx (ha0.comp (s1.comp (s2.comp s3)))
  obtain ⟨hshC, heeC, hcertC, hcvC, hfinC⟩ :=
    computable_tls13Flight_fields ctx (computable_encProd_fst hv3)
  have hcvC3 := computable_tls13CV ctx (hch1.comp (s2.comp s3)) hshC heeC hcertC
  have hsigOk := ctx.hSigVerify.comp (computable_encParamInput_mk hp3
    (computable_encProd_mk hpk3 (computable_encProd_mk
      (computable_tls13CVSignMsg_bits ctx hp3 hcvC3) hcvC)))
  have htFullS := computable_tls13Full ctx (htFinS2.comp s3) (hfin2.comp s3)
  have htFullC := computable_tls13Full ctx (computable_tls13Fin ctx hcvC3 hcvC) hfinC
  have hmiSome := (computable_encProd_mk (computable_encProd_snd hv3)
    (computable_encProd_mk hsk3 (computable_encProd_mk htFullS (computable_encProd_mk htFullC
      (computable_encProd_mk (hsigOk.of_enc_eq fun _ => rfl)
        (computable_encProd_mk hfk3 hdhs3)))))).of_enc_eq (g := fun u => ctx.encMI u.1.1.1.param
    ⟨u.2.2, u.1.1.1.val.sk, ⟨_, _⟩, ⟨⟨_, u.2.1.certVerify⟩, u.2.1.finished⟩,
      (S u.1.1.1.param).sigVerify u.1.1.1.val.pk ((S u.1.1.1.param).cvSignMsg _) u.2.1.certVerify,
      u.1.1.1.val.fk, u.1.1.1.val.dHS⟩) fun _ => rfl
  simp only [map_ite_prob, map_pure]
  refine IsPPTOn.ite (computable_decide_ne_of_enc hcvC3 (hcvS2.comp s3))
    (computable_encOption_none (encA := fun u => ctx.encMI u.1.1.1.param)).isPPTOn
    (computable_encOption_some hmiSome).isPPTOn

private theorem isPPTOn_tls13RunMatchedStage_env
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    {Env : HandshakeParam F → Type} (encEnv : ∀ p, Env p ↪ List Bool)
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, Env p → TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn
      (encParamInput F (fun p => Env p × TLS13Scheme.TLS13MatchedInput
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd (encEnv p) (ctx.encMI p)))
      encBool (fun x => let (e, inp) := x.val; cont x.param e inp)) :
    IsPPTOn
      (encParamInput F (fun p => Env p × TLS13StageArgs (F.Carrier p.groupParameters) (R p)
        (K p) (PK p) (SK p)) (fun p => encProd (encEnv p) (encStage ctx p)))
      encBool
      (fun x => let (e, a) := x.val; (S x.param).tls13RunMatchedStage (M x.param) (cont x.param e)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := by
  have hp := sparam (F := F) (encV := fun p => encProd (encEnv p) (encStage ctx p))
  have hval := computable_paramInput_val (F := F)
    (encV := fun p => encProd (encEnv p) (encStage ctx p))
  have hin := (isPPTOn_tls13RunMatchedInput ctx M hP1 hP2).preprocess
    (computable_encParamInput_mk hp (computable_encProd_snd hval))
  exact (IsPPTOn.dbind_option_false
    (second := fun (x : ParamInput F (fun p => Env p × TLS13StageArgs (F.Carrier p.groupParameters)
      (R p) (K p) (PK p) (SK p))) inp => cont x.param x.val.1 inp) hin
    fun s1 hmi =>
      (hCont.preprocess (computable_encParamInput_mk (hp.comp s1)
        (computable_encProd_mk (computable_encProd_fst (hval.comp s1)) hmi))).congr
        fun ⟨⟨_, _, _⟩, _⟩ => rfl).congr fun ⟨_, _, _⟩ => by
    simp only [TLS13Scheme.tls13RunMatchedStage, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun o => ?_)
    cases o <;> rfl

private theorem isPPTOn_tls13RunMatchedStage
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    IsPPTOn (encStageIn ctx) encBool (fun x =>
      (S x.param).tls13RunMatchedStage (M x.param) (cont x.param)
        x.val.pk x.val.sk x.val.rC x.val.rS x.val.shareC x.val.shareS x.val.fk x.val.dHS) := by
  have hCont' : IsPPTOn
      (encParamInput F (fun p => Unit × TLS13Scheme.TLS13MatchedInput
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd encUnit (ctx.encMI p)))
      encBool (fun x => cont x.param x.val.2) :=
    hCont.preprocess (computable_encParamInput_mk
      (sparam (F := F) (encV := fun p => encProd encUnit (ctx.encMI p)))
      (computable_encProd_snd
        (computable_paramInput_val (F := F) (encV := fun p => encProd encUnit (ctx.encMI p)))))
  have hEnv := isPPTOn_tls13RunMatchedStage_env ctx (fun _ => encUnit) M hP1 hP2
    (fun p _ => cont p) hCont'
  exact hEnv.preprocess (computable_encParamInput_mk
    (sparam (F := F) (encV := encStage ctx))
    (computable_encProd_mk (ComputableInPolyTime.const (encUnit ()))
      (computable_paramInput_val (F := F) (encV := encStage ctx))))

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `tls13ToDDH`**, directly discharging
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_tls13ToDDH
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
      (fun n d X Y Z => (S ⟨n, d⟩).tls13ToDDH (M ⟨n, d⟩) (cont ⟨n, d⟩) X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).tls13ToDDH (M ⟨x.secParam, x.groupParameters⟩)
      (cont ⟨x.secParam, x.groupParameters⟩) x.leftPublic x.rightPublic x.candidateShared
  have hp0 := computable_ddhInput_param F
  unfold TLS13Scheme.tls13ToDDH
  refine IsPPTOn.dbind_param hp0 ctx.hSigKeyGen fun s1 hkeys => ?_
  refine IsPPTOn.dbind_param (hp0.comp s1) ctx.hUnifR fun s2 hrC => ?_
  refine IsPPTOn.dbind_param (hp0.comp (s1.comp s2)) ctx.hUnifR fun s3 hrS => ?_
  have hddh := s1.comp (s2.comp s3)
  have hp := hp0.comp hddh
  have hkeys' := hkeys.comp (s2.comp s3)
  have hX := F.encDDHInput_leftPublic_polyTime hddh
  have hY := F.encDDHInput_rightPublic_polyTime hddh
  have hZ := F.encDDHInput_candidateShared_polyTime hddh
  have hhs := ctx.hExtractDH.comp (computable_encParamInput_mk hp hZ)
  obtain ⟨hfk, hdHS⟩ := computable_tls13HsKeyPair ctx hp hhs (hrC.comp s3) hX hrS hY
  exact (isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
    (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx (computable_encProd_fst hkeys')
      (computable_encProd_snd hkeys') (hrC.comp s3) hrS hX hY hfk hdHS))

/-- **Asymptotic DDH corollary for `tls13ToDDH`**: under `PrimeOrderGroupFamily.DDH`, the
distinguishing advantage of `tls13ToDDH` is negligible. -/
theorem negligible_tls13ToDDH_of_ddh {setup : ℕ → PMF F.Desc} (hddh : F.DDH setup)
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    Negligible fun n => Game.advantage
      (F.ddhRealGame setup
        (fun n d X Y Z => (S ⟨n, d⟩).tls13ToDDH (M ⟨n, d⟩) (cont ⟨n, d⟩) X Y Z) n)
      (F.ddhRandomGame setup
        (fun n d X Y Z => (S ⟨n, d⟩).tls13ToDDH (M ⟨n, d⟩) (cont ⟨n, d⟩) X Y Z) n) :=
  hddh _ (isPPT_tls13ToDDH ctx M hP1 hP2 cont hCont)

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13ToHsExtractKDF`**. -/
theorem isPPTOn_tls13ToHsExtractKDF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).tls13ToHsExtractKDF
        (familySampleExp F x.param.secParam x.param.groupParameters) (M x.param) (cont x.param)
        x.val) := by
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← tls13BaseDraws S x.param
      let X := b.x • (S x.param).g
      let Y := b.y • (S x.param).g
      let thHs := (S x.param).hsHash ⟨b.rC, X⟩ ⟨b.rS, Y⟩
      let sHTS := (S x.param).expand x.val .sHsTraffic thHs
      (S x.param).tls13RunMatchedStage (M x.param) (cont x.param)
        b.pk b.sk b.rC b.rS X Y ((S x.param).deriveFinishedKey sHTS)
        ((S x.param).expand x.val .derived (S x.param).emptyHash)) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_tls13BaseDraws ctx) fun s1 hdraws => ?_
    have hp := (sparam (F := F) (encV := ctx.encK)).comp s1
    have hhs := (computable_paramInput_val (F := F) (encV := ctx.encK)).comp s1
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx hdraws
    have hX := computable_tls13GenSmul ctx hp hx
    have hY := computable_tls13GenSmul ctx hp hy
    obtain ⟨hfk, hdHS⟩ := computable_tls13HsKeyPair ctx hp hhs hrC hX hrS hY
    exact (isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
      (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx hpk hsk hrC hrS hX hY hfk hdHS))
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToHsExtractKDF, tls13BaseDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `tls13ToHsExpandPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_tls13ToHsExpandPRF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (TLS13Label × D p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encExpandQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).tls13ToHsExpandPRF
          (familySampleExp F p.secParam p.groupParameters) (M p) (cont p))) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decK hDecK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (tls13BaseDraws S p)
      let X := b.x • (S p).g
      let Y := b.y • (S p).g
      let thHs := (S p).hsHash ⟨b.rC, X⟩ ⟨b.rS, Y⟩
      let sHTS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (.sHsTraffic, thHs)
      let dHS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (.derived, (S p).emptyHash)
      ProbOracleComp.sample ((S p).tls13RunMatchedStage (M p) (cont p)
        b.pk b.sk b.rC b.rS X Y ((S p).deriveFinishedKey sHTS) dHS)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_tls13BaseDraws ctx)
      fun s1 hdraws => ?_
    obtain ⟨hch1, hsh1⟩ := computable_tls13Draws_hellos ctx s1 hdraws
    have hth1 := ctx.hHsHash.comp (computable_encParamInput_mk s1 (computable_encProd_mk hch1 hsh1))
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk s1
      (computable_encProd_mk (ComputableInPolyTime.const (encTLS13Label .sHsTraffic)) hth1)))
      fun s2 hsHTS => ?_
    have hp2 := s1.comp s2
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp2
      (computable_encProd_mk (ComputableInPolyTime.const (encTLS13Label .derived))
        (ctx.hEmptyHash.comp hp2))))
      fun s3 hdHS => ?_
    have hp3 := hp2.comp s3
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ :=
      computable_tls13Draws_fields ctx (hdraws.comp (s2.comp s3))
    have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp3 (hsHTS.comp s3))
    exact ((isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
      (computable_encParamInput_mk hp3 (computable_tls13Stage_mk ctx hpk hsk hrC hrS
        (computable_tls13GenSmul ctx hp3 hx) (computable_tls13GenSmul ctx hp3 hy)
        hfk hdHS))).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  simp only [TLS13Scheme.tls13ToHsExpandPRF, tls13BaseDraws, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13FSToMsExtractKDF`**. -/
theorem isPPTOn_tls13FSToMsExtractKDF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (A x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (A x.param).phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).tls13FSToMsExtractKDF
        (familySampleExp F x.param.secParam x.param.groupParameters) (A x.param) x.val) := by
  let cont : ∀ p, K p → TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment :=
    fun p ms inp =>
      if inp.sigValid && decide (inp.clientTranscript.finished =
          (S p).mac inp.finishedKey ((S p).finHash inp.clientTranscript.fin)) then
        let thAp := (S p).apHash inp.clientTranscript
        (A p).phase3 inp.state inp.sk
          (some ((S p).expand ms .cApTraffic thAp, (S p).expand ms .sApTraffic thAp))
      else (A p).phase3 inp.state inp.sk none
  have hCont : IsPPTOn
      (encParamInput F (fun p => K p × TLS13Scheme.TLS13MatchedInput
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd (ctx.encK p) (ctx.encMI p)))
      encBool (fun x => cont x.param x.val.1 x.val.2) := by
    have hp := sparam (F := F) (encV := fun p => encProd (ctx.encK p) (ctx.encMI p))
    have hval := computable_paramInput_val (F := F)
      (encV := fun p => encProd (ctx.encK p) (ctx.encMI p))
    have hms := computable_encProd_fst hval
    have hmi := computable_encProd_snd hval
    obtain ⟨hst, hsk, _, hct, _, _, _⟩ := computable_tls13Matched_fields ctx hmi
    have hth := ctx.hApHash.comp (computable_encParamInput_mk hp hct)
    have hkc := ctx.hExpand.comp (computable_encParamInput_mk hp
      (computable_encProd_mk hms (computable_encProd_mk
        (ComputableInPolyTime.const (encTLS13Label .cApTraffic)) hth)))
    have hks := ctx.hExpand.comp (computable_encParamInput_mk hp
      (computable_encProd_mk hms (computable_encProd_mk
        (ComputableInPolyTime.const (encTLS13Label .sApTraffic)) hth)))
    exact IsPPTOn.cond (computable_tls13MatchedCheck ctx hp hmi)
      (hP3.preprocess (computable_encParamInput_mk hp (computable_encProd_mk hst
        (computable_encProd_mk hsk (computable_encOption_some (computable_encProd_mk hkc hks))))))
      (hP3.preprocess (computable_encParamInput_mk hp
        (computable_encProd_mk hst (computable_encProd_mk hsk computable_encOption_none))))
  have hStage := isPPTOn_tls13RunMatchedStage_env ctx ctx.encK (fun p => (A p).toTLS13Mitm)
    hP1 hP2 cont hCont
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← tls13BaseDraws S x.param
      let sHTS ← $ᵗ K x.param
      (S x.param).tls13RunMatchedStage (A x.param).toTLS13Mitm (cont x.param x.val)
        b.pk b.sk b.rC b.rS (b.x • (S x.param).g) (b.y • (S x.param).g)
        ((S x.param).deriveFinishedKey sHTS) (S x.param).earlySecret) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_tls13BaseDraws ctx) fun s1 hdraws => ?_
    refine IsPPTOn.dbind_param ((sparam (F := F) (encV := ctx.encK)).comp s1) ctx.hUnifK
      fun s2 hsHTS => ?_
    have hp := (sparam (F := F) (encV := ctx.encK)).comp (s1.comp s2)
    have hms := (computable_paramInput_val (F := F) (encV := ctx.encK)).comp (s1.comp s2)
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx (hdraws.comp s2)
    have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS)
    exact hStage.preprocess (computable_encParamInput_mk hp
      (computable_encProd_mk hms (computable_tls13Stage_mk ctx hpk hsk hrC hrS
        (computable_tls13GenSmul ctx hp hx) (computable_tls13GenSmul ctx hp hy)
        hfk (ctx.hEarlySecret.comp hp))))
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13FSToMsExtractKDF, tls13BaseDraws, cont, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `tls13FSToApExpandPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_tls13FSToApExpandPRF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (A x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (A x.param).phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (TLS13Label × D p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encExpandQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).tls13FSToApExpandPRF (familySampleExp F p.secParam p.groupParameters) (A p))) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decK hDecK maxReply hMaxReply
  let qW p := (c p).queryWord (fun _ => maxReply p) (fun _ => decK p)
  let tail p (inp : TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) _ _ _ _ _ _) :=
    if inp.sigValid && decide (inp.clientTranscript.finished =
        (S p).mac inp.finishedKey ((S p).finHash inp.clientTranscript.fin)) then do
      let kc ← qW p (.cApTraffic, (S p).apHash inp.clientTranscript)
      let ks ← qW p (.sApTraffic, (S p).apHash inp.clientTranscript)
      ProbOracleComp.sample ((A p).phase3 inp.state inp.sk (some (kc, ks)))
    else ProbOracleComp.sample ((A p).phase3 inp.state inp.sk none)
  have hTail : IsOraclePPTOn ctx.encMatchedIn encBool (fun x => tail x.param x.val) := by
    have hp := sparam (F := F) (encV := ctx.encMI)
    obtain ⟨hst, hsk, _, hct, _, _, _⟩ :=
      computable_tls13Matched_fields ctx (computable_paramInput_val (F := F) (encV := ctx.encMI))
    have hth := ctx.hApHash.comp (computable_encParamInput_mk hp hct)
    refine IsOraclePPTOn.cond (computable_tls13MatchedCheck ctx hp computable_paramInput_val) ?_
      (hP3.preprocess (computable_encParamInput_mk hp (computable_encProd_mk hst
        (computable_encProd_mk hsk computable_encOption_none)))).isOraclePPTOn
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp
      (computable_encProd_mk (ComputableInPolyTime.const (encTLS13Label .cApTraffic)) hth)))
      fun s1 hkc => ?_
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk (hp.comp s1)
      (computable_encProd_mk (ComputableInPolyTime.const (encTLS13Label .sApTraffic))
        (hth.comp s1)))) fun s2 hks => ?_
    have s12 := s1.comp s2
    exact (hP3.preprocess (computable_encParamInput_mk (hp.comp s12)
      (computable_encProd_mk (hst.comp s12) (computable_encProd_mk (hsk.comp s12)
        (computable_encOption_some (computable_encProd_mk (hkc.comp s2) hks)))))).isOraclePPTOn
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (tls13BaseDraws S p)
      let sHTS ← ProbOracleComp.sample ($ᵗ K p)
      match ← ProbOracleComp.sample ((S p).tls13RunMatchedInput (A p).toTLS13Mitm b.pk b.sk b.rC
        b.rS (b.x • (S p).g) (b.y • (S p).g) ((S p).deriveFinishedKey sHTS) (S p).earlySecret)
      with | none => return false | some inp => tail p inp) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_tls13BaseDraws ctx)
      fun s1 hdraws => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hsHTS => ?_
    have hp := s1.comp s2
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx (hdraws.comp s2)
    have hRun := (isPPTOn_tls13RunMatchedInput ctx (fun p => (A p).toTLS13Mitm) hP1 hP2).preprocess
      (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx hpk hsk hrC hrS
        (computable_tls13GenSmul ctx hp hx) (computable_tls13GenSmul ctx hp hy)
        (ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS))
        (ctx.hEarlySecret.comp hp)))
    exact (IsOraclePPTOn.dsample_option_false (Op := Op) (second := fun x inp => tail x.1.1 inp)
      hRun fun s3 hmi => hTail.preprocess (computable_encParamInput_mk (hp.comp s3) hmi)).congr
      fun _ _ _ _ => by
        simp only [ProbOracleComp.runWith_bind]
        exact congrArg (PMF.bind _) (funext fun ⟨o, _⟩ => by cases o <;> rfl)
  refine hProg.congr fun p State oracle s =>
    congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  simp only [TLS13Scheme.tls13FSToApExpandPRF, tls13BaseDraws, tail, qW, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind]
  iterate 6 refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun o => by
    cases o with | none => rfl | some _ =>
    simp only [apply_ite ((c p).toWord _ _), OracleCodec.toWord_bind, OracleCodec.toWord_query,
      OracleCodec.toWord_sample])

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `tls13ToSigForger`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_tls13ToSigForger
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (List Byte) fun _ => Sig p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encSigQueryIn (encProd opEncoding encBits))
    (decSig : ∀ p, List Bool → Sig p)
    (hDecSig : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encSig x.1 (decSig x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn ctx.encPKIn encBits (fun x =>
      encProd encByteList (ctx.encSig x.param) <$>
        (c x.param).toWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
          ((S x.param).tls13ToSigForger
            (familySampleExp F x.param.secParam x.param.groupParameters) (M x.param) x.val)) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decSig hDecSig maxReply hMaxReply
  have hProg : IsOraclePPTOn ctx.encPKIn encBits (fun x => do
      let (xe, ye, rC, rS) ← ProbOracleComp.sample (tls13NonceDraws F R x.param)
      let ch : TLS13ClientHello _ _ := ⟨rC, xe • (S x.param).g⟩
      let (ch', st₁) ← ProbOracleComp.sample ((M x.param).phase1 x.val ch)
      let sh : TLS13ServerHello _ _ := ⟨rS, ye • (S x.param).g⟩
      let tCV_S : TLS13CVTranscript _ _ _ := ⟨ch', sh, (S x.param).serverEE, (S x.param).serverCert⟩
      let sig ← (c x.param).queryWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
        ((S x.param).cvSignMsg tCV_S)
      let hs := (S x.param).extractDH (S x.param).derivedEarly (ye • ch'.ephemeralShare)
      let sHTS := (S x.param).expand hs .sHsTraffic ((S x.param).hsHash ch' sh)
      let fin := (S x.param).mac ((S x.param).deriveFinishedKey sHTS)
        ((S x.param).finHash ⟨tCV_S, sig⟩)
      let (flightC, _) ← ProbOracleComp.sample ((M x.param).phase2 st₁
        ⟨sh, (S x.param).serverEE, (S x.param).serverCert, sig, fin⟩)
      return encProd encByteList (ctx.encSig x.param)
        ((S x.param).cvSignMsg ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩,
          flightC.certVerify)) := by
    refine IsOraclePPTOn.dsample_param sparam (isPPTOn_tls13NonceDraws ctx) fun s1 hv1 => ?_
    have hp1 := (sparam (F := F) (encV := ctx.encPK)).comp s1
    have hx1 := computable_encProd_fst hv1
    have hr1 := computable_encProd_snd hv1
    have hy1 := computable_encProd_fst hr1
    have hch1 := (computable_encProd_mk (computable_encProd_fst (computable_encProd_snd hr1))
      (computable_tls13GenSmul ctx hp1 hx1)).of_enc_eq (g := fun z =>
      ctx.encCH z.1.param ⟨z.2.2.2.1, z.2.1 • (S z.1.param).g⟩) fun _ => rfl
    refine IsOraclePPTOn.dsample (hP1.preprocess (computable_encParamInput_mk hp1
      (computable_encProd_mk ((computable_paramInput_val (F := F) (encV := ctx.encPK)).comp s1)
        hch1))) fun s2 hv2 => ?_
    have hp2 := hp1.comp s2
    have hy2 := hy1.comp s2
    have hch'2 := computable_encProd_fst hv2
    have hst₁2 := computable_encProd_snd hv2
    have hsh2 := (computable_encProd_mk
      ((computable_encProd_snd (computable_encProd_snd hr1)).comp s2)
      (computable_tls13GenSmul ctx hp2 hy2)).of_enc_eq (g := fun w =>
      ctx.encSH w.1.1.param ⟨w.1.2.2.2.2, w.1.2.2.1 • (S w.1.1.param).g⟩) fun _ => rfl
    have hcvS2 := computable_tls13ServerCV ctx hp2 hch'2 hsh2
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp2
      (computable_tls13CVSignMsg_bits ctx hp2 hcvS2))) fun s3 hsig3 => ?_
    have hp3 := hp2.comp s3
    have hfin := computable_tls13ServerFinTag ctx hp3 (hch'2.comp s3) (hsh2.comp s3)
      (hy2.comp s3) (hcvS2.comp s3) hsig3
    have hflS := computable_tls13ServerFlight ctx hp3 (hsh2.comp s3) hsig3 hfin
    refine IsOraclePPTOn.dsample (hP2.preprocess (computable_encParamInput_mk hp3
      (computable_encProd_mk (hst₁2.comp s3) hflS))) fun s4 hv4 => ?_
    obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ :=
      computable_tls13Flight_fields ctx (computable_encProd_fst hv4)
    have hcvC := computable_tls13CV ctx (hch1.comp (s2.comp (s3.comp s4))) hshC heeC hcertC
    exact (computable_encProd_mk
      (computable_tls13CVSignMsg_bits ctx (hp3.comp s4) hcvC) hsigC).isOraclePPTOn
  refine hProg.congr fun x State oracle s => ?_
  simp only [TLS13Scheme.tls13ToSigForger, TLS13Scheme.clientInit, tls13NonceDraws,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, map_bind,
    map_pure, bind_assoc, pure_bind]

private noncomputable def serverRespondPair (p : HandshakeParam F)
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (sk : SK p) (rS : R p) (y : ZMod (F.order p.groupParameters))
    (ch' : TLS13ClientHello (F.Carrier p.groupParameters) (R p)) :
    ProbComp (TLS13ServerFlight (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) ×
      TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p)) := do
  let sh : TLS13ServerHello _ _ := ⟨rS, y • (S p).g⟩
  let tCV : TLS13CVTranscript _ _ _ := ⟨ch', sh, (S p).serverEE, (S p).serverCert⟩
  let sig ← (S p).sigSign sk ((S p).cvSignMsg tCV)
  let tFin : TLS13FinTranscript _ _ _ _ := ⟨tCV, sig⟩
  let hs := (S p).extractDH (S p).derivedEarly (y • ch'.ephemeralShare)
  let sHTS := (S p).expand hs .sHsTraffic ((S p).hsHash ch' sh)
  let fin := (S p).mac ((S p).deriveFinishedKey sHTS) ((S p).finHash tFin)
  return (⟨sh, (S p).serverEE, (S p).serverCert, sig, fin⟩, ⟨tFin, fin⟩)

private theorem isPPTOn_serverRespondPair :
    IsPPTOn
      (encParamInput F
        (fun p => SK p × R p × ZMod (F.order p.groupParameters) ×
          TLS13ClientHello (F.Carrier p.groupParameters) (R p))
        (fun p => encProd (ctx.encSK p)
          (encProd (ctx.encR p) (encProd (ctx.encExp p) (ctx.encCH p)))))
      encBits
      (fun x =>
        let (sk, rS, y, ch') := x.val
        encProd (ctx.encFl x.param) (encTLS13FullTranscript (ctx.encG x.param) (ctx.encR x.param)
          (ctx.encAux x.param) (ctx.encSig x.param) (ctx.encK x.param)) <$>
          serverRespondPair x.param S sk rS y ch') := by
  have hp0 := sparam (F := F) (encV := fun p =>
    encProd (ctx.encSK p) (encProd (ctx.encR p) (encProd (ctx.encExp p) (ctx.encCH p))))
  have hv0 := computable_paramInput_val (F := F) (encV := fun p =>
    encProd (ctx.encSK p) (encProd (ctx.encR p) (encProd (ctx.encExp p) (ctx.encCH p))))
  have hsk0 := computable_encProd_fst hv0
  have hr0 := computable_encProd_snd hv0
  have hy0 := computable_encProd_fst (computable_encProd_snd hr0)
  have hch'0 := computable_encProd_snd (computable_encProd_snd hr0)
  have hsh0 := (computable_encProd_mk (computable_encProd_fst hr0)
    (computable_tls13GenSmul ctx hp0 hy0)).of_enc_eq (g := fun x =>
    ctx.encSH x.param ⟨x.val.2.1, x.val.2.2.1 • (S x.param).g⟩) fun _ => rfl
  have hcv0 := computable_tls13ServerCV ctx hp0 hch'0 hsh0
  unfold serverRespondPair
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (ctx.hSigSign.preprocess (computable_encParamInput_mk hp0
    (computable_encProd_mk hsk0 (computable_tls13CVSignMsg_bits ctx hp0 hcv0))))
    fun s1 hsig1 => ?_
  have hp1 := hp0.comp s1
  have hfin := computable_tls13ServerFinTag ctx hp1 (hch'0.comp s1) (hsh0.comp s1)
    (hy0.comp s1) (hcv0.comp s1) hsig1
  have hfl := computable_tls13ServerFlight ctx hp1 (hsh0.comp s1) hsig1 hfin
  have htFull := computable_tls13Full ctx (computable_tls13Fin ctx (hcv0.comp s1) hsig1) hfin
  exact (computable_encProd_mk hfl htFull).isPPTOn

private abbrev encCRHFIn :=
  encParamInput F
    (fun p => TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p) ×
      TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) ×
      TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p))
    (fun p => encProd (encTLS13CVTranscript (ctx.encG p) (ctx.encR p) (ctx.encAux p))
      (encProd (encTLS13FinTranscript (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p))
        (encTLS13FullTranscript (ctx.encG p) (ctx.encR p) (ctx.encAux p)
          (ctx.encSig p) (ctx.encK p))))

private noncomputable def tls13Phase1Draws
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p)) (p : HandshakeParam F) :
    ProbComp (TLS13BaseDraws (F.order p.groupParameters) (R p) (PK p) (SK p) ×
      TLS13ClientHello (F.Carrier p.groupParameters) (R p) × St₁ p) := do
  let b ← tls13BaseDraws S p
  let (ch', st₁) ← (M p).phase1 b.pk ⟨b.rC, b.x • (S p).g⟩
  return (b, ch', st₁)

private theorem isPPTOn_tls13Phase1Draws
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (encDraws ctx p) (ctx.encPhase1Out p) <$> tls13Phase1Draws S M p) := by
  unfold tls13Phase1Draws
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_tls13BaseDraws ctx)
    fun s1 hdraws => ?_
  obtain ⟨hpk1, _, _, _, _, _⟩ := computable_tls13Draws_fields ctx hdraws
  obtain ⟨hch1, _⟩ := computable_tls13Draws_hellos ctx s1 hdraws
  refine IsPPTOn.dbind (hP1.preprocess
    (computable_encParamInput_mk s1 (computable_encProd_mk hpk1 hch1))) fun s2 hv2 => ?_
  exact (computable_encProd_mk (hdraws.comp s2) hv2).isPPTOn

private theorem isPPTOn_tls13CRHF_aux
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (out : ∀ p, TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p) →
      TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) →
      TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) →
      List Byte × List Byte)
    (hOut : ComputableInPolyTime
      (fun x => let (tCV_C, tFin_C, tS) := x.val; out x.param tCV_C tFin_C tS)
      (encCRHFIn ctx) (encProd encByteList encByteList)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p => do
      let (b, ch', st₁) ← tls13Phase1Draws S M p
      let ch : TLS13ClientHello _ _ := ⟨b.rC, b.x • (S p).g⟩
      let (flightS, tS) ← serverRespondPair p S b.sk b.rS b.y ch'
      let (flightC, _) ← (M p).phase2 st₁ flightS
      let tCV_C : TLS13CVTranscript _ _ _ := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      return out p tCV_C ⟨tCV_C, flightC.certVerify⟩ tS) := by
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_tls13Phase1Draws ctx M hP1)
    fun s1 h1 => ?_
  have hdraws1 := computable_encProd_fst h1
  have hv1 := computable_encProd_snd h1
  obtain ⟨_, hsk1, _, hy1, _, hrS1⟩ := computable_tls13Draws_fields ctx hdraws1
  obtain ⟨hch1, _⟩ := computable_tls13Draws_hellos ctx s1 hdraws1
  have hst₁1 := computable_encProd_snd hv1
  refine IsPPTOn.dbind ((isPPTOn_serverRespondPair ctx).preprocess (computable_encParamInput_mk s1
    (computable_encProd_mk hsk1 (computable_encProd_mk hrS1
      (computable_encProd_mk hy1 (computable_encProd_fst hv1)))))) fun s2 hv2 => ?_
  have hp2 := s1.comp s2
  have htS2 := computable_encProd_snd hv2
  refine IsPPTOn.dbind (hP2.preprocess (computable_encParamInput_mk hp2
    (computable_encProd_mk (hst₁1.comp s2) (computable_encProd_fst hv2)))) fun s3 hv3 => ?_
  obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ :=
    computable_tls13Flight_fields ctx (computable_encProd_fst hv3)
  have hcvC := computable_tls13CV ctx (hch1.comp (s2.comp s3)) hshC heeC hcertC
  have hfinC := computable_tls13Fin ctx hcvC hsigC
  exact (hOut.comp (computable_encParamInput_mk (hp2.comp s3)
    (computable_encProd_mk hcvC (computable_encProd_mk hfinC (htS2.comp s3))))).isPPTOn

private theorem computable_tls13Fin_cv {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {t : ∀ a, TLS13FinTranscript (F.Carrier (p a).groupParameters)
      (R (p a)) (Aux (p a)) (Sig (p a))}
    (h : ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (t a).cv) enc encBits :=
  computable_encProd_fst (h.of_enc_eq fun _ => rfl)

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13ToCVCRHF`**. -/
theorem isPPTOn_tls13ToCVCRHF
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p =>
      (S p).tls13ToCVCRHF (familySampleExp F p.secParam p.groupParameters) (M p)) := by
  have hOut : ComputableInPolyTime
      (fun x => ((S x.param).wire.encodeCVTranscript x.val.1,
        (S x.param).wire.encodeCVTranscript x.val.2.2.fin.cv))
      (encCRHFIn ctx) (encProd encByteList encByteList) := by
    refine ComputableInPolyTime.of_paramInput fun hp hv => ?_
    have hcvS := computable_tls13Fin_cv ctx
      (computable_tls13Full_fields ctx (computable_encProd_snd (computable_encProd_snd hv))).1
    exact (ctx.hEncodeCV.comp (computable_encParamInput_mk hp (computable_encProd_fst hv))).prod
      (ctx.hEncodeCV.comp (computable_encParamInput_mk hp hcvS))
  refine (isPPTOn_tls13CRHF_aux ctx M hP1 hP2
    (fun p tCV_C _ tS => ((S p).wire.encodeCVTranscript tCV_C,
      (S p).wire.encodeCVTranscript tS.fin.cv)) hOut).congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToCVCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, tls13Phase1Draws, tls13BaseDraws, serverRespondPair,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13ToBindCRHF`**. -/
theorem isPPTOn_tls13ToBindCRHF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p =>
      (S p).tls13ToBindCRHF (familySampleExp F p.secParam p.groupParameters) (M p)) := by
  have hOut : ComputableInPolyTime
      (fun x =>
        if x.val.1 ≠ x.val.2.2.fin.cv then
          ((S x.param).wire.encodeCVTranscript x.val.1,
            (S x.param).wire.encodeCVTranscript x.val.2.2.fin.cv)
        else
          ((S x.param).wire.encodeFinTranscript x.val.2.1,
            (S x.param).wire.encodeFinTranscript x.val.2.2.fin))
      (encCRHFIn ctx) (encProd encByteList encByteList) := by
    refine ComputableInPolyTime.of_paramInput fun hp hv => ?_
    have hcvC := computable_encProd_fst hv
    have hfinC := computable_encProd_fst (computable_encProd_snd hv)
    have hfinS :=
      (computable_tls13Full_fields ctx (computable_encProd_snd (computable_encProd_snd hv))).1
    have hcvS := computable_tls13Fin_cv ctx hfinS
    have hne := computable_decide_ne_of_enc hcvC hcvS
    have hA := (ctx.hEncodeCV.comp (computable_encParamInput_mk hp hcvC)).prod
      (ctx.hEncodeCV.comp (computable_encParamInput_mk hp hcvS))
    have hB := (ctx.hEncodeFin.comp (computable_encParamInput_mk hp hfinC)).prod
      (ctx.hEncodeFin.comp (computable_encParamInput_mk hp hfinS))
    realize_ppt
  refine (isPPTOn_tls13CRHF_aux ctx M hP1 hP2
    (fun p tCV_C tFin_C tS =>
      if tCV_C ≠ tS.fin.cv then
        ((S p).wire.encodeCVTranscript tCV_C, (S p).wire.encodeCVTranscript tS.fin.cv)
      else
        ((S p).wire.encodeFinTranscript tFin_C, (S p).wire.encodeFinTranscript tS.fin)) hOut).congr
    fun _ => ?_
  simp only [TLS13Scheme.tls13ToBindCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, tls13Phase1Draws, tls13BaseDraws, serverRespondPair,
    ProbComp.eval_bind, ProbComp.eval_pure, apply_ite PMF.pure, PMF.bind_bind, PMF.pure_bind]
  congr!
  exact ite_eval_pure_eq _ _ _ _ _

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindToFkKDF`**. -/
theorem isPPTOn_tls13BindToFkKDF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)] [∀ p, DecidableEq (D p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).tls13BindToFkKDF
        (familySampleExp F x.param.secParam x.param.groupParameters) (M x.param) x.val) := by
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 (fun p => (S p).tls13BindCont)
    (isPPTOn_tls13BindCont ctx)
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← tls13BaseDraws S x.param
      (S x.param).tls13RunMatchedStage (M x.param) (S x.param).tls13BindCont
        b.pk b.sk b.rC b.rS (b.x • (S x.param).g) (b.y • (S x.param).g)
        x.val (S x.param).earlySecret) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_tls13BaseDraws ctx) fun s1 hdraws => ?_
    have hp := (sparam (F := F) (encV := ctx.encK)).comp s1
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx hdraws
    exact hStage.preprocess (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx
      hpk hsk hrC hrS (computable_tls13GenSmul ctx hp hx) (computable_tls13GenSmul ctx hp hy)
      ((computable_paramInput_val (F := F) (encV := ctx.encK)).comp s1)
      (ctx.hEarlySecret.comp hp)))
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13BindToFkKDF, tls13BaseDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindToMACChoose`**. -/
theorem isPPTOn_tls13BindToMACChoose
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encD p) (ctx.encMS p) <$>
        (S p).tls13BindToMACChoose (familySampleExp F p.secParam p.groupParameters) (M p)) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (b, _, st₁) ← tls13Phase1Draws S M p
      let ch : TLS13ClientHello _ _ := ⟨b.rC, b.x • (S p).g⟩
      let sh : TLS13ServerHello _ _ := ⟨b.rS, b.y • (S p).g⟩
      let tCV : TLS13CVTranscript _ _ _ := ⟨ch, sh, (S p).serverEE, (S p).serverCert⟩
      let sig ← (S p).sigSign b.sk ((S p).cvSignMsg tCV)
      return encProd (ctx.encD p) (ctx.encMS p)
        ((S p).finHash ⟨tCV, sig⟩, ⟨ch, sh, sig, st₁⟩)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_tls13Phase1Draws ctx M hP1)
      fun s1 h1 => ?_
    have hdraws1 := computable_encProd_fst h1
    obtain ⟨_, hsk1, _, _, _, _⟩ := computable_tls13Draws_fields ctx hdraws1
    obtain ⟨hch1, hsh1⟩ := computable_tls13Draws_hellos ctx s1 hdraws1
    have hst₁1 := computable_encProd_snd (computable_encProd_snd h1)
    have hcv1 := computable_tls13ServerCV ctx s1 hch1 hsh1
    refine IsPPTOn.dbind (ctx.hSigSign.preprocess (computable_encParamInput_mk s1
      (computable_encProd_mk hsk1
        (computable_tls13CVSignMsg_bits ctx s1 hcv1)))) fun s2 hsig2 => ?_
    have hp2 := s1.comp s2
    have htFin := computable_tls13Fin ctx (hcv1.comp s2) hsig2
    have hfh := ctx.hFinHash.comp (computable_encParamInput_mk hp2 htFin)
    have hms := (computable_encProd_mk (hch1.comp s2) (computable_encProd_mk (hsh1.comp s2)
      (computable_encProd_mk hsig2 (hst₁1.comp s2)))).of_enc_eq fun _ => rfl
    exact (computable_encProd_mk hfh hms).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13BindToMACChoose, tls13Phase1Draws, tls13BaseDraws, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.pure_map]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindToMACGuess`**. -/
theorem isPPTOn_tls13BindToMACGuess
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn ctx.encMACGuessIn encBits (fun x =>
      let (st, tag) := x.val
      encProd (ctx.encD x.param) (ctx.encK x.param) <$>
        (S x.param).tls13BindToMACGuess (M x.param) st tag) := by
  have hp0 := sparam (F := F) (encV := fun p => encProd (ctx.encMS p) (ctx.encK p))
  have hv0 := computable_paramInput_val (F := F)
    (encV := fun p => encProd (ctx.encMS p) (ctx.encK p))
  have hms0 := computable_encProd_fst hv0
  have hch0 : ComputableInPolyTime (fun x => ctx.encCH x.param x.val.1.ch)
      ctx.encMACGuessIn encBits := computable_encProd_fst (hms0.of_enc_eq fun _ => rfl)
  have hmsRest := computable_encProd_snd (hms0.of_enc_eq fun _ => rfl)
  have hsh0 : ComputableInPolyTime (fun x => ctx.encSH x.param x.val.1.sh)
      ctx.encMACGuessIn encBits := computable_encProd_fst hmsRest
  have hsig0 : ComputableInPolyTime (fun x => ctx.encSig x.param x.val.1.sig)
      ctx.encMACGuessIn encBits := computable_encProd_fst (computable_encProd_snd hmsRest)
  have hst₁0 : ComputableInPolyTime (fun x => ctx.encSt₁ x.param x.val.1.st₁)
      ctx.encMACGuessIn encBits := computable_encProd_snd (computable_encProd_snd hmsRest)
  have hflS0 := computable_tls13ServerFlight ctx hp0 hsh0 hsig0 (computable_encProd_snd hv0)
  unfold TLS13Scheme.tls13BindToMACGuess
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (hP2.preprocess
    (computable_encParamInput_mk hp0 (computable_encProd_mk hst₁0 hflS0))) fun s1 hv1 => ?_
  obtain ⟨hshC, heeC, hcertC, hsigC, hfinC⟩ :=
    computable_tls13Flight_fields ctx (computable_encProd_fst hv1)
  have hfinT := computable_tls13Fin ctx
    (computable_tls13CV ctx (hch0.comp s1) hshC heeC hcertC) hsigC
  exact (computable_encProd_mk
    (ctx.hFinHash.comp (computable_encParamInput_mk (hp0.comp s1) hfinT)) hfinC).isPPTOn

end TLS13Certs

/-! ### 4. Uniform `(1^n, d)`-indexed `Noise_XX` PPT reduction certificates -/

/-- Uniform `(1^n, d)`-indexed encoding and primitive-PPT context for a family of `NoiseXXScheme`
instances over a `PrimeOrderGroupFamily` using `Cslib.Crypto.NonceCipher`. Exponents are drawn via
`familySampleExp`. -/
structure NoiseXXEncCtx (F : PrimeOrderGroupFamily)
    {K D CTStatic CTEmpty : HandshakeParam F → Type}
    [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (S : ∀ p : HandshakeParam F,
      NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (K p) (D p) (CTStatic p) (CTEmpty p))
    (St₁ : HandshakeParam F → Type) where
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  hGen : ∀ p, (S p).g = F.generator p.groupParameters
  /-- Encoding of symmetric keys at `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Encoding of handshake digests at `p`. -/
  encD : ∀ p, D p ↪ List Bool
  /-- Encoding of encrypted static-key ciphertexts at `p`. -/
  encS : ∀ p, CTStatic p ↪ List Bool
  /-- Encoding of encrypted empty-payload ciphertexts at `p`. -/
  encE : ∀ p, CTEmpty p ↪ List Bool
  /-- Encoding of KCI adversary phase-1 state at `p`. -/
  encSt₁ : ∀ p, St₁ p ↪ List Bool
  /-- Uniform strict-PPT key sampler on `(1^n, d)`. -/
  hUnifK : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform poly-time `initChainingKey` constant on `(1^n, d)`. -/
  hInitChainingKey : ComputableInPolyTime (fun p => encK p (S p).initChainingKey)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `initHash` constant on `(1^n, d)`. -/
  hInitHash : ComputableInPolyTime (fun p => encD p (S p).initHash)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `hkdf2` on `(1^n, d, (ck, dh))`. -/
  hHkdf2 : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.groupParameters) =>
      let (ck, dh) := x.val
      encProd (encK x.param) (encK x.param) ((S x.param).hkdf2 ck dh))
    (encParamInput F _ (fun p => encProd (encK p) (encGroupElem F p.groupParameters))) encBits
  /-- Uniform poly-time `splitOp` on `(1^n, d, ck)`. -/
  hSplitOp : ComputableInPolyTime
    (fun x : ParamInput F K => encProd (encK x.param) (encK x.param) ((S x.param).splitOp x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × F.Carrier p.groupParameters) =>
      let (h, g) := x.val
      encD x.param ((S x.param).mixHashOp h ((S x.param).encodeGroup g)))
    (encParamInput F _ (fun p => encProd (encD p) (encGroupElem F p.groupParameters))) encBits
  /-- Uniform poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTStatic p) =>
      let (h, c) := x.val
      encD x.param ((S x.param).mixHashOp h ((S x.param).encodeCTStatic c)))
    (encParamInput F _ (fun p => encProd (encD p) (encS p))) encBits
  /-- Uniform poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTEmpty p) =>
      let (h, c) := x.val
      encD x.param ((S x.param).mixHashOp h ((S x.param).encodeCTEmpty c)))
    (encParamInput F _ (fun p => encProd (encD p) (encE p))) encBits
  /-- Uniform poly-time `aeadStatic.encrypt`. -/
  hEncStatic : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.groupParameters × D p × ℕ) =>
      let (k, pt, ad, n) := x.val
      encS x.param ((S x.param).aeadStatic.encrypt k pt ad n))
    (encParamInput F _ (fun p =>
      encAEADNonceIn (encK p) (encGroupElem F p.groupParameters) (encD p)))
    encBits
  /-- Uniform poly-time `aeadStatic.decrypt`. -/
  hDecStatic : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × CTStatic p × D p × ℕ) =>
      let (k, ct, ad, n) := x.val
      encOption (encGroupElem F x.param.groupParameters) ((S x.param).aeadStatic.decrypt k ct ad n))
    (encParamInput F _ (fun p => encAEADNonceIn (encK p) (encS p) (encD p))) encBits
  /-- Uniform poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p × ℕ) =>
      let (k, ad, n) := x.val
      encE x.param ((S x.param).aeadEmpty.encrypt k () ad n))
    (encParamInput F _ (fun p => encProd (encK p) (encProd (encD p) encNat))) encBits
  /-- Uniform poly-time `aeadEmpty.decrypt.isSome`. -/
  hDecEmpty : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × CTEmpty p × D p × ℕ) =>
      let (k, ct, ad, n) := x.val
      ((S x.param).aeadEmpty.decrypt k ct ad n).isSome)
    (encParamInput F _ (fun p => encAEADNonceIn (encK p) (encE p) (encD p))) encBool

section NoiseXXAuxStructs

variable {K D : Type} {q : ℕ}

private structure NoiseXX4Exps (q : ℕ) where
  sI : ZMod q
  sR : ZMod q
  eI : ZMod q
  eR : ZMod q

private enc_structure encNoiseXX4Exps (encExp : ZMod q ↪ List Bool) : NoiseXX4Exps q where
  sI : encExp, sR : encExp, eI : encExp, eR : encExp

private structure NoiseXX3Exps (q : ℕ) where
  sI : ZMod q
  sR : ZMod q
  eR : ZMod q

private enc_structure encNoiseXX3Exps (encExp : ZMod q ↪ List Bool) : NoiseXX3Exps q where
  sI : encExp, sR : encExp, eR : encExp

private enc_structure encNoiseSymmetricState
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    NoiseSymmetricState K D where
  chainingKey : encK, handshakeHash : encD

end NoiseXXAuxStructs

section NoiseXXCerts

variable {F : PrimeOrderGroupFamily}
  {K D CTStatic CTEmpty St₁ : HandshakeParam F → Type}
  [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  {S : ∀ p : HandshakeParam F,
    NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (K p) (D p) (CTStatic p) (CTEmpty p)}
  (ctx : NoiseXXEncCtx F S St₁)

/-- Group-element encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encG (_ : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encGroupElem F p.groupParameters
/-- Scalar encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encExp (_ : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encGroupScalar F p.groupParameters
/-- Key-pair encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encKeyPair (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encProd (ctx.encK p) (ctx.encK p)
/-- Forward-secrecy view encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encFS (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encNoiseXXFSView (ctx.encExp p) (ctx.encG p) (ctx.encK p) (ctx.encD p) (ctx.encS p) (ctx.encE p)
/-- Message-2 encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encM2 (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encNoiseXXMsg2 (ctx.encG p) (ctx.encS p) (ctx.encE p)
/-- Message-3 encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encM3 (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encNoiseXXMsg3 (ctx.encS p) (ctx.encE p)
/-- Parameter-indexed forward-secrecy view `(1^n, d, view)`. -/
abbrev NoiseXXEncCtx.encFSIn (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F
    (fun p => NoiseXXScheme.NoiseXXFSView (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    ctx.encFS
/-- Parameter-indexed key-pair input `(1^n, d, (k₁, k₂))`. -/
abbrev NoiseXXEncCtx.encKeyPairIn (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F (fun p => K p × K p) ctx.encKeyPair
/-- Parameter-indexed KCI phase-1 input `(1^n, d, (S_i, s_r))`. -/
abbrev NoiseXXEncCtx.encKCIPhase1In (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F (fun p => F.Carrier p.groupParameters × ZMod (F.order p.groupParameters))
    (fun p => encProd (ctx.encG p) (ctx.encExp p))
/-- KCI phase-1 output `(eA, st₁)` encoding at `p`. -/
abbrev NoiseXXEncCtx.encKCIPhase1Out (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encProd (ctx.encExp p) (ctx.encSt₁ p)
/-- Parameter-indexed KCI phase-2 input `(1^n, d, (st₁, msg₂))`. -/
abbrev NoiseXXEncCtx.encKCIPhase2In (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F
    (fun p => St₁ p × NoiseXXMsg2 (F.Carrier p.groupParameters) (CTStatic p) (CTEmpty p))
    (fun p => encProd (ctx.encSt₁ p) (ctx.encM2 p))
/-- Parameter-indexed group-element oracle query `(1^n, d, dh)`. -/
abbrev NoiseXXEncCtx.encGroupQueryIn (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F (fun p => F.Carrier p.groupParameters) ctx.encG
/-- Parameter-indexed chaining-key oracle query `(1^n, d, ck)`. -/
abbrev NoiseXXEncCtx.encKeyQueryIn (ctx : NoiseXXEncCtx F S St₁) := encParamInput F K ctx.encK

/-! #### Private `Noise_XX` dependent helpers -/

private abbrev encTr (p : HandshakeParam F) :=
  encNoiseXXTranscript (ctx.encG p) (ctx.encS p) (ctx.encE p)

private noncomputable def noiseXX4Exps (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :
    ProbComp (NoiseXX4Exps (F.order p.groupParameters)) := do
  let sI ← familySampleExp F p.secParam p.groupParameters
  let sR ← familySampleExp F p.secParam p.groupParameters
  let eI ← familySampleExp F p.secParam p.groupParameters
  let eR ← familySampleExp F p.secParam p.groupParameters
  return ⟨sI, sR, eI, eR⟩

private noncomputable def noiseXX3Exps (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :
    ProbComp (NoiseXX3Exps (F.order p.groupParameters)) := do
  let sI ← familySampleExp F p.secParam p.groupParameters
  let sR ← familySampleExp F p.secParam p.groupParameters
  let eR ← familySampleExp F p.secParam p.groupParameters
  return ⟨sI, sR, eR⟩

private theorem computable_noiseGenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encExp (p a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (k a • (S (p a)).g)) enc encBits :=
  (computable_groupGenSmul (computable_param_desc.comp hp) hk).of_enc_eq fun a => by
    rw [ctx.hGen]; rfl

private theorem isPPTOn_noiseXX4Exps (F : PrimeOrderGroupFamily) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encNoiseXX4Exps (encGroupScalar F p.groupParameters) <$> noiseXX4Exps F p) := by
  unfold noiseXX4Exps
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_familySampleExp F) fun s1 hsI => ?_
  refine IsPPTOn.dbind_param s1 (isPPTOn_familySampleExp F) fun s2 hsR => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) (isPPTOn_familySampleExp F) fun s3 heI => ?_
  refine IsPPTOn.dbind_param (s1.comp (s2.comp s3)) (isPPTOn_familySampleExp F) fun s4 heR => ?_
  exact ((computable_encProd_mk (hsI.comp (s2.comp (s3.comp s4)))
    (computable_encProd_mk (hsR.comp (s3.comp s4))
      (computable_encProd_mk (heI.comp s4) heR))).of_enc_eq fun _ => rfl).isPPTOn

private theorem isPPTOn_noiseXX3Exps (F : PrimeOrderGroupFamily) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encNoiseXX3Exps (encGroupScalar F p.groupParameters) <$> noiseXX3Exps F p) := by
  unfold noiseXX3Exps
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_familySampleExp F) fun s1 hsI => ?_
  refine IsPPTOn.dbind_param s1 (isPPTOn_familySampleExp F) fun s2 hsR => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) (isPPTOn_familySampleExp F) fun s3 heR => ?_
  exact ((computable_encProd_mk (hsI.comp (s2.comp s3))
    (computable_encProd_mk (hsR.comp s3) heR)).of_enc_eq fun _ => rfl).isPPTOn

private theorem isPPTOn_noiseUnifKK :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => ctx.encKeyPair p <$> ProbComp.uniform (K p × K p)) := by
  have hPair : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let a ← $ᵗ K p
      let b ← $ᵗ K p
      return ctx.encKeyPair p (a, b)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hUnifK fun s1 ha => ?_
    refine IsPPTOn.dbind_param s1 ctx.hUnifK fun s2 hb => ?_
    exact (computable_encProd_mk (ha.comp s2) hb).isPPTOn
  refine hPair.congr fun p => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_prod]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem computable_noise4Exps_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {e : ∀ a, NoiseXX4Exps (F.order (p a).groupParameters)}
    (h : ComputableInPolyTime (fun a => encNoiseXX4Exps (ctx.encExp (p a)) (e a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sI) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sR) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).eI) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).eR) enc encBits := by
  have h1 := computable_encProd_fst (h.of_enc_eq fun _ => rfl)
  have hr1 := computable_encProd_snd (h.of_enc_eq fun _ => rfl)
  exact ⟨h1, computable_encProd_fst hr1, computable_encProd_fst (computable_encProd_snd hr1),
    computable_encProd_snd (computable_encProd_snd hr1)⟩

private theorem computable_noise3Exps_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {e : ∀ a, NoiseXX3Exps (F.order (p a).groupParameters)}
    (h : ComputableInPolyTime (fun a => encNoiseXX3Exps (ctx.encExp (p a)) (e a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sI) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sR) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).eR) enc encBits := by
  have h1 := computable_encProd_fst (h.of_enc_eq fun _ => rfl)
  have hr1 := computable_encProd_snd (h.of_enc_eq fun _ => rfl)
  exact ⟨h1, computable_encProd_fst hr1, computable_encProd_snd hr1⟩

private theorem computable_noiseAEADStep {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {kS kE : ∀ a, K (p a)} {s : ∀ a, ZMod (F.order (p a).groupParameters)}
    {hIn : ∀ a, D (p a)} (nonce : ℕ)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hkS : ComputableInPolyTime (fun a => ctx.encK (p a) (kS a)) enc encBits)
    (hs : ComputableInPolyTime (fun a => ctx.encExp (p a) (s a)) enc encBits)
    (hhIn : ComputableInPolyTime (fun a => ctx.encD (p a) (hIn a)) enc encBits)
    (hkE : ComputableInPolyTime (fun a => ctx.encK (p a) (kE a)) enc encBits) :
    let ctS a := (S (p a)).aeadStatic.encrypt (kS a) (s a • (S (p a)).g) (hIn a) nonce
    let hMid a := (S (p a)).mixHashOp (hIn a) ((S (p a)).encodeCTStatic (ctS a))
    let ctE a := (S (p a)).aeadEmpty.encrypt (kE a) () (hMid a) 0
    let hOut a := (S (p a)).mixHashOp (hMid a) ((S (p a)).encodeCTEmpty (ctE a))
    ComputableInPolyTime (fun a => ctx.encS (p a) (ctS a)) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encE (p a) (ctE a)) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encD (p a) (hOut a)) enc encBits := by
  have hctS := ctx.hEncStatic.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hkS (computable_encProd_mk (computable_noiseGenSmul ctx hp hs)
      (computable_encProd_mk hhIn (ComputableInPolyTime.const (encNat nonce))))))
  have hMid := ctx.hMixHashS.comp (computable_encParamInput_mk hp (computable_encProd_mk hhIn hctS))
  have hctE := ctx.hEncEmpty.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hkE
      (computable_encProd_mk hMid (ComputableInPolyTime.const (encNat 0)))))
  have hOut := ctx.hMixHashE.comp (computable_encParamInput_mk hp (computable_encProd_mk hMid hctE))
  exact ⟨hctS, hctE, hOut⟩

private theorem computable_noiseBuildFromSE {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eIPub eRPub : ∀ a, F.Carrier (p a).groupParameters}
    {kEE kES ckSE kSE : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => ctx.encG (p a) (eIPub a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits)
    (hkEE : ComputableInPolyTime (fun a => ctx.encK (p a) (kEE a)) enc encBits)
    (hkES : ComputableInPolyTime (fun a => ctx.encK (p a) (kES a)) enc encBits)
    (hckSE : ComputableInPolyTime (fun a => ctx.encK (p a) (ckSE a)) enc encBits)
    (hkSE : ComputableInPolyTime (fun a => ctx.encK (p a) (kSE a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a)))
        ((S (p a)).buildFromSE (sI a) (sR a) (eIPub a) (eRPub a) (kEE a) (kES a) (ckSE a) (kSE a)))
      enc encBits := by
  have h₁ := ctx.hMixHashG.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (ctx.hInitHash.comp hp) heI))
  have h₂ := ctx.hMixHashG.comp (computable_encParamInput_mk hp (computable_encProd_mk h₁ heR))
  obtain ⟨hctSR, hctP₂, h₆⟩ := computable_noiseAEADStep ctx 0 hp hkEE hsR h₂ hkES
  obtain ⟨hctSI, hctP₃, h₉⟩ := computable_noiseAEADStep ctx 1 hp hkES hsI h₆ hkSE
  have hkeys := ctx.hSplitOp.comp (computable_encParamInput_mk hp hckSE)
  have htr := (computable_encProd_mk heI (computable_encProd_mk
    (computable_encProd_mk heR (computable_encProd_mk hctSR hctP₂))
    (computable_encProd_mk hctSI hctP₃))).of_enc_eq fun _ => rfl
  exact (computable_encProd_mk htr (computable_encProd_mk h₉ hkeys)).of_enc_eq fun _ => rfl

private theorem computable_noiseBuildFromES {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eIPub eRPub : ∀ a, F.Carrier (p a).groupParameters}
    {kEE ckES kES : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => ctx.encG (p a) (eIPub a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits)
    (hkEE : ComputableInPolyTime (fun a => ctx.encK (p a) (kEE a)) enc encBits)
    (hckES : ComputableInPolyTime (fun a => ctx.encK (p a) (ckES a)) enc encBits)
    (hkES : ComputableInPolyTime (fun a => ctx.encK (p a) (kES a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a)))
        ((S (p a)).buildFromES (sI a) (sR a) (eIPub a) (eRPub a) (kEE a) (ckES a) (kES a)))
      enc encBits := by
  have hse := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hckES (computable_groupSmul (computable_param_desc.comp hp) hsI heR)))
  exact (computable_noiseBuildFromSE ctx hp hsI hsR heI heR hkEE hkES
    (computable_encProd_fst hse) (computable_encProd_snd hse)).of_enc_eq fun _ => rfl

private theorem computable_noiseBuildFromEE {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eIPub eRPub : ∀ a, F.Carrier (p a).groupParameters}
    {ckEE kEE : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => ctx.encG (p a) (eIPub a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits)
    (hckEE : ComputableInPolyTime (fun a => ctx.encK (p a) (ckEE a)) enc encBits)
    (hkEE : ComputableInPolyTime (fun a => ctx.encK (p a) (kEE a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a)))
        ((S (p a)).buildFromEE (sI a) (sR a) (eIPub a) (eRPub a) (ckEE a) (kEE a)))
      enc encBits := by
  have hes := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (computable_encProd_mk hckEE (computable_groupSmul (computable_param_desc.comp hp) hsR heI)))
  exact (computable_noiseBuildFromES ctx hp hsI hsR heI heR hkEE
    (computable_encProd_fst hes) (computable_encProd_snd hes)).of_enc_eq fun _ => rfl

private theorem computable_resp1FromScalar {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sR eA : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eRPub : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heA : ComputableInPolyTime (fun a => ctx.encExp (p a) (eA a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (ctx.encM2 (p a))
        (encProd (encNoiseSymmetricState (ctx.encK (p a)) (ctx.encD (p a))) (ctx.encK (p a)))
        ((S (p a)).resp1FromScalar (sR a) (eA a) (eRPub a))) enc encBits := by
  have heAPub := computable_noiseGenSmul ctx hp heA
  have h₁ := ctx.hMixHashG.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (ctx.hInitHash.comp hp) heAPub))
  have h₂ := ctx.hMixHashG.comp (computable_encParamInput_mk hp (computable_encProd_mk h₁ heR))
  have hee := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (ctx.hInitChainingKey.comp hp)
      (computable_groupSmul (computable_param_desc.comp hp) heA heR)))
  have hctSR := ctx.hEncStatic.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (computable_encProd_snd hee)
      (computable_encProd_mk (computable_noiseGenSmul ctx hp hsR)
        (computable_encProd_mk h₂ (ComputableInPolyTime.const (encNat 0))))))
  have h₄ := ctx.hMixHashS.comp (computable_encParamInput_mk hp (computable_encProd_mk h₂ hctSR))
  have hes := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (computable_encProd_fst hee)
      (computable_groupSmul (computable_param_desc.comp hp) hsR heAPub)))
  have hctP₂ := ctx.hEncEmpty.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (computable_encProd_snd hes)
      (computable_encProd_mk h₄ (ComputableInPolyTime.const (encNat 0)))))
  have h₆ := ctx.hMixHashE.comp (computable_encParamInput_mk hp (computable_encProd_mk h₄ hctP₂))
  have hm2 := (computable_encProd_mk heR (computable_encProd_mk hctSR hctP₂)).of_enc_eq fun _ => rfl
  have hst := (computable_encProd_mk (computable_encProd_fst hes) h₆).of_enc_eq fun _ => rfl
  exact (computable_encProd_mk hm2
    (computable_encProd_mk hst (computable_encProd_snd hes))).of_enc_eq fun _ => rfl

private theorem computable_noiseStaticDecMatch [∀ d, DecidableEq (F.Carrier d)]
    {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {kES : ∀ a, K (p a)} {ctS : ∀ a, CTStatic (p a)} {h6 : ∀ a, D (p a)}
    {sIPub : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hkES : ComputableInPolyTime (fun a => ctx.encK (p a) (kES a)) enc encBits)
    (hctS : ComputableInPolyTime (fun a => ctx.encS (p a) (ctS a)) enc encBits)
    (hh6 : ComputableInPolyTime (fun a => ctx.encD (p a) (h6 a)) enc encBits)
    (hsI : ComputableInPolyTime (fun a => ctx.encG (p a) (sIPub a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      decide ((S (p a)).aeadStatic.decrypt (kES a) (ctS a) (h6 a) 1 = some (sIPub a)))
      enc encBool :=
  computable_decide_eq_of_enc
    (ctx.hDecStatic.comp (computable_encParamInput_mk hp
      (computable_encProd_mk hkES (computable_encProd_mk hctS
        (computable_encProd_mk hh6 (ComputableInPolyTime.const (encNat 1)))))))
    (computable_encOption_some hsI)

private theorem computable_noiseFSView {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {tr : ∀ a, NoiseXXTranscript (F.Carrier (p a).groupParameters)
      (CTStatic (p a)) (CTEmpty (p a))}
    {h : ∀ a, D (p a)} {keys : ∀ a, K (p a) × K (p a)}
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (htr : ComputableInPolyTime (fun a => encTr ctx (p a) (tr a)) enc encBits)
    (hh : ComputableInPolyTime (fun a => ctx.encD (p a) (h a)) enc encBits)
    (hkeys : ComputableInPolyTime (fun a => ctx.encKeyPair (p a) (keys a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encFS (p a) ⟨sI a, sR a, tr a, h a, keys a⟩) enc encBits :=
  (computable_encProd_mk hsI (computable_encProd_mk hsR
    (computable_encProd_mk htr (computable_encProd_mk hh hkeys)))).of_enc_eq fun _ => rfl

private theorem isPPTOn_noiseFinishFS {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {built : ∀ a, NoiseXXTranscript (F.Carrier (p a).groupParameters)
      (CTStatic (p a)) (CTEmpty (p a)) × D (p a) × K (p a) × K (p a)}
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val))
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (hbuilt : ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a))) (built a))
      enc encBits) (ideal : Bool) :
    IsPPTOn enc encBool (fun a =>
      let (tr, h, keys) := built a
      if ideal then ($ᵗ (K (p a) × K (p a))) >>= fun kRand => A (p a) ⟨sI a, sR a, tr, h, kRand⟩
      else A (p a) ⟨sI a, sR a, tr, h, keys⟩) := by
  have htr := computable_encProd_fst hbuilt
  have hh := computable_encProd_fst (computable_encProd_snd hbuilt)
  have hkeys := computable_encProd_snd (computable_encProd_snd hbuilt)
  cases ideal with
  | false =>
    exact hA.preprocess (computable_encParamInput_mk hp
      (computable_noiseFSView ctx hsI hsR htr hh hkeys))
  | true =>
    refine IsPPTOn.dbind_param hp (isPPTOn_noiseUnifKK ctx) fun s1 hkRand => ?_
    exact hA.preprocess (computable_encParamInput_mk (hp.comp s1)
      (computable_noiseFSView ctx (hsI.comp s1) (hsR.comp s1) (htr.comp s1) (hh.comp s1) hkRand))

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `noiseXXFSToDDH`** (both real and ideal
branches), directly discharging `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_noiseXXFSToDDH
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (fun n d X Y Z =>
      (S ⟨n, d⟩).noiseXXFSToDDH (familySampleExp F n d) (A ⟨n, d⟩) ideal X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).noiseXXFSToDDH
      (familySampleExp F x.secParam x.groupParameters) (A ⟨x.secParam, x.groupParameters⟩)
      ideal x.leftPublic x.rightPublic x.candidateShared
  have hp0 := computable_ddhInput_param F
  unfold NoiseXXScheme.noiseXXFSToDDH
  refine IsPPTOn.dbind_param hp0 (isPPTOn_familySampleExp F) fun s1 hsI => ?_
  refine IsPPTOn.dbind_param (hp0.comp s1) (isPPTOn_familySampleExp F) fun s2 hsR => ?_
  have hddh := s1.comp s2
  have hp := hp0.comp hddh
  have hX := F.encDDHInput_leftPublic_polyTime hddh
  have hY := F.encDDHInput_rightPublic_polyTime hddh
  have hZ := F.encDDHInput_candidateShared_polyTime hddh
  have hee := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (computable_encProd_mk (ctx.hInitChainingKey.comp hp) hZ))
  exact isPPTOn_noiseFinishFS ctx A hA hp (hsI.comp s2) hsR
    (computable_noiseBuildFromEE ctx hp (hsI.comp s2) hsR hX hY
      (computable_encProd_fst hee) (computable_encProd_snd hee)) ideal

/-- **Asymptotic DDH corollary for `noiseXXFSToDDH`**. -/
theorem negligible_noiseXXFSToDDH_of_ddh {setup : ℕ → PMF F.Desc} (hddh : F.DDH setup)
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool) :
    Negligible fun n => Game.advantage
      (F.ddhRealGame setup (fun n d X Y Z =>
        (S ⟨n, d⟩).noiseXXFSToDDH (familySampleExp F n d) (A ⟨n, d⟩) ideal X Y Z) n)
      (F.ddhRandomGame setup (fun n d X Y Z =>
        (S ⟨n, d⟩).noiseXXFSToDDH (familySampleExp F n d) (A ⟨n, d⟩) ideal X Y Z) n) :=
  hddh _ (isPPT_noiseXXFSToDDH ctx A hA ideal)

/-- **Uniform `(1^n, d)` strict-PPT certificate for `noiseXXFSToEeKDF`** (both real and ideal
branches). -/
theorem isPPTOn_noiseXXFSToEeKDF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool) :
    IsPPTOn ctx.encKeyPairIn encBool (fun x =>
      (S x.param).noiseXXFSToEeKDF
        (familySampleExp F x.param.secParam x.param.groupParameters) (A x.param) ideal x.val) := by
  have hProg : IsPPTOn ctx.encKeyPairIn encBool (fun x => do
      let e ← noiseXX4Exps F x.param
      let (tr, h, keys) := (S x.param).buildFromEE e.sI e.sR
        (e.eI • (S x.param).g) (e.eR • (S x.param).g) x.val.1 x.val.2
      if ideal then
        ($ᵗ (K x.param × K x.param)) >>= fun kRand => A x.param ⟨e.sI, e.sR, tr, h, kRand⟩
      else A x.param ⟨e.sI, e.sR, tr, h, keys⟩) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_noiseXX4Exps F) fun s1 hexps => ?_
    have hp := (sparam (F := F) (encV := ctx.encKeyPair)).comp s1
    have hv := (computable_paramInput_val (F := F) (encV := ctx.encKeyPair)).comp s1
    obtain ⟨hsI, hsR, heI, heR⟩ := computable_noise4Exps_fields ctx hexps
    exact isPPTOn_noiseFinishFS ctx A hA hp hsI hsR
      (computable_noiseBuildFromEE ctx hp hsI hsR
        (computable_noiseGenSmul ctx hp heI) (computable_noiseGenSmul ctx hp heR)
        (computable_encProd_fst hv) (computable_encProd_snd hv)) ideal
  refine hProg.congr fun _ => ?_
  simp only [NoiseXXScheme.noiseXXFSToEeKDF, noiseXX4Exps, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `noiseXXFSToEsPRF`** (both real and
ideal branches) via `Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_noiseXXFSToEsPRF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (F.Carrier p.groupParameters) fun _ => K p × K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encGroupQueryIn (encProd opEncoding encBits))
    (decKK : ∀ p, List Bool → K p × K p)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decKK p)
        ((S p).noiseXXFSToEsPRF (familySampleExp F p.secParam p.groupParameters) (A p) ideal)) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decKK hDecKK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let e ← ProbOracleComp.sample (noiseXX4Exps F p)
      let kEE ← ProbOracleComp.sample ($ᵗ K p)
      let (ckES, kES) ← (c p).queryWord (fun _ => maxReply p) (fun _ => decKK p)
        (e.sR • (e.eI • (S p).g))
      let (tr, h, keys) := (S p).buildFromES e.sI e.sR (e.eI • (S p).g) (e.eR • (S p).g)
        kEE ckES kES
      ProbOracleComp.sample
        (if ideal then ($ᵗ (K p × K p)) >>= fun kRand => A p ⟨e.sI, e.sR, tr, h, kRand⟩
         else A p ⟨e.sI, e.sR, tr, h, keys⟩)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_noiseXX4Exps F)
      fun s1 hexps => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hkEE => ?_
    have hp1 := s1.comp s2
    obtain ⟨_, hsR1, heI1, _⟩ := computable_noise4Exps_fields ctx (hexps.comp s2)
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp1
      (computable_groupSmul (computable_param_desc.comp hp1) hsR1
        (computable_noiseGenSmul ctx hp1 heI1)))) fun s3 hes => ?_
    have hp2 := hp1.comp s3
    obtain ⟨hsI, hsR, heI, heR⟩ := computable_noise4Exps_fields ctx (hexps.comp (s2.comp s3))
    exact (isPPTOn_noiseFinishFS ctx A hA hp2 hsI hsR
      (computable_noiseBuildFromES ctx hp2 hsI hsR
        (computable_noiseGenSmul ctx hp2 heI) (computable_noiseGenSmul ctx hp2 heR)
        (hkEE.comp s3) (computable_encProd_fst hes)
        (computable_encProd_snd hes)) ideal).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  cases ideal <;>
    simp only [NoiseXXScheme.noiseXXFSToEsPRF, noiseXX4Exps, Bool.false_eq_true, ↓reduceIte,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `noiseXXFSToSePRF`** (both real and
ideal branches) via `Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_noiseXXFSToSePRF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (F.Carrier p.groupParameters) fun _ => K p × K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encGroupQueryIn (encProd opEncoding encBits))
    (decKK : ∀ p, List Bool → K p × K p)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decKK p)
        ((S p).noiseXXFSToSePRF (familySampleExp F p.secParam p.groupParameters) (A p) ideal)) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decKK hDecKK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let e ← ProbOracleComp.sample (noiseXX4Exps F p)
      let kEE ← ProbOracleComp.sample ($ᵗ K p)
      let kES ← ProbOracleComp.sample ($ᵗ K p)
      let (ckSE, kSE) ← (c p).queryWord (fun _ => maxReply p) (fun _ => decKK p)
        (e.sI • (e.eR • (S p).g))
      let (tr, h, keys) := (S p).buildFromSE e.sI e.sR (e.eI • (S p).g) (e.eR • (S p).g)
        kEE kES ckSE kSE
      ProbOracleComp.sample
        (if ideal then ($ᵗ (K p × K p)) >>= fun kRand => A p ⟨e.sI, e.sR, tr, h, kRand⟩
         else A p ⟨e.sI, e.sR, tr, h, keys⟩)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_noiseXX4Exps F)
      fun s1 hexps => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hkEE => ?_
    refine IsOraclePPTOn.dsample_param (s1.comp s2) ctx.hUnifK fun s3 hkES => ?_
    have hp1 := s1.comp (s2.comp s3)
    obtain ⟨hsI1, _, _, heR1⟩ := computable_noise4Exps_fields ctx (hexps.comp (s2.comp s3))
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp1
      (computable_groupSmul (computable_param_desc.comp hp1) hsI1
        (computable_noiseGenSmul ctx hp1 heR1)))) fun s4 hse => ?_
    have hp2 := hp1.comp s4
    obtain ⟨hsI, hsR, heI, heR⟩ :=
      computable_noise4Exps_fields ctx (hexps.comp (s2.comp (s3.comp s4)))
    exact (isPPTOn_noiseFinishFS ctx A hA hp2 hsI hsR
      (computable_noiseBuildFromSE ctx hp2 hsI hsR
        (computable_noiseGenSmul ctx hp2 heI) (computable_noiseGenSmul ctx hp2 heR)
        (hkEE.comp (s3.comp s4)) (hkES.comp s4) (computable_encProd_fst hse)
        (computable_encProd_snd hse)) ideal).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  cases ideal <;>
    simp only [NoiseXXScheme.noiseXXFSToSePRF, noiseXX4Exps, Bool.false_eq_true, ↓reduceIte,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `noiseXXFSToSplitKDF`**. -/
theorem isPPTOn_noiseXXFSToSplitKDF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) :
    IsPPTOn ctx.encKeyPairIn encBool (fun x =>
      (S x.param).noiseXXFSToSplitKDF
        (familySampleExp F x.param.secParam x.param.groupParameters) (A x.param) x.val) := by
  have hProg : IsPPTOn ctx.encKeyPairIn encBool (fun x => do
      let e ← noiseXX4Exps F x.param
      let kEE ← $ᵗ K x.param
      let kES ← $ᵗ K x.param
      let kSE ← $ᵗ K x.param
      let (tr, h, _) := (S x.param).buildFromSE e.sI e.sR
        (e.eI • (S x.param).g) (e.eR • (S x.param).g) kEE kES (S x.param).initChainingKey kSE
      A x.param ⟨e.sI, e.sR, tr, h, x.val⟩) := by
    have hp0 := sparam (F := F) (encV := ctx.encKeyPair)
    have hv0 := computable_paramInput_val (F := F) (encV := ctx.encKeyPair)
    refine IsPPTOn.dbind_param hp0 (isPPTOn_noiseXX4Exps F) fun s1 hexps => ?_
    refine IsPPTOn.dbind_param (hp0.comp s1) ctx.hUnifK fun s2 hkEE => ?_
    refine IsPPTOn.dbind_param (hp0.comp (s1.comp s2)) ctx.hUnifK fun s3 hkES => ?_
    refine IsPPTOn.dbind_param (hp0.comp (s1.comp (s2.comp s3))) ctx.hUnifK fun s4 hkSE => ?_
    have hbase := s1.comp (s2.comp (s3.comp s4))
    have hp := hp0.comp hbase
    obtain ⟨hsI, hsR, heI, heR⟩ :=
      computable_noise4Exps_fields ctx (hexps.comp (s2.comp (s3.comp s4)))
    have hbuilt := computable_noiseBuildFromSE ctx hp hsI hsR
      (computable_noiseGenSmul ctx hp heI) (computable_noiseGenSmul ctx hp heR)
      (hkEE.comp (s3.comp s4)) (hkES.comp s4) (ctx.hInitChainingKey.comp hp) hkSE
    have hview := computable_noiseFSView ctx hsI hsR (computable_encProd_fst hbuilt)
      (computable_encProd_fst (computable_encProd_snd hbuilt)) (hv0.comp hbase)
    exact hA.preprocess (computable_encParamInput_mk hp hview)
  refine hProg.congr fun _ => ?_
  simp only [NoiseXXScheme.noiseXXFSToSplitKDF, noiseXX4Exps, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `noiseXXKCIToDDH`**, directly discharging
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_noiseXXKCIToDDH [∀ d, DecidableEq (F.Carrier d)]
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
      (fun n d X Y Z => (S ⟨n, d⟩).noiseXXKCIToDDH (familySampleExp F n d) (A ⟨n, d⟩) X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).noiseXXKCIToDDH
      (familySampleExp F x.secParam x.groupParameters) (A ⟨x.secParam, x.groupParameters⟩)
      x.leftPublic x.rightPublic x.candidateShared
  have hProg : IsPPTOn F.encDDHInput encBool fun x => do
      let p : HandshakeParam F := ⟨x.secParam, x.groupParameters⟩
      let sR ← familySampleExp F x.secParam x.groupParameters
      let (eA, st₁) ← (A p).phase1 x.leftPublic sR
      let (msg₂, st₆, kES) := (S p).resp1FromScalar sR eA x.rightPublic
      let msg₃ ← (A p).phase2 st₁ msg₂
      let st₇ := (S p).mixHash st₆ ((S p).encodeCTStatic msg₃.encStatic)
      let (_, kSE) := (S p).mixKey st₇ x.candidateShared
      return decide ((S p).aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 =
          some x.leftPublic) &&
        ((S p).aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome := by
    have hp0 := computable_ddhInput_param F
    refine IsPPTOn.dbind_param hp0 (isPPTOn_familySampleExp F) fun s1 hsR1 => ?_
    have hp1 := hp0.comp s1
    refine IsPPTOn.dbind (hP1.preprocess (computable_encParamInput_mk hp1
      (computable_encProd_mk (F.encDDHInput_leftPublic_polyTime s1) hsR1))) fun s2 hv2 => ?_
    have hp2 := hp1.comp s2
    have hresp2 := computable_resp1FromScalar ctx hp2 (hsR1.comp s2)
      (computable_encProd_fst hv2) (F.encDDHInput_rightPublic_polyTime (s1.comp s2))
    refine IsPPTOn.dbind (hP2.preprocess (computable_encParamInput_mk hp2
      (computable_encProd_mk (computable_encProd_snd hv2) (computable_encProd_fst hresp2))))
      fun s3 hm3 => ?_
    have hddh := s1.comp (s2.comp s3)
    have hp3 := hp0.comp hddh
    have hresp3 := hresp2.comp s3
    have hst₆ := computable_encProd_fst (computable_encProd_snd hresp3)
    have hck₆ := computable_encProd_fst (hst₆.of_enc_eq fun _ => rfl)
    have hh₆ := computable_encProd_snd (hst₆.of_enc_eq fun _ => rfl)
    have hctS := computable_encProd_fst (hm3.of_enc_eq fun _ => rfl)
    have hctE := computable_encProd_snd (hm3.of_enc_eq fun _ => rfl)
    have hmatch := computable_noiseStaticDecMatch ctx hp3
      (computable_encProd_snd (computable_encProd_snd hresp3)) hctS hh₆
      (F.encDDHInput_leftPublic_polyTime hddh)
    have hh₇ := ctx.hMixHashS.comp
      (computable_encParamInput_mk hp3 (computable_encProd_mk hh₆ hctS))
    have hkSE := computable_encProd_snd (ctx.hHkdf2.comp (computable_encParamInput_mk hp3
      (computable_encProd_mk hck₆ (F.encDDHInput_candidateShared_polyTime hddh))))
    have hdecE := ctx.hDecEmpty.comp (computable_encParamInput_mk hp3
      (computable_encProd_mk hkSE (computable_encProd_mk hctE
        (computable_encProd_mk hh₇ (ComputableInPolyTime.const (encNat 0))))))
    exact ((ComputableInPolyTime.bool_and' hmatch hdecE).of_enc_eq fun _ => rfl).isPPTOn
  refine hProg.congr fun x => ?_
  simp only [NoiseXXScheme.noiseXXKCIToDDH, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun msg₃ => ?_)))
  cases (S ⟨x.secParam, x.groupParameters⟩).aeadStatic.decrypt _ msg₃.encStatic _ 1 with
  | none => simp only [reduceCtorEq, decide_false, Bool.false_and]
  | some sIPub =>
    by_cases h : sIPub = x.leftPublic
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, decide_true, Bool.true_and]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq, decide_false,
        Bool.false_and]

/-- **Asymptotic DDH corollary for `noiseXXKCIToDDH`**. -/
theorem negligible_noiseXXKCIToDDH_of_ddh {setup : ℕ → PMF F.Desc} (hddh : F.DDH setup)
    [∀ d, DecidableEq (F.Carrier d)]
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    Negligible fun n => Game.advantage
      (F.ddhRealGame setup
        (fun n d X Y Z => (S ⟨n, d⟩).noiseXXKCIToDDH (familySampleExp F n d) (A ⟨n, d⟩) X Y Z) n)
      (F.ddhRandomGame setup
        (fun n d X Y Z => (S ⟨n, d⟩).noiseXXKCIToDDH (familySampleExp F n d) (A ⟨n, d⟩) X Y Z) n) :=
  hddh _ (isPPT_noiseXXKCIToDDH ctx A hP1 hP2)

private noncomputable def noiseXXKCIPrefix
    (S : ∀ p : HandshakeParam F,
      NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (K p) (D p) (CTStatic p) (CTEmpty p))
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) ×
      NoiseSymmetricState (K p) (D p) × K p × NoiseXXMsg3 (CTStatic p) (CTEmpty p)) := do
  let e ← noiseXX3Exps F p
  let (eA, st₁) ← (A p).phase1 (e.sI • (S p).g) e.sR
  let (msg₂, st₆, kES) := (S p).resp1FromScalar e.sR eA (e.eR • (S p).g)
  let msg₃ ← (A p).phase2 st₁ msg₂
  return (e.sI, st₆, kES, msg₃)

private theorem isPPTOn_noiseXXKCIPrefix
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encExp p) (encProd (encNoiseSymmetricState (ctx.encK p) (ctx.encD p))
        (encProd (ctx.encK p) (ctx.encM3 p))) <$> noiseXXKCIPrefix S A p) := by
  unfold noiseXXKCIPrefix
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_noiseXX3Exps F) fun s1 hexps => ?_
  obtain ⟨hsI1, hsR1, heR1⟩ := computable_noise3Exps_fields ctx hexps
  refine IsPPTOn.dbind (hP1.preprocess (computable_encParamInput_mk s1
    (computable_encProd_mk (computable_noiseGenSmul ctx s1 hsI1) hsR1))) fun s2 hv2 => ?_
  have hp2 := s1.comp s2
  have hresp2 := computable_resp1FromScalar ctx hp2 (hsR1.comp s2)
    (computable_encProd_fst hv2) (computable_noiseGenSmul ctx hp2 (heR1.comp s2))
  refine IsPPTOn.dbind (hP2.preprocess (computable_encParamInput_mk hp2
    (computable_encProd_mk (computable_encProd_snd hv2) (computable_encProd_fst hresp2))))
    fun s3 hm3 => ?_
  have hr3 := computable_encProd_snd (hresp2.comp s3)
  exact (computable_encProd_mk (hsI1.comp (s2.comp s3)) (computable_encProd_mk
    (computable_encProd_fst hr3) (computable_encProd_mk (computable_encProd_snd hr3) hm3))).isPPTOn

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `noiseXXKCIToDualPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_noiseXXKCIToDualPRF [∀ d, DecidableEq (F.Carrier d)]
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (K p) fun _ => K p × K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encKeyQueryIn (encProd opEncoding encBits))
    (decKK : ∀ p, List Bool → K p × K p)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decKK p)
        ((S p).noiseXXKCIToDualPRF (familySampleExp F p.secParam p.groupParameters) (A p))) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decKK hDecKK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let (sI, st₆, kES, msg₃) ← ProbOracleComp.sample (noiseXXKCIPrefix S A p)
      if decide ((S p).aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 =
          some (sI • (S p).g)) then
        let st₇ := (S p).mixHash st₆ ((S p).encodeCTStatic msg₃.encStatic)
        let (_, kSE) ← (c p).queryWord (fun _ => maxReply p) (fun _ => decKK p) st₇.chainingKey
        return ((S p).aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome
      else return false) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id'
      (isPPTOn_noiseXXKCIPrefix ctx A hP1 hP2) fun s1 hpre => ?_
    have hsI := computable_encProd_fst hpre
    have hr1 := computable_encProd_snd hpre
    have hst₆ := computable_encProd_fst hr1
    have hck₆ := computable_encProd_fst (hst₆.of_enc_eq fun _ => rfl)
    have hh₆ := computable_encProd_snd (hst₆.of_enc_eq fun _ => rfl)
    have hkES := computable_encProd_fst (computable_encProd_snd hr1)
    have hm3 := computable_encProd_snd (computable_encProd_snd hr1)
    have hctS := computable_encProd_fst (hm3.of_enc_eq fun _ => rfl)
    have hctE := computable_encProd_snd (hm3.of_enc_eq fun _ => rfl)
    have hcond := computable_noiseStaticDecMatch ctx s1 hkES hctS hh₆
      (computable_noiseGenSmul ctx s1 hsI)
    refine IsOraclePPTOn.cond hcond ?_ (ComputableInPolyTime.const false).isOraclePPTOn
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk s1 hck₆))
      fun s2 hse => ?_
    have hp2 := s1.comp s2
    have hh₇ := ctx.hMixHashS.comp (computable_encParamInput_mk hp2
      (computable_encProd_mk (hh₆.comp s2) (hctS.comp s2)))
    exact (ctx.hDecEmpty.comp (computable_encParamInput_mk hp2
      (computable_encProd_mk (computable_encProd_snd hse)
        (computable_encProd_mk (hctE.comp s2)
          (computable_encProd_mk hh₇ (ComputableInPolyTime.const (encNat 0))))))).isOraclePPTOn
  refine hProg.congr fun p State oracle s =>
    congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  simp only [NoiseXXScheme.noiseXXKCIToDualPRF, noiseXXKCIPrefix, noiseXX3Exps,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  refine congrArg (Bind.bind _) (funext fun sI => congrArg (Bind.bind _) (funext fun _ =>
    congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun msg₃ => ?_)))))
  cases (S p).aeadStatic.decrypt _ msg₃.encStatic _ 1 with
  | none => rfl
  | some sIPub =>
    by_cases h : sIPub = sI • (S p).g
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, OracleCodec.toWord_bind,
        OracleCodec.toWord_query, OracleCodec.toWord_pure, decide_true]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, OracleCodec.toWord_pure,
        Option.some.injEq, decide_false, Bool.false_eq_true]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `noiseXXKCIToAEADForge`**. -/
theorem isPPTOn_noiseXXKCIToAEADForge
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encD p) (ctx.encE p) <$>
        (S p).noiseXXKCIToAEADForge (familySampleExp F p.secParam p.groupParameters) (A p)) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (_, st₆, _, msg₃) ← noiseXXKCIPrefix S A p
      let st₇ := (S p).mixHash st₆ ((S p).encodeCTStatic msg₃.encStatic)
      return encProd (ctx.encD p) (ctx.encE p) (st₇.handshakeHash, msg₃.encPayload)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id'
      (isPPTOn_noiseXXKCIPrefix ctx A hP1 hP2) fun s1 hpre => ?_
    have hr1 := computable_encProd_snd hpre
    have hh₆ := computable_encProd_snd ((computable_encProd_fst hr1).of_enc_eq fun _ => rfl)
    have hm3 := computable_encProd_snd (computable_encProd_snd hr1)
    have hctS := computable_encProd_fst (hm3.of_enc_eq fun _ => rfl)
    have hctE := computable_encProd_snd (hm3.of_enc_eq fun _ => rfl)
    have hh₇ := ctx.hMixHashS.comp
      (computable_encParamInput_mk s1 (computable_encProd_mk hh₆ hctS))
    exact (computable_encProd_mk hh₇ hctE).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [NoiseXXScheme.noiseXXKCIToAEADForge, noiseXXKCIPrefix, noiseXX3Exps,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map]

end NoiseXXCerts

/-! ### 5. Growing-parameter `schnorrGroups` positive and negative/boundary witnesses -/

section SchnorrWitness

private abbrev SchnorrParam := HandshakeParam schnorrGroups

private def bitStringXor {n : ℕ} (a b : BitString n) : BitString n :=
  fun i => xor (a i) (b i)

private def bitStringNot {n : ℕ} (a : BitString n) : BitString n :=
  fun i => !(a i)

private def schnorrEncBytes {α : Type} (enc : α ↪ List Bool) (a : α) : List Byte :=
  let bs := enc a
  (bitsToFixedBytesBE (bs.length / 8 + 1)
    (bs ++ true :: List.replicate (7 - bs.length % 8) false)).toList

private theorem length_schnorrEncBytes {α : Type} (enc : α ↪ List Bool) (a : α) :
    (schnorrEncBytes enc a).length = (enc a).length / 8 + 1 :=
  FixedBytes.length_toList _

private theorem encByteList_schnorrEncBytes {α : Type} (enc : α ↪ List Bool) (a : α) :
    encByteList (schnorrEncBytes enc a) =
      enc a ++ true :: List.replicate (7 - (enc a).length % 8) false := by
  have hlen : (enc a ++ true :: List.replicate (7 - (enc a).length % 8) false).length =
      8 * ((enc a).length / 8 + 1) := by
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  rw [schnorrEncBytes, encByteList_toList, encFixedBytes_apply,
    bytesToBitsBE_bitsToFixedBytesBE ((enc a).length / 8 + 1) _ hlen]

private theorem schnorrEncBytes_injective {α : Type} (enc : α ↪ List Bool) :
    Function.Injective (schnorrEncBytes enc) := by
  intro a b h
  have hbits := congrArg encByteList h
  rw [encByteList_schnorrEncBytes, encByteList_schnorrEncBytes] at hbits
  have hrev := congrArg List.reverse hbits
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append] at hrev
  have hdrop : ∀ (k : ℕ) (xs : List Bool),
      (List.replicate k false ++ true :: xs).dropWhile (· == false) = true :: xs := by
    intro k xs
    induction k with
    | zero => rfl
    | succ k ih => simpa only [List.replicate_succ, List.cons_append, List.dropWhile_cons,
        beq_self_eq_true, ↓reduceIte] using ih
  have htail := congrArg (List.dropWhile (· == false)) hrev
  rw [hdrop, hdrop] at htail
  exact enc.injective (List.reverse_injective (List.cons.inj htail).2)

private theorem computable_schnorrEncBytes {α : Type} {enc : α ↪ List Bool}
    {β : α → Type} {encB : ∀ a, β a ↪ List Bool} {f : ∀ a, β a}
    (hf : ComputableInPolyTime (fun a => encB a (f a)) enc encBits) :
    ComputableInPolyTime (fun a => schnorrEncBytes (encB a) (f a)) enc encByteList := by
  have hlen : ComputableInPolyTime (fun a => (encB a (f a)).length) enc encUnary :=
    ComputableInPolyTime.length_bits.comp hf
  have hpad : ComputableInPolyTime (fun a => 7 - (encB a (f a)).length % 8) enc encUnary :=
    ComputableInPolyTime.unary_sub' (.const 7) (ComputableInPolyTime.unary_mod' hlen (.const 8))
  have hrep : ComputableInPolyTime
      (fun a => List.replicate (7 - (encB a (f a)).length % 8) false) enc encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hpad
  have htail : ComputableInPolyTime
      (fun a => true :: List.replicate (7 - (encB a (f a)).length % 8) false) enc encBits :=
    ComputableInPolyTime.bitsAppend (.const [true]) hrep
  exact (ComputableInPolyTime.bitsAppend hf htail).of_enc_eq fun a =>
    encByteList_schnorrEncBytes (encB a) (f a)

private theorem encBitString_ofList (n : ℕ) (w : List Bool) :
    encBitString n (BitString.ofList n w) = w.take n ++ List.replicate (n - w.length) false := by
  apply List.ext_getElem
  · simp only [encBitString_apply, List.length_ofFn, List.length_append, List.length_take,
      List.length_replicate]
    omega
  · intro i hi _
    simp only [encBitString_apply, List.length_ofFn] at hi
    simp only [encBitString_apply, List.getElem_ofFn, BitString.ofList, List.getD]
    by_cases hlt : i < w.length
    · have h1 : i < (w.take n).length := by simp only [List.length_take]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left h1,
        List.getElem_take]
    · have h1 : (w.take n).length ≤ i := by simp only [List.length_take]; omega
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none,
        List.getElem_append_right h1, List.getElem_replicate]

private theorem computable_bitStringOfBits {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (BitString.ofList (n a) (w a)))
      enc encBits := by
  have htake := ComputableInPolyTime.bitsTakeWithInput hw hn
  have hpad := (ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.length_bits.comp hw))
  exact (ComputableInPolyTime.bitsAppend htake hpad).of_enc_eq fun a =>
    encBitString_ofList (n a) (w a)

private theorem computable_bitStringXor {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u v : ∀ a, BitString (n a)}
    (hu : ComputableInPolyTime (fun a => encBitString (n a) (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encBitString (n a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (bitStringXor (u a) (v a))) enc encBits := by
  refine (ComputableInPolyTime.bitsZipWithInput Bool.xor hu hv).of_enc_eq fun a => ?_
  simp only [encBits_apply]
  apply List.ext_getElem
  · simp only [encBitString_apply, List.length_zipWith, List.length_ofFn, min_self]
  · intro i hi _
    simp only [encBitString_apply, List.length_ofFn] at hi
    simp only [encBitString_apply, bitStringXor, List.getElem_zipWith, List.getElem_ofFn]

private theorem computable_bitStringNot {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : ∀ a, BitString (n a)}
    (hu : ComputableInPolyTime (fun a => encBitString (n a) (u a)) enc encBits) :
    ComputableInPolyTime (fun a => encBitString (n a) (bitStringNot (u a))) enc encBits := by
  have hnot : ComputableInPolyTime (fun p : α × Bool => !p.2) (encProd enc encBool) encBool := by
    realize_ppt
  refine (ComputableInPolyTime.bitsMapWithInput (f := fun _ b => !b) hu hnot).of_enc_eq fun a => ?_
  simp only [encBits_apply]
  apply List.ext_getElem
  · simp only [encBitString_apply, List.length_map, List.length_ofFn]
  · intro i hi _
    simp only [encBitString_apply, List.length_ofFn] at hi
    simp only [encBitString_apply, bitStringNot, List.getElem_map, List.getElem_ofFn]

private theorem schnorr_encode_length_le (d : SchnorrGroup.Desc) (x : schnorrGroups.Carrier d) :
    (schnorrGroups.encode d x).length ≤ d.modulus.bits.length := by
  change ((((Additive.toMul x : Subgroup.zpowers (SchnorrGroup.generatorUnit d)) :
    (ZMod d.modulus)ˣ) : ZMod d.modulus).val).bits.length ≤ d.modulus.bits.length
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (ZMod.val_lt _).le

private theorem lt_pow_256_self (k : ℕ) : k < 256 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private def schnorrWireLen (p : SchnorrParam) : ℕ :=
  p.secParam + p.groupParameters.modulus.bits.length + 3

private theorem length_schnorrEncBytes_hello_lt (p : SchnorrParam)
    (r : BitString p.secParam) (x : schnorrGroups.Carrier p.groupParameters) :
    (schnorrEncBytes (encProd (encBitString p.secParam)
      (encGroupElem schnorrGroups p.groupParameters)) (r, x)).length <
      256 ^ schnorrWireLen p := by
  rw [length_schnorrEncBytes, length_encProd]
  have hr : (encBitString p.secParam r).length = p.secParam := List.length_ofFn
  have hx : (encGroupElem schnorrGroups p.groupParameters x).length ≤
      p.groupParameters.modulus.bits.length := schnorr_encode_length_le p.groupParameters x
  have h1 : (2 * (encBitString p.secParam r).length + 1 +
      (encGroupElem schnorrGroups p.groupParameters x).length) / 8 + 1 < schnorrWireLen p := by
    unfold schnorrWireLen
    omega
  exact h1.trans (lt_pow_256_self _)

private theorem computable_frameWith {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} {body : α → List Byte} (ty : TLS13HandshakeType)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hbody : ComputableInPolyTime body enc encByteList)
    (hlt : ∀ a, (body a).length < 256 ^ len a) :
    ComputableInPolyTime (fun a => frameHandshakeMessageBytesWith (len a) ty (body a))
      enc encByteList := by
  have hlen8 : ComputableInPolyTime (fun a => 8 * len a) enc encUnary :=
    ComputableInPolyTime.unary_mul' (.const 8) hlen
  have hblen : ComputableInPolyTime (fun a => (body a).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.byteList_length' hbody)
  have hbw : ComputableInPolyTime (fun a => BitString.binaryWord (8 * len a) (body a).length)
      enc encBits := Cslib.Complexity.binaryWord_polyTime hlen8 hblen
  have hbits : ComputableInPolyTime (fun a =>
      encByte ty.toByte ++ BitString.binaryWord (8 * len a) (body a).length ++ encByteList (body a))
      enc encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (.const (encByte ty.toByte)) hbw)
      (computable_byteList_bits hbody)
  refine hbits.of_enc_eq fun a => ?_
  have hi2 := i2osp_eq_natToFixedBytesBE (hlt a)
  rw [frameHandshakeMessageBytesWith, frameHandshakeMessageWith, hi2, Option.map_some,
    Option.getD_some, encByteList_cons, encByteList_append, encByteList_toList,
    encFixedBytes_apply, bytesToBitsBE_natToFixedBytesBE, encBits_apply,
    show 2 ^ (8 * len a) = 256 ^ len a by rw [Nat.pow_mul],
    Nat.mod_eq_of_lt (hlt a), ← List.append_assoc]

private noncomputable def tls13SchnorrScheme (p : SchnorrParam) :
    TLS13Scheme (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
      (BitString p.secParam) Unit (BitString p.secParam) (BitString p.secParam) Unit Unit Bool where
  g := schnorrGroups.generator p.groupParameters
  earlySecret := fun _ => false
  emptyHash := fun _ => false
  extractDH salt z := bitStringXor salt (BitString.ofList p.secParam
    (schnorrGroups.encode p.groupParameters z))
  extractZero k := k
  deriveFinishedKey k := bitStringNot k
  expand k _ d := bitStringXor k d
  hash bs := BitString.ofList p.secParam (encByteList bs)
  digestBytes d := schnorrEncBytes (encBitString p.secParam) d
  digestBytes_injective := schnorrEncBytes_injective _
  mac fk d := bitStringXor fk d
  sigKeyGen := pure ((), ())
  sigSign _ m := pure m.isEmpty
  sigVerify _ m σ := decide (σ = m.isEmpty)
  serverEE := ()
  serverCert := ()
  wire :=
    { lenBytes := schnorrWireLen p
      encodeCH := schnorrEncBytes (encTLS13ClientHello
        (encGroupElem schnorrGroups p.groupParameters) (encBitString p.secParam))
      encodeSH := schnorrEncBytes (encTLS13ServerHello
        (encGroupElem schnorrGroups p.groupParameters) (encBitString p.secParam))
      encodeAux := fun _ => []
      encodeSig := fun s => [if s then 1 else 0]
      encodeTag := schnorrEncBytes (encBitString p.secParam)
      encodeCH_injective := schnorrEncBytes_injective _
      encodeSH_injective := schnorrEncBytes_injective _
      encodeAux_injective := fun _ _ _ => rfl
      encodeSig_injective := fun a b h => by
        cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
      encodeTag_injective := schnorrEncBytes_injective _
      encodeCH_lt := fun ch => length_schnorrEncBytes_hello_lt p ch.clientRandom ch.ephemeralShare
      encodeSH_lt := fun sh => length_schnorrEncBytes_hello_lt p sh.serverRandom sh.ephemeralShare
      encodeAux_lt := fun _ => Nat.pow_pos (by decide : 0 < 256)
      encodeSig_lt := fun _ => by
        have h : 1 < 256 ^ 1 := by decide
        exact h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 256)
          (by unfold schnorrWireLen; omega))
      encodeTag_lt := fun k => by
        rw [length_schnorrEncBytes, encBitString_apply, List.length_ofFn]
        have h : p.secParam / 8 + 1 < schnorrWireLen p := by unfold schnorrWireLen; omega
        exact h.trans (lt_pow_256_self _) }

private theorem computable_schnorrWireLen :
    ComputableInPolyTime schnorrWireLen (encHandshakeParam schnorrGroups) encUnary := by
  have hmod : ComputableInPolyTime (fun p : SchnorrParam => p.groupParameters.modulus)
      (encHandshakeParam schnorrGroups) encNat :=
    SchnorrGroup.computableInPolyTime_modulus.comp computable_param_desc
  have hbits : ComputableInPolyTime (fun p : SchnorrParam => p.groupParameters.modulus.bits.length)
      (encHandshakeParam schnorrGroups) encUnary :=
    ComputableInPolyTime.length_bits.comp (hmod.of_enc_eq fun _ => rfl)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' computable_param_sec hbits) (.const 3)

private theorem computable_paramInput_sec {V : SchnorrParam → Type}
    {encV : ∀ p, V p ↪ List Bool}
    (hp : ComputableInPolyTime (ParamInput.param (F := schnorrGroups) (V := V))
      (encParamInput schnorrGroups V encV) (encHandshakeParam schnorrGroups)) :
    ComputableInPolyTime (fun x : ParamInput schnorrGroups V => x.param.secParam)
      (encParamInput schnorrGroups V encV) encUnary :=
  (computable_param_sec.comp hp).of_enc_eq fun _ => rfl

private theorem computable_tls13SchnorrEncodeCV :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13CVTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit) =>
        (tls13SchnorrScheme x.param).wire.encodeCVTranscript x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13CVTranscript (encGroupElem schnorrGroups p.groupParameters)
          (encBitString p.secParam) encUnit))
      encByteList :=
  ComputableInPolyTime.of_paramInput fun hp hv => by
    have hch := computable_encProd_fst (hv.of_enc_eq fun _ => rfl)
    have hsh := computable_encProd_fst (computable_encProd_snd (hv.of_enc_eq fun _ => rfl))
    have hlen := computable_schnorrWireLen.comp hp
    have f1 := computable_frameWith .clientHello hlen (computable_schnorrEncBytes hch)
      (fun x => (tls13SchnorrScheme x.param).wire.encodeCH_lt x.val.ch)
    have f2 := computable_frameWith .serverHello hlen (computable_schnorrEncBytes hsh)
      (fun x => (tls13SchnorrScheme x.param).wire.encodeSH_lt x.val.sh)
    have f3 := computable_frameWith .encryptedExtensions hlen (.const ([] : List Byte))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeAux_lt ())
    have f4 := computable_frameWith .certificate hlen (.const ([] : List Byte))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeAux_lt ())
    exact ComputableInPolyTime.byteList_append'
      (ComputableInPolyTime.byteList_append' (ComputableInPolyTime.byteList_append' f1 f2) f3) f4

private theorem computable_tls13SchnorrEncodeFin :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13FinTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit Bool) =>
        (tls13SchnorrScheme x.param).wire.encodeFinTranscript x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13FinTranscript (encGroupElem schnorrGroups p.groupParameters)
          (encBitString p.secParam) encUnit encBool))
      encByteList :=
  ComputableInPolyTime.of_paramInput fun hp hv => by
    have hcv := computable_tls13SchnorrEncodeCV.comp
      (computable_encParamInput_mk hp (computable_encProd_fst (hv.of_enc_eq fun _ => rfl)))
    have hsigBool := (computable_encProd_snd (hv.of_enc_eq fun _ => rfl)).of_enc_eq
      (encD := encBool) (g := fun x => x.val.certVerify) fun _ => rfl
    have hsigEnc : ComputableInPolyTime (fun b : Bool => [if b then (1 : Byte) else 0])
        encBool encByteList := by realize_ppt
    have f5 := computable_frameWith .certificateVerify (computable_schnorrWireLen.comp hp)
      (hsigEnc.comp hsigBool)
      (fun x => (tls13SchnorrScheme x.param).wire.encodeSig_lt x.val.certVerify)
    exact ComputableInPolyTime.byteList_append' hcv f5

private theorem computable_zeroBitString_of_unary {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => encBitString (n a) (fun _ => false)) enc encBits :=
  ((ComputableInPolyTime.bitsReplicate false).comp hn).of_enc_eq fun _ => by
    change List.ofFn (fun _ : Fin _ => false) = List.replicate _ false
    exact List.ofFn_const _ _

private theorem computable_byteList_isEmpty :
    ComputableInPolyTime (List.isEmpty (α := Byte)) encByteList encBool :=
  ComputableInDegree.computableInPolyTime
    (ListEncoding.isEmpty (enc₁ := encByte) (enc := encByteList))

private theorem computable_tls13SchnorrExtractDH :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p => schnorrGroups.Carrier p.groupParameters) =>
        encBitString x.param.secParam
          ((tls13SchnorrScheme x.param).extractDH (tls13SchnorrScheme x.param).derivedEarly x.val))
      (encParamInput schnorrGroups _ (fun p => encGroupElem schnorrGroups p.groupParameters))
      encBits :=
  ComputableInPolyTime.of_paramInput fun hp hv => by
    have hn := computable_paramInput_sec hp
    have h0 := (computable_zeroBitString_of_unary hn).of_enc_eq (encD := encBits)
      (g := fun x => encBitString x.param.secParam (tls13SchnorrScheme x.param).derivedEarly)
      fun _ => by
        change List.ofFn (fun _ : Fin _ => xor false false) = List.ofFn (fun _ : Fin _ => false)
        simp only [Bool.xor_self]
    exact computable_bitStringXor h0 (computable_bitStringOfBits hn hv)

private theorem computable_tls13SchnorrHsHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13ClientHello (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) ×
          TLS13ServerHello (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam)) =>
        encBitString x.param.secParam ((tls13SchnorrScheme x.param).hsHash x.val.1 x.val.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd (encTLS13ClientHello (encGroupElem schnorrGroups p.groupParameters)
            (encBitString p.secParam))
          (encTLS13ServerHello (encGroupElem schnorrGroups p.groupParameters)
            (encBitString p.secParam))))
      encBits :=
  ComputableInPolyTime.of_paramInput fun hp hv => by
    have hlen := computable_schnorrWireLen.comp hp
    have f1 := computable_frameWith .clientHello hlen
      (computable_schnorrEncBytes (computable_encProd_fst hv))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeCH_lt x.val.1)
    have f2 := computable_frameWith .serverHello hlen
      (computable_schnorrEncBytes (computable_encProd_snd hv))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeSH_lt x.val.2)
    exact (computable_bitStringOfBits (computable_paramInput_sec hp)
      (computable_byteList_bits (ComputableInPolyTime.byteList_append' f1 f2))).of_enc_eq
      fun _ => by
        simp only [TLS13Scheme.hsHash, TLS13WireFormat.encodeHsTranscript, tls13SchnorrScheme,
          Function.comp_apply]

private theorem computable_tls13SchnorrCVSignMsg :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13CVTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit) =>
        (tls13SchnorrScheme x.param).cvSignMsg x.val)
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13CVTranscript (encGroupElem schnorrGroups p.groupParameters)
          (encBitString p.secParam) encUnit))
      encByteList :=
  ComputableInPolyTime.of_paramInput fun hp _ => by
    have hhash := computable_bitStringOfBits (computable_paramInput_sec hp)
      (computable_byteList_bits computable_tls13SchnorrEncodeCV)
    have hdig := computable_schnorrEncBytes hhash
    exact (ComputableInPolyTime.byteList_append' (.const (certVerifyInput [])) hdig).of_enc_eq
      fun _ => by
        simp only [TLS13Scheme.cvSignMsg, TLS13Scheme.cvHash, tls13SchnorrScheme, certVerifyInput,
          List.append_assoc, List.append_nil]

private theorem computable_tls13SchnorrFinHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13FinTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit Bool) =>
        encBitString x.param.secParam ((tls13SchnorrScheme x.param).finHash x.val))
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13FinTranscript (encGroupElem schnorrGroups p.groupParameters)
          (encBitString p.secParam) encUnit encBool))
      encBits :=
  ComputableInPolyTime.of_paramInput fun hp _ =>
    (computable_bitStringOfBits (computable_paramInput_sec hp)
      (computable_byteList_bits computable_tls13SchnorrEncodeFin)).of_enc_eq
      fun _ => by simp only [TLS13Scheme.finHash, tls13SchnorrScheme]

private theorem computable_tls13SchnorrApHash :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          TLS13FullTranscript (schnorrGroups.Carrier p.groupParameters)
            (BitString p.secParam) Unit Bool (BitString p.secParam)) =>
        encBitString x.param.secParam ((tls13SchnorrScheme x.param).apHash x.val))
      (encParamInput schnorrGroups _ (fun p =>
        encTLS13FullTranscript (encGroupElem schnorrGroups p.groupParameters)
          (encBitString p.secParam) encUnit encBool (encBitString p.secParam)))
      encBits :=
  ComputableInPolyTime.of_paramInput fun hp hv => by
    have hfin := computable_tls13SchnorrEncodeFin.comp
      (computable_encParamInput_mk hp (computable_encProd_fst (hv.of_enc_eq fun _ => rfl)))
    have htag := computable_frameWith .finished (computable_schnorrWireLen.comp hp)
      (computable_schnorrEncBytes (computable_encProd_snd (hv.of_enc_eq fun _ => rfl)))
      (fun x => (tls13SchnorrScheme x.param).wire.encodeTag_lt x.val.finished)
    exact (computable_bitStringOfBits (computable_paramInput_sec hp)
      (computable_byteList_bits (ComputableInPolyTime.byteList_append' hfin htag))).of_enc_eq
      fun _ => by
        simp only [TLS13Scheme.apHash, TLS13WireFormat.encodeFullTranscript, tls13SchnorrScheme,
          Function.comp_apply]
        rfl

private theorem isPPTOn_tls13SchnorrSigSign :
    IsPPTOn
      (encParamInput schnorrGroups (fun _ => Unit × List Byte)
        (fun _ => encProd encUnit encByteList))
      encBits
      (fun x => encBool <$> (tls13SchnorrScheme x.param).sigSign x.val.1 x.val.2) := by
  refine (ComputableInPolyTime.of_paramInput fun _ hv => ?_).isPPTOn
  have hm := (computable_encProd_snd hv).of_enc_eq (encD := encByteList)
    (g := fun x => x.val.2) fun _ => rfl
  exact (computable_byteList_isEmpty.comp hm).of_enc_eq (encD := encBits) fun _ => rfl

private theorem computable_tls13SchnorrSigVerify :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun _ => Unit × List Byte × Bool) =>
        (tls13SchnorrScheme x.param).sigVerify x.val.1 x.val.2.1 x.val.2.2)
      (encParamInput schnorrGroups _ (fun _ => encProd encUnit (encProd encByteList encBool)))
      encBool :=
  ComputableInPolyTime.of_paramInput fun _ hv => by
    have hrest := computable_encProd_snd hv
    have hm := (computable_encProd_fst hrest).of_enc_eq (encD := encByteList)
      (g := fun x => x.val.2.1) fun _ => rfl
    exact computable_decide_eq_of_enc (encA := fun _ => encBool)
      (computable_encProd_snd hrest)
      ((computable_byteList_isEmpty.comp hm).of_enc_eq (encD := encBits) fun _ => rfl)

private noncomputable def tls13SchnorrCtx :
    TLS13EncCtx schnorrGroups tls13SchnorrScheme (fun _ => Unit) (fun _ => Unit) where
  hGen _ := rfl
  encR p := encBitString p.secParam
  encAux _ := encUnit
  encK p := encBitString p.secParam
  encD p := encBitString p.secParam
  encPK _ := encUnit
  encSK _ := encUnit
  encSig _ := encBool
  encSt₁ _ := encUnit
  encSt₂ _ := encUnit
  hUnifR := ComputableInPolyTime.uniformBitString computable_param_sec
  hUnifK := ComputableInPolyTime.uniformBitString computable_param_sec
  hEarlySecret := computable_zeroBitString_of_unary computable_param_sec
  hEmptyHash := computable_zeroBitString_of_unary computable_param_sec
  hServerEE := .const (encUnit ())
  hServerCert := .const (encUnit ())
  hExtractDH := computable_tls13SchnorrExtractDH
  hExtractZero := ComputableInPolyTime.of_paramInput fun _ hv => hv
  hDeriveFinishedKey := ComputableInPolyTime.of_paramInput fun _ hv => computable_bitStringNot hv
  hExpand := ComputableInPolyTime.of_paramInput fun _ hv =>
    computable_bitStringXor (computable_encProd_fst hv)
      (computable_encProd_snd (computable_encProd_snd hv))
  hHsHash := computable_tls13SchnorrHsHash
  hCVSignMsg := computable_tls13SchnorrCVSignMsg
  hFinHash := computable_tls13SchnorrFinHash
  hApHash := computable_tls13SchnorrApHash
  hEncodeCV := computable_tls13SchnorrEncodeCV
  hEncodeFin := computable_tls13SchnorrEncodeFin
  hMac := ComputableInPolyTime.of_paramInput fun _ hv =>
    computable_bitStringXor (computable_encProd_fst hv) (computable_encProd_snd hv)
  hSigKeyGen := (ComputableInPolyTime.const (encProd encUnit encUnit ((), ()))).isPPTOn
  hSigSign := isPPTOn_tls13SchnorrSigSign
  hSigVerify := computable_tls13SchnorrSigVerify

private noncomputable def noiseSchnorrScheme (p : SchnorrParam) :
    NoiseXXScheme (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
      (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam) where
  g := schnorrGroups.generator p.groupParameters
  initChainingKey := fun _ => false
  initHash := fun _ => false
  mixHashOp h bs := bitStringXor h (BitString.ofList p.secParam (encByteList bs))
  hkdf2 ck dh :=
    (bitStringXor ck (BitString.ofList p.secParam (schnorrGroups.encode p.groupParameters dh)), ck)
  splitOp ck := (ck, bitStringNot ck)
  aeadStatic :=
    { encrypt := fun _ pt _ _ => pt
      decrypt := fun _ ct _ _ => some ct }
  aeadEmpty :=
    { encrypt := fun k _ ad _ => bitStringXor k ad
      decrypt := fun k ct ad _ => if ct = bitStringXor k ad then some () else none }
  encodeGroup := schnorrEncBytes (encGroupElem schnorrGroups p.groupParameters)
  encodeCTStatic := schnorrEncBytes (encGroupElem schnorrGroups p.groupParameters)
  encodeCTEmpty := schnorrEncBytes (encBitString p.secParam)

private theorem computable_noiseSchnorrHkdf2 :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          BitString p.secParam × schnorrGroups.Carrier p.groupParameters) =>
        encProd (encBitString x.param.secParam) (encBitString x.param.secParam)
          ((noiseSchnorrScheme x.param).hkdf2 x.val.1 x.val.2))
      (encParamInput schnorrGroups _ (fun p =>
        encProd (encBitString p.secParam) (encGroupElem schnorrGroups p.groupParameters)))
      encBits :=
  ComputableInPolyTime.of_paramInput fun hp hv =>
    let hck := computable_encProd_fst hv
    computable_encProd_mk
      (computable_bitStringXor hck
        (computable_bitStringOfBits (computable_paramInput_sec hp) (computable_encProd_snd hv)))
      hck

private theorem computable_noiseSchnorrDecEmpty :
    ComputableInPolyTime
      (fun x : ParamInput schnorrGroups (fun p =>
          BitString p.secParam × BitString p.secParam × BitString p.secParam × ℕ) =>
        ((noiseSchnorrScheme x.param).aeadEmpty.decrypt
          x.val.1 x.val.2.1 x.val.2.2.1 x.val.2.2.2).isSome)
      (encParamInput schnorrGroups _ (fun p =>
        encAEADNonceIn (encBitString p.secParam) (encBitString p.secParam)
          (encBitString p.secParam)))
      encBool :=
  ComputableInPolyTime.of_paramInput fun _ hv => by
    have hr1 := computable_encProd_snd hv
    have hxor := computable_bitStringXor (computable_encProd_fst hv)
      (computable_encProd_fst (computable_encProd_snd hr1))
    exact (computable_decide_eq_of_enc (computable_encProd_fst hr1) hxor).of_enc_eq fun x => by
      by_cases h : x.val.2.1 = bitStringXor x.val.1 x.val.2.2.1 <;>
        simp only [noiseSchnorrScheme, h, ↓reduceIte, decide_true, decide_false] <;> rfl

private noncomputable def noiseSchnorrCtx :
    NoiseXXEncCtx schnorrGroups noiseSchnorrScheme (fun _ => Unit) where
  hGen _ := rfl
  encK p := encBitString p.secParam
  encD p := encBitString p.secParam
  encS p := encGroupElem schnorrGroups p.groupParameters
  encE p := encBitString p.secParam
  encSt₁ _ := encUnit
  hUnifK := ComputableInPolyTime.uniformBitString computable_param_sec
  hInitChainingKey := computable_zeroBitString_of_unary computable_param_sec
  hInitHash := computable_zeroBitString_of_unary computable_param_sec
  hHkdf2 := computable_noiseSchnorrHkdf2
  hSplitOp := ComputableInPolyTime.of_paramInput fun _ hv =>
    computable_encProd_mk hv (computable_bitStringNot hv)
  hMixHashG := ComputableInPolyTime.of_paramInput fun hp hv =>
    computable_bitStringXor (computable_encProd_fst hv)
      (computable_bitStringOfBits (computable_paramInput_sec hp)
        (computable_byteList_bits (computable_schnorrEncBytes (computable_encProd_snd hv))))
  hMixHashS := ComputableInPolyTime.of_paramInput fun hp hv =>
    computable_bitStringXor (computable_encProd_fst hv)
      (computable_bitStringOfBits (computable_paramInput_sec hp)
        (computable_byteList_bits (computable_schnorrEncBytes (computable_encProd_snd hv))))
  hMixHashE := ComputableInPolyTime.of_paramInput fun hp hv =>
    computable_bitStringXor (computable_encProd_fst hv)
      (computable_bitStringOfBits (computable_paramInput_sec hp)
        (computable_byteList_bits (computable_schnorrEncBytes (computable_encProd_snd hv))))
  hEncStatic := ComputableInPolyTime.of_paramInput fun _ hv =>
    computable_encProd_fst (computable_encProd_snd hv)
  hDecStatic := ComputableInPolyTime.of_paramInput fun _ hv =>
    computable_encOption_some (computable_encProd_fst (computable_encProd_snd hv))
  hEncEmpty := ComputableInPolyTime.of_paramInput fun _ hv =>
    computable_bitStringXor (computable_encProd_fst hv)
      (computable_encProd_fst (computable_encProd_snd hv))
  hDecEmpty := computable_noiseSchnorrDecEmpty

private theorem schnorrPairCodec_decode_iff (p : SchnorrParam) (req : Unit × List Bool)
    (x : schnorrGroups.Carrier p.groupParameters) :
    (@dite _ (∃ y, schnorrGroups.encode p.groupParameters y = req.2) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)) = some x ↔
      ((), schnorrGroups.encode p.groupParameters x) = req := by
  rcases req with ⟨⟨⟩, w⟩
  constructor
  · intro h
    split_ifs at h with hex
    · obtain rfl := Option.some.inj h
      exact Prod.ext rfl hex.choose_spec
  · intro h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    have hex : ∃ y, schnorrGroups.encode p.groupParameters y =
        schnorrGroups.encode p.groupParameters x := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact schnorrGroups.encode_injective p.groupParameters hex.choose_spec

private theorem schnorrPairCodec_reply_inj (p : SchnorrParam) :
    Function.Injective (fun kp : BitString p.secParam × BitString p.secParam =>
      List.ofFn kp.1 ++ List.ofFn kp.2) := by
  intro a b h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp only [List.length_ofFn])
  exact Prod.ext (List.ofFn_injective h1) (List.ofFn_injective h2)

private noncomputable def schnorrPairCodec (p : SchnorrParam) :
    OracleCodec Unit (schnorrGroups.Carrier p.groupParameters)
      fun _ => BitString p.secParam × BitString p.secParam where
  encodeQuery x := ((), schnorrGroups.encode p.groupParameters x)
  decodeQuery req :=
    @dite _ (∃ x, schnorrGroups.encode p.groupParameters x = req.2) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)
  decodeQuery_eq_some_iff := schnorrPairCodec_decode_iff p
  encodeReply _ := ⟨fun kp => List.ofFn kp.1 ++ List.ofFn kp.2, schnorrPairCodec_reply_inj p⟩

private def decBitStringPair (p : SchnorrParam) (w : List Bool) :
    BitString p.secParam × BitString p.secParam :=
  (BitString.ofList p.secParam (w.take p.secParam), BitString.ofList p.secParam (w.drop p.secParam))

private def schnorrD23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Growing-parameter positive witness over `schnorrGroups` (zero `ComputableInPolyTime.of_finite`):
jointly instantiates `TLS13EncCtx`, `NoiseXXEncCtx`, `isPPT_tls13ToDDH`,
`isPPTOn_tls13ToHsExtractKDF`, `isPPT_noiseXXFSToDDH`, `isOraclePPTOn_noiseXXFSToEsPRF` with
unary-linear reply cap `2 * n` and `OracleCodec.run_functionOracle_toWord`, and asymptotic DDH
negligibility under `schnorrGroups.DDH`. -/
private example (p : SchnorrParam)
    (setup : ℕ → PMF schnorrGroups.Desc) (hddh : schnorrGroups.DDH setup) :
    let tlsMitm : ∀ q : SchnorrParam, TLS13Scheme.TLS13Mitm
        (schnorrGroups.Carrier q.groupParameters) (BitString q.secParam) Unit Bool
        (BitString q.secParam) Unit Unit Unit :=
      fun _ => ⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩
    let noiseAdv : ∀ q : SchnorrParam, NoiseXXScheme.NoiseXXFSAdversary
        (schnorrGroups.Carrier q.groupParameters) (schnorrGroups.order q.groupParameters)
        (BitString q.secParam) (BitString q.secParam)
        (schnorrGroups.Carrier q.groupParameters) (BitString q.secParam) :=
      fun _ _ => pure false
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := schnorrGroups)
      (fun n d X Y Z => (tls13SchnorrScheme ⟨n, d⟩).tls13ToDDH
        (tlsMitm ⟨n, d⟩) (tls13SchnorrScheme ⟨n, d⟩).tls13BindCont X Y Z) ∧
    Negligible (fun n => Game.advantage
      (schnorrGroups.ddhRealGame setup (fun n d X Y Z => (tls13SchnorrScheme ⟨n, d⟩).tls13ToDDH
        (tlsMitm ⟨n, d⟩) (tls13SchnorrScheme ⟨n, d⟩).tls13BindCont X Y Z) n)
      (schnorrGroups.ddhRandomGame setup (fun n d X Y Z => (tls13SchnorrScheme ⟨n, d⟩).tls13ToDDH
        (tlsMitm ⟨n, d⟩) (tls13SchnorrScheme ⟨n, d⟩).tls13BindCont X Y Z) n)) ∧
    IsPPTOn tls13SchnorrCtx.encKeyIn encBool
      (fun x => (tls13SchnorrScheme x.param).tls13ToHsExtractKDF
        (familySampleExp schnorrGroups x.param.secParam x.param.groupParameters)
        (tlsMitm x.param) (tls13SchnorrScheme x.param).tls13BindCont x.val) ∧
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (F := schnorrGroups)
      (fun n d X Y Z => (noiseSchnorrScheme ⟨n, d⟩).noiseXXFSToDDH
        (familySampleExp schnorrGroups n d) (noiseAdv ⟨n, d⟩) false X Y Z) ∧
    Negligible (fun n => Game.advantage
      (schnorrGroups.ddhRealGame setup (fun n d X Y Z => (noiseSchnorrScheme ⟨n, d⟩).noiseXXFSToDDH
        (familySampleExp schnorrGroups n d) (noiseAdv ⟨n, d⟩) false X Y Z) n)
      (schnorrGroups.ddhRandomGame setup (fun n d X Y Z =>
        (noiseSchnorrScheme ⟨n, d⟩).noiseXXFSToDDH
          (familySampleExp schnorrGroups n d) (noiseAdv ⟨n, d⟩) false X Y Z) n)) ∧
    IsOraclePPTOn (encHandshakeParam schnorrGroups) encBool (fun q =>
      (schnorrPairCodec q).toWord (fun _ => 2 * q.secParam) (fun _ => decBitStringPair q)
        ((noiseSchnorrScheme q).noiseXXFSToEsPRF
          (familySampleExp schnorrGroups q.secParam q.groupParameters) (noiseAdv q) false)) ∧
    (∀ oracle : schnorrGroups.Carrier p.groupParameters →
        ProbComp (BitString p.secParam × BitString p.secParam),
      ProbComp.eval (((schnorrPairCodec p).toWord (fun _ => 2 * p.secParam)
        (fun _ => decBitStringPair p)
        ((noiseSchnorrScheme p).noiseXXFSToEsPRF
          (familySampleExp schnorrGroups p.secParam p.groupParameters) (noiseAdv p) false)).run
        ((schnorrPairCodec p).functionOracle oracle)) =
      ProbComp.eval (((noiseSchnorrScheme p).noiseXXFSToEsPRF
        (familySampleExp schnorrGroups p.secParam p.groupParameters) (noiseAdv p) false).run
        oracle)) := by
  intro tlsMitm noiseAdv
  have hP1 : IsPPTOn tls13SchnorrCtx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val;
        tls13SchnorrCtx.encPhase1Out x.param <$> (tlsMitm x.param).phase1 pk ch) :=
    ((ComputableInPolyTime.of_paramInput fun _ hv =>
      computable_encProd_mk (computable_encProd_snd hv) (.const (encUnit ()))).isPPTOn).congr
      fun ⟨_, _, _⟩ => by simp only [tlsMitm, map_pure]; rfl
  have hP2 : IsPPTOn tls13SchnorrCtx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val;
        tls13SchnorrCtx.encPhase2Out x.param <$> (tlsMitm x.param).phase2 st₁ fl) :=
    ((ComputableInPolyTime.of_paramInput fun _ hv =>
      computable_encProd_mk (computable_encProd_snd hv) (.const (encUnit ()))).isPPTOn).congr
      fun ⟨_, _, _⟩ => by simp only [tlsMitm, map_pure]; rfl
  have hBind := isPPTOn_tls13BindCont tls13SchnorrCtx
  have hNoiseAdv : IsPPTOn noiseSchnorrCtx.encFSIn encBool
      (fun x => noiseAdv x.param x.val) := (ComputableInPolyTime.const false).isPPTOn
  have hEncQ : ComputableInPolyTime (fun x => (schnorrPairCodec x.param).encodeQuery x.val)
      noiseSchnorrCtx.encGroupQueryIn (encProd encUnit encBits) :=
    ComputableInPolyTime.of_paramInput fun _ hv => (ComputableInPolyTime.const ()).prod hv
  have hDecKK : ComputableInPolyTime
      (fun x : SchnorrParam × List Bool =>
        noiseSchnorrCtx.encKeyPair x.1 (decBitStringPair x.1 x.2))
      (encProd (encHandshakeParam schnorrGroups) encBits) encBits := by
    have hn := computable_param_sec.comp
      (ComputableInPolyTime.fst (encHandshakeParam schnorrGroups) encBits)
    have hw := ComputableInPolyTime.snd (encHandshakeParam schnorrGroups) encBits
    exact computable_encProd_mk
      (computable_bitStringOfBits hn (ComputableInPolyTime.bitsTakeWithInput hw hn))
      (computable_bitStringOfBits hn (ComputableInPolyTime.bitsDropWithInput hw hn))
  have hCap : ComputableInPolyTime (fun q : SchnorrParam => 2 * q.secParam)
      (encHandshakeParam schnorrGroups) encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) computable_param_sec
  refine ⟨isPPT_tls13ToDDH tls13SchnorrCtx tlsMitm hP1 hP2
      (fun q => (tls13SchnorrScheme q).tls13BindCont) hBind,
    negligible_tls13ToDDH_of_ddh tls13SchnorrCtx hddh tlsMitm hP1 hP2
      (fun q => (tls13SchnorrScheme q).tls13BindCont) hBind,
    isPPTOn_tls13ToHsExtractKDF tls13SchnorrCtx tlsMitm hP1 hP2
      (fun q => (tls13SchnorrScheme q).tls13BindCont) hBind,
    isPPT_noiseXXFSToDDH noiseSchnorrCtx noiseAdv hNoiseAdv false,
    negligible_noiseXXFSToDDH_of_ddh noiseSchnorrCtx hddh noiseAdv hNoiseAdv false,
    isOraclePPTOn_noiseXXFSToEsPRF noiseSchnorrCtx noiseAdv hNoiseAdv false
      encUnit schnorrPairCodec hEncQ decBitStringPair hDecKK (fun q => 2 * q.secParam) hCap,
    fun oracle => (schnorrPairCodec p).run_functionOracle_toWord oracle
      (fun _ ⟨k₁, k₂⟩ _ => by
        change (List.ofFn k₁ ++ List.ofFn k₂).length ≤ 2 * p.secParam
        rw [List.length_append, List.length_ofFn, List.length_ofFn]
        omega)
      (fun _ ⟨k₁, k₂⟩ => by
        change (BitString.ofList p.secParam ((List.ofFn k₁ ++ List.ofFn k₂).take p.secParam),
          BitString.ofList p.secParam ((List.ofFn k₁ ++ List.ofFn k₂).drop p.secParam)) = (k₁, k₂)
        rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
          BitString.ofList_ofFn, BitString.ofList_ofFn]) _⟩

/-- Growing-parameter concrete forward-secrecy bound witness: connects `familySampleExp` with
explicit `δ = 1 / 2 ^ p.secParam` to both `tls13_forwardSecrecy_adv_le` and
`noiseXX_forwardSecrecy_adv_le` on any `p : SchnorrParam` (with non-tautological RHS bounds). -/
private example (p : SchnorrParam)
    (A : TLS13Scheme.TLS13FSAdversary (schnorrGroups.Carrier p.groupParameters)
      (BitString p.secParam) Unit Bool (BitString p.secParam) Unit Unit Unit Unit)
    (B : NoiseXXScheme.NoiseXXFSAdversary (schnorrGroups.Carrier p.groupParameters)
      (schnorrGroups.order p.groupParameters) (BitString p.secParam) (BitString p.secParam)
      (schnorrGroups.Carrier p.groupParameters) (BitString p.secParam)) :
    letI : Fintype (schnorrGroups.Carrier p.groupParameters) :=
      Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
    let S₁ := tls13SchnorrScheme p
    let S₂ := noiseSchnorrScheme p
    let samp := familySampleExp schnorrGroups p.secParam p.groupParameters
    let δ : ℝ≥0 := 1 / 2 ^ p.secParam
    (Experiment.advantage (S₁.tls13FSExperiment A false) (S₁.tls13FSExperiment A true) ≤
      Experiment.succProbability
        (forgeExperiment S₁.sigKeyGen (Signer.oneTime (Signer.ofSign S₁.sigSign))
          (fun pk _ m σ => S₁.sigVerify pk m σ) freshMessage
          (S₁.tls13ToSigForger samp A.toTLS13Mitm)) +
      Experiment.succProbability
        (S₁.tls13CollisionExperiment (S₁.tls13ToCVCRHF samp A.toTLS13Mitm)) +
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₁.g
         (S₁.tls13ToDDH A.toTLS13Mitm (S₁.tls13FSCont A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₁.extractDH S₁.derivedEarly) (PMF.uniformOfFintype _)
         (fun _ k => ProbComp.eval
           (S₁.tls13ToHsExtractKDF samp A.toTLS13Mitm (S₁.tls13FSCont A) k)) +
       PRF.advantage (fun k q => S₁.expand k q.1 q.2)
         (S₁.tls13ToHsExpandPRF samp A.toTLS13Mitm (S₁.tls13FSCont A))) +
      (KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         S₁.extractZero (PMF.uniformOfFintype _)
         (fun _ k => ProbComp.eval (S₁.tls13FSToMsExtractKDF samp A k)) +
       PRF.advantage (fun k q => S₁.expand k q.1 q.2) (S₁.tls13FSToApExpandPRF samp A)) +
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₁.g
         (S₁.tls13ToDDH A.toTLS13Mitm (S₁.tls13FSIdealCont A)) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₁.extractDH S₁.derivedEarly) (PMF.uniformOfFintype _)
         (fun _ k => ProbComp.eval
           (S₁.tls13ToHsExtractKDF samp A.toTLS13Mitm (S₁.tls13FSIdealCont A) k)) +
       PRF.advantage (fun k q => S₁.expand k q.1 q.2)
         (S₁.tls13ToHsExpandPRF samp A.toTLS13Mitm (S₁.tls13FSIdealCont A))) +
      6 * δ) ∧
    (Experiment.advantage (S₂.noiseXXFSExperiment B false) (S₂.noiseXXFSExperiment B true) ≤
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₂.g (S₂.noiseXXFSToDDH samp B false) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₂.hkdf2 S₂.initChainingKey) (PMF.uniformOfFintype _)
         (fun _ out => ProbComp.eval (S₂.noiseXXFSToEeKDF samp B false out)) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToEsPRF samp B false) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToSePRF samp B false)) +
      KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
        S₂.splitOp (PMF.uniformOfFintype _)
        (fun _ keys => ProbComp.eval (S₂.noiseXXFSToSplitKDF samp B keys)) +
      (ddhAdvantage (schnorrGroups.order p.groupParameters) S₂.g (S₂.noiseXXFSToDDH samp B true) +
       KeyDerivation.advantage (PMF.uniformOfFintype _) (fun _ => ())
         (S₂.hkdf2 S₂.initChainingKey) (PMF.uniformOfFintype _)
         (fun _ out => ProbComp.eval (S₂.noiseXXFSToEeKDF samp B true out)) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToEsPRF samp B true) +
       PRF.advantage S₂.hkdf2 (S₂.noiseXXFSToSePRF samp B true)) +
      8 * δ) := by
  let _ : Fintype (schnorrGroups.Carrier p.groupParameters) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective p.groupParameters)
  exact ⟨(tls13SchnorrScheme p).tls13_forwardSecrecy_adv_le
      (schnorrGroups.smul_generator_bijective p.groupParameters)
      (familySampleExp schnorrGroups p.secParam p.groupParameters)
      (closeTo_uniform_familySampleExp schnorrGroups p.secParam p.groupParameters) A,
    (noiseSchnorrScheme p).noiseXX_forwardSecrecy_adv_le
      (schnorrGroups.smul_generator_bijective p.groupParameters)
      (familySampleExp schnorrGroups p.secParam p.groupParameters)
      (closeTo_uniform_familySampleExp schnorrGroups p.secParam p.groupParameters) B⟩

private theorem eval_uniform_bitString1_pair_pred (P : BitString 1 → BitString 1 → Bool)
    (hsum : (∑ x : BitString 1 × BitString 1, if true = P x.1 x.2 then (1 : ℕ) else 0) = 2) :
    (ProbComp.eval (do let k ← $ᵗ (BitString 1 × BitString 1); pure (P k.1 k.2))) true =
      (1 / 2 : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
    PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [tsum_fintype]
  have hcard : Fintype.card (BitString 1 × BitString 1) = 4 := by decide
  have hsum' : (∑ x : BitString 1 × BitString 1,
      @ite ℝ≥0∞ (true = P x.1 x.2) (Classical.propDecidable _) 1 0) = 2 := by
    have hcast := congrArg (Nat.cast (R := ℝ≥0∞)) hsum
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at hcast
    convert hcast using 2
    split_ifs <;> rfl
  rw [hcard, Nat.cast_ofNat, ← Finset.mul_sum, hsum', mul_comm, ← div_eq_mul_inv,
    ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Negative asymptotic boundary witness: fixing a constant finite Schnorr group (`p = 23, q = 11,
g = 2`) violates `PrimeOrderGroupFamily.DDH`, confirming that fixed-group instances cannot satisfy
asymptotic DDH. -/
private example : ¬ schnorrGroups.DDH (fun _ => PMF.pure (schnorrD23 : schnorrGroups.Desc)) := by
  rw [← schnorrGroups.ddh_toCyclicGroupFamily_iff]
  refine CyclicGroupFamily.not_ddh_of_polynomiallyBounded_minFac schnorrGroups.toCyclicGroupFamily
    (fun _ => 11)
    (polynomiallyBounded_iff_le.mpr ⟨11, 0, fun _ => by simp only [pow_zero, mul_one, le_refl]⟩)
    (Filter.Frequently.of_forall fun _ => ?_)
  intro d hd
  have hd' : d = (schnorrD23 : schnorrGroups.toCyclicGroupFamily.Desc) :=
    (PMF.mem_support_pure_iff (schnorrD23 : schnorrGroups.toCyclicGroupFamily.Desc) d).mp hd
  subst hd'
  change 1 < (11 : ℕ) ∧ (11 : ℕ).minFac ≤ 11
  exact ⟨by decide, Nat.minFac_le (by decide)⟩

private theorem tls13FS_adv_half {G : Type} [AddCommGroup G] {q : ℕ} [NeZero q] [Module (ZMod q) G]
    (S : TLS13Scheme G q (BitString 1) Unit (BitString 1) (BitString 1) Unit Unit Bool)
    (hkg : S.sigKeyGen = pure ((), ())) (hss : ∀ sk m, S.sigSign sk m = pure m.isEmpty)
    (hsv : ∀ pk m σ, S.sigVerify pk m σ = decide (σ = m.isEmpty))
    (hExp : ∀ k l₁ l₂ d, S.expand k l₁ d = S.expand k l₂ d) :
    let A : TLS13Scheme.TLS13FSAdversary G (BitString 1) Unit Bool (BitString 1)
        Unit Unit Unit Unit :=
      ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩,
        fun _ _ out => pure (match out with | some (kc, ks) => decide (kc = ks) | none => false)⟩
    Experiment.advantage (S.tls13FSExperiment A false) (S.tls13FSExperiment A true) =
      (1 / 2 : ℝ≥0) := by
  intro A
  let mkFl (x y : ZMod q) (rC rS : BitString 1) :
      TLS13ServerFlight G (BitString 1) Unit Bool (BitString 1) :=
    let ch : TLS13ClientHello _ _ := ⟨rC, x • S.g⟩
    let sh : TLS13ServerHello _ _ := ⟨rS, y • S.g⟩
    let sig := (S.cvSignMsg ⟨ch, sh, S.serverEE, S.serverCert⟩).isEmpty
    let sHTS := S.expand (S.extractDH S.derivedEarly (y • (x • S.g))) .sHsTraffic (S.hsHash ch sh)
    let tag := S.mac (S.deriveFinishedKey sHTS)
      (S.finHash ⟨⟨ch, sh, S.serverEE, S.serverCert⟩, sig⟩)
    ⟨sh, S.serverEE, S.serverCert, sig, tag⟩
  have hcf : ∀ (x y : ZMod q) (rC rS : BitString 1),
      ∃ tFull ksC, S.clientFinish () x ⟨rC, x • S.g⟩ (mkFl x y rC rS) = some (tFull, ksC) ∧
        ksC.clientAppTrafficSecret = ksC.serverAppTrafficSecret := by
    intro x y rC rS
    have hdh : x • (y • S.g) = y • (x • S.g) := by rw [smul_smul, smul_smul, mul_comm]
    refine ⟨⟨⟨⟨⟨rC, x • S.g⟩, (mkFl x y rC rS).sh, S.serverEE, S.serverCert⟩,
        (mkFl x y rC rS).certVerify⟩, (mkFl x y rC rS).finished⟩,
      S.deriveKeySchedule (x • (y • S.g)) (S.hsHash ⟨rC, x • S.g⟩ ⟨rS, y • S.g⟩)
        (S.apHash ⟨⟨⟨⟨rC, x • S.g⟩, (mkFl x y rC rS).sh, S.serverEE, S.serverCert⟩,
          (mkFl x y rC rS).certVerify⟩, (mkFl x y rC rS).finished⟩), ?_,
      hExp _ .cApTraffic .sApTraffic _⟩
    simp only [TLS13Scheme.clientFinish, TLS13Scheme.deriveKeySchedule, mkFl, hsv, hdh,
      decide_true, Bool.true_and, ↓reduceIte]
  have hreal : ProbComp.eval (S.tls13FSExperiment A false) true = 1 := by
    have hpmf : ProbComp.eval (S.tls13FSExperiment A false) = PMF.pure true := by
      simp only [TLS13Scheme.tls13FSExperiment, TLS13Scheme.clientInit, TLS13Scheme.serverRespond,
        A, hkg, hss, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind]
      refine (congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.bind _) (funext fun rC => congrArg (PMF.bind _) (funext fun rS => by
          obtain ⟨_, _, h1, h2⟩ := hcf x y rC rS
          dsimp only [mkFl] at h1
          rw [h1]
          dsimp only
          rw [h2, decide_eq_true rfl, ProbComp.eval_pure]))))).trans ?_
      simp only [PMF.bind_const]
    rw [hpmf]
    simp only [PMF.pure_apply, ↓reduceIte]
  have hideal : ProbComp.eval (S.tls13FSExperiment A true) true = (1 / 2 : ℝ≥0∞) := by
    have hpmf : ProbComp.eval (S.tls13FSExperiment A true) =
        ProbComp.eval (ProbComp.uniform (BitString 1 × BitString 1) >>= fun k =>
          pure (decide (k.1 = k.2))) := by
      simp only [TLS13Scheme.tls13FSExperiment, TLS13Scheme.clientInit, TLS13Scheme.serverRespond,
        A, hkg, hss, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      refine (congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y =>
        congrArg (PMF.bind _) (funext fun rC => congrArg (PMF.bind _) (funext fun rS =>
          show _ = ProbComp.eval (ProbComp.uniform (BitString 1) >>= fun kc =>
            ProbComp.uniform (BitString 1) >>= fun ks => pure (decide (kc = ks))) by
            obtain ⟨_, _, h1, _⟩ := hcf x y rC rS
            dsimp only [mkFl] at h1
            rw [h1]))))).trans ?_
      simp only [PMF.bind_const, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        ← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hpmf]
    exact eval_uniform_bitString1_pair_pred (fun a b => decide (a = b)) (by decide)
  ext
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal, hideal]
  norm_num

/-- Negative non-triviality witness for `tls13FSExperiment`: on `tls13SchnorrScheme ⟨1, schnorrD23⟩`
(whose `expand` ignores the RFC 8446 label, so `cApTraffic = sApTraffic`), a passive adversary
checking `kc = ks` achieves exact forward-secrecy distinguishing advantage `1 / 2 > 0`. -/
private example :
    let p : SchnorrParam := ⟨1, schnorrD23⟩
    let A : TLS13Scheme.TLS13FSAdversary (schnorrGroups.Carrier p.groupParameters)
        (BitString 1) Unit Bool (BitString 1) Unit Unit Unit Unit :=
      ⟨⟨fun _ ch => pure (ch, ()), fun _ fl => pure (fl, ())⟩,
        fun _ _ out => pure (match out with | some (kc, ks) => decide (kc = ks) | none => false)⟩
    Experiment.advantage
      ((tls13SchnorrScheme p).tls13FSExperiment A false)
      ((tls13SchnorrScheme p).tls13FSExperiment A true) = (1 / 2 : ℝ≥0) :=
  tls13FS_adv_half (tls13SchnorrScheme ⟨1, schnorrD23⟩) rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- Negative non-triviality witness for `noiseXXFSExperiment`: on
`noiseSchnorrScheme ⟨1, schnorrD23⟩` (whose `splitOp` outputs `(ck, !ck)`), checking
`keys.2 = bitStringNot keys.1` achieves exact forward-secrecy distinguishing advantage `1 / 2 > 0`.
-/
private example :
    let p : SchnorrParam := ⟨1, schnorrD23⟩
    let A : NoiseXXScheme.NoiseXXFSAdversary
        (schnorrGroups.Carrier p.groupParameters) (schnorrGroups.order p.groupParameters)
        (BitString 1) (BitString 1) (schnorrGroups.Carrier p.groupParameters) (BitString 1) :=
      fun v => pure (decide (v.challengeKeys.2 = bitStringNot v.challengeKeys.1))
    Experiment.advantage
      ((noiseSchnorrScheme p).noiseXXFSExperiment A false)
      ((noiseSchnorrScheme p).noiseXXFSExperiment A true) = (1 / 2 : ℝ≥0) := by
  intro p A
  have hreal_pmf : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A false) =
      PMF.pure true := by
    simp only [NoiseXXScheme.noiseXXFSExperiment, NoiseXXScheme.buildFromEE, NoiseXXScheme.split,
      noiseSchnorrScheme, A, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      decide_true]
    simp only [PMF.bind_const]
  have hreal : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A false) true = 1 := by
    rw [hreal_pmf]
    simp only [PMF.pure_apply, ↓reduceIte]
  have hideal : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A true) true =
      (1 / 2 : ℝ≥0∞) := by
    have hideal_pmf : ProbComp.eval ((noiseSchnorrScheme p).noiseXXFSExperiment A true) =
        ProbComp.eval (ProbComp.uniform (BitString 1 × BitString 1) >>= fun k =>
          pure (decide (k.2 = bitStringNot k.1))) := by
      let body := ProbComp.eval (ProbComp.uniform (BitString 1 × BitString 1) >>= fun k =>
        pure (decide (k.2 = bitStringNot k.1)))
      trans (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ =>
        (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ =>
          (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ =>
            (ProbComp.eval ($ᵗ ZMod (schnorrGroups.order p.groupParameters))).bind fun _ => body
      · simp only [NoiseXXScheme.noiseXXFSExperiment, A, ↓reduceIte, ProbComp.eval_bind,
          ProbComp.eval_pure, body]
        rfl
      · simp only [PMF.bind_const]
        rfl
    rw [hideal_pmf]
    exact eval_uniform_bitString1_pair_pred (fun a b => decide (b = bitStringNot a)) (by decide)
  ext
  rw [Experiment.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal, hideal]
  norm_num

end SchnorrWitness

end Cslib.Crypto.Protocols.Handshake
