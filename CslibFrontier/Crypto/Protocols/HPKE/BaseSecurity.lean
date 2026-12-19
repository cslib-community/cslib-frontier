/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Sum.Lift
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# RFC 9180 HPKE Base-Mode `IND-CCA2` Security Reduction and PPT Certificates

This module formalizes the concrete game-hop `IND-CCA2` security reduction and strict-PPT /
strict oracle-PPT reduction efficiency certificates for single-shot Base-mode Hybrid Public Key
Encryption (RFC 9180, Section 6.1; Alwen, Blanchet, Hauck, Kiltz, Lipp, and Riepel, EUROCRYPT
2021, Sections 5–6). Auth-mode Insider-`IND-CCA2`, Auth-mode sender authentication, direct
RFC 9180 `DHKEM`/`HPKESuiteParams` instantiations, and checked negative attack witnesses are built
on top of this module in `CslibFrontier.Crypto.Protocols.HPKE.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.HPKEBaseChoice`, `Cslib.Crypto.Protocols.HPKE.HPKEBaseQuery`,
  `Cslib.Crypto.Protocols.HPKE.HPKEBaseCCAAdv`, `Cslib.Crypto.Protocols.HPKE.AEADChoice`,
  `Cslib.Crypto.Protocols.HPKE.AEADCCAAdv`: word-level Base-mode HPKE and AEAD CCA2 records.
* `Cslib.Crypto.Protocols.HPKE.hpkeBaseIndCca2Exp`, `Cslib.Crypto.Protocols.HPKE.kemIndCcaExp`,
  `Cslib.Crypto.Protocols.HPKE.kdfPrfExp`, `Cslib.Crypto.Protocols.HPKE.aeadIndCcaExp`:
  Base-mode HPKE, KEM-CCA, KDF-PRF, and AEAD-CCA experiments.
* `Cslib.Crypto.Protocols.HPKE.hpkeBaseKemRed`, `Cslib.Crypto.Protocols.HPKE.hpkeBaseKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.hpkeBaseAeadRed`: explicit Base-mode reductions.

## Main results

* `Cslib.Crypto.Protocols.HPKE.hpkeBase_indCca2_adv_le`: concrete Base-mode HPKE `IND-CCA2`
  game-hop bound.
* `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeBaseKemRed`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeBaseKdfRed`,
  `Cslib.Crypto.Protocols.HPKE.isPPTOn_hpkeBaseAeadRed_choose`,
  `Cslib.Crypto.Protocols.HPKE.isOraclePPTOn_hpkeBaseAeadRed_guess`: strict-PPT / oracle-PPT
  certificates for all three Base-mode reductions.

## References

* R. Barnes, K. Bhargavan, B. Lipp, and C. Wood, *Hybrid Public Key Encryption*, IETF RFC 9180,
  February 2022, Section 6.1.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, and D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, Sections 5–6.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 9.5 and 12.7.
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-level encodings, records, and Base-mode HPKE `IND-CCA2` games -/

/-- Phase-1 choice output of a Base-mode HPKE `IND-CCA2` adversary. -/
structure HPKEBaseChoice where
  /-- First challenge plaintext (`bit = false`). -/
  msg₀ : List Bool
  /-- Second challenge plaintext (`bit = true`). -/
  msg₁ : List Bool
  /-- Application context string `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- Saved adversary state passed from Phase 1 to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `HPKEBaseChoice`. -/
enc_structure encHPKEBaseChoice : HPKEBaseChoice where
  msg₀ : encBits, msg₁ : encBits, info : encBits, aad : encBits, state : encBits

/-- Decryption oracle query `(enc, info, aad, ct)` in Base-mode HPKE `IND-CCA2`. -/
structure HPKEBaseQuery where
  /-- Encapsulated KEM ciphertext `enc`. -/
  enc : List Bool
  /-- Application context string `info`. -/
  info : List Bool
  /-- AEAD associated data `aad`. -/
  aad : List Bool
  /-- AEAD ciphertext `ct`. -/
  ct : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `HPKEBaseQuery`. -/
enc_structure encHPKEBaseQuery : HPKEBaseQuery where
  enc : encBits, info : encBits, aad : encBits, ct : encBits

/-- Unpack a word-level Base-mode decryption query `(enc, info, aad, ct)` via repeated
`undelimit`/`dropDelimited`, left-inverting `encHPKEBaseQuery`. -/
@[expose] def unpackHPKEBaseQuery (w : List Bool) : HPKEBaseQuery :=
  let enc := undelimit w
  let r₁ := dropDelimited w
  let info := undelimit r₁
  let r₂ := dropDelimited r₁
  ⟨enc, info, undelimit r₂, dropDelimited r₂⟩

/-- `unpackHPKEBaseQuery` left-inverts `encHPKEBaseQuery`. -/
theorem unpackHPKEBaseQuery_enc (q : HPKEBaseQuery) :
    unpackHPKEBaseQuery (encHPKEBaseQuery q) = q := by
  cases q
  simp [unpackHPKEBaseQuery, encHPKEBaseQuery_apply, encProd_apply, encBits_apply]

/-- Decode `encSilentOption encBits` back to `Option (List Bool)`. -/
@[expose] def decSilentOptionBits (w : List Bool) : Option (List Bool) :=
  if w.isEmpty then none else some w.tail

@[simp] theorem decSilentOptionBits_enc (o : Option (List Bool)) :
    decSilentOptionBits (encSilentOption encBits o) = o := by
  cases o <;> rfl

/-- Decode a framed `(key, nonce)` bit-string pair encoded with `encProd encBits encBits`. -/
@[expose] def unpackPairBits (w : List Bool) : List Bool × List Bool :=
  (undelimit w, dropDelimited w)

/-- `unpackPairBits` left-inverts `encProd encBits encBits`. -/
theorem unpackPairBits_enc (p : List Bool × List Bool) :
    unpackPairBits (encProd encBits encBits p) = p := by
  cases p
  simp [unpackPairBits, encProd_apply, encBits_apply]

/-- Framed encoding of a 3-tuple of bit strings `(a, b, c)` (framing `a` and `b`). -/
abbrev encTripleBits : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Framed encoding of the 4-argument AEAD call `(((key, msgOrCt), aad), nonce)` (framing the
first three bit strings left-associated). -/
abbrev encAEADInputBits : ((List Bool × List Bool) × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd (encProd encBits encBits) encBits) encBits

/-- Framed encoding of `KEM.Challenge (List Bool) (List Bool) (List Bool)` (`pk`, `ct`, `key`). -/
enc_structure encKEMChallengeBits : KEM.Challenge (List Bool) (List Bool) (List Bool) where
  pk : encBits, ct : encBits, key : encBits

/-- Two-stage adaptive chosen-ciphertext adversary for Base-mode single-shot HPKE. -/
structure HPKEBaseCCAAdv where
  /-- Phase 1: given recipient public key `pk`, query `OpenBase` and emit `HPKEBaseChoice`. -/
  choose : List Bool → FunctionOracleComp Unit HPKEBaseChoice
  /-- Phase 2: given `(state, enc*, ct*)`, query `OpenBase` (excluding the challenge) and guess. -/
  guess : List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Phase-1 choice output of a one-time nonce-based AEAD `IND-CCA2` adversary. -/
structure AEADChoice where
  /-- First challenge plaintext (`bit = false`). -/
  msg₀ : List Bool
  /-- Second challenge plaintext (`bit = true`). -/
  msg₁ : List Bool
  /-- Challenge associated data `aad`. -/
  aad : List Bool
  /-- Saved adversary state passed to Phase 2. -/
  state : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `AEADChoice`. -/
enc_structure encAEADChoice : AEADChoice where
  msg₀ : encBits, msg₁ : encBits, aad : encBits, state : encBits

/-- Two-stage one-time adaptive chosen-ciphertext adversary for nonce-based AEAD. -/
structure AEADCCAAdv where
  /-- Phase 1: choose challenge messages, associated data, and saved state. -/
  choose : ProbComp AEADChoice
  /-- Phase 2: given `(state, ct*)`, query AEAD decryption (excluding `(aad*, ct*)`) and guess. -/
  guess : List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Word-level Base-mode `OpenBase` evaluation on an unpacked query. -/
@[expose] def hpkeBaseOpenFn
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk : List Bool) (q : HPKEBaseQuery) : Option (List Bool) :=
  (E.decaps sk q.enc).bind fun ss =>
    let kn := ks ss q.info
    aead.decrypt kn.1 q.ct q.aad kn.2

/-- Stateless Phase-1 decryption oracle for Base-mode HPKE `IND-CCA2`. -/
@[expose] def hpkeBasePhase1Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk : List Bool) (req : Unit × List Bool) : List Bool :=
  encSilentOption encBits (hpkeBaseOpenFn E ks aead sk (unpackHPKEBaseQuery req.2))

/-- Stateless Phase-2 decryption oracle for Base-mode HPKE `IND-CCA2`, rejecting the exact
challenge tuple `(enc*, info*, aad*, ct*)`. -/
@[expose] def hpkeBasePhase2Oracle
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sk encStar infoStar aadStar ctStar : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := unpackHPKEBaseQuery req.2
  if q == ⟨encStar, infoStar, aadStar, ctStar⟩ then []
  else encSilentOption encBits (hpkeBaseOpenFn E ks aead sk q)

/-- **Base-mode single-shot HPKE `IND-CCA2` experiment** (Alwen et al., EUROCRYPT 2021, §5–6):
samples `(pk, sk) ← E.keyGen`, runs Phase 1 against `hpkeBasePhase1Oracle`, checks `valid`, seals
`if bit then msg₁ else msg₀` using `E.encaps pk`, `ks`, and `aead.encrypt`, and runs Phase 2
against `hpkeBasePhase2Oracle`. -/
@[expose] noncomputable def hpkeBaseIndCca2Exp
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E ks aead keys.2 req)
  if valid choice.msg₀ choice.msg₁ then
    let encOut ← E.encaps keys.1
    let kn := ks encOut.2 choice.info
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (hpkeBasePhase2Oracle E ks aead keys.2 encOut.1 choice.info choice.aad ctStar req)
  else
    return false

/-- **KEM `IND-CCA` experiment** (extending `Cslib.Crypto.KEM.cpaExperiment` with a decapsulation
oracle rejecting the challenge ciphertext `enc*`). -/
@[expose] noncomputable def kemIndCcaExp
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (D : KEM.Challenge (List Bool) (List Bool) (List Bool) → FunctionOracleComp Unit Bool)
    (bit : Bool) : Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let ssChal ← if bit then sampleSS else pure encOut.2
  (D ⟨keys.1, encOut.1, ssChal⟩).run fun req =>
    if req.2 == encOut.1 then pure []
    else pure (encSilentOption encBits (E.decaps keys.2 req.2))

/-- **KDF `PRF` experiment**: in world `false` answers query `info` with
`encProd encBits encBits (ks ss info)` for `ss ← sampleSS`; in world `true` answers via a lazy
random table `cachedSamplerOracle` over `encProd encBits encBits <$> sampleKN`. -/
@[expose] noncomputable def kdfPrfExp
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (D : FunctionOracleComp Unit Bool) (bit : Bool) : Experiment :=
  if bit then
    Prod.fst <$>
      (D.runState fun req =>
        cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleKN) req.2).run []
  else do
    let ss ← sampleSS
    D.run fun req => pure (encProd encBits encBits (ks ss req.2))

/-- **One-time nonce-based AEAD `IND-CCA2` experiment**: draws `(k*, n*) ← sampleKN`, runs
`A.choose`, encrypts `if bit then msg₁ else msg₀`, and runs `A.guess` against a Phase-2 decryption
oracle rejecting `(aad*, ct*)`. -/
@[expose] noncomputable def aeadIndCcaExp
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKN : ProbComp (List Bool × List Bool))
    (valid : List Bool → List Bool → Bool) (A : AEADCCAAdv) (bit : Bool) : Experiment := do
  let kn ← sampleKN
  let choice ← A.choose
  if valid choice.msg₀ choice.msg₁ then
    let ctStar := aead.encrypt kn.1 (if bit then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state ctStar).run fun req =>
      let p := unpackPairBits req.2
      if p == (choice.aad, ctStar) then pure []
      else pure (encSilentOption encBits (aead.decrypt kn.1 p.2 p.1 kn.2))
  else
    return false

/-! ### 2. Explicit Base-mode reductions and game-hop proof -/

/-- Stateless KEM-CCA oracle handler simulating `OpenBase` using `ch.key` on `q.enc == ch.ct` and
calling the external KEM decapsulation oracle (capped at `ssLen + 1` bits) otherwise. -/
private def kemRedHandler
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (ssLen : ℕ) (encStar ssChal : List Bool) (forbid : Option HPKEBaseQuery)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := unpackHPKEBaseQuery req.2
  if forbid == some q then pure []
  else if q.enc == encStar then
    let kn := ks ssChal q.info
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else do
    let raw ← List.take (ssLen + 1) <$> ProbOracleComp.query ((), q.enc)
    match decSilentOptionBits raw with
    | none => pure []
    | some ss =>
      let kn := ks ss q.info
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))

/-- **Explicit Base-mode KEM `IND-CCA` reduction** (hidden-bit XOR distinguisher): given KEM
challenge `ch = (pk, enc*, ss_chal)` and a KEM decapsulation oracle, draws a fair challenge bit
`b`, simulates both phases of `A` (substituting `ch.key` whenever `q.enc = ch.ct`), and outputs
`guess ^^ b`. -/
noncomputable def hpkeBaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEBaseCCAAdv)
    (ch : KEM.Challenge (List Bool) (List Bool) (List Bool)) : FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let choice ← OracleComp.interpret
    (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (kemRedHandler ks aead ssLen ch.ct ch.key none))
    (A.choose ch.pk)
  let guess ←
    if valid choice.msg₀ choice.msg₁ then
      let kn := ks ch.key choice.info
      let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (kemRedHandler ks aead ssLen ch.ct ch.key
            (some ⟨ch.ct, choice.info, choice.aad, ctStar⟩)))
        (A.guess choice.state ch.ct ctStar)
    else
      pure false
  return guess ^^ b

/-- Stateless KDF-PRF handler simulating Phase-2 `OpenBase`: rejects the challenge tuple, calls the
external KDF-PRF oracle (capped at `knCap` bits) when `q.enc == encStar`, and runs local
`E.decaps` otherwise. -/
private def kdfRedPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (knCap : ℕ) (sk encStar infoStar aadStar ctStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := unpackHPKEBaseQuery req.2
  if q == ⟨encStar, infoStar, aadStar, ctStar⟩ then pure []
  else if q.enc == encStar then do
    let raw ← List.take knCap <$> ProbOracleComp.query ((), q.info)
    let kn := unpackPairBits raw
    pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2))
  else
    pure (encSilentOption encBits (hpkeBaseOpenFn E ks aead sk q))

/-- **Explicit Base-mode KDF `PRF` reduction** (hidden-bit XOR distinguisher): generates
`(pk, sk)` locally, answers Phase 1 locally via `hpkeBasePhase1Oracle`, samples `enc*`, queries
the KDF-PRF oracle at `info*` and on every Phase-2 query with `q.enc = enc*`, and outputs
`guess ^^ b`. -/
noncomputable def hpkeBaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (knCap : ℕ) (A : HPKEBaseCCAAdv) :
    FunctionOracleComp Unit Bool := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let keys ← ProbOracleComp.sample E.keyGen
  let choice ← ProbOracleComp.sample ((A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E ks aead keys.2 req))
  let guess ←
    if valid choice.msg₀ choice.msg₁ then do
      let encOut ← ProbOracleComp.sample (E.encaps keys.1)
      let rawStar ← List.take knCap <$> ProbOracleComp.query ((), choice.info)
      let knStar := unpackPairBits rawStar
      let ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀)
        choice.aad knStar.2
      OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (kdfRedPhase2Handler E ks aead knCap keys.2 encOut.1 choice.info choice.aad ctStar))
        (A.guess choice.state encOut.1 ctStar)
    else
      pure false
  return guess ^^ b

/-- Saved state carried between `hpkeBaseAeadRed.choose` and `hpkeBaseAeadRed.guess`. -/
private structure AeadRedState where
  sk : List Bool
  encStar : List Bool
  infoStar : List Bool
  aadStar : List Bool
  advState : List Bool
  deriving DecidableEq

private enc_structure encAeadRedState : AeadRedState where
  sk : encBits, encStar : encBits, infoStar : encBits, aadStar : encBits, advState : encBits

private def unpackAeadRedState (w : List Bool) : AeadRedState :=
  let sk := undelimit w
  let r₁ := dropDelimited w
  let encStar := undelimit r₁
  let r₂ := dropDelimited r₁
  let infoStar := undelimit r₂
  let r₃ := dropDelimited r₂
  ⟨sk, encStar, infoStar, undelimit r₃, dropDelimited r₃⟩

private theorem unpackAeadRedState_enc (s : AeadRedState) :
    unpackAeadRedState (encAeadRedState s) = s := by
  cases s
  simp [unpackAeadRedState, encAeadRedState_apply, encProd_apply, encBits_apply]

/-- Stateful Phase-2 handler of `hpkeBaseAeadRed`: answers `enc' ≠ enc*` locally, forwards
`(enc*, info*)` queries to the external AEAD-CCA decryption oracle (capped at `ct.length + pad + 1`
bits), and lazily samples `(k', n') ← sampleKN` for `enc' = enc* ∧ info' ≠ info*`. -/
private noncomputable def aeadRedPhase2Handler
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (st : AeadRedState) (ctStar : List Bool)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) :=
  let q := unpackHPKEBaseQuery req.2
  if q == ⟨st.encStar, st.infoStar, st.aadStar, ctStar⟩ then
    pure ([], cache)
  else if q.enc == st.encStar then
    if q.info == st.infoStar then do
      let reply ← List.take (q.ct.length + pad + 1) <$>
        ProbOracleComp.query ((), encProd encBits encBits (q.aad, q.ct))
      pure (reply, cache)
    else do
      let res ← ProbOracleComp.sample
        (cachedSamplerOracle (fun _ => true) (encProd encBits encBits <$> sampleKN) q.info cache)
      let kn := unpackPairBits res.1
      pure (encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2), res.2)
  else
    pure (encSilentOption encBits (hpkeBaseOpenFn E ks aead st.sk q), cache)

/-- **Explicit Base-mode AEAD `IND-CCA2` reduction**: generates KEM keys, runs Phase 1 locally,
samples `enc*`, emits `(msg₀, msg₁, aad*)` to the AEAD-CCA challenger, and simulates Phase 2 using
the AEAD decryption oracle on `(enc*, info*)` and a local lazy sampler on `(enc*, info' ≠ info*)`.
-/
noncomputable def hpkeBaseAeadRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEBaseCCAAdv) : AEADCCAAdv where
  choose := do
    let keys ← E.keyGen
    let choice ← (A.choose keys.1).run fun req =>
      pure (hpkeBasePhase1Oracle E ks aead keys.2 req)
    let encOut ← E.encaps keys.1
    return ⟨choice.msg₀, choice.msg₁, choice.aad,
      encAeadRedState ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state⟩⟩
  guess state ctStar := do
    let st := unpackAeadRedState state
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (aeadRedPhase2Handler E ks sampleKN aead pad st ctStar))
      (A.guess st.advState st.encStar ctStar)).run []
    return res.1

/-! #### Hybrid games and exact distribution equivalences for Base-mode `IND-CCA2` -/

/-- Hybrid 1 (all queries with `enc*` use `ssRand`, both Phase 1 and Phase 2). -/
private noncomputable def baseHybrid1All
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let ssRand ← sampleSS
  let o1 (req : Unit × List Bool) : List Bool :=
    let q := unpackHPKEBaseQuery req.2
    if q.enc == encOut.1 then
      let kn := ks ssRand q.info
      encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
    else
      hpkeBasePhase1Oracle E ks aead keys.2 req
  let choice ← (A.choose keys.1).run fun req => pure (o1 req)
  if valid choice.msg₀ choice.msg₁ then
    let kn := ks ssRand choice.info
    let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (let q := unpackHPKEBaseQuery req.2
        if q == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then []
        else if q.enc == encOut.1 then
          let kn' := ks ssRand q.info
          encSilentOption encBits (aead.decrypt kn'.1 q.ct q.aad kn'.2)
        else
          hpkeBasePhase1Oracle E ks aead keys.2 req)
  else
    return false

/-- Hybrid 1 (Phase 1 uses real `OpenBase`; challenge and Phase 2 on `enc*` use `ssRand`). -/
private noncomputable def baseHybrid1
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let choice ← (A.choose keys.1).run fun req =>
    pure (hpkeBasePhase1Oracle E ks aead keys.2 req)
  if valid choice.msg₀ choice.msg₁ then
    let encOut ← E.encaps keys.1
    let ssRand ← sampleSS
    let kn := ks ssRand choice.info
    let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
    (A.guess choice.state encOut.1 ctStar).run fun req =>
      pure (let q := unpackHPKEBaseQuery req.2
        if q == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then []
        else if q.enc == encOut.1 then
          let kn' := ks ssRand q.info
          encSilentOption encBits (aead.decrypt kn'.1 q.ct q.aad kn'.2)
        else
          hpkeBasePhase1Oracle E ks aead keys.2 req)
  else
    return false

private theorem kemRedHandler_eval_eq
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {ssLen : ℕ} (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (sk encStar ssChal : List Bool) (forbid : Option HPKEBaseQuery) (req : Unit × List Bool) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun r : Unit × List Bool =>
          if r.2 == encStar then PMF.pure []
          else PMF.pure (encSilentOption encBits (E.decaps sk r.2))))
      (kemRedHandler ks aead ssLen encStar ssChal forbid req) =
    PMF.pure
      (let q := unpackHPKEBaseQuery req.2
       if forbid == some q then []
       else if q.enc == encStar then
         let kn := ks ssChal q.info
         encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
       else
         hpkeBasePhase1Oracle E ks aead sk req) := by
  dsimp only [kemRedHandler]
  set q := unpackHPKEBaseQuery req.2
  split_ifs with hforb henc
  · simp [OracleComp.evalWith_pure]
  · simp [OracleComp.evalWith_pure]
  · have htake : List.take (ssLen + 1) (encSilentOption encBits (E.decaps sk q.enc)) =
        encSilentOption encBits (E.decaps sk q.enc) := by
      apply List.take_of_length_le
      cases hdec : E.decaps sk q.enc with
      | none => simp
      | some ss =>
        have hlen := hSSLen sk q.enc ss hdec
        simp [encSilentOption, encBits_apply]
        omega
    simp only [OracleComp.evalWith_bind, OracleComp.evalWith_map, ProbOracleComp.query,
      OracleComp.evalWith_query, OracleComp.sumHandler, henc, Bool.false_eq_true, ↓reduceIte,
      PMF.pure_map, PMF.pure_bind, htake, decSilentOptionBits_enc]
    cases hdec : E.decaps sk q.enc with
    | none => simp [hpkeBasePhase1Oracle, hpkeBaseOpenFn, q, hdec, OracleComp.evalWith_pure]
    | some ss => simp [hpkeBasePhase1Oracle, hpkeBaseOpenFn, q, hdec, OracleComp.evalWith_pure]

private theorem eval_kemIndCcaExp_false
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {ssLen : ℕ}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (A : HPKEBaseCCAAdv) :
    ProbComp.eval (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) false) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (hpkeBaseIndCca2Exp E ks aead valid A b)).map fun g => g ^^ b := by
  simp only [kemIndCcaExp, hpkeBaseKemRed, hpkeBaseIndCca2Exp, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbOracleComp.evalWith_interpret_sumHandler, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_bind,
    apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval]
  pmf_swap with b
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have h1 : ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support,
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => OracleComp.evalWith
            (OracleComp.sumHandler ProbComp.unifOracle
              (fun r => if r.2 == encOut.1 then PMF.pure []
                else PMF.pure (encSilentOption encBits (E.decaps keys.2 r.2))))
            (kemRedHandler ks aead ssLen encOut.1 encOut.2 none req)))
        (A.choose keys.1) =
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => PMF.pure (hpkeBasePhase1Oracle E ks aead keys.2 req)))
        (A.choose keys.1) := by
    intro encOut henc
    congr 2
    funext req
    rw [kemRedHandler_eval_eq E ks aead hSSLen]
    congr 1
    dsimp only
    by_cases hq : (unpackHPKEBaseQuery req.2).enc = encOut.1
    · simp [hq, hpkeBasePhase1Oracle, hpkeBaseOpenFn, hCorr keys hkeys encOut henc]
    · simp [beq_eq_false_iff_ne.mpr hq]
  have h2 : ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support,
      ∀ choice : HPKEBaseChoice,
      let kn := ks encOut.2 choice.info
      let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => OracleComp.evalWith
            (OracleComp.sumHandler ProbComp.unifOracle
              (fun r => if r.2 == encOut.1 then PMF.pure []
                else PMF.pure (encSilentOption encBits (E.decaps keys.2 r.2))))
            (kemRedHandler ks aead ssLen encOut.1 encOut.2
              (some ⟨encOut.1, choice.info, choice.aad, ctStar⟩) req)))
        (A.guess choice.state encOut.1 ctStar) =
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => PMF.pure (hpkeBasePhase2Oracle E ks aead keys.2 encOut.1
            choice.info choice.aad ctStar req)))
        (A.guess choice.state encOut.1 ctStar) := by
    intro encOut henc choice
    dsimp only
    congr 2
    funext req
    rw [kemRedHandler_eval_eq E ks aead hSSLen]
    congr 1
    dsimp only [hpkeBasePhase2Oracle]
    set q := unpackHPKEBaseQuery req.2
    set qStar : HPKEBaseQuery := ⟨encOut.1, choice.info, choice.aad,
      aead.encrypt (ks encOut.2 choice.info).1 (if b then choice.msg₁ else choice.msg₀)
        choice.aad (ks encOut.2 choice.info).2⟩
    by_cases hforb : q = qStar
    · simp [hforb]
    · have h1' : (q == qStar) = false := beq_eq_false_iff_ne.mpr hforb
      have h2' : (some qStar == some q) = false :=
        beq_eq_false_iff_ne.mpr fun h => hforb (Option.some.inj h).symm
      simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
      by_cases heq : q.enc = encOut.1
      · simp [heq, hpkeBaseOpenFn, hCorr keys hkeys encOut henc]
      · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte,
          hpkeBasePhase1Oracle]
        rfl
  trans ((ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
    (OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun req => PMF.pure (hpkeBasePhase1Oracle E ks aead keys.2 req)))
      (A.choose keys.1)).bind fun choice =>
    (if valid choice.msg₀ choice.msg₁ = true then
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req => PMF.pure (hpkeBasePhase2Oracle E ks aead keys.2 encOut.1
            choice.info choice.aad
            (aead.encrypt (ks encOut.2 choice.info).1
              (if b then choice.msg₁ else choice.msg₀) choice.aad
              (ks encOut.2 choice.info).2) req)))
        (A.guess choice.state encOut.1
          (aead.encrypt (ks encOut.2 choice.info).1
            (if b then choice.msg₁ else choice.msg₀) choice.aad
            (ks encOut.2 choice.info).2))
    else PMF.pure false).bind fun g => PMF.pure (g ^^ b))
  · refine PMF.bind_congr_on_support _ _ _ fun encOut henc => ?_
    rw [h1 encOut henc]
    refine congrArg (PMF.bind _) (funext fun choice => ?_)
    cases valid choice.msg₀ choice.msg₁
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
    · simp only [↓reduceIte, h2 encOut henc choice]
  · rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun choice => ?_)
    cases valid choice.msg₀ choice.msg₁
    · simp [PMF.bind_const, PMF.map]
    · simp only [↓reduceIte, PMF.map_bind]
      rfl

private theorem eval_kemIndCcaExp_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {ssLen : ℕ}
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (A : HPKEBaseCCAAdv) :
    ProbComp.eval (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) true) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (baseHybrid1All E sampleSS ks aead valid A b)).map fun g => g ^^ b := by
  simp only [kemIndCcaExp, hpkeBaseKemRed, baseHybrid1All, ↓reduceIte,
    ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbOracleComp.evalWith_interpret_sumHandler, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_bind,
    apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval]
  pmf_swap with b keys encOut ssRand
  congr 1
  · congr 2
    funext req
    rw [kemRedHandler_eval_eq E ks aead hSSLen]
    simp
  · funext choice
    cases valid choice.msg₀ choice.msg₁
    · simp [PMF.map]
    · simp only [↓reduceIte, PMF.map]
      congr 1
      congr 2
      funext req
      rw [kemRedHandler_eval_eq E ks aead hSSLen]
      congr 1
      dsimp only
      set q := unpackHPKEBaseQuery req.2
      set qStar : HPKEBaseQuery := ⟨encOut.1, choice.info, choice.aad,
        aead.encrypt (ks ssRand choice.info).1 (if b then choice.msg₁ else choice.msg₀)
          choice.aad (ks ssRand choice.info).2⟩
      by_cases hf : q = qStar
      · simp [hf]
      · have h1' : (q == qStar) = false := beq_eq_false_iff_ne.mpr hf
        have h2' : (some qStar == some q) = false :=
          beq_eq_false_iff_ne.mpr fun h => hf (Option.some.inj h).symm
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]

private theorem advantage_baseHybrid1All_baseHybrid1_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv)
    {q₁ : ℕ} {γ : ℝ≥0} (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (b : Bool) :
    Experiment.advantage (baseHybrid1All E sampleSS ks aead valid A b)
      (baseHybrid1 E sampleSS ks aead valid A b) ≤ (q₁ : ℝ≥0) * γ := by
  simp only [Experiment.advantage, baseHybrid1All, baseHybrid1, ProbComp.eval_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun keys hkeys => ?_
  have hRhs :
      (ProbComp.eval ((A.choose keys.1).run fun req =>
        pure (hpkeBasePhase1Oracle E ks aead keys.2 req))).bind (fun choice =>
          ProbComp.eval (if valid choice.msg₀ choice.msg₁ then do
            let encOut ← E.encaps keys.1
            let ssRand ← sampleSS
            let kn := ks ssRand choice.info
            let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
            (A.guess choice.state encOut.1 ctStar).run fun req =>
              pure (let q := unpackHPKEBaseQuery req.2
                if q == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then []
                else if q.enc == encOut.1 then
                  let kn' := ks ssRand q.info
                  encSilentOption encBits (aead.decrypt kn'.1 q.ct q.aad kn'.2)
                else hpkeBasePhase1Oracle E ks aead keys.2 req)
          else return false)) =
      (ProbComp.eval sampleSS).bind fun ssRand =>
        (ProbComp.eval (E.encaps keys.1)).bind fun encOut =>
          (ProbComp.eval ((A.choose keys.1).run fun req =>
            pure (hpkeBasePhase1Oracle E ks aead keys.2 req))).bind fun choice =>
            if valid choice.msg₀ choice.msg₁ then
              let kn := ks ssRand choice.info
              let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀)
                choice.aad kn.2
              ProbComp.eval ((A.guess choice.state encOut.1 ctStar).run fun req =>
                pure (let q := unpackHPKEBaseQuery req.2
                  if q == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then []
                  else if q.enc == encOut.1 then
                    let kn' := ks ssRand q.info
                    encSilentOption encBits (aead.decrypt kn'.1 q.ct q.aad kn'.2)
                  else hpkeBasePhase1Oracle E ks aead keys.2 req))
            else PMF.pure false := by
    symm
    simp_rw [PMF.bind_comm (ProbComp.eval (E.encaps keys.1))]
    rw [PMF.bind_comm (ProbComp.eval sampleSS)]
    refine congrArg (PMF.bind _) (funext fun choice => ?_)
    cases valid choice.msg₀ choice.msg₁
    · simp [PMF.bind_const]
    · simp only [↓reduceIte, ProbComp.eval_bind]
      pmf_swap
  rw [hRhs, PMF.bind_comm (ProbComp.eval (E.encaps keys.1)) (ProbComp.eval sampleSS)]
  simp only [apply_ite ProbComp.eval, ProbComp.eval_pure]
  refine Game.advantage_bind_le_of_support _ _ _ fun ssRand _ => ?_
  have hbad : ∀ req : Unit × List Bool,
      (∑' encOut : List Bool × List Bool,
        (ProbComp.eval (E.encaps keys.1)) encOut *
          if decide ((unpackHPKEBaseQuery req.2).enc = encOut.1) then (1 : ENNReal) else 0) ≤
        (γ : ENNReal) := by
    intro req
    have hsum :
        (∑' encOut : List Bool × List Bool,
          (ProbComp.eval (E.encaps keys.1)) encOut *
            if decide ((unpackHPKEBaseQuery req.2).enc = encOut.1) then (1 : ENNReal) else 0) =
        ((ProbComp.eval (E.encaps keys.1)).map
          (fun p => decide (p.1 = (unpackHPKEBaseQuery req.2).enc))) true := by
      rw [PMF.map_apply]
      refine tsum_congr fun p => ?_
      by_cases hp : p.1 = (unpackHPKEBaseQuery req.2).enc
      · simp [hp]
      · have hp' : (unpackHPKEBaseQuery req.2).enc ≠ p.1 := fun h => hp h.symm
        simp [hp, hp']
    rw [hsum]
    have hpr := hEncGuess keys hkeys (unpackHPKEBaseQuery req.2).enc
    have hreal :
        (((ProbComp.eval (E.encaps keys.1)).map
          (fun p => decide (p.1 = (unpackHPKEBaseQuery req.2).enc))) true).toReal ≤ (γ : ℝ) := by
      simpa only [ProbComp.eval_map] using hpr
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_coe_nnreal] at hof
    exact hof
  have hrun := Game.run_bind_le_of_stateless (ProbComp.eval (E.encaps keys.1))
    (fun encOut (req : Unit × List Bool) =>
      let q := unpackHPKEBaseQuery req.2
      if q.enc == encOut.1 then
        let kn := ks ssRand q.info
        encSilentOption encBits (aead.decrypt kn.1 q.ct q.aad kn.2)
      else hpkeBasePhase1Oracle E ks aead keys.2 req)
    (fun req => hpkeBasePhase1Oracle E ks aead keys.2 req)
    (fun encOut req => decide ((unpackHPKEBaseQuery req.2).enc = encOut.1))
    (fun encOut choice =>
      if valid choice.msg₀ choice.msg₁ then
        let kn := ks ssRand choice.info
        let ctStar := aead.encrypt kn.1 (if b then choice.msg₁ else choice.msg₀) choice.aad kn.2
        ProbComp.eval ((A.guess choice.state encOut.1 ctStar).run fun req =>
          pure (let q := unpackHPKEBaseQuery req.2
            if q == ⟨encOut.1, choice.info, choice.aad, ctStar⟩ then []
            else if q.enc == encOut.1 then
              let kn' := ks ssRand q.info
              encSilentOption encBits (aead.decrypt kn'.1 q.ct q.aad kn'.2)
            else hpkeBasePhase1Oracle E ks aead keys.2 req))
      else PMF.pure false)
    (hQ₁ keys.1)
    (fun encOut req hfalse => by
      have hne : (unpackHPKEBaseQuery req.2).enc ≠ encOut.1 := by simpa using hfalse
      simp [beq_eq_false_iff_ne.mpr hne])
    hbad true
  have hne : ((q₁ : ENNReal) * (γ : ENNReal)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q₁) ENNReal.coe_ne_top
  have hadv := Game.advantage_le_of_apply_le hne hrun.1 hrun.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at hadv
  exact NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hadv)

private theorem eval_kdfPrfExp_false
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {knCap : ℕ}
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (A : HPKEBaseCCAAdv) :
    ProbComp.eval (kdfPrfExp ks sampleSS sampleKN
        (hpkeBaseKdfRed E ks aead valid knCap A) false) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A b)).map fun g => g ^^ b := by
  simp only [kdfPrfExp, hpkeBaseKdfRed, baseHybrid1, Bool.false_eq_true, ↓reduceIte,
    ProbOracleComp.eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbOracleComp.evalWith_interpret_sumHandler, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_bind,
    apply_ite (OracleComp.evalWith _), apply_ite ProbComp.eval]
  pmf_swap with b keys choice
  cases valid choice.msg₀ choice.msg₁
  · simp [PMF.bind_const, PMF.map]
  · simp only [↓reduceIte, OracleComp.evalWith_map, ProbOracleComp.query,
      OracleComp.evalWith_query, OracleComp.sumHandler, PMF.pure_map, PMF.pure_bind]
    pmf_swap with encOut ss
    have htake (info : List Bool) :
        List.take knCap (encProd encBits encBits (ks ss info)) =
          encProd encBits encBits (ks ss info) :=
      List.take_of_length_le (hKnCap ss info)
    simp only [htake, unpackPairBits_enc]
    congr 1
    congr 2
    funext req
    dsimp only [kdfRedPhase2Handler]
    by_cases h1 : (unpackHPKEBaseQuery req.2 ==
        ⟨encOut.1, choice.info, choice.aad,
          aead.encrypt (ks ss choice.info).1 (if b then choice.msg₁ else choice.msg₀)
            choice.aad (ks ss choice.info).2⟩) = true
    · simp only [h1, ↓reduceIte, OracleComp.evalWith_pure]
    · simp only [h1]
      by_cases h2 : ((unpackHPKEBaseQuery req.2).enc == encOut.1) = true
      · simp only [h2, ↓reduceIte, Bool.false_eq_true, OracleComp.evalWith_bind,
          OracleComp.evalWith_map, ProbOracleComp.query, OracleComp.evalWith_query,
          OracleComp.sumHandler, PMF.pure_map, PMF.pure_bind, htake, unpackPairBits_enc,
          OracleComp.evalWith_pure]
      · simp only [h2, ↓reduceIte, Bool.false_eq_true, OracleComp.evalWith_pure,
          hpkeBasePhase1Oracle]

/-- Helper for `eval_kdfPrfExp_true`: looking up `info` in `cache ++ [(infoStar, knStar)]` when
`infoStar` is absent from `cache`. -/
private theorem lookup_append_singleton_of_not_mem {infoStar knStar info : List Bool}
    {cache : List (List Bool × List Bool)} (habs : ∀ e ∈ cache, e.1 ≠ infoStar) :
    (cache ++ [(infoStar, knStar)]).lookup info =
      if info = infoStar then some knStar else cache.lookup info := by
  induction cache with
  | nil =>
    by_cases h : info = infoStar
    · subst h
      simp
    · simp [List.lookup, beq_eq_false_iff_ne.mpr h, h]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hhd : k ≠ infoStar := habs (k, v) List.mem_cons_self
    have htl : ∀ e ∈ tl, e.1 ≠ infoStar := fun e he => habs e (List.mem_cons_of_mem _ he)
    simp only [List.cons_append, List.lookup]
    by_cases hinfo : info = infoStar
    · subst hinfo
      have hne : (info == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hhd)
      simp only [hne, ↓reduceIte, ih htl]
    · simp only [hinfo, ↓reduceIte]
      cases hmatch : (info == k)
      · simpa only [hinfo, ↓reduceIte] using ih htl
      · rfl

private theorem eval_kdfPrfExp_true
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) {knCap pad : ℕ}
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad)
    (A : HPKEBaseCCAAdv) :
    ProbComp.eval (kdfPrfExp ks sampleSS sampleKN
        (hpkeBaseKdfRed E ks aead valid knCap A) true) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (aeadIndCcaExp aead sampleKN valid
          (hpkeBaseAeadRed E ks sampleKN aead pad A) b)).map fun g => g ^^ b := by
  simp only [kdfPrfExp, hpkeBaseKdfRed, aeadIndCcaExp, hpkeBaseAeadRed, ↓reduceIte,
    ProbComp.eval_map, ProbOracleComp.eval_runState, runWith_norm, eval_cachedSamplerOracle,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, unpackAeadRedState_enc]
  pmf_swap with b keys choice
  cases valid choice.msg₀ choice.msg₁
  · simp [PMF.bind_const, PMF.pure_map, runWith_norm]
  · simp only [↓reduceIte, runWith_norm, cachedDistOracle, Cslib.memoize, List.lookup_nil,
      pmf_norm]
    rw [PMF.bind_comm (ProbComp.eval sampleKN)]
    refine congrArg (PMF.bind _) (funext fun encOut => ?_)
    refine PMF.bind_congr_on_support _ _ _ fun knStar hknStar => ?_
    have htakeStar : List.take knCap (encProd encBits encBits knStar) =
        encProd encBits encBits knStar :=
      List.take_of_length_le (hKnSupp knStar hknStar)
    simp only [htakeStar, unpackPairBits_enc]
    set ctStar := aead.encrypt knStar.1 (if b then choice.msg₁ else choice.msg₀)
      choice.aad knStar.2
    have hbisim :
        (ProbOracleComp.runWith
          (fun req cache => ProbOracleComp.runWith
            (fun r c => cachedDistOracle (fun _ => true)
              ((ProbComp.eval sampleKN).map (encProd encBits encBits)) r.2 c)
            (kdfRedPhase2Handler E ks aead knCap keys.2 encOut.1 choice.info choice.aad ctStar req)
            cache)
          (A.guess choice.state encOut.1 ctStar)
          [(choice.info, encProd encBits encBits knStar)]).map Prod.fst =
        (ProbOracleComp.runWith
          (fun req cache =>
            (ProbOracleComp.runWith
              (fun r (s : Unit) =>
                let p := unpackPairBits r.2
                if p == (choice.aad, ctStar) then PMF.pure ([], s)
                else PMF.pure (encSilentOption encBits (aead.decrypt knStar.1 p.2 p.1 knStar.2), s))
              (aeadRedPhase2Handler E ks sampleKN aead pad
                ⟨keys.2, encOut.1, choice.info, choice.aad, choice.state⟩ ctStar req cache) ()).map
              fun z => (z.1.1, z.1.2))
          (A.guess choice.state encOut.1 ctStar) []).map Prod.fst := by
      symm
      refine ProbOracleComp.runWith_map_fst_of_invariant _ _
        (fun cache => cache ++ [(choice.info, encProd encBits encBits knStar)])
        (fun cache => ∀ e ∈ cache, e.1 ≠ choice.info ∧ e.2.length ≤ knCap) ?_ ?_ _ [] (by simp)
      · intro req cache hinv a cache' hmem
        dsimp only [aeadRedPhase2Handler] at hmem
        split_ifs at hmem with h1 h2 h3
        · simp only [runWith_norm, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv
        · simp only [runWith_norm] at hmem
          split_ifs at hmem with hforb
          · simp only [PMF.pure_map, PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            exact hmem.2 ▸ hinv
          · simp only [PMF.pure_map, PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
            exact hmem.2 ▸ hinv
        · simp only [runWith_norm, eval_cachedSamplerOracle, PMF.map_bind,
            PMF.pure_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          obtain ⟨res, hres, _, hcache'⟩ := hmem
          subst hcache'
          have hmemC : res ∈ (ProbComp.eval (cachedSamplerOracle (fun _ => true)
              (encProd encBits encBits <$> sampleKN)
              (unpackHPKEBaseQuery req.2).info cache)).support := by
            simpa [eval_cachedSamplerOracle, ProbComp.eval_map] using hres
          have hsup := cachedSamplerOracle_cache_of_mem_support hmemC
          rcases hsup with heq | ⟨_, hfresh, heq⟩
          · exact heq ▸ hinv
          · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
              hfresh, ProbComp.eval_map, pmf_norm, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hmemC
            obtain ⟨kn', hkn', hwEq⟩ := hmemC
            have hres1 : res.1 = encProd encBits encBits kn' := congrArg Prod.fst hwEq
            intro e he
            rw [heq] at he
            rcases List.mem_cons.mp he with rfl | htl
            · exact ⟨fun h => h3 (beq_iff_eq.mpr h), hres1 ▸ hKnSupp kn' hkn'⟩
            · exact hinv e htl
        · simp only [runWith_norm, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv
      · intro req cache hinv
        dsimp only [aeadRedPhase2Handler, kdfRedPhase2Handler]
        set q := unpackHPKEBaseQuery req.2
        split_ifs with h1 h2 h3
        · simp [runWith_norm]
        · have hne : (q.aad, q.ct) ≠ (choice.aad, ctStar) := by
            intro hpair
            have hqenc := eq_of_beq h2
            have hqinfo := eq_of_beq h3
            obtain ⟨haad, hct⟩ := Prod.mk.inj hpair
            have hqeq : q = ⟨encOut.1, choice.info, choice.aad, ctStar⟩ := by
              change HPKEBaseQuery.mk q.enc q.info q.aad q.ct = _
              rw [hqenc, hqinfo, haad, hct]
            exact h1 (beq_iff_eq.mpr hqeq)
          have htakePt : List.take (q.ct.length + pad + 1)
              (encSilentOption encBits (aead.decrypt knStar.1 q.ct q.aad knStar.2)) =
              encSilentOption encBits (aead.decrypt knStar.1 q.ct q.aad knStar.2) := by
            apply List.take_of_length_le
            cases hd : aead.decrypt knStar.1 q.ct q.aad knStar.2 with
            | none => simp
            | some m =>
              have hml := hPtLen knStar.1 q.ct q.aad knStar.2 m hd
              simp [encSilentOption, encBits_apply]
              omega
          have hinfoEq : q.info = choice.info := eq_of_beq h3
          have hlook := lookup_append_singleton_of_not_mem
            (knStar := encProd encBits encBits knStar)
            (info := q.info) (fun e he => (hinv e he).1)
          simp only [hinfoEq, ↓reduceIte] at hlook
          simp only [runWith_norm, unpackPairBits_enc, beq_eq_false_iff_ne.mpr hne,
            Bool.false_eq_true, ↓reduceIte, htakePt, cachedDistOracle, Cslib.memoize,
            hinfoEq, hlook, pmf_norm, htakeStar]
        · have hinfoNe : q.info ≠ choice.info := fun h => h3 (beq_iff_eq.mpr h)
          have hlook := lookup_append_singleton_of_not_mem
            (knStar := encProd encBits encBits knStar)
            (info := q.info) (fun e he => (hinv e he).1)
          simp only [hinfoNe, ↓reduceIte] at hlook
          simp only [runWith_norm, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte,
            Cslib.memoize, hlook, ProbComp.eval_map, pmf_norm]
          cases hcl : cache.lookup q.info with
          | some w =>
            obtain ⟨_, _, hsplit, _⟩ := List.lookup_eq_some_iff.mp hcl
            have hmemW : (q.info, w) ∈ cache := hsplit ▸ by simp
            have htakeW : List.take knCap w = w := List.take_of_length_le (hinv _ hmemW).2
            simp [htakeW]
          | none =>
            simp only [pmf_norm, List.cons_append]
            refine PMF.bind_congr_on_support _ _ _ fun kn' hkn' => ?_
            have htake' : List.take knCap (encProd encBits encBits kn') =
                encProd encBits encBits kn' :=
              List.take_of_length_le (hKnSupp kn' hkn')
            rw [htake']
        · simp [runWith_norm]
    have hfin := congrArg (PMF.map fun g => g ^^ b) hbisim
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hfin
    refine Eq.trans ?_ (hfin.trans ?_)
    · congr 2
      funext q state
      congr 1
      funext r s
      simp only [cachedDistOracle, ↓reduceIte, Cslib.memoize]
      cases List.lookup r.2 s with
      | some v => rfl
      | none => simp [pmf_norm]
    · congr 2
      funext req cache
      have hf :
          (fun (r : Unit × List Bool) (s : Unit) =>
            let p := unpackPairBits r.2
            if p == (choice.aad, ctStar) then PMF.pure ([], s)
            else PMF.pure (encSilentOption encBits (aead.decrypt knStar.1 p.2 p.1 knStar.2), s)) =
          (fun (r : Unit × List Bool) (s : Unit) =>
            PMF.pure
              ((let p := unpackPairBits r.2
                if p == (choice.aad, ctStar) then []
                else encSilentOption encBits (aead.decrypt knStar.1 p.2 p.1 knStar.2)), s)) := by
        funext r s
        dsimp only
        split_ifs <;> rfl
      rw [hf, ProbOracleComp.runWith_pure_state]
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.mk.eta, PMF.bind_pure,
        Function.comp_def, StateT.run]
      congr 2
      funext r
      split_ifs <;> rfl

/-- **Base-mode HPKE `IND-CCA2` concrete security bound** (RFC 9180, Section 6.1; Alwen et al.,
EUROCRYPT 2021, §5–6): for any correct KEM `E`, KDF key schedule `ks`, nonce-based AEAD `aead`,
and two-stage adaptive adversary `A` making at most `q₁` Phase-1 queries, the Base-mode HPKE
`IND-CCA2` distinguishing advantage is bounded by twice the KEM-CCA advantage of
`hpkeBaseKemRed`, plus the Phase-1 ciphertext-guessing loss `2 * q₁ * γ`, plus twice the KDF-PRF
advantage of `hpkeBaseKdfRed`, plus the one-time AEAD-CCA advantage of `hpkeBaseAeadRed`. -/
theorem hpkeBase_indCca2_adv_le
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool)) (hCorr : E.Correct)
    (sampleSS : ProbComp (List Bool)) (sampleKN : ProbComp (List Bool × List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (A : HPKEBaseCCAAdv)
    {q₁ ssLen knCap pad : ℕ} {γ : ℝ≥0}
    (hQ₁ : ∀ pk, (A.choose pk).IsQueryBounded q₁)
    (hEncGuess : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> E.encaps keys.1] ≤ (γ : ℝ))
    (hSSLen : ∀ sk c ss, E.decaps sk c = some ss → ss.length ≤ ssLen)
    (hKnCap : ∀ ss info, (encProd encBits encBits (ks ss info)).length ≤ knCap)
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hPtLen : ∀ k ct aad n m, aead.decrypt k ct aad n = some m → m.length ≤ ct.length + pad) :
    Experiment.advantage (hpkeBaseIndCca2Exp E ks aead valid A false)
        (hpkeBaseIndCca2Exp E ks aead valid A true) ≤
      2 * Experiment.advantage
          (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) false)
          (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) true) +
        2 * (q₁ : ℝ≥0) * γ +
        2 * Experiment.advantage
          (kdfPrfExp ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) false)
          (kdfPrfExp ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) true) +
        Experiment.advantage
          (aeadIndCcaExp aead sampleKN valid (hpkeBaseAeadRed E ks sampleKN aead pad A) false)
          (aeadIndCcaExp aead sampleKN valid (hpkeBaseAeadRed E ks sampleKN aead pad A) true) := by
  have hHop1 :
      Experiment.advantage (hpkeBaseIndCca2Exp E ks aead valid A false)
          (hpkeBaseIndCca2Exp E ks aead valid A true) ≤
        2 * Experiment.advantage
            (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) false)
            (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) true) +
          Experiment.advantage (baseHybrid1All E sampleSS ks aead valid A false)
            (baseHybrid1All E sampleSS ks aead valid A true) := by
    simp only [Experiment.advantage,
      eval_kemIndCcaExp_false E hCorr sampleSS ks aead valid hSSLen A,
      eval_kemIndCcaExp_true E sampleSS ks aead valid hSSLen A]
    exact Game.advantage_le_two_mul_uniform_bool_xor
      (fun b => ProbComp.eval (hpkeBaseIndCca2Exp E ks aead valid A b))
      (fun b => ProbComp.eval (baseHybrid1All E sampleSS ks aead valid A b))
  have hHop15 :
      Experiment.advantage (baseHybrid1All E sampleSS ks aead valid A false)
          (baseHybrid1All E sampleSS ks aead valid A true) ≤
        2 * (q₁ : ℝ≥0) * γ +
          Experiment.advantage (baseHybrid1 E sampleSS ks aead valid A false)
            (baseHybrid1 E sampleSS ks aead valid A true) := by
    have hF := advantage_baseHybrid1All_baseHybrid1_le E sampleSS ks aead valid A hQ₁ hEncGuess
      false
    have hT := advantage_baseHybrid1All_baseHybrid1_le E sampleSS ks aead valid A hQ₁ hEncGuess
      true
    calc Experiment.advantage (baseHybrid1All E sampleSS ks aead valid A false)
            (baseHybrid1All E sampleSS ks aead valid A true)
        ≤ (q₁ : ℝ≥0) * γ +
            Experiment.advantage (baseHybrid1 E sampleSS ks aead valid A false)
              (baseHybrid1 E sampleSS ks aead valid A true) + (q₁ : ℝ≥0) * γ := by
          game_trans [ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A false),
            ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A true)] using [hF, le_rfl, hT]
      _ = 2 * (q₁ : ℝ≥0) * γ +
            Experiment.advantage (baseHybrid1 E sampleSS ks aead valid A false)
              (baseHybrid1 E sampleSS ks aead valid A true) := by ring
  have hHop2 :
      Experiment.advantage (baseHybrid1 E sampleSS ks aead valid A false)
          (baseHybrid1 E sampleSS ks aead valid A true) ≤
        2 * Experiment.advantage
            (kdfPrfExp ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) false)
            (kdfPrfExp ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) true) +
          Experiment.advantage
            (aeadIndCcaExp aead sampleKN valid
              (hpkeBaseAeadRed E ks sampleKN aead pad A) false)
            (aeadIndCcaExp aead sampleKN valid
              (hpkeBaseAeadRed E ks sampleKN aead pad A) true) := by
    simp only [Experiment.advantage,
      eval_kdfPrfExp_false E sampleSS sampleKN ks aead valid hKnCap A,
      eval_kdfPrfExp_true E sampleSS sampleKN ks aead valid hKnSupp hPtLen A]
    exact Game.advantage_le_two_mul_uniform_bool_xor
      (fun b => ProbComp.eval (baseHybrid1 E sampleSS ks aead valid A b))
      (fun b => ProbComp.eval (aeadIndCcaExp aead sampleKN valid
        (hpkeBaseAeadRed E ks sampleKN aead pad A) b))
  calc _ ≤ _ := hHop1
    _ ≤ 2 * Experiment.advantage
            (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) false)
            (kemIndCcaExp E sampleSS (hpkeBaseKemRed ks aead valid ssLen A) true) +
          (2 * (q₁ : ℝ≥0) * γ +
            (2 * Experiment.advantage
              (kdfPrfExp ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) false)
              (kdfPrfExp ks sampleSS sampleKN (hpkeBaseKdfRed E ks aead valid knCap A) true) +
            Experiment.advantage
              (aeadIndCcaExp aead sampleKN valid
                (hpkeBaseAeadRed E ks sampleKN aead pad A) false)
              (aeadIndCcaExp aead sampleKN valid
                (hpkeBaseAeadRed E ks sampleKN aead pad A) true))) :=
        add_le_add le_rfl (hHop15.trans (add_le_add le_rfl hHop2))
    _ = _ := by ring

/-! ### 3. Strict-PPT and strict oracle-PPT efficiency certificates for Base-mode reductions -/

/-- `decSilentOptionBits` is computable in polynomial time. -/
@[fun_prop]
theorem decSilentOptionBits_polyTime :
    ComputableInPolyTime decSilentOptionBits encBits (encSilentOption encBits) :=
  (Decoder.option Decoder.bits).computableInPolyTime

/-- `unpackPairBits` is computable in polynomial time. -/
@[fun_prop]
theorem unpackPairBits_polyTime :
    ComputableInPolyTime unpackPairBits encBits (encProd encBits encBits) :=
  (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime

/-- `unpackHPKEBaseQuery` is computable in polynomial time. -/
@[fun_prop]
theorem unpackHPKEBaseQuery_polyTime :
    ComputableInPolyTime unpackHPKEBaseQuery encBits encHPKEBaseQuery := by
  have hU : ComputableInPolyTime undelimit encBits encBits := unpackPairBits_polyTime.fst'
  have hD : ComputableInPolyTime dropDelimited encBits encBits := unpackPairBits_polyTime.snd'
  have hD2 : ComputableInPolyTime (fun w => dropDelimited (dropDelimited w)) encBits encBits :=
    hD.comp hD
  change ComputableInPolyTime (fun w => HPKEBaseQuery.mk (undelimit w)
      (undelimit (dropDelimited w)) (undelimit (dropDelimited (dropDelimited w)))
      (dropDelimited (dropDelimited (dropDelimited w)))) encBits encHPKEBaseQuery
  realize_ppt

@[local fun_prop]
private theorem unpackAeadRedState_polyTime :
    ComputableInPolyTime unpackAeadRedState encBits encAeadRedState := by
  have hU : ComputableInPolyTime undelimit encBits encBits := unpackPairBits_polyTime.fst'
  have hD : ComputableInPolyTime dropDelimited encBits encBits := unpackPairBits_polyTime.snd'
  have hD2 : ComputableInPolyTime (fun w => dropDelimited (dropDelimited w)) encBits encBits :=
    hD.comp hD
  have hD3 : ComputableInPolyTime
      (fun w => dropDelimited (dropDelimited (dropDelimited w))) encBits encBits :=
    hD.comp hD2
  change ComputableInPolyTime (fun w => AeadRedState.mk (undelimit w)
      (undelimit (dropDelimited w)) (undelimit (dropDelimited (dropDelimited w)))
      (undelimit (dropDelimited (dropDelimited (dropDelimited w))))
      (dropDelimited (dropDelimited (dropDelimited (dropDelimited w))))) encBits encAeadRedState
  realize_ppt

/-- Running a strict oracle-PPT word program against a stateless polynomial-time word oracle is
uniform strict PPT. -/
theorem isPPTOn_run_stateless {α β Caller : Type}
    {source : α ↪ List Bool} {input : Caller ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Unit β} {prepare : Caller → α}
    {handler : Caller → Unit × List Bool → List Bool}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hhandler : ComputableInPolyTime (fun p : Caller × (Unit × List Bool) => handler p.1 p.2)
      (encProd input (encProd encUnit encBits)) encBits) :
    IsPPTOn input output (fun a => (program (prepare a)).run fun req => pure (handler a req)) := by
  have hlift : IsPPTOn (encHandlerCall input encUnit encUnit) (encProd encBits encUnit)
      (fun ⟨caller, req, state⟩ => pure (handler caller req, state)) := by
    have hp : ComputableInPolyTime
        (fun p : Caller × (Unit × List Bool) × Unit => (handler p.1 p.2.1, p.2.2))
        (encHandlerCall input encUnit encUnit) (encProd encBits encUnit) := by
      dsimp only [encHandlerCall]
      realize_ppt
    exact hp.isPPTOn
  convert (hprogram.run_interpret_preprocess_of_finite
    (handler := fun a req (state : Unit) => pure (handler a req, state))
    hprepare hlift (.const ())).map (.fst output encUnit) using 1
  funext a
  change (program (prepare a)).run (fun req => pure (handler a req)) =
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req s => (·, s) <$> (pure (handler a req) : ProbComp (List Bool))))
      (program (prepare a))).run ()
  rw [OracleComp.run_interpret_sumHandler_readOnly]
  simp only [Functor.map_map, id_map', ProbOracleComp.run]

private theorem hpkeBaseOpenFn_polyTime
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits)) :
    ComputableInPolyTime (fun p : List Bool × HPKEBaseQuery => hpkeBaseOpenFn E ks aead p.1 p.2)
      (encProd encBits encHPKEBaseQuery) (encSilentOption encBits) := by
  have heq : (fun p : List Bool × HPKEBaseQuery => hpkeBaseOpenFn E ks aead p.1 p.2) =
      (fun p => match E.decaps p.1 p.2.enc with
        | none => none
        | some ss =>
          let kn := ks ss p.2.info
          aead.decrypt kn.1 p.2.ct p.2.aad kn.2) := by
    funext ⟨sk, q⟩
    simp only [hpkeBaseOpenFn]
    cases E.decaps sk q.enc <;> rfl
  rw [heq]
  realize_ppt

private theorem hpkeBasePhase1Oracle_polyTime
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun p : List Bool × (Unit × List Bool) => hpkeBasePhase1Oracle E ks aead p.1 p.2)
      (encProd encBits (encProd encUnit encBits)) encBits := by
  have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
  unfold hpkeBasePhase1Oracle
  realize_ppt

/-- **Strict oracle-PPT certificate for `hpkeBaseKemRed`**: when `ks`, `aead`, `valid`, and both
stages of `A` are polynomial-time / strict oracle-PPT, the KEM `IND-CCA` reduction
`hpkeBaseKemRed` is uniform strict oracle-PPT on `KEM.Challenge`. -/
theorem isOraclePPTOn_hpkeBaseKemRed
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (ssLen : ℕ) (A : HPKEBaseCCAAdv)
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encKEMChallengeBits encBool (hpkeBaseKemRed ks aead valid ssLen A) := by
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall
        (encProd (encProd encBits encBits) (encSilentOption encHPKEBaseQuery)) encUnit)
      encBits
      (fun p : ((List Bool × List Bool) × Option HPKEBaseQuery) × (Unit × List Bool) =>
        kemRedHandler ks aead ssLen p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold kemRedHandler
    realize_ppt
  have hPhase1 : IsOraclePPTOn encKEMChallengeBits encHPKEBaseChoice
      (fun ch => OracleComp.interpret
        (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (kemRedHandler ks aead ssLen ch.ct ch.key none))
        (A.choose ch.pk)) :=
    hChoose.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun ch : KEM.Challenge (List Bool) (List Bool) (List Bool) => ch.pk)
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : KEM.Challenge (List Bool) (List Bool) (List Bool) ×
          (Unit × List Bool) => (((p.1.ct, p.1.key), none), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  have hPhase2 : IsOraclePPTOn
      (encProd (encProd encKEMChallengeBits encBool) encHPKEBaseChoice) encBool
      (fun p =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (kemRedHandler ks aead ssLen p.1.1.ct p.1.1.key
              (some ⟨p.1.1.ct, p.2.info, p.2.aad,
                aead.encrypt (ks p.1.1.key p.2.info).1
                  (if p.1.2 then p.2.msg₁ else p.2.msg₀) p.2.aad
                  (ks p.1.1.key p.2.info).2⟩)))
          (A.guess p.2.state p.1.1.ct
            (aead.encrypt (ks p.1.1.key p.2.info).1
              (if p.1.2 then p.2.msg₁ else p.2.msg₀) p.2.aad
              (ks p.1.1.key p.2.info).2))) :=
    hGuess.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun p : (KEM.Challenge (List Bool) (List Bool) (List Bool) × Bool) ×
          HPKEBaseChoice =>
        (p.2.state, p.1.1.ct,
          aead.encrypt (ks p.1.1.key p.2.info).1
            (if p.1.2 then p.2.msg₁ else p.2.msg₀) p.2.aad
            (ks p.1.1.key p.2.info).2))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : ((KEM.Challenge (List Bool) (List Bool) (List Bool) × Bool) ×
            HPKEBaseChoice) × (Unit × List Bool) =>
          let kn := ks p.1.1.1.key p.1.2.info
          let ctStar := aead.encrypt kn.1
            (if p.1.1.2 then p.1.2.msg₁ else p.1.2.msg₀) p.1.2.aad kn.2
          (((p.1.1.1.ct, p.1.1.1.key), some ⟨p.1.1.1.ct, p.1.2.info, p.1.2.aad, ctStar⟩), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold hpkeBaseKemRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `hpkeBaseKdfRed`**: when the KEM algorithms, `ks`, `aead`,
`valid`, and both stages of `A` are strict-PPT / polynomial-time, the KDF `PRF` reduction
`hpkeBaseKdfRed` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_hpkeBaseKdfRed
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (valid : List Bool → List Bool → Bool) (knCap : ℕ) (A : HPKEBaseCCAAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hEnc : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits encBits)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hValid : ComputableInPolyTime (fun p : List Bool × List Bool => valid p.1 p.2)
      (encProd encBits encBits) encBool)
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose)
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn encUnit encBool (fun _ => hpkeBaseKdfRed E ks aead valid knCap A) := by
  have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
  have hO1 := hpkeBasePhase1Oracle_polyTime E ks aead hDecaps hKs hDec
  have hPhase1 : IsPPTOn (encProd encBits encBits) encHPKEBaseChoice
      (fun keys => (A.choose keys.1).run fun req =>
        pure (hpkeBasePhase1Oracle E ks aead keys.2 req)) :=
    isPPTOn_run_stateless hChoose (prepare := Prod.fst) (by realize_ppt)
      (hO1.comp (g := fun p : (List Bool × List Bool) × (Unit × List Bool) => (p.1.2, p.2))
        (by realize_ppt))
  have hHandler : IsOraclePPTOn
      (encStatelessHandlerCall
        (encProd (encProd (encProd (encProd encBits encBits) encBits) encBits) encBits) encUnit)
      encBits
      (fun p : ((((List Bool × List Bool) × List Bool) × List Bool) × List Bool) ×
          (Unit × List Bool) =>
        kdfRedPhase2Handler E ks aead knCap p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
          p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold kdfRedPhase2Handler
    realize_ppt
  have hPhase2 : IsOraclePPTOn
      (encProd (encProd (encProd encBits encHPKEBaseChoice) encBits) encBits) encBool
      (fun p : ((List Bool × HPKEBaseChoice) × List Bool) × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (kdfRedPhase2Handler E ks aead knCap p.1.1.1 p.1.2 p.1.1.2.info p.1.1.2.aad p.2))
          (A.guess p.1.1.2.state p.1.2 p.2)) :=
    hGuess.interpret_preprocess_open (operationEncoding := encUnit)
      (prepare := fun p : ((List Bool × HPKEBaseChoice) × List Bool) × List Bool =>
        (p.1.1.2.state, p.1.2, p.2))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (((List Bool × HPKEBaseChoice) × List Bool) × List Bool) ×
            (Unit × List Bool) =>
          (((((p.1.1.1.1, p.1.1.2), p.1.1.1.2.info), p.1.1.1.2.aad), p.1.2), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold hpkeBaseKdfRed
  realize_ppt

/-- **Strict-PPT certificate for `hpkeBaseAeadRed.choose`**: Phase 1 of the AEAD-CCA reduction is
uniform strict PPT when `E`, `ks`, `aead`, and `A.choose` are efficient. -/
theorem isPPTOn_hpkeBaseAeadRed_choose
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (pad : ℕ) (A : HPKEBaseCCAAdv)
    (hKeyGen : IsPPTOn encUnit (encProd encBits encBits) (fun _ => E.keyGen))
    (hEncaps : IsPPTOn encBits (encProd encBits encBits) E.encaps)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hChoose : IsOraclePPTOn encBits encHPKEBaseChoice A.choose) :
    IsPPTOn encUnit encAEADChoice (fun _ => (hpkeBaseAeadRed E ks sampleKN aead pad A).choose) := by
  have hO1 := hpkeBasePhase1Oracle_polyTime E ks aead hDecaps hKs hDec
  have hPhase1 : IsPPTOn (encProd encBits encBits) encHPKEBaseChoice
      (fun keys => (A.choose keys.1).run fun req =>
        pure (hpkeBasePhase1Oracle E ks aead keys.2 req)) :=
    isPPTOn_run_stateless hChoose (prepare := Prod.fst) (by realize_ppt)
      (hO1.comp (g := fun p : (List Bool × List Bool) × (Unit × List Bool) => (p.1.2, p.2))
        (by realize_ppt))
  unfold hpkeBaseAeadRed
  dsimp only
  realize_ppt

private theorem undelimit_length_le : ∀ w : List Bool, (undelimit w).length ≤ w.length
  | [] => by simp [undelimit]
  | [_] => by simp [undelimit]
  | true :: _ :: tl => by
    have ih := undelimit_length_le tl
    simp only [undelimit, List.length_cons]
    omega
  | false :: _ :: _ => by simp [undelimit]

private theorem dropDelimited_length_le : ∀ w : List Bool, (dropDelimited w).length ≤ w.length
  | [] => by simp [dropDelimited]
  | [b] => by cases b <;> decide
  | true :: _ :: tl => by
    have ih := dropDelimited_length_le tl
    simp only [dropDelimited, List.length_cons]
    omega
  | false :: _ :: tl => by
    simp only [dropDelimited, List.length_cons]
    omega

/-- **Strict oracle-PPT certificate for `hpkeBaseAeadRed.guess`**: Phase 2 of the AEAD-CCA
reduction is uniform strict oracle-PPT when `E.decaps`, `ks`, `sampleKN`, `aead.decrypt`, and
`A.guess` are efficient and `sampleKN` is length-bounded by `knCap`. -/
theorem isOraclePPTOn_hpkeBaseAeadRed_guess
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (ks : List Bool → List Bool → List Bool × List Bool)
    (sampleKN : ProbComp (List Bool × List Bool))
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    {knCap : ℕ} (pad : ℕ) (A : HPKEBaseCCAAdv)
    (hDecaps : ComputableInPolyTime (fun p : List Bool × List Bool => E.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hKs : ComputableInPolyTime (fun p : List Bool × List Bool => ks p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits))
    (hSampleKN : IsPPTOn encUnit (encProd encBits encBits) (fun _ => sampleKN))
    (hKnSupp : ∀ kn ∈ (ProbComp.eval sampleKN).support,
      (encProd encBits encBits kn).length ≤ knCap)
    (hDec : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        aead.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits))
    (hGuess : IsOraclePPTOn encTripleBits encBool (fun p => A.guess p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (hpkeBaseAeadRed E ks sampleKN aead pad A).guess p.1 p.2) := by
  have hOpen := hpkeBaseOpenFn_polyTime E ks aead hDecaps hKs hDec
  have hSampleEnc : IsPPTOn encUnit encBits (fun _ => encProd encBits encBits <$> sampleKN) :=
    hSampleKN.map (ComputableInPolyTime.encoding_comp ComputableInPolyTime.id')
  have hHandler : IsOraclePPTOn
      (encHandlerCall (encProd encAeadRedState encBits) encUnit
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        aeadRedPhase2Handler E ks sampleKN aead pad caller.1 caller.2 req cache) := by
    dsimp only [encHandlerCall]
    unfold aeadRedPhase2Handler
    realize_ppt
  have hRun : IsOraclePPTOn (encProd encAeadRedState encBits)
      (encProd encBool (encList (encProd encBits encBits)))
      (fun p =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (aeadRedPhase2Handler E ks sampleKN aead pad p.1 p.2))
          (A.guess p.1.advState p.1.encStar p.2)).run []) := by
    refine hGuess.run_interpret_preprocess_open_of_cons_le (operationEncoding := encUnit)
      (entryEncoding := encProd encBits encBits)
      (prepare := fun p : AeadRedState × List Bool => (p.1.advState, p.1.encStar, p.2))
      (entryBound := fun _ w => 2 * w.length + 1 + knCap)
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro caller req cache result hres
    dsimp only [aeadRedPhase2Handler] at hres
    split_ifs at hres with h1 h2 h3
    · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      exact Or.inl (congrArg Prod.snd hres)
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      obtain ⟨_, _, hres⟩ := hres
      exact Or.inl (congrArg Prod.snd hres)
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      obtain ⟨res, hmemC, hres⟩ := hres
      change res ∈ OracleComp.support (ProbOracleComp.sample _) at hmemC
      rw [ProbOracleComp.support_sample] at hmemC
      have hsup := cachedSamplerOracle_cache_of_mem_support hmemC
      rcases hsup with heq | ⟨_, hfresh, heq⟩
      · exact Or.inl (by rw [hres]; exact heq)
      · simp only [eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
          hfresh, ProbComp.eval_map, pmf_norm, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hmemC
        obtain ⟨kn', hkn', hwEq⟩ := hmemC
        have hres1 : res.1 = encProd encBits encBits kn' := congrArg Prod.fst hwEq
        refine Or.inr ⟨((unpackHPKEBaseQuery req.2).info, res.1), by rw [hres]; exact heq, ?_⟩
        have hinfoLe : (unpackHPKEBaseQuery req.2).info.length ≤ req.2.length :=
          (undelimit_length_le _).trans (dropDelimited_length_le _)
        have hwLe : res.1.length ≤ knCap := hres1 ▸ hKnSupp kn' hkn'
        enc_len [hinfoLe, hwLe]
    · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      exact Or.inl (congrArg Prod.snd hres)
  unfold hpkeBaseAeadRed
  dsimp only
  exact ((hRun.map (.fst encBool _)).preprocess (input := encProd encBits encBits)
    (prepare := fun p : List Bool × List Bool => (unpackAeadRedState p.1, p.2))
    (by realize_ppt)).of_eq fun _ => by simp only [bind_pure_comp]

end Cslib.Crypto.Protocols.HPKE
