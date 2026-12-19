/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Protocols.SFrame.Confidentiality
public import CslibFrontier.Crypto.Protocols.SFrame.ForwardSecrecy
public import CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict Oracle-PPT Certificates for RFC 9605 SFrame Reductions

This module supplies fixed-parameter strict probabilistic polynomial-time (`IsPPTOn` /
`IsOraclePPTOn`) efficiency witnesses for every explicit reduction constructed in:

* `CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery` (`muTruncTagToExtract`,
  `muTruncTagToExpand`, `muTruncTagToMultiMAC`, `muTruncTagToMAC`),
* `CslibFrontier.Crypto.Protocols.SFrame.Confidentiality` (`indDollarToAE`,
  `sframeMuCpaToExtract`, `sframeMuCpaToExpand`, `sframeMuCpaToBaseAead`), and
* `CslibFrontier.Crypto.Protocols.SFrame.ForwardSecrecy` (`sframeRatchetToExtract`,
  `sframeRatchetToExpand`, `sframeRatchetToBaseAead`).

It also provides the fair-coin uniform bit-vector sampler `sampleBitVec`, its exact uniformity and
`IsPPTOn` certificates, the canonical fixed-width `bitVecOracleCodec`, the two-channel
`sumElimCodec` combinator for `Sum.elim` oracle specifications, and `enc_structure` encodings for
SFrame query and challenger state types.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.sampleBitVec`: fair-coin uniform `BitVec w` sampler.
* `Cslib.Crypto.Protocols.SFrame.bitVecOracleCodec`: single-channel `OracleCodec` over `encBitVec`.
* `Cslib.Crypto.Protocols.SFrame.sumElimCodec`: combine two single-channel codecs over a
  `Sum.elim` oracle specification.
* `Cslib.Crypto.Protocols.SFrame.encMuEncQuery`, `Cslib.Crypto.Protocols.SFrame.encMuVerQuery`,
  `Cslib.Crypto.Protocols.SFrame.encMuTruncTagState`,
  `Cslib.Crypto.Protocols.SFrame.encMuCpaState`: framed encodings for SFrame queries and states.

## Main results

* `Cslib.Crypto.Protocols.SFrame.eval_sampleBitVec`,
  `Cslib.Crypto.Protocols.SFrame.isPPTOn_sampleBitVec`: exact uniformity and strict PPT
  realization of `sampleBitVec`.
* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToMultiMAC`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToMAC`: strict oracle-PPT witnesses for
  the multi-user truncated-tag forgery reductions.
* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_indDollarToAE`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeMuCpaToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeMuCpaToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeMuCpaToBaseAead`: strict oracle-PPT witnesses
  for the multi-user `mu-IND$-CPA` confidentiality reductions.
* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeRatchetToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeRatchetToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeRatchetToBaseAead`: strict oracle-PPT
  witnesses for the epoch-ratchet forward-secrecy reductions.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Fair-Coin `BitVec` Sampler and Oracle Codecs -/

/-- Sample a uniformly random `w`-bit vector from `w` independent fair coin flips via
`BitString.sampleList` and `Decoder.bitVec`. -/
@[expose] noncomputable def sampleBitVec (w : ℕ) : ProbComp (BitVec w) :=
  (Decoder.bitVec w).decode <$> BitString.sampleList w

/-- `sampleBitVec w` evaluates to the exact uniform distribution on `BitVec w`. -/
@[simp, scoped grind =]
theorem eval_sampleBitVec (w : ℕ) :
    ProbComp.eval (sampleBitVec w) = PMF.uniformOfFintype (BitVec w) := by
  simp only [sampleBitVec, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp]
  have hcomp : (Decoder.bitVec w).decode ∘ List.ofFn =
      (BitString.equivBitVec : BitString w ≃ BitVec w) := by
    funext f
    change (Decoder.bitVec w).decode (encBitString w f) = BitString.equivBitVec f
    rw [← encBitVec_equivBitVec, Decoder.bitVec_decode_enc]
  rw [hcomp]
  exact PMF.uniformOfFintype_map_equiv BitString.equivBitVec

/-- `sampleBitVec w` is strict PPT under `encBitVec w`. -/
theorem isPPTOn_sampleBitVec (w : ℕ) :
    IsPPTOn encUnit (encBitVec w) (fun _ => sampleBitVec w) :=
  (isPPTOn_sampleList.preprocess (ComputableInPolyTime.const w)).map
    (Decoder.bitVec w).computableInPolyTime

/-- Canonical single-channel `OracleCodec` over `encBitVec wIn` queries and `encBitVec wOut`
replies. -/
@[expose] def bitVecOracleCodec (wIn wOut : ℕ) :
    OracleCodec Unit (BitVec wIn) (fun _ => BitVec wOut) where
  encodeQuery q := ((), encBitVec wIn q)
  decodeQuery req := decBitVec wIn req.2
  decodeQuery_eq_some_iff := fun ⟨⟨⟩, bits⟩ q => by
    rw [decBitVec_eq_some_iff]
    simp only [Prod.mk.injEq, true_and, eq_comm]
  encodeReply _ := encBitVec wOut

/-- `bitVecOracleCodec` query decoding is polynomial-time computable. -/
theorem computableInPolyTime_bitVecOracleCodec_decodeQuery (wIn wOut : ℕ) :
    ComputableInPolyTime (bitVecOracleCodec wIn wOut).decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption (encBitVec wIn)) :=
  (ComputableInPolyTime.decBitVec wIn).comp (ComputableInPolyTime.snd _ _)

/-- `bitVecOracleCodec` query encoding is polynomial-time computable. -/
theorem computableInPolyTime_bitVecOracleCodec_encodeQuery (wIn wOut : ℕ) :
    ComputableInPolyTime (bitVecOracleCodec wIn wOut).encodeQuery
      (encBitVec wIn) (encProd (encFinEnum Unit) encBits) :=
  (ComputableInPolyTime.const ()).prod (ComputableInPolyTime.of_eq fun _ => rfl)

/-- `bitVecOracleCodec` reply encoding is polynomial-time computable. -/
theorem computableInPolyTime_bitVecOracleCodec_encodeReply (wIn wOut : ℕ) :
    ComputableInPolyTime (fun p : BitVec wIn × BitVec wOut =>
        (bitVecOracleCodec wIn wOut).encodeReply p.1 p.2)
      (encProd (encBitVec wIn) (encBitVec wOut)) encBits :=
  ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd _ _)

/-- Two-channel `OracleCodec` combining two single-channel codecs over a `Sum.elim` oracle
specification (matching `muTruncTagSpec` and `NonceCipher.AE`). -/
@[expose] def sumElimCodec {Op₁ Op₂ Q₁ R₁ Q₂ R₂ : Type}
    (c₁ : OracleCodec Op₁ Q₁ fun _ => R₁) (c₂ : OracleCodec Op₂ Q₂ fun _ => R₂) :
    OracleCodec (Op₁ ⊕ Op₂) (Q₁ ⊕ Q₂) (Sum.elim (fun _ => R₁) (fun _ => R₂)) where
  encodeQuery
    | Sum.inl q => (Sum.inl (c₁.encodeQuery q).1, (c₁.encodeQuery q).2)
    | Sum.inr q => (Sum.inr (c₂.encodeQuery q).1, (c₂.encodeQuery q).2)
  decodeQuery
    | (Sum.inl op, bits) => (c₁.decodeQuery (op, bits)).map Sum.inl
    | (Sum.inr op, bits) => (c₂.decodeQuery (op, bits)).map Sum.inr
  decodeQuery_eq_some_iff := by
    rintro ⟨op, bits⟩ q
    cases op <;> cases q <;>
      simp [Option.map_eq_some_iff, c₁.decodeQuery_eq_some_iff, c₂.decodeQuery_eq_some_iff,
        Prod.ext_iff]
  encodeReply
    | Sum.inl q => c₁.encodeReply q
    | Sum.inr q => c₂.encodeReply q

/-! ## 2. Canonical Framed Encodings for SFrame Queries and States -/

section Encodings

variable {CTR AAD PT CT : Type}

/-- Framed tuple encoding of `MuEncQuery u CTR AAD PT`. -/
enc_structure encMuEncQuery (u : ℕ) (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool)
    (encPT : PT ↪ List Bool) : MuEncQuery u CTR AAD PT where
  user : (encFinEnum (Fin u)), ctr : encCTR, aad : encAAD, pt : encPT

/-- Framed tuple encoding of `MuVerQuery u CTR AAD CT τ`. -/
enc_structure encMuVerQuery (u : ℕ) (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool)
    (encCT : CT ↪ List Bool) (τ : ℕ) : MuVerQuery u CTR AAD CT τ where
  user : (encFinEnum (Fin u)), ctr : encCTR, aad : encAAD, ct : encCT, tag : (encBitVec τ)

/-- Framed tuple encoding of `MuTruncTagState u CTR AAD CT τ`. -/
enc_structure encMuTruncTagState (u : ℕ) (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool)
    (encCT : CT ↪ List Bool) (τ : ℕ) : MuTruncTagState u CTR AAD CT τ where
  log : (encList (encMuVerQuery u encCTR encAAD encCT τ)), won : encBool

/-- Framed tuple encoding of `MuCpaState u CTR`. -/
enc_structure encMuCpaState (u : ℕ) (encCTR : CTR ↪ List Bool) : MuCpaState u CTR where
  ok : encBool, seen : (encList (encProd (encFinEnum (Fin u)) encCTR))

/-- Framed tuple encoding of an Encrypt-then-MAC encryption input `(encKey, nonce, pt)`. -/
abbrev encEtMEncInput {EncKey Nonce PT : Type} (encEncKey : EncKey ↪ List Bool)
    (encNonce : Nonce ↪ List Bool) (encPT : PT ↪ List Bool) :
    EncKey × Nonce × PT ↪ List Bool :=
  encProd encEncKey (encProd encNonce encPT)

/-- Framed tuple encoding of an Encrypt-then-MAC authentication input `(nonce, aad, ct)`. -/
abbrev encEtMAuthInput {Nonce AAD CT : Type} (encNonce : Nonce ↪ List Bool)
    (encAAD : AAD ↪ List Bool) (encCT : CT ↪ List Bool) :
    Nonce × AAD × CT ↪ List Bool :=
  encProd encNonce (encProd encAAD encCT)

/-- Framed tuple encoding of a multi-user Encrypt-then-MAC encryption query paired with its
ciphertext-and-truncated-tag reply. -/
abbrev encMuEncReply (u : ℕ) {CTR AAD PT CT : Type} (τ : ℕ) (encCTR : CTR ↪ List Bool)
    (encAAD : AAD ↪ List Bool) (encPT : PT ↪ List Bool) (encCT : CT ↪ List Bool) :
    MuEncQuery u CTR AAD PT × (CT × BitVec τ) ↪ List Bool :=
  encProd (encMuEncQuery u encCTR encAAD encPT) (encProd encCT (encBitVec τ))

/-- Framed tuple encoding of a base `NonceCipher` encryption input `(aeadKey, pt, aad, nonce)`. -/
abbrev encAeadEncInput {AEADKey PT AAD Nonce : Type} (encAEADKey : AEADKey ↪ List Bool)
    (encPT : PT ↪ List Bool) (encAAD : AAD ↪ List Bool) (encNonce : Nonce ↪ List Bool) :
    AEADKey × PT × AAD × Nonce ↪ List Bool :=
  encProd encAEADKey (encProd encPT (encProd encAAD encNonce))

/-- Framed tuple encoding of a multi-user SFrame `mu-IND$-CPA` encryption query paired with its
optional ciphertext reply. -/
abbrev encMuCpaReply (u : ℕ) {CTR AAD PT CT : Type} (encCTR : CTR ↪ List Bool)
    (encAAD : AAD ↪ List Bool) (encPT : PT ↪ List Bool) (encCT : CT ↪ List Bool) :
    MuEncQuery u CTR AAD PT × Option CT ↪ List Bool :=
  encProd (encMuEncQuery u encCTR encAAD encPT) (encSilentOption encCT)

end Encodings

/-! ## 3. Private Word-Codec Stateful Substitution and Fusion Helpers -/

section Helpers

private theorem computableInPolyTime_iterate {α : Type} {enc : α ↪ List Bool} {f : α → α}
    (hf : ComputableInPolyTime f enc enc) :
    ∀ n : ℕ, ComputableInPolyTime f^[n] enc enc
  | 0 => ComputableInPolyTime.id'
  | n + 1 => by
    have h := (computableInPolyTime_iterate hf n).comp hf
    simpa only [Function.iterate_succ] using h

private theorem isPPTOn_replicateFin2 {u : ℕ} {A B : Type}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {sA : ProbComp A} {sB : ProbComp B}
    (hA : IsPPTOn encUnit encA fun _ => sA) (hB : IsPPTOn encUnit encB fun _ => sB) :
    IsPPTOn encUnit (encProd (encFinFn u encA) (encFinFn u encB)) fun _ => do
      let a ← OracleComp.replicateFin u sA
      let b ← OracleComp.replicateFin u sB
      return (a, b) := by
  have h1 := hA.replicateFin u
  have h2 := (hB.replicateFin u).preprocess (input := encProd encUnit (encFinFn u encA)) (.const ())
  have hFin : IsPPTOn (encProd (encProd encUnit (encFinFn u encA)) (encFinFn u encB))
      (encProd (encFinFn u encA) (encFinFn u encB)) fun p => pure (p.1.2, p.2) := by
    realize_ppt
  exact h1.bind_with (second := fun _ a =>
      (OracleComp.replicateFin u sB).bind fun b => pure (a, b))
    (h2.bind_with (second := fun p b => pure (p.2, b)) hFin)

private theorem isPPTOn_replicateFin3 {u : ℕ} {A B C : Type}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {encC : C ↪ List Bool}
    {sA : ProbComp A} {sB : ProbComp B} {sC : ProbComp C}
    (hA : IsPPTOn encUnit encA fun _ => sA) (hB : IsPPTOn encUnit encB fun _ => sB)
    (hC : IsPPTOn encUnit encC fun _ => sC) :
    IsPPTOn encUnit (encProd (encFinFn u encA) (encProd (encFinFn u encB) (encFinFn u encC)))
      fun _ => do
        let a ← OracleComp.replicateFin u sA
        let b ← OracleComp.replicateFin u sB
        let c ← OracleComp.replicateFin u sC
        return (a, b, c) := by
  have hAB := isPPTOn_replicateFin2 (u := u) hA hB
  have h3 := (hC.replicateFin u).preprocess
    (input := encProd encUnit (encProd (encFinFn u encA) (encFinFn u encB))) (.const ())
  have hFin : IsPPTOn
      (encProd (encProd encUnit (encProd (encFinFn u encA) (encFinFn u encB))) (encFinFn u encC))
      (encProd (encFinFn u encA) (encProd (encFinFn u encB) (encFinFn u encC)))
      fun p => pure (p.1.2.1, p.1.2.2, p.2) := by
    realize_ppt
  refine (hAB.bind_with (second := fun _ ab => do
      let c ← OracleComp.replicateFin u sC
      pure (ab.1, ab.2, c))
    (h3.bind_with (second := fun p c => pure (p.2.1, p.2.2, c)) hFin)).congr fun _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

private theorem isPPTOn_replicateFin4 {u : ℕ} {A B C D : Type}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {encC : C ↪ List Bool} {encD : D ↪ List Bool}
    {sA : ProbComp A} {sB : ProbComp B} {sC : ProbComp C} {sD : ProbComp D}
    (hA : IsPPTOn encUnit encA fun _ => sA) (hB : IsPPTOn encUnit encB fun _ => sB)
    (hC : IsPPTOn encUnit encC fun _ => sC) (hD : IsPPTOn encUnit encD fun _ => sD) :
    IsPPTOn encUnit
      (encProd (encFinFn u encA) (encProd (encFinFn u encB)
        (encProd (encFinFn u encC) (encFinFn u encD))))
      fun _ => do
        let a ← OracleComp.replicateFin u sA
        let b ← OracleComp.replicateFin u sB
        let c ← OracleComp.replicateFin u sC
        let d ← OracleComp.replicateFin u sD
        return (a, b, c, d) := by
  have hABC := isPPTOn_replicateFin3 (u := u) hA hB hC
  let encABC := encProd (encFinFn u encA) (encProd (encFinFn u encB) (encFinFn u encC))
  have h4 := (hD.replicateFin u).preprocess (input := encProd encUnit encABC) (.const ())
  have hFin : IsPPTOn (encProd (encProd encUnit encABC) (encFinFn u encD))
      (encProd (encFinFn u encA) (encProd (encFinFn u encB)
        (encProd (encFinFn u encC) (encFinFn u encD))))
      fun p => pure (p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2) := by
    realize_ppt [encABC]
  refine (hABC.bind_with (second := fun _ abc => do
      let d ← OracleComp.replicateFin u sD
      pure (abc.1, abc.2.1, abc.2.2, d))
    (h4.bind_with (second := fun p d => pure (p.2.1, p.2.2.1, p.2.2.2, d)) hFin)).congr
    fun _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

private theorem simulate_stateless_functionOracle {Op Q₁ Q₂ Q₃ R₁ : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Op Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : Q₁ → ProbOracleComp spec₂ R₁) (req : Op × List Bool) :
    ProbOracleComp.simulate sim (c.functionOracle (m := ProbOracleComp spec₂) h req) =
      c.functionOracle (m := ProbOracleComp spec₃) (fun q => ProbOracleComp.simulate sim (h q))
        req := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q => exact ProbOracleComp.simulate_map sim (c.encodeReply q) (h q)

private theorem simulate_run_interpret_sumHandler {Q₁ Q₂ Q₃ State α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (handler : (q : Q₁) → StateT State (ProbOracleComp spec₂) (spec₁ q))
    (program : ProbOracleComp spec₁ α) (s : State) :
    ProbOracleComp.simulate sim
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            handler)
          program).run s) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun q st => ProbOracleComp.simulate sim (handler q st)))
        program).run s := by
  induction program using PFunctor.FreeM.induction generalizing s with
  | pure a => rfl
  | lift_bind q k ih =>
    let h₁ := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) handler
    let h₂ := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (fun q st => ProbOracleComp.simulate sim (handler q st))
    change ProbOracleComp.simulate sim
        ((OracleComp.interpret h₁ (OracleComp.query q >>= k)).run s) =
      (OracleComp.interpret h₂ (OracleComp.query q >>= k)).run s
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    cases q with
    | inl m =>
      simp only [h₁, h₂, StateT.lift, StateT.run, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, bind_assoc, pure_bind]
      exact bind_congr fun x => ih x s
    | inr q =>
      simp only [h₁, h₂, OracleComp.sumHandler, StateT.run, ProbOracleComp.simulate_bind]
      exact bind_congr fun p => ih p.1 p.2

private def fuseStateHandler {Q₁ Q₂ Q₃ S₁ S₂ : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (h₁ : (q : Q₁) → StateT S₁ (ProbOracleComp spec₂) (spec₁ q))
    (h₂ : (q : Q₂) → StateT S₂ (ProbOracleComp spec₃) (spec₂ q))
    (q : Q₁) (st : S₁ × S₂) : ProbOracleComp spec₃ (spec₁ q × (S₁ × S₂)) :=
  (fun p => (p.1.1, (p.1.2, p.2))) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h₂)
      (h₁ q st.1)).run st.2

private theorem map_run_interpret_nested {Q₁ Q₂ Q₃ S₁ S₂ α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (h₁ : (q : Q₁) → StateT S₁ (ProbOracleComp spec₂) (spec₁ q))
    (h₂ : (q : Q₂) → StateT S₂ (ProbOracleComp spec₃) (spec₂ q))
    (program : ProbOracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    (fun p : (α × S₁) × S₂ => (p.1.1, (p.1.2, p.2))) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          h₂)
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            h₁)
          program).run s₁)).run s₂ =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fuseStateHandler h₁ h₂))
        program).run (s₁, s₂) := by
  induction program using PFunctor.FreeM.induction generalizing s₁ s₂ with
  | pure a => rfl
  | lift_bind q k ih =>
    let g₁ := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h₁
    let g₂ := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h₂
    let gf := OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) (fuseStateHandler h₁ h₂)
    change (fun p : (α × S₁) × S₂ => (p.1.1, (p.1.2, p.2))) <$>
        (OracleComp.interpret g₂ ((OracleComp.interpret g₁ (OracleComp.query q >>= k)).run s₁)).run
          s₂ =
      (OracleComp.interpret gf (OracleComp.query q >>= k)).run (s₁, s₂)
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    cases q with
    | inl m =>
      have hs : ProbOracleComp.sample (spec := spec₂) (ProbComp.unifFin m) =
          OracleComp.query (Sum.inl m) :=
        OracleComp.substitute_query _ _
      have hLift : ∀ {S : Type} {m : Type → Type} [Monad m] {γ : Type} (x : m γ) (s : S),
          (StateT.lift x : StateT S m γ).run s = x >>= fun a => pure (a, s) := fun _ _ => rfl
      simp only [g₁, g₂, gf, OracleComp.sumHandler, hLift, hs, OracleComp.interpret_bind,
        OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      exact bind_congr fun x => by
        simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih x s₁ s₂
    | inr q =>
      simp only [g₁, g₂, gf, OracleComp.sumHandler, StateT.run, fuseStateHandler,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      exact bind_congr fun p => by
        simpa only [StateT.run, map_eq_bind_pure_comp, Function.comp_def] using ih p.1.1 p.1.2 p.2

private theorem polyBounded_wordGrowth_of_decode {Caller Op Q : Type}
    {encCaller : Caller ↪ List Bool} {encOp : Op ↪ List Bool} {encQ : Q ↪ List Bool}
    {decodeQuery : Op × List Bool → Option Q}
    (hDec : ComputableInPolyTime decodeQuery (encProd encOp encBits) (encSilentOption encQ))
    {growth : Caller → Q → ℕ}
    (hGrowth : PolyBounded (fun p : Caller × Q => (encProd encCaller encQ p).length)
      fun p => growth p.1 p.2)
    (op : Op) :
    PolyBounded (fun p : Caller × List Bool => (encProd encCaller encBits p).length)
      (fun p => match decodeQuery (op, p.2) with | some q => growth p.1 q | none => 0) := by
  obtain ⟨c₁, d₁, h₁⟩ := hGrowth.exists_le
  obtain ⟨c₂, d₂, h₂⟩ := hDec.polyBounded_length.exists_le
  let opLen := (encOp op).length
  let upper (p : Caller × List Bool) : ℕ :=
    c₁ * (2 * (encCaller p.1).length + 1 +
      c₂ * (2 * opLen + 1 + p.2.length + 1) ^ d₂ + 1) ^ d₁
  have hUpper : PolyBounded (fun p : Caller × List Bool => (encProd encCaller encBits p).length)
      upper := by
    dsimp only [upper]
    growth_poly
  obtain ⟨bound, hb, hle⟩ := hUpper
  refine ⟨bound, hb, fun ⟨a, w⟩ => le_trans ?_ (hle (a, w))⟩
  dsimp only
  cases hd : decodeQuery (op, w) with
  | none => exact Nat.zero_le _
  | some q =>
    have hqLen : (encQ q).length ≤ c₂ * (2 * opLen + 1 + w.length + 1) ^ d₂ := by
      have hraw := h₂ (op, w)
      rw [hd] at hraw
      refine le_trans ?_ (hraw.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left ?_ d₂)))
      · enc_len
      · dsimp only [opLen]
        enc_len
    refine (h₁ (a, q)).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left ?_ d₁))
    have hpair : (encProd encCaller encQ (a, q)).length =
        2 * (encCaller a).length + 1 + (encQ q).length := by
      enc_len
    dsimp only
    omega

private theorem isOraclePPTOn_run_codec_open_of_bounded_growth
    {External Q R α β Caller State : Type} [DecidableEq External]
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encState : State ↪ List Bool}
    (c : OracleCodec Unit Q fun _ => R) (defaultQuery : Q)
    (hDec : ComputableInPolyTime c.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ))
    (hEncR : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd encQ encR) encBits)
    {program : α → FunctionOracleComp Unit β}
    {typed : Caller → Q → StateT State (FunctionOracleComp External) R}
    {prepare : Caller → α} {initial : Caller → State} {growth : Caller → Q → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped : IsOraclePPTOn (encProd encCaller (encProd encQ encState)) (encProd encR encState)
      fun p => typed p.1 p.2.1 p.2.2)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth : PolyBounded (fun p : Caller × Q => (encProd encCaller encQ p).length)
      fun p => growth p.1 p.2)
    (hpreserve : ∀ a q state, ∀ result ∈ OracleComp.support (typed a q state),
      (encState result.2).length ≤ (encState state).length + growth a q) :
    IsOraclePPTOn encCaller (encProd output encState) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (c.functionOracle (typed a)))
        (program (prepare a))).run (initial a)) := by
  have hHandler := IsOraclePPTOn.functionOracle_state c defaultQuery hDec hEncR htyped
  obtain ⟨b, hb, hble⟩ := polyBounded_wordGrowth_of_decode (encCaller := encCaller) hDec hgrowth ()
  refine hprogram.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinEnum Unit)
    (growth := fun a w => match c.decodeQuery ((), w) with | some q => growth a q | none => 0)
    hprepare hHandler hinitial (fun _ _ => True) (fun _ => trivial)
    ⟨b, hb, fun ⟨a, w⟩ => hble (a, w)⟩
    fun a ⟨⟨⟩, w⟩ state _ result hresult => ?_
  unfold OracleCodec.functionOracle at hresult
  cases hd : c.decodeQuery ((), w) with
  | none =>
    simp only [hd] at hresult
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨trivial, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hresult
    rw [show (c.encodeReply q <$> typed a q) state =
        ((c.encodeReply q <$> typed a q)).run state from rfl,
      StateT.run_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact ⟨trivial, hpreserve a q state raw hraw⟩

private theorem isPPTOn_run_codec_of_bounded_growth
    {Q R α β Caller State : Type}
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encState : State ↪ List Bool}
    (c : OracleCodec Unit Q fun _ => R) (defaultQuery : Q)
    (hDec : ComputableInPolyTime c.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ))
    (hEncR : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd encQ encR) encBits)
    {program : α → FunctionOracleComp Unit β}
    {typed : Caller → Q → StateT State ProbComp R}
    {prepare : Caller → α} {initial : Caller → State} {growth : Caller → Q → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped : IsPPTOn (encProd encCaller (encProd encQ encState)) (encProd encR encState)
      fun p => typed p.1 p.2.1 p.2.2)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth : PolyBounded (fun p : Caller × Q => (encProd encCaller encQ p).length)
      fun p => growth p.1 p.2)
    (hpreserve : ∀ a q state, ∀ result ∈ (ProbComp.eval (typed a q state)).support,
      (encState result.2).length ≤ (encState state).length + growth a q) :
    IsPPTOn encCaller (encProd output encState) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (c.functionOracle (typed a)))
        (program (prepare a))).run (initial a)) := by
  let lifted (a : Caller) (q : Q) : StateT State (FunctionOracleComp Empty) R :=
    fun st => ProbOracleComp.sample (typed a q st)
  have hOpen := isOraclePPTOn_run_codec_open_of_bounded_growth (External := Empty)
    c defaultQuery hDec hEncR hprogram hprepare (typed := lifted)
    htyped.isOraclePPTOn hinitial hgrowth fun a q state result hresult =>
      hpreserve a q state result ((ProbOracleComp.support_sample _).subset hresult)
  refine (hOpen.congr fun a _ _ _ => ?_).isPPTOn
  rw [ProbOracleComp.sample_run_interpret]
  congr 4
  funext ⟨⟨⟩, w⟩ st
  unfold OracleCodec.functionOracle
  cases c.decodeQuery ((), w) with
  | none => rfl
  | some q =>
    change (c.encodeReply q <$> lifted a q).run st =
      ProbOracleComp.sample ((c.encodeReply q <$> typed a q).run st)
    simp only [lifted, StateT.run_map, ProbOracleComp.sample_map]
    rfl

private def sumElimStateHandler {Q₁ R₁ Q₂ R₂ State : Type} {m : Type → Type}
    (h₁ : Q₁ → StateT State m R₁) (h₂ : Q₂ → StateT State m R₂) :
    (q : Q₁ ⊕ Q₂) → StateT State m (Sum.elim (fun _ : Q₁ => R₁) (fun _ : Q₂ => R₂) q)
  | Sum.inl q => h₁ q
  | Sum.inr q => h₂ q

private theorem isOraclePPTOn_sumElimCodec_state
    {External Q₁ R₁ Q₂ R₂ Caller State : Type} [DecidableEq External]
    {encCaller : Caller ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encState : State ↪ List Bool}
    (c₁ : OracleCodec Unit Q₁ fun _ => R₁) (defaultQ₁ : Q₁)
    (c₂ : OracleCodec Unit Q₂ fun _ => R₂) (defaultQ₂ : Q₂)
    (hDec₁ : ComputableInPolyTime c₁.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₁))
    (hEncR₁ : ComputableInPolyTime (fun p : Q₁ × R₁ => c₁.encodeReply p.1 p.2)
      (encProd encQ₁ encR₁) encBits)
    (hDec₂ : ComputableInPolyTime c₂.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₂))
    (hEncR₂ : ComputableInPolyTime (fun p : Q₂ × R₂ => c₂.encodeReply p.1 p.2)
      (encProd encQ₂ encR₂) encBits)
    {typed₁ : Caller → Q₁ → StateT State (FunctionOracleComp External) R₁}
    {typed₂ : Caller → Q₂ → StateT State (FunctionOracleComp External) R₂}
    (htyped₁ : IsOraclePPTOn (encProd encCaller (encProd encQ₁ encState)) (encProd encR₁ encState)
      fun p => typed₁ p.1 p.2.1 p.2.2)
    (htyped₂ : IsOraclePPTOn (encProd encCaller (encProd encQ₂ encState)) (encProd encR₂ encState)
      fun p => typed₂ p.1 p.2.1 p.2.2) :
    IsOraclePPTOn (encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState)
      (encProd encBits encState)
      (fun ⟨caller, req, st⟩ =>
        (sumElimCodec c₁ c₂).functionOracle
          (sumElimStateHandler (typed₁ caller) (typed₂ caller)) req st) := by
  have : Finite External := htyped₁.finite_operations
  have h1 := IsOraclePPTOn.functionOracle_state c₁ defaultQ₁ hDec₁ hEncR₁ htyped₁
  have h2 := IsOraclePPTOn.functionOracle_state c₂ defaultQ₂ hDec₂ hEncR₂ htyped₂
  have hOp : ComputableInPolyTime
      (fun x : Caller × ((Unit ⊕ Unit) × List Bool) × State => x.2.1.1)
      (encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState)
      (encFinEnum (Unit ⊕ Unit)) := by
    realize_ppt [encHandlerCall]
  have hTest : ComputableInPolyTime
      (fun x : Caller × ((Unit ⊕ Unit) × List Bool) × State => x.2.1.1.isLeft)
      (encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Unit ⊕ Unit)) (encOut := encBool)
      Sum.isLeft).comp hOp
  have hL := h1.preprocess
    (input := encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState)
    (prepare := fun x : Caller × ((Unit ⊕ Unit) × List Bool) × State =>
      (x.1, ((), x.2.1.2), x.2.2))
    (by realize_ppt [encHandlerCall])
  have hR := h2.preprocess
    (input := encHandlerCall encCaller (encFinEnum (Unit ⊕ Unit)) encState)
    (prepare := fun x : Caller × ((Unit ⊕ Unit) × List Bool) × State =>
      (x.1, ((), x.2.1.2), x.2.2))
    (by realize_ppt [encHandlerCall])
  refine (IsOraclePPTOn.cond hTest hL hR).of_eq fun ⟨caller, ⟨op, w⟩, st⟩ => ?_
  cases op with
  | inl u =>
    cases u
    simp only [Sum.isLeft_inl, ↓reduceIte, OracleCodec.functionOracle, sumElimCodec]
    cases c₁.decodeQuery ((), w) <;> rfl
  | inr u =>
    cases u
    simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, OracleCodec.functionOracle,
      sumElimCodec]
    cases c₂.decodeQuery ((), w) <;> rfl

private theorem isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth
    {External Q₁ R₁ Q₂ R₂ α β Caller State : Type} [DecidableEq External]
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encState : State ↪ List Bool}
    (c₁ : OracleCodec Unit Q₁ fun _ => R₁) (defaultQ₁ : Q₁)
    (c₂ : OracleCodec Unit Q₂ fun _ => R₂) (defaultQ₂ : Q₂)
    (hDec₁ : ComputableInPolyTime c₁.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₁))
    (hEncR₁ : ComputableInPolyTime (fun p : Q₁ × R₁ => c₁.encodeReply p.1 p.2)
      (encProd encQ₁ encR₁) encBits)
    (hDec₂ : ComputableInPolyTime c₂.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₂))
    (hEncR₂ : ComputableInPolyTime (fun p : Q₂ × R₂ => c₂.encodeReply p.1 p.2)
      (encProd encQ₂ encR₂) encBits)
    {program : α → FunctionOracleComp (Unit ⊕ Unit) β}
    {typed₁ : Caller → Q₁ → StateT State (FunctionOracleComp External) R₁}
    {typed₂ : Caller → Q₂ → StateT State (FunctionOracleComp External) R₂}
    {prepare : Caller → α} {initial : Caller → State}
    {growth₁ : Caller → Q₁ → ℕ} {growth₂ : Caller → Q₂ → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped₁ : IsOraclePPTOn (encProd encCaller (encProd encQ₁ encState)) (encProd encR₁ encState)
      fun p => typed₁ p.1 p.2.1 p.2.2)
    (htyped₂ : IsOraclePPTOn (encProd encCaller (encProd encQ₂ encState)) (encProd encR₂ encState)
      fun p => typed₂ p.1 p.2.1 p.2.2)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth₁ : PolyBounded (fun p : Caller × Q₁ => (encProd encCaller encQ₁ p).length)
      fun p => growth₁ p.1 p.2)
    (hgrowth₂ : PolyBounded (fun p : Caller × Q₂ => (encProd encCaller encQ₂ p).length)
      fun p => growth₂ p.1 p.2)
    (hpreserve₁ : ∀ a q state, ∀ result ∈ OracleComp.support (typed₁ a q state),
      (encState result.2).length ≤ (encState state).length + growth₁ a q)
    (hpreserve₂ : ∀ a q state, ∀ result ∈ OracleComp.support (typed₂ a q state),
      (encState result.2).length ≤ (encState state).length + growth₂ a q) :
    IsOraclePPTOn encCaller (encProd output encState) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          ((sumElimCodec c₁ c₂).functionOracle (sumElimStateHandler (typed₁ a) (typed₂ a))))
        (program (prepare a))).run (initial a)) := by
  have hHandler := isOraclePPTOn_sumElimCodec_state c₁ defaultQ₁ c₂ defaultQ₂
    hDec₁ hEncR₁ hDec₂ hEncR₂ htyped₁ htyped₂
  have hWG₁ := polyBounded_wordGrowth_of_decode (encCaller := encCaller) hDec₁ hgrowth₁ ()
  have hWG₂ := polyBounded_wordGrowth_of_decode (encCaller := encCaller) hDec₂ hgrowth₂ ()
  obtain ⟨b, hb, hble⟩ := hWG₁.add hWG₂
  refine hprogram.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinEnum (Unit ⊕ Unit))
    (growth := fun a w =>
      (match c₁.decodeQuery ((), w) with | some q => growth₁ a q | none => 0) +
      (match c₂.decodeQuery ((), w) with | some q => growth₂ a q | none => 0))
    hprepare hHandler hinitial (fun _ _ => True) (fun _ => trivial)
    ⟨b, hb, fun ⟨a, w⟩ => hble (a, w)⟩
    fun a ⟨op, w⟩ state _ result hresult => ?_
  cases op with
  | inl u =>
    cases u
    simp only [OracleCodec.functionOracle, sumElimCodec] at hresult
    cases hd : c₁.decodeQuery ((), w) with
    | none =>
      simp only [hd, Option.map_none] at hresult
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
      exact ⟨trivial, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd, Option.map_some, sumElimStateHandler] at hresult
      change result ∈ OracleComp.support ((c₁.encodeReply q <$> typed₁ a q).run state) at hresult
      rw [StateT.run_map] at hresult
      obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      refine ⟨trivial, (hpreserve₁ a q state raw hraw).trans ?_⟩
      dsimp only
      omega
  | inr u =>
    cases u
    simp only [OracleCodec.functionOracle, sumElimCodec] at hresult
    cases hd : c₂.decodeQuery ((), w) with
    | none =>
      simp only [hd, Option.map_none] at hresult
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
      exact ⟨trivial, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd, Option.map_some, sumElimStateHandler] at hresult
      change result ∈ OracleComp.support ((c₂.encodeReply q <$> typed₂ a q).run state) at hresult
      rw [StateT.run_map] at hresult
      obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      refine ⟨trivial, (hpreserve₂ a q state raw hraw).trans ?_⟩
      dsimp only
      omega

private theorem isPPTOn_run_sumElimCodec_of_bounded_growth
    {Q₁ R₁ Q₂ R₂ α β Caller State : Type}
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    {encState : State ↪ List Bool}
    (c₁ : OracleCodec Unit Q₁ fun _ => R₁) (defaultQ₁ : Q₁)
    (c₂ : OracleCodec Unit Q₂ fun _ => R₂) (defaultQ₂ : Q₂)
    (hDec₁ : ComputableInPolyTime c₁.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₁))
    (hEncR₁ : ComputableInPolyTime (fun p : Q₁ × R₁ => c₁.encodeReply p.1 p.2)
      (encProd encQ₁ encR₁) encBits)
    (hDec₂ : ComputableInPolyTime c₂.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ₂))
    (hEncR₂ : ComputableInPolyTime (fun p : Q₂ × R₂ => c₂.encodeReply p.1 p.2)
      (encProd encQ₂ encR₂) encBits)
    {program : α → FunctionOracleComp (Unit ⊕ Unit) β}
    {typed₁ : Caller → Q₁ → StateT State ProbComp R₁}
    {typed₂ : Caller → Q₂ → StateT State ProbComp R₂}
    {prepare : Caller → α} {initial : Caller → State}
    {growth₁ : Caller → Q₁ → ℕ} {growth₂ : Caller → Q₂ → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped₁ : IsPPTOn (encProd encCaller (encProd encQ₁ encState)) (encProd encR₁ encState)
      fun p => typed₁ p.1 p.2.1 p.2.2)
    (htyped₂ : IsPPTOn (encProd encCaller (encProd encQ₂ encState)) (encProd encR₂ encState)
      fun p => typed₂ p.1 p.2.1 p.2.2)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth₁ : PolyBounded (fun p : Caller × Q₁ => (encProd encCaller encQ₁ p).length)
      fun p => growth₁ p.1 p.2)
    (hgrowth₂ : PolyBounded (fun p : Caller × Q₂ => (encProd encCaller encQ₂ p).length)
      fun p => growth₂ p.1 p.2)
    (hpreserve₁ : ∀ a q state, ∀ result ∈ (ProbComp.eval (typed₁ a q state)).support,
      (encState result.2).length ≤ (encState state).length + growth₁ a q)
    (hpreserve₂ : ∀ a q state, ∀ result ∈ (ProbComp.eval (typed₂ a q state)).support,
      (encState result.2).length ≤ (encState state).length + growth₂ a q) :
    IsPPTOn encCaller (encProd output encState) (fun a =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          ((sumElimCodec c₁ c₂).functionOracle (sumElimStateHandler (typed₁ a) (typed₂ a))))
        (program (prepare a))).run (initial a)) := by
  let lifted₁ (a : Caller) (q : Q₁) : StateT State (FunctionOracleComp Empty) R₁ :=
    fun st => ProbOracleComp.sample (typed₁ a q st)
  let lifted₂ (a : Caller) (q : Q₂) : StateT State (FunctionOracleComp Empty) R₂ :=
    fun st => ProbOracleComp.sample (typed₂ a q st)
  have hOpen := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth (External := Empty)
    c₁ defaultQ₁ c₂ defaultQ₂ hDec₁ hEncR₁ hDec₂ hEncR₂ hprogram hprepare
    (typed₁ := lifted₁) (typed₂ := lifted₂)
    htyped₁.isOraclePPTOn htyped₂.isOraclePPTOn hinitial hgrowth₁ hgrowth₂
    (fun a q state result hresult =>
      hpreserve₁ a q state result ((ProbOracleComp.support_sample _).subset hresult))
    (fun a q state result hresult =>
      hpreserve₂ a q state result ((ProbOracleComp.support_sample _).subset hresult))
  refine (hOpen.congr fun a _ _ _ => ?_).isPPTOn
  rw [ProbOracleComp.sample_run_interpret]
  congr 4
  funext ⟨op, w⟩ st
  cases op with
  | inl u =>
    cases u
    simp only [OracleCodec.functionOracle, sumElimCodec]
    cases c₁.decodeQuery ((), w) with
    | none => rfl
    | some q =>
      simp only [Option.map_some, sumElimStateHandler]
      change (c₁.encodeReply q <$> lifted₁ a q).run st =
        ProbOracleComp.sample ((c₁.encodeReply q <$> typed₁ a q).run st)
      simp only [lifted₁, StateT.run_map, ProbOracleComp.sample_map]
      rfl
  | inr u =>
    cases u
    simp only [OracleCodec.functionOracle, sumElimCodec]
    cases c₂.decodeQuery ((), w) with
    | none => rfl
    | some q =>
      simp only [Option.map_some, sumElimStateHandler]
      change (c₂.encodeReply q <$> lifted₂ a q).run st =
        ProbOracleComp.sample ((c₂.encodeReply q <$> typed₂ a q).run st)
      simp only [lifted₂, StateT.run_map, ProbOracleComp.sample_map]
      rfl

end Helpers

/-! ## 4. Strict Oracle-PPT Witnesses for Truncated-Tag Forgery Reductions -/

section TruncatedTagPolyTime

variable {u fullBits τ : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey Salt CTR Nonce AAD PT CT
  AuthIn : Type}

private theorem isPPTOn_muTruncTagOracleWith_inl [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits)) :
    IsPPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd (encProd encCT (encBitVec τ)) (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p =>
        muTruncTagOracleWith S p.1.1 p.1.2.2
          (fun i x => (S.fullMac (p.1.2.1 i) x).truncate τ) (Sum.inl p.2.1) p.2.2 := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encKeys (encProd encEq encSt)
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.aad)
      encDom encAAD := by realize_ppt [encDom, encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.pt)
      encDom encPT := by realize_ppt [encDom, encEq]
  have hEKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.1)
    (by realize_ppt [encDom, encKeys]) hUser
  have hAKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.2.1)
    (by realize_ppt [encDom, encKeys]) hUser
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.2.2)
    (by realize_ppt [encDom, encKeys]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hCt := hEnc.comp (hEKey.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hTag := ComputableInPolyTime.bitVec_setWidth' τ (hFullMac.comp (hAKey.prod hAI))
  dsimp only [muTruncTagOracleWith]
  realize_ppt

private theorem isPPTOn_muTruncTagOracleWith_inr [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits)) :
    IsPPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd encBool (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p =>
        muTruncTagOracleWith S p.1.1 p.1.2.2
          (fun i x => (S.fullMac (p.1.2.1 i) x).truncate τ) (Sum.inr p.2.1) p.2.2 := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encKeys (encProd encVq encSt)
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => (p.2.1.aad, p.2.1.ct))
      encDom (encProd encAAD encCT) := by realize_ppt [encDom, encVq]
  have hAKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.1.2.1)
    (by realize_ppt [encDom, encKeys]) hUser
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.1.2.2)
    (by realize_ppt [encDom, encKeys]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hAI := hAuthIn.comp (hNonce.prod hAadCt)
  have hTag := ComputableInPolyTime.bitVec_setWidth' τ (hFullMac.comp (hAKey.prod hAI))
  dsimp only [muTruncTagOracleWith]
  realize_ppt

private theorem isPPTOn_muTruncTagRunWith [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsPPTOn
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
      encBool
      fun keys =>
        muTruncTagRunWith S keys.1 keys.2.2 (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
          ((sumElimCodec cEnc cVer).adapt AWord) := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let Dom := ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT
  let computeCt (p : Dom) : CT :=
    S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.2 p.2.user) p.2.ctr) p.2.pt
  have hComputeCt : ComputableInPolyTime computeCt (encProd encKeys encEq) encCT := by
    have hUser : ComputableInPolyTime (fun p : Dom => p.2.user)
        (encProd encKeys encEq) (encFinEnum (Fin u)) := by realize_ppt [encEq]
    have hCtr : ComputableInPolyTime (fun p : Dom => p.2.ctr)
        (encProd encKeys encEq) encCTR := by realize_ppt [encEq]
    have hPt : ComputableInPolyTime (fun p : Dom => p.2.pt)
        (encProd encKeys encEq) encPT := by realize_ppt [encEq]
    have hK := ComputableInPolyTime.finFn_apply' (encIn := encProd encKeys encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey) (values := fun p : Dom => p.1.1)
      (by realize_ppt [encKeys]) hUser
    have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encKeys encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encSalt) (values := fun p : Dom => p.1.2.2)
      (by realize_ppt [encKeys]) hUser
    exact hEnc.comp (hK.prod ((hDeriveNonce.comp (hS.prod hCtr)).prod hPt))
  have hT₁ := isPPTOn_muTruncTagOracleWith_inl S hDeriveNonce hEnc hAuthIn hFullMac
  have hT₂ := isPPTOn_muTruncTagOracleWith_inr (encEncKey := encEncKey) S hDeriveNonce hAuthIn
    hFullMac
  let g₁ (keys : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt))
      (eq : MuEncQuery u CTR AAD PT) : ℕ :=
    4 * (encVq ⟨eq.user, eq.ctr, eq.aad, computeCt (keys, eq), 0#τ⟩).length + 4
  have hG₁ : PolyBounded (fun p : Dom => (encProd encKeys encEq p).length) fun p => g₁ p.1 p.2 := by
    have hEntry : ComputableInPolyTime
        (fun p : Dom => (⟨p.2.user, p.2.ctr, p.2.aad, computeCt p, 0#τ⟩ :
          MuVerQuery u CTR AAD CT τ))
        (encProd encKeys encEq) encVq := by realize_ppt [encEq, encVq]
    have hLen := hEntry.polyBounded_length
    dsimp only [g₁]
    growth_poly
  have hRun := isPPTOn_run_sumElimCodec_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (typed₁ := fun keys eq => muTruncTagOracleWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inl eq))
    (typed₂ := fun keys vq => muTruncTagOracleWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inr vq))
    (growth₂ := fun _ _ => 0)
    hA (.const ()) hT₁ hT₂ (.const (⟨[], false⟩ : MuTruncTagState u CTR AAD CT τ))
    hG₁ (PolyBounded.const 0)
    (fun keys eq st res hres => by
      let ct := computeCt (keys, eq)
      let tag := (S.fullMac (keys.2.1 eq.user)
        (S.authInput (S.deriveNonce (keys.2.2 eq.user) eq.ctr) eq.aad ct)).truncate τ
      change res ∈ (ProbComp.eval (pure ((ct, tag),
        ⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩))).support at hres
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      dsimp only [g₁, ct]
      have hT1 := length_encBitVec τ tag
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply])
    (fun keys vq st res hres => by
      let valid := decide ((S.fullMac (keys.2.1 vq.user)
        (S.authInput (S.deriveNonce (keys.2.2 vq.user) vq.ctr) vq.aad vq.ct)).truncate τ = vq.tag)
      change res ∈ (ProbComp.eval (pure (valid,
        ⟨st.log, st.won || (valid && decide (vq ∉ st.log))⟩))).support at hres
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      subst hres
      enc_len [encSt, encMuTruncTagState_apply])
  refine (hRun.map (f := fun p => p.2.won) (by realize_ppt)).congr fun keys => ?_
  simp only [muTruncTagRunWith, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    ProbOracleComp.runState, OracleCodec.interpret_adapt]
  have hElim : sumElimStateHandler
      (fun eq => muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inl eq))
      (fun vq => muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inr vq)) =
      muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) := by
    funext q
    cases q <;> rfl
  rw [hElim]
  exact (PMF.bind_pure_comp (fun a : Unit × MuTruncTagState u CTR AAD CT τ => a.2.won) _).symm

private theorem computableInPolyTime_deriveEtMKeysFromPRKs
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt) :
    ComputableInPolyTime (deriveEtMKeysFromPRKs S) (encFinFn u encPRK)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) := by
  have hEncK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u =>
        (S.splitKey (S.expand (prks i) (S.keyLabel i))).1)
      (encFinFn u encPRK) (encFinFn u encEncKey) :=
    ComputableInPolyTime.finFn fun i =>
      (ComputableInPolyTime.fst encEncKey encAuthKey).comp
        (hSplitKey.comp (hExpand.comp
          ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.keyLabel i)))))
  have hAuthK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u =>
        (S.splitKey (S.expand (prks i) (S.keyLabel i))).2)
      (encFinFn u encPRK) (encFinFn u encAuthKey) :=
    ComputableInPolyTime.finFn fun i =>
      (ComputableInPolyTime.snd encEncKey encAuthKey).comp
        (hSplitKey.comp (hExpand.comp
          ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.keyLabel i)))))
  have hSaltK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u => S.toSalt (S.expand (prks i) (S.saltLabel i)))
      (encFinFn u encPRK) (encFinFn u encSalt) :=
    ComputableInPolyTime.finFn fun i =>
      hToSalt.comp (hExpand.comp
        ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.saltLabel i))))
  exact hEncK.prod (hAuthK.prod hSaltK)

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToExtract`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToExtract` yields an
`IsOraclePPTOn` `Extract` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToExtract [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToExtract S sampleBaseKey samplePRK j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  have hRun := isPPTOn_muTruncTagRunWith S hDeriveNonce hEnc hAuthIn hFullMac
    cEnc defaultEnc cVer defaultVer hDecEnc hEncREnc hDecVer hEncRVer AWord hA
  have hPRK : ComputableInPolyTime
      (fun p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK => fun i : Fin u =>
        if i.val < j.val then p.1.2 i else if i = j then p.2
        else S.extract (p.1.1 i) S.extractLabel)
      (encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK)
      (encFinFn u encPRK) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encPRK i).comp (by realize_ppt)
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        realize_ppt
      · simp only [hlt, heq, ↓reduceIte]
        exact hExtract.comp (((ComputableInPolyTime.finFn_apply encBaseKey i).comp
          (by realize_ppt)).prod (.const S.extractLabel))
  let mkKeys (p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK) :
      (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
    deriveEtMKeysFromPRKs S fun i =>
      if i.val < j.val then p.1.2 i else if i = j then p.2 else S.extract (p.1.1 i) S.extractLabel
  have hPrep : ComputableInPolyTime mkKeys
      (encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) :=
    (computableInPolyTime_deriveEtMKeysFromPRKs S hExpand hSplitKey hToSalt).comp hPRK
  have hPair := isPPTOn_replicateFin2 (u := u) hSampleBase hSamplePRK
  have hQ : IsOraclePPTOn (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK
      fun _ => cOut.queryWord replyCap decodeReply S.extractLabel :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const S.extractLabel))
      (hCapOut.comp (.const S.extractLabel))
      (hDecOut.comp ((ComputableInPolyTime.const S.extractLabel).prod
        (ComputableInPolyTime.snd _ _)))
  have hTail := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with
    (second := fun pair prkJ =>
      let keys := mkKeys (pair, prkJ)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hTail)).of_eq fun _ => ?_
  simp only [muTruncTagToExtract, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

private theorem computableInPolyTime_expandEtMPrep
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt) (j : Fin u) :
    ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
          KeyOut) × KeyOut =>
        ((fun i : Fin u =>
            if i.val < j.val then p.1.1.2.1 i
            else if i = j then (S.splitKey p.1.2).1
            else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1),
         (fun i : Fin u =>
            if i.val < j.val then p.1.1.2.2.1 i
            else if i = j then (S.splitKey p.1.2).2
            else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2),
         (fun i : Fin u =>
            if i.val < j.val then p.1.1.2.2.2 i
            else if i = j then S.toSalt p.2
            else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i)))))
      (encProd (encProd (encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
        (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))) encKeyOut) encKeyOut)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) := by
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
    (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
  let encDom := encProd (encProd encTuple encKeyOut) encKeyOut
  have hE : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        KeyOut) × KeyOut => fun i : Fin u =>
        if i.val < j.val then p.1.1.2.1 i
        else if i = j then (S.splitKey p.1.2).1
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1)
      encDom (encFinFn u encEncKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encEncKey i).comp (by realize_ppt [encDom, encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact (ComputableInPolyTime.fst encEncKey encAuthKey).comp
          (hSplitKey.comp (by realize_ppt [encDom]))
      · simp only [hlt, heq, ↓reduceIte]
        exact (ComputableInPolyTime.fst encEncKey encAuthKey).comp
          (hSplitKey.comp (hExpand.comp
            (((ComputableInPolyTime.finFn_apply encPRK i).comp
              (by realize_ppt [encDom, encTuple])).prod (.const (S.keyLabel i)))))
  have hAu : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        KeyOut) × KeyOut => fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.1 i
        else if i = j then (S.splitKey p.1.2).2
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2)
      encDom (encFinFn u encAuthKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encAuthKey i).comp (by realize_ppt [encDom, encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact (ComputableInPolyTime.snd encEncKey encAuthKey).comp
          (hSplitKey.comp (by realize_ppt [encDom]))
      · simp only [hlt, heq, ↓reduceIte]
        exact (ComputableInPolyTime.snd encEncKey encAuthKey).comp
          (hSplitKey.comp (hExpand.comp
            (((ComputableInPolyTime.finFn_apply encPRK i).comp
              (by realize_ppt [encDom, encTuple])).prod (.const (S.keyLabel i)))))
  have hSa : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
        KeyOut) × KeyOut => fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.2 i
        else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i)))
      encDom (encFinFn u encSalt) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encSalt i).comp (by realize_ppt [encDom, encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToSalt.comp (by realize_ppt [encDom])
      · simp only [hlt, heq, ↓reduceIte]
        exact hToSalt.comp (hExpand.comp
          (((ComputableInPolyTime.finFn_apply encPRK i).comp
            (by realize_ppt [encDom, encTuple])).prod (.const (S.saltLabel i))))
  exact hE.prod (hAu.prod hSa)

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToExpand`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToExpand` yields an
`IsOraclePPTOn` `Expand` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToExpand [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {samplePRK : ProbComp PRK} {sampleEncKey : ProbComp EncKey}
    {sampleAuthKey : ProbComp AuthKey} {sampleSalt : ProbComp Salt}
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (hSampleEnc : IsPPTOn encUnit encEncKey fun _ => sampleEncKey)
    (hSampleAuth : IsPPTOn encUnit encAuthKey fun _ => sampleAuthKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
    (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
  have hRun := isPPTOn_muTruncTagRunWith S hDeriveNonce hEnc hAuthIn hFullMac
    cEnc defaultEnc cVer defaultVer hDecEnc hEncREnc hDecVer hEncRVer AWord hA
  have hPrep := computableInPolyTime_expandEtMPrep S hExpand hSplitKey hToSalt j
  have hSampleTuple := isPPTOn_replicateFin4 (u := u) hSamplePRK hSampleEnc hSampleAuth hSampleSalt
  have hQK : IsOraclePPTOn encTuple encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.keyLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.keyLabel j)))
      (hCapOut.comp (.const (S.keyLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.keyLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  have hQS : IsOraclePPTOn (encProd encTuple encKeyOut) encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.saltLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.saltLabel j)))
      (hCapOut.comp (.const (S.saltLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.saltLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  let mkKeys (p : (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
      KeyOut) × KeyOut) : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
    ((fun i : Fin u =>
        if i.val < j.val then p.1.1.2.1 i else if i = j then (S.splitKey p.1.2).1
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1),
     (fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.1 i else if i = j then (S.splitKey p.1.2).2
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2),
     (fun i : Fin u =>
        if i.val < j.val then p.1.1.2.2.2 i else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i))))
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  have hStep2 := hQS.bind_with (second := fun p sOut =>
    let keys := mkKeys (p, sOut)
    ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
      ((sumElimCodec cEnc cVer).adapt AWord))) hRunO
  have hStep1 := hQK.bind_with (second := fun t kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.saltLabel j)
      let keys := mkKeys ((t, kOut), sOut)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hStep2
  refine (hSampleTuple.isOraclePPTOn.bind hStep1).of_eq fun _ => ?_
  simp only [muTruncTagToExpand, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

private theorem isOraclePPTOn_muTruncTagMultiMACHandler_inl [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (cOut : OracleCodec Unit (Fin u × AuthIn) fun _ => BitVec fullBits)
    (replyCap : Fin u × AuthIn → ℕ) (decodeReply : Fin u × AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery (encProd (encFinEnum (Fin u)) encAuthIn)
      (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap (encProd (encFinEnum (Fin u)) encAuthIn) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : (Fin u × AuthIn) × List Bool => decodeReply p.1 p.2)
      (encProd (encProd (encFinEnum (Fin u)) encAuthIn) encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd (encProd encCT (encBitVec τ)) (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S p.1.1 p.1.2 (Sum.inl p.2.1) p.2.2) := by
  let encCaller := encProd (encFinFn u encEncKey) (encFinFn u encSalt)
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encCaller (encProd encEq encSt)
  have hQOut := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.aad)
      encDom encAAD := by realize_ppt [encDom, encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.2.1.pt)
      encDom encPT := by realize_ppt [encDom, encEq]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ) => p.1.2)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hCt := hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hCall : IsOraclePPTOn encDom (encBitVec fullBits)
      fun p => cOut.queryWord replyCap decodeReply
        (p.2.1.user, S.authInput (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.aad
          (S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.pt)) :=
    hQOut.preprocess (hUser.prod hAI)
  have hCt' := hCt.comp (ComputableInPolyTime.fst encDom (encBitVec fullBits))
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        r.2.truncate τ)
      (encProd encDom (encBitVec fullBits)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (ComputableInPolyTime.snd _ _)
  have hPost : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        let ct := S.enc (r.1.1.1 r.1.2.1.user)
          (S.deriveNonce (r.1.1.2 r.1.2.1.user) r.1.2.1.ctr) r.1.2.1.pt
        let tag := r.2.truncate τ
        ((ct, tag), ⟨⟨r.1.2.1.user, r.1.2.1.ctr, r.1.2.1.aad, ct, tag⟩ :: r.1.2.2.log,
          r.1.2.2.won⟩))
      (encProd encDom (encBitVec fullBits)) (encProd (encProd encCT (encBitVec τ)) encSt) := by
    realize_ppt [encDom, encEq, encSt]
  refine (hCall.map_with (f := fun p fullTag =>
    let ct := S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.pt
    let tag := fullTag.truncate τ
    ((ct, tag), ⟨⟨p.2.1.user, p.2.1.ctr, p.2.1.aad, ct, tag⟩ :: p.2.2.log, p.2.2.won⟩))
    hPost).of_eq fun ⟨keys, eq, st⟩ => ?_
  let ct := S.enc (keys.1 eq.user) (S.deriveNonce (keys.2 eq.user) eq.ctr) eq.pt
  let ai := S.authInput (S.deriveNonce (keys.2 eq.user) eq.ctr) eq.aad ct
  change (fun fullTag : BitVec fullBits =>
      ((ct, fullTag.truncate τ),
        ({ log := { user := eq.user, ctr := eq.ctr, aad := eq.aad, ct := ct,
                    tag := fullTag.truncate τ } :: st.log,
           won := st.won } : MuTruncTagState u CTR AAD CT τ))) <$>
      cOut.queryWord replyCap decodeReply (eq.user, ai) =
    cOut.toWord replyCap decodeReply
      (ProbOracleComp.query (eq.user, ai) >>= fun fullTag =>
        pure ((ct, fullTag.truncate τ),
          ({ log := { user := eq.user, ctr := eq.ctr, aad := eq.aad, ct := ct,
                      tag := fullTag.truncate τ } :: st.log,
             won := st.won } : MuTruncTagState u CTR AAD CT τ)))
  simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]

private theorem isOraclePPTOn_muTruncTagMultiMACHandler_inr [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (cOut : OracleCodec Unit (Fin u × AuthIn) fun _ => BitVec fullBits)
    (replyCap : Fin u × AuthIn → ℕ) (decodeReply : Fin u × AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery (encProd (encFinEnum (Fin u)) encAuthIn)
      (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap (encProd (encFinEnum (Fin u)) encAuthIn) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : (Fin u × AuthIn) × List Bool => decodeReply p.1 p.2)
      (encProd (encProd (encFinEnum (Fin u)) encAuthIn) encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd encBool (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S p.1.1 p.1.2 (Sum.inr p.2.1) p.2.2) := by
  let encCaller := encProd (encFinFn u encEncKey) (encFinFn u encSalt)
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encDom := encProd encCaller (encProd encVq encSt)
  have hQOut := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => (p.2.1.aad, p.2.1.ct))
      encDom (encProd encAAD encCT) := by realize_ppt [encDom, encVq]
  have hSalt := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ) => p.1.2)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hSalt.prod hCtr)
  have hAI := hAuthIn.comp (hNonce.prod hAadCt)
  have hCall : IsOraclePPTOn encDom (encBitVec fullBits)
      fun p => cOut.queryWord replyCap decodeReply
        (p.2.1.user, S.authInput (S.deriveNonce (p.1.2 p.2.1.user) p.2.1.ctr) p.2.1.aad
          p.2.1.ct) :=
    hQOut.preprocess (hUser.prod hAI)
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        r.2.truncate τ)
      (encProd encDom (encBitVec fullBits)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (ComputableInPolyTime.snd _ _)
  have hPost : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt)) ×
          (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)) × BitVec fullBits =>
        let valid := decide (r.2.truncate τ = r.1.2.1.tag)
        let fresh := decide (r.1.2.1 ∉ r.1.2.2.log)
        (valid, ⟨r.1.2.2.log, r.1.2.2.won || (valid && fresh)⟩))
      (encProd encDom (encBitVec fullBits)) (encProd encBool encSt) := by
    realize_ppt [encDom, encVq, encSt]
  refine (hCall.map_with
    (f := fun (p : ((Fin u → EncKey) × (Fin u → Salt)) ×
        (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)) (fullTag : BitVec fullBits) =>
      let valid := decide (fullTag.truncate τ = p.2.1.tag)
      let fresh := decide (p.2.1 ∉ p.2.2.log)
      (valid, ⟨p.2.2.log, p.2.2.won || (valid && fresh)⟩)) hPost).of_eq fun ⟨keys, vq, st⟩ => ?_
  let ai := S.authInput (S.deriveNonce (keys.2 vq.user) vq.ctr) vq.aad vq.ct
  change (fun fullTag : BitVec fullBits =>
      let valid := decide (fullTag.truncate τ = vq.tag)
      let fresh := decide (vq ∉ st.log)
      (valid, ({ log := st.log, won := st.won || (valid && fresh) } :
        MuTruncTagState u CTR AAD CT τ))) <$>
      cOut.queryWord replyCap decodeReply (vq.user, ai) =
    cOut.toWord replyCap decodeReply
      (ProbOracleComp.query (vq.user, ai) >>= fun fullTag =>
        let valid := decide (fullTag.truncate τ = vq.tag)
        let fresh := decide (vq ∉ st.log)
        pure (valid, ({ log := st.log, won := st.won || (valid && fresh) } :
          MuTruncTagState u CTR AAD CT τ)))
  simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToMultiMAC`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToMultiMAC` yields an
`IsOraclePPTOn` multi-key MAC PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToMultiMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit (Fin u × AuthIn) fun _ => BitVec fullBits)
    (replyCap : Fin u × AuthIn → ℕ) (decodeReply : Fin u × AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery (encProd (encFinEnum (Fin u)) encAuthIn)
      (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap (encProd (encFinEnum (Fin u)) encAuthIn) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : (Fin u × AuthIn) × List Bool => decodeReply p.1 p.2)
      (encProd (encProd (encFinEnum (Fin u)) encAuthIn) encBits) (encBitVec fullBits))
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn (encProd (encFinFn u encEncKey) (encFinFn u encSalt)) encBool fun p =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToMultiMAC S p.1 p.2 ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encCaller := encProd (encFinFn u encEncKey) (encFinFn u encSalt)
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let computeCt (p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT) : CT :=
    S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2 p.2.user) p.2.ctr) p.2.pt
  have hComputeCt : ComputableInPolyTime computeCt (encProd encCaller encEq) encCT := by
    have hUser : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.2.user)
        (encProd encCaller encEq) (encFinEnum (Fin u)) := by realize_ppt [encEq]
    have hCtr : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.2.ctr)
        (encProd encCaller encEq) encCTR := by realize_ppt [encEq]
    have hPt : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.2.pt)
        (encProd encCaller encEq) encPT := by realize_ppt [encEq]
    have hK := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
      (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.1.1)
      (by realize_ppt [encCaller]) hUser
    have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
      (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
      (values := fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT => p.1.2)
      (by realize_ppt [encCaller]) hUser
    exact hEnc.comp (hK.prod ((hDeriveNonce.comp (hS.prod hCtr)).prod hPt))
  have hT₁ := isOraclePPTOn_muTruncTagMultiMACHandler_inl S hDeriveNonce hEnc hAuthIn
    cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hT₂ := isOraclePPTOn_muTruncTagMultiMACHandler_inr (encEncKey := encEncKey) S hDeriveNonce
    hAuthIn cOut replyCap decodeReply hEncOut hCapOut hDecOut
  let g₁ (keys : (Fin u → EncKey) × (Fin u → Salt)) (eq : MuEncQuery u CTR AAD PT) : ℕ :=
    4 * (encVq ⟨eq.user, eq.ctr, eq.aad, computeCt (keys, eq), 0#τ⟩).length + 4
  have hG₁ : PolyBounded (fun p : ((Fin u → EncKey) × (Fin u → Salt)) ×
      MuEncQuery u CTR AAD PT => (encProd encCaller encEq p).length) fun p => g₁ p.1 p.2 := by
    have hEntry : ComputableInPolyTime
        (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
          (⟨p.2.user, p.2.ctr, p.2.aad, computeCt p, 0#τ⟩ : MuVerQuery u CTR AAD CT τ))
        (encProd encCaller encEq) encVq := by realize_ppt [encEq, encVq]
    have hLen := hEntry.polyBounded_length
    dsimp only [g₁]
    growth_poly
  have hRun := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (typed₁ := fun keys eq st => cOut.toWord replyCap decodeReply
      (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inl eq) st))
    (typed₂ := fun keys vq st => cOut.toWord replyCap decodeReply
      (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inr vq) st))
    (growth₂ := fun _ _ => 0)
    hA (.const ()) hT₁ hT₂ (.const (⟨[], false⟩ : MuTruncTagState u CTR AAD CT τ))
    hG₁ (PolyBounded.const 0)
    (fun keys eq st res hres => by
      let ct := computeCt (keys, eq)
      let ai := S.authInput (S.deriveNonce (keys.2 eq.user) eq.ctr) eq.aad ct
      change res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
        (ProbOracleComp.query (eq.user, ai) >>= fun fullTag =>
          pure ((ct, fullTag.truncate τ),
            ⟨⟨eq.user, eq.ctr, eq.aad, ct, fullTag.truncate τ⟩ :: st.log, st.won⟩))) at hres
      simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hres
      obtain ⟨fullTag, _, hmem⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
      dsimp only [g₁, ct, computeCt]
      have hT1 := length_encBitVec τ (fullTag.truncate τ)
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply])
    (fun keys vq st res hres => by
      let ai := S.authInput (S.deriveNonce (keys.2 vq.user) vq.ctr) vq.aad vq.ct
      change res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
        (ProbOracleComp.query (vq.user, ai) >>= fun fullTag =>
          let valid := decide (fullTag.truncate τ = vq.tag)
          let fresh := decide (vq ∉ st.log)
          pure (valid, ⟨st.log, st.won || (valid && fresh)⟩))) at hres
      simp only [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure] at hres
      obtain ⟨fullTag, _, hmem⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
      enc_len [encSt, encMuTruncTagState_apply])
  refine (hRun.map (f := fun p => p.2.won) (by realize_ppt)).of_eq fun keys => ?_
  simp only [muTruncTagToMultiMAC, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]
  rw [simulate_run_interpret_sumHandler, OracleCodec.interpret_adapt]
  have hElim : sumElimStateHandler
      (fun eq st => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inl eq) st))
      (fun vq st => cOut.toWord replyCap decodeReply
        (muTruncTagMultiMACHandler S keys.1 keys.2 (Sum.inr vq) st)) =
      fun q st => ProbOracleComp.simulate (cOut.queryWord replyCap decodeReply)
        (muTruncTagMultiMACHandler S keys.1 keys.2 q st) := by
    funext q
    cases q <;> rfl
  exact congrArg (fun (h : (q : MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) →
      StateT (MuTruncTagState u CTR AAD CT τ) (FunctionOracleComp Unit)
        (muTruncTagSpec u CTR AAD PT CT τ q)) =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          ((sumElimCodec cEnc cVer).functionOracle h))
        AWord).run ⟨[], false⟩ >>= fun p => pure p.2.won) hElim

private theorem isOraclePPTOn_muTruncTagMACHandler [DecidableEq AuthIn]
    {encAuthKey : AuthKey ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encFinFn u encAuthKey)
        (encProd (encProd (encFinEnum (Fin u)) encAuthIn)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      (encProd (encBitVec fullBits)
        (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMACHandler S sampleFullTag j p.1 p.2.1 p.2.2) := by
  let encK := encProd (encFinEnum (Fin u)) encAuthIn
  let encCache := encList (encProd encK (encBitVec fullBits))
  let encIn := encProd (encFinFn u encAuthKey) (encProd encK encCache)
  have hTestLt : ComputableInPolyTime
      (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        decide (p.2.1.1.val < j.val)) encIn encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.finVal (by realize_ppt [encIn, encK]))
      (.const j.val)
  have hTestEq : ComputableInPolyTime
      (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        decide (p.2.1.1 = j)) encIn encBool := by realize_ppt [encIn, encK]
  have hBranchLt : IsOraclePPTOn encIn (encProd (encBitVec fullBits) encCache)
      fun p => memoize (fun _ => ProbOracleComp.sample (spec := fun _ : Unit × List Bool =>
        List Bool) sampleFullTag) p.2.1 p.2.2 :=
    IsOraclePPTOn.memoize (Operation := Unit) (keyEncoding := encK)
      (valueEncoding := encBitVec fullBits)
      ((hSampleTag.preprocess (.const ())).isOraclePPTOn (Operation := Unit))
      (by realize_ppt [encIn, encK]) (by realize_ppt [encIn, encCache])
  have hBranchEq : IsOraclePPTOn encIn (encProd (encBitVec fullBits) encCache)
      fun p => (fun r => (r, p.2.2)) <$> cOut.queryWord replyCap decodeReply p.2.1.2 :=
    ((IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess
      (by realize_ppt [encIn, encK])).map_with (by realize_ppt [encIn, encCache])
  have hBranchGt : IsOraclePPTOn (Operation := Unit) encIn (encProd (encBitVec fullBits) encCache)
      fun p => pure (S.fullMac (p.1 p.2.1.1) p.2.1.2, p.2.2) := by
    have hIdx : ComputableInPolyTime
        (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn => p.2.1.1)
        encIn (encFinEnum (Fin u)) := by realize_ppt [encIn, encK]
    have hIn : ComputableInPolyTime
        (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn => p.2.1.2)
        encIn encAuthIn := by realize_ppt [encIn, encK]
    have hCacheP : ComputableInPolyTime
        (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn => p.2.2)
        encIn encCache := by realize_ppt [encIn, encCache]
    have hAK := ComputableInPolyTime.finFn_apply' (encIn := encIn)
      (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
      (values := fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        p.1) (by realize_ppt [encIn]) hIdx
    have hMac := hFullMac.comp (hAK.prod hIn)
    exact (hMac.prod hCacheP).isOraclePPTOn (Operation := Unit)
  have hCond :=
    IsOraclePPTOn.cond hTestLt hBranchLt (IsOraclePPTOn.cond hTestEq hBranchEq hBranchGt)
  refine hCond.of_eq fun ⟨authKeys, ⟨i, x⟩, cache⟩ => ?_
  dsimp only [muTruncTagMACHandler]
  by_cases hlt : i.val < j.val
  · simp only [hlt, decide_true, ↓reduceIte, OracleCodec.toWord_sample]
    unfold memoize
    cases cache.lookup (i, x) with
    | none => simp only [bind_pure_comp, ProbOracleComp.sample_map]
    | some _ => rfl
  · by_cases heq : i = j
    · subst heq
      simp only [Nat.lt_irrefl, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_map, OracleCodec.toWord_query]
    · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem cache_growth_muTruncTagMACHandler [DecidableEq AuthIn]
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u) (authKeys : Fin u → AuthKey)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (i : Fin u) (x : AuthIn) (cache : MuTagCache u fullBits AuthIn)
    {res : BitVec fullBits × MuTagCache u fullBits AuthIn}
    (hres : res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
      (muTruncTagMACHandler S sampleFullTag j authKeys (i, x) cache))) :
    (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)) res.2).length ≤
      (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
          cache).length +
        4 * (encProd (encFinEnum (Fin u)) encAuthIn (i, x)).length + 2 * fullBits + 3 := by
  dsimp only [muTruncTagMACHandler] at hres
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceIte, OracleCodec.toWord_sample] at hres
    have hmem : res ∈ (ProbComp.eval (memoize (fun _ => sampleFullTag) (i, x) cache)).support :=
      (ProbOracleComp.support_sample _).subset hres
    unfold memoize at hmem
    cases hlook : cache.lookup (i, x) with
    | some v =>
      simp only [hlook, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
      subst hmem
      dsimp only
      omega
    | none =>
      simp only [hlook, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hmem
      obtain ⟨v, _, rfl⟩ := hmem
      have hlen : (encBitVec fullBits v).length = fullBits := length_encBitVec fullBits v
      enc_len
  · by_cases heq : i = j
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, OracleCodec.toWord_map,
        OracleCodec.toWord_query] at hres
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      dsimp only
      omega
    · simp only [hlt, heq, ↓reduceIte, OracleCodec.toWord_pure] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      dsimp only
      omega

private def fusedMACEncHandler [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (eq : MuEncQuery u CTR AAD PT) :
    StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
      (FunctionOracleComp Unit) (CT × BitVec τ) := fun ⟨st, cache⟩ => do
  let nonce := S.deriveNonce (keys.2.1 eq.user) eq.ctr
  let ct := S.enc (keys.1 eq.user) nonce eq.pt
  let (fullTag, cache') ← cOut.toWord replyCap decodeReply
    (muTruncTagMACHandler S sampleFullTag j keys.2.2 (eq.user, S.authInput nonce eq.aad ct) cache)
  let tag := fullTag.truncate τ
  return ((ct, tag), (⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩, cache'))

private def fusedMACVerHandler [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (vq : MuVerQuery u CTR AAD CT τ) :
    StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
      (FunctionOracleComp Unit) Bool := fun ⟨st, cache⟩ => do
  let nonce := S.deriveNonce (keys.2.1 vq.user) vq.ctr
  let (fullTag, cache') ← cOut.toWord replyCap decodeReply
    (muTruncTagMACHandler S sampleFullTag j keys.2.2 (vq.user, S.authInput nonce vq.aad vq.ct)
      cache)
  let valid := decide (fullTag.truncate τ = vq.tag)
  let fresh := decide (vq ∉ st.log)
  return (valid, (⟨st.log, st.won || (valid && fresh)⟩, cache'))

private theorem isOraclePPTOn_fusedMACEncHandler [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
            (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))))
      (encProd (encProd encCT (encBitVec τ))
        (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      fun p => fusedMACEncHandler S sampleFullTag j cOut replyCap decodeReply p.1 p.2.1 p.2.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  let encJoint := encProd encSt encCache
  let encDom := encProd encCaller (encProd encEq encJoint)
  have hMAC := isOraclePPTOn_muTruncTagMACHandler S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.aad)
      encDom encAAD := by realize_ppt [encDom, encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuEncQuery u CTR AAD PT ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.pt)
      encDom encPT := by realize_ppt [encDom, encEq]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuEncQuery u CTR AAD PT ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.1.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuEncQuery u CTR AAD PT ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.1.2.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hCt := hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hCall := hMAC.preprocess (input := encDom)
    (prepare := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuEncQuery u CTR AAD PT ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) =>
      (p.1.2.2, (p.2.1.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.aad
        (S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.pt)),
        p.2.2.2))
    (by realize_ppt [encDom, encCaller, encEq, encJoint])
  have hCt' := hCt.comp (ComputableInPolyTime.fst encDom (encProd (encBitVec fullBits) encCache))
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          (MuEncQuery u CTR AAD PT ×
            (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn))) ×
          (BitVec fullBits × MuTagCache u fullBits AuthIn) => r.2.1.truncate τ)
      (encProd encDom (encProd (encBitVec fullBits) encCache)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (by realize_ppt)
  refine (hCall.map_with (f := fun p res =>
    let ct := S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.pt
    let tag := res.1.truncate τ
    ((ct, tag), (⟨⟨p.2.1.user, p.2.1.ctr, p.2.1.aad, ct, tag⟩ :: p.2.2.1.log, p.2.2.1.won⟩,
      res.2))) (by realize_ppt [encDom])).of_eq fun ⟨k, eq, st, c⟩ => ?_
  simp only [fusedMACEncHandler, map_eq_bind_pure_comp, Function.comp_def]

private theorem isOraclePPTOn_fusedMACVerHandler [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
            (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))))
      (encProd encBool
        (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      fun p => fusedMACVerHandler S sampleFullTag j cOut replyCap decodeReply p.1 p.2.1 p.2.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  let encJoint := encProd encSt encCache
  let encDom := encProd encCaller (encProd encVq encJoint)
  have hMAC := isOraclePPTOn_muTruncTagMACHandler S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.user)
      encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.2.1.ctr)
      encDom encCTR := by realize_ppt [encDom, encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => (p.2.1.aad, p.2.1.ct))
      encDom (encProd encAAD encCT) := by realize_ppt [encDom, encVq]
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuVerQuery u CTR AAD CT τ ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) => p.1.2.1)
    (by realize_ppt [encDom, encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hAI := hAuthIn.comp (hNonce.prod hAadCt)
  have hCall := hMAC.preprocess (input := encDom)
    (prepare := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      (MuVerQuery u CTR AAD CT τ ×
        (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)) =>
      (p.1.2.2, (p.2.1.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.aad
        p.2.1.ct), p.2.2.2))
    (by realize_ppt [encDom, encCaller, encVq, encJoint])
  have hTag' : ComputableInPolyTime
      (fun r : (((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          (MuVerQuery u CTR AAD CT τ ×
            (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn))) ×
          (BitVec fullBits × MuTagCache u fullBits AuthIn) => r.2.1.truncate τ)
      (encProd encDom (encProd (encBitVec fullBits) encCache)) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (by realize_ppt)
  refine (hCall.map_with
    (f := fun (p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        (MuVerQuery u CTR AAD CT τ ×
          (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)))
        (res : BitVec fullBits × MuTagCache u fullBits AuthIn) =>
      let valid := decide (res.1.truncate τ = p.2.1.tag)
      let fresh := decide (p.2.1 ∉ p.2.2.1.log)
      (valid, (⟨p.2.2.1.log, p.2.2.1.won || (valid && fresh)⟩, res.2)))
    (by realize_ppt [encDom, encJoint])).of_eq fun ⟨k, vq, st, c⟩ => ?_
  simp only [fusedMACVerHandler, map_eq_bind_pure_comp, Function.comp_def]

private theorem fusedMAC_eq_toWord_muTruncTagToMAC_body [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) (authKeys : Fin u → AuthKey)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit) :
    (fun p : Unit × (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn) =>
        p.2.1.won) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          ((sumElimCodec cEnc cVer).functionOracle (sumElimStateHandler
            (fusedMACEncHandler S sampleFullTag j cOut replyCap decodeReply
              (encKeys, salts, authKeys))
            (fusedMACVerHandler S sampleFullTag j cOut replyCap decodeReply
              (encKeys, salts, authKeys)))))
        AWord).run (⟨[], false⟩, []) =
      cOut.toWord replyCap decodeReply
        (Prod.fst <$>
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
              (muTruncTagMACHandler S sampleFullTag j authKeys))
            (muTruncTagToMultiMAC S encKeys salts
              ((sumElimCodec cEnc cVer).adapt AWord))).run []) := by
  let hInner := OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (muTruncTagMultiMACHandler S encKeys salts)
  let hOuter := OracleComp.sumHandler
    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
    (muTruncTagMACHandler S sampleFullTag j authKeys)
  have hFuse := map_run_interpret_nested
    (muTruncTagMultiMACHandler S encKeys salts)
    (muTruncTagMACHandler S sampleFullTag j authKeys)
    ((sumElimCodec cEnc cVer).adapt AWord) ⟨[], false⟩ []
  rw [muTruncTagToMultiMAC, OracleComp.interpret_bind, StateT.run_bind]
  have hpost :
      (Prod.fst <$>
        (((OracleComp.interpret hOuter ((OracleComp.interpret hInner
          ((sumElimCodec cEnc cVer).adapt AWord)).run ⟨[], false⟩)).run []) >>= fun p =>
            (OracleComp.interpret hOuter (pure p.1.2.won)).run p.2)) =
      (fun p => p.2.1.won) <$>
        ((fun p : (Unit × MuTruncTagState u CTR AAD CT τ) × MuTagCache u fullBits AuthIn =>
            (p.1.1, (p.1.2, p.2))) <$>
          (OracleComp.interpret hOuter ((OracleComp.interpret hInner
            ((sumElimCodec cEnc cVer).adapt AWord)).run ⟨[], false⟩)).run []) := by
    simp only [OracleComp.interpret_pure, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
  rw [hpost, hFuse, OracleCodec.toWord_map, OracleCodec.toWord,
    simulate_run_interpret_sumHandler, OracleCodec.interpret_adapt]
  congr 1
  refine congrArg (fun (h : (Unit ⊕ Unit) × List Bool →
      StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
        (FunctionOracleComp Unit) (List Bool)) =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          h)
        AWord).run (⟨[], false⟩, [])) ?_
  funext req st
  refine congrArg (fun (f : (q : MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) →
      StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
        (FunctionOracleComp Unit) (muTruncTagSpec u CTR AAD PT CT τ q)) =>
      (sumElimCodec cEnc cVer).functionOracle f req st) ?_
  funext q st'
  cases q with
  | inl eq =>
    simp only [sumElimStateHandler, fusedMACEncHandler, fuseStateHandler, muTruncTagMultiMACHandler,
      ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind, StateT.run_pure,
      OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl
  | inr vq =>
    simp only [sumElimStateHandler, fusedMACVerHandler, fuseStateHandler, muTruncTagMultiMACHandler,
      ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, OracleComp.sumHandler, StateT.run_bind, StateT.run_pure,
      OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl

private def fusedMACEncGrowth
    (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool) (encCT : CT ↪ List Bool)
    (encAuthIn : AuthIn ↪ List Bool)
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (eq : MuEncQuery u CTR AAD PT) : ℕ :=
  let ct := S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.pt
  let ai := S.authInput (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.aad ct
  8 * (encMuVerQuery u encCTR encAAD encCT τ ⟨eq.user, eq.ctr, eq.aad, ct, 0#τ⟩).length +
    4 * (encProd (encFinEnum (Fin u)) encAuthIn (eq.user, ai)).length +
    2 * fullBits + 11

private def fusedMACVerGrowth
    (encAuthIn : AuthIn ↪ List Bool)
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (vq : MuVerQuery u CTR AAD CT τ) : ℕ :=
  4 * (encProd (encFinEnum (Fin u)) encAuthIn
    (vq.user, S.authInput (S.deriveNonce (keys.2.1 vq.user) vq.ctr) vq.aad vq.ct)).length +
    2 * fullBits + 3

private theorem polyBounded_fusedMACEnc_growth
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn) :
    PolyBounded
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          MuEncQuery u CTR AAD PT =>
        (encProd
          (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
          (encMuEncQuery u encCTR encAAD encPT) p).length)
      fun p => fusedMACEncGrowth encCTR encAAD encCT encAuthIn S p.1 p.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.user)
      (encProd encCaller encEq) (encFinEnum (Fin u)) := by realize_ppt [encEq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.ctr)
      (encProd encCaller encEq) encCTR := by realize_ppt [encEq]
  have hAad : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.aad)
      (encProd encCaller encEq) encAAD := by realize_ppt [encEq]
  have hPt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT => p.2.pt)
      (encProd encCaller encEq) encPT := by realize_ppt [encEq]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      MuEncQuery u CTR AAD PT => p.1.1)
    (by realize_ppt [encCaller]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encEq)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      MuEncQuery u CTR AAD PT => p.1.2.1)
    (by realize_ppt [encCaller]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt)
      (encProd encCaller encEq) encCT :=
    hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad
          (S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt))
      (encProd encCaller encEq) encAuthIn :=
    hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  have hEntry : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        (⟨p.2.user, p.2.ctr, p.2.aad,
          S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt, 0#τ⟩ :
          MuVerQuery u CTR AAD CT τ))
      (encProd encCaller encEq) encVq := by realize_ppt [encEq, encVq]
  have hKey : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuEncQuery u CTR AAD PT =>
        (p.2.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad
          (S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt)))
      (encProd encCaller encEq) (encProd (encFinEnum (Fin u)) encAuthIn) := by realize_ppt [encEq]
  have hLen1 := hEntry.polyBounded_length
  have hLen2 := hKey.polyBounded_length
  dsimp only [fusedMACEncGrowth]
  growth_poly

private theorem polyBounded_fusedMACVer_growth
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn) :
    PolyBounded
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          MuVerQuery u CTR AAD CT τ =>
        (encProd
          (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
          (encMuVerQuery u encCTR encAAD encCT τ) p).length)
      fun p => fusedMACVerGrowth encAuthIn S p.1 p.2 := by
  let encCaller :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  have hUser : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ => p.2.user)
      (encProd encCaller encVq) (encFinEnum (Fin u)) := by realize_ppt [encVq]
  have hCtr : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ => p.2.ctr)
      (encProd encCaller encVq) encCTR := by realize_ppt [encVq]
  have hAadCt : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ => (p.2.aad, p.2.ct))
      (encProd encCaller encVq) (encProd encAAD encCT) := by realize_ppt [encVq]
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encProd encCaller encVq)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
      MuVerQuery u CTR AAD CT τ => p.1.2.1)
    (by realize_ppt [encCaller]) hUser
  have hAI : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ =>
        S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad p.2.ct)
      (encProd encCaller encVq) encAuthIn :=
    hAuthIn.comp ((hDeriveNonce.comp (hS.prod hCtr)).prod hAadCt)
  have hKey : ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
        MuVerQuery u CTR AAD CT τ =>
        (p.2.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad p.2.ct))
      (encProd encCaller encVq) (encProd (encFinEnum (Fin u)) encAuthIn) := by realize_ppt [encVq]
  have hLen := hKey.polyBounded_length
  dsimp only [fusedMACVerGrowth]
  growth_poly

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToMAC`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToMAC` yields an
`IsOraclePPTOn` single-key `fullMac` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleEnc : IsPPTOn encUnit encEncKey fun _ => sampleEncKey)
    (hSampleAuth : IsPPTOn encUnit encAuthKey fun _ => sampleAuthKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits))
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  let encJoint := encProd encSt encCache
  have hT₁ := isOraclePPTOn_fusedMACEncHandler S hDeriveNonce hEnc hAuthIn hFullMac hSampleTag j
    cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hT₂ := isOraclePPTOn_fusedMACVerHandler (encEncKey := encEncKey) S hDeriveNonce hAuthIn
    hFullMac hSampleTag j cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hG₁ := polyBounded_fusedMACEnc_growth (encAuthKey := encAuthKey) S hDeriveNonce hEnc hAuthIn
  have hG₂ := polyBounded_fusedMACVer_growth (encEncKey := encEncKey) (encAuthKey := encAuthKey) S
    hDeriveNonce hAuthIn
  have hRun := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (growth₁ := fusedMACEncGrowth encCTR encAAD encCT encAuthIn S)
    (growth₂ := fusedMACVerGrowth encAuthIn S)
    hA (.const ()) hT₁ hT₂ (.const (⟨[], false⟩, []))
    hG₁ hG₂
    (fun keys eq ⟨st, cache⟩ res hres => by
      dsimp only [fusedMACEncHandler] at hres
      obtain ⟨⟨fullTag, cache'⟩, hmem, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
      have hc := cache_growth_muTruncTagMACHandler (encAuthIn := encAuthIn) S sampleFullTag j
        keys.2.2 cOut replyCap decodeReply eq.user
        (S.authInput (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.aad
          (S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.pt))
        cache hmem
      rw [length_encProd] at hc
      dsimp only [fusedMACEncGrowth] at hc ⊢
      have hT1 := length_encBitVec τ (fullTag.truncate τ)
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encJoint, encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply, encCache])
    (fun keys vq ⟨st, cache⟩ res hres => by
      dsimp only [fusedMACVerHandler] at hres
      obtain ⟨⟨fullTag, cache'⟩, hmem, hpure⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
      have hc := cache_growth_muTruncTagMACHandler (encAuthIn := encAuthIn) S sampleFullTag j
        keys.2.2 cOut replyCap decodeReply vq.user
        (S.authInput (S.deriveNonce (keys.2.1 vq.user) vq.ctr) vq.aad vq.ct) cache hmem
      rw [length_encProd] at hc
      dsimp only [fusedMACVerGrowth] at hc ⊢
      enc_len [encJoint, encSt, encMuTruncTagState_apply, encCache])
  have hSampleTuple := isPPTOn_replicateFin3 (u := u) hSampleEnc hSampleSalt hSampleAuth
  have hBody := hRun.map (f := fun p => p.2.1.won) (by realize_ppt)
  refine (hSampleTuple.isOraclePPTOn.bind hBody).of_eq fun _ => ?_
  simp only [muTruncTagToMAC, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun encKeys => ?_)
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun salts => ?_)
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun authKeys => ?_)
  exact fusedMAC_eq_toWord_muTruncTagToMAC_body S sampleFullTag j cEnc cVer cOut replyCap
    decodeReply encKeys salts authKeys AWord

end TruncatedTagPolyTime

/-! ## 5. Strict Oracle-PPT Witnesses for Multi-User Confidentiality Reductions -/

section ConfidentialityPolyTime

variable {u : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

/-- Combine two reply decoders along a disjoint sum of query types (`Sum.elim` reply family). -/
@[expose] def sumElimDecodeReply {Q₁ Q₂ R₁ R₂ : Type}
    (dec₁ : Q₁ → List Bool → R₁) (dec₂ : Q₂ → List Bool → R₂) :
    (q : Q₁ ⊕ Q₂) → List Bool → Sum.elim (fun _ : Q₁ => R₁) (fun _ : Q₂ => R₂) q
  | Sum.inl q, bits => dec₁ q bits
  | Sum.inr q, bits => dec₂ q bits

/-- Left-channel simplification for `sumElimDecodeReply`. -/
@[simp, scoped grind =]
theorem sumElimDecodeReply_inl {Q₁ Q₂ R₁ R₂ : Type}
    (dec₁ : Q₁ → List Bool → R₁) (dec₂ : Q₂ → List Bool → R₂) (q : Q₁) (bits : List Bool) :
    sumElimDecodeReply dec₁ dec₂ (Sum.inl q) bits = dec₁ q bits := rfl

/-- Right-channel simplification for `sumElimDecodeReply`. -/
@[simp, scoped grind =]
theorem sumElimDecodeReply_inr {Q₁ Q₂ R₁ R₂ : Type}
    (dec₁ : Q₁ → List Bool → R₁) (dec₂ : Q₂ → List Bool → R₂) (q : Q₂) (bits : List Bool) :
    sumElimDecodeReply dec₁ dec₂ (Sum.inr q) bits = dec₂ q bits := rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `indDollarToAE`**: embedding an
encryption-only `IND$-CPA` adversary as a two-channel `NonceCipher.AE` adversary preserves
`IsOraclePPTOn` under `sumElimCodec`. -/
theorem isOraclePPTOn_indDollarToAE
    {encPT : PT ↪ List Bool} {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool}
    {encNonce : Nonce ↪ List Bool}
    (cEnc : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (cDec : OracleCodec Unit (NonceCipher.DecQuery CT AAD Nonce) fun _ => Option PT)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (NonceCipher.encEncQuery encPT encAAD encNonce)))
    (hEncQEnc : ComputableInPolyTime cEnc.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce)
      (encProd (encFinEnum Unit) encBits))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) (encSilentOption encCT)) encBits)
    (replyCapEnc : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReplyEnc : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hCapEnc : ComputableInPolyTime replyCapEnc
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecREnc : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReplyEnc p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (replyCapDec : NonceCipher.DecQuery CT AAD Nonce → ℕ)
    (decodeReplyDec : NonceCipher.DecQuery CT AAD Nonce → List Bool → Option PT)
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      (sumElimCodec cEnc cDec).toWord (Sum.elim replyCapEnc replyCapDec)
        (sumElimDecodeReply decodeReplyEnc decodeReplyDec)
        (indDollarToAE (cEnc.adapt AWord)) := by
  let encQ := NonceCipher.encEncQuery encPT encAAD encNonce
  let cSum := sumElimCodec cEnc cDec
  let capSum := Sum.elim replyCapEnc replyCapDec
  let decSum := sumElimDecodeReply decodeReplyEnc decodeReplyDec
  have hQEnc : IsOraclePPTOn encQ (encSilentOption encCT)
      fun q => cSum.queryWord capSum decSum (Sum.inl q) := by
    have hEncSum : ComputableInPolyTime (fun q => cSum.encodeQuery (Sum.inl q))
        encQ (encProd (encFinEnum (Unit ⊕ Unit)) encBits) := by
      have h1 : ComputableInPolyTime (fun _ : NonceCipher.EncQuery PT AAD Nonce =>
          (Sum.inl () : Unit ⊕ Unit)) encQ (encFinEnum (Unit ⊕ Unit)) :=
        ComputableInPolyTime.const (Sum.inl ())
      exact (h1.prod hEncQEnc.snd').of_enc_eq fun q => by
        simp only [cSum, sumElimCodec]
    exact (IsOraclePPTOn.query_take_with hEncSum.fst' hEncSum.snd' hCapEnc).map_with hDecREnc
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encUnit (encFinEnum Unit)) encBits
      fun pair => cEnc.functionOracle (m := FunctionOracleComp (Unit ⊕ Unit))
        (fun q => cSum.queryWord capSum decSum (Sum.inl q)) pair.2 := by
    have hDec : ComputableInPolyTime (fun p : Unit × (Unit × List Bool) => cEnc.decodeQuery p.2)
        (encStatelessHandlerCall encUnit (encFinEnum Unit)) (encSilentOption encQ) :=
      hDecEnc.comp (ComputableInPolyTime.snd _ _)
    have hNone : IsOraclePPTOn (Operation := Unit ⊕ Unit)
        (encStatelessHandlerCall encUnit (encFinEnum Unit)) encBits fun _ => pure [] := by
      realize_ppt
    have hSome : IsOraclePPTOn
        (encProd (encStatelessHandlerCall encUnit (encFinEnum Unit)) encQ) encBits
        fun r => cEnc.encodeReply r.2 <$> cSum.queryWord capSum decSum (Sum.inl r.2) :=
      (hQEnc.preprocess (ComputableInPolyTime.snd _ _)).map_with
        (hEncREnc.comp (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))
    refine (IsOraclePPTOn.optionElim hDec
      (onSome := fun _ q => cEnc.encodeReply q <$> cSum.queryWord capSum decSum (Sum.inl q))
      hNone hSome).of_eq fun ⟨_, req⟩ => ?_
    unfold OracleCodec.functionOracle
    cases cEnc.decodeQuery req <;> rfl
  refine (hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun _ req => cEnc.functionOracle (m := FunctionOracleComp (Unit ⊕ Unit))
      (fun q => cSum.queryWord capSum decSum (Sum.inl q)) req)
    (.const ()) hHandler).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [indDollarToAE, indDollarToAEHandler, OracleCodec.toWord, OracleCodec.adapt,
    ProbOracleComp.simulate_simulate, simulate_stateless_functionOracle,
    ProbOracleComp.simulate_query, cSum, capSum, decSum]
  congr 1
  funext req
  unfold OracleCodec.functionOracle
  cases cEnc.decodeQuery req with
  | none => rfl
  | some q =>
    exact ((ProbOracleComp.simulate_map (cSum.queryWord capSum decSum)
      (cEnc.encodeReply q) (ProbOracleComp.query (Sum.inl q))).trans
      (congrArg (cEnc.encodeReply q <$> ·)
        (ProbOracleComp.simulate_query (cSum.queryWord capSum decSum) (Sum.inl q)))).symm

private theorem isPPTOn_sframeMuRealRunWith [DecidableEq CTR]
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (AWord : Caller → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encCaller encBool AWord) :
    IsPPTOn
      (encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))) encBool
      fun p => sframeMuRealRunWith S p.2.1 p.2.2 (cIn.adapt (AWord p.1)) := by
  let encAll := encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encQ := encMuEncQuery u encCTR encAAD encPT
  let encSt := encMuCpaState u encCTR
  let encDom := encProd encAll (encProd encQ encSt)
  let typed (p : Caller × (Fin u → AEADKey) × (Fin u → Salt)) (q : MuEncQuery u CTR AAD PT) :
      StateT (MuCpaState u CTR) ProbComp (Option CT) :=
    sframeMuRealOracle S p.2.1 p.2.2 q
  have hTyped : IsPPTOn encDom (encProd (encSilentOption encCT) encSt)
      fun x => typed x.1 x.2.1 x.2.2 := by
    have hUser : ComputableInPolyTime
        (fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => x.2.1.user)
        encDom (encFinEnum (Fin u)) := by realize_ppt [encDom, encQ]
    have hCtr : ComputableInPolyTime
        (fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => x.2.1.ctr)
        encDom encCTR := by realize_ppt [encDom, encQ]
    have hAad : ComputableInPolyTime
        (fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => x.2.1.aad)
        encDom encAAD := by realize_ppt [encDom, encQ]
    have hPt : ComputableInPolyTime
        (fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => x.2.1.pt)
        encDom encPT := by realize_ppt [encDom, encQ]
    have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
      (indexEncoding := encFinEnum (Fin u)) (enc := encAEADKey)
      (values := fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => x.1.2.1)
      (by realize_ppt [encDom, encAll]) hUser
    have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
      (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
      (values := fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
        (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => x.1.2.2)
      (by realize_ppt [encDom, encAll]) hUser
    have hNonce := hDeriveNonce.comp (hS.prod hCtr)
    have hEnc := hEncrypt.comp (hK.prod (hPt.prod (hAad.prod hNonce)))
    have hValid := hValidMsg.comp hPt
    dsimp only [typed, sframeMuRealOracle]
    realize_ppt [encDom, encQ, encSt]
  let g (_ : Caller × (Fin u → AEADKey) × (Fin u → Salt)) (q : MuEncQuery u CTR AAD PT) : ℕ :=
    2 * (encProd (encFinEnum (Fin u)) encCTR (q.user, q.ctr)).length + 1
  have hG : PolyBounded
      (fun p : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
        (encProd encAll encQ p).length) fun p => g p.1 p.2 := by
    have hPair : ComputableInPolyTime
        (fun p : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
          (p.2.user, p.2.ctr))
        (encProd encAll encQ) (encProd (encFinEnum (Fin u)) encCTR) := by realize_ppt [encQ]
    have hLen := hPair.polyBounded_length
    dsimp only [g]
    growth_poly
  have hRun := isPPTOn_run_codec_of_bounded_growth cIn defaultQ hDecIn hEncRIn
    hA (ComputableInPolyTime.fst encCaller _) hTyped (.const ⟨true, []⟩) hG
    fun p q st res hres => by
      dsimp only [typed, sframeMuRealOracle] at hres
      split_ifs at hres <;>
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres <;>
        subst hres
      · dsimp only [g]
        enc_len [encSt, encMuCpaState_apply]
      · enc_len [encSt, encMuCpaState_apply]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt [encSt])).congr fun p => ?_
  simp only [sframeMuRealRunWith, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    ProbOracleComp.runState, OracleCodec.interpret_adapt]
  rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeMuCpaToExtract`**: adapting an
`IsOraclePPTOn` `mu-IND$-CPA` adversary through `sframeMuCpaToExtract` yields an `IsOraclePPTOn`
`Extract` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_sframeMuCpaToExtract [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToExtract S sampleBaseKey samplePRK j (cIn.adapt AWord)) := by
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := Unit) S hDeriveNonce hEncrypt hValidMsg
    cIn defaultQ hDecIn hEncRIn (fun _ => AWord) hA
  have hPRK : ComputableInPolyTime
      (fun p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK => fun i : Fin u =>
        if i.val < j.val then p.1.2 i else if i = j then p.2
        else S.extract (p.1.1 i) S.extractLabel)
      (encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK)
      (encFinFn u encPRK) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encPRK i).comp (by realize_ppt)
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        realize_ppt
      · simp only [hlt, heq, ↓reduceIte]
        exact hExtract.comp (((ComputableInPolyTime.finFn_apply encBaseKey i).comp
          (by realize_ppt)).prod (.const S.extractLabel))
  have hK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i)))
      (encFinFn u encPRK) (encFinFn u encAEADKey) :=
    ComputableInPolyTime.finFn fun i =>
      hToAeadKey.comp (hExpand.comp
        ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.keyLabel i))))
  have hSa : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i => S.toSalt (S.expand (prks i) (S.saltLabel i)))
      (encFinFn u encPRK) (encFinFn u encSalt) :=
    ComputableInPolyTime.finFn fun i =>
      hToSalt.comp (hExpand.comp
        ((ComputableInPolyTime.finFn_apply encPRK i).prod (.const (S.saltLabel i))))
  let encDom := encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK
  let mkKeys (p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK) :
      Unit × (Fin u → AEADKey) × (Fin u → Salt) :=
    let effPRKs : Fin u → PRK := fun i =>
      if i.val < j.val then p.1.2 i else if i = j then p.2 else S.extract (p.1.1 i) S.extractLabel
    ((), (fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i))),
         (fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))))
  have hPrep : ComputableInPolyTime mkKeys encDom
      (encProd encUnit (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))) :=
    (ComputableInPolyTime.const (encIn := encDom) ()).prod ((hK.prod hSa).comp hPRK)
  have hPair := isPPTOn_replicateFin2 (u := u) hSampleBase hSamplePRK
  have hQ : IsOraclePPTOn (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK
      fun _ => cOut.queryWord replyCap decodeReply S.extractLabel :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const S.extractLabel))
      (hCapOut.comp (.const S.extractLabel))
      (hDecOut.comp ((ComputableInPolyTime.const S.extractLabel).prod
        (ComputableInPolyTime.snd _ _)))
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with
    (second := fun pair prkJ =>
      let keys := mkKeys (pair, prkJ)
      ProbOracleComp.sample (sframeMuRealRunWith S keys.2.1 keys.2.2 (cIn.adapt AWord)))
    hRunO)).of_eq fun _ => ?_
  simp only [sframeMuCpaToExtract, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeMuCpaToExpand`**: adapting an
`IsOraclePPTOn` `mu-IND$-CPA` adversary through `sframeMuCpaToExpand` yields an `IsOraclePPTOn`
`Expand` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_sframeMuCpaToExpand [DecidableEq CTR]
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {samplePRK : ProbComp PRK} {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j (cIn.adapt AWord)) := by
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := Unit) S hDeriveNonce hEncrypt hValidMsg
    cIn defaultQ hDecIn hEncRIn (fun _ => AWord) hA
  have hK : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → AEADKey) × (Fin u → Salt)) × KeyOut) × KeyOut =>
        fun i : Fin u =>
          if i.val < j.val then p.1.1.2.1 i
          else if i = j then S.toAeadKey p.1.2
          else S.toAeadKey (S.expand (p.1.1.1 i) (S.keyLabel i)))
      (encProd (encProd encTuple encKeyOut) encKeyOut) (encFinFn u encAEADKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encAEADKey i).comp (by realize_ppt [encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToAeadKey.comp (by realize_ppt)
      · simp only [hlt, heq, ↓reduceIte]
        exact hToAeadKey.comp (hExpand.comp
          (((ComputableInPolyTime.finFn_apply encPRK i).comp
            (by realize_ppt [encTuple])).prod (.const (S.keyLabel i))))
  have hSa : ComputableInPolyTime
      (fun p : (((Fin u → PRK) × (Fin u → AEADKey) × (Fin u → Salt)) × KeyOut) × KeyOut =>
        fun i : Fin u =>
          if i.val < j.val then p.1.1.2.2 i
          else if i = j then S.toSalt p.2
          else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i)))
      (encProd (encProd encTuple encKeyOut) encKeyOut) (encFinFn u encSalt) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encSalt i).comp (by realize_ppt [encTuple])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToSalt.comp (by realize_ppt)
      · simp only [hlt, heq, ↓reduceIte]
        exact hToSalt.comp (hExpand.comp
          (((ComputableInPolyTime.finFn_apply encPRK i).comp
            (by realize_ppt [encTuple])).prod (.const (S.saltLabel i))))
  let encDom := encProd (encProd encTuple encKeyOut) encKeyOut
  let mkKeys (p : (((Fin u → PRK) × (Fin u → AEADKey) × (Fin u → Salt)) × KeyOut) × KeyOut) :
      Unit × (Fin u → AEADKey) × (Fin u → Salt) :=
    ((),
     (fun i => if i.val < j.val then p.1.1.2.1 i else if i = j then S.toAeadKey p.1.2
        else S.toAeadKey (S.expand (p.1.1.1 i) (S.keyLabel i))),
     (fun i => if i.val < j.val then p.1.1.2.2 i else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i))))
  have hPrep : ComputableInPolyTime mkKeys encDom
      (encProd encUnit (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))) :=
    (ComputableInPolyTime.const (encIn := encDom) ()).prod (hK.prod hSa)
  have hSampleTuple := isPPTOn_replicateFin3 (u := u) hSamplePRK hSampleKey hSampleSalt
  have hQK : IsOraclePPTOn encTuple encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.keyLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.keyLabel j)))
      (hCapOut.comp (.const (S.keyLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.keyLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  have hQS : IsOraclePPTOn (encProd encTuple encKeyOut) encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.saltLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.saltLabel j)))
      (hCapOut.comp (.const (S.saltLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.saltLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  have hStep2 := hQS.bind_with (second := fun p sOut =>
    let keys := mkKeys (p, sOut)
    ProbOracleComp.sample (sframeMuRealRunWith S keys.2.1 keys.2.2 (cIn.adapt AWord))) hRunO
  have hStep1 := hQK.bind_with (second := fun t kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.saltLabel j)
      let keys := mkKeys ((t, kOut), sOut)
      ProbOracleComp.sample (sframeMuRealRunWith S keys.2.1 keys.2.2 (cIn.adapt AWord))) hStep2
  refine (hSampleTuple.isOraclePPTOn.bind hStep1).of_eq fun _ => ?_
  simp only [sframeMuCpaToExpand, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

private theorem isOraclePPTOn_sframeMuCpaBaseHandler [DecidableEq CTR]
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleCt : PT → ProbComp CT} (hSampleCt : IsPPTOn encPT encCT sampleCt) (j : Fin u)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT)) :
    IsOraclePPTOn
      (encProd (encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt)))
        (encProd (encMuEncQuery u encCTR encAAD encPT) (encMuCpaState u encCTR)))
      (encProd (encSilentOption encCT) (encMuCpaState u encCTR))
      fun x => cOut.toWord replyCap decodeReply
        (sframeMuCpaBaseHandler S x.1.2.1 x.1.2.2 sampleCt j x.2.1 x.2.2) := by
  let Dom := (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
    (MuEncQuery u CTR AAD PT × MuCpaState u CTR)
  let encAll := encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encQ := encMuEncQuery u encCTR encAAD encPT
  let encSt := encMuCpaState u encCTR
  let encDom := encProd encAll (encProd encQ encSt)
  have hUser : ComputableInPolyTime (fun x : Dom => x.2.1.user) encDom (encFinEnum (Fin u)) := by
    realize_ppt [encDom, encQ]
  have hCtr : ComputableInPolyTime (fun x : Dom => x.2.1.ctr) encDom encCTR := by
    realize_ppt [encDom, encQ]
  have hAad : ComputableInPolyTime (fun x : Dom => x.2.1.aad) encDom encAAD := by
    realize_ppt [encDom, encQ]
  have hPt : ComputableInPolyTime (fun x : Dom => x.2.1.pt) encDom encPT := by
    realize_ppt [encDom, encQ]
  have hCondOuter : ComputableInPolyTime
      (fun x : Dom =>
        x.2.2.ok && S.validMsg x.2.1.pt && decide ((x.2.1.user, x.2.1.ctr) ∉ x.2.2.seen))
      encDom encBool := by
    have hV := hValidMsg.comp hPt
    realize_ppt [encDom, encQ, encSt]
  have hTestLt : ComputableInPolyTime (fun x : Dom => decide (x.2.1.user.val < j.val))
      encDom encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.finVal hUser) (.const j.val)
  have hTestEq : ComputableInPolyTime (fun x : Dom => decide (x.2.1.user = j)) encDom encBool := by
    realize_ppt [encDom, encQ]
  have hBrLt : IsOraclePPTOn encDom (encProd (encSilentOption encCT) encSt)
      fun x => (fun ct => (some ct, ⟨true, (x.2.1.user, x.2.1.ctr) :: x.2.2.seen⟩)) <$>
        ProbOracleComp.sample (sampleCt x.2.1.pt) :=
    ((hSampleCt.preprocess hPt).isOraclePPTOn (Operation := Unit)).map_with
      (by realize_ppt [encDom, encQ, encSt])
  have hSaltJ : ComputableInPolyTime (fun x : Dom => x.1.2.2 j) encDom encSalt :=
    (ComputableInPolyTime.finFn_apply encSalt j).comp (by realize_ppt [encDom, encAll])
  have hNonceJ : ComputableInPolyTime
      (fun x : Dom => S.deriveNonce (x.1.2.2 j) x.2.1.ctr) encDom encNonce :=
    hDeriveNonce.comp (hSaltJ.prod hCtr)
  have hEncQArg : ComputableInPolyTime
      (fun x : Dom => (⟨x.2.1.pt, x.2.1.aad, S.deriveNonce (x.1.2.2 j) x.2.1.ctr⟩ :
        NonceCipher.EncQuery PT AAD Nonce))
      encDom (NonceCipher.encEncQuery encPT encAAD encNonce) :=
    NonceCipher.encEncQuery_mk_polyTime encPT encAAD encNonce hPt hAad hNonceJ
  have hBrEq : IsOraclePPTOn encDom (encProd (encSilentOption encCT) encSt)
      fun x => (fun ctOpt => (ctOpt, ⟨true, (x.2.1.user, x.2.1.ctr) :: x.2.2.seen⟩)) <$>
        cOut.queryWord replyCap decodeReply
          ⟨x.2.1.pt, x.2.1.aad, S.deriveNonce (x.1.2.2 j) x.2.1.ctr⟩ :=
    ((IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess hEncQArg).map_with
      (by realize_ppt [encDom, encQ, encSt])
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAEADKey) (values := fun x : Dom => x.1.2.1)
    (by realize_ppt [encDom, encAll]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt) (values := fun x : Dom => x.1.2.2)
    (by realize_ppt [encDom, encAll]) hUser
  have hEnc := hEncrypt.comp (hK.prod (hPt.prod (hAad.prod (hDeriveNonce.comp (hS.prod hCtr)))))
  have hBrGt : IsOraclePPTOn (Operation := Unit) encDom (encProd (encSilentOption encCT) encSt)
      fun x => pure (some (S.baseAead.encrypt (x.1.2.1 x.2.1.user) x.2.1.pt x.2.1.aad
        (S.deriveNonce (x.1.2.2 x.2.1.user) x.2.1.ctr)),
        ⟨true, (x.2.1.user, x.2.1.ctr) :: x.2.2.seen⟩) := by
    realize_ppt [encDom, encQ, encSt]
  have hBrBad : IsOraclePPTOn (Operation := Unit) encDom (encProd (encSilentOption encCT) encSt)
      fun x => pure (none, ⟨false, x.2.2.seen⟩) := by realize_ppt [encDom, encSt]
  refine (IsOraclePPTOn.cond hCondOuter
    (IsOraclePPTOn.cond hTestLt hBrLt (IsOraclePPTOn.cond hTestEq hBrEq hBrGt)) hBrBad).of_eq
    fun ⟨p, q, st⟩ => ?_
  dsimp only [sframeMuCpaBaseHandler]
  by_cases hok : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
  · simp only [hok, ↓reduceIte]
    by_cases hlt : q.user.val < j.val
    · simp only [hlt, decide_true, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
        OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]
    · by_cases heq : q.user = j
      · subst heq
        simp only [Nat.lt_irrefl, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          map_eq_bind_pure_comp, Function.comp_def]
      · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte,
          OracleCodec.toWord_pure]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_sframeMuCpaToBaseAead_param [DecidableEq CTR]
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt} {sampleCt : PT → ProbComp CT}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleCt : IsPPTOn encPT encCT sampleCt)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (AWord : Caller → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encCaller encBool AWord) :
    IsOraclePPTOn encCaller encBool fun a =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j (cIn.adapt (AWord a))) := by
  let encAll := encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encQ := encMuEncQuery u encCTR encAAD encPT
  let encSt := encMuCpaState u encCTR
  have hTyped := isOraclePPTOn_sframeMuCpaBaseHandler (Caller := Caller) (encCaller := encCaller)
    S hDeriveNonce hEncrypt hValidMsg hSampleCt j cOut replyCap decodeReply hEncOut hCapOut hDecOut
  let g (_ : Caller × (Fin u → AEADKey) × (Fin u → Salt)) (q : MuEncQuery u CTR AAD PT) : ℕ :=
    2 * (encProd (encFinEnum (Fin u)) encCTR (q.user, q.ctr)).length + 1
  have hG : PolyBounded
      (fun p : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
        (encProd encAll encQ p).length) fun p => g p.1 p.2 := by
    have hPair : ComputableInPolyTime
        (fun p : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
          (p.2.user, p.2.ctr))
        (encProd encAll encQ) (encProd (encFinEnum (Fin u)) encCTR) := by realize_ppt [encQ]
    have hLen := hPair.polyBounded_length
    dsimp only [g]
    growth_poly
  have hRun := isOraclePPTOn_run_codec_open_of_bounded_growth cIn defaultQ hDecIn hEncRIn
    (typed := fun p q st => cOut.toWord replyCap decodeReply
      (sframeMuCpaBaseHandler S p.2.1 p.2.2 sampleCt j q st))
    hA (ComputableInPolyTime.fst encCaller _) hTyped (.const (⟨true, []⟩ : MuCpaState u CTR)) hG
    fun p q st res hres => by
      dsimp only [sframeMuCpaBaseHandler] at hres
      by_cases hok : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
      · simp only [hok, ↓reduceIte] at hres
        by_cases hlt : q.user.val < j.val
        · simp only [hlt, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
            OracleCodec.toWord_pure] at hres
          obtain ⟨_, _, hmem⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
          dsimp only [g]
          enc_len [encSt, encMuCpaState_apply]
        · by_cases heq : q.user = j
          · subst heq
            simp only [Nat.lt_irrefl, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_query,
              OracleCodec.toWord_pure] at hres
            obtain ⟨_, _, hmem⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hmem
            dsimp only [g]
            enc_len [encSt, encMuCpaState_apply]
          · simp only [hlt, heq, ↓reduceIte, OracleCodec.toWord_pure] at hres
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
            dsimp only [g]
            enc_len [encSt, encMuCpaState_apply]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encSt, encMuCpaState_apply]
  have hSetup :=
    ((isPPTOn_replicateFin2 (u := u) hSampleKey hSampleSalt).preprocess
      (input := encCaller) (.const ())).map_with (f := fun a p => (a, p))
      (ComputableInPolyTime.id' (encIn := encAll))
  have hBody := hRun.map (output := encBool) (f := fun p => p.2.ok && p.1) (by realize_ppt)
  refine (hSetup.isOraclePPTOn.bind hBody).of_eq fun a => ?_
  simp only [sframeMuCpaToBaseAead, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_pure, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun aeadKeys => ?_)
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun salts => ?_)
  rw [OracleCodec.toWord, simulate_run_interpret_sumHandler, OracleCodec.interpret_adapt]
  rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeMuCpaToBaseAead`**: adapting an
`IsOraclePPTOn` `mu-IND$-CPA` adversary through `sframeMuCpaToBaseAead` yields an `IsOraclePPTOn`
single-user base-AEAD `IND$-CPA` adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_sframeMuCpaToBaseAead [DecidableEq CTR]
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt} {sampleCt : PT → ProbComp CT}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleCt : IsPPTOn encPT encCT sampleCt)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j (cIn.adapt AWord)) :=
  isOraclePPTOn_sframeMuCpaToBaseAead_param (Caller := Unit) S hDeriveNonce hEncrypt hValidMsg
    hSampleKey hSampleSalt hSampleCt j cIn defaultQ hDecIn hEncRIn cOut replyCap decodeReply
    hEncOut hCapOut hDecOut (fun _ => AWord) hA

end ConfidentialityPolyTime

/-! ## 6. Strict Oracle-PPT Witnesses for Epoch-Ratchet Forward-Secrecy Reductions -/

section ForwardSecrecyPolyTime

variable {E : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

private theorem computableInPolyTime_ratchetStep
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey) :
    ComputableInPolyTime (ratchetStep S) encBaseKey encBaseKey :=
  hToNext.comp (hExpand.comp
    ((hExtract.comp ((ComputableInPolyTime.id').prod (.const S.aead.extractLabel))).prod
      (.const S.ratchetLabel)))

private theorem computableInPolyTime_epochAeadKey
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (i : Fin E) :
    ComputableInPolyTime (epochAeadKey S i) encBaseKey encAEADKey :=
  hToAeadKey.comp (hExpand.comp
    ((hExtract.comp ((ComputableInPolyTime.id').prod (.const S.aead.extractLabel))).prod
      (.const (S.aead.keyLabel i))))

private theorem computableInPolyTime_epochSalt
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (i : Fin E) :
    ComputableInPolyTime (epochSalt S i) encBaseKey encSalt :=
  hToSalt.comp (hExpand.comp
    ((hExtract.comp ((ComputableInPolyTime.id').prod (.const S.aead.extractLabel))).prod
      (.const (S.aead.saltLabel i))))

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeRatchetToExtract`**: adapting an
`IsOraclePPTOn` forward-secrecy adversary (receiving the compromised post-ratchet base key) through
`sframeRatchetToExtract` yields an `IsOraclePPTOn` `Extract` PRF adversary. -/
theorem isOraclePPTOn_sframeRatchetToExtract [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.aead.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.aead.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.aead.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin E)
    (cIn : OracleCodec Unit (MuEncQuery E CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery E CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery E encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply E encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : BaseKey → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encBaseKey encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeRatchetToExtract S sampleAeadKey sampleSalt j (fun bk => cIn.adapt (AWord bk))) := by
  have hStep := computableInPolyTime_ratchetStep S hExtract hExpand hToNext
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := BaseKey) S.aead hDeriveNonce hEncrypt
    hValidMsg cIn defaultQ hDecIn hEncRIn AWord hA
  let encDom := encProd (encProd (encFinFn E encAEADKey) (encFinFn E encSalt)) encPRK
  have hNext : ComputableInPolyTime
      (fun p : ((Fin E → AEADKey) × (Fin E → Salt)) × PRK =>
        S.toNextBaseKey (S.aead.expand p.2 S.ratchetLabel)) encDom encBaseKey :=
    hToNext.comp (hExpand.comp ((ComputableInPolyTime.snd _ _).prod (.const S.ratchetLabel)))
  have hFinBase := (computableInPolyTime_iterate hStep (E - (j.val + 1))).comp hNext
  have hK : ComputableInPolyTime
      (fun p : ((Fin E → AEADKey) × (Fin E → Salt)) × PRK => fun i : Fin E =>
        if i.val < j.val then p.1.1 i
        else if i = j then S.aead.toAeadKey (S.aead.expand p.2 (S.aead.keyLabel j))
        else epochAeadKey S i
          (ratchetFrom S (j.val + 1) (S.toNextBaseKey (S.aead.expand p.2 S.ratchetLabel)) i.val))
      encDom (encFinFn E encAEADKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encAEADKey i).comp (by realize_ppt [encDom])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToAeadKey.comp (hExpand.comp
          ((ComputableInPolyTime.snd _ _).prod (.const (S.aead.keyLabel i))))
      · simp only [hlt, heq, ↓reduceIte]
        exact (computableInPolyTime_epochAeadKey S hExtract hExpand hToAeadKey i).comp
          ((computableInPolyTime_iterate hStep (i.val - (j.val + 1))).comp hNext)
  have hSa : ComputableInPolyTime
      (fun p : ((Fin E → AEADKey) × (Fin E → Salt)) × PRK => fun i : Fin E =>
        if i.val < j.val then p.1.2 i
        else if i = j then S.aead.toSalt (S.aead.expand p.2 (S.aead.saltLabel j))
        else epochSalt S i
          (ratchetFrom S (j.val + 1) (S.toNextBaseKey (S.aead.expand p.2 S.ratchetLabel)) i.val))
      encDom (encFinFn E encSalt) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encSalt i).comp (by realize_ppt [encDom])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToSalt.comp (hExpand.comp
          ((ComputableInPolyTime.snd _ _).prod (.const (S.aead.saltLabel i))))
      · simp only [hlt, heq, ↓reduceIte]
        exact (computableInPolyTime_epochSalt S hExtract hExpand hToSalt i).comp
          ((computableInPolyTime_iterate hStep (i.val - (j.val + 1))).comp hNext)
  have hPair := isPPTOn_replicateFin2 (u := E) hSampleKey hSampleSalt
  have hQ : IsOraclePPTOn (encProd (encFinFn E encAEADKey) (encFinFn E encSalt)) encPRK
      fun _ => cOut.queryWord replyCap decodeReply S.aead.extractLabel :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const S.aead.extractLabel))
      (hCapOut.comp (.const S.aead.extractLabel))
      (hDecOut.comp ((ComputableInPolyTime.const S.aead.extractLabel).prod
        (ComputableInPolyTime.snd _ _)))
  let mkState (p : ((Fin E → AEADKey) × (Fin E → Salt)) × PRK) :
      BaseKey × (Fin E → AEADKey) × (Fin E → Salt) :=
    let nextBase := S.toNextBaseKey (S.aead.expand p.2 S.ratchetLabel)
    (ratchetFrom S (j.val + 1) nextBase E,
     (fun i => if i.val < j.val then p.1.1 i
        else if i = j then S.aead.toAeadKey (S.aead.expand p.2 (S.aead.keyLabel j))
        else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)),
     (fun i => if i.val < j.val then p.1.2 i
        else if i = j then S.aead.toSalt (S.aead.expand p.2 (S.aead.saltLabel j))
        else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)))
  have hPrep : ComputableInPolyTime mkState encDom
      (encProd encBaseKey (encProd (encFinFn E encAEADKey) (encFinFn E encSalt))) :=
    hFinBase.prod (hK.prod hSa)
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with
    (second := fun pair prkJ =>
      let st := mkState (pair, prkJ)
      ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hRunO)).of_eq fun _ => ?_
  simp only [sframeRatchetToExtract, mkState, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeRatchetToExpand`**: adapting an
`IsOraclePPTOn` forward-secrecy adversary through `sframeRatchetToExpand` yields an `IsOraclePPTOn`
`Expand` PRF adversary making `3` queries (`keyLabel j`, `saltLabel j`, `ratchetLabel`). -/
theorem isOraclePPTOn_sframeRatchetToExpand [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.aead.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.aead.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.aead.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin E)
    (cIn : OracleCodec Unit (MuEncQuery E CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery E CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery E encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply E encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : BaseKey → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encBaseKey encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeRatchetToExpand S sampleAeadKey sampleSalt j (fun bk => cIn.adapt (AWord bk))) := by
  have hStep := computableInPolyTime_ratchetStep S hExtract hExpand hToNext
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := BaseKey) S.aead hDeriveNonce hEncrypt
    hValidMsg cIn defaultQ hDecIn hEncRIn AWord hA
  let encPair := encProd (encFinFn E encAEADKey) (encFinFn E encSalt)
  let encDom := encProd (encProd (encProd encPair encKeyOut) encKeyOut) encKeyOut
  have hNext : ComputableInPolyTime
      (fun p : ((((Fin E → AEADKey) × (Fin E → Salt)) × KeyOut) × KeyOut) × KeyOut =>
        S.toNextBaseKey p.2) encDom encBaseKey :=
    hToNext.comp (ComputableInPolyTime.snd _ _)
  have hFinBase := (computableInPolyTime_iterate hStep (E - (j.val + 1))).comp hNext
  have hK : ComputableInPolyTime
      (fun p : ((((Fin E → AEADKey) × (Fin E → Salt)) × KeyOut) × KeyOut) × KeyOut =>
        fun i : Fin E =>
          if i.val < j.val then p.1.1.1.1 i
          else if i = j then S.aead.toAeadKey p.1.1.2
          else epochAeadKey S i (ratchetFrom S (j.val + 1) (S.toNextBaseKey p.2) i.val))
      encDom (encFinFn E encAEADKey) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encAEADKey i).comp (by realize_ppt [encDom, encPair])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToAeadKey.comp (by realize_ppt [encDom])
      · simp only [hlt, heq, ↓reduceIte]
        exact (computableInPolyTime_epochAeadKey S hExtract hExpand hToAeadKey i).comp
          ((computableInPolyTime_iterate hStep (i.val - (j.val + 1))).comp hNext)
  have hSa : ComputableInPolyTime
      (fun p : ((((Fin E → AEADKey) × (Fin E → Salt)) × KeyOut) × KeyOut) × KeyOut =>
        fun i : Fin E =>
          if i.val < j.val then p.1.1.1.2 i
          else if i = j then S.aead.toSalt p.1.2
          else epochSalt S i (ratchetFrom S (j.val + 1) (S.toNextBaseKey p.2) i.val))
      encDom (encFinFn E encSalt) := by
    refine ComputableInPolyTime.finFn fun i => ?_
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      exact (ComputableInPolyTime.finFn_apply encSalt i).comp (by realize_ppt [encDom, encPair])
    · by_cases heq : i = j
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hToSalt.comp (by realize_ppt [encDom])
      · simp only [hlt, heq, ↓reduceIte]
        exact (computableInPolyTime_epochSalt S hExtract hExpand hToSalt i).comp
          ((computableInPolyTime_iterate hStep (i.val - (j.val + 1))).comp hNext)
  have hSamplePair := isPPTOn_replicateFin2 (u := E) hSampleKey hSampleSalt
  have hQK : IsOraclePPTOn encPair encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.aead.keyLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.aead.keyLabel j)))
      (hCapOut.comp (.const (S.aead.keyLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.aead.keyLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  have hQS : IsOraclePPTOn (encProd encPair encKeyOut) encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply (S.aead.saltLabel j) :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const (S.aead.saltLabel j)))
      (hCapOut.comp (.const (S.aead.saltLabel j)))
      (hDecOut.comp ((ComputableInPolyTime.const (S.aead.saltLabel j)).prod
        (ComputableInPolyTime.snd _ _)))
  have hQR : IsOraclePPTOn (encProd (encProd encPair encKeyOut) encKeyOut) encKeyOut fun _ =>
      cOut.queryWord replyCap decodeReply S.ratchetLabel :=
    IsOraclePPTOn.queryWord cOut (hEncOut.comp (.const S.ratchetLabel))
      (hCapOut.comp (.const S.ratchetLabel))
      (hDecOut.comp ((ComputableInPolyTime.const S.ratchetLabel).prod
        (ComputableInPolyTime.snd _ _)))
  let mkState (p : ((((Fin E → AEADKey) × (Fin E → Salt)) × KeyOut) × KeyOut) × KeyOut) :
      BaseKey × (Fin E → AEADKey) × (Fin E → Salt) :=
    let nextBase := S.toNextBaseKey p.2
    (ratchetFrom S (j.val + 1) nextBase E,
     (fun i => if i.val < j.val then p.1.1.1.1 i else if i = j then S.aead.toAeadKey p.1.1.2
        else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)),
     (fun i => if i.val < j.val then p.1.1.1.2 i else if i = j then S.aead.toSalt p.1.2
        else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)))
  have hPrep : ComputableInPolyTime mkState encDom
      (encProd encBaseKey (encProd (encFinFn E encAEADKey) (encFinFn E encSalt))) :=
    hFinBase.prod (hK.prod hSa)
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  have hS3 := hQR.bind_with (second := fun p rOut =>
    let st := mkState (p, rOut)
    ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hRunO
  have hS2 := hQS.bind_with (second := fun p sOut => do
      let rOut ← cOut.queryWord replyCap decodeReply S.ratchetLabel
      let st := mkState ((p, sOut), rOut)
      ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hS3
  have hS1 := hQK.bind_with (second := fun pair kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.aead.saltLabel j)
      let rOut ← cOut.queryWord replyCap decodeReply S.ratchetLabel
      let st := mkState (((pair, kOut), sOut), rOut)
      ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hS2
  refine (hSamplePair.isOraclePPTOn.bind hS1).of_eq fun _ => ?_
  simp only [sframeRatchetToExpand, mkState, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeRatchetToBaseAead`**: adapting an
`IsOraclePPTOn` forward-secrecy adversary through `sframeRatchetToBaseAead` yields an
`IsOraclePPTOn` single-user base-AEAD `IND$-CPA` adversary. -/
theorem isOraclePPTOn_sframeRatchetToBaseAead [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.aead.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.aead.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.aead.validMsg encPT encBool)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt} {sampleCt : PT → ProbComp CT}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleCt : IsPPTOn encPT encCT sampleCt)
    (j : Fin E)
    (cIn : OracleCodec Unit (MuEncQuery E CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery E CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery E encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply E encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (AWord : BaseKey → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encBaseKey encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j
          (fun bk => cIn.adapt (AWord bk))) := by
  have hBase := isOraclePPTOn_sframeMuCpaToBaseAead_param (Caller := BaseKey) S.aead
    hDeriveNonce hEncrypt hValidMsg hSampleKey hSampleSalt hSampleCt j cIn defaultQ hDecIn hEncRIn
    cOut replyCap decodeReply hEncOut hCapOut hDecOut AWord hA
  refine (hSampleBase.isOraclePPTOn.bind hBase).of_eq fun _ => ?_
  simp only [sframeRatchetToBaseAead, OracleCodec.toWord_bind, OracleCodec.toWord_sample]

end ForwardSecrecyPolyTime

end Cslib.Crypto.Protocols.SFrame
