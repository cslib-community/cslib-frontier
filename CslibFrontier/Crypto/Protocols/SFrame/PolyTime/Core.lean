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
public import CslibFrontier.Crypto.Protocols.SFrame.Confidentiality
public import CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Core Polytime Primitives, Codecs, and Encodings for RFC 9605 SFrame

This module provides shared strict probabilistic polynomial-time (`IsPPTOn` / `IsOraclePPTOn`)
infrastructure used by the SFrame forgery and confidentiality reduction certificates:

* Fair-coin uniform bit-vector sampling (`sampleBitVec`, `eval_sampleBitVec`,
  `isPPTOn_sampleBitVec`).
* Canonical fixed-width bit-vector word codecs (`bitVecOracleCodec`) and two-channel `Sum.elim`
  codec combinators (`sumElimCodec`, `sumElimDecodeReply`, `sumElimStateHandler`).
* Framed `enc_structure` encodings for SFrame queries and challenger states (`encMuEncQuery`,
  `encMuVerQuery`, `encMuTruncTagState`, `encMuCpaState`) and named compound input/reply
  abbreviations (`encEtMEncInput`, `encEtMAuthInput`, `encMuEncReply`, `encAeadEncInput`,
  `encMuCpaReply`, `encStatefulQuery`).
* Shared vector-replication, stateful simulation, and bounded-growth two-channel codec lemmas.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.sampleBitVec`: fair-coin uniform `BitVec w` sampler.
* `Cslib.Crypto.Protocols.SFrame.bitVecOracleCodec`: single-channel `OracleCodec` over `encBitVec`.
* `Cslib.Crypto.Protocols.SFrame.sumElimCodec`: combine two single-channel codecs over a
  `Sum.elim` oracle specification.
* `Cslib.Crypto.Protocols.SFrame.sumElimDecodeReply`: combine two reply decoders over `Sum.elim`.
* `Cslib.Crypto.Protocols.SFrame.sumElimStateHandler`: combine two stateful handlers over
  `Sum.elim`.
* `Cslib.Crypto.Protocols.SFrame.encMuEncQuery`, `Cslib.Crypto.Protocols.SFrame.encMuVerQuery`,
  `Cslib.Crypto.Protocols.SFrame.encMuTruncTagState`,
  `Cslib.Crypto.Protocols.SFrame.encMuCpaState`: framed encodings for SFrame queries and states.

## Main results

* `Cslib.Crypto.Protocols.SFrame.eval_sampleBitVec`,
  `Cslib.Crypto.Protocols.SFrame.isPPTOn_sampleBitVec`: exact uniformity and strict PPT
  realization of `sampleBitVec`.
* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth`,
  `Cslib.Crypto.Protocols.SFrame.isPPTOn_run_sumElimCodec_of_bounded_growth`: bounded-growth
  simulation theorems for two-channel `sumElimCodec` adversaries.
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

/-- Framed tuple encoding of a stateful oracle call `(caller, query, state)`. -/
abbrev encStatefulQuery {Caller Q State : Type} (encCaller : Caller ↪ List Bool)
    (encQ : Q ↪ List Bool) (encState : State ↪ List Bool) :
    Caller × Q × State ↪ List Bool :=
  encProd encCaller (encProd encQ encState)

end Encodings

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

/-! ## 3. Shared Replication, Simulation, and Two-Channel Codec Lemmas -/

section Helpers

/-- Sampling two independent `Fin u`-indexed key vectors via `OracleComp.replicateFin` is
strict PPT. -/
theorem isPPTOn_replicateFin2 {u : ℕ} {A B : Type}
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


/-- Sampling three independent `Fin u`-indexed key vectors via `OracleComp.replicateFin` is
strict PPT. -/
theorem isPPTOn_replicateFin3 {u : ℕ} {A B C : Type}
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


/-- Run a `ProbOracleComp` against an open stateful oracle handler, forwarding private coin flips
via `ProbOracleComp.sample`. -/
abbrev runStateOpen {Q₁ Q₂ State α : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (program : ProbOracleComp spec₁ α)
    (handler : (q : Q₁) → StateT State (ProbOracleComp spec₂) (spec₁ q)) :
    StateT State (ProbOracleComp spec₂) α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      handler)
    program

/-- Commutes `ProbOracleComp.simulate` through stateful `runStateOpen`. -/
theorem simulate_run_interpret_sumHandler {Q₁ Q₂ Q₃ State α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (handler : (q : Q₁) → StateT State (ProbOracleComp spec₂) (spec₁ q))
    (program : ProbOracleComp spec₁ α) (s : State) :
    ProbOracleComp.simulate sim ((runStateOpen program handler).run s) =
      (runStateOpen program (fun q st => ProbOracleComp.simulate sim (handler q st))).run s := by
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


/-- Transfers a decoded-query polynomial state-growth bound to word-level oracle queries. -/
theorem polyBounded_wordGrowth_of_decode {Caller Op Q : Type}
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


/-- Combine two stateful oracle handlers along a disjoint sum of query types. -/
@[expose] def sumElimStateHandler {Q₁ R₁ Q₂ R₂ State : Type} {m : Type → Type}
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
    (htyped₁ : IsOraclePPTOn (encStatefulQuery encCaller encQ₁ encState) (encProd encR₁ encState)
      fun ((caller, q, st) : Caller × Q₁ × State) => typed₁ caller q st)
    (htyped₂ : IsOraclePPTOn (encStatefulQuery encCaller encQ₂ encState) (encProd encR₂ encState)
      fun ((caller, q, st) : Caller × Q₂ × State) => typed₂ caller q st) :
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

/-- Running a two-channel `sumElimCodec`-encoded oracle program against bounded-growth stateful
`IsOraclePPTOn` handlers preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth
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
    (htyped₁ : IsOraclePPTOn (encStatefulQuery encCaller encQ₁ encState) (encProd encR₁ encState)
      fun ((caller, q, st) : Caller × Q₁ × State) => typed₁ caller q st)
    (htyped₂ : IsOraclePPTOn (encStatefulQuery encCaller encQ₂ encState) (encProd encR₂ encState)
      fun ((caller, q, st) : Caller × Q₂ × State) => typed₂ caller q st)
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
      (runStateOpen (program (prepare a))
        ((sumElimCodec c₁ c₂).functionOracle
          (sumElimStateHandler (typed₁ a) (typed₂ a)))).run (initial a)) := by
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

/-- Running a two-channel `sumElimCodec`-encoded oracle program against bounded-growth stateful
`IsPPTOn` handlers yields an `IsPPTOn` closed sampler. -/
theorem isPPTOn_run_sumElimCodec_of_bounded_growth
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
    (htyped₁ : IsPPTOn (encStatefulQuery encCaller encQ₁ encState) (encProd encR₁ encState)
      fun ((caller, q, st) : Caller × Q₁ × State) => typed₁ caller q st)
    (htyped₂ : IsPPTOn (encStatefulQuery encCaller encQ₂ encState) (encProd encR₂ encState)
      fun ((caller, q, st) : Caller × Q₂ × State) => typed₂ caller q st)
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
      ((program (prepare a)).runState
        ((sumElimCodec c₁ c₂).functionOracle
          (sumElimStateHandler (typed₁ a) (typed₂ a)))).run (initial a)) := by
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
  dsimp only [runStateOpen, ProbOracleComp.runState]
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

end Cslib.Crypto.Protocols.SFrame
