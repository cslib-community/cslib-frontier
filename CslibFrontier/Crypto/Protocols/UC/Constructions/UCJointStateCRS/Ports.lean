/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Defs
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Certified word ports for the joint-state CRS commitment (`UCJointStateCRS`)

This module defines total polynomial-time binary `WordPort` presentations for the party, network,
and backdoor interfaces of `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSProtocol` and of the
multi-session ideal commitment functionality `fcom.multiSession (Fin m)` (#8377, #5293).

All session-level encodings (`ValComInput`, `ValComOutput`, `CommitmentBackdoor`,
`CRSCommitNetQ`, `CRSCommitNetR`, `CRSTriple`) reuse `fcomIOPort`, `fcomBackPort`, and
`CRSCommitment.Ports` verbatim. Session indices `j : Fin m` are prefixed in unary by
`WordPort.party (n := m)` and decoded modulo `m`, requiring `[NeZero m]`.

## Model boundary

This is a presentation layer for this library's fixed-`m` (`m ≥ 1`), static-corruption,
pull-based, uniform strict-PPT word model; no equivalence with ITM UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFcomIOPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFcomPartyPort`: party interface of
  `jucCRSProtocol` and `fcom.multiSession (Fin m)`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSNetPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucCRSRealNetPort`: session-tagged commitment channel
  and full routed real network port of `jucCRSProtocol`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFcomBackPort`,
  `Cslib.Crypto.Protocols.UC.JointStateCRS.jucFcomIdealNetPort`: session-tagged backdoor and full
  routed ideal network port of `fcom.multiSession (Fin m)`.

## Main results

* `Cslib.Crypto.Protocols.UC.JointStateCRS.length_jucCRSRealNetPort_reply_le`: reply length
  bound for `jucCRSRealNetPort`.
* `Cslib.Crypto.Protocols.UC.JointStateCRS.length_deliverCommit_le_of_decode_jucCRSRealNetPort`:
  encoded delivered commitments never exceed the raw request word length.
-/

public section

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-! ### Certified binary word ports -/

/-- Certified per-party word port of `jucCRSProtocol` and `fcom.multiSession (Fin m)`: a
session-tagged `CommitmentInput` with the session index written in unary by `WordPort.party`, and
a `CommitmentOutput` reply reusing `fcomIOPort`. -/
@[expose] def jucFcomIOPort (m : ℕ) [NeZero m] :
    WordPort (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput :=
  WordPort.ofDecoder
    ((WordPort.party (n := m) fcomIOPort).queryDecoder.mapEquiv
      (port_equiv% (SubSessionInput (Fin m) CommitmentInput ≃ Fin m × CommitmentInput)
        | ⟨j, x⟩ <=> (j, x)))
    fcomIOPort.replyDecoder

/-- Certified party word port for committer `0` and receiver `1` across `m ≥ 1` sessions. -/
abbrev jucFcomPartyPort (m : ℕ) [NeZero m] :
    WordPort (Fin 2 × SubSessionInput (Fin m) CommitmentInput) (Option CommitmentOutput) :=
  WordPort.party (jucFcomIOPort m)

/-- Certified word port for the session-tagged `0 → 1` commitment channel `JucCRSNetQ m`. -/
@[expose] def jucCRSNetPort (m : ℕ) [NeZero m] : WordPort (JucCRSNetQ m) CRSCommitNetR :=
  WordPort.ofDecoder
    ((WordPort.party (n := m) crsCommitRawNetPort).queryDecoder.mapEquiv
      (port_equiv% (JucCRSNetQ m ≃ Fin m × CRSCommitNetQ)
        | ⟨j, q⟩ <=> (j, q)))
    crsCommitRawNetPort.replyDecoder

/-- Certified routed real network word port of `jucCRSProtocol F d m` behind static-corruption
routing: `false :: _` routes party inputs (`jucFcomPartyPort m`), `true :: false :: _` routes
the session-tagged commitment channel (`jucCRSNetPort m`), `true :: true :: false :: _` routes
corrupted `fcrs` party queries, and `true :: true :: true :: _` routes the `fcrs` backdoor. -/
abbrev jucCRSRealNetPort (m : ℕ) [NeZero m] : WordPort (JucCRSRoutedQ m) JucCRSRoutedR :=
  WordPort.sum (jucFcomPartyPort m)
    (WordPort.sum (jucCRSNetPort m)
      (WordPort.sum (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder)))

/-- Certified session-tagged backdoor word port of `fcom.multiSession (Fin m)`. -/
@[expose] def jucFcomBackPort (m : ℕ) [NeZero m] :
    WordPort (SubSessionBackdoor (Fin m) CommitmentBackdoor) (Option CommitmentOutput) :=
  WordPort.ofDecoder
    ((WordPort.party (n := m) fcomBackPort).queryDecoder.mapEquiv
      (port_equiv% (SubSessionBackdoor (Fin m) CommitmentBackdoor ≃ Fin m × CommitmentBackdoor)
        | ⟨j, b⟩ <=> (j, b)))
    fcomBackPort.replyDecoder

/-- Certified routed ideal network word port of `(fcom.multiSession (Fin m)).toProtocol`. -/
abbrev jucFcomIdealNetPort (m : ℕ) [NeZero m] : WordPort (JucIdealNetQ m) JucIdealNetR :=
  WordPort.sum (jucFcomPartyPort m) (jucFcomBackPort m)

/-! ### Reply and request length bounds -/

/-- Every encoded reply of `jucFcomPartyPort m` has at most `3` bits. -/
theorem length_jucFcomPartyPort_reply_le {m : ℕ} [NeZero m] (r : Option CommitmentOutput) :
    ((jucFcomPartyPort m).reply r).length ≤ 3 :=
  length_fcomPartyPort_reply_le r

/-- A reply of `jucCRSRealNetPort m` satisfying `CRSCommitReplyFits B L` encodes in at most
`5 * B + L + 8` bits. -/
theorem length_jucCRSRealNetPort_reply_le {m : ℕ} [NeZero m] {B L : ℕ} {r : JucCRSRoutedR}
    (h : CRSCommitReplyFits B L r) :
    ((jucCRSRealNetPort m).reply r).length ≤ 5 * B + L + 8 := by
  have hr : (jucCRSRealNetPort m).reply r = crsCommitRealNetPort.reply r := by
    rcases r with r | r | r | r <;> rfl
  rw [hr]
  exact length_crsCommitRealNetPort_reply_le h

/-- Decoding an arbitrary request word through `jucCRSRealNetPort m` cannot produce a
`deliverCommit c` request whose encoded commitment exceeds the request word length. -/
theorem length_deliverCommit_le_of_decode_jucCRSRealNetPort {m : ℕ} [NeZero m]
    (req : List Bool) (j : Fin m) (c : CRSCommitMsg)
    (h : (jucCRSRealNetPort m).queryDecoder.decode req = .inr (.inl ⟨j, .deliverCommit c⟩)) :
    (encCRSCommitMsg c).length ≤ req.length := by
  rcases req with _ | ⟨_ | _, _ | ⟨_ | _, w₂⟩⟩ <;> try cases h
  have hraw : crsCommitRawNetPort.queryDecoder.decode (dropDelimited w₂) = .deliverCommit c := by
    have hq := congrArg JucCRSNetQ.query (Sum.inl.inj (Sum.inr.inj h))
    simpa only [jucCRSNetPort, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map, Decoder.pair,
      WordPort.party, List.tail_cons, Equiv.coe_fn_symm_mk] using hq
  have hcrs : crsCommitRealNetPort.queryDecoder.decode (true :: false :: dropDelimited w₂) =
      .inr (.inl (.deliverCommit c)) :=
    congrArg
      (fun q => (Sum.inr (Sum.inl q) : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)) hraw
  have hlen_raw := length_deliverCommit_le_of_decode_crsCommitRealNetPort _ c hcrs
  have hlen_w : (dropDelimited w₂).length ≤ w₂.length := by
    have := length_undelimit_add_dropDelimited_le w₂
    omega
  simp only [List.length_cons] at hlen_raw ⊢
  omega

/-! ### Polynomial-time port accessors and constructors -/

/-- Party index extraction from a decoded `jucFcomPartyPort m` query. -/
theorem computableInPolyTime_jucFcomPartyPort_party (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : Fin 2 × SubSessionInput (Fin m) CommitmentInput => p.1)
      (jucFcomPartyPort m).query (encFinite (Fin 2)) :=
  (ComputableInPolyTime.of_finite (id : Fin 2 → Fin 2)
    (encIn := encFinEnum (Fin 2))).comp
    (ComputableInPolyTime.fst (encFinEnum (Fin 2)) (jucFcomIOPort m).query)

/-- Session index extraction (`encFinEnum (Fin m)`) from a `jucFcomPartyPort m` query. -/
private theorem computableInPolyTime_jucFcomPartyPort_ssid (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : Fin 2 × SubSessionInput (Fin m) CommitmentInput => p.2.ssid)
      (jucFcomPartyPort m).query (encFinEnum (Fin m)) :=
  (ComputableInPolyTime.fst (encFinEnum (Fin m)) fcomIOPort.query).comp
    ((ComputableInPolyTime.of_eq
      (f := fun q : SubSessionInput (Fin m) CommitmentInput => (q.ssid, q.input))
      fun _ => rfl).comp
      (ComputableInPolyTime.snd (encFinEnum (Fin 2)) (jucFcomIOPort m).query))

/-- Session index extraction in unary from a `jucFcomPartyPort m` query. -/
theorem computableInPolyTime_jucFcomPartyPort_ssidVal (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun p : Fin 2 × SubSessionInput (Fin m) CommitmentInput => p.2.ssid.val)
      (jucFcomPartyPort m).query encUnary :=
  (ComputableInPolyTime.of_eq (f := (Fin.val : Fin m → ℕ))
    fun i => (encFinEnum_fin_apply i).symm).comp
    (computableInPolyTime_jucFcomPartyPort_ssid m)

/-- Commitment input extraction from a `jucFcomPartyPort m` query. -/
theorem computableInPolyTime_jucFcomPartyPort_input (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun p : Fin 2 × SubSessionInput (Fin m) CommitmentInput => p.2.input)
      (jucFcomPartyPort m).query (@encFinite CommitmentInput finite_commitmentInput) := by
  have := finite_commitmentInput
  exact (ComputableInPolyTime.of_finite (id : CommitmentInput → CommitmentInput)
    (encIn := fcomIOPort.query)).comp
    ((ComputableInPolyTime.snd (encFinEnum (Fin m)) fcomIOPort.query).comp
      ((ComputableInPolyTime.of_eq
        (f := fun q : SubSessionInput (Fin m) CommitmentInput => (q.ssid, q.input))
        fun _ => rfl).comp
        (ComputableInPolyTime.snd (encFinEnum (Fin 2)) (jucFcomIOPort m).query)))

/-- Session index extraction (`encFinEnum (Fin m)`) from a `jucCRSNetPort m` query. -/
theorem computableInPolyTime_jucCRSNetPort_ssid (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun q : JucCRSNetQ m => q.ssid)
      (jucCRSNetPort m).query (encFinEnum (Fin m)) :=
  (ComputableInPolyTime.fst (encFinEnum (Fin m)) crsCommitRawNetPort.query).comp
    (ComputableInPolyTime.of_eq (f := fun q : JucCRSNetQ m => (q.ssid, q.query))
      fun _ => rfl)

/-- Session index extraction in unary from a `jucCRSNetPort m` query. -/
theorem computableInPolyTime_jucCRSNetPort_ssidVal (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun q : JucCRSNetQ m => q.ssid.val)
      (jucCRSNetPort m).query encUnary :=
  (ComputableInPolyTime.of_eq (f := (Fin.val : Fin m → ℕ))
    fun i => (encFinEnum_fin_apply i).symm).comp
    (computableInPolyTime_jucCRSNetPort_ssid m)

/-- Per-session commitment-channel query extraction from `jucCRSNetPort m`. -/
theorem computableInPolyTime_jucCRSNetPort_query (m : ℕ) [NeZero m] :
    ComputableInPolyTime (fun q : JucCRSNetQ m => q.query)
      (jucCRSNetPort m).query crsCommitRawNetPort.query :=
  (ComputableInPolyTime.snd (encFinEnum (Fin m)) crsCommitRawNetPort.query).comp
    (ComputableInPolyTime.of_eq (f := fun q : JucCRSNetQ m => (q.ssid, q.query))
      fun _ => rfl)

/-- Four-way polynomial-time case split on a decoded `jucCRSRealNetPort m` request. -/
theorem computableInPolyTime_jucCRSRealNetPort_query_elim {m : ℕ} [NeZero m]
    {β : Type} {out : β ↪ List Bool}
    {onParty : Fin 2 × SubSessionInput (Fin m) CommitmentInput → β}
    {onNet : JucCRSNetQ m → β} {onCrsParty : Fin 2 × Unit → β} {onCrsBack : Unit → β}
    (hparty : ComputableInPolyTime onParty (jucFcomPartyPort m).query out)
    (hnet : ComputableInPolyTime onNet (jucCRSNetPort m).query out)
    (hcrsParty : ComputableInPolyTime onCrsParty (encProd (encFinEnum (Fin 2)) encUnit) out)
    (hcrsBack : ComputableInPolyTime onCrsBack encUnit out) :
    ComputableInPolyTime (Sum.elim onParty (Sum.elim onNet (Sum.elim onCrsParty onCrsBack)))
      (jucCRSRealNetPort m).query out :=
  ComputableInPolyTime.sumElim hparty
    (ComputableInPolyTime.sumElim hnet (ComputableInPolyTime.sumElim hcrsParty hcrsBack))

/-- Constructing a routed ideal party query into `(jucFcomIdealNetPort m).query` in polytime. -/
theorem computableInPolyTime_jucFcomIdealPartyQuery {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {i : α → Fin 2} {j : α → Fin m} {inp : α → CommitmentInput}
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m)))
    (hinp : ComputableInPolyTime inp enc (@encFinite CommitmentInput finite_commitmentInput)) :
    ComputableInPolyTime
      (fun a => (Sum.inl (i a, ⟨j a, inp a⟩) : JucIdealNetQ m))
      enc (jucFcomIdealNetPort m).query := by
  have := finite_commitmentInput
  have hi' : ComputableInPolyTime i enc (encFinEnum (Fin 2)) :=
    (ComputableInPolyTime.of_finite (id : Fin 2 → Fin 2)).comp hi
  have hinp' : ComputableInPolyTime inp enc fcomIOPort.query :=
    (ComputableInPolyTime.of_finite (id : CommitmentInput → CommitmentInput)).comp hinp
  have hsub :
      ComputableInPolyTime (fun a => (⟨j a, inp a⟩ : SubSessionInput (Fin m) CommitmentInput))
        enc (jucFcomIOPort m).query :=
    (hj.prod hinp').of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.sumInl (jucFcomPartyPort m).query (jucFcomBackPort m).query).comp
    ((hi'.prod hsub).of_enc_eq fun _ => rfl)

/-- Constructing a routed ideal backdoor query into `(jucFcomIdealNetPort m).query` in polytime. -/
theorem computableInPolyTime_jucFcomIdealBackQuery {m : ℕ} [NeZero m] {α : Type}
    {enc : α ↪ List Bool} {j : α → Fin m} {bq : α → CommitmentBackdoor}
    (hj : ComputableInPolyTime j enc (encFinEnum (Fin m)))
    (hbq : ComputableInPolyTime bq enc
      (@encFinite CommitmentBackdoor finite_commitmentBackdoor)) :
    ComputableInPolyTime
      (fun a => (Sum.inr ⟨j a, bq a⟩ : JucIdealNetQ m))
      enc (jucFcomIdealNetPort m).query := by
  have := finite_commitmentBackdoor
  have hbq' : ComputableInPolyTime bq enc fcomBackPort.query :=
    (ComputableInPolyTime.of_finite (id : CommitmentBackdoor → CommitmentBackdoor)).comp hbq
  exact (ComputableInPolyTime.sumInr (jucFcomPartyPort m).query (jucFcomBackPort m).query).comp
    ((hj.prod hbq').of_enc_eq fun _ => rfl)

end Cslib.Crypto.Protocols.UC.JointStateCRS
