/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Layout
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word Ports and Binary Codecs for the Committed-AND Protocol

Defines total prefix-free binary encodings, total decoders, and `WordPort` interfaces for the
committed-AND protocol `comAndProtocol` and ideal functionality `fHComAnd` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Protocol.lean`
(#1212, #5293, #11047), reusing the party and child `fHCom2` ports of
`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment/Ports.lean` (`hcomPartyPort`,
`hcom2BackPort`, `hcomAndPartyPort`, and `hcomAndBackPort`) without duplicate codecs.

## Model boundary

All encodings, length bounds, and polynomial-time eliminators and projections operate in this
library's two-party, pull-based, static-corruption word-port model
(`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence to the interactive Turing machine UC
framework of [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encComAndNetQ`, `Cslib.Crypto.Protocols.UC.comAndNetQDecoder`,
  `Cslib.Crypto.Protocols.UC.comAndNetQEquiv`: binary encoding, total decoder, and sum equivalence
  for `ComAndNetQ`.
* `Cslib.Crypto.Protocols.UC.encComAndNetR`, `Cslib.Crypto.Protocols.UC.comAndNetRDecoder`,
  `Cslib.Crypto.Protocols.UC.comAndNetREquiv`: binary encoding, total decoder, and sum equivalence
  for `ComAndNetR`.
* `Cslib.Crypto.Protocols.UC.comAndNetPort`: word port for `(ComAndNetQ, ComAndNetR)`.
* `Cslib.Crypto.Protocols.UC.comAndFullNetPort`: word port for the unrouted protocol network
  `(ComAndFullNetQ, ComAndFullNetR)`.
* `Cslib.Crypto.Protocols.UC.comAndRealNetPort`: word port for the routed real network
  `(RoutedNetQ 2 HComAndInput ComAndFullNetQ, RoutedNetR HComAndOutput ComAndFullNetR)`.
* `Cslib.Crypto.Protocols.UC.comAndIdealNetPort`: word port for the routed ideal network
  `(RoutedNetQ 2 HComAndInput HComAndBackdoor, RoutedNetR HComAndOutput (Option HComAndOutput))`.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_comAndNetPort_query_elim`,
  `Cslib.Crypto.Protocols.UC.computable_comAndNetPort_reply_elim`,
  `Cslib.Crypto.Protocols.UC.computable_comAndFullNetPort_query_elim`,
  `Cslib.Crypto.Protocols.UC.computable_comAndRealNetPort_query_elim`,
  `Cslib.Crypto.Protocols.UC.computable_comAndIdealNetPort_reply_elim`: polynomial-time case
  eliminators with captured context over `comAndNetPort`, `comAndFullNetPort`, `comAndRealNetPort`,
  and `comAndIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.computable_comAndNetQ_sender`: polynomial-time sender extraction from
  `ComAndNetQ`.
* `Cslib.Crypto.Protocols.UC.length_encNat_readProof_le`,
  `Cslib.Crypto.Protocols.UC.length_encNat_sendChallenge_le`,
  `Cslib.Crypto.Protocols.UC.length_deliverChallenge_le`,
  `Cslib.Crypto.Protocols.UC.length_encNat_finishVerify_le`,
  `Cslib.Crypto.Protocols.UC.length_comAndNetPort_query_le_real`: query payload inclusion
  bounds into encoded `ComAndNetQ` and `comAndRealNetPort` requests.
* `Cslib.Crypto.Protocols.UC.length_comAndNetPort_reply_proofAnn_some`,
  `Cslib.Crypto.Protocols.UC.length_comAndNetPort_reply_challenge_some`,
  `Cslib.Crypto.Protocols.UC.length_comAndRealNetPort_reply_challenge_some`: reply length formulas
  for `ComAndNetR` annotations and challenge vectors.
* `Cslib.Crypto.Protocols.UC.length_es_le_of_decode_deliverChallenge`,
  `Cslib.Crypto.Protocols.UC.length_es_le_of_decode_real_deliverChallenge`,
  `Cslib.Crypto.Protocols.UC.length_es_le_of_decode_challenge`,
  `Cslib.Crypto.Protocols.UC.length_es_le_of_decode_real_challenge`: decoded challenge bit-length
  bounds on arbitrary raw words.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: universally composable security
  framework; the binary word-port codecs here are library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Binary codecs and word ports for `ComAnd` -/

/-- Tagged binary encoding, total decoder, and sum equivalence for `ComAndNetQ` proof messages,
charging slot indices in binary `encNat` and trailing challenge bitvectors unframed (`encBits`). -/
dec_inductive encComAndNetQ comAndNetQDecoder comAndNetQEquiv : ComAndNetQ where
  | readProof : (WordPort.finDecoder 2), Decoder.nat
  | sendChallenge : (WordPort.finDecoder 2), Decoder.nat, Decoder.nat, Decoder.nat
  | deliverChallenge : (WordPort.finDecoder 2), Decoder.nat, Decoder.bits
  | finishVerify : (WordPort.finDecoder 2), Decoder.nat

/-- Tagged binary encoding, total decoder, and sum equivalence for `ComAndNetR` proof replies. -/
dec_inductive encComAndNetR comAndNetRDecoder comAndNetREquiv : ComAndNetR where
  | proofAnn : (Decoder.option (Decoder.nat.pair Decoder.nat))
  | challenge : (Decoder.option Decoder.bits)
  | ack

/-- Total word port for the hybrid committed-AND proof network messages `(ComAndNetQ, ComAndNetR)`.
-/
@[reducible, expose] def comAndNetPort : WordPort ComAndNetQ ComAndNetR :=
  WordPort.ofDecoder comAndNetQDecoder comAndNetRDecoder

/-- Total word port for the unrouted real network `(ComAndFullNetQ, ComAndFullNetR)` of
`comAndProtocol`, combining `comAndNetPort` with the child `fHCom2` port
`WordPort.sum hcomPartyPort hcom2BackPort`. -/
@[reducible, expose] def comAndFullNetPort : WordPort ComAndFullNetQ ComAndFullNetR :=
  WordPort.sum comAndNetPort (WordPort.sum hcomPartyPort hcom2BackPort)

/-- Total word port for the statically routed real network of `comAndProtocol`, definitionally equal
to `Computational.outerNetPort hcomAndPartyPort comAndNetPort hcomPartyPort hcom2BackPort`. -/
@[reducible, expose] def comAndRealNetPort :
    WordPort (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  WordPort.sum hcomAndPartyPort comAndFullNetPort

/-- Total word port for the statically routed ideal network of `fHComAnd.toProtocol`. -/
@[reducible, expose] def comAndIdealNetPort :
    WordPort (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput)) :=
  WordPort.sum hcomAndPartyPort hcomAndBackPort

/-! ### Polynomial-time port eliminators and projections -/

/-- Eliminate a `ComAndNetQ` query alongside captured context `γ` in polynomial time over
`comAndNetPort.query`. -/
theorem computable_comAndNetPort_query_elim {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fRead : γ → Fin 2 → ℕ → δ}
    {fSend : γ → Fin 2 → ℕ → ℕ → ℕ → δ}
    {fDel : γ → Fin 2 → ℕ → List Bool → δ}
    {fFin : γ → Fin 2 → ℕ → δ}
    (hRead : ComputableInPolyTime (fun p : γ × Fin 2 × ℕ => fRead p.1 p.2.1 p.2.2)
      (encProd eg (encProd (encFinEnum (Fin 2)) encNat)) ed)
    (hSend : ComputableInPolyTime
      (fun p : γ × Fin 2 × ℕ × ℕ × ℕ => fSend p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd eg (encProd (encFinEnum (Fin 2)) (encProd encNat (encProd encNat encNat)))) ed)
    (hDel : ComputableInPolyTime
      (fun p : γ × Fin 2 × ℕ × List Bool => fDel p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd eg (encProd (encFinEnum (Fin 2)) (encProd encNat encBits))) ed)
    (hFin : ComputableInPolyTime (fun p : γ × Fin 2 × ℕ => fFin p.1 p.2.1 p.2.2)
      (encProd eg (encProd (encFinEnum (Fin 2)) encNat)) ed) :
    ComputableInPolyTime
      (fun p : γ × ComAndNetQ => match p.2 with
        | .readProof s idD => fRead p.1 s idD
        | .sendChallenge s idA idB idD => fSend p.1 s idA idB idD
        | .deliverChallenge s idD es => fDel p.1 s idD es
        | .finishVerify s idD => fFin p.1 s idD)
      (encProd eg comAndNetPort.query) ed := by
  refine (encComAndNetQ_elim_polyTime hRead hSend hDel hFin).of_enc_eq fun p => ?_
  rcases p with ⟨c, q⟩
  cases q <;> rfl

/-- Eliminate a `ComAndNetR` reply alongside captured context `γ` in polynomial time over
`comAndNetPort.reply`. -/
theorem computable_comAndNetPort_reply_elim {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fAnn : γ → Option (ℕ × ℕ) → δ}
    {fChal : γ → Option (List Bool) → δ}
    {fAck : γ → δ}
    (hAnn : ComputableInPolyTime (fun p : γ × Option (ℕ × ℕ) => fAnn p.1 p.2)
      (encProd eg (encOption (encProd encNat encNat))) ed)
    (hChal : ComputableInPolyTime (fun p : γ × Option (List Bool) => fChal p.1 p.2)
      (encProd eg (encOption encBits)) ed)
    (hAck : ComputableInPolyTime (fun p : γ × Unit => fAck p.1)
      (encProd eg encUnit) ed) :
    ComputableInPolyTime
      (fun p : γ × ComAndNetR => match p.2 with
        | .proofAnn ann => fAnn p.1 ann
        | .challenge es => fChal p.1 es
        | .ack => fAck p.1)
      (encProd eg comAndNetPort.reply) ed := by
  refine (encComAndNetR_elim_polyTime hAnn hChal hAck).of_enc_eq fun p => ?_
  rcases p with ⟨c, r⟩
  cases r <;> rfl

/-- Eliminate a `ComAndFullNetQ` query alongside captured context `γ` in polynomial time over
`comAndFullNetPort.query`, dispatching across `ComAndNetQ`, child party `fHCom2` inputs, and
`HCom2Backdoor`. -/
theorem computable_comAndFullNetPort_query_elim {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fNet : γ → ComAndNetQ → δ}
    {fSubParty : γ → Fin 2 × HComInput → δ}
    {fSubBack : γ → HCom2Backdoor → δ}
    (hNet : ComputableInPolyTime (fun p : γ × ComAndNetQ => fNet p.1 p.2)
      (encProd eg comAndNetPort.query) ed)
    (hSubParty : ComputableInPolyTime (fun p : γ × (Fin 2 × HComInput) => fSubParty p.1 p.2)
      (encProd eg hcomPartyPort.query) ed)
    (hSubBack : ComputableInPolyTime (fun p : γ × HCom2Backdoor => fSubBack p.1 p.2)
      (encProd eg hcom2BackPort.query) ed) :
    ComputableInPolyTime
      (fun p : γ × ComAndFullNetQ => match p.2 with
        | .inl q => fNet p.1 q
        | .inr (.inl x) => fSubParty p.1 x
        | .inr (.inr bq) => fSubBack p.1 bq)
      (encProd eg comAndFullNetPort.query) ed := by
  have hSub := ComputableInPolyTime.sumElimSnd
    (left := fSubParty) (right := fSubBack) hSubParty hSubBack
  have hAll := ComputableInPolyTime.sumElimSnd
    (left := fNet) (right := fun c s => Sum.elim (fSubParty c) (fSubBack c) s) hNet hSub
  refine hAll.of_enc_eq fun p => ?_
  rcases p with ⟨_, _ | _ | _⟩ <;> rfl

/-- Eliminate a routed `ComAnd` real-network query alongside captured context `γ` in polynomial time
over `comAndRealNetPort.query`. -/
theorem computable_comAndRealNetPort_query_elim {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fParty : γ → Fin 2 × HComAndInput → δ}
    {fNet : γ → ComAndNetQ → δ}
    {fSubParty : γ → Fin 2 × HComInput → δ}
    {fSubBack : γ → HCom2Backdoor → δ}
    (hParty : ComputableInPolyTime (fun p : γ × (Fin 2 × HComAndInput) => fParty p.1 p.2)
      (encProd eg hcomAndPartyPort.query) ed)
    (hNet : ComputableInPolyTime (fun p : γ × ComAndNetQ => fNet p.1 p.2)
      (encProd eg comAndNetPort.query) ed)
    (hSubParty : ComputableInPolyTime (fun p : γ × (Fin 2 × HComInput) => fSubParty p.1 p.2)
      (encProd eg hcomPartyPort.query) ed)
    (hSubBack : ComputableInPolyTime (fun p : γ × HCom2Backdoor => fSubBack p.1 p.2)
      (encProd eg hcom2BackPort.query) ed) :
    ComputableInPolyTime
      (fun p : γ × RoutedNetQ 2 HComAndInput ComAndFullNetQ => match p.2 with
        | .inl x => fParty p.1 x
        | .inr (.inl q) => fNet p.1 q
        | .inr (.inr (.inl sx)) => fSubParty p.1 sx
        | .inr (.inr (.inr bq)) => fSubBack p.1 bq)
      (encProd eg comAndRealNetPort.query) ed := by
  have hFull := computable_comAndFullNetPort_query_elim hNet hSubParty hSubBack
  have hAll := ComputableInPolyTime.sumElimSnd
    (left := fParty)
    (right := fun c (q : ComAndFullNetQ) => match q with
      | .inl x => fNet c x
      | .inr (.inl sx) => fSubParty c sx
      | .inr (.inr bq) => fSubBack c bq)
    hParty hFull
  refine hAll.of_enc_eq fun p => ?_
  rcases p with ⟨_, _ | _ | _ | _⟩ <;> rfl

/-- Eliminate a routed ideal-network reply alongside captured context `γ` in polynomial time over
`comAndIdealNetPort.reply`. -/
theorem computable_comAndIdealNetPort_reply_elim {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {fParty : γ → Option HComAndOutput → δ}
    {fBack : γ → Option HComAndOutput → δ}
    (hParty : ComputableInPolyTime (fun p : γ × Option HComAndOutput => fParty p.1 p.2)
      (encProd eg hcomAndPartyPort.reply) ed)
    (hBack : ComputableInPolyTime (fun p : γ × Option HComAndOutput => fBack p.1 p.2)
      (encProd eg hcomAndBackPort.reply) ed) :
    ComputableInPolyTime
      (fun p : γ × RoutedNetR HComAndOutput (Option HComAndOutput) => match p.2 with
        | .inl r => fParty p.1 r
        | .inr r => fBack p.1 r)
      (encProd eg comAndIdealNetPort.reply) ed := by
  have hAll := ComputableInPolyTime.sumElimSnd (left := fParty) (right := fBack) hParty hBack
  refine hAll.of_enc_eq fun p => ?_
  rcases p with ⟨_, _ | _⟩ <;> rfl

/-- Extracting the prover identity `sender : Fin 2` from a `ComAndNetQ` message is computable in
polynomial time over `comAndNetPort.query`. -/
@[fun_prop]
theorem computable_comAndNetQ_sender :
    ComputableInPolyTime
      (fun q : ComAndNetQ => match q with
        | .readProof s _ | .sendChallenge s _ _ _
        | .deliverChallenge s _ _ | .finishVerify s _ => s)
      comAndNetPort.query (encFinEnum (Fin 2)) := by
  have h := computable_comAndNetPort_query_elim (γ := Unit) (eg := encUnit)
    (ed := encFinEnum (Fin 2))
    (fRead := fun _ s _ => s) (fSend := fun _ s _ _ _ => s)
    (fDel := fun _ s _ _ => s) (fFin := fun _ s _ => s)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact h.comp ((ComputableInPolyTime.const (encIn := comAndNetPort.query) ()).prod
    ComputableInPolyTime.id')

/-! ### Query, reply, and arbitrary-word length bounds -/

/-- Any `comAndNetPort` query fits inside its routed `comAndRealNetPort` request with two routing
tag bits. -/
theorem length_comAndNetPort_query_le_real (q : ComAndNetQ) :
    (comAndNetPort.query q).length + 2 ≤ (comAndRealNetPort.query (.inr (.inl q))).length := by
  enc_len [comAndRealNetPort, comAndFullNetPort, comAndNetPort, WordPort.sum]

/-- The slot index `idD` in `.readProof sender idD` fits in the encoded `comAndNetPort` query. -/
theorem length_encNat_readProof_le (sender : Fin 2) (idD : ℕ) :
    (encNat idD).length ≤ (comAndNetPort.query (.readProof sender idD)).length := by
  enc_len [comAndNetPort, encComAndNetQ_apply, encComAndNetQ_toSum]

/-- The three slot indices `(idA, idB, idD)` in `.sendChallenge` fit together in the encoded
`comAndNetPort` query. -/
theorem length_encNat_sendChallenge_le (sender : Fin 2) (idA idB idD : ℕ) :
    (encNat idA).length + (encNat idB).length + (encNat idD).length ≤
      (comAndNetPort.query (.sendChallenge sender idA idB idD)).length := by
  enc_len [comAndNetPort, encComAndNetQ_apply, encComAndNetQ_toSum]

/-- Both `idD` and the challenge bitvector `es` fit in `.deliverChallenge sender idD es`. -/
theorem length_deliverChallenge_le (sender : Fin 2) (idD : ℕ) (es : List Bool) :
    (encNat idD).length + es.length ≤
      (comAndNetPort.query (.deliverChallenge sender idD es)).length := by
  enc_len [comAndNetPort, encComAndNetQ_apply, encComAndNetQ_toSum]

/-- The slot index `idD` in `.finishVerify sender idD` fits in the encoded `comAndNetPort` query. -/
theorem length_encNat_finishVerify_le (sender : Fin 2) (idD : ℕ) :
    (encNat idD).length ≤ (comAndNetPort.query (.finishVerify sender idD)).length := by
  enc_len [comAndNetPort, encComAndNetQ_apply, encComAndNetQ_toSum]

/-- Exact encoded length of a proof-announcement reply `some (idA, idB)` on `comAndNetPort`. -/
theorem length_comAndNetPort_reply_proofAnn_some (idA idB : ℕ) :
    (comAndNetPort.reply (.proofAnn (some (idA, idB)))).length =
      2 * (encNat idA).length + (encNat idB).length + 3 := by
  enc_len [comAndNetPort, encComAndNetR_apply, encComAndNetR_toSum]

/-- Encoded length of a challenge vector reply `.challenge (some es)` on `comAndNetPort`. -/
theorem length_comAndNetPort_reply_challenge_some (es : List Bool) :
    (comAndNetPort.reply (.challenge (some es))).length = es.length + 3 := by
  enc_len [comAndNetPort, encComAndNetR_apply, encComAndNetR_toSum]

/-- Encoded length of a routed challenge vector reply `.inr (.inl (.challenge (some es)))` on
`comAndRealNetPort`. -/
theorem length_comAndRealNetPort_reply_challenge_some (es : List Bool) :
    (comAndRealNetPort.reply (.inr (.inl (.challenge (some es))))).length = es.length + 5 := by
  enc_len [comAndRealNetPort, comAndFullNetPort, comAndNetPort, WordPort.sum,
    encComAndNetR_apply, encComAndNetR_toSum]

private theorem decode_sum_eq_inr {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {da : Decoder ea} {db : Decoder eb} {w : List Bool} {b : β}
    (h : (da.sum db).decode w = .inr b) :
    ∃ w', w = true :: w' ∧ db.decode w' = b := by
  cases w with
  | nil => simp [Decoder.sum] at h
  | cons hd tl =>
    cases hd
    · simp [Decoder.sum] at h
    · refine ⟨tl, rfl, ?_⟩
      simpa [Decoder.sum] using h

private theorem decode_sum_eq_inl {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {da : Decoder ea} {db : Decoder eb} {w : List Bool} {a : α}
    (h : (da.sum db).decode w = .inl a) :
    da.decode w.tail = a := by
  cases w with
  | nil => simpa [Decoder.sum] using h
  | cons hd tl =>
    cases hd
    · simpa [Decoder.sum] using h
    · simp [Decoder.sum] at h

private theorem length_add_three_le_of_decode_sum_inr_inl {α β γ : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {da : Decoder ea} {db : Decoder eb} {dc : Decoder ec}
    {w : List Bool} {b : β} {k : ℕ}
    (h : (da.sum (db.sum dc)).decode w = .inr (.inl b))
    (hk : ∀ u : List Bool, db.decode u = b → k + 1 ≤ u.length) :
    k + 3 ≤ w.length := by
  obtain ⟨w1, rfl, h1⟩ := decode_sum_eq_inr h
  have hle := hk w1.tail (decode_sum_eq_inl h1)
  cases w1 with
  | nil =>
    simp only [List.tail_nil, List.length_nil] at hle
    omega
  | cons _ _ =>
    simp only [List.tail_cons] at hle
    simp only [List.length_cons]
    omega

/-- Whenever an arbitrary word `w` decodes under `comAndNetPort.queryDecoder` to
`.deliverChallenge sender idD es`, the decoded challenge vector satisfies `es.length + 2 ≤ w.length`
(tight on `[true, true]`, where `es = []`). -/
theorem length_es_le_of_decode_deliverChallenge {w : List Bool} {sender : Fin 2} {idD : ℕ}
    {es : List Bool} (h : comAndNetPort.queryDecoder.decode w = .deliverChallenge sender idD es) :
    es.length + 2 ≤ w.length := by
  have h1 := congrArg comAndNetQEquiv h
  dsimp only [comAndNetPort, comAndNetQDecoder, Decoder.mapEquiv, Decoder.map] at h1
  rw [comAndNetQEquiv.apply_symm_apply] at h1
  dsimp only [comAndNetQEquiv, encComAndNetQ_toSum] at h1
  obtain ⟨w1, rfl, h2⟩ := decode_sum_eq_inr h1
  obtain ⟨w2, rfl, h3⟩ := decode_sum_eq_inr h2
  have h4 := decode_sum_eq_inl h3
  have he : es = dropDelimited (dropDelimited w2.tail) := by
    simpa [Decoder.pair, Decoder.bits] using (congrArg (fun p => p.2.2) h4).symm
  rw [he]
  have hle1 := length_dropDelimited_le (dropDelimited w2.tail)
  have hle2 := length_dropDelimited_le w2.tail
  have hle3 : w2.tail.length ≤ w2.length := by cases w2 <;> simp
  simp only [List.length_cons]
  omega

/-- Whenever an arbitrary word `w` decodes under `comAndRealNetPort.queryDecoder` to
`.inr (.inl (.deliverChallenge sender idD es))`, `es.length + 4 ≤ w.length` (tight on
`[true, false, true, true]`). -/
theorem length_es_le_of_decode_real_deliverChallenge {w : List Bool} {sender : Fin 2} {idD : ℕ}
    {es : List Bool}
    (h : comAndRealNetPort.queryDecoder.decode w = .inr (.inl (.deliverChallenge sender idD es))) :
    es.length + 4 ≤ w.length :=
  length_add_three_le_of_decode_sum_inr_inl (k := es.length + 1) h fun _ hu =>
    length_es_le_of_decode_deliverChallenge hu

/-- Whenever an arbitrary word `w` decodes under `comAndNetPort.replyDecoder` to
`.challenge (some es)`, the decoded challenge vector satisfies `es.length + 3 ≤ w.length`. -/
theorem length_es_le_of_decode_challenge {w : List Bool} {es : List Bool}
    (h : comAndNetPort.replyDecoder.decode w = .challenge (some es)) :
    es.length + 3 ≤ w.length := by
  have h1 := congrArg comAndNetREquiv h
  dsimp only [comAndNetPort, comAndNetRDecoder, Decoder.mapEquiv, Decoder.map] at h1
  rw [comAndNetREquiv.apply_symm_apply] at h1
  dsimp only [comAndNetREquiv, encComAndNetR_toSum] at h1
  obtain ⟨w1, rfl, h2⟩ := decode_sum_eq_inr h1
  have h3 := decode_sum_eq_inl h2
  cases w1 with
  | nil => simp [Decoder.option] at h3
  | cons b1 w2 =>
    cases w2 with
    | nil => simp [Decoder.option] at h3
    | cons b2 w3 =>
      have he : es = w3 := by
        simpa [Decoder.option, Decoder.bits] using h3.symm
      subst he
      simp only [List.length_cons]
      omega

/-- Whenever an arbitrary word `w` decodes under `comAndRealNetPort.replyDecoder` to
`.inr (.inl (.challenge (some es)))`, `es.length + 5 ≤ w.length`. -/
theorem length_es_le_of_decode_real_challenge {w : List Bool} {es : List Bool}
    (h : comAndRealNetPort.replyDecoder.decode w = .inr (.inl (.challenge (some es)))) :
    es.length + 5 ≤ w.length :=
  length_add_three_le_of_decode_sum_inr_inl (k := es.length + 2) h fun _ hu =>
    length_es_le_of_decode_challenge hu

end Cslib.Crypto.Protocols.UC

end
