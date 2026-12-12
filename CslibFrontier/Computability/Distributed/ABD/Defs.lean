/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ABD.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
import CslibFrontier.Tactic.FinsetCard

/-!
# ABD protocol definitions, version tags, quorum intersection, and tag monotonicity

This module defines the two-phase `(n - t)`-cardinality quorum multi-writer multi-reader register
emulation protocol `abdProtocol` (after [LynchShvartsman1997], §4.1–4.2 and
[AttiyaBarNoyDolev1995], §4), together with lexicographic version tags (`Tag`, `initTag`,
`nextWriteTag`), quorum intersection (`quorum_inter_nonempty`, `quorum_inter_notMem`), and replica
tag monotonicity (`tr_repTag_mono`, `mTr_repTag_mono`).

## Main definitions

* `Cslib.Distributed.ABD.Tag`, `Cslib.Distributed.ABD.initTag`,
  `Cslib.Distributed.ABD.nextWriteTag`: lexicographic `(seq, writer)` version tags.
* `Cslib.Distributed.ABD.ABDMsg`, `Cslib.Distributed.ABD.ClientPhase`,
  `Cslib.Distributed.ABD.ABDState`: ABD messages and per-process replica/client state.
* `Cslib.Distributed.ABD.abdOnInvoke`, `Cslib.Distributed.ABD.abdOnRecv`,
  `Cslib.Distributed.ABD.abdProtocol`: two-phase fixed-`(n - t)`-quorum MWMR register emulation
  protocol.

## Main results

* `Cslib.Distributed.ABD.quorum_inter_nonempty`, `Cslib.Distributed.ABD.quorum_inter_notMem`:
  quorum intersection for `2 * t < Fintype.card P`.
* `Cslib.Distributed.ABD.tr_repTag_mono`, `Cslib.Distributed.ABD.mTr_repTag_mono`: replica tag
  monotonicity across transitions and finite executions.

## References

* [H. Attiya, A. Bar-Noy, D. Dolev, *Sharing memory robustly in message-passing
  systems*][AttiyaBarNoyDolev1995]
* [N. A. Lynch, A. A. Shvartsman, *Robust emulation of shared memory using dynamic
  quorum-acknowledged broadcasts*][LynchShvartsman1997]
-/

public section

namespace Cslib.Distributed.ABD

open Cslib

/-! ### Lexicographic version tags -/

/-- Lexicographically ordered ABD version tag `(seq, writer)`, where `(0, ⊥)` marks the initial
register value `v₀` and `(seq + 1, ↑w)` marks a write by process `w : P`. -/
abbrev Tag (P : Type*) := ℕ ×ₗ WithBot P

/-- Sequence-number component of an ABD `Tag`. -/
@[expose] def Tag.seq {P : Type*} (τ : Tag P) : ℕ := (ofLex τ).1

/-- Optional writer component of an ABD `Tag` (`⊥` for the initial value, `↑w` for writer `w`). -/
@[expose] def Tag.writer {P : Type*} (τ : Tag P) : WithBot P := (ofLex τ).2

/-- Initial ABD tag `toLex (0, ⊥)` associated with the initial register value `v₀`. -/
@[expose] def initTag (P : Type*) : Tag P := toLex (0, ⊥)

/-- Fresh ABD tag `toLex (maxSeq + 1, ↑w)` chosen by writer `w` after observing maximum sequence
number `maxSeq` across its Phase-1 quorum. -/
@[expose] def nextWriteTag {P : Type*} (maxSeq : ℕ) (w : P) : Tag P :=
  toLex (maxSeq + 1, (w : WithBot P))

@[simp]
theorem initTag_seq (P : Type*) : (initTag P).seq = 0 := rfl

@[simp]
theorem initTag_writer (P : Type*) : (initTag P).writer = ⊥ := rfl

@[simp]
theorem nextWriteTag_seq {P : Type*} (s : ℕ) (w : P) : (nextWriteTag s w).seq = s + 1 := rfl

@[simp]
theorem nextWriteTag_writer {P : Type*} (s : ℕ) (w : P) :
    (nextWriteTag s w).writer = (w : WithBot P) := rfl

/-- `initTag P` (`(0, ⊥)`) is the least element of `Tag P`. -/
theorem initTag_le {P : Type*} [LinearOrder P] (τ : Tag P) : initTag P ≤ τ := by
  rw [initTag, ← toLex_ofLex τ, Prod.Lex.toLex_le_toLex]
  by_cases h : 0 < (ofLex τ).1
  · exact Or.inl h
  · exact Or.inr ⟨by omega, bot_le⟩

/-- Every write tag `nextWriteTag s w` strictly exceeds `initTag P`. -/
theorem initTag_lt_nextWriteTag {P : Type*} [LinearOrder P] (s : ℕ) (w : P) :
    initTag P < nextWriteTag s w :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.succ_pos s))

/-- Any tag whose sequence number is at most `s` is strictly smaller than `nextWriteTag s w`. -/
theorem lt_nextWriteTag_of_seq_le {P : Type*} [LinearOrder P] {τ : Tag P} {s : ℕ}
    (h : τ.seq ≤ s) (w : P) : τ < nextWriteTag s w := by
  rw [← toLex_ofLex τ, nextWriteTag, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (Nat.lt_succ_of_le h)

/-- Lexicographic tag order implies monotonicity of sequence numbers. -/
theorem seq_le_of_le {P : Type*} [LinearOrder P] {τ₁ τ₂ : Tag P} (h : τ₁ ≤ τ₂) :
    τ₁.seq ≤ τ₂.seq := by
  rw [← toLex_ofLex τ₁, ← toLex_ofLex τ₂, Prod.Lex.toLex_le_toLex] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact Nat.le_of_lt hlt
  · exact Nat.le_of_eq heq

/-! ### Quorum intersection -/

/-- **Quorum intersection:** when `2 * t < Fintype.card P`, any two subsets `Q₁, Q₂ : Finset P` of
cardinality at least `Fintype.card P - t` share at least one server. -/
theorem quorum_inter_nonempty {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ}
    (h2t : 2 * t < Fintype.card P) {Q₁ Q₂ : Finset P}
    (hQ₁ : Fintype.card P - t ≤ Q₁.card) (hQ₂ : Fintype.card P - t ≤ Q₂.card) :
    (Q₁ ∩ Q₂).Nonempty := by
  finset_card

/-- When `Q₁` consists of non-faulty servers (`∀ q ∈ Q₁, q ∉ F`), any two `(n - t)`-quorums
intersect in a live server outside `F`. -/
theorem quorum_inter_notMem {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ}
    (h2t : 2 * t < Fintype.card P) {F Q₁ Q₂ : Finset P}
    (hQ₁ : Fintype.card P - t ≤ Q₁.card) (hQ₂ : Fintype.card P - t ≤ Q₂.card)
    (hlive : ∀ q ∈ Q₁, q ∉ F) :
    ∃ q ∈ Q₁ ∩ Q₂, q ∉ F := by
  obtain ⟨q, hq⟩ := quorum_inter_nonempty h2t hQ₁ hQ₂
  exact ⟨q, hq, hlive q (Finset.mem_of_mem_inter_left hq)⟩

/-! ### ABD protocol messages, state, and transitions -/

/-- Network messages exchanged by the two-phase ABD register emulation protocol. -/
inductive ABDMsg (P V : Type*) where
  /-- Phase-1 query asking a replica for its current `(repTag, repVal)`. -/
  | query (reqId : ℕ)
  /-- Phase-1 reply reporting `(tag, val)` for `reqId`. -/
  | queryResp (reqId : ℕ) (tag : Tag P) (val : V)
  /-- Phase-2 command asking a replica to store `(tag, val)` if `tag` exceeds its current tag. -/
  | store (reqId : ℕ) (tag : Tag P) (val : V)
  /-- Phase-2 acknowledgment confirming processing of `store reqId`. -/
  | ack (reqId : ℕ)
  deriving @[expose] DecidableEq

/-- Client-side phase state of a process in the ABD protocol. -/
inductive ClientPhase (P V : Type*) where
  /-- No client operation is currently active. -/
  | idle
  /-- Phase 1: collecting `(tag, val)` replies from `n - t` distinct replicas. -/
  | phase1 (reqId : ℕ) (kind : OpKind V) (responses : Finset P) (bestTag : Tag P) (bestVal : V)
  /-- Phase 2: broadcasting `store(chosenTag, chosenVal)` (write or read write-back) and collecting
  `n - t` acknowledgments. -/
  | phase2 (reqId : ℕ) (kind : OpKind V) (chosenTag : Tag P) (chosenVal : V) (acks : Finset P)
  deriving @[expose] DecidableEq

/-- Local state of process `p : P` in the ABD protocol, combining its replica storage and its
client state machine. -/
@[ext]
structure ABDState (P V : Type*) where
  /-- Highest version tag stored at this replica. -/
  repTag : Tag P
  /-- Value associated with `repTag` at this replica. -/
  repVal : V
  /-- Counter generating fresh request nonces for this process's client invocations. -/
  nextReqId : ℕ
  /-- Active client phase (`.idle`, `.phase1`, or `.phase2`). -/
  phase : ClientPhase P V
  deriving @[expose] DecidableEq

/-- Initial local state of each ABD process. -/
@[expose] def abdInit (P : Type*) {V : Type*} (v₀ : V) : ABDState P V where
  repTag := initTag P
  repVal := v₀
  nextReqId := 0
  phase := .idle

/-- Client invocation handler for the ABD protocol: enter `.phase1` with a fresh `reqId` and
broadcast `.query reqId` to every replica. -/
@[expose] def abdOnInvoke {P V : Type*} [Fintype P] (v₀ : V) (_caller : P)
    (st : ABDState P V) (kind : OpKind V) : StepOut P (ABDMsg P V) (ABDState P V) V :=
  let reqId := st.nextReqId
  ⟨{ st with
      nextReqId := reqId + 1
      phase := .phase1 reqId kind ∅ (initTag P) v₀ },
   broadcastAll P (.query reqId),
   none⟩

/-- Message reception handler for the ABD protocol at recipient `dest` from sender `src`, using
quorum threshold `Fintype.card P - t`. -/
@[expose] def abdOnRecv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] (t : ℕ)
    (dest : P) (st : ABDState P V) (src : P) (msg : ABDMsg P V) :
    StepOut P (ABDMsg P V) (ABDState P V) V :=
  let qSize := Fintype.card P - t
  match msg with
  | .query reqId =>
    ⟨st, {(src, .queryResp reqId st.repTag st.repVal)}, none⟩
  | .store reqId inTag inVal =>
    let st' := if st.repTag < inTag then { st with repTag := inTag, repVal := inVal } else st
    ⟨st', {(src, .ack reqId)}, none⟩
  | .queryResp rId rTag rVal =>
    match st.phase with
    | .phase1 reqId kind responses bestTag bestVal =>
      if rId = reqId then
        let responses' := insert src responses
        let bestTag' := if bestTag < rTag then rTag else bestTag
        let bestVal' := if bestTag < rTag then rVal else bestVal
        if qSize ≤ responses'.card then
          let chosenTag := match kind with
            | .write _ => nextWriteTag bestTag'.seq dest
            | .read => bestTag'
          let chosenVal := match kind with
            | .write v => v
            | .read => bestVal'
          ⟨{ st with phase := .phase2 reqId kind chosenTag chosenVal ∅ },
           broadcastAll P (.store reqId chosenTag chosenVal),
           none⟩
        else
          ⟨{ st with phase := .phase1 reqId kind responses' bestTag' bestVal' }, 0, none⟩
      else
        ⟨st, 0, none⟩
    | _ => ⟨st, 0, none⟩
  | .ack rId =>
    match st.phase with
    | .phase2 reqId kind chosenTag chosenVal acks =>
      if rId = reqId then
        let acks' := insert src acks
        if qSize ≤ acks'.card then
          let outResp := match kind with
            | .read => OpResp.readRet chosenVal
            | .write _ => OpResp.writeAck
          ⟨{ st with phase := .idle }, 0, some outResp⟩
        else
          ⟨{ st with phase := .phase2 reqId kind chosenTag chosenVal acks' }, 0, none⟩
      else
        ⟨st, 0, none⟩
    | _ => ⟨st, 0, none⟩

/-- Uniform two-phase `(n - t)`-cardinality quorum multi-writer multi-reader register protocol over
unordered envelopes with idle-only invocations, lexicographic `(seq, writer)` tags, and Phase-2
read write-back (an independent cardinality-quorum specialization **after**
[LynchShvartsman1997], §4.1 and [AttiyaBarNoyDolev1995], §4, replacing separate read/write quorum
families, broadcast primitives, and per-processor request queues with concrete envelope steps). -/
@[expose] def abdProtocol (P V : Type*) [Fintype P] [DecidableEq P] [LinearOrder P]
    (v₀ : V) (t : ℕ) : Protocol P (ABDState P V) (ABDMsg P V) V where
  init _ := abdInit P v₀
  onInvoke := abdOnInvoke v₀
  onRecv := abdOnRecv t

/-! ### Replica tag monotonicity -/

/-- `abdOnRecv` never decreases a replica's stored `repTag`. -/
theorem abdOnRecv_repTag_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P]
    (t : ℕ) (dest : P) (st : ABDState P V) (src : P) (msg : ABDMsg P V) :
    st.repTag ≤ (abdOnRecv t dest st src msg).nextState.repTag := by
  unfold abdOnRecv
  cases msg with
  | query _ => exact le_rfl
  | store _ inTag inVal =>
    dsimp only
    split_ifs with hlt
    · exact le_of_lt hlt
    · exact le_rfl
  | queryResp _ _ _ =>
    cases st.phase with
    | idle | phase2 _ _ _ _ _ => exact le_rfl
    | phase1 _ _ _ _ _ =>
      dsimp only
      split_ifs <;> rfl
  | ack _ =>
    cases st.phase with
    | idle | phase1 _ _ _ _ _ => exact le_rfl
    | phase2 _ _ _ _ _ =>
      dsimp only
      split_ifs <;> rfl

/-- Receiving `.store reqId inTag inVal` leaves `repTag` at least `inTag`. -/
theorem abdOnRecv_store_le_repTag {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P]
    (t : ℕ) (dest : P) (st : ABDState P V) (src : P) (reqId : ℕ) (inTag : Tag P) (inVal : V) :
    inTag ≤ (abdOnRecv t dest st src (.store reqId inTag inVal)).nextState.repTag := by
  unfold abdOnRecv
  dsimp only
  split_ifs with hlt
  · exact le_rfl
  · exact le_of_not_gt hlt

/-- **Replica tag monotonicity (single transition):** no replica's stored `repTag` ever decreases
across any transition of `abdProtocol`. -/
theorem tr_repTag_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V]
    {v₀ : V} {t : ℕ} {s s' : State P (ABDState P V) (ABDMsg P V) V}
    {a : Action P (ABDMsg P V) V} (htr : (abdProtocol P V v₀ t).lts.Tr s a s') (q : P) :
    (s.proc q).state.repTag ≤ (s'.proc q).state.repTag := by
  cases a with
  | invoke caller kind =>
    obtain ⟨_, rfl⟩ := htr
    simp only [Protocol.doInvoke, abdProtocol, abdOnInvoke]
    by_cases hq : q = caller
    · subst hq
      simp
    · simp [hq]
  | deliver e =>
    obtain ⟨_, rfl⟩ := htr
    simp only [Protocol.doDeliver, abdProtocol]
    by_cases hq : q = e.dest
    · subst hq
      simp only [Function.update_self]
      exact abdOnRecv_repTag_mono t e.dest (s.proc e.dest).state e.src e.body
    · simp [hq]
  | stutter =>
    obtain rfl := htr
    exact le_rfl

/-- **Replica tag monotonicity (finite execution):** no replica's stored `repTag` ever decreases
along any finite execution of `abdProtocol`. -/
theorem mTr_repTag_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V]
    {v₀ : V} {t : ℕ} {s s' : State P (ABDState P V) (ABDMsg P V) V}
    {xl : List (Action P (ABDMsg P V) V)}
    (hmtr : (abdProtocol P V v₀ t).lts.MTr s xl s') (q : P) :
    (s.proc q).state.repTag ≤ (s'.proc q).state.repTag := by
  induction hmtr with
  | refl => exact le_rfl
  | stepL htr _ ih => exact (tr_repTag_mono htr q).trans ih

end Cslib.Distributed.ABD
