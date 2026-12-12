/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ABD.Defs

/-!
# Internal safety invariant frame for the ABD protocol

This internal module defines the global inductive invariant `ABDGood` for `abdProtocol` together
with its component predicates (`TagValidVal`, `ProcSync`, `MsgWF`, `PhaseValValid`, `PrecTagOrder`)
and the bundled transition-delta frame (`HistDelta`, `ActorDelta`, `abdGood_step`).

Downstream modules (`ABD.Liveness`, `ABD.Protocol`) import this hierarchy via plain private
`import` so `ABDGood` and its transition helpers remain hidden from external clients of
`ABD.Protocol`.

## Main definitions

* `Cslib.Distributed.ABD.TagValidVal`, `Cslib.Distributed.ABD.ProcSync`,
  `Cslib.Distributed.ABD.MsgWF`, `Cslib.Distributed.ABD.PhaseValValid`,
  `Cslib.Distributed.ABD.PrecTagOrder`: component predicates of `ABDGood`.
* `Cslib.Distributed.ABD.ABDGood`: global safety invariant tracking tag assignment, uniqueness,
  quorum coverage, and real-time tag monotonicity.
* `Cslib.Distributed.ABD.HistDelta`, `Cslib.Distributed.ABD.ActorDelta`: bundled history/tag and
  local-actor step deltas for `abdGood_step`.

## Main results

* `Cslib.Distributed.ABD.abdGood_start`: initial-state invariant.
* `Cslib.Distributed.ABD.abdGood_step`: unified transition frame preserving `ABDGood` from a
  `HistDelta` and an `ActorDelta`.
-/

public section

namespace Cslib.Distributed.ABD

open Cslib

/-! ### Component predicates of `ABDGood` -/

/-- Relation witnessing that `(τ, v)` is either the initial pair `(initTag P, v₀)` or the tag and
value written by an operation `i` that has entered Phase 2. -/
@[expose] def TagValidVal {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (opTag : ℕ → Option (Tag P)) (τ : Tag P) (v : V) : Prop :=
  (τ = initTag P ∧ v = v₀) ∨
  ∃ (i : ℕ) (hi : i < hist.length), hist[i].kind = .write v ∧ opTag i = some τ

/-- Monotonicity of `TagValidVal` under history/tag extensions preserving existing write kinds and
assigned tags. -/
theorem tagValidVal_mono {P V : Type*} {v₀ : V} {hist hist' : List (OpRecord P V)}
    {opTag opTag' : ℕ → Option (Tag P)}
    (hlen : hist.length ≤ hist'.length)
    (hpres : ∀ (i : ℕ) (hi : i < hist.length) (τ : Tag P),
      opTag i = some τ →
      (hist'[i]'(lt_of_lt_of_le hi hlen)).kind = hist[i].kind ∧ opTag' i = some τ)
    {τ : Tag P} {v : V} (hv : TagValidVal v₀ hist opTag τ v) :
    TagValidVal v₀ hist' opTag' τ v :=
  hv.imp_right fun ⟨i, hi, hk, htag⟩ =>
    let ⟨hk', htag'⟩ := hpres i hi τ htag
    ⟨i, lt_of_lt_of_le hi hlen, hk'.trans hk, htag'⟩

/-- Equation-compiled synchronization predicate between `pending`, `phase`, `history`, and `opTag`
at process `p`. -/
@[expose] def ProcSync {P V : Type*} [Fintype P] [LinearOrder P] (t : ℕ)
    (hist : List (OpRecord P V)) (nextReqId : ℕ) (repTag : P → Tag P)
    (opTag : ℕ → Option (Tag P)) (p : P) :
    Option (PendingOp V) → ClientPhase P V → Prop
  | none, .idle => True
  | some pend, .phase1 reqId kind responses _ _ =>
    ∃ hi : pend.opId < hist.length,
      hist[pend.opId].caller = p ∧
      hist[pend.opId].kind = kind ∧
      pend.kind = kind ∧
      hist[pend.opId].status = .pending ∧
      opTag pend.opId = none ∧
      reqId < nextReqId ∧
      responses.card < Fintype.card P - t ∧
      ∀ j (hj : j < hist.length), j ≠ pend.opId → hist[j].caller = p →
        prec hist j pend.opId
  | some pend, .phase2 reqId kind chosenTag _ acks =>
    ∃ hi : pend.opId < hist.length,
      hist[pend.opId].caller = p ∧
      hist[pend.opId].kind = kind ∧
      pend.kind = kind ∧
      hist[pend.opId].status = .pending ∧
      opTag pend.opId = some chosenTag ∧
      reqId < nextReqId ∧
      acks.card < Fintype.card P - t ∧
      (∀ q ∈ acks, chosenTag ≤ repTag q) ∧
      ∀ j (hj : j < hist.length), j ≠ pend.opId → hist[j].caller = p →
        prec hist j pend.opId
  | _, _ => False

/-- Transport `ProcSync` across monotonic updates to `hist`, `nextReqId`, `repTag`, and `opTag`. -/
theorem procSync_transport {P V : Type*} [Fintype P] [LinearOrder P] {t : ℕ}
    {hist hist' : List (OpRecord P V)} {nr₁ nr₂ : ℕ} {rt₁ rt₂ : P → Tag P}
    {opTag₁ opTag₂ : ℕ → Option (Tag P)} {p : P}
    {pend? : Option (PendingOp V)} {ph : ClientPhase P V}
    (hlen : hist.length ≤ hist'.length)
    (hnr : nr₁ ≤ nr₂) (hrt : ∀ q, rt₁ q ≤ rt₂ q)
    (hEntry : ∀ pend (hi : pend.opId < hist.length), pend? = some pend →
      hist[pend.opId].caller = p →
      (hist'[pend.opId]'(lt_of_lt_of_le hi hlen)).caller = p ∧
      (hist'[pend.opId]'(lt_of_lt_of_le hi hlen)).kind = hist[pend.opId].kind ∧
      (hist'[pend.opId]'(lt_of_lt_of_le hi hlen)).status = hist[pend.opId].status ∧
      opTag₂ pend.opId = opTag₁ pend.opId ∧
      ((∀ j (hj : j < hist.length), j ≠ pend.opId → hist[j].caller = p →
          prec hist j pend.opId) →
       ∀ j (hj : j < hist'.length), j ≠ pend.opId → hist'[j].caller = p →
          prec hist' j pend.opId))
    (hps : ProcSync t hist nr₁ rt₁ opTag₁ p pend? ph) :
    ProcSync t hist' nr₂ rt₂ opTag₂ p pend? ph := by
  rcases pend? with _ | pend <;> cases ph
  · exact hps
  · exact hps
  · exact hps
  · exact hps
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hps
    obtain ⟨hc, hk, hs, htag, hpr⟩ := hEntry pend h1 rfl h2
    exact ⟨lt_of_lt_of_le h1 hlen, hc, hk.trans h3, h4, hs.trans h5,
      htag.trans h6, lt_of_lt_of_le h7 hnr, h8, hpr h9⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hps
    obtain ⟨hc, hk, hs, htag, hpr⟩ := hEntry pend h1 rfl h2
    exact ⟨lt_of_lt_of_le h1 hlen, hc, hk.trans h3, h4, hs.trans h5,
      htag.trans h6, lt_of_lt_of_le h7 hnr, h8, fun q hq => (h9 q hq).trans (hrt q), hpr h10⟩

/-- Equation-compiled well-formedness predicate for an in-flight envelope `e` with body `msg`. -/
@[expose] def MsgWF {P V : Type*} [LinearOrder P] (v₀ : V)
    (s : State P (ABDState P V) (ABDMsg P V) V) (opTag : ℕ → Option (Tag P))
    (src dest : P) : ABDMsg P V → Prop
  | .query reqId => reqId < (s.proc src).state.nextReqId
  | .queryResp reqId τ v =>
    reqId < (s.proc dest).state.nextReqId ∧ TagValidVal v₀ s.history opTag τ v
  | .store reqId τ v =>
    reqId < (s.proc src).state.nextReqId ∧ TagValidVal v₀ s.history opTag τ v ∧
    (∀ kind responses bt bv,
      (s.proc src).state.phase = .phase1 reqId kind responses bt bv → False) ∧
    (∀ kind cTag cVal acks,
      (s.proc src).state.phase = .phase2 reqId kind cTag cVal acks → τ = cTag ∧ v = cVal)
  | .ack reqId =>
    reqId < (s.proc dest).state.nextReqId ∧
    (∀ kind responses bt bv,
      (s.proc dest).state.phase = .phase1 reqId kind responses bt bv → False) ∧
    (∀ kind cTag cVal acks,
      (s.proc dest).state.phase = .phase2 reqId kind cTag cVal acks →
        cTag ≤ (s.proc src).state.repTag)

/-- Equation-compiled value-validity predicate for an active `ClientPhase`. -/
@[expose] def PhaseValValid {P V : Type*} (v₀ : V) (hist : List (OpRecord P V))
    (opTag : ℕ → Option (Tag P)) : ClientPhase P V → Prop
  | .idle => True
  | .phase1 _ _ _ bestTag bestVal => TagValidVal v₀ hist opTag bestTag bestVal
  | .phase2 _ _ chosenTag chosenVal _ => TagValidVal v₀ hist opTag chosenTag chosenVal

/-- Equation-compiled tag ordering between a preceding operation (`τ_a`) and a later operation of
kind `OpKind V` (`τ_b`). -/
@[expose] def PrecTagOrder {P V : Type*} [LinearOrder P] (τ_a τ_b : Tag P) : OpKind V → Prop
  | .write _ => τ_a < τ_b
  | .read => τ_a ≤ τ_b

/-- Phase-2 `(chosenTag, chosenVal)` selected by `dest` upon completing Phase 1 with `(bt, bv)`. -/
@[expose] def phase2Choice {P V : Type*} (dest : P) : OpKind V → Tag P → V → Tag P × V
  | .write v, bt, _ => (nextWriteTag bt.seq dest, v)
  | .read, bt, bv => (bt, bv)

/-! ### Global invariant `ABDGood` and basic helpers -/

/-- Global safety invariant for `abdProtocol P V v₀ t` equipped with witness map `opTag` assigning
each completed operation and each Phase-2 pending operation its Phase-2 version tag. -/
structure ABDGood {P V : Type*} [Fintype P] [LinearOrder P] (v₀ : V) (t : ℕ)
    (s : State P (ABDState P V) (ABDMsg P V) V) (opTag : ℕ → Option (Tag P)) : Prop where
  /-- Outside `s.history.length`, `opTag` is `none`. -/
  tag_out : ∀ i, s.history.length ≤ i → opTag i = none
  /-- Step ordering and completion shape of all entries in `s.history`. -/
  hist_wf : ∀ (i : ℕ) (hi : i < s.history.length),
    s.history[i].invStep < s.step ∧
    (∀ r, s.history[i].status.respStep? = some r → s.history[i].invStep ≤ r ∧ r < s.step) ∧
    (∀ r v, s.history[i].status = .doneRead r v →
      s.history[i].kind = .read ∧ (opTag i).isSome = true) ∧
    (∀ r, s.history[i].status = .doneWrite r →
      (∃ w, s.history[i].kind = .write w) ∧ (opTag i).isSome = true) ∧
    (s.history[i].status = .pending →
      (s.proc s.history[i].caller).pending = some ⟨i, s.history[i].kind⟩)
  /-- Invocation steps strictly increase with history index. -/
  inv_mono : ∀ (i j : ℕ) (hij : i < j) (hj : j < s.history.length),
    (s.history[i]'(hij.trans hj)).invStep < s.history[j].invStep
  /-- Synchronization between `(s.proc p).pending`, `(s.proc p).state.phase`, `opTag`, and earlier
  operations of the same caller `p`. -/
  proc_sync : ∀ p : P,
    ProcSync t s.history (s.proc p).state.nextReqId (fun q => (s.proc q).state.repTag)
      opTag p (s.proc p).pending (s.proc p).state.phase
  /-- Request IDs and phase discipline for all in-flight envelopes. -/
  msg_wf : ∀ e ∈ s.msgs, MsgWF v₀ s opTag e.src e.dest e.body
  /-- Every write operation with an assigned tag has a `nextWriteTag` for its caller, and distinct
  writes never share a tag. -/
  write_unique :
    (∀ (i : ℕ) (hi : i < s.history.length) v τ,
      s.history[i].kind = .write v → opTag i = some τ →
      ∃ seq, τ = nextWriteTag seq s.history[i].caller) ∧
    (∀ (i j : ℕ) (hi : i < s.history.length) (hj : j < s.history.length) v₁ v₂ τ,
      s.history[i].kind = .write v₁ → s.history[j].kind = .write v₂ →
      opTag i = some τ → opTag j = some τ → i = j)
  /-- Value validity for replicas, active client phases, and completed reads. -/
  val_valid :
    (∀ q : P, TagValidVal v₀ s.history opTag (s.proc q).state.repTag (s.proc q).state.repVal) ∧
    (∀ p : P, PhaseValValid v₀ s.history opTag (s.proc p).state.phase) ∧
    (∀ (i : ℕ) (hi : i < s.history.length) step r τ,
      s.history[i].status = .doneRead step r → opTag i = some τ →
      TagValidVal v₀ s.history opTag τ r)
  /-- Every completed operation has written/written-back its tag to at least `n - t` replicas. -/
  completed_quorum : ∀ (a : ℕ) (ha : a < s.history.length) τ_a,
    s.history[a].status.isCompleted = true → opTag a = some τ_a →
    ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧
      ∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag
  /-- Every active Phase-1 operation carries a live quorum witness from each operation `a` that
  completed before it was invoked. -/
  prec_phase1 : ∀ (p : P) pend reqId kind responses bestTag bestVal,
    (s.proc p).pending = some pend →
    (s.proc p).state.phase = .phase1 reqId kind responses bestTag bestVal →
    ∀ (a : ℕ) τ_a, prec s.history a pend.opId → opTag a = some τ_a →
    ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧
      (∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag) ∧
      (∀ q ∈ Q, ∀ rTag rVal, ⟨q, p, .queryResp reqId rTag rVal⟩ ∈ s.msgs → τ_a ≤ rTag) ∧
      (∀ q ∈ Q, q ∈ responses → τ_a ≤ bestTag)
  /-- Real-time precedence translates to tag order for all operations with assigned tags. -/
  prec_tag : ∀ (a b : ℕ) (hb : b < s.history.length) τ_a τ_b,
    prec s.history a b → opTag a = some τ_a → opTag b = some τ_b →
    PrecTagOrder τ_a τ_b s.history[b].kind

/-- `ABDGood` holds at the initial configuration `(abdProtocol P V v₀ t).start`. -/
theorem abdGood_start {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P]
    {v₀ : V} {t : ℕ} :
    ABDGood v₀ t (abdProtocol P V v₀ t).start (fun _ => none) where
  tag_out _ _ := rfl
  hist_wf _ hi := by simp [Protocol.start] at hi
  inv_mono _ _ _ hj := by simp [Protocol.start] at hj
  proc_sync _ := trivial
  msg_wf _ he := by simp [Protocol.start, abdProtocol] at he
  write_unique := ⟨fun _ hi => by simp [Protocol.start] at hi,
    fun _ _ hi => by simp [Protocol.start] at hi⟩
  val_valid := ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => trivial,
    fun _ hi => by simp [Protocol.start] at hi⟩
  completed_quorum _ ha := by simp [Protocol.start] at ha
  prec_phase1 _ _ _ _ _ _ _ hp := by simp [Protocol.start] at hp
  prec_tag _ _ hb := by simp [Protocol.start] at hb

/-- Real-time precedence after appending a fresh pending record at `s.step`. -/
theorem abdGood_prec_append {P V : Type*} [Fintype P] [LinearOrder P]
    {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} {v₀ : V} {t : ℕ} (hg : ABDGood v₀ t s opTag)
    (rec' : OpRecord P V) (hinv : rec'.invStep = s.step) (hstat : rec'.status = .pending) :
    (∀ i < s.history.length, ∀ j < s.history.length,
      prec (s.history ++ [rec']) i j ↔ prec s.history i j) ∧
    (∀ a, prec (s.history ++ [rec']) a s.history.length ↔
      ∃ ha : a < s.history.length, s.history[a].status.isCompleted = true) := by
  have hget {x} (hx : x < s.history.length) :
      (s.history ++ [rec'])[x]'(by simp; omega) = s.history[x] := List.getElem_append_left hx
  refine ⟨fun i hi j hj =>
    ⟨fun ⟨_, _, r, hr, hlt⟩ =>
      ⟨hi, hj, r, by simpa [hget hi] using hr, by simpa [hget hj] using hlt⟩,
     fun ⟨_, _, r, hr, hlt⟩ =>
      ⟨by simp; omega, by simp; omega, r, by simpa [hget hi] using hr,
        by simpa [hget hj] using hlt⟩⟩,
    fun a => ⟨fun ⟨ha', _, r, hr, _⟩ => ?_, fun ⟨ha, hcomp⟩ => ?_⟩⟩
  · by_cases ha : a < s.history.length
    · exact ⟨ha, by simp [OpStatus.isCompleted,
        show s.history[a].status.respStep? = some r from by simpa [hget ha] using hr]⟩
    · simp only [List.length_append, List.length_singleton] at ha'
      obtain rfl : a = s.history.length := by omega
      simp [hstat, OpStatus.respStep?] at hr
  · cases hrs : s.history[a].status.respStep? with
    | none => simp [OpStatus.isCompleted, hrs] at hcomp
    | some r =>
      exact ⟨by simp; omega, by simp, r, by simpa [hget ha] using hrs,
        by simp [hinv, ((hg.hist_wf a ha).2.1 r hrs).2]⟩

/-- Any index carrying a tag in `opTag` lies within `s.history.length`. -/
private theorem ABDGood.lt_length_of_opTag_some {P V : Type*} [Fintype P] [LinearOrder P]
    {v₀ : V} {t : ℕ} {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {i : ℕ} {τ : Tag P} (hτ : opTag i = some τ) : i < s.history.length :=
  Nat.lt_of_not_ge fun hge => nomatch (hg.tag_out i hge).symm.trans hτ

/-- Metadata of an active pending operation at process `p` under `ABDGood`. -/
theorem ABDGood.pending_info {P V : Type*} [Fintype P] [LinearOrder P]
    {v₀ : V} {t : ℕ} {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {p : P} {pend : PendingOp V} (hp : (s.proc p).pending = some pend) :
    ∃ hi : pend.opId < s.history.length,
      s.history[pend.opId].caller = p ∧
      s.history[pend.opId].kind = pend.kind ∧
      s.history[pend.opId].status = .pending := by
  have hps := hg.proc_sync p
  rw [hp] at hps
  cases hph : (s.proc p).state.phase <;> rw [hph] at hps
  · exact False.elim hps
  · exact ⟨hps.1, hps.2.1, hps.2.2.1.trans hps.2.2.2.1.symm, hps.2.2.2.2.1⟩
  · exact ⟨hps.1, hps.2.1, hps.2.2.1.trans hps.2.2.2.1.symm, hps.2.2.2.2.1⟩

/-- Any process whose `phase` is not `.idle` has an active pending operation. -/
theorem ABDGood.pending_of_phase_ne_idle {P V : Type*} [Fintype P] [LinearOrder P]
    {v₀ : V} {t : ℕ} {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag) (p : P)
    (hne : (s.proc p).state.phase ≠ .idle) :
    ∃ pend, (s.proc p).pending = some pend := by
  have hps := hg.proc_sync p
  cases hp : (s.proc p).pending with
  | none =>
    rw [hp] at hps
    cases hph : (s.proc p).state.phase <;> rw [hph] at hps hne
    exacts [absurd rfl hne, hps.elim, hps.elim]
  | some pend => exact ⟨pend, rfl⟩

/-- Updating `actor` with a non-decreasing `repTag` preserves `repTag` monotonicity pointwise. -/
theorem update_proc_repTag_le {P V : Type*} [DecidableEq P] [LinearOrder P]
    (proc : P → ProcState (ABDState P V) V) {actor : P}
    {nextSt : ABDState P V} {newPend : Option (PendingOp V)}
    (hle : (proc actor).state.repTag ≤ nextSt.repTag) (q : P) :
    (proc q).state.repTag ≤ (Function.update proc actor ⟨nextSt, newPend⟩ q).state.repTag := by
  rcases eq_or_ne q actor with rfl | hq
  · simpa using hle
  · simp [hq]

/-- `onRecv` preserves `repTag` monotonicity. -/
theorem repTag_le_of_onRecv_eq {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P]
    {v₀ : V} {t : ℕ}
    {dest : P} {st nextSt : ABDState P V} {src : P} {body : ABDMsg P V}
    {outMsgs : Multiset (P × ABDMsg P V)} {resp : Option (OpResp V)}
    (hout : (abdProtocol P V v₀ t).onRecv dest st src body = ⟨nextSt, outMsgs, resp⟩) :
    st.repTag ≤ nextSt.repTag := by
  have hns : (abdOnRecv t dest st src body).nextState = nextSt := congrArg StepOut.nextState hout
  exact hns ▸ abdOnRecv_repTag_mono t dest st src body

/-- Preserve `prec_phase1` for a process whose local phase is unchanged across a step emitting
`outMsgs` from `actor`. -/
theorem prec_phase1_step_of_old {P V : Type*} [Fintype P] [LinearOrder P]
    {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag)
    {actor : P} {baseMsgs : Multiset (Envelope P (ABDMsg P V))}
    {outMsgs : Multiset (P × ABDMsg P V)}
    (hbase_sub : ∀ m ∈ baseMsgs, m ∈ s.msgs)
    (hout_qresp : ∀ dest' reqId rTag rVal,
      (dest', .queryResp reqId rTag rVal) ∈ outMsgs → (s.proc actor).state.repTag ≤ rTag)
    {p : P} {pnd : PendingOp V} {reqId : ℕ} {knd : OpKind V}
    {resp' : Finset P} {bt' : Tag P} {bv' : V}
    (hp1 : (s.proc p).pending = some pnd)
    (hp2 : (s.proc p).state.phase = .phase1 reqId knd resp' bt' bv')
    {a : ℕ} {τ_a : Tag P} (hpr : prec s.history a pnd.opId) (hτ_old : opTag a = some τ_a) :
    ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧
      (∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag) ∧
      (∀ q ∈ Q, ∀ rTag rVal,
        ⟨q, p, .queryResp reqId rTag rVal⟩ ∈
          baseMsgs + outMsgs.map (tagSender actor) → τ_a ≤ rTag) ∧
      (∀ q ∈ Q, q ∈ resp' → τ_a ≤ bt') := by
  obtain ⟨Q, hQc, hQr, hQm, hQresp⟩ :=
    hg.prec_phase1 p pnd reqId knd resp' bt' bv' hp1 hp2 a τ_a hpr hτ_old
  refine ⟨Q, hQc, hQr, fun q hq rt rv hm => ?_, hQresp⟩
  rcases Multiset.mem_add.mp hm with hm_old | hm_new
  · exact hQm q hq rt rv (hbase_sub _ hm_old)
  · obtain ⟨⟨dest', body'⟩, hpm, heq⟩ := Multiset.mem_map.mp hm_new
    injection heq with hsrc _ hbody
    subst hsrc hbody
    exact (hQr actor hq).trans (hout_qresp dest' reqId rt rv hpm)

/-! ### Bundled step-delta records and unified `abdGood_step` frame -/

/-- Bundled history and `opTag` delta obligations for advancing `ABDGood` across a single
transition at `actor`. Construct via `HistDelta.unchanged`, `HistDelta.appendPending`,
`HistDelta.updateTag`, or `HistDelta.complete`. -/
structure HistDelta {P V : Type*} [Fintype P] [LinearOrder P]
    (v₀ : V) (t : ℕ) (s : State P (ABDState P V) (ABDMsg P V) V)
    (opTag : ℕ → Option (Tag P)) (actor : P) (newPend : Option (PendingOp V))
    (hist' : List (OpRecord P V)) (opTag' : ℕ → Option (Tag P)) : Prop where
  /-- History length never shrinks. -/
  len_le : s.history.length ≤ hist'.length
  /-- History length grows by at most one entry. -/
  len_ub : hist'.length ≤ s.history.length + 1
  /-- Existing history entries preserve `caller`, `kind`, and `invStep`. -/
  meta_eq : ∀ (i : ℕ) (hi : i < s.history.length),
    (hist'[i]'(lt_of_lt_of_le hi len_le)).caller = (s.history[i]'hi).caller ∧
    (hist'[i]'(lt_of_lt_of_le hi len_le)).kind = (s.history[i]'hi).kind ∧
    (hist'[i]'(lt_of_lt_of_le hi len_le)).invStep = (s.history[i]'hi).invStep
  /-- Entries owned by callers other than `actor` keep both their record and their `opTag`. -/
  other_entry : ∀ (i : ℕ) (hi : i < s.history.length), (s.history[i]'hi).caller ≠ actor →
    hist'[i]'(lt_of_lt_of_le hi len_le) = (s.history[i]'hi) ∧ opTag' i = opTag i
  /-- Any appended entry at `j ≥ s.history.length` is a fresh pending invocation of `actor`. -/
  new_entry : ∀ (j : ℕ) (hj : j < hist'.length), s.history.length ≤ j →
    (hist'[j]'hj) = ⟨actor, (hist'[j]'hj).kind, s.step, .pending⟩ ∧
      newPend = some ⟨j, (hist'[j]'hj).kind⟩
  /-- Real-time precedence on existing entries is unchanged. -/
  prec_old : ∀ i < s.history.length, ∀ j < s.history.length,
    prec hist' i j ↔ prec s.history i j
  /-- `opTag'` remains `none` outside `hist'.length`. -/
  tag_out : ∀ i, hist'.length ≤ i → opTag' i = none
  /-- Every tagged index in `opTag'` was already in `s.history`. -/
  tag_lt : ∀ i τ, opTag' i = some τ → i < s.history.length
  /-- Existing tags in `opTag` are preserved by `opTag'`. -/
  tag_pres : ∀ i τ, opTag i = some τ → opTag' i = some τ
  /-- Only previously pending operations may acquire a new tag. -/
  tag_new_pending : ∀ (i : ℕ) (hi : i < s.history.length) τ,
    opTag i = none → opTag' i = some τ → (s.history[i]'hi).status = .pending
  /-- If `actor`'s existing pending operation remains pending in `hist'`, `newPend` keeps it. -/
  pnd_keep : ∀ (i : ℕ) (hi : i < s.history.length),
    (hist'[i]'(lt_of_lt_of_le hi len_le)).status = .pending →
    (s.proc actor).pending = some ⟨i, (s.history[i]'hi).kind⟩ →
    newPend = some ⟨i, (s.history[i]'hi).kind⟩
  /-- Any modified existing record is a completion matching `matchCompletion` at `s.step`. -/
  status_complete : ∀ (i : ℕ) (hi : i < s.history.length),
    hist'[i]'(lt_of_lt_of_le hi len_le) ≠ (s.history[i]'hi) →
    (opTag' i).isSome = true ∧
      ∃ resp, matchCompletion (s.history[i]'hi).kind resp s.step =
        some (hist'[i]'(lt_of_lt_of_le hi len_le)).status
  /-- Freshly assigned write tags carry `nextWriteTag`, are distinct from old write tags, and at
  most one index acquires a new tag per step. -/
  new_write_tag : ∀ (i : ℕ) (hi : i < hist'.length) v τ,
    opTag i = none → opTag' i = some τ → (hist'[i]'hi).kind = .write v →
    (∃ seq, τ = nextWriteTag seq (hist'[i]'hi).caller) ∧
    (∀ (j : ℕ) (hj : j < s.history.length) vj,
      (s.history[j]'hj).kind = .write vj → opTag j ≠ some τ) ∧
    (∀ (j : ℕ) (_hj : j < hist'.length) τ',
      opTag j = none → opTag' j = some τ' → j = i)
  /-- Newly completed reads return a valid value for their tag. -/
  new_read_val : ∀ (i : ℕ) (hi0 : i < s.history.length) stp r τ,
    (hist'[i]'(lt_of_lt_of_le hi0 len_le)).status = .doneRead stp r →
    (hist'[i]'(lt_of_lt_of_le hi0 len_le)).status ≠ (s.history[i]'hi0).status →
    opTag' i = some τ → TagValidVal v₀ hist' opTag' τ r
  /-- Newly completed operations have a replica quorum at or above their tag. -/
  new_comp_quorum : ∀ (a : ℕ) (ha0 : a < s.history.length) τ_a,
    (hist'[a]'(lt_of_lt_of_le ha0 len_le)).status.isCompleted = true →
    (s.history[a]'ha0).status.isCompleted ≠ true →
    opTag' a = some τ_a →
    ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧ ∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag
  /-- Freshly tagged operations satisfy `PrecTagOrder` with respect to preceding operations. -/
  new_prec_tag : ∀ (a b : ℕ) (hb : b < s.history.length) τ_a τ_b,
    prec s.history a b → opTag a = some τ_a → opTag b = none → opTag' b = some τ_b →
    PrecTagOrder τ_a τ_b (s.history[b]'hb).kind

/-- Bundled local-state and outgoing-message delta obligations at `actor` for `abdGood_step`. -/
structure ActorDelta {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P]
    (v₀ : V) (t : ℕ) (s : State P (ABDState P V) (ABDMsg P V) V)
    (actor : P) (nextSt : ABDState P V) (newPend : Option (PendingOp V))
    (baseMsgs : Multiset (Envelope P (ABDMsg P V)))
    (outMsgs : Multiset (P × ABDMsg P V))
    (hist' : List (OpRecord P V)) (opTag' : ℕ → Option (Tag P)) : Prop where
  /-- `actor`'s `repTag` does not decrease. -/
  rep_actor : (s.proc actor).state.repTag ≤ nextSt.repTag
  /-- Retained network messages come from `s.msgs`. -/
  base_sub : ∀ m ∈ baseMsgs, m ∈ s.msgs
  /-- Any emitted `.queryResp` reports a tag at least `actor`'s old `repTag`. -/
  out_qresp : ∀ dest' reqId rTag rVal,
    (dest', .queryResp reqId rTag rVal) ∈ outMsgs → (s.proc actor).state.repTag ≤ rTag
  /-- `ProcSync` holds for `actor` in the post-state. -/
  ps_actor : ProcSync t hist' nextSt.nextReqId
    (fun q => (Function.update s.proc actor ⟨nextSt, newPend⟩ q).state.repTag)
    opTag' actor newPend nextSt.phase
  /-- `actor`'s `nextReqId` does not decrease. -/
  next_actor : (s.proc actor).state.nextReqId ≤ nextSt.nextReqId
  /-- `actor` does not re-enter `.phase1` for an old `reqId` it had already left. -/
  p1_actor : ∀ reqId, reqId < (s.proc actor).state.nextReqId →
    (∀ knd resp bt bv, (s.proc actor).state.phase = .phase1 reqId knd resp bt bv → False) →
    ∀ knd resp bt bv, nextSt.phase = .phase1 reqId knd resp bt bv → False
  /-- `actor` does not enter `.phase2` for an old `reqId` unless it was already in `.phase2` with
  the same `(kind, chosenTag, chosenVal)` (or previously in `.phase1`). -/
  p2_actor : ∀ reqId, reqId < (s.proc actor).state.nextReqId →
    (∀ knd resp bt bv, (s.proc actor).state.phase = .phase1 reqId knd resp bt bv → False) →
    ∀ knd cTag cVal acks, nextSt.phase = .phase2 reqId knd cTag cVal acks →
      ∃ acks₀, (s.proc actor).state.phase = .phase2 reqId knd cTag cVal acks₀
  /-- Every newly emitted message satisfies `MsgWF` in the post-state. -/
  out_wf : ∀ pm ∈ outMsgs,
    MsgWF v₀
      { msgs := baseMsgs + outMsgs.map (tagSender actor)
        proc := Function.update s.proc actor ⟨nextSt, newPend⟩
        history := hist'
        step := s.step + 1 }
      opTag' actor pm.1 pm.2
  /-- `actor`'s updated replica `(repTag, repVal)` satisfies `TagValidVal`. -/
  rep_val_actor : TagValidVal v₀ hist' opTag' nextSt.repTag nextSt.repVal
  /-- `actor`'s updated client phase satisfies `PhaseValValid`. -/
  phase_val_actor : PhaseValValid v₀ hist' opTag' nextSt.phase
  /-- If `actor` is in `.phase1` after the step, `prec_phase1` holds for `actor`. -/
  p1_actor_prec : ∀ pend reqId knd resp' bt' bv',
    newPend = some pend →
    nextSt.phase = .phase1 reqId knd resp' bt' bv' →
    ∀ a τ_a, prec hist' a pend.opId → opTag' a = some τ_a →
    ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧
      (∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag) ∧
      (∀ q ∈ Q, ∀ rTag rVal,
        ⟨q, actor, .queryResp reqId rTag rVal⟩ ∈
          baseMsgs + outMsgs.map (tagSender actor) → τ_a ≤ rTag) ∧
      (∀ q ∈ Q, q ∈ resp' → τ_a ≤ bt')

section DeltaLemmas

variable {P V : Type*} [Fintype P] [LinearOrder P]
  {v₀ : V} {t : ℕ} {s : State P (ABDState P V) (ABDMsg P V) V}
  {opTag opTag' : ℕ → Option (Tag P)}
  {actor : P} {newPend : Option (PendingOp V)} {hist' : List (OpRecord P V)}

/-- Trivial `HistDelta` when `history`, `opTag`, and `actor`'s `pending` field are unchanged. -/
theorem HistDelta.unchanged (hg : ABDGood v₀ t s opTag) (actor : P) :
    HistDelta v₀ t s opTag actor (s.proc actor).pending s.history opTag where
  len_le := le_rfl
  len_ub := Nat.le_succ _
  meta_eq _ _ := ⟨rfl, rfl, rfl⟩
  other_entry _ _ _ := ⟨rfl, rfl⟩
  new_entry _ hj hge := absurd (lt_of_lt_of_le hj hge) (lt_irrefl _)
  prec_old _ _ _ _ := Iff.rfl
  tag_out := hg.tag_out
  tag_lt _ _ := hg.lt_length_of_opTag_some
  tag_pres _ _ h := h
  tag_new_pending _ _ _ h0 h1 := nomatch h0.symm.trans h1
  pnd_keep _ _ _ h := h
  status_complete _ _ hne := absurd rfl hne
  new_write_tag _ _ _ _ h0 h1 := nomatch h0.symm.trans h1
  new_read_val _ _ _ _ _ _ hne := absurd rfl hne
  new_comp_quorum _ _ _ hc hne := absurd hc hne
  new_prec_tag _ _ _ _ _ _ _ h0 h1 := nomatch h0.symm.trans h1

/-- `HistDelta` for appending a fresh pending invocation record when `caller` was idle. -/
theorem HistDelta.appendPending (hg : ABDGood v₀ t s opTag) (caller : P) (kind : OpKind V)
    (hpend_none : (s.proc caller).pending = none) :
    HistDelta v₀ t s opTag caller (some ⟨s.history.length, kind⟩)
      (s.history ++ [⟨caller, kind, s.step, .pending⟩]) opTag where
  len_le := by simp
  len_ub := by simp
  meta_eq i hi := by simp [List.getElem_append_left hi]
  other_entry i hi _ := ⟨List.getElem_append_left hi, rfl⟩
  new_entry j hj hge := by
    simp only [List.length_append, List.length_singleton] at hj
    obtain rfl : j = s.history.length := by omega
    simp
  prec_old := (abdGood_prec_append hg ⟨caller, kind, s.step, .pending⟩ rfl rfl).1
  tag_out i hi := hg.tag_out i (Nat.le_trans (by simp) hi)
  tag_lt _ _ := hg.lt_length_of_opTag_some
  tag_pres _ _ h := h
  tag_new_pending _ _ _ h0 h1 := nomatch h0.symm.trans h1
  pnd_keep _ _ _ hp := nomatch hpend_none.symm.trans hp
  status_complete i hi hne := absurd (List.getElem_append_left hi) hne
  new_write_tag _ _ _ _ h0 h1 := nomatch h0.symm.trans h1
  new_read_val i hi0 _ _ _ _ hne := absurd (by simp [List.getElem_append_left hi0]) hne
  new_comp_quorum a ha0 _ hc hne :=
    absurd (by simpa [List.getElem_append_left ha0] using hc) hne
  new_prec_tag _ _ _ _ _ _ _ h0 h1 := nomatch h0.symm.trans h1

/-- `HistDelta` for assigning `chosenTag` to `actor`'s pending operation `pend` upon entering
Phase 2 (leaving `history` and `pending` unchanged). -/
theorem HistDelta.updateTag (hg : ABDGood v₀ t s opTag) (actor : P) (pend : PendingOp V)
    (hi_pend : pend.opId < s.history.length) (hc_pend : s.history[pend.opId].caller = actor)
    (hst_pend : s.history[pend.opId].status = .pending) (htag_pend : opTag pend.opId = none)
    (chosenTag : Tag P)
    (hnew_write : ∀ v, s.history[pend.opId].kind = .write v →
      (∃ seq, chosenTag = nextWriteTag seq actor) ∧
      ∀ (j : ℕ) (hj : j < s.history.length) vj,
        s.history[j].kind = .write vj → opTag j ≠ some chosenTag)
    (hnew_prec : ∀ a τ_a, prec s.history a pend.opId → opTag a = some τ_a →
      PrecTagOrder τ_a chosenTag s.history[pend.opId].kind) :
    HistDelta v₀ t s opTag actor (s.proc actor).pending s.history
      (Function.update opTag pend.opId (some chosenTag)) := by
  have heq_new {i τ} (h0 : opTag i = none)
      (h1 : Function.update opTag pend.opId (some chosenTag) i = some τ) :
      i = pend.opId ∧ τ = chosenTag :=
    (eq_or_ne i pend.opId).elim
      (fun h => ⟨h, by simpa [h] using h1.symm⟩)
      (fun h => nomatch ((Function.update_of_ne h _ opTag).symm.trans h1).symm.trans h0)
  exact
    { len_le := le_rfl
      len_ub := Nat.le_succ _
      meta_eq := fun _ _ => ⟨rfl, rfl, rfl⟩
      other_entry := fun i _ hne =>
        ⟨rfl, Function.update_of_ne (fun (h : i = pend.opId) => hne (h.symm ▸ hc_pend)) _ opTag⟩
      new_entry := fun _ hj hge => absurd (lt_of_lt_of_le hj hge) (lt_irrefl _)
      prec_old := fun _ _ _ _ => Iff.rfl
      tag_out := fun i hi => (Function.update_of_ne (by omega) _ opTag).trans (hg.tag_out i hi)
      tag_lt := fun i τ hτ =>
        (eq_or_ne i pend.opId).elim (· ▸ hi_pend) fun hip =>
          hg.lt_length_of_opTag_some (by simpa [hip] using hτ)
      tag_pres := fun i τ hτ =>
        (Function.update_of_ne
          (fun heq => nomatch (heq ▸ htag_pend).symm.trans hτ) _ opTag).trans hτ
      tag_new_pending := fun i _ _ h0 h1 => (heq_new h0 h1).1 ▸ hst_pend
      pnd_keep := fun _ _ _ h => h
      status_complete := fun _ _ hne => absurd rfl hne
      new_write_tag := fun i _ v τ h0 h1 hk => by
        obtain ⟨rfl, rfl⟩ := heq_new h0 h1
        obtain ⟨hseq, huniq⟩ := hnew_write v hk
        exact ⟨hc_pend.symm ▸ hseq, huniq, fun _ _ _ hj0 hj1 => (heq_new hj0 hj1).1⟩
      new_read_val := fun _ _ _ _ _ _ hne => absurd rfl hne
      new_comp_quorum := fun _ _ _ hc hne => absurd hc hne
      new_prec_tag := fun a b _ τ_a τ_b hpr hτ_a hb0 hb1 => by
        obtain ⟨rfl, rfl⟩ := heq_new hb0 hb1
        exact hnew_prec a τ_a hpr hτ_a }

/-- `HistDelta` for completing `actor`'s pending operation `pend` with status `stDone` at `s.step`
(clearing `actor`'s `pending` field and keeping `opTag` unchanged). -/
theorem HistDelta.complete (hg : ABDGood v₀ t s opTag) (actor : P) (pend : PendingOp V)
    (hp_dest : (s.proc actor).pending = some pend)
    (hi_pend : pend.opId < s.history.length) (hc_pend : s.history[pend.opId].caller = actor)
    (hk_pend : s.history[pend.opId].kind = pend.kind)
    (hst_pend : s.history[pend.opId].status = .pending)
    {chosenTag : Tag P} (htag_pend : opTag pend.opId = some chosenTag)
    (outResp : OpResp V) (stDone : OpStatus V)
    (hmatch_comp : matchCompletion pend.kind (some outResp) s.step = some stDone)
    (hst_resp : stDone.respStep? = some s.step)
    (hst_not_pend : stDone ≠ .pending)
    (hread_val : ∀ stp r, stDone = .doneRead stp r → TagValidVal v₀ s.history opTag chosenTag r)
    (hcomp_quorum : ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧
      ∀ q ∈ Q, chosenTag ≤ (s.proc q).state.repTag) :
    HistDelta v₀ t s opTag actor none
      (s.history.set pend.opId { s.history[pend.opId] with status := stDone }) opTag := by
  set hist' := s.history.set pend.opId { s.history[pend.opId] with status := stDone }
  have hlen_eq : hist'.length = s.history.length := List.length_set
  have hmeta (i : ℕ) (hi : i < s.history.length) :
      (hist'[i]'(hlen_eq.symm ▸ hi)).caller = s.history[i].caller ∧
      (hist'[i]'(hlen_eq.symm ▸ hi)).kind = s.history[i].kind ∧
      (hist'[i]'(hlen_eq.symm ▸ hi)).invStep = s.history[i].invStep := by
    rcases eq_or_ne i pend.opId with rfl | hip
    · simp [hist']
    · simp [hist', List.getElem_set_ne (Ne.symm hip)]
  have hop_eq {i : ℕ} (hi : i < s.history.length)
      (hne : hist'[i]'(hlen_eq.symm ▸ hi) ≠ s.history[i]) : i = pend.opId :=
    Classical.byContradiction fun hne_i =>
      hne (by simp [hist', List.getElem_set_ne (Ne.symm hne_i)])
  refine
    { len_le := hlen_eq.symm.le
      len_ub := hlen_eq ▸ Nat.le_succ _
      meta_eq := hmeta
      other_entry := fun i _ hne =>
        ⟨by simp [hist', List.getElem_set_ne (show pend.opId ≠ i from fun h => hne (h ▸ hc_pend))],
          rfl⟩
      new_entry := fun _ hj hge => absurd (lt_of_lt_of_le (hlen_eq ▸ hj) hge) (lt_irrefl _)
      prec_old := fun a ha b hb =>
        ⟨fun ⟨_, _, r, hr, hlt⟩ => by
          rw [(hmeta b hb).2.2] at hlt
          rcases eq_or_ne a pend.opId with rfl | hak
          · simp only [hist', List.getElem_set_self, hst_resp, Option.some.injEq] at hr
            exact False.elim (Nat.lt_asymm (hr ▸ hlt) (hg.hist_wf b hb).1)
          · exact ⟨ha, hb, r, by simpa [hist', List.getElem_set_ne (Ne.symm hak)] using hr, hlt⟩,
         fun ⟨_, _, r, hr, hlt⟩ => by
          have hak : a ≠ pend.opId := fun h => by simp [h, hst_pend, OpStatus.respStep?] at hr
          exact ⟨hlen_eq.symm ▸ ha, hlen_eq.symm ▸ hb, r,
            by simpa [hist', List.getElem_set_ne (Ne.symm hak)] using hr,
            (hmeta b hb).2.2.symm ▸ hlt⟩⟩
      tag_out := fun i hi => hg.tag_out i (hlen_eq ▸ hi)
      tag_lt := fun _ _ => hg.lt_length_of_opTag_some
      tag_pres := fun _ _ h => h
      tag_new_pending := fun _ _ _ h0 h1 => nomatch h0.symm.trans h1
      pnd_keep := fun i _ hpend_i hp0 => by
        obtain rfl : pend.opId = i :=
          congrArg PendingOp.opId (Option.some.inj (hp_dest.symm.trans hp0))
        exact absurd (by simpa [hist'] using hpend_i) hst_not_pend
      status_complete := fun i hi hne => by
        obtain rfl := hop_eq hi hne
        exact ⟨by simp [htag_pend], some outResp, by simpa [hist', hk_pend] using hmatch_comp⟩
      new_write_tag := fun _ _ _ _ h0 h1 => nomatch h0.symm.trans h1
      new_read_val := fun i hi stp r τ hst hne hτ => by
        obtain rfl := hop_eq hi fun heq => hne (congrArg OpRecord.status heq)
        obtain rfl : chosenTag = τ := Option.some.inj (htag_pend.symm.trans hτ)
        exact tagValidVal_mono hlen_eq.symm.le (fun j hj _ h => ⟨(hmeta j hj).2.1, h⟩)
          (hread_val stp r (by simpa [hist'] using hst))
      new_comp_quorum := fun a ha τ_a hcomp hne hτ => by
        obtain rfl := hop_eq ha fun heq => hne (by simpa [heq] using hcomp)
        exact Option.some.inj (htag_pend.symm.trans hτ) ▸ hcomp_quorum
      new_prec_tag := fun _ _ _ _ _ _ _ h0 h1 => nomatch h0.symm.trans h1 }

private theorem HistDelta.some_pres (hd : HistDelta v₀ t s opTag actor newPend hist' opTag')
    (i : ℕ) (hs : (opTag i).isSome = true) : (opTag' i).isSome = true :=
  let ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  Option.isSome_iff_exists.mpr ⟨τ, hd.tag_pres i τ hτ⟩

/-- Lift `kind` and assigned `opTag` entries across a `HistDelta` for `tagValidVal_mono`. -/
theorem HistDelta.tv_pres (hd : HistDelta v₀ t s opTag actor newPend hist' opTag')
    (i : ℕ) (hi : i < s.history.length) (τ : Tag P) (hτ : opTag i = some τ) :
    (hist'[i]'(lt_of_lt_of_le hi hd.len_le)).kind = s.history[i].kind ∧ opTag' i = some τ :=
  ⟨(hd.meta_eq i hi).2.1, hd.tag_pres i τ hτ⟩

private theorem HistDelta.tag_cases (hd : HistDelta v₀ t s opTag actor newPend hist' opTag')
    (i : ℕ) (τ : Tag P) (hτ : opTag' i = some τ) : opTag i = none ∨ opTag i = some τ :=
  match ho : opTag i with
  | none => Or.inl rfl
  | some τ₀ => Or.inr (by rw [← hd.tag_pres i τ₀ ho, hτ])

private theorem HistDelta.tag_not_pend (hd : HistDelta v₀ t s opTag actor newPend hist' opTag')
    (i : ℕ) (hi : i < s.history.length) (τ : Tag P)
    (hnp : s.history[i].status ≠ .pending) (hτ' : opTag' i = some τ) : opTag i = some τ :=
  (hd.tag_cases i τ hτ').resolve_left fun ho => hnp (hd.tag_new_pending i hi τ ho hτ')

private theorem HistDelta.tag_of_prec (hd : HistDelta v₀ t s opTag actor newPend hist' opTag')
    {a b : ℕ} {τ_a : Tag P} (ha0 : a < s.history.length) (hpr0 : prec s.history a b)
    (hτ' : opTag' a = some τ_a) : opTag a = some τ_a :=
  hd.tag_not_pend a ha0 τ_a (fun hp => by
    obtain ⟨_, _, _, hrs, _⟩ := hpr0
    simp [hp, OpStatus.respStep?] at hrs) hτ'

/-- Unified `ABDGood` transition frame lemma across client invocations, Phase-1/Phase-2 transitions,
completions, and replica deliveries at `actor`, taking a bundled `HistDelta` and `ActorDelta`. -/
theorem abdGood_step [DecidableEq P]
    {nextSt : ABDState P V}
    {baseMsgs : Multiset (Envelope P (ABDMsg P V))}
    {outMsgs : Multiset (P × ABDMsg P V)}
    (hg : ABDGood v₀ t s opTag)
    (hd : HistDelta v₀ t s opTag actor newPend hist' opTag')
    (ad : ActorDelta v₀ t s actor nextSt newPend baseMsgs outMsgs hist' opTag') :
    ABDGood v₀ t
      { msgs := baseMsgs + outMsgs.map (tagSender actor)
        proc := Function.update s.proc actor ⟨nextSt, newPend⟩
        history := hist'
        step := s.step + 1 } opTag' := by
  set proc' := Function.update s.proc actor ⟨nextSt, newPend⟩
  have hrep_le := update_proc_repTag_le s.proc (newPend := newPend) ad.rep_actor
  refine
    { tag_out := hd.tag_out
      hist_wf := fun i hi => by
        by_cases hi0 : i < s.history.length
        · by_cases hget : hist'[i] = s.history[i]
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hg.hist_wf i hi0
            exact ⟨hget ▸ Nat.lt_succ_of_lt h1,
              fun r hr => ⟨hget ▸ (h2 r (hget ▸ hr)).1, Nat.lt_succ_of_lt (h2 r (hget ▸ hr)).2⟩,
              fun r v hr => ⟨hget ▸ (h3 r v (hget ▸ hr)).1, hd.some_pres i (h3 r v (hget ▸ hr)).2⟩,
              fun r hr => ⟨hget ▸ (h4 r (hget ▸ hr)).1, hd.some_pres i (h4 r (hget ▸ hr)).2⟩,
              fun hp => (eq_or_ne s.history[i].caller actor).elim
                (fun hc => by
                  simpa [hget, proc', hc] using hd.pnd_keep i hi0 hp (hc ▸ h5 (hget ▸ hp)))
                (fun hc => by simpa [hget, proc', hc] using h5 (hget ▸ hp))⟩
          · obtain ⟨hsome_i, resp, hm⟩ := hd.status_complete i hi0 hget
            have h1 := (hg.hist_wf i hi0).1
            rw [(hd.meta_eq i hi0).2.2, (hd.meta_eq i hi0).2.1]
            cases hki : s.history[i].kind <;> rcases resp with _ | (_ | _) <;>
              simp only [hki, matchCompletion, Option.some.injEq, reduceCtorEq] at hm <;>
              rw [← hm] <;> simp [OpStatus.respStep?, Nat.lt_succ_of_lt h1, h1.le, hsome_i]
        · obtain ⟨hrec, hnp⟩ := hd.new_entry i hi (Nat.le_of_not_lt hi0)
          rw [congrArg OpRecord.invStep hrec, congrArg OpRecord.status hrec,
            congrArg OpRecord.caller hrec]
          exact ⟨Nat.lt_succ_self _, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ ⟨⟩,
            fun _ => by simp [proc', hnp]⟩
      inv_mono := fun i j hij hj => by
        by_cases hjl : j < s.history.length
        · rw [(hd.meta_eq i (hij.trans hjl)).2.2, (hd.meta_eq j hjl).2.2]
          exact hg.inv_mono i j hij hjl
        · have hi_lt : i < s.history.length :=
            Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ (lt_of_lt_of_le hj hd.len_ub))
          rw [(hd.meta_eq i hi_lt).2.2,
            congrArg OpRecord.invStep (hd.new_entry j hj (Nat.le_of_not_lt hjl)).1]
          exact (hg.hist_wf i hi_lt).1
      proc_sync := fun p => by
        rcases eq_or_ne p actor with rfl | hp
        · simpa [proc'] using ad.ps_actor
        · simp only [proc', Function.update_of_ne hp]
          refine procSync_transport hd.len_le le_rfl hrep_le (fun pend hi _ hc => ?_)
            (hg.proc_sync p)
          obtain ⟨hget, htag_eq⟩ := hd.other_entry pend.opId hi (hc ▸ hp)
          refine ⟨hget ▸ hc, congrArg OpRecord.kind hget, congrArg OpRecord.status hget, htag_eq,
            fun hprev j hj hjne hjc => ?_⟩
          by_cases hjl : j < s.history.length
          · exact (hd.prec_old j hjl pend.opId hi).mpr
              (hprev j hjl hjne ((hd.meta_eq j hjl).1 ▸ hjc))
          · exact absurd (hjc.symm.trans
              (congrArg OpRecord.caller (hd.new_entry j hj (Nat.le_of_not_lt hjl)).1)) hp
      msg_wf := fun m hm => by
        have hnext_le (p : P) : (s.proc p).state.nextReqId ≤ (proc' p).state.nextReqId := by
          rcases eq_or_ne p actor with rfl | hp <;> simp [proc', ad.next_actor, *]
        have hp1_back (p : P) {rId} (hreq : rId < (s.proc p).state.nextReqId)
            (hp1 : ∀ k r b v, (s.proc p).state.phase = .phase1 rId k r b v → False) k r b v
            (hph' : (proc' p).state.phase = .phase1 rId k r b v) : False :=
          (eq_or_ne p actor).elim
            (fun e => ad.p1_actor rId (e ▸ hreq) (e ▸ hp1) k r b v (by simpa [proc', e] using hph'))
            (fun e => hp1 k r b v (by simpa [proc', e] using hph'))
        have hp2_back (p : P) {rId} (hreq : rId < (s.proc p).state.nextReqId)
            (hp1 : ∀ k r b v, (s.proc p).state.phase = .phase1 rId k r b v → False) k cT cV a
            (hph' : (proc' p).state.phase = .phase2 rId k cT cV a) :
            ∃ a₀, (s.proc p).state.phase = .phase2 rId k cT cV a₀ :=
          (eq_or_ne p actor).elim
            (fun e => e.symm ▸ ad.p2_actor rId (e ▸ hreq) (e ▸ hp1) k cT cV a
              (by simpa [proc', e] using hph'))
            (fun e => ⟨a, by simpa [proc', e] using hph'⟩)
        rcases Multiset.mem_add.mp hm with hm_old | hm_new
        · have hw := hg.msg_wf m (ad.base_sub m hm_old)
          rcases m with ⟨src, dest, reqId | ⟨reqId, τ, v⟩ | ⟨reqId, τ, v⟩ | reqId⟩
          · exact lt_of_lt_of_le hw (hnext_le src)
          · exact ⟨lt_of_lt_of_le hw.1 (hnext_le dest), tagValidVal_mono hd.len_le hd.tv_pres hw.2⟩
          · exact ⟨lt_of_lt_of_le hw.1 (hnext_le src), tagValidVal_mono hd.len_le hd.tv_pres hw.2.1,
              hp1_back src hw.1 hw.2.2.1, fun k cT cV a hph' =>
                let ⟨_, hph₀⟩ := hp2_back src hw.1 hw.2.2.1 k cT cV a hph'
                hw.2.2.2 k cT cV _ hph₀⟩
          · exact ⟨lt_of_lt_of_le hw.1 (hnext_le dest), hp1_back dest hw.1 hw.2.1,
              fun k cT cV a hph' =>
                let ⟨_, hph₀⟩ := hp2_back dest hw.1 hw.2.1 k cT cV a hph'
                (hw.2.2 k cT cV _ hph₀).trans (hrep_le src)⟩
        · obtain ⟨pm, hpm, rfl⟩ := Multiset.mem_map.mp hm_new
          exact ad.out_wf pm hpm
      write_unique :=
        ⟨fun i hi v τ hk hτ => (hd.tag_cases i τ hτ).elim
          (fun ho => (hd.new_write_tag i hi v τ ho hτ hk).1)
          (fun ho =>
            let hi0 := hg.lt_length_of_opTag_some ho
            (hd.meta_eq i hi0).1 ▸ hg.write_unique.1 i hi0 v τ ((hd.meta_eq i hi0).2.1 ▸ hk) ho),
         fun i j hi hj v₁ v₂ τ hk₁ hk₂ hτ₁ hτ₂ => by
          rcases hd.tag_cases i τ hτ₁ with ho₁ | ho₁ <;> rcases hd.tag_cases j τ hτ₂ with ho₂ | ho₂
          · exact ((hd.new_write_tag i hi v₁ τ ho₁ hτ₁ hk₁).2.2 j hj τ ho₂ hτ₂).symm
          · exact absurd ho₂ ((hd.new_write_tag i hi v₁ τ ho₁ hτ₁ hk₁).2.1 j _ v₂
              ((hd.meta_eq j (hg.lt_length_of_opTag_some ho₂)).2.1 ▸ hk₂))
          · exact absurd ho₁ ((hd.new_write_tag j hj v₂ τ ho₂ hτ₂ hk₂).2.1 i _ v₁
              ((hd.meta_eq i (hg.lt_length_of_opTag_some ho₁)).2.1 ▸ hk₁))
          · exact hg.write_unique.2 i j _ _ v₁ v₂ τ
              ((hd.meta_eq i (hg.lt_length_of_opTag_some ho₁)).2.1 ▸ hk₁)
              ((hd.meta_eq j (hg.lt_length_of_opTag_some ho₂)).2.1 ▸ hk₂) ho₁ ho₂⟩
      val_valid :=
        ⟨fun q => (eq_or_ne q actor).elim (fun h => by simpa [proc', h] using ad.rep_val_actor)
          fun h => by
            simpa [proc', h] using tagValidVal_mono hd.len_le hd.tv_pres (hg.val_valid.1 q),
         fun p => (eq_or_ne p actor).elim (fun h => by simpa [proc', h] using ad.phase_val_actor)
          fun hp => by
            have hv := hg.val_valid.2.1 p
            simp only [proc', Function.update_of_ne hp]
            cases hph : (s.proc p).state.phase <;> rw [hph] at hv <;>
              first | trivial | exact tagValidVal_mono hd.len_le hd.tv_pres hv,
         fun i _ stp r τ hst hτ => by
          have hi0 := hd.tag_lt i τ hτ
          by_cases hst_eq : (hist'[i]'(lt_of_lt_of_le hi0 hd.len_le)).status = s.history[i].status
          · have hst0 : s.history[i].status = .doneRead stp r := hst_eq.symm.trans hst
            exact tagValidVal_mono hd.len_le hd.tv_pres (hg.val_valid.2.2 i hi0 stp r τ hst0
              (hd.tag_not_pend i hi0 τ (by simp [hst0]) hτ))
          · exact hd.new_read_val i hi0 stp r τ hst hst_eq hτ⟩
      completed_quorum := fun a _ τ_a hcomp hτ =>
        let ha0 := hd.tag_lt a τ_a hτ
        let ⟨Q, hQc, hQr⟩ := if hc0 : s.history[a].status.isCompleted = true then
          hg.completed_quorum a ha0 τ_a hc0
            (hd.tag_not_pend a ha0 τ_a (fun hp => by simp [hp] at hc0) hτ)
          else hd.new_comp_quorum a ha0 τ_a hcomp hc0 hτ
        ⟨Q, hQc, fun q hq => (hQr q hq).trans (hrep_le q)⟩
      prec_phase1 := fun p pnd reqId knd resp' bt' bv' hp1 hp2 a τ_a hpr hτ_a => by
        rcases eq_or_ne p actor with rfl | hp
        · simp only [proc', Function.update_self] at hp1 hp2
          obtain ⟨Q, hQc, hQr, hQm, hQresp⟩ :=
            ad.p1_actor_prec pnd reqId knd resp' bt' bv' hp1 hp2 a τ_a hpr hτ_a
          exact ⟨Q, hQc, fun q hq => (hQr q hq).trans (hrep_le q), hQm, hQresp⟩
        · simp only [proc', Function.update_of_ne hp] at hp1 hp2
          have ha0 := hd.tag_lt a τ_a hτ_a
          have hpr0 := (hd.prec_old a ha0 pnd.opId (hg.pending_info hp1).1).mp hpr
          obtain ⟨Q, hQc, hQr, hQm, hQresp⟩ :=
            prec_phase1_step_of_old hg ad.base_sub ad.out_qresp hp1 hp2 hpr0
              (hd.tag_of_prec ha0 hpr0 hτ_a)
          exact ⟨Q, hQc, fun q hq => (hQr q hq).trans (hrep_le q), hQm, hQresp⟩
      prec_tag := fun a b _ τ_a τ_b hpr hτ_a hτ_b =>
        let ha0 := hd.tag_lt a τ_a hτ_a
        let hb0 := hd.tag_lt b τ_b hτ_b
        let hpr0 := (hd.prec_old a ha0 b hb0).mp hpr
        (hd.meta_eq b hb0).2.1.symm ▸ (hd.tag_cases b τ_b hτ_b).elim
          (fun ho => hd.new_prec_tag a b hb0 τ_a τ_b hpr0 (hd.tag_of_prec ha0 hpr0 hτ_a) ho hτ_b)
          (hg.prec_tag a b hb0 τ_a τ_b hpr0 (hd.tag_of_prec ha0 hpr0 hτ_a)) }

end DeltaLemmas

end Cslib.Distributed.ABD
