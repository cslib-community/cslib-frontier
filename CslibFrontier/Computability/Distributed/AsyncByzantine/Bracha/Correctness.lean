/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Protocol
import CslibFrontier.Computability.Distributed.AsyncByzantine.Impossibility
import CslibFrontier.Tactic.FinsetCard

/-!
# Correctness and Sharp Threshold for Bracha's Reliable Broadcast (`n > 3t`)

Global inductive invariant (kept private), safety and liveness proof
(`solvesReliableBroadcast_bracha`, [Bracha1987]), and sharp solvability threshold
(`exists_solvesReliableBroadcast_iff`, combining `brachaProtocol`, `directProtocol`, and
`Protocol.not_solvesReliableBroadcast`, [BrachaToueg1985]; [Bracha1987]).

## Main results

* `Cslib.Distributed.AsyncByzantine.solvesReliableBroadcast_bracha`: correctness of
  `brachaProtocol` for `3 * t < Fintype.card P`.
* `Cslib.Distributed.AsyncByzantine.exists_solvesReliableBroadcast_iff`: sharp threshold
  `Fintype.card P ≤ 2 ∨ 3 * t < Fintype.card P` for any nonempty `V`.

## References

* [G. Bracha, *Asynchronous Byzantine agreement protocols*][Bracha1987]
* [G. Bracha, S. Toueg, *Asynchronous consensus and broadcast protocols*][BrachaToueg1985]
-/

public section

namespace Cslib.Distributed.AsyncByzantine

open Cslib

/-! ### Global inductive invariant -/

/-- Global inductive invariant tracking authenticity, quorum witnesses, threshold triggers, and
in-flight liveness records for `brachaProtocol`. -/
private structure BrachaInv {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) (t : ℕ) (F : Finset P) (input : Option V)
    (s : State P (BrachaState P V) (BrachaMsg V) V) : Prop where
  initMsg : ∀ e ∈ s.msgs, ∀ v, e.body = .initial v → e.src = dealer ∧ input = some v
  phaseMsg : ∀ b, ∀ e ∈ s.msgs, ∀ v, e.body = .ofPhase b v →
    (s.proc e.src).state.sentPhase b = some v
  echoDealer : dealer ∉ F → ∀ p ∉ F, ∀ v, (s.proc p).state.sentEcho = some v → input = some v
  phaseSound : ∀ b, ∀ p ∉ F, ∀ j ∉ F, ∀ v,
    (s.proc p).state.recvFromPhase b j = some v → (s.proc j).state.sentPhase b = some v
  readyWitness : ∀ p ∉ F, ∀ v, (s.proc p).state.sentReady = some v →
    ∃ S : Finset P, echoThreshold (Fintype.card P) t ≤ S.card ∧
      ∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v
  outSound : ∀ p ∉ F, ∀ v, s.ProcDecided p v →
    2 * t + 1 ≤ (readySenders (s.proc p).state v).card
  phaseSat : ∀ b, ∀ p ∉ F, ∀ v,
    phaseReadyThreshold (Fintype.card P) t b ≤ (phaseSenders b (s.proc p).state v).card →
    (s.proc p).state.sentReady = some v
  outSat : ∀ p ∉ F, ∀ v, 2 * t + 1 ≤ (readySenders (s.proc p).state v).card → s.ProcDecided p v
  initLive : dealer ∉ F → ∀ v, input = some v → ∀ q ∉ F,
    ⟨dealer, q, .initial v⟩ ∈ s.msgs ∨ (s.proc q).state.sentEcho = some v
  phaseLive : ∀ b, ∀ p ∉ F, ∀ v, (s.proc p).state.sentPhase b = some v → ∀ q ∉ F,
    ⟨p, q, .ofPhase b v⟩ ∈ s.msgs ∨ (s.proc q).state.recvFromPhase b p = some v

section BrachaInvariant

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {dealer : P} {t : ℕ} {F : Finset P} {input : Option V}

private lemma BrachaInv.witness_unique {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hinv : BrachaInv dealer t F input s) (hF : F.card ≤ t)
    {S : Finset P} {u v : V} (hS : echoThreshold (Fintype.card P) t ≤ S.card)
    (hw : ∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v)
    {p : P} (hp : p ∉ F) (hrp : (s.proc p).state.sentReady = some u) : v = u := by
  obtain ⟨S', hS', hw'⟩ := hinv.readyWitness p hp u hrp
  obtain ⟨k, hki, hkF⟩ := echo_quorum_inter_notMem hF hS hS'
  rw [Finset.mem_inter] at hki
  exact Option.some.inj ((hw k hki.1 hkF).symm.trans (hw' k hki.2 hkF))

private lemma BrachaInv.ready_unique {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hinv : BrachaInv dealer t F input s) (hF : F.card ≤ t)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {v₁ v₂ : V}
    (h₁ : (s.proc p).state.sentReady = some v₁) (h₂ : (s.proc q).state.sentReady = some v₂) :
    v₁ = v₂ :=
  let ⟨_, hS, hw⟩ := hinv.readyWitness p hp v₁ h₁
  hinv.witness_unique hF hS hw hq h₂

private lemma BrachaInv.out_has_honest_ready {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hinv : BrachaInv dealer t F input s) (hF : F.card ≤ t)
    {p : P} (hp : p ∉ F) {v : V} (hv : s.ProcDecided p v) :
    ∃ k ∉ F, (s.proc k).state.sentReady = some v := by
  have hcnt := hinv.outSound p hp v hv
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ readySenders (s.proc p).state v, k ∉ F := by finset_card
  simp only [readySenders, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
  exact ⟨k, hkF, hinv.phaseSound true p hp k hkF v hkS⟩

private lemma brachaInv_start (F : Finset P) (input : Option V) :
    BrachaInv dealer t F input ((brachaProtocol P V dealer t).start F input) := by
  have hmem : ∀ e ∈ ((brachaProtocol P V dealer t).start F input).msgs,
      ∃ v, e.src = dealer ∧ dealer ∉ F ∧ input = some v ∧ e.body = .initial v := by
    intro e he
    obtain ⟨p, -, hp⟩ := Multiset.mem_bind.mp he
    split_ifs at hp with hpF
    · simp at hp
    simp only [Protocol.initSend, brachaProtocol] at hp
    split_ifs at hp with hpd
    · subst hpd
      cases input with
      | none => simp at hp
      | some v => exact let ⟨h1, h2⟩ := mem_map_tagSender_broadcastAll.mp hp; ⟨v, h1, hpF, rfl, h2⟩
    · simp at hp
  have hst : ∀ p, (((brachaProtocol P V dealer t).start F input).proc p).state = brachaInit P V :=
    fun _ => by simp [Protocol.start, Protocol.initState, brachaProtocol]
  have hthresh : 0 < echoThreshold (Fintype.card P) t := by simp [echoThreshold]
  refine
    { initMsg := fun e he v hb => by
        obtain ⟨_, hs, _, hinp, hbw⟩ := hmem e he
        cases hbw.symm.trans hb
        exact ⟨hs, hinp⟩
      phaseMsg := fun b e he v hb => by
        obtain ⟨_, _, _, _, hbw⟩ := hmem e he
        cases b <;> cases hbw.symm.trans hb
      echoDealer := fun _ p _ _ h => by simp [hst p, brachaInit] at h
      phaseSound := fun b p _ _ _ _ h => by
        cases b <;> simp [hst p, brachaInit, BrachaState.recvFromPhase] at h
      readyWitness := fun p _ _ h => by simp [hst p, brachaInit] at h
      outSound := fun _ _ _ h => by simp [State.ProcDecided, Protocol.start] at h
      phaseSat := fun b p _ v hc => by
        cases b
        · simp [hst p, phaseSenders, BrachaState.recvFromPhase, phaseReadyThreshold,
            brachaInit] at hc
          omega
        · simp [hst p, phaseSenders, BrachaState.recvFromPhase, phaseReadyThreshold,
            brachaInit] at hc
      outSat := fun p _ v hc => by simp [hst p, readySenders, brachaInit] at hc
      initLive := fun hd v hinp q _ => Or.inl (Multiset.mem_bind.mpr ⟨dealer, Finset.mem_univ _,
        by simpa [hd, hinp, Protocol.initSend, brachaProtocol] using
          mem_broadcastAll_tag dealer q (BrachaMsg.initial v)⟩)
      phaseLive := fun b p _ _ h => by
        cases b <;> simp [hst p, brachaInit, BrachaState.sentPhase] at h }

section RecvCore

variable {s : State P (BrachaState P V) (BrachaMsg V) V} {src dest : P} {body : BrachaMsg V}
  {mb : Multiset (Envelope P (BrachaMsg V))}

private lemma recvCore_state_mono {Q : BrachaState P V → Prop} {p : P}
    (hQ : ∀ st, Q st → Q (brachaStep dealer t st src body).nextState)
    (h : Q (s.proc p).state) :
    Q (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p).state := by
  dsimp only [Protocol.recvCore]
  split_ifs with hp
  · exact hp ▸ hQ _ h
  · exact h

private lemma recvCore_procDecided_mono {p : P} {v : V} (hv : s.ProcDecided p v) :
    ((brachaProtocol P V dealer t).recvCore src dest body mb s).ProcDecided p v := by
  dsimp only [State.ProcDecided, Protocol.recvCore]
  split_ifs with hp
  · subst hp
    exact (brachaProtocol P V dealer t).updateProc_out_eq_some hv
  · exact hv

private lemma recvCore_sat_sentReady {p : P} {v : V} {k : ℕ}
    (cnt : BrachaState P V → V → ℕ) (msg : BrachaMsg V)
    (hprev : k ≤ cnt (s.proc p).state v → (s.proc p).state.sentReady = some v)
    (hcard_ne : body ≠ msg →
      cnt (brachaStep dealer t (s.proc dest).state src body).nextState v =
        cnt (s.proc dest).state v)
    (hnone : body = msg → (s.proc dest).state.sentReady = none →
      k ≤ cnt (brachaStep dealer t (s.proc dest).state src body).nextState v →
      k ≤ cnt (s.proc dest).state v ∨
        (brachaStep dealer t (s.proc dest).state src body).nextState.sentReady = some v)
    (hsome : ∀ u, (s.proc dest).state.sentReady = some u →
      k ≤ cnt (brachaStep dealer t (s.proc dest).state src body).nextState v → v = u)
    (hcnt : k ≤ cnt (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p).state v) :
    (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p).state.sentReady =
      some v := by
  by_cases hpd : p = dest
  · subst hpd
    simp only [Protocol.recvCore, Protocol.updateProc, brachaProtocol, ↓reduceIte] at hcnt ⊢
    by_cases hbm : body = msg
    · cases hsr : (s.proc p).state.sentReady with
      | none =>
        exact (hnone hbm hsr hcnt).elim (fun h0 => brachaStep_sentPhase_mono true (hprev h0)) id
      | some u =>
        obtain rfl := hsome u hsr hcnt
        exact brachaStep_sentPhase_mono true hsr
    · rw [hcard_ne hbm] at hcnt
      exact brachaStep_sentPhase_mono true (hprev hcnt)
  · simp only [Protocol.recvCore, hpd, ↓reduceIte] at hcnt ⊢
    exact hprev hcnt

private lemma recvCore_live_keep {p q : P} {msg : BrachaMsg V} {v : V}
    {fld : BrachaState P V → Option V}
    (hprev : ⟨p, q, msg⟩ ∈ s.msgs ∨ fld (s.proc q).state = some v)
    (hdrop : ∀ e ∈ s.msgs, e ∉ mb → e = ⟨src, dest, body⟩)
    (hmono : ∀ st s₀ m, fld st = some v → fld (brachaStep dealer t st s₀ m).nextState = some v)
    (hnone : fld (s.proc q).state = none →
      fld (brachaStep dealer t (s.proc q).state p msg).nextState = some v)
    (hsome : ∀ u, fld (s.proc q).state = some u → u = v) :
    ⟨p, q, msg⟩ ∈ ((brachaProtocol P V dealer t).recvCore src dest body mb s).msgs ∨
      fld (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc q).state = some v := by
  rcases hprev with hmem | hdone
  · by_cases hbase : ⟨p, q, msg⟩ ∈ mb
    · exact Or.inl (Multiset.mem_add.mpr (Or.inl hbase))
    · right
      obtain ⟨rfl, rfl, rfl⟩ := Envelope.mk.inj (hdrop _ hmem hbase)
      simp only [Protocol.recvCore, Protocol.updateProc, brachaProtocol, ↓reduceIte]
      cases hf : fld (s.proc q).state with
      | none => exact hnone hf
      | some u =>
        obtain rfl := hsome u hf
        exact hmono _ _ _ hf
  · exact Or.inr (recvCore_state_mono (Q := fun st => fld st = some v) (fun _ => hmono _ _ _) hdone)

private lemma recvCore_live_sent {p q : P} {v : V}
    (sent : BrachaState P V → Option V) (recv : BrachaState P V → P → Option V)
    (msg : V → BrachaMsg V)
    (hcur : sent (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p).state =
      some v)
    (hprev : sent (s.proc p).state = some v →
      ⟨p, q, msg v⟩ ∈ s.msgs ∨ recv (s.proc q).state p = some v)
    (hdrop : ∀ e ∈ s.msgs, e ∉ mb → e = ⟨src, dest, body⟩)
    (hmono : ∀ st s₀ m, recv st p = some v →
      recv (brachaStep dealer t st s₀ m).nextState p = some v)
    (hnone : recv (s.proc q).state p = none →
      recv (brachaStep dealer t (s.proc q).state p (msg v)).nextState p = some v)
    (hsound : ∀ u, recv (s.proc q).state p = some u → sent (s.proc p).state = some u)
    (hfresh : sent (brachaStep dealer t (s.proc dest).state src body).nextState = some v →
      sent (s.proc dest).state ≠ some v →
      (brachaStep dealer t (s.proc dest).state src body).outgoing = broadcastAll P (msg v)) :
    ⟨p, q, msg v⟩ ∈ ((brachaProtocol P V dealer t).recvCore src dest body mb s).msgs ∨
      recv (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc q).state p =
        some v := by
  by_cases hold : sent (s.proc p).state = some v
  · exact recvCore_live_keep (fld := fun st => recv st p) (hprev hold) hdrop hmono hnone
      fun u hu => Option.some.inj ((hsound u hu).symm.trans hold)
  · have hpd : p = dest := by
      by_contra hc
      simp only [Protocol.recvCore, hc, ↓reduceIte] at hcur
      exact hold hcur
    subst hpd
    simp only [Protocol.recvCore, Protocol.updateProc, brachaProtocol, ↓reduceIte] at hcur
    exact Or.inl (Multiset.mem_add.mpr (Or.inr (by
      simpa [Protocol.recvCore, brachaProtocol, hfresh hcur hold] using
        mem_broadcastAll_tag p q (msg v))))

private lemma recvCore_readyWitness (hF : F.card ≤ t) (hinv : BrachaInv dealer t F input s)
    (hdest : dest ∉ F)
    (hPhase_pre : ∀ b, ∀ j ∉ F, ∀ v,
      (brachaStep dealer t (s.proc dest).state src body).nextState.recvFromPhase b j = some v →
        (s.proc j).state.sentPhase b = some v) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body mb s
    ∀ p ∉ F, ∀ v, (s'.proc p).state.sentReady = some v →
      ∃ S : Finset P, echoThreshold (Fintype.card P) t ≤ S.card ∧
        ∀ j ∈ S, j ∉ F → (s'.proc j).state.sentEcho = some v := by
  intro s' p hp v hv
  have lift : ∀ {S : Finset P}, echoThreshold (Fintype.card P) t ≤ S.card →
      (∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v) →
      ∃ S' : Finset P, echoThreshold (Fintype.card P) t ≤ S'.card ∧
        ∀ j ∈ S', j ∉ F → (s'.proc j).state.sentEcho = some v := fun hS hw =>
    ⟨_, hS, fun j hj hjF => recvCore_state_mono (Q := fun st => st.sentEcho = some v)
      (fun _ => brachaStep_sentPhase_mono false) (hw j hj hjF)⟩
  by_cases hpd : p = dest
  · subst hpd
    simp only [s', Protocol.recvCore, Protocol.updateProc, brachaProtocol, ↓reduceIte] at hv
    rcases brachaStep_sentReady_eq_some hv with h0 | hcnt | hcnt
    · obtain ⟨S, hS, hw⟩ := hinv.readyWitness p hdest v h0
      exact lift hS hw
    · refine lift hcnt fun j hjS hjF => ?_
      simp only [echoSenders, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
      exact hPhase_pre false j hjF v hjS
    · obtain ⟨k, hkS, hkF⟩ :
          ∃ k ∈ readySenders (brachaStep dealer t (s.proc p).state src body).nextState v,
            k ∉ F := by finset_card
      simp only [readySenders, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
      obtain ⟨S, hS, hw⟩ := hinv.readyWitness k hkF v (hPhase_pre true k hkF v hkS)
      exact lift hS hw
  · simp only [s', Protocol.recvCore, hpd, ↓reduceIte] at hv
    obtain ⟨S, hS, hw⟩ := hinv.readyWitness p hp v hv
    exact lift hS hw

private lemma recvCore_outSound (hinv : BrachaInv dealer t F input s) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body mb s
    ∀ p ∉ F, ∀ v, s'.ProcDecided p v → 2 * t + 1 ≤ (readySenders (s'.proc p).state v).card := by
  intro s' p hp v hv
  by_cases hpd : p = dest
  · subst hpd
    cases hprev : (s.proc p).out with
    | some u =>
      obtain rfl : u = v := Option.some.inj ((recvCore_procDecided_mono hprev).symm.trans hv)
      refine (hinv.outSound p hp u hprev).trans (Finset.card_le_card fun j hj => ?_)
      simp only [readySenders, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact recvCore_state_mono (Q := fun st => st.readyFrom j = some u)
        (fun _ => brachaStep_recvFromPhase_mono true) hj
    | none =>
      have hdel : (brachaStep dealer t (s.proc p).state src body).delivered = some v := by
        simpa [s', State.ProcDecided, Protocol.recvCore, Protocol.updateProc, hprev,
          brachaProtocol] using hv
      simp only [s', Protocol.recvCore, Protocol.updateProc, brachaProtocol, ↓reduceIte]
      cases body with
      | initial _ | echo _ =>
        dsimp only [brachaStep] at hdel
        split_ifs at hdel
      | ready _ =>
        dsimp only [brachaStep] at hdel ⊢
        by_cases h1 : ((s.proc p).state.readyFrom src).isNone = true
        · simp only [h1, ↓reduceIte] at hdel ⊢
          split_ifs at hdel with h2
          cases hdel
          split_ifs <;> exact h2
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdel
          cases hdel
  · simp only [s', State.ProcDecided, Protocol.recvCore, hpd, ↓reduceIte] at hv ⊢
    exact hinv.outSound p hp v hv

private lemma recvCore_outSat (hF : F.card ≤ t) (hinv : BrachaInv dealer t F input s)
    (hRS_pre : ∀ j ∉ F, ∀ v,
      (brachaStep dealer t (s.proc dest).state src body).nextState.readyFrom j = some v →
        (s.proc j).state.sentReady = some v) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body mb s
    ∀ p ∉ F, ∀ v, 2 * t + 1 ≤ (readySenders (s'.proc p).state v).card → s'.ProcDecided p v := by
  intro s' p hp v hcnt
  by_cases hpd : p = dest
  · subst hpd
    simp only [s', Protocol.recvCore, Protocol.updateProc, brachaProtocol, ↓reduceIte] at hcnt
    cases hprev : (s.proc p).out with
    | some u =>
      obtain ⟨k₁, hk₁, hr₁⟩ := hinv.out_has_honest_ready hF hp hprev
      obtain ⟨k₂, hk₂S, hk₂F⟩ :
          ∃ k₂ ∈ readySenders (brachaStep dealer t (s.proc p).state src body).nextState v,
            k₂ ∉ F := by finset_card
      simp only [readySenders, Finset.mem_filter, Finset.mem_univ, true_and] at hk₂S
      obtain rfl := hinv.ready_unique hF hk₁ hk₂F hr₁ (hRS_pre k₂ hk₂F v hk₂S)
      exact recvCore_procDecided_mono hprev
    | none =>
      by_cases hbm : body = .ready v
      · subst hbm
        rcases brachaStep_deliver_sat hcnt with h0 | hdel
        · exact recvCore_procDecided_mono (hinv.outSat p hp v h0)
        · simpa [s', State.ProcDecided, Protocol.recvCore, Protocol.updateProc, hprev,
            brachaProtocol] using hdel
      · change 2 * t + 1 ≤
          (phaseSenders true (brachaStep dealer t (s.proc p).state src body).nextState v).card
          at hcnt
        rw [brachaStep_phaseSenders_card_eq true hbm] at hcnt
        exact recvCore_procDecided_mono (hinv.outSat p hp v hcnt)
  · simp only [s', State.ProcDecided, Protocol.recvCore, hpd, ↓reduceIte] at hcnt ⊢
    exact hinv.outSat p hp v hcnt

end RecvCore

private lemma brachaInv_recvCore (hF : F.card ≤ t)
    {s : State P (BrachaState P V) (BrachaMsg V) V} (hinv : BrachaInv dealer t F input s)
    {src dest : P} (hdest : dest ∉ F) {body : BrachaMsg V}
    {msgsBase : Multiset (Envelope P (BrachaMsg V))}
    (hle : msgsBase ≤ s.msgs)
    (hdrop : ∀ e ∈ s.msgs, e ∉ msgsBase → e = ⟨src, dest, body⟩)
    (hauth : src ∉ F →
      (∀ v, body = .initial v → src = dealer ∧ input = some v) ∧
      (∀ b v, body = .ofPhase b v → (s.proc src).state.sentPhase b = some v)) :
    BrachaInv dealer t F input
      ((brachaProtocol P V dealer t).recvCore src dest body msgsBase s) := by
  let s' := (brachaProtocol P V dealer t).recvCore src dest body msgsBase s
  let res := brachaStep dealer t (s.proc dest).state src body
  have hst : (s'.proc dest).state = res.nextState := by
    simp [s', Protocol.recvCore, Protocol.updateProc, brachaProtocol, res]
  have hPhase_pre : ∀ b, ∀ j ∉ F, ∀ v, res.nextState.recvFromPhase b j = some v →
      (s.proc j).state.sentPhase b = some v := fun b j hj v hv =>
    (brachaStep_recvFromPhase_eq_some b hv).elim (hinv.phaseSound b dest hdest j hj v)
      fun ⟨hjs, hbody⟩ => hjs ▸ (hauth (hjs ▸ hj)).2 b v hbody
  have hspec := brachaStep_outgoing_spec (dealer := dealer) (t := t) (st := (s.proc dest).state)
    (src := src) (body := body)
  have hmem_s' : ∀ e ∈ s'.msgs, e ∈ s.msgs ∨ (e.src = dest ∧
      ∃ b v, e.body = .ofPhase b v ∧ (s'.proc dest).state.sentPhase b = some v) := fun e he => by
    rcases Multiset.mem_add.mp he with he | he
    · exact Or.inl (Multiset.mem_of_le hle he)
    · dsimp only [brachaProtocol] at he
      rcases hspec with ⟨h0, _⟩ | ⟨b, v, ho, _, hs, _⟩
      · simp [h0] at he
      · obtain ⟨h1, h2⟩ := mem_map_tagSender_broadcastAll.mp (ho ▸ he)
        exact Or.inr ⟨h1, b, v, h2, hst ▸ hs⟩
  refine
    { initMsg := fun e he v hv => by
        rcases hmem_s' e he with he | ⟨_, b, _, hb, _⟩
        · exact hinv.initMsg e he v hv
        · cases b <;> cases hv.symm.trans hb
      phaseMsg := fun b e he v hv => by
        rcases hmem_s' e he with he | ⟨rfl, b', _, hb, hs⟩
        · exact recvCore_state_mono (Q := fun st => st.sentPhase b = some v)
            (fun _ => brachaStep_sentPhase_mono b) (hinv.phaseMsg b e he v hv)
        · cases b <;> cases b' <;> cases hv.symm.trans hb
          all_goals exact hs
      echoDealer := fun hd p hp v hv => by
        by_cases hpd : p = dest
        · subst hpd
          rw [hst] at hv
          cases body with
          | initial w =>
            dsimp only [res, brachaStep] at hv
            split_ifs at hv with hc
            · cases hv
              exact ((hauth (hc.1 ▸ hd)).1 v rfl).2
            · exact hinv.echoDealer hd p hp v hv
          | echo _ | ready _ =>
            dsimp only [res, brachaStep] at hv
            split_ifs at hv <;> exact hinv.echoDealer hd p hp v hv
        · simp only [Protocol.recvCore, hpd, ↓reduceIte] at hv
          exact hinv.echoDealer hd p hp v hv
      phaseSound := fun b p hp j hj v hv => recvCore_state_mono
        (Q := fun st => st.sentPhase b = some v) (fun _ => brachaStep_sentPhase_mono b) (by
          by_cases hpd : p = dest
          · subst hpd
            exact hPhase_pre b j hj v (hst ▸ hv)
          · simp only [Protocol.recvCore, hpd, ↓reduceIte] at hv
            exact hinv.phaseSound b p hp j hj v hv)
      readyWitness := recvCore_readyWitness hF hinv hdest hPhase_pre
      outSound := recvCore_outSound hinv
      phaseSat := fun b p hp v => recvCore_sat_sentReady (fun st v => (phaseSenders b st v).card)
        (.ofPhase b v) (hinv.phaseSat b p hp v) (brachaStep_phaseSenders_card_eq b)
        (fun hbm hsr hcnt => by
          rw [hbm] at hcnt ⊢
          exact brachaStep_phase_sat_none b hsr hcnt)
        (fun u hsr hcnt => by
          cases b with
          | false =>
            exact hinv.witness_unique hF hcnt (fun j hj hjF =>
              hPhase_pre false j hjF v (Finset.mem_filter.mp hj).2) hdest hsr
          | true =>
            simp only [phaseReadyThreshold] at hcnt
            obtain ⟨k, hkS, hkF⟩ :
                ∃ k ∈ phaseSenders true
                  (brachaStep dealer t (s.proc dest).state src body).nextState v, k ∉ F := by
              finset_card
            exact (hinv.ready_unique hF hdest hkF hsr
              (hPhase_pre true k hkF v (Finset.mem_filter.mp hkS).2)).symm)
      outSat := recvCore_outSat hF hinv (hPhase_pre true)
      initLive := fun hd v hinp q hq =>
        recvCore_live_keep (fld := BrachaState.sentEcho) (hinv.initLive hd v hinp q hq) hdrop
          (fun _ _ _ => brachaStep_sentPhase_mono false)
          (fun hse => by simp [brachaStep, hse])
          (fun u hse => Option.some.inj ((hinv.echoDealer hd q hq u hse).symm.trans hinp))
      phaseLive := fun b p hp v hv q hq => recvCore_live_sent (BrachaState.sentPhase b)
        (BrachaState.recvFromPhase b) (.ofPhase b) hv (fun h => hinv.phaseLive b p hp v h q hq)
        hdrop (fun _ _ _ => brachaStep_recvFromPhase_mono b)
        (fun hrf => brachaStep_recvFromPhase_of_none b hrf)
        (fun u => hinv.phaseSound b q hq p hp u) fun hnew hold => by
          rcases hspec with ⟨_, hsame⟩ | ⟨b', _, ho, _, hs, hother⟩
          · exact absurd ((hsame b).symm.trans hnew) hold
          · cases hbb : (b == b')
            · have hne : b = !b' := by cases b <;> cases b' <;> simp at hbb ⊢
              rw [hne] at hnew hold
              exact absurd (hother.symm.trans hnew) hold
            · obtain rfl : b = b' := eq_of_beq hbb
              cases hs.symm.trans hnew
              exact ho }

private lemma brachaInv_tr (hF : F.card ≤ t) :
    ((brachaProtocol P V dealer t).lts F).TrInv (BrachaInv dealer t F input) := by
  intro s a s' htr hinv
  cases a with
  | deliver e =>
    obtain ⟨hmem, hdest, rfl⟩ := htr
    exact brachaInv_recvCore hF hinv hdest (Multiset.erase_le e s.msgs)
      (fun _ hm hne => by_contra fun hneq => hne ((Multiset.mem_erase_of_ne hneq).mpr hm))
      (fun _ => ⟨fun v => hinv.initMsg e hmem v, fun b v => hinv.phaseMsg b e hmem v⟩)
  | byzRecv src dest body =>
    obtain ⟨hsrcF, hdest, rfl⟩ := htr
    exact brachaInv_recvCore hF hinv hdest le_rfl (fun _ => absurd) (fun h => absurd hsrcF h)
  | stutter =>
    obtain rfl := htr
    exact hinv

private lemma brachaInv_reachable (hF : F.card ≤ t)
    {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hr : (brachaProtocol P V dealer t).Reachable F input s) :
    BrachaInv dealer t F input s :=
  let ⟨_, hxl⟩ := hr
  LTS.mtrInv_of_trInv (brachaInv_tr hF) _ _ _ hxl (brachaInv_start F input)

private lemma brachaInv_run (hF : F.card ≤ t)
    {ss : ωSequence (State P (BrachaState P V) (BrachaMsg V) V)}
    {xs : ωSequence (Action P (BrachaMsg V))}
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs) (k : ℕ) :
    BrachaInv dealer t F input (ss k) :=
  brachaInv_reachable hF ((brachaProtocol P V dealer t).admissibleRun_reachable ha k)

end BrachaInvariant

/-! ### Liveness helpers and uniform stabilization -/

section Liveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {dealer : P} {t : ℕ} {F : Finset P} {input : Option V}
  {ss : ωSequence (State P (BrachaState P V) (BrachaMsg V) V)}
  {xs : ωSequence (Action P (BrachaMsg V))}

private lemma bracha_omega_proc_mono
    (hexec : ((brachaProtocol P V dealer t).lts F).OmegaExecution ss xs)
    (Q : BrachaState P V → Prop)
    (hQ : ∀ st src m, Q st → Q (brachaStep dealer t st src m).nextState)
    {k j : ℕ} (hkj : k ≤ j) {p : P} (h : Q ((ss k).proc p).state) :
    Q ((ss j).proc p).state :=
  omega_persist_of_not_serves (Q := fun st => Q (st.proc p).state) (Done := fun _ => False)
    (fun {_ a _} htr ih _ => by
      cases a with
      | deliver _ | byzRecv _ _ _ =>
        obtain ⟨_, _, rfl⟩ := htr
        exact recvCore_state_mono (fun _ => hQ _ _ _) ih
      | stutter => exact htr ▸ ih) hexec hkj h fun _ _ _ => id

/-- Shared fairness-step helper: if either `e ∈ (ss k).msgs` or `Q (ss k)` already holds, and
delivering `e` at step `j ≥ k` establishes `Q`, then `Q` holds at some step `j`. -/
private lemma eventual_of_mem_or (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs)
    {e : Envelope P (BrachaMsg V)} (hdest : e.dest ∉ F) {k : ℕ} {Q : BrachaState P V → Prop}
    (hor : e ∈ (ss k).msgs ∨ Q ((ss k).proc e.dest).state)
    (hstep : ∀ j, k ≤ j → BrachaInv dealer t F input (ss j) →
      Q (brachaStep dealer t ((ss j).proc e.dest).state e.src e.body).nextState)
    (hF : F.card ≤ t) :
    ∃ j, Q ((ss j).proc e.dest).state := by
  rcases hor with hmem | hdone
  · obtain ⟨j, hkj, hj⟩ := ha.2.2 e hdest k hmem
    obtain ⟨_, _, hnext⟩ := hj ▸ ha.2.1 j
    refine ⟨j + 1, ?_⟩
    simp only [hnext, Protocol.recvHonest, Protocol.recvCore, Protocol.updateProc, brachaProtocol,
      ↓reduceIte]
    exact hstep j hkj (brachaInv_run hF ha j)
  · exact ⟨k, hdone⟩

/-- Collect a uniform time `K` at which a monotone per-sender table (`echoFrom` or `readyFrom`)
records `some v` for every sender `r ∈ R`. -/
private lemma eventual_filter_card
    (hexec : ((brachaProtocol P V dealer t).lts F).OmegaExecution ss xs)
    (b : Bool) (R : Finset P) (p : P) (v : V)
    (hev : ∀ r ∈ R, ∃ k, ((ss k).proc p).state.recvFromPhase b r = some v) :
    ∃ K, R.card ≤ (phaseSenders b ((ss K).proc p).state v).card := by
  let pick : R → ℕ := fun r => Classical.choose (hev r.val r.property)
  refine ⟨R.attach.sup pick, Finset.card_le_card fun r hr => ?_⟩
  simp only [phaseSenders, Finset.mem_filter, Finset.mem_univ, true_and]
  exact bracha_omega_proc_mono hexec (fun st => st.recvFromPhase b r = some v)
    (fun _ _ _ => brachaStep_recvFromPhase_mono b)
    (Finset.le_sup (f := pick) (Finset.mem_attach R ⟨r, hr⟩)) (Classical.choose_spec (hev r hr))

private lemma eventual_phaseFrom (b : Bool) (hF : F.card ≤ t)
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {k : ℕ} {v : V}
    (hk : ((ss k).proc p).state.sentPhase b = some v) :
    ∃ j, ((ss j).proc q).state.recvFromPhase b p = some v := by
  refine eventual_of_mem_or (Q := fun st => st.recvFromPhase b p = some v) ha hq
    ((brachaInv_run hF ha k).phaseLive b p hp v hk q hq) (fun j hkj hinvj => ?_) hF
  cases hrf : ((ss j).proc q).state.recvFromPhase b p with
  | none => exact brachaStep_recvFromPhase_of_none b hrf
  | some u =>
    obtain rfl := Option.some.inj ((hinvj.phaseSound b q hq p hp u hrf).symm.trans
      (bracha_omega_proc_mono ha.2.1 (fun st => st.sentPhase b = some v)
        (fun _ _ _ => brachaStep_sentPhase_mono b) hkj hk))
    exact brachaStep_recvFromPhase_mono b hrf

private lemma eventual_deliver_of_all_ready (hnt : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs)
    {v : V} (hready : ∀ p ∉ F, ∃ k, ((ss k).proc p).state.sentReady = some v)
    {q : P} (hq : q ∉ F) :
    ∃ k, (ss k).ProcDecided q v := by
  obtain ⟨K, hK⟩ := eventual_filter_card ha.2.1 true (Finset.univ \ F) q v fun p hp => by
    obtain ⟨k, hk⟩ := hready p (Finset.mem_sdiff.mp hp).2
    exact eventual_phaseFrom true hF ha (Finset.mem_sdiff.mp hp).2 hq hk
  have hcard : 2 * t + 1 ≤ (Finset.univ \ F).card := by finset_card
  exact ⟨K, (brachaInv_run hF ha K).outSat q hq v (hcard.trans hK)⟩

end Liveness

/-! ### Correctness theorem (`n > 3t`) -/

/-- **Bracha's reliable broadcast correctness theorem** ([Bracha1987]). For any finite `P` with
`3 * t < Fintype.card P`, arbitrary value type `V` (no finiteness assumption on `V`), and any
broadcaster `dealer : P`, the streamlined three-phase protocol `brachaProtocol P V dealer t`
solves asynchronous Byzantine reliable broadcast against `t` static Byzantine faults. -/
theorem solvesReliableBroadcast_bracha {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} {t : ℕ} (hnt : 3 * t < Fintype.card P) :
    (brachaProtocol P V dealer t).SolvesReliableBroadcast t where
  consistency F hF input s hr i hi j hj v₁ v₂ h₁ h₂ := by
    have hinv := brachaInv_reachable hF hr
    obtain ⟨k₁, hk₁, hr₁⟩ := hinv.out_has_honest_ready hF hi h₁
    obtain ⟨k₂, hk₂, hr₂⟩ := hinv.out_has_honest_ready hF hj h₂
    exact hinv.ready_unique hF hk₁ hk₂ hr₁ hr₂
  noSpurious F hF hd input s hr i hi v hv := by
    have hinv := brachaInv_reachable hF hr
    obtain ⟨k, hk, hrk⟩ := hinv.out_has_honest_ready hF hi hv
    obtain ⟨S, hS, hw⟩ := hinv.readyWitness k hk v hrk
    obtain ⟨j, hjS, hjF⟩ : ∃ j ∈ S, j ∉ F := by finset_card [echoThreshold]
    exact hinv.echoDealer hd j hjF v (hw j hjS hjF)
  validity F hF hd v ss xs ha q hq := by
    have hcard : echoThreshold (Fintype.card P) t ≤ (Finset.univ \ F).card := by
      finset_card [echoThreshold]
    have hevent_echo : ∀ r ∉ F, ∃ k, ((ss k).proc r).state.sentEcho = some v := fun r hr =>
      eventual_of_mem_or (Q := fun st => st.sentEcho = some v) ha hr
        ((brachaInv_run hF ha 0).initLive hd v rfl r hr) (fun j _ hinvj => by
          cases hse : ((ss j).proc r).state.sentEcho with
          | none => simp [brachaStep, hse]
          | some u =>
            cases hinvj.echoDealer hd r hr u hse
            exact brachaStep_sentPhase_mono false hse) hF
    refine eventual_deliver_of_all_ready hnt hF ha (fun p hp => ?_) hq
    obtain ⟨K, hK⟩ := eventual_filter_card ha.2.1 false (Finset.univ \ F) p v fun r hr => by
      have hrF : r ∉ F := (Finset.mem_sdiff.mp hr).2
      obtain ⟨k, hk⟩ := hevent_echo r hrF
      exact eventual_phaseFrom false hF ha hrF hp hk
    exact ⟨K, (brachaInv_run hF ha K).phaseSat false p hp v (hcard.trans hK)⟩
  totality F hF input ss xs ha i hi k v hv q hq := by
    have hinvk := brachaInv_run hF ha k
    let R : Finset P := readySenders ((ss k).proc i).state v \ F
    have hcard : t + 1 ≤ R.card := by
      have := hinvk.outSound i hi v hv
      finset_card
    refine eventual_deliver_of_all_ready hnt hF ha (fun p hp => ?_) hq
    obtain ⟨K, hK⟩ := eventual_filter_card ha.2.1 true R p v fun r hr => by
      simp only [R, Finset.mem_sdiff, readySenders, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr
      exact eventual_phaseFrom true hF ha hr.2 hp (hinvk.phaseSound true i hi r hr.2 v hr.1)
    exact ⟨K, (brachaInv_run hF ha K).phaseSat true p hp v (hcard.trans hK)⟩

/-! ### Exact threshold characterization -/

/-- **Exact solvability threshold for asynchronous Byzantine reliable broadcast.**
For any finite process type `P` with distinguished broadcaster `dealer : P` and any **nonempty**
value domain `V` in the same universe (including a singleton such as `Unit`), a deterministic
asynchronous protocol solving reliable broadcast against `t` static Byzantine faults exists
**if and only if** `Fintype.card P ≤ 2` or `3 * t < Fintype.card P`.

- `3 * t < Fintype.card P`: witnessed by `brachaProtocol` (`solvesReliableBroadcast_bracha`,
  [Bracha1987]).
- `3 ≤ Fintype.card P ≤ 3 * t`: refuted by `Protocol.not_solvesReliableBroadcast`
  ([BrachaToueg1985]; [Bracha1987]).
- `Fintype.card P ≤ 2`: degenerate case where a faulty `dealer` leaves at most one correct
  process, witnessed by `directProtocol` (`solvesReliableBroadcast_direct_of_card_le_two`). -/
theorem exists_solvesReliableBroadcast_iff.{u} (P V : Type u) [Fintype P] [DecidableEq P]
    [Nonempty V] (dealer : P) (t : ℕ) :
    (∃ (S M : Type u) (_ : DecidableEq M) (π : Protocol P S M V dealer),
      π.SolvesReliableBroadcast t) ↔
      Fintype.card P ≤ 2 ∨ 3 * t < Fintype.card P := by
  classical
  constructor
  · rintro ⟨S, M, _, π, hsol⟩
    by_contra! h
    exact π.not_solvesReliableBroadcast (by omega) h.2 hsol
  · rintro (h2 | h3t)
    · exact ⟨PUnit.{u + 1}, V, inferInstance, directProtocol P V dealer,
        solvesReliableBroadcast_direct_of_card_le_two dealer h2 t⟩
    · exact ⟨BrachaState P V, BrachaMsg V, inferInstance, brachaProtocol P V dealer t,
        solvesReliableBroadcast_bracha h3t⟩

end Cslib.Distributed.AsyncByzantine
