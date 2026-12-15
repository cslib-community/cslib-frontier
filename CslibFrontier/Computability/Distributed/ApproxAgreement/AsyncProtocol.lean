/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ApproxAgreement.Model
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# Fixed-Horizon Single-Hop Asynchronous Approximate Byzantine Agreement (`5 * t < |P|`)

This module constructs the fixed-horizon (`R`-round) single-hop round-tagged asynchronous
approximate Byzantine agreement protocol `asyncApproxProtocol` (a milestone step toward `#7116` and
`#3261`, after Algorithm $A_0$ in Section 4, Lemma 8, p. 509 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]) and proves fair-delivery
termination (`asyncApproxProtocol_terminates`), arbitrary-interval convex-hull validity
(`asyncApproxProtocol_mem_Icc`), `(hi - lo) / 2 ^ R` contraction
(`asyncApproxProtocol_abs_sub_le`), and unit-interval solvability
(`exists_solvesUnitAsyncApproxAgreement`) for `5 * t < Fintype.card P`.

## Main definitions

* `Cslib.Distributed.ApproxAgreement.RoundMsg`,
  `Cslib.Distributed.ApproxAgreement.AsyncApproxState`,
  `Cslib.Distributed.ApproxAgreement.roundSenders`,
  `Cslib.Distributed.ApproxAgreement.roundValues`,
  `Cslib.Distributed.ApproxAgreement.recordHeard`,
  `Cslib.Distributed.ApproxAgreement.AsyncApproxStepResult`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxInit`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxAdvance`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxStep`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol`: fixed-horizon (`R`-round) single-hop
  round-tagged asynchronous approximate agreement protocol (`5 * t < Fintype.card P`).

## Main results

* `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_terminates`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_mem_Icc`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_abs_sub_le`,
  `Cslib.Distributed.ApproxAgreement.solvesUnitAsyncApproxAgreement_asyncApprox`: fair-delivery
  termination, arbitrary-interval convex-hull validity, `(hi - lo) / 2 ^ R` contraction, and
  unit-interval solvability of `asyncApproxProtocol` for `5 * t < Fintype.card P`.
* `Cslib.Distributed.ApproxAgreement.exists_solvesUnitAsyncApproxAgreement`: solvability of
  `SolvesUnitAsyncApproxAgreement t ε` for `0 < ε` and
  `Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P`.

## References

* [D. Dolev, N. A. Lynch, S. S. Pinter, E. W. Stark, W. E. Weihl, *Reaching approximate agreement
  in the presence of faults*][DolevLynchPinterStarkWeihl1986]
-/

public section

namespace Cslib.Distributed.ApproxAgreement

open Cslib Cslib.ωSequence Cslib.Distributed.AsyncByzantine

/-! ### Fixed-horizon single-hop round-tagged asynchronous protocol (`5 * t < |P|`) -/

/-- Round-tagged payload exchanged by `asyncApproxProtocol`. -/
@[ext]
structure RoundMsg (K : Type*) where
  /-- Asynchronous round tag `0 ≤ round < R`. -/
  round : ℕ
  /-- Proposed value for `round`. -/
  val : K
  deriving @[expose] DecidableEq

/-- Local state of a process running `asyncApproxProtocol`. Retaining only the first message per
`(round, src)` deduplicates Byzantine replays and equivocations, while buffering messages for all
current and future rounds `st.round ≤ r < R` handles out-of-order asynchronous arrival and ignores
stale messages from already-completed rounds. -/
structure AsyncApproxState (P K : Type*) where
  /-- Current active round (`0 ≤ round ≤ R`); reaches `R` when all `R` rounds finish. -/
  round : ℕ
  /-- Current estimate (`x p` at round `0`, updated by `multisetMidTrim` at each round). -/
  est : K
  /-- First round-`r` value received from each sender `src : P`: `heard r src`. -/
  heard : ℕ → P → Option K

/-- Distinct senders recorded so far by `st` for round `r`. -/
@[expose] def roundSenders {P K : Type*} [Fintype P]
    (st : AsyncApproxState P K) (r : ℕ) : Finset P :=
  Finset.univ.filter fun j => (st.heard r j).isSome

/-- Multiset of values recorded so far by `st` for round `r`. -/
@[expose] def roundValues {P K : Type*} [Fintype P] [Zero K]
    (st : AsyncApproxState P K) (r : ℕ) : Multiset K :=
  (roundSenders st r).val.map fun j => (st.heard r j).getD 0

/-- Record `val` as the round-`r` value heard from `src` in `st`. -/
@[expose] def recordHeard {P K : Type*} [DecidableEq P]
    (st : AsyncApproxState P K) (r : ℕ) (src : P) (val : K) : AsyncApproxState P K :=
  { st with
    heard := Function.update st.heard r (Function.update (st.heard r) src (some val)) }

/-- Output record of a local step of `asyncApproxProtocol`. -/
structure AsyncApproxStepResult (P K : Type*) where
  /-- Updated local internal state. -/
  nextState : AsyncApproxState P K
  /-- Outgoing `(dest, msg)` multiset emitted in this step. -/
  outgoing : Multiset (P × RoundMsg K)
  /-- Value delivered (`some v`) upon completing round `R`. -/
  delivered : Option K

/-- Initial local state of process `p` with input `v` in `asyncApproxProtocol`. -/
@[expose] def asyncApproxInit (P : Type*) {K : Type*} (v : K) : AsyncApproxState P K where
  round := 0
  est := v
  heard _ _ := none

/-- Bounded cascade advancing `st` through consecutive rounds while `st.round < R` and at least
`Fintype.card P - t` distinct senders are buffered for `st.round`. Accumulates outgoing broadcasts
for every intermediate round `< R` entered during the cascade. -/
@[expose] def asyncApproxAdvance {P K : Type*} [Fintype P] [Field K] [LinearOrder K]
    (t R : ℕ) : ℕ → AsyncApproxState P K → AsyncApproxStepResult P K
  | 0, st => ⟨st, 0, if st.round = R then some st.est else none⟩
  | fuel + 1, st =>
    if st.round < R ∧ Fintype.card P - t ≤ (roundSenders st st.round).card then
      let est' := multisetMidTrim t (roundValues st st.round)
      let r' := st.round + 1
      let st' : AsyncApproxState P K := { st with round := r', est := est' }
      let outThis : Multiset (P × RoundMsg K) :=
        if r' < R then broadcastAll P ⟨r', est'⟩ else 0
      let tail := asyncApproxAdvance t R fuel st'
      ⟨tail.nextState, outThis + tail.outgoing, tail.delivered⟩
    else
      ⟨st, 0, if st.round = R then some st.est else none⟩

/-- Local transition handler for `asyncApproxProtocol`. When `R = 0`, the first received message
delivers `st.est` immediately; when `R > 0`, a fresh `(msg.round, src)` with
`st.round ≤ msg.round < R` is buffered and triggers `asyncApproxAdvance` (stale messages with
`msg.round < st.round` or after `st.round = R` are ignored). -/
@[expose] def asyncApproxStep {P K : Type*} [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K]
    (t R : ℕ) (st : AsyncApproxState P K) (src : P) (msg : RoundMsg K) :
    AsyncApproxStepResult P K :=
  if R = 0 then
    ⟨st, 0, some st.est⟩
  else if st.round ≤ msg.round ∧ msg.round < R ∧ (st.heard msg.round src).isNone then
    let st₁ := recordHeard st msg.round src msg.val
    asyncApproxAdvance t R (R - st₁.round) st₁
  else
    ⟨st, 0, none⟩

/-- **Fixed-horizon single-hop asynchronous approximate agreement protocol** (step after the
nonterminating Algorithm $A_0$ in Section 4, p. 509 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], using `multisetMidTrim t`
in place of `f_{2t, t}` and halting after a caller-chosen round horizon `R` rather than Algorithm
$A$'s round-0 `reduce^{2t}` spread estimation and `(v, halted)` tags): at start every process
broadcasts `⟨0, x p⟩`; in each round `r < R`, upon collecting `|P| - t` distinct round-`r` senders,
a process updates its estimate via `multisetMidTrim t`, broadcasts `⟨r + 1, est'⟩` if `r + 1 < R`,
and delivers `est'` once `round = R`. -/
@[expose] def asyncApproxProtocol (P K : Type*) [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K] (t R : ℕ) :
    AsyncProtocol P K (AsyncApproxState P K) (RoundMsg K) where
  init _ v := asyncApproxInit P v
  initMsgs _ v := broadcastAll P ⟨0, v⟩
  next _ st src m := (asyncApproxStep t R st.state src m).nextState
  send _ st src m := (asyncApproxStep t R st.state src m).outgoing
  out _ st src m := (asyncApproxStep t R st.state src m).delivered

/-! ### Private invariant & liveness proofs for `asyncApproxProtocol` -/

section AsyncProofs

variable {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [LinearOrder K]

/-- Ghost proposal reconstructed from `x_p`, `st.round`, and the frozen past buffers `st.heard r`
(`r < st.round`). -/
private def localProposal (t : ℕ) (x_p : K) (st : AsyncApproxState P K) : ℕ → Option K
  | 0 => some x_p
  | r + 1 =>
    if r + 1 ≤ st.round then some (multisetMidTrim t (roundValues st r)) else none

omit [DecidableEq P] in
private lemma localProposal_isSome {t : ℕ} {x_p : K} {st : AsyncApproxState P K} (r : ℕ) :
    (localProposal t x_p st r).isSome ↔ r ≤ st.round := by
  cases r with
  | zero => simp [localProposal]
  | succ u => by_cases hu : u + 1 ≤ st.round <;> simp [localProposal, hu]

omit [DecidableEq P] in
private lemma localProposal_congr {t : ℕ} {x_p : K} {st₁ st₂ : AsyncApproxState P K} {r : ℕ}
    (hr : r ≤ st₁.round) (hle : st₁.round ≤ st₂.round)
    (hheard : ∀ u < st₁.round, st₂.heard u = st₁.heard u) :
    localProposal t x_p st₂ r = localProposal t x_p st₁ r := by
  cases r with
  | zero => rfl
  | succ u =>
    have hu2 : u + 1 ≤ st₂.round := hr.trans hle
    have hrv : roundValues st₂ u = roundValues st₁ u := by
      simp only [roundValues, roundSenders, hheard u hr]
    simp only [localProposal, ite_eq_left hr, ite_eq_left hu2, hrv]

/-- Well-formedness of a single process's local state in `asyncApproxProtocol`. -/
private structure WellFormedLocal (t R : ℕ) (x_p : K) (st : AsyncApproxState P K) : Prop where
  round_le : st.round ≤ R
  prop_round : localProposal t x_p st st.round = some st.est
  past_senders : ∀ r < st.round, Fintype.card P - t ≤ (roundSenders st r).card

omit [DecidableEq P] in
private lemma wellFormedLocal_init {t R : ℕ} (v : K) :
    WellFormedLocal (P := P) t R v (asyncApproxInit P v) where
  round_le := Nat.zero_le R
  prop_round := rfl
  past_senders _ hr := by
    simp only [asyncApproxInit] at hr
    omega

omit [Fintype P] [Field K] [LinearOrder K] in
private lemma recordHeard_heard (st : AsyncApproxState P K) (r : ℕ) (src : P) (val : K)
    (u : ℕ) (j : P) :
    (recordHeard st r src val).heard u j = if u = r ∧ j = src then some val else st.heard u j := by
  by_cases hu : u = r <;> by_cases hj : j = src <;> simp [recordHeard, hu, hj]

private lemma asyncApproxStep_of_fresh {t R : ℕ} {st : AsyncApproxState P K} {src : P}
    {body : RoundMsg K}
    (hfresh : st.round ≤ body.round ∧ body.round < R ∧ (st.heard body.round src).isNone) :
    asyncApproxStep t R st src body =
      asyncApproxAdvance t R (R - st.round) (recordHeard st body.round src body.val) := by
  have hR0 : R ≠ 0 := by omega
  simp only [asyncApproxStep, hR0, hfresh, and_self, ↓reduceIte]
  rfl

private lemma wellFormedLocal_recordHeard {t R : ℕ} {x_p : K} {st : AsyncApproxState P K}
    (hwf : WellFormedLocal t R x_p st) {m_round : ℕ} (hm : st.round ≤ m_round)
    (src : P) (val : K) :
    WellFormedLocal t R x_p (recordHeard st m_round src val) := by
  have hheard_past : ∀ u < st.round, (recordHeard st m_round src val).heard u = st.heard u :=
    fun u hu => funext fun j => by simp [recordHeard_heard, (hu.trans_le hm).ne]
  refine ⟨hwf.round_le, ?_, fun u hu => ?_⟩
  · exact (localProposal_congr (st₁ := st) (st₂ := recordHeard st m_round src val) le_rfl le_rfl
      hheard_past).trans hwf.prop_round
  · simpa only [roundSenders, hheard_past u hu] using hwf.past_senders u hu

omit [DecidableEq P] in
private lemma advance_spec {t R : ℕ} :
    ∀ (fuel : ℕ) (st : AsyncApproxState P K) {x_p : K},
      WellFormedLocal t R x_p st →
      R - st.round ≤ fuel →
      let res := asyncApproxAdvance t R fuel st
      WellFormedLocal t R x_p res.nextState ∧
      st.round ≤ res.nextState.round ∧
      res.nextState.heard = st.heard ∧
      (∀ r, st.round ≤ r → r + 1 ≤ res.nextState.round → r + 1 < R →
        ∀ q : P, (q, ⟨r + 1, multisetMidTrim t (roundValues st r)⟩) ∈ res.outgoing) ∧
      (∀ q m, (q, m) ∈ res.outgoing →
        localProposal t x_p res.nextState m.round = some m.val) ∧
      (res.nextState.round = R ∨
        (roundSenders res.nextState res.nextState.round).card < Fintype.card P - t) ∧
      res.delivered =
        if res.nextState.round = R then some res.nextState.est else none
  | 0, st, _, hwf, hfuel => by
    have hR : st.round = R := by
      have := hwf.round_le
      omega
    dsimp only [asyncApproxAdvance]
    refine ⟨hwf, le_rfl, rfl, fun r _ _ _ => by omega, ?_, Or.inl hR, rfl⟩
    intro _ _ hm
    simp only [Multiset.notMem_zero] at hm
  | fuel + 1, st, x_p, hwf, hfuel => by
    dsimp only
    by_cases hcond : st.round < R ∧ Fintype.card P - t ≤ (roundSenders st st.round).card
    · simp only [asyncApproxAdvance, hcond, and_self, ↓reduceIte]
      set est' := multisetMidTrim t (roundValues st st.round)
      set r' := st.round + 1
      set st' : AsyncApproxState P K := { st with round := r', est := est' }
      have hst'_r : st'.round = st.round + 1 := rfl
      have hwf' : WellFormedLocal t R x_p st' := by
        refine ⟨by omega, ?_, fun u hu => ?_⟩
        · dsimp only [localProposal, st', r', est']
          exact ite_eq_left le_rfl
        · by_cases hur : u = st.round
          · exact hur ▸ hcond.2
          · exact hwf.past_senders u (by omega)
      obtain ⟨hwf_t, hle_t, hheard_t, hstep_t, hout_t, hstop_t, hdel_t⟩ :=
        advance_spec fuel st' hwf' (by omega)
      refine ⟨hwf_t, (Nat.le_succ _).trans hle_t, hheard_t, ?_, ?_, hstop_t, hdel_t⟩
      · intro r hr1 hr2 hrlt q
        by_cases hrr : r = st.round
        · subst hrr
          rw [ite_eq_left hrlt]
          exact Multiset.mem_add.mpr
            (Or.inl (Multiset.mem_map.mpr ⟨q, Finset.mem_val.mpr (Finset.mem_univ q), rfl⟩))
        · exact Multiset.mem_add.mpr (Or.inr (hstep_t r (by omega) hr2 hrlt q))
      · intro q m hm
        rcases Multiset.mem_add.mp hm with hm_head | hm_tail
        · by_cases hrlt : r' < R
          · rw [ite_eq_left hrlt] at hm_head
            obtain ⟨_, _, heq⟩ := Multiset.mem_map.mp hm_head
            rcases (Prod.mk.inj heq).2 with rfl
            dsimp only [localProposal, r']
            rw [ite_eq_left hle_t]
            exact congrArg (fun h => some (multisetMidTrim t
              ((Finset.univ.filter fun j => (h st.round j).isSome).val.map
                fun j => (h st.round j).getD 0))) hheard_t
          · simp only [ite_eq_right hrlt, Multiset.notMem_zero] at hm_head
        · exact hout_t q m hm_tail
    · simp only [asyncApproxAdvance, hcond, ↓reduceIte]
      refine ⟨hwf, le_rfl, trivial, fun r _ _ _ => by omega, ?_, ?_, trivial⟩
      · intro _ _ hm
        simp only [Multiset.notMem_zero] at hm
      · by_cases hrR : st.round = R
        · exact Or.inl hrR
        · exact Or.inr (Nat.lt_of_not_le fun hge => hcond ⟨lt_of_le_of_ne hwf.round_le hrR, hge⟩)

/-- Unified local specification of `asyncApproxStep` across its three message-handling branches
(`R = 0` immediate delivery, fresh active/future-round message triggering `asyncApproxAdvance`, and
stale/duplicate message ignored). Shared by `asyncInv_recvCore` and `tr_state_mono`. -/
private lemma asyncApproxStep_spec {t R : ℕ} {st : AsyncApproxState P K} {x_p : K}
    (hwf : WellFormedLocal t R x_p st) (src : P) (msg : RoundMsg K) :
    let res := asyncApproxStep t R st src msg
    WellFormedLocal t R x_p res.nextState ∧
    st.round ≤ res.nextState.round ∧
    (∀ r v, localProposal t x_p st r = some v →
      localProposal t x_p res.nextState r = some v) ∧
    (∀ r j v, st.heard r j = some v → res.nextState.heard r j = some v) ∧
    (∀ r j v, res.nextState.heard r j = some v →
      st.heard r j = some v ∨ (r = msg.round ∧ j = src ∧ v = msg.val)) ∧
    (∀ q m, (q, m) ∈ res.outgoing →
      localProposal t x_p res.nextState m.round = some m.val) ∧
    (res.nextState = st ∨ res.nextState.round = R ∨
      (roundSenders res.nextState res.nextState.round).card < Fintype.card P - t) ∧
    (∀ v, res.delivered = some v → localProposal t x_p res.nextState R = some v) ∧
    (0 < R → (res.nextState.round = R ↔ st.round = R ∨ res.delivered.isSome)) := by
  dsimp only
  by_cases hR0 : R = 0
  · subst hR0
    have hst0 : st.round = 0 := Nat.le_zero.mp hwf.round_le
    simp only [asyncApproxStep, ↓reduceIte]
    refine ⟨hwf, le_rfl, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => Or.inl h,
      fun _ _ hm => (Multiset.notMem_zero _ hm).elim, Or.inl trivial,
      fun v hv => by simpa only [hst0, Option.some.inj hv] using hwf.prop_round,
      fun h0 => by omega⟩
  by_cases hfresh : st.round ≤ msg.round ∧ msg.round < R ∧ (st.heard msg.round src).isNone
  · rw [asyncApproxStep_of_fresh hfresh]
    set st₁ := recordHeard st msg.round src msg.val
    obtain ⟨hwf_n, hle, hheard_eq, _, hout_n, hstop_n, hdel_n⟩ :=
      advance_spec (t := t) (R := R) (R - st.round) st₁
        (wellFormedLocal_recordHeard hwf hfresh.1 src msg.val) le_rfl
    refine ⟨hwf_n, hle, fun r v hv => ?_, fun r j v hv => ?_, fun r j v hv => ?_, hout_n,
      Or.inr hstop_n, fun v hv => ?_, fun _ => ?_⟩
    · have hr : r ≤ st.round := (localProposal_isSome r).mp (Option.isSome_iff_exists.mpr ⟨v, hv⟩)
      refine (localProposal_congr hr hle fun u hu => funext fun j => ?_).trans hv
      have hne : u ≠ msg.round := (hu.trans_le hfresh.1).ne
      simp [hheard_eq, st₁, recordHeard_heard, hne]
    · rw [hheard_eq]
      simp only [st₁, recordHeard_heard]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        simp [hv] at hfresh
      · exact hv
    · rw [hheard_eq] at hv
      simp only [st₁, recordHeard_heard] at hv
      split_ifs at hv with h
      · exact Or.inr ⟨h.1, h.2, (Option.some.inj hv).symm⟩
      · exact Or.inl hv
    · rw [hdel_n] at hv
      split_ifs at hv with hrR
      simpa only [hrR, Option.some.inj hv] using hwf_n.prop_round
    · have hne : st.round ≠ R := (hfresh.1.trans_lt hfresh.2.1).ne
      rw [hdel_n]
      split_ifs with hrR <;> simp [hne, hrR]
  · simp only [asyncApproxStep, hR0, hfresh, ↓reduceIte]
    exact ⟨hwf, le_rfl, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => Or.inl h,
      fun _ _ hm => (Multiset.notMem_zero _ hm).elim, Or.inl trivial,
      (fun _ hv => by cases hv), (fun _ => by simp)⟩

/-- Global reachable-state invariant of `asyncApproxProtocol`. -/
private structure AsyncInv (F : Finset P) (t R : ℕ) (x : P → K)
    (s : State P (AsyncApproxState P K) (RoundMsg K) K) : Prop where
  wf : ∀ p ∉ F, WellFormedLocal t R (x p) (s.proc p).state
  msgs_auth : ∀ e ∈ s.msgs, e.src ∉ F ∧
    localProposal t (x e.src) (s.proc e.src).state e.body.round = some e.body.val
  heard_auth : ∀ p ∉ F, ∀ j ∉ F, ∀ r v,
    (s.proc p).state.heard r j = some v →
      localProposal t (x j) (s.proc j).state r = some v
  stop_cond : 1 ≤ Fintype.card P - t → ∀ p ∉ F,
    (s.proc p).state.round = R ∨
      (roundSenders (s.proc p).state (s.proc p).state.round).card < Fintype.card P - t
  out_spec : ∀ p ∉ F,
    (∀ v, s.ProcDecided p v → localProposal t (x p) (s.proc p).state R = some v) ∧
    (0 < R → ((s.proc p).state.round = R ↔ (s.proc p).out.isSome))

private lemma asyncInv_start (F : Finset P) (t R : ℕ) (x : P → K) :
    AsyncInv F t R x ((asyncApproxProtocol P K t R).start F x) := by
  refine ⟨fun p _ => wellFormedLocal_init (x p), ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Multiset.mem_bind.mp he with ⟨p, -, hp⟩
    split_ifs at hp with hpF
    · exact (Multiset.notMem_zero e hp).elim
    · obtain ⟨hsrc, hbody⟩ := mem_map_tagSender_broadcastAll.mp hp
      exact ⟨hsrc ▸ hpF, by simp [hsrc, hbody, localProposal]⟩
  · rintro _ _ _ _ _ _ ⟨⟩
  · exact fun h1 _ _ => Or.inr (by
      simp only [AsyncProtocol.start, asyncApproxProtocol, asyncApproxInit, roundSenders,
        Option.isSome_none, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
      omega)
  · exact fun _ _ => ⟨by simp [State.ProcDecided, AsyncProtocol.start],
      fun hR => by simp [AsyncProtocol.start, asyncApproxProtocol, asyncApproxInit, hR.ne]⟩

/-- Single-message reception helper preserving `AsyncInv` across both `deliver` and `byzRecv`. -/
private lemma asyncInv_recvCore {F : Finset P} {t R : ℕ} {x : P → K}
    {s : State P (AsyncApproxState P K) (RoundMsg K) K} (hinv : AsyncInv F t R x s)
    {src dest : P} {body : RoundMsg K} {msgsBase : Multiset (Envelope P (RoundMsg K))}
    (hdest : dest ∉ F)
    (hbase : ∀ e ∈ msgsBase, e ∈ s.msgs)
    (hsrc_auth : src ∉ F →
      localProposal t (x src) (s.proc src).state body.round = some body.val) :
    AsyncInv F t R x
      ((asyncApproxProtocol P K t R).recvCore src dest body msgsBase s) := by
  set s' := (asyncApproxProtocol P K t R).recvCore src dest body msgsBase s
  set res := asyncApproxStep t R (s.proc dest).state src body
  have hother : ∀ q ≠ dest, s'.proc q = s.proc q := fun q hq => ite_eq_right hq
  have hstate : (s'.proc dest).state = res.nextState :=
    congrArg ProcState.state (ite_eq_left rfl)
  have hout : (s'.proc dest).out =
      if (s.proc dest).out.isNone then res.delivered else (s.proc dest).out :=
    congrArg ProcState.out (ite_eq_left rfl)
  obtain ⟨hwf_n, _, hprop_mono_dest, _, hheard_from, hout_n, hstop_n, hdel_prop, hdel_round⟩ :=
    asyncApproxStep_spec (t := t) (R := R) (hinv.wf dest hdest) src body
  have hprop_mono : ∀ q r v, localProposal t (x q) (s.proc q).state r = some v →
      localProposal t (x q) (s'.proc q).state r = some v := fun q r v hv => by
    rcases eq_or_ne q dest with rfl | hq
    · rw [hstate]
      exact hprop_mono_dest r v hv
    · rwa [hother q hq]
  refine ⟨fun p hpF => ?_, fun e he => ?_, fun p hpF j hjF r v hv => ?_, fun h1 p hpF => ?_,
    fun p hpF => ?_⟩
  · rcases eq_or_ne p dest with rfl | hpd
    · rwa [hstate]
    · rw [hother p hpd]
      exact hinv.wf p hpF
  · rcases Multiset.mem_add.mp (he : e ∈ msgsBase + res.outgoing.map (tagSender dest)) with
      he_old | he_new
    · obtain ⟨hsrcF, hprop_old⟩ := hinv.msgs_auth e (hbase e he_old)
      exact ⟨hsrcF, hprop_mono _ _ _ hprop_old⟩
    · obtain ⟨⟨q, m⟩, hqm, rfl⟩ := Multiset.mem_map.mp he_new
      exact ⟨hdest, by simpa only [tagSender_src, tagSender_body, hstate] using hout_n q m hqm⟩
  · rcases eq_or_ne p dest with rfl | hpd
    · rw [hstate] at hv
      rcases hheard_from r j v hv with hold | ⟨rfl, rfl, rfl⟩
      · exact hprop_mono j r v (hinv.heard_auth p hdest j hjF r v hold)
      · exact hprop_mono j _ _ (hsrc_auth hjF)
    · rw [hother p hpd] at hv
      exact hprop_mono j r v (hinv.heard_auth p hpF j hjF r v hv)
  · rcases eq_or_ne p dest with rfl | hpd
    · rw [hstate]
      exact hstop_n.elim (fun hsame => hsame ▸ hinv.stop_cond h1 p hdest) id
    · rw [hother p hpd]
      exact hinv.stop_cond h1 p hpF
  · rcases eq_or_ne p dest with rfl | hpd
    · simp only [State.ProcDecided, hstate, hout]
      refine ⟨fun v hv => ?_, fun hR => ?_⟩
      · cases hso : (s.proc p).out with
        | none =>
          simp only [hso, Option.isNone_none, ↓reduceIte] at hv
          exact hdel_prop v hv
        | some v₀ =>
          simp only [hso, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hv
          exact hprop_mono_dest R v (hv ▸ (hinv.out_spec p hdest).1 v₀ hso)
      · rw [hdel_round hR, (hinv.out_spec p hdest).2 hR]
        cases (s.proc p).out <;> simp [res]
    · simpa only [State.ProcDecided, hother p hpd] using hinv.out_spec p hpF

private lemma asyncInv_reachable {F : Finset P} {t R : ℕ} {x : P → K}
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s) :
    AsyncInv F t R x s := by
  obtain ⟨xl, hxl⟩ := hr
  have htr : ((asyncApproxProtocol P K t R).lts F).TrInv (AsyncInv F t R x) := by
    intro s₁ a s₂ hstep hinv
    cases a with
    | deliver e =>
      obtain ⟨he_mem, he_dest, rfl⟩ := hstep
      exact asyncInv_recvCore hinv he_dest (fun _ => Multiset.mem_of_mem_erase)
        fun _ => (hinv.msgs_auth e he_mem).2
    | byzRecv src dest body =>
      obtain ⟨hsrcF, hdest, rfl⟩ := hstep
      exact asyncInv_recvCore hinv hdest (fun _ hm => hm) (absurd hsrcF)
    | stutter => exact hstep ▸ hinv
  exact LTS.mtrInv_of_trInv htr _ _ _ hxl (asyncInv_start F t R x)

/-! ### Monotonicity and round-by-round liveness helpers along `AdmissibleRun` -/

private lemma tr_state_mono {F : Finset P} {t R : ℕ} {x : P → K}
    {s₁ s₂ : State P (AsyncApproxState P K) (RoundMsg K) K}
    {a : Action P (RoundMsg K)} (hwf : ∀ p ∉ F, WellFormedLocal t R (x p) (s₁.proc p).state)
    (htr : ((asyncApproxProtocol P K t R).lts F).Tr s₁ a s₂) {p : P} (hpF : p ∉ F) :
    (s₁.proc p).state.round ≤ (s₂.proc p).state.round ∧
    (∀ r j, ((s₁.proc p).state.heard r j).isSome → ((s₂.proc p).state.heard r j).isSome) := by
  rcases AsyncProtocol.tr_eq_or_recvCore _ htr with rfl | ⟨src, dest, body, base, rfl⟩
  · exact ⟨le_rfl, fun _ _ h => h⟩
  simp only [AsyncProtocol.recvCore, AsyncProtocol.updateProc, asyncApproxProtocol]
  rcases eq_or_ne p dest with rfl | hpd
  · obtain ⟨_, h1, _, h3, _, _, _, _, _⟩ :=
      asyncApproxStep_spec (t := t) (R := R) (hwf p hpF) src body
    simp only [↓reduceIte]
    refine ⟨h1, fun r j hs => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp [h3 r j v hv]
  · simp [hpd]

private lemma omega_state_mono {F : Finset P} {t R : ℕ} {x : P → K}
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {p : P} (hpF : p ∉ F) :
    ((ss k₁).proc p).state.round ≤ ((ss k₂).proc p).state.round ∧
    (∀ r j, (((ss k₁).proc p).state.heard r j).isSome →
      (((ss k₂).proc p).state.heard r j).isSome) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨le_rfl, fun _ _ h => h⟩
  | succ d ih =>
    have hwf := (asyncInv_reachable
      ((asyncApproxProtocol P K t R).admissibleRun_reachable ha (k₁ + d))).wf
    obtain ⟨hr1, hh1⟩ := ih (Nat.le_add_right k₁ d)
    obtain ⟨hr2, hh2⟩ := tr_state_mono hwf (ha.2.1 (k₁ + d)) hpF
    exact ⟨hr1.trans hr2, fun r j h => hh2 r j (hh1 r j h)⟩

private lemma mem_start_msgs {F : Finset P} {t R : ℕ} {x : P → K} {q : P} (hqF : q ∉ F)
    (p : P) :
    (⟨q, p, ⟨0, x q⟩⟩ : Envelope P (RoundMsg K)) ∈
      ((asyncApproxProtocol P K t R).start F x).msgs := by
  simp only [AsyncProtocol.start, asyncApproxProtocol, Multiset.mem_bind, Finset.mem_val,
    Finset.mem_univ, true_and]
  exact ⟨q, by simpa only [hqF, ↓reduceIte] using mem_broadcastAll_tag q p (RoundMsg.mk 0 (x q))⟩

/-- Whenever honest `q ∉ F` has reached round `r < R` by step `m`, `q` emitted a round-`r`
envelope to `p` into `(ss k₀).msgs` at some step `k₀ ≤ m`. -/
private lemma exists_round_msg_emitted {F : Finset P} {t R : ℕ} {x : P → K}
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {r : ℕ} (hrR : r < R) {q : P} (hqF : q ∉ F) (p : P) :
    ∀ m, r ≤ ((ss m).proc q).state.round →
      ∃ k₀ ≤ m, ∃ v : K, (⟨q, p, ⟨r, v⟩⟩ : Envelope P (RoundMsg K)) ∈ (ss k₀).msgs
  | 0, hr0 => by
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero (by rwa [ha.1] at hr0)
    exact ⟨0, le_rfl, x q, ha.1 ▸ mem_start_msgs hqF p⟩
  | m + 1, hrm => by
    by_cases hprev : r ≤ ((ss m).proc q).state.round
    · obtain ⟨k₀, hk₀, v, hv⟩ := exists_round_msg_emitted ha hrR hqF p m hprev
      exact ⟨k₀, hk₀.trans (Nat.le_succ m), v, hv⟩
    · have hlt : ((ss m).proc q).state.round < r := Nat.lt_of_not_le hprev
      have hr_pos : 0 < r := Nat.zero_lt_of_lt hlt
      have htr := ha.2.1 m
      have hwfm := (asyncInv_reachable
        ((asyncApproxProtocol P K t R).admissibleRun_reachable ha m)).wf q hqF
      -- Extract the single step on `q` that increased `q`'s round across `r`.
      rcases AsyncProtocol.tr_eq_or_recvCore _ htr with hnext | ⟨src, dest, body, base, hnext⟩
      · exact absurd (hnext ▸ hrm) hprev
      by_cases hqd : q = dest
      swap
      · simp only [hnext, AsyncProtocol.recvCore, hqd, ↓reduceIte] at hrm
        omega
      subst hqd
      set st₀ := ((ss m).proc q).state
      have hrm' : r ≤ (asyncApproxStep t R st₀ src body).nextState.round := by
        simpa only [hnext, AsyncProtocol.recvCore, AsyncProtocol.updateProc,
          asyncApproxProtocol, ↓reduceIte, st₀] using hrm
      by_cases hfresh :
          st₀.round ≤ body.round ∧ body.round < R ∧ (st₀.heard body.round src).isNone
      · have hstep_eq := asyncApproxStep_of_fresh (t := t) hfresh
        set st₁ := recordHeard st₀ body.round src body.val
        have hst₁_r : st₁.round = st₀.round := rfl
        rw [hstep_eq] at hrm'
        obtain ⟨_, _, _, hstep_n, _, _, _⟩ := advance_spec (t := t) (R := R) (R - st₀.round) st₁
          (wellFormedLocal_recordHeard hwfm hfresh.1 src body.val) le_rfl
        have hmem_out := hstep_n (r - 1) (by omega) (by omega) (by omega) p
        rw [Nat.sub_add_cancel hr_pos] at hmem_out
        refine ⟨m + 1, le_rfl, multisetMidTrim t (roundValues st₁ (r - 1)), ?_⟩
        rw [hnext]
        change _ ∈ base + (asyncApproxStep t R st₀ src body).outgoing.map (tagSender q)
        rw [hstep_eq, Multiset.mem_add]
        exact Or.inr (Multiset.mem_map.mpr
          ⟨(p, ⟨r, multisetMidTrim t (roundValues st₁ (r - 1))⟩), hmem_out, rfl⟩)
      · have hR0 : R ≠ 0 := (hr_pos.trans hrR).ne'
        simp only [asyncApproxStep, hR0, hfresh, ↓reduceIte] at hrm'
        omega

/-- Once `⟨q, p, ⟨r, v⟩⟩` (`r < R`, `p ∉ F`) enters `(ss k₀).msgs` in a fair run, at
some step `J` process `p` either has already advanced past round `r` (`r < round`) or has recorded
`q` in `heard r`. -/
private lemma exists_round_gt_or_heard_isSome {F : Finset P} {t R : ℕ} {x : P → K}
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {k₀ r : ℕ} (hrR : r < R) {q p : P} (hpF : p ∉ F) {v : K}
    (he_mem : (⟨q, p, ⟨r, v⟩⟩ : Envelope P (RoundMsg K)) ∈ (ss k₀).msgs) :
    ∃ J, r < ((ss J).proc p).state.round ∨ (((ss J).proc p).state.heard r q).isSome := by
  let e : Envelope P (RoundMsg K) := ⟨q, p, ⟨r, v⟩⟩
  obtain ⟨j, _, hj⟩ := ha.2.2 e hpF k₀ he_mem
  have htr : ((asyncApproxProtocol P K t R).lts F).Tr (ss j) (.deliver e) (ss (j + 1)) :=
    hj ▸ ha.2.1 j
  obtain ⟨_, _, hnext⟩ := htr
  refine ⟨j + 1, ?_⟩
  have hwf_j := (asyncInv_reachable
    ((asyncApproxProtocol P K t R).admissibleRun_reachable ha j)).wf p hpF
  by_cases hr_past : r < ((ss j).proc p).state.round
  · exact Or.inl (lt_of_lt_of_le hr_past (omega_state_mono ha (Nat.le_add_right j 1) hpF).1)
  · have hr_ge : ((ss j).proc p).state.round ≤ r := Nat.le_of_not_lt hr_past
    by_cases hprev_some : (((ss j).proc p).state.heard r q).isSome
    · exact Or.inr ((omega_state_mono ha (Nat.le_add_right j 1) hpF).2 r q hprev_some)
    · have hnone : (((ss j).proc p).state.heard r q).isNone :=
        Option.not_isSome_iff_eq_none.mp hprev_some ▸ Option.isNone_none
      refine Or.inr ?_
      set st₀ := ((ss j).proc p).state
      have hproc_p : (((asyncApproxProtocol P K t R).recvHonest e (ss j)).proc p).state =
          (asyncApproxStep t R st₀ q ⟨r, v⟩).nextState := by
        simp only [e, st₀, AsyncProtocol.recvHonest, AsyncProtocol.recvCore,
          AsyncProtocol.updateProc, asyncApproxProtocol, ↓reduceIte]
      rw [hnext, hproc_p, asyncApproxStep_of_fresh (src := q) (body := ⟨r, v⟩) ⟨hr_ge, hrR, hnone⟩]
      obtain ⟨_, _, hheard_eq, _, _, _, _⟩ := advance_spec (t := t) (R := R) (R - st₀.round)
        (recordHeard st₀ r q v) (wellFormedLocal_recordHeard hwf_j hr_ge q v) le_rfl
      simp [hheard_eq, recordHeard_heard]

/-! ### Public correctness theorems for `asyncApproxProtocol` -/

/-- **Asynchronous fair-delivery termination:** when `F.card ≤ t` and `t < Fintype.card P` (so in
particular whenever `5 * t < Fintype.card P`), in every admissible (fair) execution of
`asyncApproxProtocol P K t R` every correct process `i ∉ F` eventually outputs a value. -/
theorem asyncApproxProtocol_terminates {t R : ℕ} (ht : t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) (x : P → K)
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {i : P} (hiF : i ∉ F) :
    ∃ n v, (ss n).ProcDecided i v := by
  by_cases hR0 : R = 0
  · subst hR0
    let e : Envelope P (RoundMsg K) := ⟨i, i, ⟨0, x i⟩⟩
    obtain ⟨j, _, hj⟩ := ha.2.2 e hiF 0 (ha.1 ▸ mem_start_msgs hiF i)
    have htr : ((asyncApproxProtocol P K t 0).lts F).Tr (ss j) (.deliver e) (ss (j + 1)) :=
      hj ▸ ha.2.1 j
    obtain ⟨_, _, hnext⟩ := htr
    cases hout : ((ss j).proc i).out with
    | some v =>
      exact ⟨j, v, hout⟩
    | none =>
      exact ⟨j + 1, ((ss j).proc i).state.est, by
        simp [State.ProcDecided, hnext, AsyncProtocol.recvHonest, AsyncProtocol.recvCore,
          AsyncProtocol.updateProc, asyncApproxProtocol, asyncApproxStep, e, hout]⟩
  · have hR : 0 < R := Nat.pos_of_ne_zero hR0
    have h1 : 1 ≤ Fintype.card P - t := by omega
    -- Prove by induction on `r ≤ R` that all correct processes eventually reach round `r`.
    have hall_reach (r : ℕ) (hr_le : r ≤ R) : ∃ K_r, ∀ k, K_r ≤ k → ∀ p ∉ F,
        r ≤ ((ss k).proc p).state.round := by
      induction r with
      | zero => exact ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
      | succ r ih =>
        have hr_lt : r < R := Nat.lt_of_succ_le hr_le
        obtain ⟨K_r, hK_r⟩ := ih hr_lt.le
        have hex_pair : ∀ qp : P × P, ∃ J : ℕ, qp.1 ∉ F → qp.2 ∉ F →
            r < ((ss J).proc qp.2).state.round ∨
              (((ss J).proc qp.2).state.heard r qp.1).isSome := by
          intro ⟨q, p⟩
          by_cases hqp : q ∉ F ∧ p ∉ F
          · obtain ⟨k₀, _, v, he_mem⟩ :=
              exists_round_msg_emitted ha hr_lt hqp.1 p K_r (hK_r K_r le_rfl q hqp.1)
            obtain ⟨J, hJ⟩ := exists_round_gt_or_heard_isSome ha hr_lt hqp.2 he_mem
            exact ⟨J, fun _ _ => hJ⟩
          · exact ⟨0, fun hq hp => absurd ⟨hq, hp⟩ hqp⟩
        choose Jfn hJfn using hex_pair
        refine ⟨max K_r ((Finset.univ ×ˢ Finset.univ).sup Jfn), fun k hk p hpF => ?_⟩
        have hp_ge_r : r ≤ ((ss k).proc p).state.round := hK_r k ((le_max_left _ _).trans hk) p hpF
        by_contra hp_gt
        have hall_heard : Finset.univ \ F ⊆ roundSenders ((ss k).proc p).state r := fun q hqH => by
          have hdisj := hJfn (q, p) (Finset.mem_sdiff.mp hqH).2 hpF
          dsimp only at hdisj
          obtain ⟨hrmono, hhmono⟩ := omega_state_mono ha ((Finset.le_sup ((Finset.mem_product
            (p := (q, p))).mpr ⟨Finset.mem_univ q, Finset.mem_univ p⟩)).trans
              ((le_max_right _ _).trans hk)) hpF
          rcases hdisj with hr_already | hsome
          · omega
          · simpa only [roundSenders, Finset.mem_filter, Finset.mem_univ, true_and] using
              hhmono r q hsome
        have hcard := Finset.card_le_card hall_heard
        rw [Finset.card_univ_sdiff] at hcard
        have heq_r : ((ss k).proc p).state.round = r := by omega
        have hstop := (asyncInv_reachable
          ((asyncApproxProtocol P K t R).admissibleRun_reachable ha k)).stop_cond h1 p hpF
        rw [heq_r] at hstop
        omega
    obtain ⟨K_R, hK_R⟩ := hall_reach R le_rfl
    have hinv_KR := asyncInv_reachable
      ((asyncApproxProtocol P K t R).admissibleRun_reachable ha K_R)
    have hround_eq : ((ss K_R).proc i).state.round = R :=
      le_antisymm (hinv_KR.wf i hiF).round_le (hK_R K_R le_rfl i hiF)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (((hinv_KR.out_spec i hiF).2 hR).mp hround_eq)
    exact ⟨K_R, v, hv⟩

section AsyncOrderedField

variable [IsStrictOrderedRing K]

private lemma asyncApprox_exists_Icc {t R : ℕ} (h5t : 5 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {x : P → K}
    {lo hi : K} (hlh : lo ≤ hi) (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi)
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s) :
    ∃ lo_R hi_R : K,
      lo ≤ lo_R ∧ lo_R ≤ hi_R ∧ hi_R ≤ hi ∧
      hi_R - lo_R ≤ (hi - lo) / 2 ^ R ∧
      ∀ i ∉ F, ∀ v, s.ProcDecided i v → v ∈ Set.Icc lo_R hi_R := by
  have hinv := asyncInv_reachable hr
  let prop : ℕ → P → Option K := fun r p => localProposal t (x p) (s.proc p).state r
  obtain ⟨lo_R, hi_R, hlo, hlh_R, hhi, hw, hmem⟩ :=
    exists_Icc_of_roundMidTrim (P := P) (K := K) (F := F) (t := t) (m := Fintype.card P - t)
      hF (by omega) (prop := prop) hlh
      (fun p hpF v hv => by
        dsimp only [prop, localProposal] at hv
        exact (Option.some.inj hv.symm) ▸ hx p hpF)
      (fun r p hpF w hw => by
        dsimp only [prop, localProposal] at hw
        by_cases hr_le : r + 1 ≤ (s.proc p).state.round
        · rw [ite_eq_left hr_le, Option.some.injEq] at hw
          refine ⟨roundSenders (s.proc p).state r,
            fun q => ((s.proc p).state.heard r q).getD 0,
            (hinv.wf p hpF).past_senders r hr_le, hw.symm, fun q hqS hqF => ?_⟩
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hqS).2
          exact ⟨v, hinv.heard_auth p hpF q hqF r v hv, by simp only [hv, Option.getD_some]⟩
        · rw [ite_eq_right hr_le] at hw
          cases hw)
      R
  refine ⟨lo_R, hi_R, hlo, hlh_R, hhi, hw, fun i hiF v hdec => ?_⟩
  exact hmem i hiF v ((hinv.out_spec i hiF).1 v hdec)

/-- **Asynchronous convex-hull validity:** when `5 * t < Fintype.card P`, in every reachable state
`s` of `asyncApproxProtocol P K t R`, if all correct inputs lie in `[lo, hi]`, then any value `v`
decided by a correct process `i ∉ F` lies in `[lo, hi]`. -/
theorem asyncApproxProtocol_mem_Icc {t R : ℕ} (h5t : 5 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {x : P → K}
    {lo hi : K} (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi)
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s)
    {i : P} (hiF : i ∉ F) {v : K} (hdec : s.ProcDecided i v) :
    v ∈ Set.Icc lo hi := by
  have hlh : lo ≤ hi := (hx i hiF).1.trans (hx i hiF).2
  obtain ⟨lo_R, hi_R, hlo, _, hhi, _, hmem⟩ := asyncApprox_exists_Icc h5t hF hlh hx hr
  exact ⟨hlo.trans (hmem i hiF v hdec).1, (hmem i hiF v hdec).2.trans hhi⟩

/-- **Asynchronous multi-round contraction:** when `5 * t < Fintype.card P`, in every reachable
state `s` of `asyncApproxProtocol P K t R`, if all correct inputs lie in `[lo, hi]`, then any two
values `v₁, v₂` decided by correct processes `i, j ∉ F` satisfy `|v₁ - v₂| ≤ (hi - lo) / 2 ^ R`. -/
theorem asyncApproxProtocol_abs_sub_le {t R : ℕ} (h5t : 5 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {x : P → K}
    {lo hi : K} (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi)
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s)
    {i j : P} (hiF : i ∉ F) (hjF : j ∉ F)
    {v₁ v₂ : K} (h₁ : s.ProcDecided i v₁) (h₂ : s.ProcDecided j v₂) :
    |v₁ - v₂| ≤ (hi - lo) / 2 ^ R := by
  have hlh : lo ≤ hi := (hx i hiF).1.trans (hx i hiF).2
  obtain ⟨lo_R, hi_R, _, _, _, hw, hmem⟩ := asyncApprox_exists_Icc h5t hF hlh hx hr
  obtain ⟨h1_lo, h1_hi⟩ := hmem i hiF v₁ h₁
  obtain ⟨h2_lo, h2_hi⟩ := hmem j hjF v₂ h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Unit-interval, fixed-horizon step toward `#7116` and `#3261` (after Algorithm $A_0$ in Section 4
of [Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]): when
`5 * t < Fintype.card P` and `(1 : K) / 2 ^ R ≤ ε`, `asyncApproxProtocol P K t R` achieves
`SolvesUnitAsyncApproxAgreement t ε`. -/
theorem solvesUnitAsyncApproxAgreement_asyncApprox {t R : ℕ} {ε : K}
    (h5t : 5 * t < Fintype.card P) (hR : (1 : K) / 2 ^ R ≤ ε) :
    (asyncApproxProtocol P K t R).SolvesUnitAsyncApproxAgreement t ε where
  termination _ hF x _ _ _ ha _ hiF :=
    asyncApproxProtocol_terminates (by omega) hF x ha hiF
  validity _ hF _ _ _ _ hIcc _ hr _ hiF _ hv :=
    asyncApproxProtocol_mem_Icc h5t hF hIcc hr hiF hv
  agreement _ hF _ hx _ hr _ hiF _ hjF _ _ h₁ h₂ :=
    le_trans (by simpa only [sub_zero] using
      asyncApproxProtocol_abs_sub_le h5t hF hx hr hiF hjF h₁ h₂) hR

end AsyncOrderedField

end AsyncProofs

/-- **Unit-interval fixed-horizon asynchronous approximate Byzantine agreement** (milestone step
toward `#7116` and `#3261` after Algorithm $A_0$ in Section 4, p. 509 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], rather than that paper's
unbounded-input, dynamically halting Algorithm $A$ / Theorem 2): over any Archimedean linearly
ordered field `K`, for every `0 < ε` and `Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P`, there
exists a deterministic asynchronous protocol solving `SolvesUnitAsyncApproxAgreement t ε`
(`AsyncProtocol.ownInput` for `|P| ≤ 1`, and fixed-horizon `asyncApproxProtocol P K t R` with
`(1 : K) / 2 ^ R ≤ ε` for `5 * t < |P|`), contrasting with exact consensus impossibility
(`Cslib.FLP`) even on `[0, 1]` inputs. -/
theorem exists_solvesUnitAsyncApproxAgreement.{u, v} (P : Type u) (K : Type v)
    [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    (t : ℕ) {ε : K} (hε : 0 < ε) (hn : Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P) :
    ∃ (S : Type (max u v)) (M : Type v) (_ : DecidableEq M) (π : AsyncProtocol P K S M),
      π.SolvesUnitAsyncApproxAgreement t ε := by
  rcases hn with h1 | h5t
  · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
    exact ⟨ULift.{u} K, PUnit.{v + 1}, inferInstance, AsyncProtocol.ownInput P K,
      AsyncProtocol.solvesUnitAsyncApproxAgreement_ownInput t hε.le⟩
  · obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : K) < 1)
    exact ⟨AsyncApproxState P K, RoundMsg K, inferInstance, asyncApproxProtocol P K t R,
      solvesUnitAsyncApproxAgreement_asyncApprox h5t (one_div_pow (2 : K) R ▸ hR.le)⟩

end Cslib.Distributed.ApproxAgreement
