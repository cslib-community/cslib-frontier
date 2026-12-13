/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.Model
import CslibFrontier.Tactic.FinsetCard

/-!
# Crash/Omission 3-Subround View-Locking Protocol and Pre-GST Safety (`2 * t < |P|`)

Operational definition and unconditional pre-`GST` safety proofs for the three-subround
rotating-coordinator crash/omission quorum-locking consensus protocol (`omissionQuorumProtocol`)
for the basic round model of [Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988].

Single-honest-view termination lives in
`CslibFrontier.Computability.Distributed.PartialSynchrony.Termination`, and post-`GST` bounded
termination lives in `CslibFrontier.Computability.Distributed.PartialSynchrony.Liveness`.

## Main definitions

* `Cslib.Distributed.PartialSynchrony.OmissionViewMsg`, `OmissionViewState`, `omissionSend`,
  `acceptsOmissionProposal`, `omissionUpdate`, `omissionQuorumProtocol`, `omissionIncoming`:
  three-subround crash/omission protocol definitions.

## Main results

* `Cslib.Distributed.PartialSynchrony.omission_irrevocable`, `omission_agreement`,
  `omission_validity`: unconditional pre-GST irrevocability, global agreement, and strong
  unanimity for `omissionQuorumProtocol`.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Crash/omission 3-subround view-locking protocol (`2 * t < Fintype.card P`) -/

/-- Messages exchanged by `omissionQuorumProtocol` across the 3 subrounds of each view `v`. -/
inductive OmissionViewMsg (V : Type*) where
  /-- Subround 0: sender's initial value and current highest `ViewLock`, if any. -/
  | status (initVal : V) (locked : Option (ViewLock V))
  /-- Subround 1: coordinator proposal for view `v`. -/
  | propose (view : ℕ) (prop : Proposal V)
  /-- Subround 2: acknowledgment that the sender locked `(view, val)`. -/
  | ack (view : ℕ) (val : V)
  /-- Placeholder sent by non-coordinators in Subround 1 or silent voters in Subround 2. -/
  | idle
  deriving @[expose] DecidableEq

/-- Local state of a process running `omissionQuorumProtocol`. -/
structure OmissionViewState (V : Type*) where
  /-- Process's initial input value. -/
  input : V
  /-- Highest `(view, val)` lock acquired upon accepting a proposal (`none` initially). -/
  locked : Option (ViewLock V)
  /-- Write-once consensus decision (`none` until `n - t` acknowledgments are observed). -/
  decided : Option V
  /-- Subround 0 → 1 proposal prepared if this process is the view coordinator. -/
  leaderProposal : Option (Proposal V)
  /-- Subround 1 → 2 acknowledgment value, if a proposal was accepted in Subround 1. -/
  myAck : Option V
  deriving @[expose] DecidableEq

/-- Outgoing message of `omissionQuorumProtocol` in round `r` (`v = r / 3`, subround `r % 3`). -/
@[expose] def omissionSend {P V : Type*} [DecidableEq P]
    (leader : ℕ → P) (r : ℕ) (i : P) (st : OmissionViewState V) : OmissionViewMsg V :=
  let v := r / 3
  match r % 3 with
  | 0 => .status st.input st.locked
  | 1 =>
    if i = leader v then
      match st.leaderProposal with
      | some prop => .propose v prop
      | none => .idle
    else .idle
  | _ =>
    match st.myAck with
    | some val => .ack v val
    | none => .idle

/-- Whether an omission-protocol voter in state `st` accepts `prop` in view `v` (`v' = v`). -/
@[expose] def acceptsOmissionProposal {V : Type*} [DecidableEq V]
    (v v' : ℕ) (st : OmissionViewState V) (prop : Proposal V) : Bool :=
  decide (v' = v) &&
  match st.locked, prop.certView with
  | none, _ => true
  | some lk, none => decide (prop.val = lk.val)
  | some lk, some u => decide (prop.val = lk.val ∨ lk.view ≤ u)

/-- Extracts a view-`v` `.ack` payload. -/
@[expose] def extractAck {V : Type*} (v : ℕ) : Option (OmissionViewMsg V) → Option V
  | some (.ack v' val) => if v' = v then some val else none
  | _ => none

/-- Whether a received `OmissionViewMsg` is a Subround-0 `.status` message. -/
@[expose] def isOmissionStatus {V : Type*} : Option (OmissionViewMsg V) → Bool
  | some (.status _ _) => true
  | _ => false

/-- Extracts the optional `ViewLock` from a Subround-0 `.status` message. -/
@[expose] def extractStatusLock {V : Type*} : Option (OmissionViewMsg V) → Option (ViewLock V)
  | some (.status _ (some lk)) => some lk
  | _ => none

/-- Local state transition of `omissionQuorumProtocol` at the end of round `r`. -/
@[expose] def omissionUpdate {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (leader : ℕ → P) (t r : ℕ) (st : OmissionViewState V)
    (m : P → Option (OmissionViewMsg V)) : OmissionViewState V :=
  let q := procs.dedup.length - t
  let v := r / 3
  match r % 3 with
  | 0 =>
    let cnt := (procs.dedup.filter fun j => isOmissionStatus (m j)).length
    let lProp : Option (Proposal V) :=
      if q ≤ cnt then
        let locks := procs.dedup.filterMap fun j => extractStatusLock (m j)
        match pickMaxLock locks with
        | some best => some ⟨best.val, some best.view⟩
        | none => some ⟨st.input, none⟩
      else none
    { st with leaderProposal := lProp }
  | 1 =>
    match m (leader v) with
    | some (.propose v' prop) =>
      if acceptsOmissionProposal v v' st prop then
        { st with locked := some ⟨v, prop.val⟩, myAck := some prop.val }
      else { st with myAck := none }
    | _ => { st with myAck := none }
  | _ =>
    match findQuorumVal procs q (fun j => extractAck v (m j)) with
    | some val => { st with decided := st.decided.or (some val) }
    | none => st

/-- Original three-subround rotating-coordinator crash/omission quorum-locking consensus
protocol (`2 * t < Fintype.card P`) for the basic round model of
[Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988] (replacing Algorithm 1's alternating
trying/lock-release phases and monotone `PROPER`-set piggybacking in
[§3.2.1][DworkLynchStockmeyer1988] with single-lock status reporting, proposal/locking, and
`n - t` acknowledgments). -/
@[expose] def omissionQuorumProtocol (P V : Type*) [DecidableEq P] [DecidableEq V]
    (procs : List P) (leader : ℕ → P) (t : ℕ) :
    PartialSyncProtocol P V (OmissionViewState V) (OmissionViewMsg V) where
  init _ v := ⟨v, none, none, none, none⟩
  send r i st _ := omissionSend leader r i st
  update r _ st m := omissionUpdate procs leader t r st m
  output _ st := st.decided

/-! ### Unconditional pre-GST safety of `omissionQuorumProtocol` -/

section OmissionSafety

variable {P V : Type*} [DecidableEq P] [DecidableEq V]
variable {procs : List P} (leader : ℕ → P) {t : ℕ}

/-- Incoming message function for recipient `i` in round `r` of an `omissionQuorumProtocol` run. -/
@[expose] def omissionIncoming (procs : List P) (leader : ℕ → P) (t : ℕ)
    (deliver : ℕ → P → P → Bool) (x : P → V) (r : ℕ) (i : P) (j : P) :
    Option (OmissionViewMsg V) :=
  if deliver r j i then
    some (omissionSend leader r j
      ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r j))
  else none

/-- One-step unfolding equation for `omissionQuorumProtocol`'s `omissionState`. -/
theorem omissionQuorum_state_succ (deliver : ℕ → P → P → Bool) (x : P → V) (r : ℕ) (i : P) :
    (omissionQuorumProtocol P V procs leader t).omissionState deliver x (r + 1) i =
      omissionUpdate procs leader t r
        ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i)
        (omissionIncoming procs leader t deliver x r i) := rfl

/-- `input` is invariant across all rounds of `omissionQuorumProtocol`. -/
private theorem omissionState_input_eq (deliver : ℕ → P → P → Bool) (x : P → V) :
    ∀ r i, ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i).input = x i
  | 0, _ => rfl
  | r + 1, i => by
    rw [omissionQuorum_state_succ]
    simp only [omissionUpdate]
    split <;> split <;> (try split_ifs) <;> exact omissionState_input_eq deliver x r i

private theorem omission_decided_unchanged_of_ne_two (deliver : ℕ → P → P → Bool) (x : P → V)
    (r : ℕ) (h : r % 3 ≠ 2) (i : P) :
    ((omissionQuorumProtocol P V procs leader t).omissionState deliver x (r + 1) i).decided =
      ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i).decided := by
  rw [omissionQuorum_state_succ]
  rcases (by omega : r % 3 = 0 ∨ r % 3 = 1) with h | h <;> simp only [omissionUpdate, h]
  split <;> (try split_ifs) <;> rfl

/-- Decisions of `omissionQuorumProtocol` are write-once across all rounds. -/
theorem omission_irrevocable (deliver : ℕ → P → P → Bool) (x : P → V)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (i : P) (val : V)
    (hdec : (omissionQuorumProtocol P V procs leader t).omissionDecision deliver x r₁ i =
      some val) :
    (omissionQuorumProtocol P V procs leader t).omissionDecision deliver x r₂ i = some val := by
  induction hr with
  | refl => exact hdec
  | @step m _ ih =>
    by_cases hm2 : m % 3 = 2
    · rw [PartialSyncProtocol.omissionDecision, omissionQuorum_state_succ]
      simp only [omissionUpdate, hm2]
      split
      · next w _ => exact congrArg (Option.or · (some w)) ih
      · exact ih
    · exact (omission_decided_unchanged_of_ne_two leader deliver x m hm2 i).trans ih

/-- `locked` is unchanged outside Subround 1 (`r % 3 ≠ 1`). -/
theorem omission_locked_unchanged_of_ne_one (deliver : ℕ → P → P → Bool) (x : P → V)
    (r : ℕ) (h : r % 3 ≠ 1) (i : P) :
    ((omissionQuorumProtocol P V procs leader t).omissionState deliver x (r + 1) i).locked =
      ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i).locked := by
  rw [omissionQuorum_state_succ]
  rcases (by omega : r % 3 = 0 ∨ r % 3 = 2) with h | h <;> simp only [omissionUpdate, h]
  split <;> rfl

/-- Any lock `some lk` held at round `r` of `omissionQuorumProtocol` satisfies `3 * lk.view + 1 < r`
and equals the coordinator's `leaderProposal` at `3 * lk.view + 1`. -/
private theorem omissionState_locked_origin (deliver : ℕ → P → P → Bool) (x : P → V) :
    ∀ r i {lk : ViewLock V},
      ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i).locked = some lk →
      3 * lk.view + 1 < r ∧
        ∃ cv, ((omissionQuorumProtocol P V procs leader t).omissionState
          deliver x (3 * lk.view + 1) (leader lk.view)).leaderProposal = some ⟨lk.val, cv⟩
  | 0, _, _, hlk => by
    simp only [PartialSyncProtocol.omissionState, omissionQuorumProtocol, reduceCtorEq] at hlk
  | r + 1, i, lk, hlk => by
    by_cases hkeep :
        ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i).locked = some lk
    · obtain ⟨hlt, hprop⟩ := omissionState_locked_origin deliver x r i hkeep
      exact ⟨by omega, hprop⟩
    have hr1 : r % 3 = 1 := by_contra fun hr1 =>
      hkeep (by rwa [omission_locked_unchanged_of_ne_one leader deliver x r hr1 i] at hlk)
    rw [omissionQuorum_state_succ] at hlk
    simp only [omissionUpdate, hr1] at hlk
    split at hlk
    · next v' prop hm =>
      split_ifs at hlk
      · cases hlk
        dsimp only
        -- The accepted proposal is the coordinator's `leaderProposal` from round `r`.
        cases hdel : deliver r (leader (r / 3)) i <;>
          simp only [omissionIncoming, hdel, ↓reduceIte, Bool.false_eq_true, omissionSend, hr1,
            reduceCtorEq] at hm
        split at hm
        · next prop' hlp =>
          simp only [Option.some.injEq, OmissionViewMsg.propose.injEq] at hm
          refine ⟨by omega, prop.certView, ?_⟩
          rw [show 3 * (r / 3) + 1 = r by omega, hlp, hm.2]
        · simp only [Option.some.injEq, reduceCtorEq] at hm
      · exact absurd hlk hkeep
    · exact absurd hlk hkeep

private theorem omission_decision_step_quorum [Fintype P] (hprocs : ∀ p : P, p ∈ procs)
    (hn : 2 * t < Fintype.card P) (deliver : ℕ → P → P → Bool) (x : P → V)
    {r : ℕ} {i : P} {val₀ : V}
    (hnone : ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r i).decided =
      none)
    (hsome : ((omissionQuorumProtocol P V procs leader t).omissionState
      deliver x (r + 1) i).decided = some val₀) :
    r % 3 = 2 ∧
      Fintype.card P - t ≤
        (Finset.univ.filter fun q =>
          ((omissionQuorumProtocol P V procs leader t).omissionState
            deliver x (r + 1) q).locked = some ⟨r / 3, val₀⟩).card := by
  have hr2 : r % 3 = 2 := by_contra fun hne => by
    simp [omission_decided_unchanged_of_ne_two leader deliver x r hne i, hnone] at hsome
  refine ⟨hr2, ?_⟩
  rw [omissionQuorum_state_succ] at hsome
  simp only [omissionUpdate, hr2] at hsome
  split at hsome
  · next w hfq =>
    simp only [hnone, Option.none_or, Option.some.injEq] at hsome
    subst hsome
    refine le_trans ((findQuorumVal_eq_some_iff hprocs (by omega) _ _).1
        (dedup_length_eq_card hprocs ▸ hfq))
      (Finset.card_le_card fun q hq => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [omission_locked_unchanged_of_ne_one leader deliver x r (by omega) q]
    -- `q` acknowledged `w`, so it locked `⟨r / 3, w⟩` on accepting a proposal in Subround 1.
    cases hdel : deliver r q i <;>
      simp only [omissionIncoming, hdel, ↓reduceIte, Bool.false_eq_true, omissionSend, hr2,
        extractAck, reduceCtorEq] at hq
    cases hma : ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r q).myAck <;>
      simp only [hma, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hq
    subst hq
    obtain ⟨v, rfl⟩ : ∃ v, r = 3 * v + 1 + 1 := ⟨r / 3, by omega⟩
    rw [omissionQuorum_state_succ] at hma ⊢
    simp only [omissionUpdate, show (3 * v + 1) % 3 = 1 by omega,
      show (3 * v + 1) / 3 = v by omega, show (3 * v + 1 + 1) / 3 = v by omega] at hma ⊢
    split at hma
    · split_ifs at hma ⊢
      cases hma
      rfl
    · cases hma
  · simp only [hnone, reduceCtorEq] at hsome

private theorem extractStatusLock_incoming_locked (deliver : ℕ → P → P → Bool) (x : P → V)
    {v : ℕ} {jb : P} {best : ViewLock V}
    (hjb : extractStatusLock (omissionIncoming procs leader t deliver x (3 * v) (leader v) jb) =
      some best) :
    best.view < v ∧
      ((omissionQuorumProtocol P V procs leader t).omissionState deliver x (3 * v) jb).locked =
        some best := by
  cases hdel : deliver (3 * v) jb (leader v) <;>
    simp only [omissionIncoming, hdel, ↓reduceIte, Bool.false_eq_true, omissionSend,
      show 3 * v % 3 = 0 by omega, extractStatusLock, reduceCtorEq] at hjb
  cases hjblk : ((omissionQuorumProtocol P V procs leader t).omissionState
      deliver x (3 * v) jb).locked with
  | none => simp only [hjblk, reduceCtorEq] at hjb
  | some lk_b =>
    simp only [hjblk, Option.some.injEq] at hjb
    subst hjb
    have := (omissionState_locked_origin leader deliver x (3 * v) jb hjblk).1
    exact ⟨by omega, rfl⟩

private theorem omission_lock_preservation [Fintype P] (hprocs : ∀ p : P, p ∈ procs)
    (hn : 2 * t < Fintype.card P) (deliver : ℕ → P → P → Bool) (x : P → V)
    {v₀ : ℕ} {val₀ : V} {Q₀ : Finset P}
    (hQ₀_card : Fintype.card P - t ≤ Q₀.card)
    (hQ₀_lock : ∀ q ∈ Q₀, ((omissionQuorumProtocol P V procs leader t).omissionState
      deliver x (3 * (v₀ + 1)) q).locked = some ⟨v₀, val₀⟩) :
    ∀ d : ℕ,
      (∀ r p val, ((omissionQuorumProtocol P V procs leader t).omissionState
        deliver x r p).locked = some ⟨v₀ + d, val⟩ → val = val₀) ∧
      (∀ q ∈ Q₀, ∃ u_q, v₀ ≤ u_q ∧
        ((omissionQuorumProtocol P V procs leader t).omissionState
          deliver x (3 * (v₀ + d + 1)) q).locked = some ⟨u_q, val₀⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hv_lock : ∀ r p val, ((omissionQuorumProtocol P V procs leader t).omissionState
        deliver x r p).locked = some ⟨v₀ + d, val⟩ → val = val₀ := by
      intro r p val hlk
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · obtain ⟨q₀, hq₀⟩ := Finset.card_pos.1 (by omega : 0 < Q₀.card)
        obtain ⟨_, cv₁, hp₁⟩ := omissionState_locked_origin leader deliver x r p hlk
        obtain ⟨_, cv₂, hp₂⟩ :=
          omissionState_locked_origin leader deliver x _ q₀ (hQ₀_lock q₀ hq₀)
        exact congrArg Proposal.val (Option.some.inj (hp₁.symm.trans hp₂))
      obtain ⟨_, cv, hlp⟩ := omissionState_locked_origin leader deliver x r p hlk
      dsimp only at hlp
      set v := v₀ + d
      rw [omissionQuorum_state_succ] at hlp
      simp only [omissionUpdate, show 3 * v % 3 = 0 by omega] at hlp
      split_ifs at hlp with hcnt
      rw [dedup_length_eq_card hprocs, length_filter_dedup_eq_card hprocs] at hcnt
      -- Some `qStar ∈ Q₀` reported its lock `⟨u_q, val₀⟩` (`v₀ ≤ u_q`) to the coordinator.
      obtain ⟨qStar, hqInter⟩ : ((Finset.univ.filter fun j =>
          isOmissionStatus (omissionIncoming procs leader t deliver x (3 * v) (leader v) j) =
            true) ∩ Q₀).Nonempty := by finset_card
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hqInter
      obtain ⟨hqS, hqQ₀⟩ := hqInter
      obtain ⟨u_q, hu_ge, hqlk⟩ := (ih (d - 1) (by omega)).2 qStar hqQ₀
      rw [show v₀ + (d - 1) + 1 = v by omega] at hqlk
      have hmem_locks : (⟨u_q, val₀⟩ : ViewLock V) ∈ procs.dedup.filterMap fun j =>
          extractStatusLock (omissionIncoming procs leader t deliver x (3 * v) (leader v) j) := by
        refine List.mem_filterMap.2 ⟨qStar, List.mem_dedup.2 (hprocs qStar), ?_⟩
        cases hdel : deliver (3 * v) qStar (leader v) <;>
          simp only [omissionIncoming, hdel, ↓reduceIte, Bool.false_eq_true, omissionSend,
            show 3 * v % 3 = 0 by omega, isOmissionStatus, hqlk, extractStatusLock] at hqS ⊢
      -- The coordinator proposed the maximal reported lock, held by `jb` from a view in `[v₀, v)`.
      split at hlp
      · next best hpm =>
        simp only [Option.some.injEq, Proposal.mk.injEq] at hlp
        obtain ⟨jb, -, hjb⟩ := List.mem_filterMap.1 (pickMaxLock_mem hpm)
        obtain ⟨hlt_b, hjblk⟩ := extractStatusLock_incoming_locked leader deliver x hjb
        have hbest_ge : v₀ ≤ best.view := hu_ge.trans (pickMaxLock_le hpm _ hmem_locks)
        refine hlp.1.symm.trans ((ih (best.view - v₀) (by omega)).1 (3 * v) jb best.val ?_)
        rwa [show v₀ + (best.view - v₀) = best.view by omega]
      · next hpm =>
        simp [pickMaxLock_eq_none_iff.1 hpm] at hmem_locks
    refine ⟨hv_lock, fun q hq => ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact ⟨v₀, le_rfl, hQ₀_lock q hq⟩
    set v := v₀ + d
    obtain ⟨u_prev, hu_prev, hlk_prev⟩ := (ih (d - 1) (by omega)).2 q hq
    rw [show v₀ + (d - 1) + 1 = v by omega] at hlk_prev
    rw [show 3 * (v + 1) = 3 * v + 1 + 1 + 1 by omega,
      omission_locked_unchanged_of_ne_one leader deliver x _ (by omega)]
    by_cases hkeep : ((omissionQuorumProtocol P V procs leader t).omissionState
        deliver x (3 * v + 1 + 1) q).locked =
        ((omissionQuorumProtocol P V procs leader t).omissionState deliver x (3 * v + 1) q).locked
    · rw [hkeep, omission_locked_unchanged_of_ne_one leader deliver x _ (by omega)]
      exact ⟨u_prev, hu_prev, hlk_prev⟩
    -- Otherwise `q` locked a fresh view-`v` value, which must be `val₀`.
    obtain ⟨w, hw⟩ : ∃ w, ((omissionQuorumProtocol P V procs leader t).omissionState
        deliver x (3 * v + 1 + 1) q).locked = some ⟨v, w⟩ := by
      rw [omissionQuorum_state_succ] at hkeep ⊢
      simp only [omissionUpdate, show (3 * v + 1) % 3 = 1 by omega,
        show (3 * v + 1) / 3 = v by omega] at hkeep ⊢
      split at hkeep <;> (try split_ifs at hkeep ⊢)
      exacts [⟨_, rfl⟩, (hkeep rfl).elim, (hkeep rfl).elim]
    exact ⟨v, by omega, by rw [hw, hv_lock _ q w hw]⟩

private theorem omission_decided_quorum_view [Fintype P] (hprocs : ∀ p : P, p ∈ procs)
    (hn : 2 * t < Fintype.card P) (deliver : ℕ → P → P → Bool) (x : P → V)
    {r : ℕ} {i : P} {v : V}
    (hdec : (omissionQuorumProtocol P V procs leader t).omissionDecision deliver x r i = some v) :
    ∃ (u : ℕ) (Q : Finset P) (q : P),
      Fintype.card P - t ≤ Q.card ∧
      (∀ p ∈ Q, ((omissionQuorumProtocol P V procs leader t).omissionState
        deliver x (3 * (u + 1)) p).locked = some ⟨u, v⟩) ∧
      ((omissionQuorumProtocol P V procs leader t).omissionState
        deliver x (3 * (u + 1)) q).locked = some ⟨u, v⟩ := by
  obtain ⟨m, -, hmn, hms⟩ := exists_first_some
    (f := fun k => ((omissionQuorumProtocol P V procs leader t).omissionState
      deliver x k i).decided)
    rfl (fun k w hk => omission_irrevocable leader deliver x k.le_succ i w hk) hdec
  obtain ⟨hr2, hQ⟩ := omission_decision_step_quorum leader hprocs hn deliver x hmn hms
  let u := m / 3
  have hm1 : m + 1 = 3 * (u + 1) := by omega
  rw [hm1] at hQ
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hQ)
  exact ⟨u, _, q, hQ, fun p hp => (Finset.mem_filter.1 hp).2, (Finset.mem_filter.1 hq).2⟩

/-- **Unconditional pre-GST agreement for `omissionQuorumProtocol` (`omission_agreement`):**
when `2 * t < Fintype.card P`, no two processes ever decide distinct values (even without `GST`). -/
theorem omission_agreement [Fintype P] (hprocs : ∀ p : P, p ∈ procs)
    (hn : 2 * t < Fintype.card P) (deliver : ℕ → P → P → Bool) (x : P → V)
    {r₁ r₂ : ℕ} {i j : P} {v₁ v₂ : V}
    (h₁ : (omissionQuorumProtocol P V procs leader t).omissionDecision deliver x r₁ i = some v₁)
    (h₂ : (omissionQuorumProtocol P V procs leader t).omissionDecision deliver x r₂ j = some v₂) :
    v₁ = v₂ := by
  obtain ⟨u₁, Q₁, q₁, hQ₁, hlkQ₁, hq₁⟩ :=
    omission_decided_quorum_view leader hprocs hn deliver x h₁
  obtain ⟨u₂, Q₂, q₂, hQ₂, hlkQ₂, hq₂⟩ :=
    omission_decided_quorum_view leader hprocs hn deliver x h₂
  rcases le_total u₁ u₂ with hle | hle
  · exact ((omission_lock_preservation leader hprocs hn deliver x hQ₁ hlkQ₁ (u₂ - u₁)).1
      (3 * (u₂ + 1)) q₂ v₂ (by rw [Nat.add_sub_of_le hle]; exact hq₂)).symm
  · exact (omission_lock_preservation leader hprocs hn deliver x hQ₂ hlkQ₂ (u₁ - u₂)).1
      (3 * (u₁ + 1)) q₁ v₁ (by rw [Nat.add_sub_of_le hle]; exact hq₁)

/-- **Unconditional strong unanimity for `omissionQuorumProtocol` (`omission_validity`):** when
`2 * t < Fintype.card P` and all initial inputs equal `val₀` (`∀ i, x i = val₀`), no process ever
decides any value other than `val₀` (even without `GST`). -/
theorem omission_validity [Fintype P] (hprocs : ∀ p : P, p ∈ procs)
    (hn : 2 * t < Fintype.card P) (deliver : ℕ → P → P → Bool)
    {x : P → V} {val₀ : V} (hx : ∀ p, x p = val₀) :
    ∀ r i {w : V},
      (omissionQuorumProtocol P V procs leader t).omissionDecision deliver x r i = some w →
      w = val₀ := by
  have hlock_val : ∀ u r p w,
      ((omissionQuorumProtocol P V procs leader t).omissionState deliver x r p).locked =
        some ⟨u, w⟩ → w = val₀ := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro r p w hlk
      obtain ⟨_, cv, hlp⟩ := omissionState_locked_origin leader deliver x r p hlk
      dsimp only at hlp
      rw [omissionQuorum_state_succ] at hlp
      simp only [omissionUpdate, Nat.mul_mod_right] at hlp
      split_ifs at hlp with hcnt
      split at hlp <;> simp only [Option.some.injEq, Proposal.mk.injEq] at hlp
      · next best hpm =>
        obtain ⟨jb, -, hjb⟩ := List.mem_filterMap.1 (pickMaxLock_mem hpm)
        obtain ⟨hlt_b, hjblk⟩ := extractStatusLock_incoming_locked leader deliver x hjb
        exact hlp.1.symm.trans (ih best.view hlt_b (3 * u) jb best.val hjblk)
      · rw [← hlp.1, omissionState_input_eq, hx]
  intro r i w hdec
  obtain ⟨u, _, q, -, -, hq⟩ := omission_decided_quorum_view leader hprocs hn deliver x hdec
  exact hlock_val u (3 * (u + 1)) q w hq

end OmissionSafety

end Cslib.Distributed.PartialSynchrony
