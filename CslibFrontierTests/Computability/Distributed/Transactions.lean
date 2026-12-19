/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Transactions.Basic

/-! Concrete kernel-checked witnesses for `Cslib.Distributed.Transactions`:
1. Executable `decide` checks of `checkTraceWF`, `startPos`, and `commitPos` on the four
   separation counterexamples (`lostUpdateHistory`, `writeSkewHistory`, `readOnlyAnomalyHistory`,
   `nonStrictSerializableHistory`), plus an instantiation of `si_cycle_has_consecutive_rw` on
   Write-Skew.
2. Non-vacuity witnesses for `HasG0` (dirty write cycle), `HasG1a` (aborted read), and `HasG1b`
   (intermediate read) on well-formed histories.
3. Concrete Serializable Snapshot Isolation (`SSI`) trace with an anti-dependency edge but no
   dangerous structure, discharging `IsSerializable` via `ssi_implies_serializable`.
4. Concrete 2-shard, 3-transaction distributed `2PC + per-shard S2PL` trace with `decide`-checked
   `TwoPCReachable` executions (two all-`yes` committing transactions and one cohort-`no` aborting
   transaction), exercising `DistributedTwoPCS2PL.uniformAgreement`,
   `DistributedTwoPCS2PL.not_committed_of_vote_no`, `DistributedTwoPCS2PL.toIsS2PL`, and
   `distributed_2pc_s2pl_strictSerializable`. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Transactions

open Cslib Relation Cslib.Distributed.AtomicCommit Cslib.Distributed.Transactions
open Cslib.Distributed.Transactions.TxnHistory

private theorem idx_lt_len {α : Type*} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  cases h

/-! ### 1. Separation counterexamples and executable trace checks -/

example :
    checkTraceWF lostUpdateHistory.events = true ∧
    lostUpdateHistory.startPos 0 = some 0 ∧
    lostUpdateHistory.commitPos 0 = some 3 ∧
    lostUpdateHistory.commitPos 1 = some 5 ∧
    checkTraceWF writeSkewHistory.events = true ∧
    writeSkewHistory.commitPos 0 = some 6 ∧
    writeSkewHistory.commitPos 1 = some 7 ∧
    checkTraceWF readOnlyAnomalyHistory.events = true ∧
    readOnlyAnomalyHistory.startPos 2 = some 5 ∧
    readOnlyAnomalyHistory.commitPos 0 = some 4 ∧
    readOnlyAnomalyHistory.commitPos 2 = some 7 ∧
    readOnlyAnomalyHistory.commitPos 1 = some 9 ∧
    checkTraceWF nonStrictSerializableHistory.events = true ∧
    nonStrictSerializableHistory.commitPos 0 = some 1 ∧
    nonStrictSerializableHistory.startPos 1 = some 2 := by
  decide

example :
    ∃ t₁ t₂ t₃ c₁ c₂ c₃,
      RWEdge writeSkewHistory t₁ t₂ ∧ RWEdge writeSkewHistory t₂ t₃ ∧
      writeSkewHistory.commitPos t₁ = some c₁ ∧
      writeSkewHistory.commitPos t₂ = some c₂ ∧
      writeSkewHistory.commitPos t₃ = some c₃ ∧
      c₃ < c₂ ∧ c₃ ≤ c₁ := by
  obtain ⟨h01, h10⟩ := writeSkewHistory_rw_cycle
  exact si_cycle_has_consecutive_rw writeSkewHistory_wellFormed
    writeSkewHistory_snapshotIsolation
    ⟨0, TransGen.head (Or.inr (Or.inr h01)) (TransGen.single (Or.inr (Or.inr h10)))⟩

/-! ### 2. Non-vacuity witnesses for `HasG0`, `HasG1a`, and `HasG1b` -/

private def dirtyWriteVerOrder : Fin 2 → Version (Fin 2) → Version (Fin 2) → Prop
  | 0, u, v => finVerRank u < finVerRank v
  | 1, .init, .written _ => True
  | 1, .written 1, .written 0 => True
  | 1, _, _ => False

private def dirtyWriteHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .write 0 0 1,
      .write 1 0 2,
      .write 1 1 2,
      .write 0 1 1,
      .commit 0,
      .commit 1 ]
  verOrder := dirtyWriteVerOrder

example :
    dirtyWriteHistory.WellFormed ∧ HasG0 dirtyWriteHistory ∧
      ¬ IsReadUncommitted dirtyWriteHistory := by
  have hwf_trace := WellFormed.of_checkTraceWF_fin (ev := dirtyWriteHistory.events) (by decide)
  have hwf : dirtyWriteHistory.WellFormed :=
    { no_event_after_commit := hwf_trace.no_event_after_commit
      no_event_after_abort := hwf_trace.no_event_after_abort
      read_written_valid := hwf_trace.read_written_valid
      read_init_consistent := hwf_trace.read_init_consistent
      verOrder_irrefl := fun k v => by
        match k, v with
        | 0, _ => exact Nat.lt_irrefl _
        | 1, .init | 1, .written 0 | 1, .written 1 => simp [dirtyWriteHistory, dirtyWriteVerOrder]
      verOrder_trans := fun k u v w huv hvw => by
        match k with
        | 0 => exact Nat.lt_trans huv hvw
        | 1 =>
          match u, v, w with
          | .init, .written _, .written _ => trivial
          | .init, .init, _ | .init, _, .init | .written 0, _, _ | .written 1, .init, _ |
            .written 1, .written 1, _ | .written 1, .written 0, .init |
            .written 1, .written 0, .written 0 | .written 1, .written 0, .written 1 =>
            simp [dirtyWriteHistory, dirtyWriteVerOrder] at huv hvw
      verOrder_init_lt := fun k t _ _ => by
        match k with
        | 0 => exact Nat.zero_lt_succ _
        | 1 => trivial
      verOrder_not_lt_init := fun k v => by
        match k, v with
        | 0, _ => exact Nat.not_lt_zero _
        | 1, .init | 1, .written 0 | 1, .written 1 => simp [dirtyWriteHistory, dirtyWriteVerOrder]
      verOrder_total := fun k t₁ t₂ _ _ _ _ hne => by
        match k with
        | 0 =>
          match t₁, t₂ with
          | 0, 1 => exact Or.inl (Nat.succ_lt_succ (by decide))
          | 1, 0 => exact Or.inr (Nat.succ_lt_succ (by decide))
          | 0, 0 | 1, 1 => exact (hne rfl).elim
        | 1 =>
          match t₁, t₂ with
          | 0, 1 => exact Or.inr trivial
          | 1, 0 => exact Or.inl trivial
          | 0, 0 | 1, 1 => exact (hne rfl).elim }
  have hww01 : WWEdge dirtyWriteHistory 0 1 :=
    ⟨⟨4, rfl⟩, ⟨5, rfl⟩, by decide, 0, ⟨0, 1, rfl⟩, ⟨1, 2, rfl⟩, Nat.succ_lt_succ (by decide)⟩
  have hww10 : WWEdge dirtyWriteHistory 1 0 :=
    ⟨⟨5, rfl⟩, ⟨4, rfl⟩, by decide, 1, ⟨2, 2, rfl⟩, ⟨3, 1, rfl⟩, trivial⟩
  have hg0 : HasG0 dirtyWriteHistory := ⟨0, TransGen.head hww01 (TransGen.single hww10)⟩
  exact ⟨hwf, hg0, fun hru => hru hg0⟩

private def abortedReadHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .read 1 0 (.written 0) 1,
      .abort 0,
      .commit 1 ]
  verOrder := finVerOrder

example :
    abortedReadHistory.WellFormed ∧ HasG1a abortedReadHistory ∧
      ¬ IsReadCommitted abortedReadHistory := by
  have hg1a : HasG1a abortedReadHistory := ⟨0, 1, 0, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, 1, rfl⟩⟩
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), hg1a, fun hrc => hrc.1 hg1a⟩

private def intermediateReadHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .read 1 0 (.written 0) 1,
      .write 0 0 2,
      .commit 0,
      .commit 1 ]
  verOrder := finVerOrder

example :
    intermediateReadHistory.WellFormed ∧ HasG1b intermediateReadHistory ∧
      ¬ IsReadCommitted intermediateReadHistory := by
  have hg1b : HasG1b intermediateReadHistory :=
    ⟨0, 1, 0, 1, 1, ⟨4, rfl⟩, by decide, rfl, Or.inr ⟨2, 2, by omega, rfl⟩⟩
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), hg1b, fun hrc => hrc.2.1 hg1b⟩

/-! ### 3. Serializable Snapshot Isolation (`SSI`) trace -/

private def ssiHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .read 1 0 .init 1,
      .write 0 0 2,
      .commit 0,
      .write 1 1 3,
      .commit 1 ]
  verOrder := finVerOrder

private theorem ssiHistory_snapshotIsolation : IsSnapshotIsolation ssiHistory := by
  have hdisj : ∀ {t₁ t₂ : Fin 2} {k : Fin 2}, t₁ ≠ t₂ →
      ssiHistory.WritesKey t₁ k → ssiHistory.WritesKey t₂ k → False := by
    intro t₁ t₂ k hne ⟨_, v₁, hi⟩ ⟨_, v₂, hj⟩
    have hchk : ssiHistory.events.all (fun e₁ => ssiHistory.events.all fun e₂ =>
        match e₁, e₂ with
        | .write a k₁ _, .write b k₂ _ => if k₁ == k₂ then decide (a = b) else true
        | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk (.write t₁ k v₁) (List.mem_of_getElem? hi)
    have h2 := List.all_eq_true.mp h1 (.write t₂ k v₂) (List.mem_of_getElem? hj)
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact hne h2
  let snap : Fin 2 → ℕ
    | 0 => 1
    | 1 => 0
  refine ⟨snap, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    match t with
    | 0 => exact ⟨.write 0 0 2, rfl, rfl⟩
    | 1 => exact ⟨.read 1 0 .init 1, rfl, rfl⟩
  · intro t r k ver v _ hr
    have hno0 : ssiHistory.events.all
        (fun e => match e with | .read tx _ _ _ => decide (tx = 1) | _ => true) = true := by
      decide
    have ht1 : t = 1 := by
      simpa using List.all_eq_true.mp hno0 (.read t k ver v) (List.mem_of_getElem? hr)
    subst ht1
    exact Nat.zero_le r
  · intro k t₁ t₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hlt
    have hne : t₁ ≠ t₂ := fun h => by
      subst h
      rw [hc₁] at hc₂
      cases hc₂
      omega
    exact (hdisj hne hw₁ hw₂).elim
  · intro t r k w v _ hr _
    have hno : ssiHistory.events.all
        (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) = true := by
      decide
    have hm := List.all_eq_true.mp hno (.read t k (.written w) v) (List.mem_of_getElem? hr)
    simp at hm
  · intro t r k ver v w c_w _ _ _ _ hc_w hlt
    match w with
    | 0 =>
      have hc0 : ssiHistory.commitPos 0 = some 2 := by decide
      rw [hc0, Option.some.injEq] at hc_w
      match t with
      | 0 | 1 =>
        simp only [snap] at hlt
        omega
    | 1 =>
      have hc1 : ssiHistory.commitPos 1 = some 4 := by decide
      rw [hc1, Option.some.injEq] at hc_w
      match t with
      | 0 | 1 =>
        simp only [snap] at hlt
        omega
  · intro k t₁ t₂ _ _ hne hw₁ hw₂ _ _
    exact (hdisj hne hw₁ hw₂).elim

example :
    ssiHistory.WellFormed ∧ IsSnapshotIsolation ssiHistory ∧
      RWEdge ssiHistory 1 0 ∧ ¬ HasDangerousStructure ssiHistory ∧
      IsSerializable ssiHistory := by
  have hwf : ssiHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  have hrw10 : RWEdge ssiHistory 1 0 :=
    ⟨⟨4, rfl⟩, ⟨2, rfl⟩, by decide, 0, .init, ⟨0, 1, rfl⟩, ⟨1, 2, rfl⟩, Nat.zero_lt_succ 0⟩
  have hnoDang : ¬ HasDangerousStructure ssiHistory := by
    rintro ⟨t₁, t₂, _, ⟨_, _, hne₁₂, k₁, ver₁, ⟨_, v₁, hr₁⟩, _⟩,
        ⟨_, _, _, k₂, ver₂, ⟨_, v₂, hr₂⟩, _⟩⟩
    have honly : ssiHistory.events.all
        (fun e => match e with | .read tx _ _ _ => decide (tx = 1) | _ => true) = true := by
      decide
    have ht₁ : t₁ = 1 := by
      simpa using List.all_eq_true.mp honly (.read t₁ k₁ ver₁ v₁) (List.mem_of_getElem? hr₁)
    have ht₂ : t₂ = 1 := by
      simpa using List.all_eq_true.mp honly (.read t₂ k₂ ver₂ v₂) (List.mem_of_getElem? hr₂)
    exact hne₁₂ (ht₁.trans ht₂.symm)
  exact ⟨hwf, ssiHistory_snapshotIsolation, hrw10, hnoDang,
    ssi_implies_serializable hwf ssiHistory_snapshotIsolation hnoDang⟩

/-! ### 4. Distributed `2PC` + per-shard `S2PL` trace on `Fin 2` shards -/

private def execValid {State Label : Type*} (step? : State → Label → Option State) :
    State → List Label → Bool
  | _, [] => true
  | s, a :: as =>
    match step? s a with
    | some s' => execValid step? s' as
    | none => false

private def execState {State Label : Type*} (step? : State → Label → Option State) :
    State → List Label → State
  | s, [] => s
  | s, a :: as =>
    match step? s a with
    | some s' => execState step? s' as
    | none => s

private theorem canReach_execState_of_execValid {State Label : Type*}
    {step? : State → Label → Option State} {s : State} {tr : List Label}
    (hv : execValid step? s tr = true) :
    ({ Tr := fun s a s' => step? s a = some s' } : LTS State Label).CanReach s
      (execState step? s tr) := by
  refine ⟨tr, ?_⟩
  induction tr generalizing s with
  | nil => exact .refl
  | cons a as ih =>
    simp only [execValid, execState] at hv ⊢
    cases hstep : step? s a with
    | none => simp [hstep] at hv
    | some s' =>
      simp only [hstep] at hv
      exact .stepL hstep (ih hv)

private def trCommit2 : List (TwoPCAction (Fin 2)) :=
  [ .sendRequests, .recvRequest 1, .recvVote 1 .yes, .coordCommit, .recvVerdict 1 .commit ]

private def trAbort2 : List (TwoPCAction (Fin 2)) :=
  [ .sendRequests, .recvRequest 1, .recvVote 1 .no, .coordAbort ]

private def votesOf : Fin 3 → Fin 2 → Vote
  | 0, _ => .yes
  | 1, _ => .yes
  | 2, 0 => .yes
  | 2, 1 => .no

private def stateOf : Fin 3 → TwoPCState (Fin 2)
  | 0 => execState (twoPCStep? (0 : Fin 2) (votesOf 0)) (twoPCStart (Fin 2)) trCommit2
  | 1 => execState (twoPCStep? (0 : Fin 2) (votesOf 1)) (twoPCStart (Fin 2)) trCommit2
  | 2 => execState (twoPCStep? (0 : Fin 2) (votesOf 2)) (twoPCStart (Fin 2)) trAbort2

private def twoPCS2PLHistory : TxnHistory (Fin 3) (Fin 2) ℕ where
  events :=
    [ .write 0 0 10,
      .write 0 1 20,
      .commit 0,
      .read 1 0 (.written 0) 10,
      .read 1 1 (.written 0) 20,
      .write 1 0 30,
      .commit 1,
      .write 2 1 99,
      .abort 2 ]
  verOrder := finVerOrder

private theorem twoPCS2PL_handover (k : Fin 2) (t₁ t₂ : Fin 3) (w₂ : ℕ) (v₂ : ℕ) (c₁ : ℕ)
    (hc₁ : twoPCS2PLHistory.commitPos t₁ = some c₁)
    (hw₂ : twoPCS2PLHistory.events[w₂]? = some (.write t₂ k v₂))
    (hcom₂ : twoPCS2PLHistory.Committed t₂) (hlt : c₁ < w₂) :
    twoPCS2PLHistory.verOrder k (.written t₁) (.written t₂) := by
  have hwf : twoPCS2PLHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
      match twoPCS2PLHistory.events[i]? with
      | some (.write b _ _) =>
        match twoPCS2PLHistory.commitPos b with
        | some _ => decide (b = 0 ∨ b = 1)
        | none => true
      | _ => true) = true := by decide
  obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
  have h1 := List.all_eq_true.mp hchk w₂ (List.mem_range.mpr (idx_lt_len hw₂))
  simp only [hw₂, hc₂, decide_eq_true_eq] at h1
  have hc0 : twoPCS2PLHistory.commitPos 0 = some 2 := by decide
  have hc1 : twoPCS2PLHistory.commitPos 1 = some 6 := by decide
  match t₁ with
  | 0 =>
    rw [hc0, Option.some.injEq] at hc₁
    rcases h1 with rfl | rfl
    · have := hwf.lt_commitPos_of_ne_commit hc0 hw₂ rfl (fun h => by cases h)
      omega
    · exact Nat.succ_lt_succ (by decide)
  | 1 =>
    rw [hc1, Option.some.injEq] at hc₁
    have hw_le : w₂ ≤ 6 := by
      rcases h1 with rfl | rfl
      · exact Nat.le_trans (hwf.le_commitPos_of_getElem? hc0 hw₂ rfl) (by decide)
      · exact hwf.le_commitPos_of_getElem? hc1 hw₂ rfl
    omega
  | 2 =>
    have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
    rw [hc2] at hc₁
    cases hc₁

private theorem twoPCS2PL_read_from_committed (s : Fin 2) (t : Fin 3) (r : ℕ) (k : Fin 2)
    (w : Fin 3) (v : ℕ) (hsk : k = s)
    (hr : twoPCS2PLHistory.events[r]? = some (.read t k (.written w) v)) :
    (stateOf w).decision s = some .commit ∧
      (∀ c_w, twoPCS2PLHistory.commitPos w = some c_w → c_w < r) ∧
      twoPCS2PLHistory.FinalWriteVal w k v := by
  have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
      match twoPCS2PLHistory.events[i]? with
      | some (.read tx key (.written wr) val) =>
        decide (tx = 1 ∧ wr = 0 ∧ ((i = 3 ∧ key = 0 ∧ val = 10) ∨ (i = 4 ∧ key = 1 ∧ val = 20)))
      | _ => true) = true := by decide
  have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr (idx_lt_len hr))
  simp only [hr, decide_eq_true_eq] at hm
  have hc0 : twoPCS2PLHistory.commitPos 0 = some 2 := by decide
  rcases hm with ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · subst hsk
    refine ⟨by decide, fun c_w hc_w => ?_, 0, rfl, fun j v' hj => ?_⟩
    · rw [hc0, Option.some.injEq] at hc_w
      omega
    · have hfin : (List.range twoPCS2PLHistory.events.length).all (fun i =>
          match twoPCS2PLHistory.events[i]? with
          | some (.write 0 0 _) => decide (i ≤ 0)
          | _ => true) = true := by decide
      have hm' := List.all_eq_true.mp hfin j (List.mem_range.mpr (idx_lt_len hj))
      simp only [hj, decide_eq_true_eq] at hm'
      exact hm'
  · subst hsk
    refine ⟨by decide, fun c_w hc_w => ?_, 1, rfl, fun j v' hj => ?_⟩
    · rw [hc0, Option.some.injEq] at hc_w
      omega
    · have hfin : (List.range twoPCS2PLHistory.events.length).all (fun i =>
          match twoPCS2PLHistory.events[i]? with
          | some (.write 0 1 _) => decide (i ≤ 1)
          | _ => true) = true := by decide
      have hm' := List.all_eq_true.mp hfin j (List.mem_range.mpr (idx_lt_len hj))
      simp only [hj, decide_eq_true_eq] at hm'
      exact hm'

private theorem twoPCS2PL_localShard (s : Fin 2) :
    LocalShardS2PL twoPCS2PLHistory id stateOf s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ _ hne hw₁ hw₂ hc₁ hc₂
    have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
        (List.range twoPCS2PLHistory.events.length).all fun j =>
          match twoPCS2PLHistory.events[i]?, twoPCS2PLHistory.events[j]? with
          | some (.write a k₁ _), some (.write b k₂ _) =>
            if a == b then true else if k₁ == k₂ then
              match twoPCS2PLHistory.commitPos a, twoPCS2PLHistory.commitPos b with
              | some ca, some cb => decide (ca < j ∨ cb < i)
              | _, _ => true
            else true
          | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk w₁ (List.mem_range.mpr (idx_lt_len hw₁))
    have h2 := List.all_eq_true.mp h1 w₂ (List.mem_range.mpr (idx_lt_len hw₂))
    simp only [hw₁, hw₂, beq_iff_eq, hne, ↓reduceIte, hc₁, hc₂, decide_eq_true_eq] at h2
    exact h2
  · intro k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ _ hne hr₁ hw₂ hc₁ hc₂
    have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
        (List.range twoPCS2PLHistory.events.length).all fun j =>
          match twoPCS2PLHistory.events[i]?, twoPCS2PLHistory.events[j]? with
          | some (.read a k₁ _ _), some (.write b k₂ _) =>
            if a == b then true else if k₁ == k₂ then
              match twoPCS2PLHistory.commitPos a, twoPCS2PLHistory.commitPos b with
              | some ca, some cb => decide (ca < j ∨ cb < i)
              | _, _ => true
            else true
          | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk r₁ (List.mem_range.mpr (idx_lt_len hr₁))
    have h2 := List.all_eq_true.mp h1 w₂ (List.mem_range.mpr (idx_lt_len hw₂))
    simp only [hr₁, hw₂, beq_iff_eq, hne, ↓reduceIte, hc₁, hc₂, decide_eq_true_eq] at h2
    exact h2
  · intro k t₁ t₂ w₂ v₂ c₁ _ _ hc₁ hw₂ hcom₂ hlt
    exact twoPCS2PL_handover k t₁ t₂ w₂ v₂ c₁ hc₁ hw₂ hcom₂ hlt
  · intro t r k w v hsk _ hr _
    exact twoPCS2PL_read_from_committed s t r k w v hsk hr
  · intro t r k ver v w c_w _ _ hr _ _ hc_w hlt
    have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
        match twoPCS2PLHistory.events[i]? with
        | some (.read _ _ version _) => decide (version = .written 0 ∧ i ≤ 4)
        | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr (idx_lt_len hr))
    simp only [hr, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, hr_le⟩
    match w with
    | 0 => exact Nat.lt_irrefl _
    | 1 =>
      have hc1 : twoPCS2PLHistory.commitPos 1 = some 6 := by decide
      rw [hc1, Option.some.injEq] at hc_w
      omega
    | 2 =>
      have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
      rw [hc2] at hc_w
      cases hc_w

example :
    twoPCS2PLHistory.WellFormed ∧
    IsStrictSerializable twoPCS2PLHistory ∧
    ¬ twoPCS2PLHistory.Committed 2 := by
  have hwf : twoPCS2PLHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  let cfg : DistributedTwoPCS2PL (Fin 2) twoPCS2PLHistory :=
    { shardOf := id
      coord := fun _ => 0
      votes := votesOf
      twoPCState := stateOf
      twoPC_reachable := fun t => by
        match t with
        | 0 => exact canReach_execState_of_execValid (by decide)
        | 1 => exact canReach_execState_of_execValid (by decide)
        | 2 => exact canReach_execState_of_execValid (by decide)
      coord_decided_of_shard_commit := fun t s hs => by
        match t, s with
        | 0, 0 | 0, 1 => exact ⟨.commit, by decide⟩
        | 1, 0 | 1, 1 => exact ⟨.commit, by decide⟩
        | 2, 0 =>
          have hab : (stateOf 2).decision 0 = some .abort := by decide
          rw [hab] at hs
          cases hs
        | 2, 1 =>
          have hab : (stateOf 2).decision 1 = some .abort := by decide
          rw [hab] at hs
          cases hs
      committed_iff_coord_commit := fun t => by
        match t with
        | 0 => exact ⟨fun _ => by decide, fun _ => ⟨2, rfl⟩⟩
        | 1 => exact ⟨fun _ => by decide, fun _ => ⟨6, rfl⟩⟩
        | 2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨c, hc⟩ := exists_commitPos_iff.mpr h
            have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
            rw [hc2] at hc
            cases hc
          · have hab : (stateOf 2).decision 0 = some .abort := by decide
            rw [hab] at h
            cases h
      shard_s2pl := twoPCS2PL_localShard }
  exact ⟨hwf, distributed_2pc_s2pl_strictSerializable hwf cfg,
    cfg.not_committed_of_vote_no ⟨1, rfl⟩⟩

end CslibFrontierTests.Distributed.Transactions
