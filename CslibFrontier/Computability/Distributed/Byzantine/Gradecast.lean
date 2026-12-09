/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.PhaseKing
public import CslibFrontier.Init
import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
import CslibFrontier.Tactic.FinsetCard

/-!
# Feldman–Micali 3-Round Synchronous Gradecast (`n > 3 * t`)

This module formalizes Protocol Gradecast (`gradecastOutput`) and the three graded-broadcast
correctness properties as intermediate steps toward `#11037`, after
[Feldman and Micali][FeldmanMicali1997] (§5.2, p. 893 for Protocol Gradecast and Theorem 1;
pp. 893–894 for the proof and Claim T1-1), for `n` parties tolerating a corrupted set
`F : Finset (Fin n)` with `F.card ≤ t` and `3 * t < n`. The message-length bound `k`, Theorem 1's
polynomial-time complexity claim, results registration, and the downstream expected-constant-round
Byzantine agreement consumer are tracked in `#11037`; page 892 of
[Feldman and Micali][FeldmanMicali1997], which states the graded-broadcast definition, is missing
from the public MIT CSAIL scan and remains unread (`#11037`).

## Source-to-Lean mapping

* Parties `1, …, n` map to `Fin n`, corrupted parties to `F : Finset (Fin n)` with `F.card ≤ t`
  and `3 * t < n`, and the round-by-round schedule to `sched : GradecastSchedule n Val`.
* Communication rounds 1–3 map to `round1Inbox`, `round2Inbox`, and `round3Inbox`, and local
  decisions `(val, grade)` map to `gradecastOutput F dealer t sched i : GradecastOutput Val`.
* All three graded-broadcast step theorems (`validity`, `agreement_of_pos_grade`,
  `grade_gap_le_one`) quantify over arbitrary party indices `i, j : Fin n` under the deterministic
  output rule `gradecastOutput`, so they immediately restrict to good parties `∉ F`.

## Deviations from [FeldmanMicali1997] §5.2

1. **Thresholds (`n - t` and `t + 1` vs. `2n / 3` and `n / 3`):** This formalization uses explicit
   `n - t` and `t + 1` with `3 * t < n` and `F.card ≤ t` instead of `2n / 3` and `n / 3` under
   fewer than `n / 3` faults. These coincide at `n = 3 * t + 1` and `n = 3 * t + 2`, and differ
   for `n ≥ 3 * t + 3` (for example, at `n = 7, t = 1`, `t + 1 = 2` whereas `⌈7 / 3⌉ = 3`), while
   preserving all three graded-broadcast steps whenever `3 * t < n`.
2. **Round count (`3` vs. "four-round"):** Counts the `3` communication rounds rather than counting
   the final local output phase as a fourth round.
3. **Grade-0 output value (`default` vs. `ε`):** Outputs `default` of an arbitrary
   `[Inhabited Val]` instead of the empty string `ε`.
4. **Adversary model (static `F` and message table vs. dynamic rushing / adaptive faults):**
   `GradecastSchedule` fixes the corrupted set `F` (`F.card ≤ t`) and message table
   `(byzR1, byzR2, byzR3)` upfront. Because honest transitions are deterministic, quantifying over
   all `sched : GradecastSchedule n Val` captures dynamic rushing message choices on a fixed
   corrupted set `F` (analogous to
   `Cslib.Distributed.Byzantine.SyncProtocol.adaptiveState_eq_state`),
   while adaptive corruption chosen mid-execution is covered only by reducing to the final
   corrupted set.
5. **Optional honest-dealer input (`Option Val`):** `dealerInput : Option Val` allows an honest
   dealer to send nothing (`none`); `validity` explicitly assumes `sched.dealerInput = some v`.
6. **Uniqueness condition on `uniqueAboveOn` thresholds:** Both `round3HonestVote` and
   `decideOutput` extract a value via `Cslib.Distributed.Byzantine.uniqueAboveOn`, which returns
   `none` when two distinct non-`none` values simultaneously meet the threshold. When `3 * t < n`
   and `F.card ≤ t`, at most one value can appear `n - t` times and at most one value can appear
   `t + 1` times in any party's round-3 inbox, so ties never occur in protocol runs; on arbitrary
   inboxes passed directly to `decideOutput`, ties fall through to `⟨default, 0⟩`.
7. **No message-length bound `k`:** In [Feldman and Micali][FeldmanMicali1997] (§5.2, pp. 893–894),
   Protocol Gradecast takes a message-length bound `k` used by Claim T1-1 (no good player sends a
   message longer than `k`) and the polynomial-time half of Theorem 1; as remarked on p. 894,
   omitting the bound leaves properties 1–3 intact while losing the polynomial-time guarantee.
   This formalization omits `k` and accepts arbitrary values in `Val` (tracked under `#11037`).

## Model choice and sibling placement

* **Why a dedicated model alongside `SyncProtocol`, `AuthProtocol`, and
  `AsyncByzantine.Protocol`:** `Cslib.Distributed.Byzantine.SyncProtocol` (and its binary
  abbreviation `Protocol`) models unauthenticated arbitrary-round protocols where every process
  starts with a local input (`P → In`) and produces a per-process output;
  `Cslib.Distributed.Byzantine.AuthProtocol` models
  authenticated signature chains (`DolevStrong`); and `Cslib.Distributed.AsyncByzantine.Protocol`
  models unbounded asynchronous executions. Gradecast is a fixed 3-round unauthenticated
  synchronous dealer-broadcast primitive with an asymmetric `Option Val` dealer, per-round
  Byzantine schedules, and a graded output `GradecastOutput Val` (`val : Val`, `grade : Fin 3`).
  Placing it under `Cslib.Distributed.Byzantine` alongside `PhaseKing` keeps `gradecastOutput`
  directly `decide`-computable while reusing `uniqueAboveOn` and `card_filter_le_sdiff_add` from
  `PhaseKing` and `Cslib.Distributed.PartialSynchrony.prevoteQuorum_unique`.

## Main definitions

* `Cslib.Distributed.Byzantine.Gradecast.GradecastSchedule`: 3-round Byzantine message schedule.
* `Cslib.Distributed.Byzantine.Gradecast.GradecastOutput`: `(val, grade)` output with
  `grade : Fin 3`.
* `Cslib.Distributed.Byzantine.Gradecast.round1Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.round2Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.round3HonestVote` (with interface lemma
  `Cslib.Distributed.Byzantine.Gradecast.unique_round3_vote`),
  `Cslib.Distributed.Byzantine.Gradecast.round3Inbox`,
  `Cslib.Distributed.Byzantine.Gradecast.decideOutput`,
  `Cslib.Distributed.Byzantine.Gradecast.gradecastOutput`: round transitions and final output.

## Main results

* `Cslib.Distributed.Byzantine.Gradecast.validity`: honest-dealer validity (property 3 in the proof
  of Theorem 1, [FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`).
* `Cslib.Distributed.Byzantine.Gradecast.agreement_of_pos_grade`: positive-grade agreement
  (property 1 in the proof of Theorem 1, [FeldmanMicali1997] §5.2, pp. 893–894; step toward
  `#11037`).
* `Cslib.Distributed.Byzantine.Gradecast.grade_gap_le_one`: graded consistency (property 2 in the
  proof of Theorem 1, [FeldmanMicali1997] §5.2, pp. 893–894; step toward `#11037`):
  `grade i ≤ grade j + 1`, equivalent on `Fin 3` to grade `2` at `i` forcing grade `≥ 1` at `j`.

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.Gradecast

open Cslib.Distributed.Byzantine

/-! ### 1. Multiplicity Counting and Extraction via `uniqueAboveOn` -/

private def countSome {n : ℕ} {Val : Type*} [DecidableEq Val]
    (msgs : Fin n → Option Val) (v : Val) : ℕ :=
  (Finset.univ.filter fun j => msgs j = some v).card

private theorem le_countSome_of_subset {n : ℕ} {Val : Type*} [DecidableEq Val]
    {msgs : Fin n → Option Val} {S : Finset (Fin n)} {v : Val}
    (hS : ∀ j ∈ S, msgs j = some v) :
    S.card ≤ countSome msgs v := by
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hS j hj

private theorem filter_isSome_filter_eq {n : ℕ} {Val : Type*} [DecidableEq Val]
    (msgs : Fin n → Option Val) (v : Val) :
    ((Finset.univ.filter fun j : Fin n => (msgs j).isSome).filter fun j =>
      msgs j = some v) =
      Finset.univ.filter fun j => msgs j = some v := by
  ext j
  simp +contextual

private theorem uniqueAboveJoin_eq_some_iff {n : ℕ} {Val : Type*} [DecidableEq Val]
    {thr : ℕ} (hthr : 1 ≤ thr) {msgs : Fin n → Option Val} {v : Val} :
    (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) thr msgs).join = some v ↔
      thr ≤ countSome msgs v ∧ ∀ w, thr ≤ countSome msgs w → w = v := by
  rw [Option.join_eq_some_iff, uniqueAboveOn_eq_some_iff hthr]
  simp only [countSome, filter_isSome_filter_eq]
  constructor
  · rintro ⟨hv, huniq⟩
    exact ⟨hv, fun w hw => Option.some.inj (huniq (some w) (filter_isSome_filter_eq msgs w ▸ hw))⟩
  · rintro ⟨hv, huniq⟩
    refine ⟨hv, fun w hw => ?_⟩
    cases w with
    | none =>
        have h0 : ((Finset.univ.filter fun j : Fin n => (msgs j).isSome).filter fun j =>
            msgs j = none).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j hj hnone => by
            simp [hnone] at hj)
        omega
    | some w => exact congrArg some (huniq w (filter_isSome_filter_eq msgs w ▸ hw))

private theorem uniqueAboveJoin_gradeTwo_eq_some_iff {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {msgs : Fin n → Option Val} {v : Val} :
    (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (n - t) msgs).join = some v ↔
      n - t ≤ countSome msgs v := by
  rw [Option.join_eq_some_iff, uniqueAboveOn_eq_some_iff_of_lt_two_mul, countSome,
    filter_isSome_filter_eq]
  have hcard : (Finset.univ.filter fun j : Fin n => (msgs j).isSome).card ≤ n := by finset_card
  omega

/-! ### 2. Synchronous Three-Round Model and Transition Semantics -/

/-- Synchronous Byzantine message schedule for one Gradecast instance. When `dealer ∉ F`, the
dealer honestly distributes `dealerInput`; otherwise `byzR1` determines each receiver's round-1
input. In rounds 2 and 3, `byzR2 s i` and `byzR3 s i` supply messages from Byzantine senders
`s ∈ F`. -/
structure GradecastSchedule (n : ℕ) (Val : Type*) where
  /-- Round-1 value broadcast when the dealer is honest. -/
  dealerInput : Option Val
  /-- Per-receiver round-1 values injected by a Byzantine dealer. -/
  byzR1 : Fin n → Option Val
  /-- Round-2 echo messages `byzR2 s i` sent from Byzantine party `s` to `i`. -/
  byzR2 : Fin n → Fin n → Option Val
  /-- Round-3 vote messages `byzR3 s i` sent from Byzantine party `s` to `i`. -/
  byzR3 : Fin n → Fin n → Option Val

/-- Gradecast output pair `(val, grade)` where `grade ∈ {0, 1, 2}`. -/
structure GradecastOutput (Val : Type*) where
  /-- Value output by a party at the end of Gradecast. -/
  val : Val
  /-- Confidence grade in `{0, 1, 2}` assigned to the output. -/
  grade : Fin 3
  deriving @[expose] DecidableEq

/-- Round-1 value delivered to party `i` from `dealer`. -/
@[expose] def round1Inbox {n : ℕ} {Val : Type*} (F : Finset (Fin n)) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i : Fin n) : Option Val :=
  if dealer ∈ F then sched.byzR1 i else sched.dealerInput

/-- Round-2 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` echo their
round-1 inbox `round1Inbox F dealer sched s`. -/
@[expose] def round2Inbox {n : ℕ} {Val : Type*} (F : Finset (Fin n)) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i s : Fin n) : Option Val :=
  if s ∈ F then sched.byzR2 s i else round1Inbox F dealer sched s

/-- Round-3 vote computed by an honest party `s`: `some v*` if `v*` is the unique value sent by
at least `n - t` senders in `round2Inbox` (equivalent to existence when `3 * t < n`), and `none`
otherwise. -/
@[expose] def round3HonestVote {n : ℕ} {Val : Type*} [DecidableEq Val]
    (F : Finset (Fin n)) (dealer : Fin n) (t : ℕ)
    (sched : GradecastSchedule n Val) (s : Fin n) : Option Val :=
  (uniqueAboveOn (Finset.univ.filter fun j => (round2Inbox F dealer sched s j).isSome)
    (n - t) (round2Inbox F dealer sched s)).join

/-- Round-3 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` send
`round3HonestVote F dealer t sched s`. -/
@[expose] def round3Inbox {n : ℕ} {Val : Type*} [DecidableEq Val]
    (F : Finset (Fin n)) (dealer : Fin n) (t : ℕ)
    (sched : GradecastSchedule n Val) (i s : Fin n) : Option Val :=
  if s ∈ F then sched.byzR3 s i else round3HonestVote F dealer t sched s

/-- Local Gradecast decision function applied by party `i` to its round-3 inbox `msgs`:
- `⟨v*, 2⟩` if `v*` is the unique value with `{j | msgs j = some v*}.card ≥ n - t`
- `⟨v*, 1⟩` otherwise if `v*` is the unique value with `{j | msgs j = some v*}.card ≥ t + 1`
  (ties, where two distinct values both reach `t + 1`, yield `⟨default, 0⟩`)
- `⟨default, 0⟩` otherwise. -/
@[expose] def decideOutput {n : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (t : ℕ) (msgs : Fin n → Option Val) : GradecastOutput Val :=
  let someSenders := Finset.univ.filter fun j => (msgs j).isSome
  match (uniqueAboveOn someSenders (n - t) msgs).join with
  | some v => ⟨v, 2⟩
  | none =>
      match (uniqueAboveOn someSenders (t + 1) msgs).join with
      | some v => ⟨v, 1⟩
      | none => ⟨default, 0⟩

/-- Final Gradecast output `(val, grade)` of party `i` under schedule `sched`. -/
@[expose] def gradecastOutput {n : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (F : Finset (Fin n)) (dealer : Fin n) (t : ℕ)
    (sched : GradecastSchedule n Val) (i : Fin n) : GradecastOutput Val :=
  decideOutput t (round3Inbox F dealer t sched i)

private theorem decideOutput_spec {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) (msgs : Fin n → Option Val) :
    (∃ v, n - t ≤ countSome msgs v ∧ decideOutput t msgs = ⟨v, 2⟩) ∨
    (∃ v, (∀ w, ¬ n - t ≤ countSome msgs w) ∧ t + 1 ≤ countSome msgs v ∧
      (∀ w, t + 1 ≤ countSome msgs w → w = v) ∧ decideOutput t msgs = ⟨v, 1⟩) ∨
    ((∀ w, ¬ n - t ≤ countSome msgs w) ∧
      (¬ ∃ v, t + 1 ≤ countSome msgs v ∧ ∀ w, t + 1 ≤ countSome msgs w → w = v) ∧
      decideOutput t msgs = ⟨default, 0⟩) := by
  dsimp only [decideOutput]
  cases hm₂ :
      (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (n - t) msgs).join with
  | some v =>
      left
      exact ⟨v, (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp hm₂, rfl⟩
  | none =>
      have hno2 : ∀ w, ¬ n - t ≤ countSome msgs w := fun w hw => by
        have := (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hw
        simp [hm₂] at this
      cases hm₁ :
          (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (t + 1) msgs).join with
      | some v =>
          right; left
          obtain ⟨hv, huniq⟩ := (uniqueAboveJoin_eq_some_iff (Nat.succ_pos t)).mp hm₁
          exact ⟨v, hno2, hv, huniq, rfl⟩
      | none =>
          right; right
          refine ⟨hno2, ?_, rfl⟩
          rintro ⟨v, hv, huniq⟩
          have := (uniqueAboveJoin_eq_some_iff (Nat.succ_pos t)).mpr ⟨hv, huniq⟩
          simp [hm₁] at this

private theorem decideOutput_eq_two_of_count {n t : ℕ} {Val : Type*} [DecidableEq Val]
    [Inhabited Val] (h3t : 3 * t < n) {msgs : Fin n → Option Val} {v : Val}
    (hv : n - t ≤ countSome msgs v) :
    decideOutput t msgs = ⟨v, 2⟩ := by
  rcases decideOutput_spec h3t msgs with ⟨w, hw, h⟩ | ⟨_, hno, _⟩ | ⟨hno, _⟩
  · have hwv : w = v := Option.some.inj
        (((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hw).symm.trans
          ((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hv))
    exact hwv ▸ h
  · exact absurd hv (hno v)
  · exact absurd hv (hno v)

/-! ### 3. Core Gradecast Correctness Steps (`#11037`) -/

/-- Interface lemma for `round3HonestVote`: when `3 * t < n` and `F.card ≤ t`, no two parties
accumulate `n - t` round-2 echoes for distinct values, so no two honest parties send distinct
round-3 votes `v₁ ≠ v₂`. -/
theorem unique_round3_vote {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i₁ i₂ : Fin n} {v₁ v₂ : Val}
    (h₁ : round3HonestVote F dealer t sched i₁ = some v₁)
    (h₂ : round3HonestVote F dealer t sched i₂ = some v₂) :
    v₁ = v₂ :=
  Cslib.Distributed.PartialSynchrony.prevoteQuorum_unique
    (honestEcho := round1Inbox F dealer sched)
    (m₁ := round2Inbox F dealer sched i₁)
    (m₂ := round2Inbox F dealer sched i₂)
    (by simp only [Fintype.card_fin]; exact h3t) hF
    (fun s hs _ hw => by simp only [round2Inbox, hs, ↓reduceIte] at hw; exact hw)
    (fun s hs _ hw => by simp only [round2Inbox, hs, ↓reduceIte] at hw; exact hw)
    (by
      simp only [Fintype.card_fin]
      exact (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp h₁)
    (by
      simp only [Fintype.card_fin]
      exact (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp h₂)

private theorem round3_pos_count_unique {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i₁ i₂ : Fin n} {v₁ v₂ : Val}
    (h₁ : t + 1 ≤ countSome (round3Inbox F dealer t sched i₁) v₁)
    (h₂ : t + 1 ≤ countSome (round3Inbox F dealer t sched i₂) v₂) :
    v₁ = v₂ := by
  have hs₁ : ∃ s₁ ∈ Finset.univ.filter (fun s => round3Inbox F dealer t sched i₁ s = some v₁),
      s₁ ∉ F := by
    finset_card [countSome]
  have hs₂ : ∃ s₂ ∈ Finset.univ.filter (fun s => round3Inbox F dealer t sched i₂ s = some v₂),
      s₂ ∉ F := by
    finset_card [countSome]
  obtain ⟨s₁, hs₁Mem, hs₁Honest⟩ := hs₁
  obtain ⟨s₂, hs₂Mem, hs₂Honest⟩ := hs₂
  have hm₁ := (Finset.mem_filter.mp hs₁Mem).2
  have hm₂ := (Finset.mem_filter.mp hs₂Mem).2
  simp only [round3Inbox, hs₁Honest, hs₂Honest, ↓reduceIte] at hm₁ hm₂
  exact unique_round3_vote h3t hF dealer sched hm₁ hm₂

/-- Honest-dealer validity (property 3 in the proof of Theorem 1,
[Feldman and Micali][FeldmanMicali1997], §5.2, pp. 893–894; step toward `#11037`): when
`3 * t < n`, `F.card ≤ t`, and an honest dealer `dealer ∉ F` distributes `some v`, every party
`i` outputs `⟨v, 2⟩`. -/
theorem validity {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) {dealer : Fin n}
    (hd : dealer ∉ F) (sched : GradecastSchedule n Val) {v : Val}
    (hinit : sched.dealerInput = some v) (i : Fin n) :
    gradecastOutput F dealer t sched i = ⟨v, 2⟩ := by
  have hHcard : n - t ≤ (Finset.univ \ F).card := by finset_card
  have hr3Vote : ∀ s, s ∉ F → round3HonestVote F dealer t sched s = some v := by
    intro s _
    rw [round3HonestVote, uniqueAboveJoin_gradeTwo_eq_some_iff h3t]
    refine le_trans hHcard (le_countSome_of_subset fun u hu => ?_)
    have huh := (Finset.mem_sdiff.mp hu).right
    simp [round2Inbox, round1Inbox, huh, hd, hinit]
  have hr3Count : n - t ≤ countSome (round3Inbox F dealer t sched i) v := by
    refine le_trans hHcard (le_countSome_of_subset fun s hs => ?_)
    have hsh := (Finset.mem_sdiff.mp hs).right
    simp only [round3Inbox, hsh, ↓reduceIte]
    exact hr3Vote s hsh
  exact decideOutput_eq_two_of_count h3t hr3Count

private theorem grade_pos_le_count {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {msgs : Fin n → Option Val}
    (hpos : 1 ≤ (decideOutput t msgs).grade.val) :
    t + 1 ≤ countSome msgs (decideOutput t msgs).val := by
  rcases decideOutput_spec h3t msgs with ⟨v, hv, h⟩ | ⟨v, _, hv, _, h⟩ | ⟨_, _, h⟩ <;>
    simp only [h] at hpos ⊢
  · omega
  · exact hv
  · simp at hpos

/-- Positive-grade agreement (property 1 in the proof of Theorem 1,
[Feldman and Micali][FeldmanMicali1997], §5.2, pp. 893–894; step toward `#11037`): when
`3 * t < n` and `F.card ≤ t`, any two parties `i, j` outputting grades `≥ 1` agree on their
output value. -/
theorem agreement_of_pos_grade {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i j : Fin n}
    (hi : 1 ≤ (gradecastOutput F dealer t sched i).grade.val)
    (hj : 1 ≤ (gradecastOutput F dealer t sched j).grade.val) :
    (gradecastOutput F dealer t sched i).val = (gradecastOutput F dealer t sched j).val :=
  round3_pos_count_unique h3t hF dealer sched
    (grade_pos_le_count h3t hi) (grade_pos_le_count h3t hj)

private theorem grade_eq_two_le_count {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {msgs : Fin n → Option Val} (h2 : (decideOutput t msgs).grade = 2) :
    n - t ≤ countSome msgs (decideOutput t msgs).val := by
  rcases decideOutput_spec h3t msgs with ⟨v, hv, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;>
    simp only [h] at h2 ⊢
  · exact hv
  all_goals simp at h2

private theorem gradeOne_le_of_gradeTwo {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i : Fin n} {v : Val}
    (h₂ : n - t ≤ countSome (round3Inbox F dealer t sched i) v) (j : Fin n) :
    t + 1 ≤ countSome (round3Inbox F dealer t sched j) v := by
  have hHonest : ∀ s ∉ F, round3Inbox F dealer t sched i s = round3Inbox F dealer t sched j s :=
    fun s hs => by simp only [round3Inbox, hs, ↓reduceIte]
  have hi := card_filter_le_sdiff_add (F := F) hHonest (some v)
  have hj : ((Finset.univ \ F).filter fun s => round3Inbox F dealer t sched j s = some v).card ≤
      countSome (round3Inbox F dealer t sched j) v :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  simp only [countSome] at h₂ hj ⊢
  omega

/-- Graded consistency (property 2 in the proof of Theorem 1,
[Feldman and Micali][FeldmanMicali1997], §5.2, pp. 893–894; step toward `#11037`): when
`3 * t < n` and `F.card ≤ t`, output grades of any two parties `i, j` satisfy
`grade i ≤ grade j + 1` (equivalently on `Fin 3`, grade `2` at `i` forces grade `≥ 1` at `j` and
`|grade i - grade j| ≤ 1`). -/
theorem grade_gap_le_one {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i j : Fin n) :
    (gradecastOutput F dealer t sched i).grade.val ≤
      (gradecastOutput F dealer t sched j).grade.val + 1 := by
  have hilt : (gradecastOutput F dealer t sched i).grade.val < 3 := Fin.isLt _
  by_cases hi : (gradecastOutput F dealer t sched i).grade = 2
  · have hj₁ : t + 1 ≤ countSome (round3Inbox F dealer t sched j)
        (gradecastOutput F dealer t sched i).val :=
      gradeOne_le_of_gradeTwo h3t hF dealer sched (grade_eq_two_le_count h3t hi) j
    have hjUniq : ∀ w, t + 1 ≤ countSome (round3Inbox F dealer t sched j) w →
        w = (gradecastOutput F dealer t sched i).val :=
      fun w hw => round3_pos_count_unique h3t hF dealer sched hw hj₁
    rcases decideOutput_spec h3t (round3Inbox F dealer t sched j) with
        ⟨_, _, hj⟩ | ⟨_, _, _, _, hj⟩ | ⟨_, hno, _⟩
    · simp only [gradecastOutput, hj]; omega
    · simp only [gradecastOutput, hj]; omega
    · exact absurd ⟨_, hj₁, hjUniq⟩ hno
  · have hne : (gradecastOutput F dealer t sched i).grade.val ≠ 2 :=
      fun h => hi (Fin.ext h)
    omega

end Cslib.Distributed.Byzantine.Gradecast
