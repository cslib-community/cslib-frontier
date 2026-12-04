/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.PhaseKing
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import CslibFrontier.Tactic.FinsetCard

/-!
# Feldman–Micali 3-Round Synchronous Gradecast (`n > 3 * t`)

This module formalizes an **unregistered intermediate step** toward the three graded-broadcast
correctness properties (Properties 1–3) of Protocol Gradecast and Theorem 1 in §5.2 (pp. 893–894)
of P. Feldman and S. Micali, *"An Optimal Probabilistic Protocol for Synchronous Byzantine
Agreement"*, SIAM J. Comput. 26(4):873–933, 1997, for `n` parties tolerating a corrupted set
`F : Finset (Fin n)` with `F.card ≤ t` and `3 * t < n`. (Locators follow the MIT scan of §5.2,
where p. 892 containing the graded-broadcast definition was missing; the STOC 1988 version was not
inspected, polynomial-time efficiency claims of Theorem 1 are out of scope, and no
`CslibFrontierResults/` registration is claimed.)

## Source-to-Lean mapping

* Parties `1, …, n` map to `Fin n`, corrupted parties to `F : Finset (Fin n)` with `F.card ≤ t`
  and `3 * t < n`, and the round-by-round schedule to `sched : GradecastSchedule n Val`.
* Communication rounds 1–3 map to `round1Inbox`, `round2Inbox`, and `round3Inbox`, and local
  decisions `(val, grade)` map to `gradecastOutput F dealer t sched i : GradecastOutput Val`.
* Theorem 1, Property 1 (positive-grade agreement) maps to `agreement_of_pos_grade`.
* Theorem 1, Property 2 (grade `2` forces grade `≥ 1` everywhere) maps to `consistency`.
* Theorem 1, Property 3 (honest dealer validity) maps to `validity`.
* `unique_round3_vote` is the round-3 honest-vote uniqueness helper, and `grade_gap_le_one` is a
  derived corollary of Property 2 (`consistency`), not a separate source property.
* All four security theorems quantify over arbitrary party indices `i, j : Fin n` under the
  deterministic output rule `gradecastOutput`, so they immediately restrict to good parties `∉ F`.

## Deviations from Feldman–Micali (1997) §5.2

1. **Thresholds (`n - t` and `t + 1` vs. `2n / 3` and `n / 3`):** The source uses `tally ≥ 2n / 3`
   in steps 3 and 4.1 and `tally ≥ n / 3` in step 4.2 under fewer than `n / 3` faults. This
   formalization uses explicit `n - t` and `t + 1` with `3 * t < n` and `F.card ≤ t`. These
   coincide at `n = 3 * t + 1` and differ otherwise (for example, at `n = 7, t = 1`, `t + 1 = 2`
   whereas `⌈7 / 3⌉ = 3`), while preserving Properties 1–3 whenever `3 * t < n`.
2. **Round count (`3` vs. "four-round"):** Theorem 1 describes Gradecast as a "four-round" protocol
   (counting the final local decision phase); we count the `3` communication rounds.
3. **Grade-0 output value (`default` vs. `ε`):** On grade `0`, the source outputs the empty string
   `ε`; we output `default` of an arbitrary `[Inhabited Val]`.
4. **Adversary model (static `F` and message table vs. dynamic rushing):** The source allows a
   dynamic rushing adversary. `GradecastSchedule` fixes the final corrupted subset `F`
   (`F.card ≤ t`) and message table `(byzR1, byzR2, byzR3)` upfront. Because honest transitions are
   deterministic, quantifying over all `sched : GradecastSchedule n Val` captures dynamic/rushing
   message choices on that corrupted set (analogous to
   `Cslib.Distributed.Byzantine.Protocol.adaptiveState_eq_state`).
5. **Optional honest-dealer input (`Option Val`):** `dealerInput : Option Val` allows an honest
   dealer to send nothing (`none`), which the source's sender does not do; `validity` assumes
   `sched.dealerInput = some v`.

## Model choice and module placement

* **Why a dedicated model instead of `Cslib.Distributed.Byzantine.{Protocol,MultivaluedProtocol}`:**
  `Protocol` and `MultivaluedProtocol` model arbitrary-round consensus where every process starts
  with a local input (`P → V`) and outputs an ungraded value (`P → S → V`). Gradecast is a fixed
  3-round dealer-broadcast primitive with an asymmetric dealer holding `Option Val`, per-round
  Byzantine schedules, and a graded confidence output `Val × Fin 3`. Keeping this closed-form
  schedule keeps `gradecastOutput` directly `decide`-computable while reusing
  `Cslib.Distributed.Byzantine.uniqueAboveOn` for quorum extraction.
* **Module placement:** Although Gradecast uses no cryptographic assumptions, it sits under
  `Crypto/Protocols/MPC/` (distinct from the all-to-all wrapper combinator in
  `CslibFrontier/Crypto/Protocols/MPC/Broadcast.lean`) because its primary consumers are
  information-theoretic MPC and verifiable secret sharing protocols.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Gradecast.GradecastSchedule`: 3-round Byzantine message schedule.
* `Cslib.Crypto.Protocols.MPC.Gradecast.GradecastOutput`: `(val, grade)` output with
  `grade : Fin 3`.
* `Cslib.Crypto.Protocols.MPC.Gradecast.round1Inbox`,
  `Cslib.Crypto.Protocols.MPC.Gradecast.round2Inbox`,
  `Cslib.Crypto.Protocols.MPC.Gradecast.round3HonestVote`,
  `Cslib.Crypto.Protocols.MPC.Gradecast.round3Inbox`,
  `Cslib.Crypto.Protocols.MPC.Gradecast.decideOutput`,
  `Cslib.Crypto.Protocols.MPC.Gradecast.gradecastOutput`: round transitions and final output.

## Main results

* `Cslib.Crypto.Protocols.MPC.Gradecast.unique_round3_vote`: round-3 honest-vote uniqueness helper.
* `Cslib.Crypto.Protocols.MPC.Gradecast.validity`: Property 3 (honest dealer validity).
* `Cslib.Crypto.Protocols.MPC.Gradecast.agreement_of_pos_grade`: Property 1 (positive-grade
  agreement).
* `Cslib.Crypto.Protocols.MPC.Gradecast.consistency`: Property 2 (grade `2` forces grade `≥ 1`).
* `Cslib.Crypto.Protocols.MPC.Gradecast.grade_gap_le_one`: derived corollary of `consistency`
  bounding output grade differences by `1`.

## References

* P. Feldman and S. Micali, *"An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement"*, SIAM J. Comput. 26(4):873–933, 1997, §5.2, Protocol Gradecast and Theorem 1,
  pp. 893–894 (cited in prose as an unregistered step without a `references.bib` entry).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Gradecast

open Cslib.Distributed.Byzantine

/-! ### 1. Multiplicity Counting and Majority Extraction via `uniqueAboveOn` -/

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
  deriving @[expose] DecidableEq, Repr

/-- Round-1 value delivered to party `i` from `dealer`. -/
@[expose] def round1Inbox {n : ℕ} {Val : Type*} (F : Finset (Fin n)) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i : Fin n) : Option Val :=
  if dealer ∈ F then sched.byzR1 i else sched.dealerInput

/-- Round-2 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` echo their
round-1 inbox `round1Inbox F dealer sched s`. -/
@[expose] def round2Inbox {n : ℕ} {Val : Type*} (F : Finset (Fin n)) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i s : Fin n) : Option Val :=
  if s ∈ F then sched.byzR2 s i else round1Inbox F dealer sched s

/-- Round-3 vote computed by an honest party `s`: `some v*` if `s` received at least `n - t`
round-2 echoes for `v*`, and `none` otherwise. -/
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
- `(v*, 2)` if `n - t ≤ countSome msgs v*`
- `(v*, 1)` if no value reaches `n - t`, and `t + 1 ≤ countSome msgs v*`
- `(default, 0)` otherwise. -/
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

/-! ### 3. Core Gradecast Correctness Steps (Feldman–Micali 1997 §5.2, Theorem 1) -/

private theorem round2_unique_value {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i₁ i₂ : Fin n} {v₁ v₂ : Val}
    (h₁ : n - t ≤ countSome (round2Inbox F dealer sched i₁) v₁)
    (h₂ : n - t ≤ countSome (round2Inbox F dealer sched i₂) v₂) :
    v₁ = v₂ := by
  have hs : ∃ s ∈ (Finset.univ.filter fun s => round2Inbox F dealer sched i₁ s = some v₁) ∩
      (Finset.univ.filter fun s => round2Inbox F dealer sched i₂ s = some v₂), s ∉ F := by
    finset_card [countSome]
  obtain ⟨s, hsInter, hsHonest⟩ := hs
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hsInter
  have hm₁ := (Finset.mem_filter.mp hs₁).2
  have hm₂ := (Finset.mem_filter.mp hs₂).2
  simp only [round2Inbox, hsHonest, ↓reduceIte] at hm₁ hm₂
  exact Option.some.inj (hm₁.symm.trans hm₂)

/-- **Unique Round-3 Vote:** when `3 * t < n` and `F.card ≤ t`, no two parties accumulate
`n - t` round-2 echoes for distinct values; in particular, no two honest parties send distinct
round-3 votes `v₁ ≠ v₂`. -/
theorem unique_round3_vote {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i₁ i₂ : Fin n} {v₁ v₂ : Val}
    (h₁ : round3HonestVote F dealer t sched i₁ = some v₁)
    (h₂ : round3HonestVote F dealer t sched i₂ = some v₂) :
    v₁ = v₂ :=
  round2_unique_value h3t hF dealer sched
    ((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp h₁)
    ((uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp h₂)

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

/-- **Validity (Feldman–Micali 1997 §5.2, Theorem 1, Property 3 — unregistered step):** when
`3 * t < n`, `F.card ≤ t`, and an honest dealer `dealer ∉ F` distributes `some v`, every party `i`
(in particular, every honest party `i ∉ F`) outputs `⟨v, 2⟩`. -/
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
  have hmaj : (uniqueAboveOn (Finset.univ.filter fun j =>
      (round3Inbox F dealer t sched i j).isSome) (n - t)
      (round3Inbox F dealer t sched i)).join = some v :=
    (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mpr hr3Count
  simp [gradecastOutput, decideOutput, hmaj]

private theorem grade_pos_le_count {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {msgs : Fin n → Option Val}
    (hpos : 1 ≤ (decideOutput t msgs).grade.val) :
    t + 1 ≤ countSome msgs (decideOutput t msgs).val := by
  dsimp only [decideOutput] at hpos ⊢
  cases hm₂ : (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (n - t) msgs).join with
  | some v =>
      simp only [hm₂] at hpos ⊢
      have hv := (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp hm₂
      omega
  | none =>
      simp only [hm₂] at hpos ⊢
      cases hm₁ :
          (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (t + 1) msgs).join with
      | none => simp [hm₁] at hpos
      | some v => exact ((uniqueAboveJoin_eq_some_iff (Nat.succ_pos t)).mp hm₁).left

/-- **Positive-Grade Agreement (Feldman–Micali 1997 §5.2, Theorem 1, Property 1 — unregistered
step):** when `3 * t < n` and `F.card ≤ t`, any two parties `i, j` (in particular, any two honest
parties) that output positive grades (`≥ 1`) agree on their output values. -/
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
  dsimp only [decideOutput] at h2 ⊢
  cases hm₂ : (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (n - t) msgs).join with
  | some v =>
      simp only
      exact (uniqueAboveJoin_gradeTwo_eq_some_iff h3t).mp hm₂
  | none =>
      simp only [hm₂] at h2
      cases hm₁ :
          (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) (t + 1) msgs).join <;>
        simp [hm₁] at h2

private theorem gradeOne_le_of_gradeTwo {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i : Fin n} {v : Val}
    (h₂ : n - t ≤ countSome (round3Inbox F dealer t sched i) v) (j : Fin n) :
    t + 1 ≤ countSome (round3Inbox F dealer t sched j) v := by
  have hSub : (Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched i s = some v) \ F ⊆
      Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched j s = some v := by
    intro s hs
    obtain ⟨hsFlt, hsHonest⟩ := Finset.mem_sdiff.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    have hsEq := (Finset.mem_filter.mp hsFlt).2
    simp only [round3Inbox, hsHonest, ↓reduceIte] at hsEq ⊢
    exact hsEq
  finset_card [countSome]

/-- **Consistency (Feldman–Micali 1997 §5.2, Theorem 1, Property 2 — unregistered step):** when
`3 * t < n` and `F.card ≤ t`, if any party `i` outputs grade `2`, then every party `j` outputs
grade at least `1` (and by `agreement_of_pos_grade`, outputs the same value). -/
theorem consistency {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i : Fin n}
    (hi : (gradecastOutput F dealer t sched i).grade = 2) (j : Fin n) :
    1 ≤ (gradecastOutput F dealer t sched j).grade.val := by
  have hj₁ : t + 1 ≤ countSome (round3Inbox F dealer t sched j)
      (gradecastOutput F dealer t sched i).val :=
    gradeOne_le_of_gradeTwo h3t hF dealer sched (grade_eq_two_le_count h3t hi) j
  have hmaj₁ : (uniqueAboveOn (Finset.univ.filter fun s =>
      (round3Inbox F dealer t sched j s).isSome) (t + 1)
      (round3Inbox F dealer t sched j)).join = some (gradecastOutput F dealer t sched i).val :=
    (uniqueAboveJoin_eq_some_iff (Nat.succ_pos t)).mpr
      ⟨hj₁, fun w hw => round3_pos_count_unique h3t hF dealer sched hw hj₁⟩
  dsimp only [gradecastOutput, decideOutput]
  cases hmaj₂ : (uniqueAboveOn (Finset.univ.filter fun s =>
      (round3Inbox F dealer t sched j s).isSome) (n - t)
      (round3Inbox F dealer t sched j)).join with
  | some w => simp
  | none => simp [hmaj₁]

/-- **Grade Gap ≤ 1 (corollary of `consistency`):** when `3 * t < n` and `F.card ≤ t`, the grades
output by any two parties `i, j` differ by at most `1`. -/
theorem grade_gap_le_one {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i j : Fin n) :
    (((gradecastOutput F dealer t sched i).grade.val : ℤ) -
      (gradecastOutput F dealer t sched j).grade.val).natAbs ≤ 1 := by
  have h1 := fun hi : (gradecastOutput F dealer t sched i).grade = 2 =>
    consistency h3t hF dealer sched hi j
  have h2 := fun hj : (gradecastOutput F dealer t sched j).grade = 2 =>
    consistency h3t hF dealer sched hj i
  have hi_lt : (gradecastOutput F dealer t sched i).grade.val < 3 := Fin.isLt _
  have hj_lt : (gradecastOutput F dealer t sched j).grade.val < 3 := Fin.isLt _
  by_cases hi : (gradecastOutput F dealer t sched i).grade.val = 2 <;>
    by_cases hj : (gradecastOutput F dealer t sched j).grade.val = 2
  · omega
  · have := h1 (Fin.ext hi); omega
  · have := h2 (Fin.ext hj); omega
  · omega

end Cslib.Crypto.Protocols.MPC.Gradecast
