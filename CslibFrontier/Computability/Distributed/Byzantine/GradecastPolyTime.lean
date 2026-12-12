/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Gradecast
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime

/-!
# Multi-Tape Turing-Machine Polynomial Time for Message-Bounded Gradecast

This module formalizes the polynomial-time half of Theorem 1
([Feldman and Micali][FeldmanMicali1997], §3, pp. 888–889 for unary message bounds and
Definition 10; §5.2, pp. 893–894 for Protocol Gradecast, Theorem 1, and remarks; step toward
`#11037`), in the repo's multi-tape Turing-machine model (`Turing.MultiTapeTM.ComputableInPolyTime`
and `Turing.MultiTapeTM.MultiTapeTM.ComputesInTimeAndSpace`).

## Source-to-Lean mapping

* **Unary parameters (`encUnary`):** In [FeldmanMicali1997] (p. 888), the message-bound input `k`
  and network size `n` are presented in unary so prefix truncation and per-round message scans run
  in time polynomial in `n + k`. `GradecastStepInput` packages `(n, t, inbox)` with `n` and `t`
  encoded in unary (`encUnary`) and `inbox` encoded as a framed list of silently encoded optional
  bitstrings (`encInbox := encList (encSilentOption encBits)`).
* **Executable local steps:**
  - `uniqueAboveSomeList`: scans a list inbox to extract the unique `some v` with multiplicity at
    least `thr` (agreeing with `uniqueAboveOn` on `List.ofFn msgs` via `uniqueAboveSomeList_ofFn`).
  - `round3VoteStep` and `decideOutputStep`: local round-3 voting and round-4 decision procedures
    matching `boundedRound3HonestVote` and `boundedGradecastOutput` on `List.ofFn`.
* **Adversary-length-independent polynomial time (`boundedGradecast_polyTime_in_n_add_k`):**
  Because every incoming message is truncated to its `k`-bit prefix before entering local
  computation, the encoded input to each local step has length bounded by `O(n * (k + 1))`
  regardless of the raw lengths of Byzantine messages in `sched`. Composing this input-size bound
  with the multi-tape Turing machines certifying `round3VoteStep` and `decideOutputStep` yields
  fixed binary multi-tape Turing machines and a single polynomially bounded `Q : ℕ → ℕ` such that
  every party's local round-3 vote and round-4 decision execute in time and space at most
  `Q (n + k)` across all `n`, `t < n`, `k`, `F`, `dealer`, and arbitrary schedules `sched`.

## Main definitions

* `Cslib.Distributed.Byzantine.Gradecast.GradecastStepInput`: local input `(n, t, inbox)` to a
  round-3 or round-4 Gradecast transition.
* `Cslib.Distributed.Byzantine.Gradecast.encOptBits`,
  `Cslib.Distributed.Byzantine.Gradecast.encInbox`,
  `Cslib.Distributed.Byzantine.Gradecast.encGradecastStepInput`,
  `Cslib.Distributed.Byzantine.Gradecast.encGradecastOutput`: binary encodings of messages,
  inboxes, local inputs, and outputs.
* `Cslib.Distributed.Byzantine.Gradecast.uniqueAboveSomeList`,
  `Cslib.Distributed.Byzantine.Gradecast.round3VoteStep`,
  `Cslib.Distributed.Byzantine.Gradecast.decideOutputStep`: executable list-based local transitions.

## Main results

* `Cslib.Distributed.Byzantine.Gradecast.round3VoteStep_eq_boundedRound3HonestVote`,
  `Cslib.Distributed.Byzantine.Gradecast.decideOutputStep_eq_boundedGradecastOutput`: exact
  semantic equivalence with `Gradecast.lean`'s round-3 vote and round-4 decision.
* `Cslib.Distributed.Byzantine.Gradecast.computableInPolyTime_round3VoteStep`,
  `Cslib.Distributed.Byzantine.Gradecast.computableInPolyTime_decideOutputStep`: multi-tape
  Turing-machine polynomial-time certificates.
* `Cslib.Distributed.Byzantine.Gradecast.boundedGradecast_polyTime_in_n_add_k`: uniform
  multi-tape Turing-machine time and space bound `Q (n + k)` independent of raw Byzantine message
  lengths.

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.Gradecast

open Cslib Cslib.Distributed.Byzantine Turing.MultiTapeTM

/-! ### 1. Domain Records and Encodings -/

/-- Local input to a round-3 or round-4 Gradecast step: network size `n`, fault bound `t`, and the
`n`-entry inbox of incoming (already `k`-bit truncated) optional bitstring messages. -/
structure GradecastStepInput where
  /-- Number of parties `n`. -/
  n : ℕ
  /-- Fault threshold `t`. -/
  t : ℕ
  /-- Incoming messages received from the `n` parties. -/
  inbox : List (Option (List Bool))
  deriving @[expose] DecidableEq

/-- Silent option encoding of an optional raw bitstring (`none ↦ []`, `some bs ↦ true :: bs`). -/
abbrev encOptBits : Option (List Bool) ↪ List Bool :=
  encSilentOption encBits

/-- Framed list encoding of an inbox of optional bitstrings. -/
abbrev encInbox : List (Option (List Bool)) ↪ List Bool :=
  encList encOptBits

/-- Framed encoding of `GradecastStepInput`: unary `n` (framed), unary `t` (framed), and framed
inbox `encInbox`. -/
enc_structure encGradecastStepInput : GradecastStepInput where
  n : encUnary, t : encUnary, inbox : encInbox

/-- Unary encoding of a Gradecast confidence grade in `Fin 3`. -/
abbrev encGrade : Fin 3 ↪ List Bool :=
  encFinEnum (Fin 3)

/-- Framed encoding of `GradecastOutput (List Bool)`: raw bitstring `val` (framed) followed by
unary grade in `Fin 3`. -/
enc_structure encGradecastOutput : GradecastOutput (List Bool) where
  val : encBits, grade : encGrade

/-! ### 2. Executable List-Based Local Steps and Semantic Equivalence -/

/-- Extract the unique non-`none` message `some v` appearing at least `thr` times in `msgs`
(for `thr ≥ 1`), returning `none` if zero or multiple distinct non-`none` values meet `thr`. -/
@[expose] def uniqueAboveSomeList (thr : ℕ) (msgs : List (Option (List Bool))) :
    Option (List Bool) :=
  if thr = 0 then none
  else
    let hits := msgs.filter fun m => m.isSome && decide (thr ≤ msgs.count m)
    if hits.isEmpty then none
    else
      let m := hits.headD none
      if hits.all (fun w => decide (w = m)) then m else none

/-- Executable local round-3 honest vote computation from `GradecastStepInput`. -/
@[expose] def round3VoteStep (inp : GradecastStepInput) : Option (List Bool) :=
  uniqueAboveSomeList (inp.n - inp.t) inp.inbox

/-- Executable local round-4 decision computation from `GradecastStepInput`. -/
@[expose] def decideOutputStep (inp : GradecastStepInput) : GradecastOutput (List Bool) :=
  (uniqueAboveSomeList (inp.n - inp.t) inp.inbox).elim
    ((uniqueAboveSomeList (inp.t + 1) inp.inbox).elim ⟨[], 0⟩ (fun v => ⟨v, 1⟩))
    (fun v => ⟨v, 2⟩)

private theorem uniqueAboveSomeList_eq_some_iff {thr : ℕ} (hthr : 1 ≤ thr)
    {msgs : List (Option (List Bool))} {v : List Bool} :
    uniqueAboveSomeList thr msgs = some v ↔
      thr ≤ msgs.count (some v) ∧ ∀ w, thr ≤ msgs.count (some w) → w = v := by
  have hne0 : thr ≠ 0 := by omega
  let hits := msgs.filter fun m => m.isSome && decide (thr ≤ msgs.count m)
  have hmem : ∀ m, m ∈ hits ↔ m.isSome ∧ thr ≤ msgs.count m := fun m => by
    simp only [hits, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨And.right, fun ⟨hs, hc⟩ => ⟨List.count_pos_iff.mp (by omega), hs, hc⟩⟩
  have hdef : uniqueAboveSomeList thr msgs =
      if hits.isEmpty then none
      else if hits.all (fun w => decide (w = hits.headD none)) then hits.headD none else none := by
    simp [uniqueAboveSomeList, hne0, hits]
  rw [hdef]
  constructor
  · intro h
    cases hhits : hits with
    | nil => simp [hhits] at h
    | cons m rest =>
        simp only [hhits, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons] at h
        split_ifs at h with hall
        subst h
        refine ⟨((hmem (some v)).mp (hhits ▸ List.mem_cons_self)).2, fun w hw => ?_⟩
        have hw_mem : some w ∈ some v :: rest := hhits ▸ (hmem (some w)).mpr ⟨rfl, hw⟩
        exact Option.some.inj (of_decide_eq_true (List.all_eq_true.mp hall (some w) hw_mem))
  · rintro ⟨hv, huniq⟩
    have hv_mem : some v ∈ hits := (hmem (some v)).mpr ⟨rfl, hv⟩
    cases hhits : hits with
    | nil => simp [hhits] at hv_mem
    | cons m rest =>
        obtain ⟨hm_some, hm_cnt⟩ := (hmem m).mp (hhits ▸ List.mem_cons_self)
        rcases Option.isSome_iff_exists.mp hm_some with ⟨u, rfl⟩
        obtain rfl : u = v := huniq u hm_cnt
        have hall : (some u :: rest).all (fun w => decide (w = some u)) = true := by
          refine List.all_eq_true.mpr fun w hw => ?_
          obtain ⟨hw_some, hw_cnt⟩ := (hmem w).mp (hhits ▸ hw)
          rcases Option.isSome_iff_exists.mp hw_some with ⟨w', rfl⟩
          simp [huniq w' hw_cnt]
        simp [hall]

/-- `uniqueAboveSomeList` on `List.ofFn msgs` agrees identically with `uniqueAboveOn` joined over
non-`none` senders for every positive threshold `thr ≥ 1`. -/
theorem uniqueAboveSomeList_ofFn {n thr : ℕ} (hthr : 1 ≤ thr) (msgs : Fin n → Option (List Bool)) :
    uniqueAboveSomeList thr (List.ofFn msgs) =
      (uniqueAboveOn (Finset.univ.filter fun j => (msgs j).isSome) thr msgs).join := by
  have hcnt (w : List Bool) : (List.ofFn msgs).count (some w) =
      (Finset.univ.filter fun j : Fin n => msgs j = some w).card := by
    rw [List.count_eq_countP, List.countP_ofFn]
    simp
  refine Option.ext fun v => ?_
  simp only [uniqueAboveSomeList_eq_some_iff hthr, uniqueAboveJoin_eq_some_iff hthr, hcnt]

/-- `round3VoteStep` computes `boundedRound3HonestVote` on `List.ofFn` whenever `t < n`. -/
theorem round3VoteStep_eq_boundedRound3HonestVote {n t : ℕ} (ht : t < n) (k : ℕ)
    (F : Finset (Fin n)) (dealer : Fin n) (sched : GradecastSchedule (Fin n) (List Bool))
    (s : Fin n) :
    round3VoteStep ⟨n, t, List.ofFn (boundedRound2Inbox k F dealer sched s)⟩ =
      boundedRound3HonestVote k F dealer t sched s := by
  simpa [round3VoteStep, boundedRound3HonestVote] using
    uniqueAboveSomeList_ofFn (by omega : 1 ≤ n - t) (boundedRound2Inbox k F dealer sched s)

/-- `decideOutputStep` computes `boundedGradecastOutput` on `List.ofFn` whenever `t < n`. -/
theorem decideOutputStep_eq_boundedGradecastOutput {n t : ℕ} (ht : t < n) (k : ℕ)
    (F : Finset (Fin n)) (dealer : Fin n) (sched : GradecastSchedule (Fin n) (List Bool))
    (i : Fin n) :
    decideOutputStep ⟨n, t, List.ofFn (boundedRound3Inbox k F dealer t sched i)⟩ =
      boundedGradecastOutput k F dealer t sched i := by
  have h2 := uniqueAboveSomeList_ofFn (by omega : 1 ≤ n - t)
    (boundedRound3Inbox k F dealer t sched i)
  have h1 := uniqueAboveSomeList_ofFn (Nat.succ_pos t)
    (boundedRound3Inbox k F dealer t sched i)
  simp only [decideOutputStep, boundedGradecastOutput, decideOutput, Fintype.card_fin, h2, h1]
  cases (uniqueAboveOn
    (Finset.univ.filter fun j => (boundedRound3Inbox k F dealer t sched i j).isSome)
    (n - t) (boundedRound3Inbox k F dealer t sched i)).join with
  | some v => rfl
  | none =>
      cases (uniqueAboveOn
        (Finset.univ.filter fun j => (boundedRound3Inbox k F dealer t sched i j).isSome)
        (t + 1) (boundedRound3Inbox k F dealer t sched i)).join with
      | some v => rfl
      | none => rfl

/-! ### 3. Multi-Tape Turing-Machine Polynomial-Time Certificates -/

private theorem computableInPolyTime_uniqueAboveSomeList :
    ComputableInPolyTime
      (fun p : ℕ × List (Option (List Bool)) => uniqueAboveSomeList p.1 p.2)
      (encProd encUnary encInbox) encOptBits := by
  polytime [uniqueAboveSomeList]

/-- Local round-3 voting (`round3VoteStep`) is computable in polynomial time on a multi-tape
Turing machine. -/
theorem computableInPolyTime_round3VoteStep :
    ComputableInPolyTime round3VoteStep encGradecastStepInput encOptBits := by
  have h := computableInPolyTime_uniqueAboveSomeList
  polytime [round3VoteStep]

/-- Local round-4 decision (`decideOutputStep`) is computable in polynomial time on a multi-tape
Turing machine. -/
theorem computableInPolyTime_decideOutputStep :
    ComputableInPolyTime decideOutputStep encGradecastStepInput encGradecastOutput := by
  have h := computableInPolyTime_uniqueAboveSomeList
  polytime [decideOutputStep]

/-! ### 4. Adversary-Length-Independent Polynomial Time Bound in `n + k` -/

private theorem length_encGradecastStepInput_le {inp : GradecastStepInput} {k : ℕ}
    (ht : inp.t ≤ inp.n) (hlen : inp.inbox.length ≤ inp.n)
    (helem : ∀ m ∈ inp.inbox, ∀ v, m = some v → v.length ≤ k) :
    (encGradecastStepInput inp).length ≤ 4 * (inp.n + k + 1) ^ 2 := by
  have hlist : (encInbox inp.inbox).length ≤ inp.n * (2 * (k + 1) + 1) :=
    length_encList_le_mul encOptBits hlen fun m hm =>
      length_encOption_le encBits fun v hv => by
        simpa only [encBits_apply] using helem m hm v hv
  have hprod : (encGradecastStepInput inp).length =
      (2 * inp.n + 1) + ((2 * inp.t + 1) + (encInbox inp.inbox).length) := by
    simp [encGradecastStepInput_apply, Cslib.Encoding.length_delimit, encUnary_apply]
  rw [hprod]
  have hmul : inp.n * (2 * (k + 1) + 1) ≤ 3 * (inp.n + k + 1) ^ 2 := by
    nlinarith
  nlinarith

private theorem inbox_ofFn_take_length_le {n k : ℕ} {f : Fin n → Option (List Bool)}
    {m : Option (List Bool)} (hm : m ∈ List.ofFn (fun j => (f j).map (List.take k)))
    {v : List Bool} (hv : m = some v) : v.length ≤ k := by
  rw [List.mem_ofFn] at hm
  obtain ⟨j, rfl⟩ := hm
  cases hfj : f j with
  | none => simp [hfj] at hv
  | some bs =>
      simp only [hfj, Option.map_some, Option.some.injEq] at hv
      subst hv
      exact List.length_take_le k bs

/-- Static-fault intermediate step toward the polynomial-time half of Theorem 1
([Feldman and Micali][FeldmanMicali1997], Definition 10, pp. 888–889; §5.2, Theorem 1,
pp. 893–894; `#11037`): there exist fixed binary
multi-tape Turing machines `tm₃` and `tm₄` and a single polynomially bounded function `Q : ℕ → ℕ`
such that for **every** `n`, `t < n`, message bound `k`, faulty set `F`, dealer `dealer`, raw
Byzantine schedule `sched` (whose adversarial strings may be arbitrarily long before `k`-bit
truncation), and party `i : Fin n`:
1. `tm₃` computes `boundedRound3HonestVote k F dealer t sched i` from `i`'s truncated round-2 inbox
   in at most `Q (n + k)` time and `Q (n + k)` work-tape space; and
2. `tm₄` computes `boundedGradecastOutput k F dealer t sched i` from `i`'s truncated round-3 inbox
   in at most `Q (n + k)` time and `Q (n + k)` work-tape space. -/
theorem boundedGradecast_polyTime_in_n_add_k :
    ∃ (k₃ k₄ : ℕ) (S₃ S₄ : Type) (_ : Finite S₃) (_ : Finite S₄)
      (tm₃ : Turing.MultiTapeTM k₃ Bool S₃) (tm₄ : Turing.MultiTapeTM k₄ Bool S₄)
      (Q : ℕ → ℕ), PolynomiallyBounded Q ∧
      ∀ (n t k : ℕ), t < n →
        ∀ (F : Finset (Fin n)) (dealer : Fin n)
          (sched : GradecastSchedule (Fin n) (List Bool)) (i : Fin n),
          tm₃.ComputesInTimeAndSpace
            (encGradecastStepInput ⟨n, t, List.ofFn (boundedRound2Inbox k F dealer sched i)⟩)
            (encOptBits (boundedRound3HonestVote k F dealer t sched i))
            (Q (n + k)) (Q (n + k)) ∧
          tm₄.ComputesInTimeAndSpace
            (encGradecastStepInput ⟨n, t, List.ofFn (boundedRound3Inbox k F dealer t sched i)⟩)
            (encGradecastOutput (boundedGradecastOutput k F dealer t sched i))
            (Q (n + k)) (Q (n + k)) := by
  obtain ⟨t₃, s₃, ht₃, hs₃, k₃, S₃, hfin₃, tm₃, htm₃⟩ :=
    computableInPolyTime_round3VoteStep.exists_bounds
  obtain ⟨t₄, s₄, ht₄, hs₄, k₄, S₄, hfin₄, tm₄, htm₄⟩ :=
    computableInPolyTime_decideOutputStep.exists_bounds
  obtain ⟨ct₃, dt₃, hct₃⟩ := polynomiallyBounded_iff_le.mp ht₃
  obtain ⟨cs₃, ds₃, hcs₃⟩ := polynomiallyBounded_iff_le.mp hs₃
  obtain ⟨ct₄, dt₄, hct₄⟩ := polynomiallyBounded_iff_le.mp ht₄
  obtain ⟨cs₄, ds₄, hcs₄⟩ := polynomiallyBounded_iff_le.mp hs₄
  let C := max (max ct₃ cs₃) (max ct₄ cs₄)
  let D := max (max dt₃ ds₃) (max dt₄ ds₄)
  let Q : ℕ → ℕ := fun m => C * (4 * (m + 1) ^ 2 + 1) ^ D
  have hQpoly : PolynomiallyBounded Q := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨C * 5 ^ D, 2 * D, fun m => ?_⟩
    have hsq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have hbase : 4 * (m + 1) ^ 2 + 1 ≤ 5 * (m + 1) ^ 2 := by omega
    calc
      C * (4 * (m + 1) ^ 2 + 1) ^ D
        ≤ C * (5 * (m + 1) ^ 2) ^ D :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase D)
      _ = C * 5 ^ D * (m + 1) ^ (2 * D) := by
          rw [mul_pow, ← pow_mul, Nat.mul_assoc]
  have hmono : ∀ {c d x m : ℕ}, c ≤ C → d ≤ D → x ≤ 4 * (m + 1) ^ 2 →
      c * (x + 1) ^ d ≤ Q m := by
    intro c d x m hc hd hx
    calc
      c * (x + 1) ^ d
        ≤ C * (4 * (m + 1) ^ 2 + 1) ^ d :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) d)
      _ ≤ C * (4 * (m + 1) ^ 2 + 1) ^ D :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) hd)
  refine ⟨k₃, k₄, S₃, S₄, hfin₃, hfin₄, tm₃, tm₄, Q, hQpoly,
    fun n t k ht F dealer sched i => ?_⟩
  let inp₂ : GradecastStepInput := ⟨n, t, List.ofFn (boundedRound2Inbox k F dealer sched i)⟩
  let inp₃ : GradecastStepInput := ⟨n, t, List.ofFn (boundedRound3Inbox k F dealer t sched i)⟩
  have hlen₂ : (encGradecastStepInput inp₂).length ≤ 4 * (n + k + 1) ^ 2 :=
    length_encGradecastStepInput_le (le_of_lt ht) (by simp [inp₂]) fun m hm v hv =>
      inbox_ofFn_take_length_le hm hv
  have hlen₃ : (encGradecastStepInput inp₃).length ≤ 4 * (n + k + 1) ^ 2 :=
    length_encGradecastStepInput_le (le_of_lt ht) (by simp [inp₃]) fun m hm v hv =>
      inbox_ofFn_take_length_le hm hv
  have hrun₃ := htm₃ inp₂
  have hrun₄ := htm₄ inp₃
  rw [round3VoteStep_eq_boundedRound3HonestVote ht] at hrun₃
  rw [decideOutputStep_eq_boundedGradecastOutput ht] at hrun₄
  refine ⟨⟨hrun₃.1,
      hrun₃.2.1.mono ((hct₃ _).trans (hmono (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _)) hlen₂)),
      hrun₃.2.2.mono ((hcs₃ _).trans (hmono (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _)) hlen₂))⟩,
    ⟨hrun₄.1,
      hrun₄.2.1.mono ((hct₄ _).trans (hmono (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _)) hlen₃)),
      hrun₄.2.2.mono ((hcs₄ _).trans (hmono (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _)) hlen₃))⟩⟩

end Cslib.Distributed.Byzantine.Gradecast
