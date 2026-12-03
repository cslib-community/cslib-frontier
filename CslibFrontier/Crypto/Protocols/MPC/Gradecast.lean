/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Feldman–Micali 3-Round Synchronous Gradecast (`n > 3 * t`)

This module formalizes the 3-round synchronous graded broadcast (Gradecast) protocol of Feldman and
Micali (STOC 1988 / SIAM J. Comput. 1997, *An Optimal Algorithm for Synchronous Byzantine
Agreement*) for `n` parties tolerating a Byzantine subset `F : Finset (Fin n)` with `F.card ≤ t`
and `3 * t < n`:

1. **Quorum & Majority Extraction (`gradeTwoThreshold`, `gradeOneThreshold`, `countSome`,
   `findMajority`):** round-2 threshold `n - t` and round-3 grade thresholds `n - t` (grade `2`) and
   `t + 1` (grade `1`), together with computable majority detection (`findMajority`) over arbitrary
   `[DecidableEq Val]`.
2. **Three-Round Synchronous Transition Model (`GradecastSchedule`, `GradecastOutput`,
   `gradecastOutput`):**
   - **Round 1:** the dealer distributes `dealerInput : Option Val` (`byzR1` if `dealer ∈ F`).
   - **Round 2:** every honest party echoes its received round-1 value (`byzR2` from `F`).
   - **Round 3:** every honest party votes for `v*` if it received `≥ n - t` round-2 echoes of
     `v*` (`byzR3` from `F`).
   - **Output:** `(v*, 2)` if `≥ n - t` round-3 votes for `v*`, else `(v*, 1)` if `≥ t + 1` round-3
     votes for `v*`, else `(default, 0)`.
3. **Classic Gradecast Security Theorems (Zero Axioms):**
   - **Unique round-3 vote (`unique_round3_vote`):** no two honest parties send distinct round-3
     votes `v₁ ≠ v₂`.
   - **Validity (`validity`):** if an honest dealer `dealer ∉ F` sends `some v`, every honest party
     outputs `⟨v, 2⟩`.
   - **Consistency / Knowledge of Agreement (`consistency`):** if any honest party outputs
     `⟨v, 2⟩`, then every honest party `j ∉ F` outputs `(val, grade)` with `val = v` and
     `1 ≤ grade.val`.
   - **Bounded grade gap (`grade_gap_le_one`):** for any two honest parties `i, j ∉ F`, their
     output grades differ by at most `1`.
4. **Tightness at `n = 3, t = 1`:** explicit counterexamples (`equivocation_three_one`,
   `grade_gap_two_three_one`) showing that at `3 * t = n` a single Byzantine party violates unique
   round-3 vote, grade-2 consistency, and the grade-gap bound `≤ 1`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.Gradecast

/-! ### 1. Thresholds and Quorum Intersection -/

/-- Round-2 echo threshold and round-3 grade-2 output threshold `n - t`. -/
def gradeTwoThreshold (n t : ℕ) : ℕ :=
  n - t

/-- Round-3 grade-1 output threshold `t + 1`. -/
def gradeOneThreshold (t : ℕ) : ℕ :=
  t + 1

theorem pos_gradeTwoThreshold {n t : ℕ} (h3t : 3 * t < n) : 0 < gradeTwoThreshold n t := by
  simp only [gradeTwoThreshold]
  omega

theorem lt_two_mul_gradeTwoThreshold {n t : ℕ} (h3t : 3 * t < n) :
    n < 2 * gradeTwoThreshold n t := by
  simp only [gradeTwoThreshold]
  omega

theorem gradeOneThreshold_le_sub_two_mul {n t : ℕ} (h3t : 3 * t < n) :
    gradeOneThreshold t ≤ gradeTwoThreshold n t - t := by
  simp only [gradeOneThreshold, gradeTwoThreshold]
  omega

theorem exists_honest_of_card_gt {n : ℕ} {S F : Finset (Fin n)} (hgt : F.card < S.card) :
    ∃ s ∈ S, s ∉ F := by
  by_contra hall
  push Not at hall
  have hsub : S ⊆ F := fun s hs => hall s hs
  have hle : S.card ≤ F.card := Finset.card_le_card hsub
  omega

theorem exists_honest_in_inter_of_two_ge {n t : ℕ} (h3t : 3 * t < n)
    {S₁ S₂ F : Finset (Fin n)} (hF : F.card ≤ t)
    (h₁ : gradeTwoThreshold n t ≤ S₁.card) (h₂ : gradeTwoThreshold n t ≤ S₂.card) :
    ∃ s ∈ S₁ ∩ S₂, s ∉ F := by
  have hunion : (S₁ ∪ S₂).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ S₂)
  have hinter : (S₁ ∩ S₂).card + (S₁ ∪ S₂).card = S₁.card + S₂.card :=
    Finset.card_inter_add_card_union S₁ S₂
  have hgt : F.card < (S₁ ∩ S₂).card := by
    simp only [gradeTwoThreshold] at h₁ h₂
    omega
  exact exists_honest_of_card_gt hgt

/-! ### 2. Multiplicity Counting and Computable Majority Extraction -/

/-- Number of senders `j : Fin n` from which `msgs j = some v`. -/
def countSome {n : ℕ} {Val : Type*} [DecidableEq Val]
    (msgs : Fin n → Option Val) (v : Val) : ℕ :=
  (Finset.univ.filter fun j => msgs j = some v).card

theorem le_countSome_of_subset {n : ℕ} {Val : Type*} [DecidableEq Val]
    {msgs : Fin n → Option Val} {S : Finset (Fin n)} {v : Val}
    (hS : ∀ j ∈ S, msgs j = some v) :
    S.card ≤ countSome msgs v := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hS j hj

theorem sum_countSome_le_of_ne {n : ℕ} {Val : Type*} [DecidableEq Val]
    (msgs : Fin n → Option Val) {v₁ v₂ : Val} (hne : v₁ ≠ v₂) :
    countSome msgs v₁ + countSome msgs v₂ ≤ n := by
  let S₁ := Finset.univ.filter fun j : Fin n => msgs j = some v₁
  let S₂ := Finset.univ.filter fun j : Fin n => msgs j = some v₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (Option.some.inj (hj₁.symm.trans hj₂))
  calc
    countSome msgs v₁ + countSome msgs v₂ = (S₁ ∪ S₂).card := by
      dsimp only [countSome, S₁, S₂]
      rw [Finset.card_union_of_disjoint hdisj]
    _ ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ S₂)

/-- Computable scan returning the value `v` appearing at least `thr` times in `msgs`, if one
exists. Whenever at most one value can meet `thr`, the return value is unique and independent of
scan order. -/
def findMajority {n : ℕ} {Val : Type*} [DecidableEq Val]
    (thr : ℕ) (msgs : Fin n → Option Val) : Option Val :=
  (List.finRange n).findSome? fun j =>
    match msgs j with
    | some v => if thr ≤ countSome msgs v then some v else none
    | none => none

private theorem findMajority_eq_some_imp {n : ℕ} {Val : Type*} [DecidableEq Val]
    {thr : ℕ} {msgs : Fin n → Option Val} {v : Val}
    (h : findMajority thr msgs = some v) :
    thr ≤ countSome msgs v := by
  simp only [findMajority, List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, j, l₂, _, hj, _⟩ := h
  cases hmj : msgs j with
  | none => simp [hmj] at hj
  | some u =>
      simp only [hmj] at hj
      split_ifs at hj with hle
      simp only [Option.some.injEq] at hj
      subst hj
      exact hle

theorem findMajority_eq_some_iff_of_subsingleton {n : ℕ} {Val : Type*} [DecidableEq Val]
    {thr : ℕ} (hthr : 0 < thr) {msgs : Fin n → Option Val}
    (huniq : ∀ v₁ v₂, thr ≤ countSome msgs v₁ → thr ≤ countSome msgs v₂ → v₁ = v₂)
    (v : Val) :
    findMajority thr msgs = some v ↔ thr ≤ countSome msgs v := by
  constructor
  · exact findMajority_eq_some_imp
  · intro hv
    have hpos : 0 < countSome msgs v := lt_of_lt_of_le hthr hv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hne : findMajority thr msgs ≠ none := by
      intro hnone
      simp only [findMajority, List.findSome?_eq_none_iff] at hnone
      have hfj := hnone j (List.mem_finRange j)
      simp [hj, hv] at hfj
    cases hres : findMajority thr msgs with
    | none => exact absurd hres hne
    | some u =>
        have hu : thr ≤ countSome msgs u := findMajority_eq_some_imp hres
        rw [huniq u v hu hv]

theorem findMajority_eq_none_iff {n : ℕ} {Val : Type*} [DecidableEq Val]
    {thr : ℕ} (hthr : 0 < thr) (msgs : Fin n → Option Val) :
    findMajority thr msgs = none ↔ ∀ v, countSome msgs v < thr := by
  constructor
  · intro hnone v
    by_contra hle
    push Not at hle
    have hpos : 0 < countSome msgs v := lt_of_lt_of_le hthr hle
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [findMajority, List.findSome?_eq_none_iff] at hnone
    have hfj := hnone j (List.mem_finRange j)
    simp [hj, hle] at hfj
  · intro hall
    simp only [findMajority, List.findSome?_eq_none_iff]
    intro j _
    cases hmj : msgs j with
    | none => simp
    | some v =>
        have hlt := hall v
        simp only [ite_eq_right_iff]
        exact fun hle => absurd hle (not_le.mpr hlt)

/-! ### 3. Synchronous Three-Round Model and Transition Semantics -/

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
  deriving DecidableEq, Repr

/-- Round-1 value delivered to party `i` from `dealer`. -/
def round1Inbox {n : ℕ} {Val : Type*} (F : Finset (Fin n)) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i : Fin n) : Option Val :=
  if dealer ∈ F then sched.byzR1 i else sched.dealerInput

/-- Round-2 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` echo their
round-1 inbox `round1Inbox F dealer sched s`. -/
def round2Inbox {n : ℕ} {Val : Type*} (F : Finset (Fin n)) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i s : Fin n) : Option Val :=
  if s ∈ F then sched.byzR2 s i else round1Inbox F dealer sched s

/-- Round-3 vote computed by an honest party `s`: `some v*` if `s` received at least `n - t`
round-2 echoes for `v*`, and `none` otherwise. -/
def round3HonestVote {n : ℕ} {Val : Type*} [DecidableEq Val]
    (F : Finset (Fin n)) (dealer : Fin n) (t : ℕ)
    (sched : GradecastSchedule n Val) (s : Fin n) : Option Val :=
  findMajority (gradeTwoThreshold n t) (round2Inbox F dealer sched s)

/-- Round-3 inbox of receiver `i` indexed by sender `s`. Honest senders `s ∉ F` send
`round3HonestVote F dealer t sched s`. -/
def round3Inbox {n : ℕ} {Val : Type*} [DecidableEq Val]
    (F : Finset (Fin n)) (dealer : Fin n) (t : ℕ)
    (sched : GradecastSchedule n Val) (i s : Fin n) : Option Val :=
  if s ∈ F then sched.byzR3 s i else round3HonestVote F dealer t sched s

/-- Local Gradecast decision function applied by party `i` to its round-3 inbox `msgs`:
- `(v*, 2)` if `n - t ≤ countSome msgs v*`
- `(v*, 1)` if no value reaches `n - t`, and `t + 1 ≤ countSome msgs v*`
- `(default, 0)` otherwise. -/
def decideOutput {n : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (t : ℕ) (msgs : Fin n → Option Val) : GradecastOutput Val :=
  match findMajority (gradeTwoThreshold n t) msgs with
  | some v => ⟨v, 2⟩
  | none =>
      match findMajority (gradeOneThreshold t) msgs with
      | some v => ⟨v, 1⟩
      | none => ⟨default, 0⟩

/-- Final Gradecast output `(val, grade)` of party `i` under schedule `sched`. -/
def gradecastOutput {n : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (F : Finset (Fin n)) (dealer : Fin n) (t : ℕ)
    (sched : GradecastSchedule n Val) (i : Fin n) : GradecastOutput Val :=
  decideOutput t (round3Inbox F dealer t sched i)

/-! ### 4. Core Feldman–Micali Gradecast Theorems -/

private theorem round2_unique_value {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i₁ i₂ : Fin n} {v₁ v₂ : Val}
    (h₁ : gradeTwoThreshold n t ≤ countSome (round2Inbox F dealer sched i₁) v₁)
    (h₂ : gradeTwoThreshold n t ≤ countSome (round2Inbox F dealer sched i₂) v₂) :
    v₁ = v₂ := by
  let S₁ := Finset.univ.filter fun s : Fin n => round2Inbox F dealer sched i₁ s = some v₁
  let S₂ := Finset.univ.filter fun s : Fin n => round2Inbox F dealer sched i₂ s = some v₂
  obtain ⟨s, hsInter, hsHonest⟩ :=
    exists_honest_in_inter_of_two_ge h3t hF (S₁ := S₁) (S₂ := S₂) h₁ h₂
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hsInter
  simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
  simp only [round2Inbox, hsHonest, ↓reduceIte] at hs₁ hs₂
  exact Option.some.inj (hs₁.symm.trans hs₂)

/-- **Unique Round-3 Vote:** when `3 * t < n` and `F.card ≤ t`, no two parties can both accumulate
`n - t` round-2 echoes for distinct values; in particular, no two honest parties send distinct
round-3 votes `v₁ ≠ v₂`. -/
theorem unique_round3_vote {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i₁ i₂ : Fin n} {v₁ v₂ : Val}
    (h₁ : round3HonestVote F dealer t sched i₁ = some v₁)
    (h₂ : round3HonestVote F dealer t sched i₂ = some v₂) :
    v₁ = v₂ :=
  round2_unique_value h3t hF dealer sched
    (findMajority_eq_some_imp h₁) (findMajority_eq_some_imp h₂)

private theorem round3Inbox_gradeOne_unique {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i : Fin n) {v₁ v₂ : Val}
    (h₁ : gradeOneThreshold t ≤ countSome (round3Inbox F dealer t sched i) v₁)
    (h₂ : gradeOneThreshold t ≤ countSome (round3Inbox F dealer t sched i) v₂) :
    v₁ = v₂ := by
  let S₁ := Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched i s = some v₁
  let S₂ := Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched i s = some v₂
  have hgt₁ : F.card < S₁.card := by
    dsimp only [S₁]
    simp only [gradeOneThreshold, countSome] at h₁
    omega
  have hgt₂ : F.card < S₂.card := by
    dsimp only [S₂]
    simp only [gradeOneThreshold, countSome] at h₂
    omega
  obtain ⟨s₁, hs₁Mem, hs₁Honest⟩ := exists_honest_of_card_gt hgt₁
  obtain ⟨s₂, hs₂Mem, hs₂Honest⟩ := exists_honest_of_card_gt hgt₂
  simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁Mem hs₂Mem
  simp only [round3Inbox, hs₁Honest, hs₂Honest, ↓reduceIte] at hs₁Mem hs₂Mem
  exact unique_round3_vote h3t hF dealer sched hs₁Mem hs₂Mem

private theorem round3Inbox_gradeTwo_unique {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) (msgs : Fin n → Option Val) {v₁ v₂ : Val}
    (h₁ : gradeTwoThreshold n t ≤ countSome msgs v₁)
    (h₂ : gradeTwoThreshold n t ≤ countSome msgs v₂) :
    v₁ = v₂ := by
  by_contra hne
  have hsum := sum_countSome_le_of_ne msgs hne
  have hlt := lt_two_mul_gradeTwoThreshold h3t
  omega

/-- **Validity:** if `3 * t < n`, `F.card ≤ t`, and an honest dealer `dealer ∉ F` sends `some v`,
then every honest party `i ∉ F` outputs `⟨v, 2⟩`. -/
theorem validity {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) {dealer : Fin n}
    (hd : dealer ∉ F) (sched : GradecastSchedule n Val) {v : Val}
    (hinit : sched.dealerInput = some v) (i : Fin n) :
    gradecastOutput F dealer t sched i = ⟨v, 2⟩ := by
  let H : Finset (Fin n) := Finset.univ \ F
  have hHcard : gradeTwoThreshold n t ≤ H.card := by
    dsimp only [H, gradeTwoThreshold]
    rw [Finset.card_sdiff]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
    omega
  have hr3Vote : ∀ s, s ∉ F → round3HonestVote F dealer t sched s = some v := by
    intro s _
    have hcount : gradeTwoThreshold n t ≤ countSome (round2Inbox F dealer sched s) v := by
      refine le_trans hHcard (le_countSome_of_subset fun u hu => ?_)
      have huh := (Finset.mem_sdiff.mp hu).right
      simp [round2Inbox, round1Inbox, huh, hd, hinit]
    exact (findMajority_eq_some_iff_of_subsingleton (pos_gradeTwoThreshold h3t)
      (fun u₁ u₂ hu₁ hu₂ => round3Inbox_gradeTwo_unique h3t _ hu₁ hu₂) v).mpr hcount
  have hr3Count : gradeTwoThreshold n t ≤ countSome (round3Inbox F dealer t sched i) v := by
    refine le_trans hHcard (le_countSome_of_subset fun s hs => ?_)
    have hsh := (Finset.mem_sdiff.mp hs).right
    simp only [round3Inbox, hsh, ↓reduceIte]
    exact hr3Vote s hsh
  have hmaj : findMajority (gradeTwoThreshold n t) (round3Inbox F dealer t sched i) = some v :=
    (findMajority_eq_some_iff_of_subsingleton (pos_gradeTwoThreshold h3t)
      (fun u₁ u₂ hu₁ hu₂ => round3Inbox_gradeTwo_unique h3t _ hu₁ hu₂) v).mpr hr3Count
  simp [gradecastOutput, decideOutput, hmaj]

private theorem gradeOne_le_of_gradeTwo {n t : ℕ} {Val : Type*} [DecidableEq Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i : Fin n} {v : Val}
    (h₂ : gradeTwoThreshold n t ≤ countSome (round3Inbox F dealer t sched i) v)
    (j : Fin n) :
    gradeOneThreshold t ≤ countSome (round3Inbox F dealer t sched j) v := by
  let S : Finset (Fin n) :=
    (Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched i s = some v) \ F
  have hScard : gradeOneThreshold t ≤ S.card := by
    have hfilterCard : gradeTwoThreshold n t ≤
        (Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched i s = some v).card :=
      h₂
    have hsdiff : (Finset.univ.filter fun s : Fin n =>
        round3Inbox F dealer t sched i s = some v).card - F.card ≤ S.card := by
      dsimp only [S]
      have := Finset.card_sdiff_add_card_inter
        (Finset.univ.filter fun s : Fin n => round3Inbox F dealer t sched i s = some v) F
      have hinter : ((Finset.univ.filter fun s : Fin n =>
          round3Inbox F dealer t sched i s = some v) ∩ F).card ≤ F.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    exact le_trans (gradeOneThreshold_le_sub_two_mul h3t) (by omega)
  refine le_trans hScard (le_countSome_of_subset fun s hs => ?_)
  obtain ⟨hsFlt, hsHonest⟩ := Finset.mem_sdiff.mp hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsFlt
  simp only [round3Inbox, hsHonest, ↓reduceIte] at hsFlt ⊢
  exact hsFlt

/-- **Consistency (Knowledge of Agreement):** when `3 * t < n` and `F.card ≤ t`, if any party `i`
outputs `⟨v, 2⟩`, then every party `j` outputs `(val, grade)` with `val = v` and
`1 ≤ grade.val`. -/
theorem consistency {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i : Fin n} {v : Val}
    (hi : gradecastOutput F dealer t sched i = ⟨v, 2⟩) (j : Fin n) :
    (gradecastOutput F dealer t sched j).val = v ∧
      1 ≤ (gradecastOutput F dealer t sched j).grade.val := by
  have hi₂ : findMajority (gradeTwoThreshold n t) (round3Inbox F dealer t sched i) = some v := by
    dsimp only [gradecastOutput, decideOutput] at hi
    cases hm₂ : findMajority (gradeTwoThreshold n t) (round3Inbox F dealer t sched i) with
    | some u =>
        simp only [hm₂] at hi
        injection hi with hval _
        exact hval ▸ rfl
    | none =>
        simp only [hm₂] at hi
        cases hm₁ : findMajority (gradeOneThreshold t) (round3Inbox F dealer t sched i) <;>
          simp [hm₁] at hi
  have hj₁ : gradeOneThreshold t ≤ countSome (round3Inbox F dealer t sched j) v :=
    gradeOne_le_of_gradeTwo h3t hF dealer sched (findMajority_eq_some_imp hi₂) j
  have hmaj₁ : findMajority (gradeOneThreshold t) (round3Inbox F dealer t sched j) = some v :=
    (findMajority_eq_some_iff_of_subsingleton (Nat.succ_pos t)
      (fun u₁ u₂ hu₁ hu₂ => round3Inbox_gradeOne_unique h3t hF dealer sched j hu₁ hu₂) v).mpr hj₁
  dsimp only [gradecastOutput, decideOutput]
  cases hmaj₂ : findMajority (gradeTwoThreshold n t) (round3Inbox F dealer t sched j) with
  | some w =>
      have hw₁ : gradeOneThreshold t ≤ countSome (round3Inbox F dealer t sched j) w := by
        have hlt := gradeOneThreshold_le_sub_two_mul h3t
        exact le_trans (by omega) (findMajority_eq_some_imp hmaj₂)
      have hvw : w = v := round3Inbox_gradeOne_unique h3t hF dealer sched j hw₁ hj₁
      simp [hvw]
  | none =>
      simp [hmaj₁]

/-- **Grade Gap ≤ 1:** when `3 * t < n` and `F.card ≤ t`, the grades output by any two parties
`i, j` differ by at most `1`. -/
theorem grade_gap_le_one {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) (i j : Fin n) :
    (((gradecastOutput F dealer t sched i).grade.val : ℤ) -
      (gradecastOutput F dealer t sched j).grade.val).natAbs ≤ 1 := by
  have h2to1 : ∀ a b : Fin n,
      (gradecastOutput F dealer t sched a).grade = 2 →
      1 ≤ (gradecastOutput F dealer t sched b).grade.val := by
    intro a b ha
    have heq : gradecastOutput F dealer t sched a =
        ⟨(gradecastOutput F dealer t sched a).val, 2⟩ := by
      cases ho : gradecastOutput F dealer t sched a
      simp_all
    exact (consistency h3t hF dealer sched heq b).right
  rcases hgi : (gradecastOutput F dealer t sched i).grade with ⟨gi, hgi_lt⟩
  rcases hgj : (gradecastOutput F dealer t sched j).grade with ⟨gj, hgj_lt⟩
  have htwo_ij : gi = 2 → 1 ≤ gj := by
    intro h
    have hi2 : (gradecastOutput F dealer t sched i).grade = 2 := by
      rw [hgi]
      exact Fin.ext h
    have hj1 := h2to1 i j hi2
    rw [hgj] at hj1
    exact hj1
  have htwo_ji : gj = 2 → 1 ≤ gi := by
    intro h
    have hj2 : (gradecastOutput F dealer t sched j).grade = 2 := by
      rw [hgj]
      exact Fin.ext h
    have hi1 := h2to1 j i hj2
    rw [hgi] at hi1
    exact hi1
  dsimp only
  omega

/-- Two parties that both output grade `2` necessarily agree on the output value. -/
theorem agreement_of_grade_two {n t : ℕ} {Val : Type*} [DecidableEq Val] [Inhabited Val]
    (h3t : 3 * t < n) {F : Finset (Fin n)} (hF : F.card ≤ t) (dealer : Fin n)
    (sched : GradecastSchedule n Val) {i j : Fin n} {v₁ v₂ : Val}
    (hi : gradecastOutput F dealer t sched i = ⟨v₁, 2⟩)
    (hj : gradecastOutput F dealer t sched j = ⟨v₂, 2⟩) :
    v₁ = v₂ := by
  have hc := (consistency h3t hF dealer sched hi j).left
  rw [hj] at hc
  exact hc.symm

/-! ### 5. Tightness Counterexamples at `n = 3, t = 1` -/

/-- **Equivocation Counterexample at `n = 3, t = 1`:** when `3 * t = n`, a single Byzantine
party `2 ∈ {2}` can drive honest party `0` to output `⟨false, 2⟩` and honest party `1` to output
`⟨true, 2⟩`, violating both unique round-3 vote and grade-2 consistency. -/
theorem equivocation_three_one :
    ∃ sched : GradecastSchedule 3 Bool,
      round3HonestVote ({2} : Finset (Fin 3)) 2 1 sched 0 = some false ∧
        round3HonestVote ({2} : Finset (Fin 3)) 2 1 sched 1 = some true ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨true, 2⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else some true
  }, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Grade-Gap Counterexample at `n = 3, t = 1`:** when `3 * t = n`, Byzantine party `2 ∈ {2}` can
cause honest party `0` to output grade `2` while honest party `1` outputs grade `0`, breaking
consistency and `grade_gap_le_one`. -/
theorem grade_gap_two_three_one :
    ∃ sched : GradecastSchedule 3 Bool,
      gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 0 = ⟨false, 2⟩ ∧
        gradecastOutput ({2} : Finset (Fin 3)) 2 1 sched 1 = ⟨false, 0⟩ := by
  refine ⟨{
    dealerInput := some false
    byzR1 := fun i => if i = 0 then some false else some true
    byzR2 := fun _ i => if i = 0 then some false else some true
    byzR3 := fun _ i => if i = 0 then some false else none
  }, ?_, ?_⟩ <;> decide

end Cslib.Crypto.Protocols.MPC.Gradecast
