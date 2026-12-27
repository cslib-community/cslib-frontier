/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

public import CslibFrontier.Computability.Distributed.AtomicCommit.ThreePhaseCommit.Defs
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.CASCounter
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.RacingClaim
public import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Defs
public import CslibFrontier.Foundations.Semantics.LTS.PartialStep
public import CslibFrontierCheck.Benchmarks.Bakery
public import CslibFrontierCheck.Benchmarks.Progress
public import CslibFrontierCheck.Benchmarks.ThreePhaseCommit
public import CslibFrontierCheck.Witness

/-!
# Step-level `Cslib.LTS` conformance for `CslibFrontierCheck` benchmarks

Connects the pure `Init`/`Std` benchmark models in `CslibFrontierCheck.Benchmarks` to the
`Cslib.LTS` specifications in `CslibFrontier.Computability.Distributed` without pulling
`Mathlib`, `Cslib`, or `libLean` into the native `cslib-frontier-check` binary
(`CslibFrontierCheck.Main` does not import this module).

## Main definitions

* `CslibFrontierCheck.Benchmarks.Conformance.toFinset`: decode an `OrdSet Nat` into
  `Finset (Fin n)`.
* `CslibFrontierCheck.Benchmarks.Conformance.ThreePCWF`, `ThreePCUnmutated`,
  `toThreePCState`, `toThreePCAction?`, `ofThreePCAction`: projection and action maps for
  `ThreePhaseCommit`.
* `CslibFrontierCheck.Benchmarks.Conformance.BakeryWF`, `toBakeryState`,
  `toBakeryAction?`: projection and action map for `Bakery`.
* `CslibFrontierCheck.Benchmarks.Conformance.toRCState`, `toCASState`, `toStepLabel?`,
  `ofStepLabel`: projections and action maps for `RacingClaim` and `CASCounter`.

## Main results

* `CslibFrontierCheck.Benchmarks.Conformance.canReach_of_validTrace`: lift a validated
  `ExecSpec` trace along a step-simulation into `Cslib.LTS.CanReach`.
* `CslibFrontierCheck.Benchmarks.Conformance.mTr_of_foldlM`: lift a successful
  `List.foldlM` replay of an exported action list into a `Cslib.LTS.MTr` execution.
* `CslibFrontierCheck.Benchmarks.Conformance.threePC_step_sound`, `threePC_step_complete`:
  step-level soundness (and completeness when uncapped with backup enabled) of unmutated
  `ThreePhaseCommit.step?` against `threePCLts`.
* `CslibFrontierCheck.Benchmarks.Conformance.bakery_step_sound`: step-level soundness of
  unmutated `Bakery.step?` against `bakeryLTS`.
* `CslibFrontierCheck.Benchmarks.Conformance.rc_step_sound`, `rc_step_complete`: exact
  two-way step correspondence between `RacingClaim.step?` and `racingClaimSystem.lts`.
* `CslibFrontierCheck.Benchmarks.Conformance.cas_step_sound`: step-level soundness of
  bounded, CAS-enabled `CASCounter.step?` against `casCounterSystem.lts`.
* `CslibFrontierCheck.Benchmarks.Conformance.rc_livelock_replay`,
  `cas_lost_update_replay`: kernel-checked `decide +kernel` replays of exported
  counterexample witnesses.
-/

public section

namespace CslibFrontierCheck.Benchmarks.Conformance

open Cslib

/-! ### Generic `ExecSpec` and `foldlM` replay into `Cslib.LTS` -/

/-- Lift a validated `ExecSpec` trace along a step-simulation preserving `wf` into
`Cslib.LTS.CanReach`. -/
theorem canReach_of_validTrace {σ Act S L : Type} [BEq σ] [BEq Act] [LawfulBEq σ] [LawfulBEq Act]
    {E : ExecSpec σ Act} {lts : LTS S L} {wf : σ → Prop} {toS : σ → S}
    (hstep : ∀ {s a s'}, wf s → (a, s') ∈ E.actions s →
      wf s' ∧ ∃ l, lts.Tr (toS s) l (toS s'))
    {s₀ : σ} (hwf : wf s₀) {steps : List (Act × σ)} (hv : E.validTrace s₀ steps = true) :
    wf (ExecSpec.traceEnd s₀ steps) ∧
      lts.CanReach (toS s₀) (toS (ExecSpec.traceEnd s₀ steps)) := by
  induction steps generalizing s₀ with
  | nil => exact ⟨hwf, LTS.CanReach.refl lts (toS s₀)⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    simp only [ExecSpec.validTrace_cons, Bool.and_eq_true, Array.contains_iff_mem] at hv
    obtain ⟨hwf', l, htr⟩ := hstep hwf hv.1
    obtain ⟨hwfEnd, hreach⟩ := ih hwf' hv.2
    exact ⟨hwfEnd, LTS.CanReach.stepL htr hreach⟩

/-- Lift a successful `List.foldlM` action-list replay along a step-simulation into a
length-preserving `Cslib.LTS.MTr` execution. -/
theorem mTr_of_foldlM {σ Act S L : Type}
    {step? : σ → Act → Option σ} {lts : LTS S L} {wf : σ → Prop} {toS : σ → S}
    {toA? : Act → Option L}
    (hstep : ∀ {s a s'}, wf s → step? s a = some s' →
      wf s' ∧ ∃ l, toA? a = some l ∧ lts.Tr (toS s) l (toS s'))
    {s₀ s' : σ} (hwf : wf s₀) {acts : List Act} (hrun : acts.foldlM step? s₀ = some s') :
    wf s' ∧ ∃ μs, acts.mapM toA? = some μs ∧ lts.MTr (toS s₀) μs (toS s') := by
  induction acts generalizing s₀ with
  | nil =>
    cases hrun
    exact ⟨hwf, [], rfl, .refl⟩
  | cons a rest ih =>
    change (step? s₀ a).bind (rest.foldlM step?) = some s' at hrun
    obtain ⟨mid, hmid, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨hwfMid, l, hl, htr⟩ := hstep hwf hmid
    obtain ⟨hwfEnd, μs, hμs, hmtr⟩ := ih hwfMid hrest
    refine ⟨hwfEnd, l :: μs, ?_, .stepL htr hmtr⟩
    simp [List.mapM_cons, hl, hμs]

/-! ### Shared `Array` and `OrdSet Nat` decoding helpers -/

/-- Decode an `OrdSet Nat` into `Finset (Fin n)` by retaining indices `< n`. -/
@[expose] def toFinset (n : Nat) (s : OrdSet Nat) : Finset (Fin n) :=
  Finset.univ.filter fun p => s.contains p.val

private theorem mem_toFinset (n : Nat) (s : OrdSet Nat) (p : Fin n) :
    p ∈ toFinset n s ↔ p.val ∈ s.elems := by
  simp [toFinset]

private theorem toFinset_empty (n : Nat) : toFinset n .empty = ∅ := by
  ext p; simp [mem_toFinset, OrdSet.empty]

private theorem toFinset_range (n : Nat) : toFinset n (OrdSet.range n) = Finset.univ := by
  ext p; simp [mem_toFinset, p.isLt]

private theorem toFinset_insert (n : Nat) (s : OrdSet Nat) (p : Fin n) :
    toFinset n (s.insert p.val) = insert p (toFinset n s) := by
  ext q; simp [mem_toFinset, Fin.ext_iff]

private theorem toFinset_erase (n : Nat) (s : OrdSet Nat) (p : Fin n) :
    toFinset n (s.erase p.val) = (toFinset n s).erase p := by
  ext q; simp [mem_toFinset, Fin.ext_iff, and_comm]

private theorem getD_setIfInBounds_fin {α β : Type} (f : α → β) (arr : Array α) (d : α)
    {n : Nat} (hsz : arr.size = n) (p : Fin n) (v : α) :
    (fun q : Fin n => f ((arr.setIfInBounds p.val v).getD q.val d)) =
      Function.update (fun q : Fin n => f (arr.getD q.val d)) p (f v) := by
  funext q
  have hp : p.val < arr.size := hsz ▸ p.isLt
  have hq : q.val < arr.size := hsz ▸ q.isLt
  simp only [Array.getD_eq_getD_getElem?, Array.setIfInBounds, hp, ↓reduceDIte]
  by_cases hqp : q = p
  · subst hqp; simp [hp]
  · have hne : p.val ≠ q.val := fun h => hqp (Fin.ext h.symm)
    simp [hqp, hne, hq]

/-! ### `ThreePhaseCommit` conformance -/

section ThreePC

open Cslib.Distributed.AtomicCommit

/-- Map executable `ThreePhaseCommit.Vote` to `AtomicCommit.Vote`. -/
@[expose] def toVote : ThreePhaseCommit.Vote → Vote
  | .yes => .yes
  | .no => .no

/-- Map executable `ThreePhaseCommit.LocalState` to `ThreePCLocalState`. -/
@[expose] def toThreePCLocal : ThreePhaseCommit.LocalState → ThreePCLocalState
  | .init => .init
  | .uncertain => .uncertain
  | .preCommitted => .preCommitted
  | .committed => .committed
  | .aborted => .aborted

private def ofThreePCLocal : ThreePCLocalState → ThreePhaseCommit.LocalState
  | .init => .init
  | .uncertain => .uncertain
  | .preCommitted => .preCommitted
  | .committed => .committed
  | .aborted => .aborted

/-- Map executable `ThreePhaseCommit.Phase` to `ThreePCPhase`. -/
@[expose] def toThreePCPhase : ThreePhaseCommit.Phase → ThreePCPhase
  | .collectingVotes => .collectingVotes
  | .preCommitting => .preCommitting
  | .committing => .committing
  | .aborting => .aborting

private def ofThreePCPhase : ThreePCPhase → ThreePhaseCommit.Phase
  | .collectingVotes => .collectingVotes
  | .preCommitting => .preCommitting
  | .committing => .committing
  | .aborting => .aborting

/-- Decode a `ThreePhaseCommit.Config` vote vector over `Fin n`. -/
@[expose] def toThreePCVotes (n : Nat) (cfg : ThreePhaseCommit.Config) (p : Fin n) : Vote :=
  toVote (cfg.votes.getD p.val .yes)

/-- Well-formedness of an executable `ThreePhaseCommit.State` for `n` sites. -/
@[expose] def ThreePCWF (n : Nat) (s : ThreePhaseCommit.State) : Prop :=
  s.coord < n ∧ s.localState.size = n ∧ ∀ p ∈ s.alive.elems, p < n

/-- Project an executable `ThreePhaseCommit.State` to `ThreePCState (Fin n)`. -/
@[expose] def toThreePCState (n : Nat) (hn : 0 < n) (s : ThreePhaseCommit.State) :
    ThreePCState (Fin n) where
  coord := if h : s.coord < n then ⟨s.coord, h⟩ else ⟨0, hn⟩
  phase := toThreePCPhase s.phase
  alive := toFinset n s.alive
  localState := fun p => toThreePCLocal (s.getLocal p.val)

/-- Decode an executable `ThreePhaseCommit.Action` into `ThreePCAction (Fin n)`. -/
@[expose] def toThreePCAction? (n : Nat) :
    ThreePhaseCommit.Action → Option (ThreePCAction (Fin n))
  | .castVote p => if h : p < n then some (.castVote ⟨p, h⟩) else none
  | .startPreCommit => some .startPreCommit
  | .primaryAbort => some .primaryAbort
  | .stepPreCommit p => if h : p < n then some (.stepPreCommit ⟨p, h⟩) else none
  | .finishPreCommit => some .finishPreCommit
  | .stepCommit p => if h : p < n then some (.stepCommit ⟨p, h⟩) else none
  | .stepAbort p => if h : p < n then some (.stepAbort ⟨p, h⟩) else none
  | .crash p => if h : p < n then some (.crash ⟨p, h⟩) else none
  | .electBackup b => if h : b < n then some (.electBackup ⟨b, h⟩) else none

/-- Encode a `ThreePCAction (Fin n)` into an executable `ThreePhaseCommit.Action`. -/
@[expose] def ofThreePCAction {n : Nat} : ThreePCAction (Fin n) → ThreePhaseCommit.Action
  | .castVote p => .castVote p.val
  | .startPreCommit => .startPreCommit
  | .primaryAbort => .primaryAbort
  | .stepPreCommit p => .stepPreCommit p.val
  | .finishPreCommit => .finishPreCommit
  | .stepCommit p => .stepCommit p.val
  | .stepAbort p => .stepAbort p.val
  | .crash p => .crash p.val
  | .electBackup b => .electBackup b.val

/-- Whether `cfg` leaves all `3PC` safety/recovery rules unmutated (allowing optional
`maxCrashes` and `allowBackup` restrictions that only disable transitions). -/
@[expose] def ThreePCUnmutated (cfg : ThreePhaseCommit.Config) : Prop :=
  cfg.requireAllYes = true ∧ cfg.requireAllCommittable = true ∧
    cfg.backupRespectsPreCommit = true ∧ cfg.backupRePreCommits = true

private theorem toThreePCLocal_eq_iff {a : ThreePhaseCommit.LocalState} {b : ThreePCLocalState} :
    toThreePCLocal a = b ↔ a = ofThreePCLocal b := by
  cases a <;> cases b <;> simp [toThreePCLocal, ofThreePCLocal]

private theorem toThreePCPhase_eq_iff {a : ThreePhaseCommit.Phase} {b : ThreePCPhase} :
    toThreePCPhase a = b ↔ a = ofThreePCPhase b := by
  cases a <;> cases b <;> simp [toThreePCPhase, ofThreePCPhase]

private theorem toThreePCLocal_isCommittable (a : ThreePhaseCommit.LocalState) :
    (toThreePCLocal a).isCommittable = a.isCommittable := by
  cases a <;> rfl

private theorem allAlive_iff {n : Nat} {s : ThreePhaseCommit.State} :
    ThreePhaseCommit.allAlive n s = true ↔ toFinset n s.alive = Finset.univ := by
  simp only [ThreePhaseCommit.allAlive, Array.all_eq_true', Array.mem_range,
    OrdSet.contains_nat_iff, Finset.eq_univ_iff_forall, mem_toFinset]
  exact ⟨fun h p => h p.val p.isLt, fun h x hx => h ⟨x, hx⟩⟩

private theorem alive_any_local_iff {n : Nat} {s : ThreePhaseCommit.State}
    (hal : ∀ p ∈ s.alive.elems, p < n) (st : ThreePCLocalState) :
    s.alive.any (fun p => s.getLocal p == ofThreePCLocal st) = true ↔
      ∃ p ∈ toFinset n s.alive, toThreePCLocal (s.getLocal p.val) = st := by
  simp only [OrdSet.any_eq_true_iff, beq_iff_eq, mem_toFinset, toThreePCLocal_eq_iff]
  exact ⟨fun ⟨x, hx, heq⟩ => ⟨⟨x, hal x hx⟩, hx, heq⟩, fun ⟨p, hp, heq⟩ => ⟨p.val, hp, heq⟩⟩

private theorem alive_all_iff {n : Nat} {s : ThreePhaseCommit.State}
    (hal : ∀ p ∈ s.alive.elems, p < n) (P : Nat → Bool) :
    s.alive.all P = true ↔ ∀ p ∈ toFinset n s.alive, P p.val = true := by
  simp only [OrdSet.all_eq_true_iff, mem_toFinset]
  exact ⟨fun h p hp => h p.val hp, fun h x hx => h ⟨x, hal x hx⟩ hx⟩

private theorem local_any_aborted_iff {n : Nat} {s : ThreePhaseCommit.State}
    (hsz : s.localState.size = n) :
    s.localState.any (fun st => st == .aborted) = true ↔
      ∃ q : Fin n, toThreePCLocal (s.getLocal q.val) = .aborted := by
  simp only [Array.any_eq_true, beq_iff_eq, ThreePhaseCommit.State.getLocal,
    Array.getD_eq_getD_getElem?, toThreePCLocal_eq_iff, ofThreePCLocal]
  constructor
  · rintro ⟨i, hi, heq⟩
    exact ⟨⟨i, hsz ▸ hi⟩, by simp [hi, heq]⟩
  · rintro ⟨q, hq⟩
    have hql : q.val < s.localState.size := hsz ▸ q.isLt
    exact ⟨q.val, hql, by simpa [hql] using hq⟩

private theorem toThreePCPhase_backup {n : Nat} {cfg : ThreePhaseCommit.Config}
    {s : ThreePhaseCommit.State} (hunm : ThreePCUnmutated cfg)
    (hal : ∀ p ∈ s.alive.elems, p < n) :
    toThreePCPhase (ThreePhaseCommit.backupPhase cfg s) =
      backupPhase (toFinset n s.alive) (fun p => toThreePCLocal (s.getLocal p.val)) := by
  have h1 := alive_any_local_iff hal .aborted
  have h2 := alive_any_local_iff hal .committed
  have h3 := alive_any_local_iff hal .preCommitted
  dsimp only [ofThreePCLocal] at h1 h2 h3
  dsimp only [ThreePhaseCommit.backupPhase, backupPhase]
  simp only [hunm.2.2.1, hunm.2.2.2, Bool.true_and, ↓reduceIte]
  split_ifs with c1 d1 d1' c2 d2 d2' c3 d3 d3' <;>
    first | rfl | exact absurd (h1.mp c1) ‹_› | exact absurd (h1.mpr ‹_›) c1
          | exact absurd (h2.mp ‹_›) ‹_› | exact absurd (h2.mpr ‹_›) ‹_›
          | exact absurd (h3.mp ‹_›) ‹_› | exact absurd (h3.mpr ‹_›) ‹_›

private theorem toThreePCState_upd {n : Nat} (hn : 0 < n) {s : ThreePhaseCommit.State}
    (hsz : s.localState.size = n) (ph : ThreePhaseCommit.Phase) (p : Fin n)
    (v : ThreePhaseCommit.LocalState) :
    toThreePCState n hn { s with phase := ph, localState := s.localState.setIfInBounds p.val v } =
      { coord := (toThreePCState n hn s).coord
        phase := toThreePCPhase ph
        alive := (toThreePCState n hn s).alive
        localState :=
          Function.update (toThreePCState n hn s).localState p (toThreePCLocal v) } := by
  dsimp only [toThreePCState, ThreePhaseCommit.State.getLocal]
  rw [getD_setIfInBounds_fin toThreePCLocal s.localState .init hsz p v]

/-- `ThreePhaseCommit.initState` is well-formed and projects to `threePCStart`. -/
theorem threePC_init {n : Nat} {cfg : ThreePhaseCommit.Config}
    (hnum : cfg.numSites = n) (hc : cfg.coord0 < n) :
    ThreePCWF n (ThreePhaseCommit.initState cfg) ∧
      toThreePCState n (Nat.lt_of_le_of_lt (Nat.zero_le _) hc) (ThreePhaseCommit.initState cfg) =
        threePCStart (Fin n) ⟨cfg.coord0, hc⟩ := by
  refine ⟨⟨hc, by simp [ThreePhaseCommit.initState, hnum],
    fun p hp => by simpa [ThreePhaseCommit.initState, hnum] using hp⟩, ?_⟩
  simp only [toThreePCState, ThreePhaseCommit.initState, threePCStart, hc, ↓reduceDIte,
    toThreePCPhase, hnum, toFinset_range, ThreePhaseCommit.State.getLocal,
    Array.getD_eq_getD_getElem?]
  congr 1; funext p; simp [p.isLt, toThreePCLocal]

/-- Every transition of an unmutated `ThreePhaseCommit.step?` preserves `ThreePCWF` and
simulates a `threePCLts` transition. -/
theorem threePC_step_sound {n : Nat} (hn : 0 < n) {cfg : ThreePhaseCommit.Config}
    (hnum : cfg.numSites = n) (hunm : ThreePCUnmutated cfg)
    {s s' : ThreePhaseCommit.State} {a : ThreePhaseCommit.Action}
    (hwf : ThreePCWF n s) (hstep : ThreePhaseCommit.step? cfg s a = some s') :
    ThreePCWF n s' ∧ ∃ a', toThreePCAction? n a = some a' ∧
      (threePCLts (toThreePCVotes n cfg)).Tr
        (toThreePCState n hn s) a' (toThreePCState n hn s') := by
  rcases hwf with ⟨hc, hsz, hal⟩
  rcases hunm with ⟨hYes, hCom, hResp, hRePre⟩
  have hcoord : (toThreePCState n hn s).coord = ⟨s.coord, hc⟩ := by
    simp [toThreePCState, hc]
  have hmem (p : Fin n) : p ∈ (toThreePCState n hn s).alive ↔ p.val ∈ s.alive.elems :=
    mem_toFinset n s.alive p
  cases a with
  | castVote p =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    by_cases hg : (p < cfg.numSites && s.alive.contains p && s.phase == .collectingVotes &&
        s.getLocal p == .init) = true
    · rw [ite_eq_left hg] at hstep; cases hstep
      simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, OrdSet.contains_nat_iff,
        beq_iff_eq] at hg
      rcases hg with ⟨⟨⟨hp, hpa⟩, hph⟩, hloc⟩
      refine ⟨⟨hc, by simp [hsz], hal⟩, .castVote ⟨p, hp⟩, by simp [toThreePCAction?, hp], ?_⟩
      change threePCStep? _ _ _ = some _
      dsimp only [threePCStep?]
      rw [ite_eq_left ⟨(hmem ⟨p, hp⟩).mpr hpa, by simp [toThreePCState, hph, toThreePCPhase],
        by simp [toThreePCState, hloc, toThreePCLocal]⟩,
        toThreePCState_upd hn hsz s.phase ⟨p, hp⟩ _]
      cases hv : cfg.votes.getD p .yes <;>
        simp [toThreePCVotes, hv, toVote, toThreePCLocal, toThreePCState]
    · rw [ite_eq_right hg] at hstep; cases hstep
  | startPreCommit =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    rw [hYes, ite_eq_left rfl] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, OrdSet.contains_nat_iff, beq_iff_eq] at hg
    rcases hg with ⟨⟨hca, hph⟩, hall, hunc⟩
    have hunc' : ∀ q ∈ (toThreePCState n hn s).alive,
        (toThreePCState n hn s).localState q = .uncertain := fun q hq => by
      have h := beq_iff_eq.mp ((alive_all_iff hal _).mp hunc q hq)
      simp [toThreePCState, h, toThreePCLocal]
    refine ⟨⟨hc, by simp [hsz], hal⟩, .startPreCommit, rfl, ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hcoord ▸ (hmem ⟨s.coord, hc⟩).mpr hca,
      by simp [toThreePCState, hph, toThreePCPhase], allAlive_iff.mp hall, hunc'⟩,
      toThreePCState_upd hn hsz .preCommitting ⟨s.coord, hc⟩ .preCommitted, hcoord]
    rfl
  | primaryAbort =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      OrdSet.contains_nat_iff, beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨hca, hph⟩, hnc⟩, hr⟩
    have hr' : (toThreePCState n hn s).alive ≠ Finset.univ ∨
        ∃ q, (toThreePCState n hn s).localState q = .aborted :=
      hr.elim (fun h => Or.inl fun he => by simp [allAlive_iff.mpr he] at h)
        (fun h => Or.inr ((local_any_aborted_iff hsz).mp h))
    refine ⟨⟨hc, by simp [hsz], hal⟩, .primaryAbort, rfl, ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hcoord ▸ (hmem ⟨s.coord, hc⟩).mpr hca,
      by simp [toThreePCState, hph, toThreePCPhase],
      by rw [hcoord]; simp [toThreePCState, toThreePCLocal_isCommittable, hnc], hr'⟩,
      toThreePCState_upd hn hsz .aborting ⟨s.coord, hc⟩ .aborted, hcoord]
    rfl
  | stepPreCommit p =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, OrdSet.contains_nat_iff,
      beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨⟨hp, hca⟩, hpa⟩, hph⟩, hloc⟩
    refine ⟨⟨hc, by simp [hsz], hal⟩, .stepPreCommit ⟨p, hp⟩, by simp [toThreePCAction?, hp], ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hcoord ▸ (hmem ⟨s.coord, hc⟩).mpr hca, (hmem ⟨p, hp⟩).mpr hpa,
      by simp [toThreePCState, hph, toThreePCPhase],
      by simp [toThreePCState, hloc, toThreePCLocal]⟩,
      toThreePCState_upd hn hsz s.phase ⟨p, hp⟩ .preCommitted]
    rfl
  | finishPreCommit =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hCom, Bool.not_true, Bool.false_or, Bool.and_eq_true, OrdSet.contains_nat_iff,
      beq_iff_eq, bne_iff_ne] at hg
    rcases hg with ⟨⟨⟨hca, hph⟩, hna⟩, hbar⟩
    have hbar' : ∀ q ∈ (toThreePCState n hn s).alive,
        ((toThreePCState n hn s).localState q).isCommittable = true := fun q hq => by
      change (toThreePCLocal (s.getLocal q.val)).isCommittable = true
      rw [toThreePCLocal_isCommittable]
      exact (alive_all_iff hal _).mp hbar q hq
    refine ⟨⟨hc, by simp [hsz], hal⟩, .finishPreCommit, rfl, ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hcoord ▸ (hmem ⟨s.coord, hc⟩).mpr hca,
      by simp [toThreePCState, hph, toThreePCPhase],
      by rw [hcoord]; simp [toThreePCState, toThreePCLocal_eq_iff, ofThreePCLocal, hna], hbar'⟩,
      toThreePCState_upd hn hsz .committing ⟨s.coord, hc⟩ .committed, hcoord]
    rfl
  | stepCommit p =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, OrdSet.contains_nat_iff,
      beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨⟨hp, hca⟩, hpa⟩, hph⟩, hloc⟩
    refine ⟨⟨hc, by simp [hsz], hal⟩, .stepCommit ⟨p, hp⟩, by simp [toThreePCAction?, hp], ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hcoord ▸ (hmem ⟨s.coord, hc⟩).mpr hca, (hmem ⟨p, hp⟩).mpr hpa,
      by simp [toThreePCState, hph, toThreePCPhase],
      by simp [toThreePCState, hloc, toThreePCLocal]⟩,
      toThreePCState_upd hn hsz s.phase ⟨p, hp⟩ .committed]
    rfl
  | stepAbort p =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, hResp, Bool.not_true, Bool.and_eq_true, decide_eq_true_eq,
      OrdSet.contains_nat_iff, beq_iff_eq] at hg
    rcases hg with ⟨⟨⟨⟨hp, hca⟩, hpa⟩, hph⟩, hcan⟩
    have hcan' : (toThreePCState n hn s).localState ⟨p, hp⟩ = .init ∨
        (toThreePCState n hn s).localState ⟨p, hp⟩ = .uncertain := by
      change toThreePCLocal (s.getLocal p) = .init ∨ toThreePCLocal (s.getLocal p) = .uncertain
      cases hlp : s.getLocal p <;> simp [hlp, toThreePCLocal] at hcan ⊢
    refine ⟨⟨hc, by simp [hsz], hal⟩, .stepAbort ⟨p, hp⟩, by simp [toThreePCAction?, hp], ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hcoord ▸ (hmem ⟨s.coord, hc⟩).mpr hca, (hmem ⟨p, hp⟩).mpr hpa,
      by simp [toThreePCState, hph, toThreePCPhase], hcan'⟩,
      toThreePCState_upd hn hsz s.phase ⟨p, hp⟩ .aborted]
    rfl
  | crash p =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, OrdSet.contains_nat_iff] at hg
    rcases hg with ⟨⟨hp, hpa⟩, _⟩
    refine ⟨⟨hc, hsz, fun q hq => hal q ((OrdSet.mem_elems_erase_nat _ _ _).mp hq).1⟩,
      .crash ⟨p, hp⟩, by simp [toThreePCAction?, hp], ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ((hmem ⟨p, hp⟩).mpr hpa)]
    simp only [toThreePCState, toFinset_erase n s.alive ⟨p, hp⟩]
    rfl
  | electBackup b =>
    dsimp only [ThreePhaseCommit.step?] at hstep
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      OrdSet.contains_nat_iff] at hg
    rcases hg with ⟨⟨⟨_, hb⟩, hnc⟩, hba⟩
    have hnc' : (toThreePCState n hn s).coord ∉ (toThreePCState n hn s).alive := by
      rw [hcoord, hmem]
      exact fun h => by simp [(OrdSet.contains_nat_iff _ _).mpr h] at hnc
    refine ⟨⟨hb, hsz, hal⟩, .electBackup ⟨b, hb⟩, by simp [toThreePCAction?, hb], ?_⟩
    change threePCStep? _ _ _ = some _
    dsimp only [threePCStep?]
    rw [ite_eq_left ⟨hnc', (hmem ⟨b, hb⟩).mpr hba⟩]
    simp only [toThreePCState, hb, ↓reduceDIte,
      toThreePCPhase_backup ⟨hYes, hCom, hResp, hRePre⟩ hal]
    rfl

/-- Completeness of `ThreePhaseCommit.step?` when unmutated, uncapped, and with backup
election enabled: every `threePCLts` transition is realized by `ofThreePCAction`. -/
theorem threePC_step_complete {n : Nat} (hn : 0 < n) {cfg : ThreePhaseCommit.Config}
    (hnum : cfg.numSites = n) (hunm : ThreePCUnmutated cfg)
    (hcap : cfg.maxCrashes = none) (hbk : cfg.allowBackup = true)
    {s : ThreePhaseCommit.State} (hwf : ThreePCWF n s)
    {a : ThreePCAction (Fin n)} {t : ThreePCState (Fin n)}
    (htr : (threePCLts (toThreePCVotes n cfg)).Tr (toThreePCState n hn s) a t) :
    ∃ s', ThreePhaseCommit.step? cfg s (ofThreePCAction a) = some s' ∧
      toThreePCState n hn s' = t := by
  have hsome : ∃ s', ThreePhaseCommit.step? cfg s (ofThreePCAction a) = some s' := by
    rcases hwf with ⟨hc, hsz, hal⟩
    rcases hunm with ⟨hYes, hCom, hResp, _⟩
    change threePCStep? _ _ _ = some t at htr
    cases a with
    | castVote p =>
      dsimp only [threePCStep?] at htr
      by_cases hg : p ∈ (toThreePCState n hn s).alive ∧
          (toThreePCState n hn s).phase = .collectingVotes ∧
          (toThreePCState n hn s).localState p = .init
      · simp only [toThreePCState, mem_toFinset, toThreePCPhase_eq_iff, toThreePCLocal_eq_iff,
          ofThreePCPhase, ofThreePCLocal] at hg
        simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, p.isLt, hg]
      · rw [ite_eq_right hg] at htr; cases htr
    | startPreCommit =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset, toThreePCPhase_eq_iff,
        toThreePCLocal_eq_iff, ofThreePCPhase, ofThreePCLocal] at hg
      have hunc : s.alive.all (fun q => s.getLocal q == .uncertain) = true :=
        (alive_all_iff hal _).mpr fun q hq =>
          beq_iff_eq.mpr (hg.2.2.2 q ((mem_toFinset _ _ _).mp hq))
      simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, hYes, hg.1, hg.2.1,
        allAlive_iff.mpr hg.2.2.1, hunc]
    | primaryAbort =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset, toThreePCPhase_eq_iff,
        ofThreePCPhase, toThreePCLocal_isCommittable] at hg
      have hnc : (s.getLocal s.coord).isCommittable = false := Bool.eq_false_iff.mpr hg.2.2.1
      have hr : (!ThreePhaseCommit.allAlive n s ||
          s.localState.any (fun st => st == .aborted)) = true :=
        hg.2.2.2.elim
          (fun hne => by simp [Bool.eq_false_iff.mpr (fun h => hne (allAlive_iff.mp h))])
          (fun hab => by simp [(local_any_aborted_iff hsz).mpr hab])
      simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, hg.1, hg.2.1, hnc, hr]
    | stepPreCommit p =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset, toThreePCPhase_eq_iff,
        toThreePCLocal_eq_iff, ofThreePCPhase, ofThreePCLocal] at hg
      simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, p.isLt, hg]
    | finishPreCommit =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset, toThreePCPhase_eq_iff,
        toThreePCLocal_eq_iff, ofThreePCPhase, ofThreePCLocal, ne_eq,
        toThreePCLocal_isCommittable] at hg
      have hbar : s.alive.all (fun q => (s.getLocal q).isCommittable) = true :=
        (alive_all_iff hal _).mpr fun q hq => hg.2.2.2 q ((mem_toFinset _ _ _).mp hq)
      simp [ThreePhaseCommit.step?, ofThreePCAction, hCom, hg.1, hg.2.1, hg.2.2.1, hbar]
    | stepCommit p =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset, toThreePCPhase_eq_iff,
        toThreePCLocal_eq_iff, ofThreePCPhase, ofThreePCLocal] at hg
      simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, p.isLt, hg]
    | stepAbort p =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset, toThreePCPhase_eq_iff,
        toThreePCLocal_eq_iff, ofThreePCPhase, ofThreePCLocal] at hg
      rcases hg.2.2.2 with h | h <;>
        simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, p.isLt,
          hg.1, hg.2.1, hg.2.2.1, h]
    | crash p =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, mem_toFinset] at hg
      simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, hcap, p.isLt, hg]
    | electBackup b =>
      dsimp only [threePCStep?] at htr; split_ifs at htr with hg
      simp only [toThreePCState, hc, ↓reduceDIte, mem_toFinset] at hg
      have hnc : s.alive.contains s.coord = false :=
        Bool.eq_false_iff.mpr fun h => hg.1 ((OrdSet.contains_nat_iff _ _).mp h)
      simp [ThreePhaseCommit.step?, ofThreePCAction, hnum, hbk, b.isLt, hnc, hg.2]
  obtain ⟨s', hs'⟩ := hsome
  obtain ⟨_, a', ha', htr'⟩ := threePC_step_sound hn hnum hunm hwf hs'
  have haEq : a' = a := by
    cases a <;> simp [ofThreePCAction, toThreePCAction?] at ha' <;> exact ha'.symm
  subst haEq
  exact ⟨s', hs', Option.some.inj (htr'.symm.trans htr)⟩

end ThreePC

/-! ### `Bakery` conformance -/

section Bakery

open Cslib.Distributed.MutualExclusion

/-- Map executable `Bakery.Phase` to `BakeryPhase (Fin n)`. -/
@[expose] def toBakeryPhase (n : Nat) (hn : 0 < n) : Bakery.Phase → BakeryPhase (Fin n)
  | .remainder => .remainder
  | .writeChoosingTrue => .writeChoosingTrue
  | .readMax sc acc => .readMax (toFinset n sc) acc
  | .writeNumber t => .writeNumber t
  | .writeChoosingFalse => .writeChoosingFalse
  | .waitL2 ch tg => .waitL2 (toFinset n ch) (if h : tg < n then ⟨tg, h⟩ else ⟨0, hn⟩)
  | .waitL3 ch tg => .waitL3 (toFinset n ch) (if h : tg < n then ⟨tg, h⟩ else ⟨0, hn⟩)
  | .cs => .cs
  | .writeNumberZero => .writeNumberZero
  | .failed => .failed

/-- Well-formedness of an executable `Bakery.Phase` for `n` processes. -/
@[expose] def BakeryPhaseWF (n : Nat) : Bakery.Phase → Prop
  | .waitL2 _ tg | .waitL3 _ tg => tg < n
  | _ => True

/-- Well-formedness of an executable `Bakery.State` for `n` processes. -/
@[expose] def BakeryWF (n : Nat) (s : Bakery.State) : Prop :=
  s.phase.size = n ∧ s.choosing.size = n ∧ s.number.size = n ∧
    ∀ p : Fin n, BakeryPhaseWF n (s.getPhase p.val)

/-- Project an executable `Bakery.State` to `BakeryState (Fin n)`. -/
@[expose] def toBakeryState (n : Nat) (hn : 0 < n) (s : Bakery.State) : BakeryState (Fin n) where
  phase p := toBakeryPhase n hn (s.getPhase p.val)
  choosing p := s.getChoosing p.val
  number p := s.getNumber p.val

/-- Decode an executable `Bakery.Action` into `BakeryAction (Fin n)`. -/
@[expose] def toBakeryAction? (n : Nat) : Bakery.Action → Option (BakeryAction (Fin n))
  | .enterDoorway p => if h : p < n then some (.enterDoorway ⟨p, h⟩) else none
  | .finishChoosingTrue p => if h : p < n then some (.finishChoosingTrue ⟨p, h⟩) else none
  | .readTicket p j v =>
    if hp : p < n then if hj : j < n then some (.readTicket ⟨p, hp⟩ ⟨j, hj⟩ v) else none
    else none
  | .beginWriteNumber p => if h : p < n then some (.beginWriteNumber ⟨p, h⟩) else none
  | .finishWriteNumber p => if h : p < n then some (.finishWriteNumber ⟨p, h⟩) else none
  | .finishChoosingFalse p => if h : p < n then some (.finishChoosingFalse ⟨p, h⟩) else none
  | .pollChoosing p v => if h : p < n then some (.pollChoosing ⟨p, h⟩ v) else none
  | .pollNumber p v => if h : p < n then some (.pollNumber ⟨p, h⟩ v) else none
  | .exitCS p => if h : p < n then some (.exitCS ⟨p, h⟩) else none
  | .finishResetNumber p => if h : p < n then some (.finishResetNumber ⟨p, h⟩) else none
  | .fail p => if h : p < n then some (.fail ⟨p, h⟩) else none
  | .recover p => if h : p < n then some (.recover ⟨p, h⟩) else none
  | .stutter => some .stutter

private theorem safeReadChoosing_sound {n : Nat} (hn : 0 < n) {s : Bakery.State}
    (j : Fin n) {val : Bool} (h : s.safeReadChoosing j.val val = true) :
    (toBakeryState n hn s).SafeReadChoosing j val := by
  simp only [Bakery.State.safeReadChoosing, Bakery.State.isWritingChoosing, Bool.or_eq_true,
    beq_iff_eq] at h
  simp only [BakeryState.SafeReadChoosing, BakeryState.isWritingChoosing, toBakeryState]
  rcases h with hw | rfl
  · left; cases hph : s.getPhase j.val <;> simp [hph, toBakeryPhase] at hw ⊢
  · exact Or.inr rfl

private theorem safeReadNumber_sound {n : Nat} (hn : 0 < n) {s : Bakery.State}
    (j : Fin n) {val : Nat} (h : s.safeReadNumber j.val val = true) :
    (toBakeryState n hn s).SafeReadNumber j val := by
  simp only [Bakery.State.safeReadNumber, Bakery.State.isWritingNumber, Bool.or_eq_true,
    beq_iff_eq] at h
  simp only [BakeryState.SafeReadNumber, BakeryState.isWritingNumber, toBakeryState]
  rcases h with hw | rfl
  · left; cases hph : s.getPhase j.val <;> simp [hph, toBakeryPhase] at hw ⊢
  · exact Or.inr rfl

private theorem bakeryPhaseWF_set {n : Nat} {s : Bakery.State} (hsz : s.phase.size = n)
    (hph : ∀ q : Fin n, BakeryPhaseWF n (s.getPhase q.val))
    (p : Fin n) {v : Bakery.Phase} (hv : BakeryPhaseWF n v) (q : Fin n) :
    BakeryPhaseWF n ((s.phase.setIfInBounds p.val v).getD q.val .remainder) := by
  have h := congrFun (getD_setIfInBounds_fin id s.phase .remainder hsz p v) q
  dsimp only [id_eq] at h
  rw [h]
  by_cases hqp : q = p
  · subst hqp; simpa using hv
  · simpa [hqp, Bakery.State.getPhase] using hph q

private theorem toBakery_setPhase {n : Nat} (hn : 0 < n) {s : Bakery.State}
    (hsp : s.phase.size = n) (p : Fin n) (v : Bakery.Phase) (el : Nat) :
    toBakeryState n hn { s with phase := s.phase.setIfInBounds p.val v, entriesLeft := el } =
      { toBakeryState n hn s with
        phase := Function.update (toBakeryState n hn s).phase p (toBakeryPhase n hn v) } := by
  dsimp only [toBakeryState, Bakery.State.getPhase, Bakery.State.getChoosing,
    Bakery.State.getNumber]
  rw [getD_setIfInBounds_fin (toBakeryPhase n hn) s.phase .remainder hsp p v]

private theorem nextUnchecked_some {n : Nat} {ch : OrdSet Nat} {t : Nat}
    (h : Bakery.nextUnchecked n ch = some t) :
    ∃ ht : t < n, ∃ hrem : (Finset.univ \ toFinset n ch).Nonempty,
      (Finset.univ \ toFinset n ch).min' hrem = ⟨t, ht⟩ := by
  simp only [Bakery.nextUnchecked, Array.find?_eq_some_iff_getElem, Array.size_range,
    Array.getElem_range, Bool.not_eq_true', Bool.not_eq_false'] at h
  rcases h with ⟨hnot, i, hi, rfl, hmin⟩
  have hmem : (⟨i, hi⟩ : Fin n) ∈ Finset.univ \ toFinset n ch := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_toFinset, true_and]
    exact fun hm => by simp [(OrdSet.contains_nat_iff _ _).mpr hm] at hnot
  refine ⟨hi, ⟨⟨i, hi⟩, hmem⟩, le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ ?_)⟩
  intro y hy
  simp only [Finset.mem_sdiff, Finset.mem_univ, mem_toFinset, true_and] at hy
  by_contra hlt
  exact hy ((OrdSet.contains_nat_iff _ _).mp (hmin y.val (Nat.lt_of_not_ge hlt)))

private theorem nextUnchecked_none {n : Nat} {ch : OrdSet Nat}
    (h : Bakery.nextUnchecked n ch = none) :
    ¬ (Finset.univ \ toFinset n ch).Nonempty := by
  simp only [Bakery.nextUnchecked, Array.find?_eq_none, Array.mem_range, Bool.not_eq_true',
    Bool.not_eq_false] at h
  rintro ⟨y, hy⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, mem_toFinset, true_and] at hy
  exact hy ((OrdSet.contains_nat_iff _ _).mp (h y.val y.isLt))

/-- `Bakery.initState` is well-formed and projects to `BakeryState.init (Fin n)`. -/
theorem bakery_init {n : Nat} (hn : 0 < n) {cfg : Bakery.Config} (hnum : cfg.numProcs = n) :
    BakeryWF n (Bakery.initState cfg) ∧
      toBakeryState n hn (Bakery.initState cfg) = BakeryState.init (Fin n) := by
  refine ⟨⟨by simp [Bakery.initState, hnum], by simp [Bakery.initState, hnum],
    by simp [Bakery.initState, hnum], fun p => by
      simp [Bakery.initState, Bakery.State.getPhase, hnum, p.isLt, BakeryPhaseWF]⟩, ?_⟩
  ext p <;> simp [toBakeryState, Bakery.initState, BakeryState.init, Bakery.State.getPhase,
    Bakery.State.getChoosing, Bakery.State.getNumber, hnum, toBakeryPhase]

/-- Every transition of an unmutated `Bakery.step?` (`checkChoosing = true`,
`tieBreakByPid = true`) preserves `BakeryWF` and simulates `bakeryLTS (Fin n)`. -/
theorem bakery_step_sound {n : Nat} (hn : 0 < n) {cfg : Bakery.Config}
    (hnum : cfg.numProcs = n) (hch : cfg.checkChoosing = true) (htie : cfg.tieBreakByPid = true)
    {s s' : Bakery.State} {a : Bakery.Action}
    (hwf : BakeryWF n s) (hstep : Bakery.step? cfg s a = some s') :
    BakeryWF n s' ∧ ∃ a', toBakeryAction? n a = some a' ∧
      (bakeryLTS (Fin n)).Tr (toBakeryState n hn s) a' (toBakeryState n hn s') := by
  rcases hwf with ⟨hsp, hsc, hsn, hpwf⟩
  have hup (p : Fin n) (v : Bakery.Phase) :=
    getD_setIfInBounds_fin (toBakeryPhase n hn) s.phase .remainder hsp p v
  have huc (p : Fin n) (v : Bool) :
      (fun q : Fin n => (s.choosing.setIfInBounds p.val v).getD q.val false) =
        Function.update (fun q : Fin n => s.choosing.getD q.val false) p v :=
    getD_setIfInBounds_fin id s.choosing false hsc p v
  have hun (p : Fin n) (v : Nat) :
      (fun q : Fin n => (s.number.setIfInBounds p.val v).getD q.val 0) =
        Function.update (fun q : Fin n => s.number.getD q.val 0) p v :=
    getD_setIfInBounds_fin id s.number 0 hsn p v
  have hphAt {p : Nat} (hp : p < n) {v : Bakery.Phase} (h : s.getPhase p = v) :
      (toBakeryState n hn s).phase ⟨p, hp⟩ = toBakeryPhase n hn v := by
    change toBakeryPhase n hn (s.getPhase p) = _; rw [h]
  cases a with
  | enterDoorway p =>
    dsimp only [Bakery.step?] at hstep
    by_cases hg : (p < cfg.numProcs && s.getPhase p == .remainder &&
        Bakery.canEnter cfg s) = true
    · rw [ite_eq_left hg] at hstep; cases hstep
      simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
      rcases hg with ⟨⟨hp, hph⟩, _⟩
      refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
        .enterDoorway ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
      change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
      rw [ite_eq_left (show (toBakeryState n hn s).phase ⟨p, hp⟩ = .remainder from hphAt hp hph),
        toBakery_setPhase hn hsp ⟨p, hp⟩ .writeChoosingTrue]; rfl
    · rw [ite_eq_right hg] at hstep; cases hstep
  | finishChoosingTrue p =>
    dsimp only [Bakery.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hp, hph⟩
    refine ⟨⟨by simp [hsp], by simp [hsc], hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .finishChoosingTrue ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [ite_eq_left
      (show (toBakeryState n hn s).phase ⟨p, hp⟩ = .writeChoosingTrue from hphAt hp hph)]
    dsimp only [toBakeryState, Bakery.State.getPhase, Bakery.State.getChoosing,
      Bakery.State.getNumber]
    rw [hup ⟨p, hp⟩, huc ⟨p, hp⟩]; simp [toBakeryPhase, toFinset_empty]
  | readTicket p j val =>
    dsimp only [Bakery.step?] at hstep
    split_ifs at hstep with hpj
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq] at hpj
    rcases hpj with ⟨hp, hj⟩
    cases hph : s.getPhase p <;> simp only [hph] at hstep <;> try cases hstep
    rename_i sc acc
    split_ifs at hstep with hg; cases hstep
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
    have hnj : (⟨j, hj⟩ : Fin n) ∉ toFinset n sc := fun hm => by
      have := (OrdSet.contains_nat_iff _ _).mpr ((mem_toFinset _ _ _).mp hm)
      simp [this] at hg
    refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .readTicket ⟨p, hp⟩ ⟨j, hj⟩ val, by simp [toBakeryAction?, hp, hj], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [hphAt hp hph]; dsimp only [toBakeryPhase]
    rw [ite_eq_left ⟨hnj, safeReadNumber_sound hn ⟨j, hj⟩ hg.2⟩,
      toBakery_setPhase hn hsp ⟨p, hp⟩ (.readMax (sc.insert j) (max acc val)) s.entriesLeft]
    simp [toBakeryPhase, toFinset_insert n sc ⟨j, hj⟩]
  | beginWriteNumber p =>
    dsimp only [Bakery.step?] at hstep
    split_ifs at hstep with hp; rw [hnum] at hp
    cases hph : s.getPhase p <;> simp only [hph] at hstep <;> try cases hstep
    rename_i sc acc
    split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true] at hg
    have hall : toFinset n sc = Finset.univ := by
      ext q
      have := (Array.all_eq_true'.mp hg.1) q.val (Array.mem_range.mpr q.isLt)
      simp [mem_toFinset, (OrdSet.contains_nat_iff _ _).mp this]
    refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .beginWriteNumber ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [hphAt hp hph]; dsimp only [toBakeryPhase]
    rw [ite_eq_left hall,
      toBakery_setPhase hn hsp ⟨p, hp⟩ (.writeNumber (acc + 1)) s.entriesLeft]; rfl
  | finishWriteNumber p =>
    dsimp only [Bakery.step?] at hstep
    split_ifs at hstep with hp; rw [hnum] at hp
    cases hph : s.getPhase p <;> simp only [hph] at hstep <;> cases hstep
    refine ⟨⟨by simp [hsp], hsc, by simp [hsn], bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .finishWriteNumber ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [show (toBakeryState n hn s).phase ⟨p, hp⟩ = .writeNumber _ from hphAt hp hph]
    dsimp only [toBakeryState, Bakery.State.getPhase, Bakery.State.getChoosing,
      Bakery.State.getNumber]
    rw [hup ⟨p, hp⟩, hun ⟨p, hp⟩]; rfl
  | finishChoosingFalse p =>
    dsimp only [Bakery.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hp, hph⟩
    have hmin : (Finset.univ : Finset (Fin n)).min' ⟨⟨p, hp⟩, Finset.mem_univ _⟩ = ⟨0, hn⟩ :=
      le_antisymm (Finset.min'_le _ _ (Finset.mem_univ _))
        (Finset.le_min' _ _ _ fun y _ => Nat.zero_le y.val)
    refine ⟨⟨by simp [hsp], by simp [hsc], hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ hn⟩,
      .finishChoosingFalse ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [ite_eq_left
      (show (toBakeryState n hn s).phase ⟨p, hp⟩ = .writeChoosingFalse from hphAt hp hph), hmin]
    dsimp only [toBakeryState, Bakery.State.getPhase, Bakery.State.getChoosing,
      Bakery.State.getNumber]
    rw [hup ⟨p, hp⟩, huc ⟨p, hp⟩]; simp [toBakeryPhase, toFinset_empty, hn]
  | pollChoosing p val =>
    dsimp only [Bakery.step?] at hstep
    by_cases hp : p < cfg.numProcs
    · rw [ite_eq_left hp] at hstep; rw [hnum] at hp
      cases hph : s.getPhase p <;> simp only [hph] at hstep <;> try cases hstep
      rename_i ch tg
      have htg : tg < n := by simpa [hph, BakeryPhaseWF] using hpwf ⟨p, hp⟩
      split_ifs at hstep with hsr hspin <;> cases hstep
      · simp only [hch, Bool.true_and] at hspin; subst hspin
        refine ⟨⟨hsp, hsc, hsn, hpwf⟩, .pollChoosing ⟨p, hp⟩ true,
          by simp [toBakeryAction?, hp], ?_⟩
        change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
        rw [hphAt hp hph]; simp only [toBakeryPhase, htg, ↓reduceDIte]
        rw [ite_eq_left (safeReadChoosing_sound hn ⟨tg, htg⟩ hsr), ite_eq_left trivial]
      · simp only [hch, Bool.true_and, Bool.not_eq_true] at hspin; subst hspin
        refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ htg⟩,
          .pollChoosing ⟨p, hp⟩ false, by simp [toBakeryAction?, hp], ?_⟩
        change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
        rw [hphAt hp hph]; simp only [toBakeryPhase, htg, ↓reduceDIte]
        rw [ite_eq_left (safeReadChoosing_sound hn ⟨tg, htg⟩ hsr),
          ite_eq_right Bool.false_ne_true,
          toBakery_setPhase hn hsp ⟨p, hp⟩ (.waitL3 ch tg) s.entriesLeft]
        simp [toBakeryPhase, htg]
    · rw [ite_eq_right hp] at hstep; cases hstep
  | pollNumber p val =>
    dsimp only [Bakery.step?] at hstep
    split_ifs at hstep with hp; rw [hnum] at hp
    cases hph : s.getPhase p <;> simp only [hph] at hstep <;> try cases hstep
    rename_i ch tg
    have htg : tg < n := by simpa [hph, BakeryPhaseWF] using hpwf ⟨p, hp⟩
    have hprio : (val != 0 && Bakery.hasPriority true val tg (s.getNumber p) p) = true ↔
        val ≠ 0 ∧ toLex (val, (⟨tg, htg⟩ : Fin n)) < (toBakeryState n hn s).ticket ⟨p, hp⟩ := by
      simp [Bakery.hasPriority, BakeryState.ticket, toBakeryState, Prod.Lex.lt_iff, Fin.lt_def]
    rw [htie] at hstep
    split_ifs at hstep with hsr hspin
    · cases hstep
      refine ⟨⟨hsp, hsc, hsn, hpwf⟩, .pollNumber ⟨p, hp⟩ val,
        by simp [toBakeryAction?, hp], ?_⟩
      change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
      rw [hphAt hp hph]; simp only [toBakeryPhase, htg, ↓reduceDIte]
      rw [ite_eq_left (safeReadNumber_sound hn ⟨tg, htg⟩ hsr), ite_eq_left (hprio.mp hspin)]
    · have hnspin := fun h => hspin (hprio.mpr h)
      have hins := toFinset_insert n ch ⟨tg, htg⟩
      rw [hnum] at hstep
      cases hnxt : Bakery.nextUnchecked n (ch.insert tg) with
      | some nt =>
        simp only [hnxt] at hstep; cases hstep
        obtain ⟨hnt, hrem, hmin⟩ := nextUnchecked_some hnxt
        refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ hnt⟩,
          .pollNumber ⟨p, hp⟩ val, by simp [toBakeryAction?, hp], ?_⟩
        change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
        rw [hphAt hp hph]; simp only [toBakeryPhase, htg, ↓reduceDIte]
        rw [ite_eq_left (safeReadNumber_sound hn ⟨tg, htg⟩ hsr), ite_eq_right hnspin]
        simp only [← hins, dite_eq_left hrem, hmin]
        rw [toBakery_setPhase hn hsp ⟨p, hp⟩ (.waitL2 (ch.insert tg) nt) s.entriesLeft]
        simp [toBakeryPhase, hnt]
      | none =>
        simp only [hnxt] at hstep; cases hstep
        have hrem := nextUnchecked_none hnxt
        refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
          .pollNumber ⟨p, hp⟩ val, by simp [toBakeryAction?, hp], ?_⟩
        change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
        rw [hphAt hp hph]; simp only [toBakeryPhase, htg, ↓reduceDIte]
        rw [ite_eq_left (safeReadNumber_sound hn ⟨tg, htg⟩ hsr), ite_eq_right hnspin]
        simp only [← hins, dite_eq_right hrem]
        rw [toBakery_setPhase hn hsp ⟨p, hp⟩ .cs s.entriesLeft]; rfl
  | exitCS p =>
    dsimp only [Bakery.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hp, hph⟩
    refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .exitCS ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [ite_eq_left (show (toBakeryState n hn s).phase ⟨p, hp⟩ = .cs from hphAt hp hph),
      toBakery_setPhase hn hsp ⟨p, hp⟩ .writeNumberZero s.entriesLeft]; rfl
  | finishResetNumber p =>
    dsimp only [Bakery.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hp, hph⟩
    refine ⟨⟨by simp [hsp], hsc, by simp [hsn], bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .finishResetNumber ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [ite_eq_left
      (show (toBakeryState n hn s).phase ⟨p, hp⟩ = .writeNumberZero from hphAt hp hph)]
    dsimp only [toBakeryState, Bakery.State.getPhase, Bakery.State.getChoosing,
      Bakery.State.getNumber]
    rw [hup ⟨p, hp⟩, hun ⟨p, hp⟩]; rfl
  | fail p =>
    dsimp only [Bakery.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨hp, _⟩, _⟩
    refine ⟨⟨by simp [hsp], hsc, hsn, bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .fail ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [toBakery_setPhase hn hsp ⟨p, hp⟩ .failed s.entriesLeft]; rfl
  | recover p =>
    dsimp only [Bakery.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hp, hph⟩
    refine ⟨⟨by simp [hsp], by simp [hsc], by simp [hsn],
      bakeryPhaseWF_set hsp hpwf ⟨p, hp⟩ trivial⟩,
      .recover ⟨p, hp⟩, by simp [toBakeryAction?, hp], ?_⟩
    change bakeryStep? _ _ = some _; dsimp only [bakeryStep?]
    rw [ite_eq_left (show (toBakeryState n hn s).phase ⟨p, hp⟩ = .failed from hphAt hp hph)]
    dsimp only [toBakeryState, Bakery.State.getPhase, Bakery.State.getChoosing,
      Bakery.State.getNumber]
    rw [hup ⟨p, hp⟩, huc ⟨p, hp⟩, hun ⟨p, hp⟩]; rfl
  | stutter =>
    cases hstep
    exact ⟨⟨hsp, hsc, hsn, hpwf⟩, .stutter, rfl, rfl⟩

end Bakery

/-! ### `RacingClaim` and `CASCounter` conformance -/

section Progress

open Cslib.Distributed.ConcurrentObjects

/-- Decode an executable `Progress.StepLabel` into `StepLabel (Fin n)`. -/
@[expose] def toStepLabel? (n : Nat) : Progress.StepLabel → Option (StepLabel (Fin n))
  | .invoke p => if h : p < n then some (.invoke ⟨p, h⟩) else none
  | .exec p done => if h : p < n then some (.exec ⟨p, h⟩ done) else none

/-- Encode a `StepLabel (Fin n)` into `Progress.StepLabel`. -/
@[expose] def ofStepLabel {n : Nat} : StepLabel (Fin n) → Progress.StepLabel
  | .invoke p => .invoke p.val
  | .exec p done => .exec p.val done

/-- Map executable `RacingClaim.ClaimPhase` to `ClaimPhase`. -/
@[expose] def toClaimPhase : Progress.RacingClaim.ClaimPhase → ClaimPhase
  | .idle => .idle
  | .writeClaim => .writeClaim
  | .verifyClaim => .verifyClaim

/-- Project an executable `RacingClaim.State` to `RacingClaimState (Fin n)`. -/
@[expose] def toRCState (n : Nat) (s : Progress.RacingClaim.State) :
    RacingClaimState (Fin n) where
  owner := s.owner.bind fun o => if h : o < n then some ⟨o, h⟩ else none
  threads p := toClaimPhase (s.getThread p.val)

private theorem toRCState_owner_eq {n : Nat} {s : Progress.RacingClaim.State} (p : Fin n) :
    (toRCState n s).owner = some p ↔ s.owner = some p.val := by
  cases ho : s.owner with
  | none => simp [toRCState, ho]
  | some o =>
    by_cases h : o < n
    · simp [toRCState, ho, h, Fin.ext_iff]
    · simp only [toRCState, ho, Option.bind_some, h, ↓reduceDIte, reduceCtorEq,
        Option.some.injEq, false_iff]
      intro heq; exact h (heq ▸ p.isLt)

private theorem toRC_setThread {n : Nat} {s : Progress.RacingClaim.State}
    (hsz : s.threads.size = n) (o : Option Nat) (p : Fin n)
    (v : Progress.RacingClaim.ClaimPhase) :
    toRCState n { owner := o, threads := s.threads.setIfInBounds p.val v } =
      { owner := o.bind fun x => if h : x < n then some ⟨x, h⟩ else none
        threads := Function.update (toRCState n s).threads p (toClaimPhase v) } := by
  dsimp only [toRCState, Progress.RacingClaim.State.getThread]
  rw [getD_setIfInBounds_fin toClaimPhase s.threads .idle hsz p v]

/-- `RacingClaim.initState` projects to `(racingClaimSystem (Fin n)).init`. -/
theorem rc_init {n : Nat} {cfg : Progress.RacingClaim.Config} (hnum : cfg.numProcs = n) :
    (Progress.RacingClaim.initState cfg).threads.size = n ∧
      toRCState n (Progress.RacingClaim.initState cfg) = (racingClaimSystem (Fin n)).init := by
  refine ⟨by simp [Progress.RacingClaim.initState, hnum], ?_⟩
  ext p
  · simp [toRCState, Progress.RacingClaim.initState, racingClaimSystem]
  · simp [toRCState, Progress.RacingClaim.initState, Progress.RacingClaim.State.getThread,
      racingClaimSystem, hnum, toClaimPhase]

/-- Every `RacingClaim.step?` transition simulates `(racingClaimSystem (Fin n)).lts`. -/
theorem rc_step_sound {n : Nat} {cfg : Progress.RacingClaim.Config} (hnum : cfg.numProcs = n)
    {s s' : Progress.RacingClaim.State} {lbl : Progress.StepLabel}
    (hsz : s.threads.size = n) (hstep : Progress.RacingClaim.step? cfg s lbl = some s') :
    s'.threads.size = n ∧ ∃ l, toStepLabel? n lbl = some l ∧
      (racingClaimSystem (Fin n)).lts.Tr (toRCState n s) l (toRCState n s') := by
  have hthAt {p : Nat} (hp : p < n) {v : Progress.RacingClaim.ClaimPhase}
      (h : s.getThread p = v) : (toRCState n s).threads ⟨p, hp⟩ = toClaimPhase v := by
    change toClaimPhase (s.getThread p) = _; rw [h]
  cases lbl with
  | invoke p =>
    dsimp only [Progress.RacingClaim.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hp, hth⟩
    refine ⟨by simp [hsz], .invoke ⟨p, hp⟩, by simp [toStepLabel?, hp],
      hthAt hp hth, toRC_setThread hsz s.owner ⟨p, hp⟩ .writeClaim⟩
  | exec p done =>
    dsimp only [Progress.RacingClaim.step?] at hstep
    by_cases hp : p < cfg.numProcs
    · rw [ite_eq_left hp] at hstep; rw [hnum] at hp
      cases hth : s.getThread p with
      | idle => simp [hth] at hstep
      | writeClaim =>
        cases done <;> simp only [hth, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, reduceCtorEq, Option.some.injEq] at hstep
        subst hstep
        refine ⟨by simp [hsz], .exec ⟨p, hp⟩ false, by simp [toStepLabel?, hp], ?_, ?_⟩
        · simp [racingClaimSystem, hthAt hp hth, toClaimPhase]
        · dsimp only [racingClaimSystem, racingClaimStep]
          rw [hthAt hp hth, toRC_setThread hsz (some p) ⟨p, hp⟩ .verifyClaim]
          simp [toClaimPhase, hp]
      | verifyClaim =>
        by_cases ho : s.owner = some p
        · cases done <;> simp only [hth, ho, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            reduceCtorEq, Option.some.injEq] at hstep
          subst hstep
          refine ⟨by simp [hsz], .exec ⟨p, hp⟩ true, by simp [toStepLabel?, hp], ?_, ?_⟩
          · simp [racingClaimSystem, hthAt hp hth, toClaimPhase]
          · dsimp only [racingClaimSystem, racingClaimStep]
            rw [hthAt hp hth]; dsimp only [toClaimPhase]
            rw [ite_eq_left ((toRCState_owner_eq ⟨p, hp⟩).mpr ho),
              ← ho, toRC_setThread hsz s.owner ⟨p, hp⟩ .idle]; rfl
        · have hob : (s.owner == some p) = false := beq_false_of_ne ho
          cases done <;> simp only [hth, hob, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, reduceCtorEq, Option.some.injEq] at hstep
          subst hstep
          refine ⟨by simp [hsz], .exec ⟨p, hp⟩ false, by simp [toStepLabel?, hp], ?_, ?_⟩
          · simp [racingClaimSystem, hthAt hp hth, toClaimPhase]
          · dsimp only [racingClaimSystem, racingClaimStep]
            rw [hthAt hp hth]; dsimp only [toClaimPhase]
            rw [ite_eq_right (fun h => ho ((toRCState_owner_eq ⟨p, hp⟩).mp h)),
              toRC_setThread hsz s.owner ⟨p, hp⟩ .writeClaim]; rfl
    · rw [ite_eq_right hp] at hstep; cases hstep

/-- Every `(racingClaimSystem (Fin n)).lts` transition is realized by `RacingClaim.step?`. -/
theorem rc_step_complete {n : Nat} {cfg : Progress.RacingClaim.Config} (hnum : cfg.numProcs = n)
    {s : Progress.RacingClaim.State} (hsz : s.threads.size = n)
    {l : StepLabel (Fin n)} {t : RacingClaimState (Fin n)}
    (htr : (racingClaimSystem (Fin n)).lts.Tr (toRCState n s) l t) :
    ∃ s', Progress.RacingClaim.step? cfg s (ofStepLabel l) = some s' ∧ toRCState n s' = t := by
  have hsome : ∃ s', Progress.RacingClaim.step? cfg s (ofStepLabel l) = some s' := by
    cases l with
    | invoke p =>
      cases hth : s.getThread p.val <;>
        simp [ProgressSystem.lts, racingClaimSystem, toRCState, hth, toClaimPhase] at htr
      simp [Progress.RacingClaim.step?, ofStepLabel, hnum, p.isLt, hth]
    | exec p done =>
      cases hth : s.getThread p.val with
      | idle => simp [ProgressSystem.lts, racingClaimSystem, toRCState, hth, toClaimPhase] at htr
      | writeClaim =>
        have hd : false = done := by
          have h2 := htr.2
          simp only [racingClaimSystem, racingClaimStep, toRCState, hth, toClaimPhase,
            Prod.mk.injEq] at h2
          exact h2.2
        simp [Progress.RacingClaim.step?, ofStepLabel, hnum, p.isLt, hth, ← hd]
      | verifyClaim =>
        have h2 := htr.2
        dsimp only [racingClaimSystem, racingClaimStep] at h2
        have htp : (toRCState n s).threads p = .verifyClaim := by
          simp [toRCState, hth, toClaimPhase]
        rw [htp] at h2
        by_cases ho : s.owner = some p.val
        · rw [ite_eq_left ((toRCState_owner_eq p).mpr ho)] at h2
          have hd : true = done := (Prod.mk.inj h2).2
          simp [Progress.RacingClaim.step?, ofStepLabel, hnum, p.isLt, hth, ho, ← hd]
        · rw [ite_eq_right (fun h => ho ((toRCState_owner_eq p).mp h))] at h2
          have hd : false = done := (Prod.mk.inj h2).2
          simp [Progress.RacingClaim.step?, ofStepLabel, hnum, p.isLt, hth, ho, ← hd]
  obtain ⟨s', hs'⟩ := hsome
  obtain ⟨_, l', hl', htr'⟩ := rc_step_sound hnum hsz hs'
  have hlEq : l' = l := by
    cases l <;> simp [ofStepLabel, toStepLabel?] at hl' <;> exact hl'.symm
  subst hlEq
  refine ⟨s', hs', ?_⟩
  cases l' with
  | invoke _ => exact htr'.2.trans htr.2.symm
  | exec _ _ => exact (Prod.mk.inj (htr'.2.symm.trans htr.2)).1

/-- Map executable `CASCounter.CASPhase` to `CASCounterPhase`. -/
@[expose] def toCASPhase : Progress.CASCounter.CASPhase → CASCounterPhase
  | .idle => .idle
  | .readCounter => .readCounter
  | .tryCAS e => .tryCAS e

/-- Project an executable `CASCounter.State` to `CASCounterState (Fin n)`. -/
@[expose] def toCASState (n : Nat) (s : Progress.CASCounter.State) :
    CASCounterState (Fin n) where
  counter := s.counter
  threads p := toCASPhase (s.getThread p.val)

private theorem toCAS_setThread {n : Nat} {s : Progress.CASCounter.State}
    (hsz : s.threads.size = n) (c comp : Nat) (p : Fin n)
    (v : Progress.CASCounter.CASPhase) :
    toCASState n { counter := c, threads := s.threads.setIfInBounds p.val v, completed := comp } =
      { counter := c
        threads := Function.update (toCASState n s).threads p (toCASPhase v) } := by
  dsimp only [toCASState, Progress.CASCounter.State.getThread]
  rw [getD_setIfInBounds_fin toCASPhase s.threads .idle hsz p v]

/-- `CASCounter.initState` projects to `(casCounterSystem (Fin n)).init`. -/
theorem cas_init {n : Nat} {cfg : Progress.CASCounter.Config} (hnum : cfg.numProcs = n) :
    (Progress.CASCounter.initState cfg).threads.size = n ∧
      toCASState n (Progress.CASCounter.initState cfg) = (casCounterSystem (Fin n)).init := by
  refine ⟨by simp [Progress.CASCounter.initState, hnum], ?_⟩
  ext p
  · rfl
  · simp [toCASState, Progress.CASCounter.initState, Progress.CASCounter.State.getThread,
      casCounterSystem, hnum, toCASPhase]

/-- Every bounded, CAS-enabled `CASCounter.step?` transition simulates
`(casCounterSystem (Fin n)).lts`. -/
theorem cas_step_sound {n : Nat} {cfg : Progress.CASCounter.Config}
    (hnum : cfg.numProcs = n) (hmod : cfg.modulus? = none) (hcas : cfg.useCAS = true)
    {s s' : Progress.CASCounter.State} {lbl : Progress.StepLabel}
    (hsz : s.threads.size = n) (hstep : Progress.CASCounter.step? cfg s lbl = some s') :
    s'.threads.size = n ∧ ∃ l, toStepLabel? n lbl = some l ∧
      (casCounterSystem (Fin n)).lts.Tr (toCASState n s) l (toCASState n s') := by
  have hthAt {p : Nat} (hp : p < n) {v : Progress.CASCounter.CASPhase}
      (h : s.getThread p = v) : (toCASState n s).threads ⟨p, hp⟩ = toCASPhase v := by
    change toCASPhase (s.getThread p) = _; rw [h]
  cases lbl with
  | invoke p =>
    dsimp only [Progress.CASCounter.step?] at hstep; split_ifs at hstep with hg; cases hstep
    simp only [hnum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨⟨hp, hth⟩, _⟩
    refine ⟨by simp [hsz], .invoke ⟨p, hp⟩, by simp [toStepLabel?, hp],
      hthAt hp hth, toCAS_setThread hsz s.counter s.completed ⟨p, hp⟩ .readCounter⟩
  | exec p done =>
    dsimp only [Progress.CASCounter.step?] at hstep
    by_cases hp : p < cfg.numProcs
    · rw [ite_eq_left hp] at hstep; rw [hnum] at hp
      cases hth : s.getThread p with
      | idle => simp [hth] at hstep
      | readCounter =>
        cases done <;> simp only [hth, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, reduceCtorEq, Option.some.injEq] at hstep
        subst hstep
        refine ⟨by simp [hsz], .exec ⟨p, hp⟩ false, by simp [toStepLabel?, hp], ?_, ?_⟩
        · simp [casCounterSystem, hthAt hp hth, toCASPhase]
        · dsimp only [casCounterSystem, casCounterStep]
          rw [hthAt hp hth, toCAS_setThread hsz s.counter s.completed ⟨p, hp⟩ (.tryCAS s.counter)]
          rfl
      | tryCAS e =>
        by_cases he : s.counter = e
        · cases done <;> simp only [hth, hcas, he, Bool.not_true, Bool.false_or,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
            Option.some.injEq] at hstep
          subst hstep
          refine ⟨by simp [hsz], .exec ⟨p, hp⟩ true, by simp [toStepLabel?, hp], ?_, ?_⟩
          · simp [casCounterSystem, hthAt hp hth, toCASPhase]
          · dsimp only [casCounterSystem, casCounterStep]
            rw [hthAt hp hth]; dsimp only [toCASPhase]
            rw [ite_eq_left (show (toCASState n s).counter = e from he),
              toCAS_setThread hsz _ _ ⟨p, hp⟩ .idle]
            simp [Progress.CASCounter.nextVal, hmod, toCASPhase]
        · have heb : (s.counter == e) = false := beq_false_of_ne he
          cases done <;> simp only [hth, hcas, heb, Bool.not_true, Bool.not_false, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hstep
          subst hstep
          refine ⟨by simp [hsz], .exec ⟨p, hp⟩ false, by simp [toStepLabel?, hp], ?_, ?_⟩
          · simp [casCounterSystem, hthAt hp hth, toCASPhase]
          · dsimp only [casCounterSystem, casCounterStep]
            rw [hthAt hp hth]; dsimp only [toCASPhase]
            rw [ite_eq_right (show (toCASState n s).counter ≠ e from he),
              toCAS_setThread hsz s.counter s.completed ⟨p, hp⟩ .readCounter]
            rfl
    · rw [ite_eq_right hp] at hstep; cases hstep

/-! ### Kernel-checked replays of exported counterexample witnesses -/

/-- Exact `(stem, loop)` lasso exported by `cslib-frontier-check --witness` for
`rc_bug_n2_livelock_wf` (`SomeCompletes`, 4-step stem, 4-step cycle). -/
@[expose] def rcLivelockWitness : List Progress.StepLabel × List Progress.StepLabel :=
  ([.invoke 0, .invoke 1, .exec 1 false, .exec 0 false],
   [.exec 1 false, .exec 1 false, .exec 0 false, .exec 0 false])

/-- Kernel-checked replay of `rcLivelockWitness` directly into
`(racingClaimSystem (Fin 2)).lts`: the stem reaches a state where both threads are in
`.verifyClaim`, and the 4-step loop returns to that exact state with zero completions. -/
theorem rc_livelock_replay :
    ∃ (entry : RacingClaimState (Fin 2)) (stemμ loopμ : List (StepLabel (Fin 2))),
      (racingClaimSystem (Fin 2)).lts.MTr (racingClaimSystem (Fin 2)).init stemμ entry ∧
      (racingClaimSystem (Fin 2)).lts.MTr entry loopμ entry ∧
      loopμ.length = 4 ∧ ∀ l ∈ loopμ, l.isCompleted = false := by
  let cfg : Progress.RacingClaim.Config := { numProcs := 2 }
  let entryE : Progress.RacingClaim.State :=
    { owner := some 0, threads := #[.verifyClaim, .verifyClaim] }
  have hstem : rcLivelockWitness.1.foldlM (Progress.RacingClaim.step? cfg)
      (Progress.RacingClaim.initState cfg) = some entryE := by decide +kernel
  have hloop : rcLivelockWitness.2.foldlM (Progress.RacingClaim.step? cfg)
      entryE = some entryE := by decide +kernel
  obtain ⟨hsz0, hinit⟩ := rc_init (cfg := cfg) rfl
  obtain ⟨hszE, stemμ, _, hstemM⟩ :=
    mTr_of_foldlM (fun hw hs => rc_step_sound rfl hw hs) hsz0 hstem
  obtain ⟨_, loopμ, hloopMap, hloopM⟩ :=
    mTr_of_foldlM (fun hw hs => rc_step_sound rfl hw hs) hszE hloop
  have hloopEq : loopμ = [.exec 1 false, .exec 1 false, .exec 0 false, .exec 0 false] := by
    have hcomp : rcLivelockWitness.2.mapM (toStepLabel? 2) =
        some [.exec 1 false, .exec 1 false, .exec 0 false, .exec 0 false] := by decide +kernel
    exact Option.some.inj (hloopMap.symm.trans hcomp)
  subst hloopEq
  exact ⟨toRCState 2 entryE, stemμ, _, hinit ▸ hstemM, hloopM, rfl, by decide +kernel⟩

/-- Exact 6-step action trace exported by `cslib-frontier-check --witness` for
`cas_bug_lost_update` (`CounterEqualsCompletions`). -/
@[expose] def casLostUpdateWitness : List Progress.StepLabel :=
  [.invoke 0, .exec 0 false, .invoke 1, .exec 1 false, .exec 0 true, .exec 1 true]

/-- Kernel-checked replay of `casLostUpdateWitness` via `Cslib.LTS.foldlM_eq_some_iff_mTr`:
without the `CAS` guard (`useCAS = false`), two completed increments leave `counter = 1`. -/
theorem cas_lost_update_replay :
    let cfg : Progress.CASCounter.Config := { numProcs := 2, maxOps := 3, useCAS := false }
    let bad : Progress.CASCounter.State :=
      { counter := 1, threads := #[.idle, .idle], completed := 2 }
    (⟨fun s a t => Progress.CASCounter.step? cfg s a = some t⟩ :
      LTS Progress.CASCounter.State Progress.StepLabel).MTr
        (Progress.CASCounter.initState cfg) casLostUpdateWitness bad ∧
      Progress.CASCounter.counterEqualsCompletions bad = false := by
  refine ⟨(LTS.foldlM_eq_some_iff_mTr _ _ _ _).mp (by decide +kernel), by decide +kernel⟩

end Progress

end CslibFrontierCheck.Benchmarks.Conformance

end
