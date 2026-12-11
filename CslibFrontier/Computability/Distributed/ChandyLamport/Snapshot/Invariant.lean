/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot.Defs

/-!
# Chandy–Lamport Projection, Non-Blocking Simulation, and Single-Marker Invariant

This module establishes the forgetful projection (`snapMTr_project`), non-blocking forward
simulation (`snapTr_appInternal_of_tr`, `snapMTr_appRecv_of_tr`), channel well-formedness
(`WellFormedSnapChan`), pre-snapshot initial condition (`IsPreSnapshot`), and inductive
single-marker FIFO cut invariant (`SnapInv`, `count_marker_le_one`,
`isSnapshotComplete_no_markers`) for the Chandy–Lamport augmented LTS `System.snapLts`
([ChandyLamport1985], §3.2, p. 70).

## Main definitions

* `Cslib.Distributed.ChandyLamport.System.WellFormedSnapChan`,
  `Cslib.Distributed.ChandyLamport.System.IsPreSnapshot`,
  `Cslib.Distributed.ChandyLamport.System.SnapInv`: channel well-formedness, pre-snapshot initial
  condition, and inductive single-marker FIFO cut invariant.

## Main results

* `Cslib.Distributed.ChandyLamport.System.snapMTr_project`: erasing marker-control steps maps any
  augmented finite execution to a valid `sys.lts` execution from `project S₁` to `project S₂`.
* `Cslib.Distributed.ChandyLamport.System.snapTr_appInternal_of_tr`,
  `Cslib.Distributed.ChandyLamport.System.snapMTr_appRecv_of_tr`: non-blocking forward simulation
  of underlying `internal` and `recv` transitions in `sys.snapLts`.
* `Cslib.Distributed.ChandyLamport.System.snapInv_mTr`: `SnapInv` holds across all executions from
  any `IsPreSnapshot` state.
* `Cslib.Distributed.ChandyLamport.System.count_marker_le_one`: at most one `.marker` is ever in
  flight on any channel `(u, v)`.
* `Cslib.Distributed.ChandyLamport.System.isSnapshotComplete_no_markers`: once `IsSnapshotComplete`
  holds, zero `.marker`s remain in flight anywhere in the network.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib

namespace System

variable {P S M : Type*} (sys : System P S M)

/-! ### Projection to the underlying system & non-blocking simulation -/

theorem snapTr_project [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M}
    (htr : sys.snapLts.Tr S₁ a S₂) :
    match a.toAppEvent with
    | some e => sys.lts.Tr (project S₁) e (project S₂)
    | none => project S₂ = project S₁ := by
  obtain ⟨hen, rfl⟩ := htr
  cases a with
  | app e =>
    cases e with
    | internal p st' sent =>
      refine ⟨hen, GlobalState.ext (funext fun r => ?_) (funext fun u => funext fun v => ?_)⟩
      · by_cases hr : r = p <;> simp [project, stepSnap, SnapGlobalState.applyApp,
          GlobalState.applyEvent, GlobalState.applyLocal, hr]
      · by_cases hu : u = p <;> simp [project, stepSnap, SnapGlobalState.applyApp,
          GlobalState.applyEvent, GlobalState.applyLocal, hu]
    | recv src dest msg st' sent =>
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hen.2.1
      refine ⟨⟨hen.1, by simp [project, ht], hen.2.2.1, hen.2.2.2⟩,
        GlobalState.ext (funext fun r => ?_) (funext fun u => funext fun v => ?_)⟩
      · simp only [project, stepSnap, SnapGlobalState.applyApp, GlobalState.applyEvent,
          GlobalState.applyLocal, GlobalState.popChan]
        split_ifs <;> rfl
      · simp only [project, stepSnap, SnapGlobalState.applyApp, GlobalState.applyEvent,
          GlobalState.applyLocal, GlobalState.popChan]
        rcases Decidable.em (u = src ∧ v = dest) with ⟨rfl, rfl⟩ | hp
        · simp only [and_self, ↓reduceIte, ht, List.tail_cons, unmarker_cons_app]
          by_cases hu : u = v <;> simp [hu]
        · simp only [hp, ↓reduceIte]
          by_cases hu : u = dest <;> simp [hu]
  | initiateSnapshot p =>
    refine GlobalState.ext (funext fun r => ?_) (funext fun u => funext fun v => ?_)
    · by_cases hr : r = p <;> simp [project, stepSnap, applyInitiate, hr]
    · simp only [project, stepSnap, applyInitiate]
      split_ifs <;> simp
  | recvMarker src dest =>
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hen.2
    refine GlobalState.ext (funext fun r => ?_) (funext fun u => funext fun v => ?_)
    · cases hsnap : (S₁.proc dest).snapState <;> by_cases hr : r = dest <;>
        simp [project, stepSnap, applyRecvMarker, hsnap, hr]
    · have hpop : (if u = src ∧ v = dest then unmarker (S₁.chan u v).tail
          else unmarker (S₁.chan u v)) = unmarker (S₁.chan u v) := by
        by_cases h₂ : u = src ∧ v = dest <;> simp [h₂, ht]
      simp only [project, stepSnap, applyRecvMarker]
      cases (S₁.proc dest).snapState <;>
        simp only [apply_ite unmarker, unmarker_append, unmarker_cons_marker, unmarker_nil,
          List.append_nil, hpop, ite_self]
  | stutter => rfl

/-- Erasing marker-control and stuttering steps maps any valid finite execution of `sys.snapLts`
to a valid finite execution of the underlying `sys.lts` from `project S₁` to `project S₂`. -/
theorem snapMTr_project [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hmtr : sys.snapLts.MTr S₁ xl S₂) :
    sys.lts.MTr (project S₁) (eraseTrace xl) (project S₂) := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | @stepL S_a a S_b rest S_c htr _ ih =>
    have hstep := sys.snapTr_project htr
    cases ha : a.toAppEvent <;> rw [ha] at hstep <;> simp only [eraseTrace, List.filterMap_cons, ha]
    · rwa [← hstep]
    · exact LTS.MTr.stepL hstep ih

/-- Every spontaneous `internal` step enabled in `project S_aug` is immediately enabled as a single
`SnapEvent.app` step in `sys.snapLts` without blocking. -/
theorem snapTr_appInternal_of_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) {p : P} {st' : S} {sent : List (P × M)}
    {s' : GlobalState P S M}
    (htr : sys.lts.Tr (project S_aug) (.internal p st' sent) s') :
    sys.snapLts.Tr S_aug (.app (.internal p st' sent))
      (S_aug.applyApp (.internal p st' sent)) ∧
      project (S_aug.applyApp (.internal p st' sent)) = s' := by
  obtain ⟨hen, rfl⟩ := htr
  exact ⟨⟨hen, rfl⟩, (sys.snapTr_project (a := .app (.internal p st' sent)) ⟨hen, rfl⟩).2⟩

/-! ### Pre-snapshot condition and single-marker FIFO cut invariant -/

/-- An augmented state has well-formed channels if every non-edge of `sys.graph` is empty. -/
@[expose] def WellFormedSnapChan (S_aug : SnapGlobalState P S M) : Prop :=
  ∀ u v, ¬ sys.graph.Adj u v → S_aug.chan u v = []

instance instDecidableWellFormedSnapChan [Fintype P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : Decidable (sys.WellFormedSnapChan S_aug) :=
  inferInstanceAs (Decidable (∀ _ _, _))

private theorem wellFormedSnapChan_tr [DecidableEq P] [DecidableRel sys.graph.Adj] :
    sys.snapLts.TrInv sys.WellFormedSnapChan := by
  rintro S₁ a _ ⟨hen, rfl⟩ hwf u v huv
  cases a with
  | stutter => exact hwf u v huv
  | initiateSnapshot p =>
    have hnd : ¬ (u = p ∧ sys.graph.Adj p v) := fun ⟨h, ha⟩ => huv (h ▸ ha)
    simp [stepSnap, applyInitiate, hnd, hwf u v huv]
  | recvMarker src dest =>
    have hnp : ¬ (u = src ∧ v = dest) := fun ⟨h₁, h₂⟩ => huv (h₁ ▸ h₂ ▸ hen.1)
    have hnd : ¬ (u = dest ∧ sys.graph.Adj dest v) := fun ⟨h, ha⟩ => huv (h ▸ ha)
    simp only [stepSnap, applyRecvMarker]
    cases (S₁.proc dest).snapState <;> simp [hnp, hnd, hwf u v huv]
  | app e =>
    have hsent : ∀ rm ∈ e.sent, sys.graph.Adj e.actor rm.1 := by
      cases e with
      | internal _ _ _ => exact hen.2
      | recv _ _ _ _ _ => exact hen.2.2.2
    rw [stepSnap, applyApp_chan]
    simp only [hwf u v huv, List.tail_nil, ite_self, List.nil_append]
    split_ifs with hu
    · simp [outgoingTo_eq_nil_of_forall_ne fun m hm => huv (hu ▸ hsent (v, m) hm)]
    · rfl

/-- Non-edge wire channels remain empty across any finite execution of `sys.snapLts`. -/
theorem wellFormedSnapChan_mTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hmtr : sys.snapLts.MTr S₁ xl S₂) (hwf : sys.WellFormedSnapChan S₁) :
    sys.WellFormedSnapChan S₂ :=
  LTS.mtrInv_of_trInv sys.wellFormedSnapChan_tr S₁ xl S₂ hmtr hwf

/-- Pre-snapshot initial condition: no process has recorded yet (`snapState = none`), no `.marker`s
are in flight, and non-edge channels are empty (`WellFormedSnapChan`). -/
@[expose] def IsPreSnapshot (S_aug : SnapGlobalState P S M) : Prop :=
  (∀ p, (S_aug.proc p).snapState = none) ∧
  (∀ u v, .marker ∉ S_aug.chan u v) ∧
  sys.WellFormedSnapChan S_aug

instance instDecidableIsPreSnapshot [Fintype P] [DecidableEq M]
    [DecidableRel sys.graph.Adj] (S_aug : SnapGlobalState P S M) :
    Decidable (sys.IsPreSnapshot S_aug) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `liftState s` satisfies `IsPreSnapshot` whenever `s` has well-formed channels. -/
theorem isPreSnapshot_liftState {s : GlobalState P S M} (hwf : sys.WellFormedChan s) :
    sys.IsPreSnapshot (liftState s) :=
  ⟨fun _ => rfl,
   fun u v => marker_notMem_map_app (s.chan u v),
   fun u v huv => by simp [liftState, hwf u v huv]⟩

private lemma countP_isMarker_eq_zero_iff {M : Type*} {ws : List (WireMsg M)} :
    ws.countP WireMsg.isMarker = 0 ↔ .marker ∉ ws := by
  simp only [List.countP_eq_zero, WireMsg.isMarker_eq_true_iff]
  exact ⟨fun h hm => h _ hm rfl, fun h _ hw heq => h (heq ▸ hw)⟩

private lemma countP_isMarker_append_app {M : Type*} (ws : List (WireMsg M)) (ms : List M) :
    (ws ++ ms.map WireMsg.app).countP WireMsg.isMarker = ws.countP WireMsg.isMarker := by
  rw [List.countP_append, countP_isMarker_eq_zero_iff.mpr (marker_notMem_map_app ms), add_zero]

private lemma notMem_tail_of_head_marker_of_countP_le_one {M : Type*} {ws : List (WireMsg M)}
    (hhead : ws.head? = some .marker) (hcnt : ws.countP WireMsg.isMarker ≤ 1) :
    .marker ∉ ws.tail := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
  simp only [List.countP_cons, WireMsg.isMarker, ↓reduceIte, List.tail_cons] at hcnt ⊢
  exact countP_isMarker_eq_zero_iff.mp (by omega)

/-- Inductive invariant of the Chandy–Lamport snapshot protocol:
1. Non-edges carry empty channels and (once `v` records) `.done []` recorders.
2. Every channel holds at most one `.marker`.
3. While `u` has not recorded (`snapState = none`), `chan u v` contains no `.marker`, and if `v`
   has already recorded along edge `(u, v)`, `chanRec u` at `v` is `.recording buf`.
4. Once `u` has recorded along edge `(u, v)`, either `.marker ∈ chan u v` (and if `v` has recorded,
   `chanRec u` at `v` is `.recording buf`), or `.marker ∉ chan u v` (meaning `.marker` was already
   delivered to `v`, so `v` has recorded and `chanRec u` at `v` is `.done saved`). -/
structure SnapInv (S_aug : SnapGlobalState P S M) : Prop where
  /-- Non-edge channels stay empty and their recorders are `.done []`. -/
  nonEdge : ∀ u v, ¬ sys.graph.Adj u v →
    S_aug.chan u v = [] ∧
    ((S_aug.proc v).snapState.isSome = true → (S_aug.proc v).chanRec u = .done [])
  /-- At most one `.marker` is ever in flight on `(u, v)`. -/
  markerCount : ∀ u v, (S_aug.chan u v).countP WireMsg.isMarker ≤ 1
  /-- Unrecorded senders have emitted no `.marker`, and recorded receivers on `(u, v)` are still
  recording from `u`. -/
  unrecordedSrc : ∀ u v, (S_aug.proc u).snapState = none →
    .marker ∉ S_aug.chan u v ∧
    ((S_aug.proc v).snapState.isSome = true → sys.graph.Adj u v →
      ∃ buf, (S_aug.proc v).chanRec u = .recording buf)
  /-- Recorded senders on `(u, v)` either still have `.marker` in flight (with `v` recording if
  recorded) or have already had `.marker` delivered (with `v` recorded and `chanRec u = .done`). -/
  recordedSrc : ∀ u v, (S_aug.proc u).snapState.isSome = true → sys.graph.Adj u v →
    (.marker ∈ S_aug.chan u v ∧
      ((S_aug.proc v).snapState.isSome = true →
        ∃ buf, (S_aug.proc v).chanRec u = .recording buf)) ∨
    (.marker ∉ S_aug.chan u v ∧
      (S_aug.proc v).snapState.isSome = true ∧
      ∃ saved, (S_aug.proc v).chanRec u = .done saved)

theorem snapInv_of_isPreSnapshot {S_aug : SnapGlobalState P S M}
    (hpre : sys.IsPreSnapshot S_aug) : sys.SnapInv S_aug where
  nonEdge u v huv := ⟨hpre.2.2 u v huv, by
    rw [hpre.1 v]
    simp⟩
  markerCount u v := by simp [countP_isMarker_eq_zero_iff.mpr (hpre.2.1 u v)]
  unrecordedSrc u v _ := ⟨hpre.2.1 u v, by
    rw [hpre.1 v]
    simp⟩
  recordedSrc u _ hu := by
    rw [hpre.1 u] at hu
    simp at hu

theorem enabledSnap_recvMarker_spec {S₁ : SnapGlobalState P S M} {src dest : P}
    (hinv : sys.SnapInv S₁) (hen : sys.EnabledSnap S₁ (.recvMarker src dest)) :
    sys.graph.Adj src dest ∧
    (S₁.proc src).snapState.isSome = true ∧
    ∃ t_sd, S₁.chan src dest = .marker :: t_sd ∧ .marker ∉ t_sd := by
  obtain ⟨hadj_sd, hhead_sd⟩ := hen
  obtain ⟨t_sd, ht_sd⟩ := List.head?_eq_some_iff.mp hhead_sd
  refine ⟨hadj_sd, ?_, t_sd, ht_sd, ?_⟩
  · cases h : (S₁.proc src).snapState with
    | none => exact absurd (by simp [ht_sd]) (hinv.unrecordedSrc src dest h).1
    | some _ => rfl
  · simpa [ht_sd] using
      notMem_tail_of_head_marker_of_countP_le_one hhead_sd (hinv.markerCount src dest)

private lemma recording_of_eq_or_recordApp {M : Type*} {r r' : ChannelRec M} {buf : List M}
    (h : r' = r ∨ ∃ m, r' = r.recordApp m) (hr : r = .recording buf) :
    ∃ buf', r' = .recording buf' := by
  subst hr
  rcases h with rfl | ⟨m, rfl⟩ <;> exact ⟨_, rfl⟩

private lemma eq_done_of_eq_or_recordApp {M : Type*} {r r' : ChannelRec M} {sv : List M}
    (h : r' = r ∨ ∃ m, r' = r.recordApp m) (hr : r = .done sv) : r' = .done sv := by
  subst hr
  rcases h with rfl | ⟨m, rfl⟩ <;> rfl

private theorem SnapInv.of_snapState_eq {sys : System P S M} {S₁ S₂ : SnapGlobalState P S M}
    (hinv : sys.SnapInv S₁) (hwf₂ : sys.WellFormedSnapChan S₂)
    (hsnap : ∀ v, (S₂.proc v).snapState = (S₁.proc v).snapState)
    (hcnt₂ : ∀ u v, (S₂.chan u v).countP WireMsg.isMarker ≤ 1)
    (hpair : ∀ u v,
      ((.marker ∈ S₂.chan u v ↔ .marker ∈ S₁.chan u v) ∧
        ((S₁.proc v).snapState.isSome = true →
          (S₂.proc v).chanRec u = (S₁.proc v).chanRec u ∨
          ∃ m, (S₂.proc v).chanRec u = ((S₁.proc v).chanRec u).recordApp m)) ∨
      (sys.graph.Adj u v ∧ (S₁.proc u).snapState.isSome = true ∧
        (S₁.proc v).snapState.isSome = true ∧ .marker ∉ S₂.chan u v ∧
        ∃ sv, (S₂.proc v).chanRec u = .done sv)) :
    sys.SnapInv S₂ where
  nonEdge u v huv := ⟨hwf₂ u v huv, fun hv₂ => by
    rw [hsnap v] at hv₂
    rcases hpair u v with ⟨_, hcr⟩ | ⟨hadj, _⟩
    · exact eq_done_of_eq_or_recordApp (hcr hv₂) ((hinv.nonEdge u v huv).2 hv₂)
    · exact absurd hadj huv⟩
  markerCount := hcnt₂
  unrecordedSrc u v hu₂ := by
    rw [hsnap u] at hu₂
    obtain ⟨hnotm₁, hrec₁⟩ := hinv.unrecordedSrc u v hu₂
    rcases hpair u v with ⟨hm_iff, hcr⟩ | ⟨_, hu_some, _⟩
    · refine ⟨mt hm_iff.mp hnotm₁, fun hv₂ hadj => ?_⟩
      rw [hsnap v] at hv₂
      obtain ⟨buf, hbuf⟩ := hrec₁ hv₂ hadj
      exact recording_of_eq_or_recordApp (hcr hv₂) hbuf
    · rw [hu₂] at hu_some
      nomatch hu_some
  recordedSrc u v hu₂ hadj := by
    rw [hsnap u] at hu₂
    rcases hpair u v with ⟨hm_iff, hcr⟩ | ⟨_, _, hv₁, hnotm₂, hsv₂⟩
    · rcases hinv.recordedSrc u v hu₂ hadj with ⟨hmem₁, hrec₁⟩ | ⟨hnotm₁, hv₁, ⟨sv, hsv⟩⟩
      · refine Or.inl ⟨hm_iff.mpr hmem₁, fun hv₂ => ?_⟩
        rw [hsnap v] at hv₂
        obtain ⟨buf, hbuf⟩ := hrec₁ hv₂
        exact recording_of_eq_or_recordApp (hcr hv₂) hbuf
      · exact Or.inr ⟨mt hm_iff.mp hnotm₁, (hsnap v).symm ▸ hv₁, sv,
          eq_done_of_eq_or_recordApp (hcr hv₁) hsv⟩
    · exact Or.inr ⟨hnotm₂, (hsnap v).symm ▸ hv₁, hsv₂⟩

private theorem SnapInv.of_record_node {sys : System P S M} [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {d : P}
    (hinv : sys.SnapInv S₁) (hwf₂ : sys.WellFormedSnapChan S₂)
    (hd_none : (S₁.proc d).snapState = none)
    (hd_some : (S₂.proc d).snapState.isSome = true)
    (hproc_ne : ∀ v, v ≠ d → S₂.proc v = S₁.proc v)
    (hd_nonEdge : ∀ u, ¬ sys.graph.Adj u d → (S₂.proc d).chanRec u = .done [])
    (hd_self : sys.graph.Adj d d → (S₂.proc d).chanRec d = .recording [])
    (hchan_d : ∀ v,
      S₂.chan d v = if sys.graph.Adj d v then S₁.chan d v ++ [.marker] else S₁.chan d v)
    (hother : ∀ u v, u ≠ d →
      (S₂.chan u v = S₁.chan u v ∧
        (v = d → sys.graph.Adj u d → (S₂.proc d).chanRec u = .recording [])) ∨
      (v = d ∧ sys.graph.Adj u d ∧ (S₁.proc u).snapState.isSome = true ∧
        .marker ∉ S₂.chan u d ∧ (S₂.proc d).chanRec u = .done [])) :
    sys.SnapInv S₂ where
  nonEdge u v huv := ⟨hwf₂ u v huv, fun hv₂ => by
    rcases eq_or_ne v d with rfl | hvd
    · exact hd_nonEdge u huv
    · rw [hproc_ne v hvd] at hv₂ ⊢
      exact (hinv.nonEdge u v huv).2 hv₂⟩
  markerCount u v := by
    rcases eq_or_ne u d with rfl | hud
    · rw [hchan_d v]
      split_ifs with hadj
      · have hnotm := (hinv.unrecordedSrc u v hd_none).1
        simp [List.countP_append, countP_isMarker_eq_zero_iff.mpr hnotm, WireMsg.isMarker]
      · exact hinv.markerCount u v
    · rcases hother u v hud with ⟨hch, _⟩ | ⟨rfl, _, _, hnotm₂, _⟩
      · rw [hch]
        exact hinv.markerCount u v
      · rw [countP_isMarker_eq_zero_iff.mpr hnotm₂]
        exact Nat.zero_le 1
  unrecordedSrc u v hu₂ := by
    have hud : u ≠ d := fun h => by
      subst h
      rw [hu₂] at hd_some
      nomatch hd_some
    rw [hproc_ne u hud] at hu₂
    obtain ⟨hnotm₁, hrec₁⟩ := hinv.unrecordedSrc u v hu₂
    rcases hother u v hud with ⟨hch, hd_rec⟩ | ⟨_, _, hu_some, _⟩
    · refine ⟨hch ▸ hnotm₁, fun hv₂ hadj => ?_⟩
      rcases eq_or_ne v d with rfl | hvd
      · exact ⟨[], hd_rec rfl hadj⟩
      · rw [hproc_ne v hvd] at hv₂ ⊢
        exact hrec₁ hv₂ hadj
    · rw [hu₂] at hu_some
      nomatch hu_some
  recordedSrc u v hu₂ hadj := by
    rcases eq_or_ne u d with rfl | hud
    · refine Or.inl ⟨by
        rw [hchan_d v, ite_eq_left hadj]
        simp, fun hv₂ => ?_⟩
      rcases eq_or_ne v u with rfl | hvd
      · exact ⟨[], hd_self hadj⟩
      · rw [hproc_ne v hvd] at hv₂ ⊢
        exact (hinv.unrecordedSrc u v hd_none).2 hv₂ hadj
    · rw [hproc_ne u hud] at hu₂
      rcases hother u v hud with ⟨hch, hd_rec⟩ | ⟨rfl, _, _, hnotm₂, hdone₂⟩
      · rcases hinv.recordedSrc u v hu₂ hadj with ⟨hmem₁, hrec₁⟩ | ⟨hnotm₁, hv₁, hdone₁⟩
        · refine Or.inl ⟨hch ▸ hmem₁, fun hv₂ => ?_⟩
          rcases eq_or_ne v d with rfl | hvd
          · exact ⟨[], hd_rec rfl hadj⟩
          · rw [hproc_ne v hvd] at hv₂ ⊢
            exact hrec₁ hv₂
        · have hvd : v ≠ d := fun h => by
            subst h
            rw [hd_none] at hv₁
            nomatch hv₁
          rw [hch, hproc_ne v hvd]
          exact Or.inr ⟨hnotm₁, hv₁, hdone₁⟩
      · exact Or.inr ⟨hnotm₂, hd_some, ⟨[], hdone₂⟩⟩

private lemma snapInv_tr_app [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {e : Event P S M} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.app e))
    (hwf₂ : sys.WellFormedSnapChan (sys.stepSnap S₁ (.app e))) :
    sys.SnapInv (sys.stepSnap S₁ (.app e)) := by
  have hpop_mem : ∀ u v,
      .marker ∈ (if e.popsFrom u v then (S₁.chan u v).tail else S₁.chan u v) ↔
        .marker ∈ S₁.chan u v := fun u v => by
    by_cases hp : e.popsFrom u v
    · cases e with
      | internal _ _ _ => exact hp.elim
      | recv src dest msg _ _ =>
        rcases hp with ⟨rfl, rfl⟩
        obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hen.2.1
        simp [Event.popsFrom, ht]
    · simp [hp]
  refine hinv.of_snapState_eq hwf₂ (applyApp_snapState S₁ e)
    (fun u v => by
      have hcnt_pop :
          (if e.popsFrom u v then (S₁.chan u v).tail else S₁.chan u v).countP
            WireMsg.isMarker ≤ 1 := by
        split_ifs
        exacts [(List.tail_sublist _).countP_le.trans (hinv.markerCount u v),
          hinv.markerCount u v]
      rw [stepSnap, applyApp_chan]
      by_cases hu : u = e.actor <;>
        simpa only [hu, ↓reduceIte, countP_isMarker_append_app, List.append_nil] using hcnt_pop)
    fun u v => Or.inl ⟨by
      rw [stepSnap, applyApp_chan]
      by_cases hu : u = e.actor <;> simp [hu, hpop_mem, marker_notMem_map_app],
      fun hv_some => by
        cases e with
        | internal p _ _ =>
          refine Or.inl ?_
          by_cases hv : v = p <;> simp [stepSnap, SnapGlobalState.applyApp, hv]
        | recv src dest msg _ _ =>
          by_cases hsd : u = src ∧ v = dest
          · rcases hsd with ⟨rfl, rfl⟩
            exact Or.inr ⟨msg, by simp [stepSnap, SnapGlobalState.applyApp, hv_some]⟩
          · refine Or.inl ?_
            rcases eq_or_ne v dest with rfl | hv
            · have hus : u ≠ src := fun h => hsd ⟨h, rfl⟩
              simp [stepSnap, SnapGlobalState.applyApp, hv_some, hus]
            · simp [stepSnap, SnapGlobalState.applyApp, hv]⟩

private lemma snapInv_tr_recvMarker [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {src dest : P} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.recvMarker src dest))
    (hwf₂ : sys.WellFormedSnapChan (sys.stepSnap S₁ (.recvMarker src dest))) :
    sys.SnapInv (sys.stepSnap S₁ (.recvMarker src dest)) := by
  obtain ⟨hadj_sd, hsrc_some, t_sd, ht_sd, hnotm_tail_list⟩ :=
    sys.enabledSnap_recvMarker_spec hinv hen
  have hnotm_tail : .marker ∉ (S₁.chan src dest).tail := by simpa [ht_sd] using hnotm_tail_list
  cases hdest : (S₁.proc dest).snapState with
  | none =>
    simp only [stepSnap, applyRecvMarker, hdest] at hwf₂ ⊢
    have hsrc_ne_dest : src ≠ dest := fun h => by
      subst h
      rw [hdest] at hsrc_some
      nomatch hsrc_some
    exact hinv.of_record_node hwf₂ hdest (by simp)
      (fun v hv => by simp [hv])
      (fun u huv => by simp [huv])
      (fun hadj => by simp [hsrc_ne_dest.symm, hadj])
      (fun v => by simp [hsrc_ne_dest.symm])
      fun u v hu => by
        by_cases hsd : u = src ∧ v = dest
        · rcases hsd with ⟨rfl, rfl⟩
          exact Or.inr ⟨rfl, hadj_sd, hsrc_some, by simp [hu, hnotm_tail], by simp⟩
        · refine Or.inl ⟨by simp [hu, hsd], fun hv hadj => ?_⟩
          subst hv
          have hus : u ≠ src := fun h => hsd ⟨h, rfl⟩
          simp [hus, hadj]
  | some s_d =>
    simp only [stepSnap, applyRecvMarker, hdest] at hwf₂ ⊢
    refine hinv.of_snapState_eq hwf₂
      (fun v => by by_cases hv : v = dest <;> simp [hv, hdest])
      (fun u v => by
        by_cases hsd : u = src ∧ v = dest
        · rcases hsd with ⟨rfl, rfl⟩
          simp [countP_isMarker_eq_zero_iff.mpr hnotm_tail]
        · simpa only [hsd, ↓reduceIte] using hinv.markerCount u v)
      fun u v => by
        by_cases hsd : u = src ∧ v = dest
        · rcases hsd with ⟨rfl, rfl⟩
          exact Or.inr ⟨hadj_sd, hsrc_some, by simp [hdest],
            by simp [hnotm_tail],
            ⟨((S₁.proc v).chanRec u).msgs, by simp⟩⟩
        · refine Or.inl ⟨by simp [hsd], fun _ => Or.inl ?_⟩
          by_cases hv : v = dest <;> simp_all

/-- `SnapInv` is preserved by every single transition of `sys.snapLts`. -/
theorem snapInv_tr [DecidableEq P] [DecidableRel sys.graph.Adj] :
    sys.snapLts.TrInv sys.SnapInv := by
  rintro S₁ a _ ⟨hen, rfl⟩ hinv
  have hwf₂ : sys.WellFormedSnapChan (sys.stepSnap S₁ a) :=
    sys.wellFormedSnapChan_tr S₁ a (sys.stepSnap S₁ a) ⟨hen, rfl⟩
      (fun u v huv => (hinv.nonEdge u v huv).1)
  cases a with
  | stutter => exact hinv
  | app e => exact sys.snapInv_tr_app hinv hen hwf₂
  | initiateSnapshot p =>
    exact hinv.of_record_node hwf₂ hen (by simp [stepSnap, applyInitiate])
      (fun v hv => by simp [stepSnap, applyInitiate, hv])
      (fun u huv => by simp [stepSnap, applyInitiate, huv])
      (fun hadj => by simp [stepSnap, applyInitiate, hadj])
      (fun v => by simp [stepSnap, applyInitiate])
      fun u v hu => Or.inl ⟨by simp [stepSnap, applyInitiate, hu],
        fun hv hadj => by
          subst hv
          simp [stepSnap, applyInitiate, hadj]⟩
  | recvMarker src dest => exact sys.snapInv_tr_recvMarker hinv hen hwf₂

/-- `SnapInv` holds at the end of every finite execution starting from an `IsPreSnapshot` state. -/
theorem snapInv_mTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_aug : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init) (hmtr : sys.snapLts.MTr S_init xl S_aug) :
    sys.SnapInv S_aug :=
  LTS.mtrInv_of_trInv sys.snapInv_tr S_init xl S_aug hmtr (sys.snapInv_of_isPreSnapshot hpre)

/-- **Single-marker bound:** along any execution from a pre-snapshot state, every channel holds at
most one `.marker`. -/
theorem count_marker_le_one [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_aug : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init) (hmtr : sys.snapLts.MTr S_init xl S_aug) (u v : P) :
    (S_aug.chan u v).countP WireMsg.isMarker ≤ 1 :=
  (sys.snapInv_mTr hpre hmtr).markerCount u v

/-- **No markers remain upon completion:** once every process has recorded (`snapState.isSome`) and
every channel recorder has reached `.done`, zero `.marker`s remain in flight on any channel. -/
theorem isSnapshotComplete_no_markers {S_aug : SnapGlobalState P S M}
    (hinv : sys.SnapInv S_aug) (hcomp : IsSnapshotComplete S_aug) (u v : P) :
    .marker ∉ S_aug.chan u v := by
  by_cases hadj : sys.graph.Adj u v
  · rcases hinv.recordedSrc u v (hcomp.1 u) hadj with ⟨_, hrec⟩ | ⟨hnotm, _, _⟩
    · obtain ⟨buf, hbuf⟩ := hrec (hcomp.1 v)
      simpa [hbuf, ChannelRec.isDone] using hcomp.2 u v
    · exact hnotm
  · simp [(hinv.nonEdge u v hadj).1]

/-- Under `SnapInv S_aug`, any underlying `recv` transition enabled in `project S_aug` can execute
in `sys.snapLts` in at most two steps (optionally delivering a single leading `.marker` on
`(src, dest)` first, then delivering `.app msg`) without waiting on any other channel or process. -/
theorem snapMTr_appRecv_of_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_aug : SnapGlobalState P S M} (hinv : sys.SnapInv S_aug)
    {src dest : P} {msg : M} {st' : S} {sent : List (P × M)} {s' : GlobalState P S M}
    (htr : sys.lts.Tr (project S_aug) (.recv src dest msg st' sent) s') :
    ∃ xl S_aug',
      xl.length ≤ 2 ∧
      eraseTrace xl = [.recv src dest msg st' sent] ∧
      sys.snapLts.MTr S_aug xl S_aug' ∧
      project S_aug' = s' := by
  obtain ⟨⟨hadj, hhead, hrecv, hsent⟩, rfl⟩ := htr
  simp only [project] at hhead hrecv
  cases hch : S_aug.chan src dest with
  | nil => simp [hch] at hhead
  | cons w ws =>
    cases w with
    | app m' =>
      obtain rfl : m' = msg := by simpa [hch] using hhead
      let e := Event.recv src dest m' st' sent
      have htr_app : sys.snapLts.Tr S_aug (.app e) (S_aug.applyApp e) :=
        ⟨⟨hadj, by simp [hch], hrecv, hsent⟩, rfl⟩
      exact ⟨[.app e], S_aug.applyApp e, by simp, rfl,
        LTS.MTr.single sys.snapLts htr_app, (sys.snapTr_project htr_app).2⟩
    | marker =>
      have hnotm_ws : .marker ∉ ws := by
        simpa [hch] using notMem_tail_of_head_marker_of_countP_le_one
          (ws := S_aug.chan src dest) (by simp [hch]) (hinv.markerCount src dest)
      rw [hch, unmarker_cons_marker] at hhead
      rcases ws with _ | ⟨m' | _, ws₂⟩
      · simp at hhead
      · obtain rfl : m' = msg := Option.some.inj hhead
        let S₁ := sys.applyRecvMarker S_aug src dest
        have htr_mk : sys.snapLts.Tr S_aug (.recvMarker src dest) S₁ :=
          ⟨⟨hadj, by simp [hch]⟩, rfl⟩
        have hS₁_head : (S₁.chan src dest).head? = some (.app m') := by
          cases h : (S_aug.proc dest).snapState <;>
            simp only [S₁, applyRecvMarker, h, and_self, ↓reduceIte, hch, List.tail_cons] <;>
            (try split_ifs) <;> rfl
        have hS₁_app : (S₁.proc dest).appState = (S_aug.proc dest).appState := by
          cases h : (S_aug.proc dest).snapState <;> simp [S₁, applyRecvMarker, h]
        let e := Event.recv src dest m' st' sent
        have htr_app : sys.snapLts.Tr S₁ (.app e) (S₁.applyApp e) :=
          ⟨⟨hadj, hS₁_head, hS₁_app ▸ hrecv, hsent⟩, rfl⟩
        have hmtr : sys.snapLts.MTr S_aug [.recvMarker src dest, .app e] (S₁.applyApp e) :=
          LTS.MTr.stepL htr_mk (LTS.MTr.single sys.snapLts htr_app)
        have hproj := sys.snapMTr_project hmtr
        simp only [eraseTrace, List.filterMap_cons, SnapEvent.toAppEvent, List.filterMap_nil,
          LTS.MTr.singleton_iff] at hproj
        exact ⟨[.recvMarker src dest, .app e], S₁.applyApp e, by simp, rfl, hmtr, hproj.2⟩
      · exact absurd List.mem_cons_self hnotm_ws

end System

end Cslib.Distributed.ChandyLamport
