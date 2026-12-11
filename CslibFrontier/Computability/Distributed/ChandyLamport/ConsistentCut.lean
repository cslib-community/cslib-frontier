/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot
import Mathlib.Data.List.Perm.Basic

/-!
# Chandy–Lamport Consistent-Cut Permutation and Stable-Property Detection

This module proves the FIFO cut invariant, explicit causal permutation theorem, consistent-cut
reachability theorem, and stable-property detection corollary of the Chandy–Lamport global
snapshot algorithm ([ChandyLamport1985], §4 Theorem 1 and §5, pp. 72–75):

1. **FIFO cut invariant (`project_chan_eq_preInFlight_append_postInFlight`,
   `preRecv_pops_preInFlight`, `postRecv_records_iff_preInFlight`):** At every reachable augmented
   state, each channel `(u, v)` splits into `preInFlight` (application messages sent before `u`
   recorded) followed by `postInFlight` (application messages sent after `u` recorded).
2. **Causal permutation & consistent-cut reachability (`chandyLamport_perm_mTr`,
   `chandyLamport_consistent_cut`):** For any finite execution `S_init →*[xl] S_final` from a
   pre-snapshot state `S_init` to a snapshot-complete state `S_final`, splitting `eraseTrace xl`
   into `tracePreEvents S_init xl` followed by `tracePostEvents S_init xl` yields a valid
   permutation in `sys.lts` passing through `extractSnapshot S_final`.
3. **Stable-property detection (`stablePred_transfer`):** For every `IsStablePred sys Φ`,
   `(Φ (extractSnapshot S_final) → Φ (project S_final))` and
   `(¬ Φ (extractSnapshot S_final) → ¬ Φ (project S_init))`.

## Main definitions

* `Cslib.Distributed.ChandyLamport.preInFlight`, `Cslib.Distributed.ChandyLamport.postInFlight`:
  in-flight pre-snapshot and post-snapshot application message queues on channel `(u, v)`.
* `Cslib.Distributed.ChandyLamport.System.tracePreEvents`,
  `Cslib.Distributed.ChandyLamport.System.tracePostEvents`: exact subsequences of pre-snapshot and
  post-snapshot application events along an augmented trace.

## Main results

* `Cslib.Distributed.ChandyLamport.project_chan_eq_preInFlight_append_postInFlight`: exact FIFO
  partition of every channel into `preInFlight ++ postInFlight`.
* `Cslib.Distributed.ChandyLamport.System.preRecv_pops_preInFlight`: zero post-snapshot sends are
  ever received pre-snapshot.
* `Cslib.Distributed.ChandyLamport.System.postRecv_records_iff_preInFlight`: `chanRec` records the
  exact pre-snapshot messages received post-snapshot.
* `Cslib.Distributed.ChandyLamport.System.chandyLamport_perm_mTr`: explicit causal permutation of
  `eraseTrace xl` into `tracePreEvents ++ tracePostEvents` passing through
  `extractSnapshot S_final`.
* `Cslib.Distributed.ChandyLamport.System.chandyLamport_consistent_cut`: `extractSnapshot S_final`
  is reachable from `project S_init` and can reach `project S_final` in `sys.lts`.
* `Cslib.Distributed.ChandyLamport.System.stablePred_transfer`: forward/backward transfer of any
  stable global predicate `Φ` via `extractSnapshot S_final`.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib

/-! ### Part 1: FIFO channel cut partition (`preInFlight` and `postInFlight`) -/

private lemma any_isMarker_eq_true_iff {M : Type*} {ws : List (WireMsg M)} :
    ws.any WireMsg.isMarker = true ↔ .marker ∈ ws := by
  simp [List.any_eq_true]

private lemma any_isMarker_eq_false_iff {M : Type*} {ws : List (WireMsg M)} :
    ws.any WireMsg.isMarker = false ↔ .marker ∉ ws := by
  rw [Bool.eq_false_iff, Ne, any_isMarker_eq_true_iff]

/-- In-flight application messages on channel `(u, v)` sent *before* `u` recorded its snapshot. -/
@[expose] def preInFlight {P S M : Type*} (S_aug : SnapGlobalState P S M) (u v : P) : List M :=
  if (S_aug.chan u v).any WireMsg.isMarker then
    takeBeforeMarker (S_aug.chan u v)
  else if (S_aug.proc u).snapState.isNone then
    unmarker (S_aug.chan u v)
  else
    []

/-- In-flight application messages on channel `(u, v)` sent *after* `u` recorded its snapshot. -/
@[expose] def postInFlight {P S M : Type*} (S_aug : SnapGlobalState P S M) (u v : P) : List M :=
  if (S_aug.chan u v).any WireMsg.isMarker then
    dropAfterMarker (S_aug.chan u v)
  else if (S_aug.proc u).snapState.isNone then
    []
  else
    unmarker (S_aug.chan u v)

private lemma preInFlight_congr {P S M : Type*} {S₁ S₂ : SnapGlobalState P S M} {u v : P}
    (hproc : (S₁.proc u).snapState = (S₂.proc u).snapState)
    (hchan : S₁.chan u v = S₂.chan u v) :
    preInFlight S₁ u v = preInFlight S₂ u v := by
  simp only [preInFlight, hproc, hchan]

private lemma postInFlight_congr {P S M : Type*} {S₁ S₂ : SnapGlobalState P S M} {u v : P}
    (hproc : (S₁.proc u).snapState = (S₂.proc u).snapState)
    (hchan : S₁.chan u v = S₂.chan u v) :
    postInFlight S₁ u v = postInFlight S₂ u v := by
  simp only [postInFlight, hproc, hchan]

/-- Every channel's underlying queue `(project S_aug).chan u v` decomposes into `preInFlight`
followed by `postInFlight`. -/
theorem project_chan_eq_preInFlight_append_postInFlight {P S M : Type*}
    (S_aug : SnapGlobalState P S M) (u v : P) :
    (project S_aug).chan u v = preInFlight S_aug u v ++ postInFlight S_aug u v := by
  simp only [project, preInFlight, postInFlight]
  split_ifs <;> simp [unmarker_eq_takeBeforeMarker_append_dropAfterMarker]

private theorem preInFlight_eq_unmarker_of_unrecorded {P S M : Type*}
    {S_aug : SnapGlobalState P S M} {u v : P}
    (hunrec : (S_aug.proc u).snapState = none) (hnotm : .marker ∉ S_aug.chan u v) :
    preInFlight S_aug u v = unmarker (S_aug.chan u v) := by
  simp [preInFlight, any_isMarker_eq_false_iff.mpr hnotm, hunrec]

private theorem preInFlight_eq_nil_of_recorded_of_notMem {P S M : Type*}
    {S_aug : SnapGlobalState P S M} {u v : P}
    (hrec : (S_aug.proc u).snapState.isSome = true) (hnotm : .marker ∉ S_aug.chan u v) :
    preInFlight S_aug u v = [] := by
  cases h : (S_aug.proc u).snapState <;>
    simp_all [preInFlight, any_isMarker_eq_false_iff.mpr hnotm]

private theorem postInFlight_eq_nil_of_unrecorded {P S M : Type*}
    {S_aug : SnapGlobalState P S M} {u v : P}
    (hunrec : (S_aug.proc u).snapState = none) (hnotm : .marker ∉ S_aug.chan u v) :
    postInFlight S_aug u v = [] := by
  simp [postInFlight, any_isMarker_eq_false_iff.mpr hnotm, hunrec]

private lemma preInFlight_of_recorded {P S M : Type*}
    {S_aug : SnapGlobalState P S M} {u v : P}
    (hrec : (S_aug.proc u).snapState.isSome = true) :
    preInFlight S_aug u v =
      if (S_aug.chan u v).any WireMsg.isMarker then takeBeforeMarker (S_aug.chan u v) else [] := by
  cases h : (S_aug.proc u).snapState <;> simp_all [preInFlight]

private lemma postInFlight_of_recorded {P S M : Type*}
    {S_aug : SnapGlobalState P S M} {u v : P}
    (hrec : (S_aug.proc u).snapState.isSome = true) :
    postInFlight S_aug u v =
      if (S_aug.chan u v).any WireMsg.isMarker then dropAfterMarker (S_aug.chan u v)
      else unmarker (S_aug.chan u v) := by
  cases h : (S_aug.proc u).snapState <;> simp_all [postInFlight]

/-! ### Private ghost cut structures for the permutation proof -/

@[ext]
private structure CutState (P S M : Type*) where
  s : GlobalState P S M
  snapProc : P → Option S
  preChan : P → P → List M
  postChan : P → P → List M
  recBuf : P → P → List M

private def CutState.Valid {P S M : Type*} (C : CutState P S M) : Prop :=
  (∀ u v, C.s.chan u v = C.preChan u v ++ C.postChan u v) ∧
  (∀ u v, C.snapProc u = none → C.postChan u v = [])

private def ofSnap {P S M : Type*} (S_aug : SnapGlobalState P S M) : CutState P S M where
  s := project S_aug
  snapProc p := (S_aug.proc p).snapState
  preChan := preInFlight S_aug
  postChan := postInFlight S_aug
  recBuf u v := if (S_aug.proc v).snapState.isSome then ((S_aug.proc v).chanRec u).msgs else []

private inductive CutStep (P S M : Type*) where
  | pre (e : Event P S M)
  | cross (p : P)
  | post (e : Event P S M)

private def CutTr {P S M : Type*} [DecidableEq P] (sys : System P S M)
    (C₁ : CutState P S M) (st : CutStep P S M) (C₂ : CutState P S M) : Prop :=
  match st with
  | .pre e =>
    sys.lts.Tr C₁.s e C₂.s ∧
    C₁.snapProc e.actor = none ∧
    C₂.snapProc = C₁.snapProc ∧
    C₂.postChan = C₁.postChan ∧
    C₂.recBuf = C₁.recBuf ∧
    ∀ u v, (e.popsFrom u v → C₁.preChan u v ≠ []) ∧
      C₂.preChan u v =
        (if e.popsFrom u v then (C₁.preChan u v).tail else C₁.preChan u v) ++
          if u = e.actor then outgoingTo e.sent v else []
  | .cross p =>
    C₁.snapProc p = none ∧
    C₂.s = C₁.s ∧
    C₂.snapProc = (fun r => if r = p then some (C₁.s.proc p) else C₁.snapProc r) ∧
    C₂.preChan = C₁.preChan ∧
    C₂.postChan = C₁.postChan ∧
    C₂.recBuf = C₁.recBuf
  | .post e =>
    sys.lts.Tr C₁.s e C₂.s ∧
    (C₁.snapProc e.actor).isSome = true ∧
    C₂.snapProc = C₁.snapProc ∧
    (∀ u v, C₂.preChan u v =
      if e.popsFrom u v then (C₁.preChan u v).tail else C₁.preChan u v) ∧
    (∀ u v, C₂.postChan u v =
      (if e.popsFrom u v ∧ C₁.preChan u v = [] then (C₁.postChan u v).tail
       else C₁.postChan u v) ++
        if u = e.actor then outgoingTo e.sent v else []) ∧
    (∀ u v, C₂.recBuf u v =
      if e.popsFrom u v then
        match C₁.preChan u v with
        | [] => C₁.recBuf u v
        | msg :: _ => C₁.recBuf u v ++ [msg]
      else C₁.recBuf u v)

private inductive CutMTr {P S M : Type*} [DecidableEq P] (sys : System P S M) :
    CutState P S M → List (CutStep P S M) → CutState P S M → Prop where
  | refl {C} : CutMTr sys C [] C
  | stepL {C₁ st C₂ sts C₃} : CutTr sys C₁ st C₂ → CutMTr sys C₂ sts C₃ →
      CutMTr sys C₁ (st :: sts) C₃

namespace System

variable {P S M : Type*} (sys : System P S M)

/-- **Zero post-snapshot sends received pre-snapshot:** when an unrecorded process `dest`
(`snapState = none`) receives `msg` from `src`, `msg` comes from the head of
`preInFlight S₁ src dest` (which is non-empty). -/
theorem preRecv_pops_preInFlight [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {src dest : P} {msg : M} {st' : S} {sent : List (P × M)}
    (hinv : sys.SnapInv S₁)
    (htr : sys.snapLts.Tr S₁ (.app (.recv src dest msg st' sent)) S₂)
    (hpre_dest : (S₁.proc dest).snapState = none) :
    ∃ tail, preInFlight S₁ src dest = msg :: tail := by
  obtain ⟨⟨hadj, hhead, _, _⟩, _⟩ := htr
  obtain ⟨ws, hch⟩ := List.head?_eq_some_iff.mp hhead
  rw [preInFlight]
  cases hmk : (S₁.chan src dest).any WireMsg.isMarker
  · have hnotm : .marker ∉ S₁.chan src dest := any_isMarker_eq_false_iff.mp hmk
    cases hsrc : (S₁.proc src).snapState with
    | none =>
      exact ⟨unmarker ws, by simp [hch]⟩
    | some _ =>
      have hrec := hinv.recordedSrc src dest (by simp [hsrc]) hadj
      simp [hnotm, hpre_dest] at hrec
  · exact ⟨takeBeforeMarker ws, by simp [hch, takeBeforeMarker]⟩

/-- **`chanRec` captures the exact pre-snapshot sends received post-snapshot:** when an
already-recorded process `dest` (`snapState.isSome`) receives `msg` from `src`:
* if `preInFlight S₁ src dest` is non-empty, `msg` is its head and `chanRec src` appends `msg`;
* if `preInFlight S₁ src dest = []`, `msg` is the head of `postInFlight S₁ src dest` and
  `chanRec src` is already `.done` and unchanged. -/
theorem postRecv_records_iff_preInFlight [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {src dest : P} {msg : M} {st' : S} {sent : List (P × M)}
    (hinv : sys.SnapInv S₁)
    (htr : sys.snapLts.Tr S₁ (.app (.recv src dest msg st' sent)) S₂)
    (hpost_dest : (S₁.proc dest).snapState.isSome = true) :
    (preInFlight S₁ src dest ≠ [] ∧
      (preInFlight S₁ src dest).head? = some msg ∧
      ((S₂.proc dest).chanRec src).msgs = ((S₁.proc dest).chanRec src).msgs ++ [msg]) ∨
    (preInFlight S₁ src dest = [] ∧
      (postInFlight S₁ src dest).head? = some msg ∧
      ((S₂.proc dest).chanRec src).msgs = ((S₁.proc dest).chanRec src).msgs) := by
  obtain ⟨⟨hadj, hhead, _, _⟩, rfl⟩ := htr
  obtain ⟨ws, hch⟩ := List.head?_eq_some_iff.mp hhead
  simp only [stepSnap, SnapGlobalState.applyApp, hpost_dest, ↓reduceIte]
  cases hsrc : (S₁.proc src).snapState with
  | none =>
    obtain ⟨hnotm, hrec⟩ := hinv.unrecordedSrc src dest hsrc
    obtain ⟨buf, hbuf⟩ := hrec hpost_dest hadj
    rw [preInFlight_eq_unmarker_of_unrecorded hsrc hnotm, hch, unmarker_cons_app]
    exact Or.inl ⟨List.cons_ne_nil _ _, rfl, by simp [hbuf, ChannelRec.recordApp, ChannelRec.msgs]⟩
  | some _ =>
    have hsrc_some : (S₁.proc src).snapState.isSome = true := by simp [hsrc]
    rcases hinv.recordedSrc src dest hsrc_some hadj with ⟨hmem, hrec⟩ | ⟨hnotm, _, ⟨sv, hsv⟩⟩
    · obtain ⟨buf, hbuf⟩ := hrec hpost_dest
      rw [preInFlight_of_recorded hsrc_some, ite_eq_left (any_isMarker_eq_true_iff.mpr hmem), hch]
      exact Or.inl ⟨List.cons_ne_nil _ _, rfl,
        by simp [hbuf, ChannelRec.recordApp, ChannelRec.msgs]⟩
    · rw [postInFlight_of_recorded hsrc_some,
        ite_eq_right (Bool.eq_false_iff.mp (any_isMarker_eq_false_iff.mpr hnotm)), hch,
        unmarker_cons_app]
      exact Or.inr ⟨preInFlight_eq_nil_of_recorded_of_notMem hsrc_some hnotm, rfl,
        by simp [hsv, ChannelRec.recordApp, ChannelRec.msgs]⟩

/-! ### Part 2: Ghost cut executions & causal permutation (`chandyLamport_consistent_cut`) -/

/-- Subsequence of `Pre`-snapshot application events along augmented trace `xl` from `S_aug`
(events whose actor had `snapState = none` when the event fired). -/
@[expose] def tracePreEvents [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → List (Event P S M)
  | [] => []
  | a :: xl =>
    let rest := tracePreEvents (sys.stepSnap S_aug a) xl
    match a with
    | .app e => if (S_aug.proc e.actor).snapState.isNone then e :: rest else rest
    | _ => rest

/-- Subsequence of `Post`-snapshot application events along augmented trace `xl` from `S_aug`
(events whose actor had `snapState.isSome` when the event fired). -/
@[expose] def tracePostEvents [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → List (Event P S M)
  | [] => []
  | a :: xl =>
    let rest := tracePostEvents (sys.stepSnap S_aug a) xl
    match a with
    | .app e => if (S_aug.proc e.actor).snapState.isSome then e :: rest else rest
    | _ => rest

private lemma valid_ofSnap {S_aug : SnapGlobalState P S M} (hinv : sys.SnapInv S_aug) :
    (ofSnap S_aug).Valid :=
  ⟨project_chan_eq_preInFlight_append_postInFlight S_aug,
   fun u v hun => postInFlight_eq_nil_of_unrecorded hun (hinv.unrecordedSrc u v hun).1⟩

private lemma cutTr_preserves_valid [DecidableEq P] {C₁ C₂ : CutState P S M}
    {st : CutStep P S M} (hv : C₁.Valid) (htr : CutTr sys C₁ st C₂) : C₂.Valid := by
  rcases hv with ⟨hchan₁, hunrec₁⟩
  cases st with
  | pre e =>
    rcases htr with ⟨⟨_, hstep⟩, hact_none, hsnap, hpost, _, hpre⟩
    refine ⟨fun u v => ?_, fun u v hu => hpost ▸ hunrec₁ u v (hsnap ▸ hu)⟩
    rw [hstep, GlobalState.applyEvent_chan, hchan₁ u v, (hpre u v).2, hpost]
    by_cases hp : e.popsFrom u v <;> rcases eq_or_ne u e.actor with rfl | hu <;>
      simp [List.tail_append_of_ne_nil, fun u => (hpre u v).1, hunrec₁ _ v hact_none, *]
  | cross p =>
    rcases htr with ⟨_, hC₂s, hsnap, hpre, hpost, _⟩
    refine ⟨fun u v => by rw [hC₂s, hpre, hpost, hchan₁], fun u v hu => ?_⟩
    rw [hpost]
    rcases eq_or_ne u p with rfl | hup <;> simp_all
  | post e =>
    rcases htr with ⟨⟨_, hstep⟩, hact_some, hsnap, hpre, hpost, _⟩
    refine ⟨fun u v => ?_, fun u v hu => ?_⟩
    · rw [hstep, GlobalState.applyEvent_chan, hchan₁ u v, hpre u v, hpost u v]
      cases C₁.preChan u v <;> by_cases hp : e.popsFrom u v <;> simp [hp, List.append_assoc]
    · rw [hsnap] at hu
      have hue : u ≠ e.actor := by
        rintro rfl
        simp [hu] at hact_some
      simp [hpost u v, hunrec₁ u v hu, hue]

/-! #### Mapping `sys.snapLts` transitions into `CutMTr` -/

private lemma pre_post_emit_marker [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {u v : P}
    (hinv : sys.SnapInv S₁)
    (hunrec : (S₁.proc u).snapState = none)
    (hrec₂ : (S₂.proc u).snapState.isSome = true)
    (hch : S₂.chan u v = if sys.graph.Adj u v then S₁.chan u v ++ [.marker] else S₁.chan u v) :
    preInFlight S₂ u v = preInFlight S₁ u v ∧
    postInFlight S₂ u v = postInFlight S₁ u v := by
  have hnotm := (hinv.unrecordedSrc u v hunrec).1
  rw [preInFlight_eq_unmarker_of_unrecorded hunrec hnotm, preInFlight_of_recorded hrec₂,
    postInFlight_eq_nil_of_unrecorded hunrec hnotm, postInFlight_of_recorded hrec₂, hch]
  by_cases hadj : sys.graph.Adj u v
  · simp [hadj, takeBeforeMarker_append_marker_of_notMem hnotm,
      dropAfterMarker_append_marker_of_notMem hnotm]
  · simp [hadj, (hinv.nonEdge u v hadj).1]

private lemma pre_post_pop_marker {P S M : Type*}
    {S₁ S₂ : SnapGlobalState P S M} {u v : P} {t_sd : List (WireMsg M)}
    (hu₁ : (S₁.proc u).snapState.isSome = true)
    (hu₂ : (S₂.proc u).snapState.isSome = true)
    (ht_sd : S₁.chan u v = .marker :: t_sd)
    (hch₂ : S₂.chan u v = t_sd)
    (hnotm_tail : .marker ∉ t_sd) :
    preInFlight S₂ u v = preInFlight S₁ u v ∧
    postInFlight S₂ u v = postInFlight S₁ u v :=
  ⟨by simp [preInFlight_eq_nil_of_recorded_of_notMem hu₂ (hch₂ ▸ hnotm_tail),
      preInFlight_of_recorded hu₁, ht_sd, takeBeforeMarker],
    by simp [postInFlight_of_recorded hu₂, postInFlight_of_recorded hu₁, hch₂, ht_sd,
      any_isMarker_eq_false_iff.mpr hnotm_tail, dropAfterMarker]⟩

private lemma pre_post_congr {P S M : Type*} {S₁ S₂ : SnapGlobalState P S M} {u v : P}
    (hproc : (S₂.proc u).snapState = (S₁.proc u).snapState)
    (hchan : S₂.chan u v = S₁.chan u v) :
    preInFlight S₂ u v = preInFlight S₁ u v ∧ postInFlight S₂ u v = postInFlight S₁ u v :=
  ⟨preInFlight_congr hproc hchan, postInFlight_congr hproc hchan⟩

private lemma ofSnap_step_initiate [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {p : P} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.initiateSnapshot p)) :
    CutTr sys (ofSnap S₁) (.cross p) (ofSnap (sys.stepSnap S₁ (.initiateSnapshot p))) := by
  have hen' : (S₁.proc p).snapState = none := hen
  let S₂ := sys.stepSnap S₁ (.initiateSnapshot p)
  have hboth : ∀ u v, preInFlight S₂ u v = preInFlight S₁ u v ∧
      postInFlight S₂ u v = postInFlight S₁ u v := by
    intro u v
    rcases eq_or_ne u p with rfl | hu
    · exact sys.pre_post_emit_marker hinv hen' (by simp [S₂, stepSnap, applyInitiate])
        (by simp [S₂, stepSnap, applyInitiate])
    · exact pre_post_congr (by simp [S₂, stepSnap, applyInitiate, hu])
        (by simp [S₂, stepSnap, applyInitiate, hu])
  refine ⟨hen', sys.snapTr_project ⟨hen, rfl⟩, ?_, funext fun u => funext fun v => (hboth u v).1,
    funext fun u => funext fun v => (hboth u v).2, ?_⟩
  · funext r
    by_cases hr : r = p <;> simp [ofSnap, stepSnap, applyInitiate, project, hr]
  · funext u v
    rcases eq_or_ne v p with rfl | hv
    · by_cases hadj : sys.graph.Adj u v <;>
        simp [ofSnap, stepSnap, applyInitiate, hen', hadj, ChannelRec.msgs]
    · simp [ofSnap, stepSnap, applyInitiate, hv]

private lemma ofSnap_step_recvMarker_none [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {src dest : P} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.recvMarker src dest))
    (hdest : (S₁.proc dest).snapState = none) :
    CutTr sys (ofSnap S₁) (.cross dest)
      (ofSnap (sys.stepSnap S₁ (.recvMarker src dest))) := by
  obtain ⟨_, hsrc_some, t_sd, ht_sd, hnotm_tail⟩ := sys.enabledSnap_recvMarker_spec hinv hen
  have hsrc_ne_dest : src ≠ dest := fun h => by simp [h, hdest] at hsrc_some
  let S₂ := sys.stepSnap S₁ (.recvMarker src dest)
  have hboth : ∀ u v, preInFlight S₂ u v = preInFlight S₁ u v ∧
      postInFlight S₂ u v = postInFlight S₁ u v := by
    intro u v
    rcases eq_or_ne u dest with rfl | hud
    · have hnp : ¬ (u = src ∧ v = u) := fun hp => hsrc_ne_dest hp.1.symm
      exact sys.pre_post_emit_marker hinv hdest
        (by simp [S₂, stepSnap, applyRecvMarker, hdest])
        (by simp [S₂, stepSnap, applyRecvMarker, hdest, hnp])
    · by_cases hsd : u = src ∧ v = dest
      · rcases hsd with ⟨rfl, rfl⟩
        exact pre_post_pop_marker hsrc_some
          (by simpa [S₂, stepSnap, applyRecvMarker, hdest, hud] using hsrc_some)
          ht_sd (by simp [S₂, stepSnap, applyRecvMarker, hdest, hud, ht_sd]) hnotm_tail
      · exact pre_post_congr (by simp [S₂, stepSnap, applyRecvMarker, hdest, hud])
          (by simp [S₂, stepSnap, applyRecvMarker, hdest, hud, hsd])
  refine ⟨hdest, sys.snapTr_project ⟨hen, rfl⟩, ?_, funext fun u => funext fun v => (hboth u v).1,
    funext fun u => funext fun v => (hboth u v).2, ?_⟩
  · funext r
    by_cases hr : r = dest <;> simp [ofSnap, stepSnap, applyRecvMarker, hdest, project, hr]
  · funext u v
    rcases eq_or_ne v dest with rfl | hv
    · by_cases h : u = src ∨ ¬ sys.graph.Adj u v <;>
        simp [ofSnap, stepSnap, applyRecvMarker, hdest, h, ChannelRec.msgs]
    · simp [ofSnap, stepSnap, applyRecvMarker, hdest, hv]

private lemma ofSnap_step_recvMarker_some [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {src dest : P} {s_d : S} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.recvMarker src dest))
    (hdest : (S₁.proc dest).snapState = some s_d) :
    ofSnap (sys.stepSnap S₁ (.recvMarker src dest)) = ofSnap S₁ := by
  obtain ⟨_, hsrc_some, t_sd, ht_sd, hnotm_tail⟩ := sys.enabledSnap_recvMarker_spec hinv hen
  let S₂ := sys.stepSnap S₁ (.recvMarker src dest)
  have hsnap_unch : ∀ x, (S₂.proc x).snapState = (S₁.proc x).snapState := fun x => by
    by_cases hx : x = dest <;> simp_all [S₂, stepSnap, applyRecvMarker]
  have hboth : ∀ u v, preInFlight S₂ u v = preInFlight S₁ u v ∧
      postInFlight S₂ u v = postInFlight S₁ u v := by
    intro u v
    by_cases hsd : u = src ∧ v = dest
    · rcases hsd with ⟨rfl, rfl⟩
      exact pre_post_pop_marker hsrc_some (by rw [hsnap_unch]; exact hsrc_some)
        ht_sd (by simp [S₂, stepSnap, applyRecvMarker, hdest, ht_sd]) hnotm_tail
    · exact pre_post_congr (hsnap_unch u)
        (by simp [S₂, stepSnap, applyRecvMarker, hdest, hsd])
  refine CutState.ext (sys.snapTr_project ⟨hen, rfl⟩) (funext hsnap_unch)
    (funext fun u => funext fun v => (hboth u v).1)
    (funext fun u => funext fun v => (hboth u v).2) ?_
  funext u v
  rcases eq_or_ne v dest with rfl | hv
  · by_cases hu : u = src <;>
      simp [ofSnap, stepSnap, applyRecvMarker, hdest, hu, ChannelRec.msgs]
  · simp [ofSnap, stepSnap, applyRecvMarker, hdest, hv]

/-! #### Channel evolution helpers for `.app e` transitions -/

private lemma preInFlight_pop_app {P S M : Type*} {S₁ S₂ : SnapGlobalState P S M}
    {u v : P} {msg : M} {ws : List (WireMsg M)}
    (hproc : (S₂.proc u).snapState = (S₁.proc u).snapState)
    (hch₁ : S₁.chan u v = .app msg :: ws) (hch₂ : S₂.chan u v = ws) :
    preInFlight S₂ u v = (preInFlight S₁ u v).tail := by
  simp only [preInFlight, hproc, hch₁, hch₂, List.any_cons, WireMsg.isMarker, Bool.false_or]
  cases ws.any WireMsg.isMarker
  · cases (S₁.proc u).snapState.isNone <;> simp
  · simp [takeBeforeMarker]

private lemma postInFlight_pop_app {P S M : Type*} {S₁ S₂ : SnapGlobalState P S M}
    {u v : P} {msg : M} {ws : List (WireMsg M)}
    (hproc : (S₂.proc u).snapState = (S₁.proc u).snapState)
    (hch₁ : S₁.chan u v = .app msg :: ws) (hch₂ : S₂.chan u v = ws) :
    postInFlight S₂ u v =
      if preInFlight S₁ u v = [] then (postInFlight S₁ u v).tail else postInFlight S₁ u v := by
  simp only [preInFlight, postInFlight, hproc, hch₁, hch₂, List.any_cons, WireMsg.isMarker,
    Bool.false_or]
  cases ws.any WireMsg.isMarker
  · cases (S₁.proc u).snapState.isNone <;> simp
  · simp [takeBeforeMarker, dropAfterMarker]

private lemma applyApp_proj_snap [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {e : Event P S M} (hen : sys.EnabledSnap S₁ (.app e)) :
    sys.lts.Tr (project S₁) e (project (sys.stepSnap S₁ (.app e))) ∧
    (ofSnap (S₁.applyApp e)).snapProc = (ofSnap S₁).snapProc :=
  ⟨sys.snapTr_project (a := .app e) ⟨hen, rfl⟩, funext (applyApp_snapState S₁ e)⟩

private lemma applyApp_pop_ws {S₁ : SnapGlobalState P S M} {e : Event P S M}
    (hen : sys.EnabledSnap S₁ (.app e)) {u v : P} (hp : e.popsFrom u v) :
    ∃ msg ws, S₁.chan u v = .app msg :: ws :=
  match e, hen, hp with
  | .recv _ _ msg _ _, hen, ⟨rfl, rfl⟩ => ⟨msg, List.head?_eq_some_iff.mp hen.2.1⟩

/-- Unified channel cut update for `u ≠ e.actor` shared by pre- and post-snapshot `.app` steps. -/
private lemma applyApp_prePost_of_ne [DecidableEq P] {S₁ : SnapGlobalState P S M}
    {e : Event P S M} (hen : sys.EnabledSnap S₁ (.app e)) {u v : P} (hu : u ≠ e.actor) :
    preInFlight (S₁.applyApp e) u v =
      (if e.popsFrom u v then (preInFlight S₁ u v).tail else preInFlight S₁ u v) ∧
    postInFlight (S₁.applyApp e) u v =
      if e.popsFrom u v ∧ preInFlight S₁ u v = [] then (postInFlight S₁ u v).tail
      else postInFlight S₁ u v := by
  have hu_snap := applyApp_snapState S₁ e u
  have hch₂ := applyApp_chan S₁ e u v
  by_cases hp : e.popsFrom u v
  · obtain ⟨msg, ws, hws⟩ := sys.applyApp_pop_ws hen hp
    have hch_eq : (S₁.applyApp e).chan u v = ws := by simp [hch₂, hu, hp, hws]
    simp only [hp, ↓reduceIte, true_and]
    exact ⟨preInFlight_pop_app hu_snap hws hch_eq, postInFlight_pop_app hu_snap hws hch_eq⟩
  · simp only [hp, ↓reduceIte, false_and]
    exact ⟨preInFlight_congr hu_snap (by simp [hch₂, hu, hp]),
      postInFlight_congr hu_snap (by simp [hch₂, hu, hp])⟩

private lemma ofSnap_step_app_pre [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {e : Event P S M} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.app e))
    (hact : (S₁.proc e.actor).snapState = none) :
    CutTr sys (ofSnap S₁) (.pre e) (ofSnap (sys.stepSnap S₁ (.app e))) := by
  obtain ⟨htr_proj, hsnap_eq⟩ := sys.applyApp_proj_snap hen
  change CutTr sys (ofSnap S₁) (.pre e) (ofSnap (S₁.applyApp e))
  have hpre_ne : ∀ u v, e.popsFrom u v → preInFlight S₁ u v ≠ [] := fun u v hp =>
    match e, hen, hact, hp with
    | .recv _ _ _ _ _, hen, hact, ⟨rfl, rfl⟩ =>
      let ⟨_, ht⟩ := sys.preRecv_pops_preInFlight hinv ⟨hen, rfl⟩ hact
      by simp [ht]
  have hrec_eq : (ofSnap (S₁.applyApp e)).recBuf = (ofSnap S₁).recBuf := by
    funext u v
    simp only [ofSnap, applyApp_snapState]
    cases e with
    | internal p _ _ => by_cases hv : v = p <;> simp [SnapGlobalState.applyApp, hv]
    | recv _ dest _ _ _ =>
      simp only [Event.actor] at hact
      by_cases hv : v = dest <;> simp [SnapGlobalState.applyApp, hv, hact]
  have hboth : ∀ u v,
      postInFlight (S₁.applyApp e) u v = postInFlight S₁ u v ∧
      preInFlight (S₁.applyApp e) u v =
        (if e.popsFrom u v then (preInFlight S₁ u v).tail else preInFlight S₁ u v) ++
          if u = e.actor then outgoingTo e.sent v else [] := by
    intro u v
    rcases eq_or_ne u e.actor with rfl | hu
    · have hu_snap := applyApp_snapState S₁ e e.actor
      have hch_act : (S₁.applyApp e).chan e.actor v =
          (if e.popsFrom e.actor v then (S₁.chan e.actor v).tail else S₁.chan e.actor v) ++
            (outgoingTo e.sent v).map WireMsg.app := by
        simpa using applyApp_chan S₁ e e.actor v
      have hnotm₁ := (hinv.unrecordedSrc _ v hact).1
      have hnotm₂ : .marker ∉ (S₁.applyApp e).chan e.actor v := by
        rw [hch_act]
        split_ifs <;> simp [marker_notMem_map_app, hnotm₁, mt List.mem_of_mem_tail hnotm₁]
      rw [postInFlight_eq_nil_of_unrecorded (hu_snap.trans hact) hnotm₂,
        postInFlight_eq_nil_of_unrecorded hact hnotm₁,
        preInFlight_eq_unmarker_of_unrecorded (hu_snap.trans hact) hnotm₂,
        preInFlight_eq_unmarker_of_unrecorded hact hnotm₁, hch_act]
      by_cases hp : e.popsFrom e.actor v
      · obtain ⟨msg, ws, hws⟩ := sys.applyApp_pop_ws hen hp
        simp [hp, hws]
      · simp [hp]
    · obtain ⟨hpre_u, hpost_u⟩ := sys.applyApp_prePost_of_ne hen hu
      have hnot_nil : ¬ (e.popsFrom u v ∧ preInFlight S₁ u v = []) := fun ⟨hp, hnil⟩ =>
        hpre_ne u v hp hnil
      rw [ite_eq_right hnot_nil] at hpost_u
      exact ⟨hpost_u, by simp [hu, hpre_u]⟩
  exact ⟨htr_proj, hact, hsnap_eq, funext fun u => funext fun v => (hboth u v).1, hrec_eq,
    fun u v => ⟨hpre_ne u v, (hboth u v).2⟩⟩

private lemma ofSnap_step_app_post [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {e : Event P S M} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.app e))
    (hact : (S₁.proc e.actor).snapState.isSome = true) :
    CutTr sys (ofSnap S₁) (.post e) (ofSnap (sys.stepSnap S₁ (.app e))) := by
  obtain ⟨htr_proj, hsnap_eq⟩ := sys.applyApp_proj_snap hen
  change CutTr sys (ofSnap S₁) (.post e) (ofSnap (S₁.applyApp e))
  have hboth : ∀ u v,
      preInFlight (S₁.applyApp e) u v =
        (if e.popsFrom u v then (preInFlight S₁ u v).tail else preInFlight S₁ u v) ∧
      postInFlight (S₁.applyApp e) u v =
        (if e.popsFrom u v ∧ preInFlight S₁ u v = [] then (postInFlight S₁ u v).tail
         else postInFlight S₁ u v) ++
          if u = e.actor then outgoingTo e.sent v else [] := by
    intro u v
    rcases eq_or_ne u e.actor with rfl | hu
    · have hu_snap := applyApp_snapState S₁ e e.actor
      have hu_some₂ : ((S₁.applyApp e).proc e.actor).snapState.isSome = true := hu_snap ▸ hact
      let base := if e.popsFrom e.actor v then (S₁.chan e.actor v).tail else S₁.chan e.actor v
      have hch_eq : (S₁.applyApp e).chan e.actor v =
          base ++ (outgoingTo e.sent v).map WireMsg.app := by
        simpa [base] using applyApp_chan S₁ e e.actor v
      have hbase_props :
          base.any WireMsg.isMarker = (S₁.chan e.actor v).any WireMsg.isMarker ∧
          unmarker base = (if e.popsFrom e.actor v then (unmarker (S₁.chan e.actor v)).tail
            else unmarker (S₁.chan e.actor v)) ∧
          takeBeforeMarker base = (if e.popsFrom e.actor v then
            (takeBeforeMarker (S₁.chan e.actor v)).tail else takeBeforeMarker (S₁.chan e.actor v)) ∧
          dropAfterMarker base = dropAfterMarker (S₁.chan e.actor v) := by
        by_cases hp : e.popsFrom e.actor v
        · obtain ⟨msg, ws, hws⟩ := sys.applyApp_pop_ws hen hp
          simp [base, hp, hws, WireMsg.isMarker, takeBeforeMarker, dropAfterMarker]
        · simp [base, hp]
      have hany₂ : ((S₁.applyApp e).chan e.actor v).any WireMsg.isMarker =
          (S₁.chan e.actor v).any WireMsg.isMarker := by
        rw [← hbase_props.1, hch_eq, Bool.eq_iff_iff, any_isMarker_eq_true_iff,
          any_isMarker_eq_true_iff]
        simp [marker_notMem_map_app]
      simp only [preInFlight_of_recorded hu_some₂, preInFlight_of_recorded hact,
        postInFlight_of_recorded hu_some₂, postInFlight_of_recorded hact, hany₂, ↓reduceIte]
      cases hmk : (S₁.chan e.actor v).any WireMsg.isMarker
      · simp [hch_eq, hbase_props.2.1]
      · have hmem_base : .marker ∈ base :=
          any_isMarker_eq_true_iff.mp (hbase_props.1.trans hmk)
        have hnot_both : ¬ (e.popsFrom e.actor v ∧ takeBeforeMarker (S₁.chan e.actor v) = []) := by
          rintro ⟨hp, hnil⟩
          obtain ⟨msg, ws, hws⟩ := sys.applyApp_pop_ws hen hp
          simp [hws, takeBeforeMarker] at hnil
        simp [hch_eq, takeBeforeMarker_append_app_of_mem hmem_base,
          dropAfterMarker_append_app_of_mem hmem_base, hbase_props.2.2.1, hbase_props.2.2.2,
          hnot_both]
    · obtain ⟨hpre_u, hpost_u⟩ := sys.applyApp_prePost_of_ne hen hu
      exact ⟨hpre_u, by simp [hu, hpost_u]⟩
  refine ⟨htr_proj, hact, hsnap_eq, fun u v => (hboth u v).1, fun u v => (hboth u v).2, ?_⟩
  intro u v
  simp only [ofSnap, applyApp_snapState, Event.popsFrom]
  cases e with
  | internal p st' sent =>
    by_cases hv : v = p <;> simp [SnapGlobalState.applyApp, hv]
  | recv src dest msg st' sent =>
    simp only [Event.actor] at hact
    have hpost_rec := sys.postRecv_records_iff_preInFlight hinv ⟨hen, rfl⟩ hact
    by_cases hsd : u = src ∧ v = dest
    · rcases hsd with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hact]
      rcases hpost_rec with ⟨_, hhead_pre, hmsgs⟩ | ⟨heq_nil, _, hmsgs⟩
      · obtain ⟨t_p, ht_p⟩ := List.head?_eq_some_iff.mp hhead_pre
        simpa [stepSnap, ht_p] using hmsgs
      · simpa [stepSnap, heq_nil] using hmsgs
    · simp only [hsd, ↓reduceIte]
      rcases eq_or_ne v dest with rfl | hv
      · have hus : u ≠ src := fun h => hsd ⟨h, rfl⟩
        simp only [SnapGlobalState.applyApp, hact, hus, ↓reduceIte]
      · simp only [SnapGlobalState.applyApp, hv, ↓reduceIte]

/-! #### Adjacent inversion swaps in `CutMTr` -/

private lemma swap_cross_pre [DecidableEq P] {C₀ C₁ C₂ : CutState P S M}
    {p : P} {e : Event P S M}
    (htr₁ : CutTr sys C₀ (.cross p) C₁) (htr₂ : CutTr sys C₁ (.pre e) C₂) :
    ∃ C₁', CutTr sys C₀ (.pre e) C₁' ∧ CutTr sys C₁' (.cross p) C₂ := by
  rcases htr₁ with ⟨hp_none, hC₁s, hC₁snap, hC₁pre, hC₁post, hC₁rec⟩
  rcases htr₂ with ⟨htr_e, he_none, hC₂snap, hC₂post, hC₂rec, hC₂pre⟩
  rw [hC₁snap] at he_none
  have hep : e.actor ≠ p := by
    rintro h
    simp [h] at he_none
  have hC₀_e_none : C₀.snapProc e.actor = none := by simpa [hep] using he_none
  have hproc_p : C₂.s.proc p = C₀.s.proc p := by
    simp [htr_e.2, hC₁s, GlobalState.applyEvent_proc, hep.symm]
  let C₁' : CutState P S M :=
    { s := C₂.s
      snapProc := C₀.snapProc
      preChan := C₂.preChan
      postChan := C₀.postChan
      recBuf := C₀.recBuf }
  refine ⟨C₁', ?_, ?_⟩
  · refine ⟨hC₁s ▸ htr_e, hC₀_e_none, rfl, rfl, rfl, ?_⟩
    simpa [C₁', hC₁pre] using hC₂pre
  · refine ⟨hp_none, rfl, ?_, rfl, hC₂post.trans hC₁post, hC₂rec.trans hC₁rec⟩
    rw [hC₂snap, hC₁snap]
    funext r
    by_cases hr : r = p <;> simp [C₁', hr, hproc_p]

private lemma swap_post_cross [DecidableEq P] {C₀ C₁ C₂ : CutState P S M}
    {e : Event P S M} {q : P}
    (htr₁ : CutTr sys C₀ (.post e) C₁) (htr₂ : CutTr sys C₁ (.cross q) C₂) :
    ∃ C₁', CutTr sys C₀ (.cross q) C₁' ∧ CutTr sys C₁' (.post e) C₂ := by
  rcases htr₁ with ⟨htr_e, he_some, hC₁snap, hC₁pre, hC₁post, hC₁rec⟩
  rcases htr₂ with ⟨hq_none, hC₂s, hC₂snap, hC₂pre, hC₂post, hC₂rec⟩
  have hC₀_q_none : C₀.snapProc q = none := hC₁snap ▸ hq_none
  have heq : e.actor ≠ q := by
    rintro rfl
    simp [hC₀_q_none] at he_some
  have hproc_q : C₁.s.proc q = C₀.s.proc q := by
    simp [htr_e.2, GlobalState.applyEvent_proc, heq.symm]
  let C₁' : CutState P S M :=
    { s := C₀.s
      snapProc := C₂.snapProc
      preChan := C₀.preChan
      postChan := C₀.postChan
      recBuf := C₀.recBuf }
  refine ⟨C₁', ?_, ?_⟩
  · refine ⟨hC₀_q_none, rfl, ?_, rfl, rfl, rfl⟩
    rw [hC₂snap, hC₁snap]
    funext r
    by_cases hr : r = q <;> simp [hr, hproc_q]
  · refine ⟨hC₂s ▸ htr_e, ?_, rfl, hC₂pre ▸ hC₁pre, hC₂post ▸ hC₁post, hC₂rec ▸ hC₁rec⟩
    simp [C₁', hC₂snap, hC₁snap, heq, he_some]

private lemma swap_post_pre [DecidableEq P] {C₀ C₁ C₂ : CutState P S M}
    {e₁ e₂ : Event P S M} (hv₀ : C₀.Valid)
    (htr₁ : CutTr sys C₀ (.post e₁) C₁) (htr₂ : CutTr sys C₁ (.pre e₂) C₂) :
    ∃ C₁', CutTr sys C₀ (.pre e₂) C₁' ∧ CutTr sys C₁' (.post e₁) C₂ := by
  rcases htr₁ with ⟨htr_e₁, he₁_some, hC₁snap, hC₁pre, hC₁post, hC₁rec⟩
  rcases htr₂ with ⟨htr_e₂, he₂_none, hC₂snap, hC₂post, hC₂rec, hC₂pre⟩
  have hC₀_e₂_none : C₀.snapProc e₂.actor = none := hC₁snap ▸ he₂_none
  have hne : e₁.actor ≠ e₂.actor := by
    rintro h
    simp [h, hC₀_e₂_none] at he₁_some
  have hnot_both_pop : ∀ u v, ¬ (e₁.popsFrom u v ∧ e₂.popsFrom u v) := fun u v ⟨hp₁, hp₂⟩ =>
    hne ((e₁.popsFrom_dest hp₁).symm.trans (e₂.popsFrom_dest hp₂))
  have hpre_pop₂ : ∀ u v, e₂.popsFrom u v → C₀.preChan u v ≠ [] := fun u v hp₂ => by
    have hp₁ : ¬ e₁.popsFrom u v := fun hp₁ => hnot_both_pop u v ⟨hp₁, hp₂⟩
    simpa [hC₁pre u v, hp₁] using (hC₂pre u v).1 hp₂
  have hs_pop₂ : e₂.popsFrom e₁.actor e₂.actor → C₀.s.chan e₁.actor e₂.actor ≠ [] := fun hp₂ => by
    rw [hv₀.1]
    exact List.append_ne_nil_of_left_ne_nil (hpre_pop₂ _ _ hp₂) _
  obtain ⟨s₁', htr_e₂', htr_e₁'⟩ := sys.tr_comm_of_ne htr_e₁ htr_e₂ hne hs_pop₂
  have hpre_pop₁_from_q : ∀ v, e₁.popsFrom e₂.actor v → C₀.preChan e₂.actor v ≠ [] :=
    fun v hp₁ => by
      simpa [hv₀.1, hv₀.2 e₂.actor v hC₀_e₂_none] using sys.enabled_pop_nonempty htr_e₁.1 hp₁
  let C₁' : CutState P S M :=
    { s := s₁'
      snapProc := C₀.snapProc
      preChan u v :=
        (if e₂.popsFrom u v then (C₀.preChan u v).tail else C₀.preChan u v) ++
          if u = e₂.actor then outgoingTo e₂.sent v else []
      postChan := C₀.postChan
      recBuf := C₀.recBuf }
  refine ⟨C₁', ?_, ?_⟩
  · exact ⟨htr_e₂', hC₀_e₂_none, rfl, rfl, rfl, fun u v => ⟨hpre_pop₂ u v, rfl⟩⟩
  · have hmatch : ∀ (xs ys buf : List M), xs.head? = ys.head? →
        (match xs with | [] => buf | msg :: _ => buf ++ [msg]) =
          (match ys with | [] => buf | msg :: _ => buf ++ [msg]) := by
      rintro (_ | _) (_ | _) _ h <;> simp_all
    have hpre_shape : ∀ u v, e₁.popsFrom u v →
        ¬ e₂.popsFrom u v ∧
        (C₁'.preChan u v).tail =
          (C₀.preChan u v).tail ++ (if u = e₂.actor then outgoingTo e₂.sent v else []) ∧
        (C₁'.preChan u v = [] ↔ C₀.preChan u v = []) ∧
        (C₁'.preChan u v).head? = (C₀.preChan u v).head? := by
      intro u v hp₁
      have hp₂ : ¬ e₂.popsFrom u v := fun hp₂ => hnot_both_pop u v ⟨hp₁, hp₂⟩
      rcases eq_or_ne u e₂.actor with rfl | hu₂
      · obtain ⟨h, t, hht⟩ := List.exists_cons_of_ne_nil (hpre_pop₁_from_q v hp₁)
        simp [C₁', hp₂, hht]
      · simp [C₁', hp₂, hu₂]
    refine ⟨htr_e₁', he₁_some, hC₂snap.trans hC₁snap, ?_, ?_, ?_⟩
    · intro u v
      rw [(hC₂pre u v).2, hC₁pre u v]
      by_cases hp₁ : e₁.popsFrom u v
      · obtain ⟨hp₂, htail, _, _⟩ := hpre_shape u v hp₁
        simp [hp₁, hp₂, htail]
      · simp [C₁', hp₁]
    · intro u v
      rw [hC₂post, hC₁post u v]
      by_cases hp₁ : e₁.popsFrom u v
      · simp [C₁', hp₁, (hpre_shape u v hp₁).2.2.1]
      · simp [C₁', hp₁]
    · intro u v
      rw [hC₂rec, hC₁rec u v]
      by_cases hp₁ : e₁.popsFrom u v
      · simp only [hp₁, ↓reduceIte]
        exact hmatch _ _ _ (hpre_shape u v hp₁).2.2.2.symm
      · simp [C₁', hp₁]

/-! #### Generic bubble push in `CutMTr` and ordered decomposition -/

private lemma cutMTr_push_right [DecidableEq P] {α : Type*} {P_inv : CutState P S M → Prop}
    {f : α → CutStep P S M} {st : CutStep P S M}
    (hinv_step : ∀ {C₁ C₂ a}, P_inv C₁ → CutTr sys C₁ (f a) C₂ → P_inv C₂)
    (hswap : ∀ {C₀ C₁ C₂ a}, P_inv C₀ → CutTr sys C₀ st C₁ → CutTr sys C₁ (f a) C₂ →
      ∃ C₁', CutTr sys C₀ (f a) C₁' ∧ CutTr sys C₁' st C₂)
    {C₀ C₁ C₂ : CutState P S M} {xs : List α} (hp : P_inv C₀)
    (htr : CutTr sys C₀ st C₁) (hmtr : CutMTr sys C₁ (xs.map f) C₂) :
    ∃ C₁', CutMTr sys C₀ (xs.map f) C₁' ∧ CutTr sys C₁' st C₂ := by
  induction xs generalizing C₀ C₁ with
  | nil =>
    cases hmtr
    exact ⟨C₀, .refl, htr⟩
  | cons x xs ih =>
    obtain _ | ⟨hstep, hrest⟩ := hmtr
    obtain ⟨Cm, hstep', hst'⟩ := hswap hp htr hstep
    obtain ⟨C₁', hmtr', hst_end⟩ := ih (hinv_step hp hstep') hst' hrest
    exact ⟨C₁', .stepL hstep' hmtr', hst_end⟩

private lemma snapMTr_ordered_cutMTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_end : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hinv : sys.SnapInv S_init) (hmtr : sys.snapLts.MTr S_init xl S_end) :
    ∃ (crossProcs : List P) (C₁ C₂ : CutState P S M),
      CutMTr sys (ofSnap S_init) ((sys.tracePreEvents S_init xl).map CutStep.pre) C₁ ∧
      CutMTr sys C₁ (crossProcs.map CutStep.cross) C₂ ∧
      CutMTr sys C₂ ((sys.tracePostEvents S_init xl).map CutStep.post) (ofSnap S_end) ∧
      (sys.tracePreEvents S_init xl ++ sys.tracePostEvents S_init xl).Perm (eraseTrace xl) := by
  induction hmtr with
  | refl =>
    exact ⟨[], _, _, .refl, .refl, .refl, List.Perm.refl []⟩
  | @stepL S₀ a S₁ rest S_end htr hrest ih =>
    have hinv₁ : sys.SnapInv S₁ := sys.snapInv_tr S₀ a S₁ htr hinv
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨ps, C₁, C₂, hpre_m, hcross_m, hpost_m, hperm⟩ := ih hinv₁
    cases a with
    | stutter =>
      exact ⟨ps, C₁, C₂, hpre_m, hcross_m, hpost_m, hperm⟩
    | initiateSnapshot p =>
      obtain ⟨C₁', hpre_m', hcross_step⟩ :=
        sys.cutMTr_push_right (P_inv := fun _ => True) (fun _ _ => trivial)
          (fun _ => sys.swap_cross_pre) trivial (sys.ofSnap_step_initiate hinv hen) hpre_m
      exact ⟨p :: ps, C₁', C₂, hpre_m', .stepL hcross_step hcross_m, hpost_m, hperm⟩
    | recvMarker src dest =>
      cases hdest : (S₀.proc dest).snapState with
      | none =>
        obtain ⟨C₁', hpre_m', hcross_step⟩ :=
          sys.cutMTr_push_right (P_inv := fun _ => True) (fun _ _ => trivial)
            (fun _ => sys.swap_cross_pre) trivial
            (sys.ofSnap_step_recvMarker_none hinv hen hdest) hpre_m
        exact ⟨dest :: ps, C₁', C₂, hpre_m', .stepL hcross_step hcross_m, hpost_m, hperm⟩
      | some s_d =>
        exact ⟨ps, C₁, C₂, sys.ofSnap_step_recvMarker_some hinv hen hdest ▸ hpre_m, hcross_m,
          hpost_m, hperm⟩
    | app e =>
      cases hact : (S₀.proc e.actor).snapState with
      | none =>
        simp only [tracePreEvents, tracePostEvents, hact, Option.isNone_none, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, eraseTrace, List.filterMap_cons,
          SnapEvent.toAppEvent]
        exact ⟨ps, C₁, C₂, .stepL (sys.ofSnap_step_app_pre hinv hen hact) hpre_m, hcross_m,
          hpost_m, hperm.cons e⟩
      | some s_p =>
        have hact_some : (S₀.proc e.actor).snapState.isSome = true := by simp [hact]
        have hact_none : (S₀.proc e.actor).snapState.isNone = false := by simp [hact]
        obtain ⟨C₁', hpre_m', hpost₁⟩ :=
          sys.cutMTr_push_right (P_inv := CutState.Valid)
            (fun hv h => sys.cutTr_preserves_valid hv h)
            (fun hv => sys.swap_post_pre hv)
            (sys.valid_ofSnap hinv) (sys.ofSnap_step_app_post hinv hen hact_some) hpre_m
        obtain ⟨C₂', hcross_m', hpost₂⟩ :=
          sys.cutMTr_push_right (P_inv := fun _ => True) (fun _ _ => trivial)
            (fun _ => sys.swap_post_cross) trivial hpost₁ hcross_m
        simp only [tracePreEvents, tracePostEvents, hact_none, Bool.false_eq_true, ↓reduceIte,
          hact_some, eraseTrace, List.filterMap_cons, SnapEvent.toAppEvent]
        exact ⟨ps, C₁', C₂', hpre_m', hcross_m', .stepL hpost₂ hpost_m,
          List.perm_middle.trans (hperm.cons e)⟩

/-! #### Identifying the boundary state `C₁.s = extractSnapshot S_final` -/

private lemma cutMTr_pre_props [DecidableEq P] {C₀ C₁ : CutState P S M}
    {es : List (Event P S M)} (hmtr : CutMTr sys C₀ (es.map CutStep.pre) C₁) :
    sys.lts.MTr C₀.s es C₁.s ∧
    C₁.snapProc = C₀.snapProc ∧
    C₁.postChan = C₀.postChan ∧
    C₁.recBuf = C₀.recBuf := by
  induction es generalizing C₀ with
  | nil =>
    cases hmtr
    exact ⟨.refl, rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain _ | ⟨htr, hrest⟩ := hmtr
    obtain ⟨hmtr', hsnap, hpost, hrec⟩ := ih hrest
    exact ⟨.stepL htr.1 hmtr', hsnap.trans htr.2.2.1, hpost.trans htr.2.2.2.1,
      hrec.trans htr.2.2.2.2.1⟩

private lemma cutMTr_cross_props [DecidableEq P] {C₁ C₂ : CutState P S M}
    {ps : List P} (hmtr : CutMTr sys C₁ (ps.map CutStep.cross) C₂) :
    C₂.s = C₁.s ∧
    C₂.preChan = C₁.preChan ∧
    C₂.postChan = C₁.postChan ∧
    C₂.recBuf = C₁.recBuf ∧
    ∀ p, C₁.snapProc p = none → ∀ s_p, C₂.snapProc p = some s_p → C₁.s.proc p = s_p := by
  suffices ∀ (qs : List P) (C : CutState P S M), CutMTr sys C (qs.map CutStep.cross) C₂ →
      C₂.s = C.s ∧ C₂.preChan = C.preChan ∧ C₂.postChan = C.postChan ∧
      C₂.recBuf = C.recBuf ∧ ∀ p, C₂.snapProc p = C.snapProc p ∨
        (C.snapProc p = none ∧ C₂.snapProc p = some (C.s.proc p)) by
    obtain ⟨hs, hpre, hpost, hrec, hsnap⟩ := this ps C₁ hmtr
    refine ⟨hs, hpre, hpost, hrec, fun p hnone s_p hsome => ?_⟩
    rcases hsnap p with heq | ⟨_, heq⟩
    · simp [heq, hnone] at hsome
    · exact Option.some.inj (heq.symm.trans hsome)
  intro qs
  induction qs with
  | nil =>
    rintro C ⟨⟩
    exact ⟨rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩
  | cons q qs ih =>
    rintro C (_ | ⟨⟨hq_none, hCms, hCmsnap, hCmpre, hCmpost, hCmrec⟩, hrest⟩)
    obtain ⟨hs, hpre, hpost, hrec, hsnap⟩ := ih _ hrest
    refine ⟨hs.trans hCms, hpre.trans hCmpre, hpost.trans hCmpost, hrec.trans hCmrec, fun p => ?_⟩
    rcases eq_or_ne p q with rfl | hpq
    · rcases hsnap p with heq | ⟨hnone, _⟩
      · exact Or.inr ⟨hq_none, by simpa [hCmsnap] using heq⟩
      · simp [hCmsnap] at hnone
    · simpa [hCms, hCmsnap, hpq] using hsnap p

private lemma cutMTr_post_props [DecidableEq P] {C₂ C₃ : CutState P S M}
    {es : List (Event P S M)} (hmtr : CutMTr sys C₂ (es.map CutStep.post) C₃) :
    sys.lts.MTr C₂.s es C₃.s ∧
    C₃.snapProc = C₂.snapProc ∧
    ∀ u v, C₃.recBuf u v ++ C₃.preChan u v = C₂.recBuf u v ++ C₂.preChan u v := by
  induction es generalizing C₂ with
  | nil =>
    cases hmtr
    exact ⟨.refl, rfl, fun _ _ => rfl⟩
  | cons e es ih =>
    obtain _ | ⟨⟨htr_e, _, hsnap₁, hpre₁, _, hrec₁⟩, hrest⟩ := hmtr
    obtain ⟨hmtr', hsnap₂, hbuf₂⟩ := ih hrest
    refine ⟨.stepL htr_e hmtr', hsnap₂.trans hsnap₁, fun u v => ?_⟩
    rw [hbuf₂ u v, hrec₁ u v, hpre₁ u v]
    cases C₂.preChan u v <;> by_cases hp : e.popsFrom u v <;> simp [hp, List.append_assoc]

private lemma cutMTr_preserves_valid [DecidableEq P] {C₁ C₂ : CutState P S M}
    {sts : List (CutStep P S M)} (hv : C₁.Valid) (hmtr : CutMTr sys C₁ sts C₂) : C₂.Valid := by
  induction hmtr with
  | refl => exact hv
  | stepL htr _ ih => exact ih (sys.cutTr_preserves_valid hv htr)

/-- **Chandy–Lamport explicit causal permutation theorem ([ChandyLamport1985], §4, Theorem 1,
pp. 72–73):** for any finite execution `S_init →*[xl] S_final` from a pre-snapshot state `S_init` to
a snapshot-complete state `S_final`, executing all pre-snapshot events (`tracePreEvents S_init xl`)
from `project S_init` reaches `extractSnapshot S_final` in `sys.lts`, executing all post-snapshot
events (`tracePostEvents S_init xl`) from `extractSnapshot S_final` reaches `project S_final` in
`sys.lts`, and `tracePreEvents S_init xl ++ tracePostEvents S_init xl` is a permutation of
`eraseTrace xl` (any prefix before `S_init` and suffix after `S_final` compose unchanged via
`LTS.MTr.comp`). -/
theorem chandyLamport_perm_mTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_final : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init)
    (hmtr : sys.snapLts.MTr S_init xl S_final)
    (hcomp : IsSnapshotComplete S_final) :
    sys.lts.MTr (project S_init) (sys.tracePreEvents S_init xl) (extractSnapshot S_final) ∧
    sys.lts.MTr (extractSnapshot S_final) (sys.tracePostEvents S_init xl) (project S_final) ∧
    (sys.tracePreEvents S_init xl ++ sys.tracePostEvents S_init xl).Perm (eraseTrace xl) := by
  have hinv₀ : sys.SnapInv S_init := sys.snapInv_of_isPreSnapshot hpre
  have hinv_f : sys.SnapInv S_final := sys.snapInv_mTr hpre hmtr
  obtain ⟨ps, C₁, C₂, hpre_m, hcross_m, hpost_m, hperm⟩ := sys.snapMTr_ordered_cutMTr hinv₀ hmtr
  have hv₁ : C₁.Valid := sys.cutMTr_preserves_valid (sys.valid_ofSnap hinv₀) hpre_m
  obtain ⟨hmtr_pre, hC₁_snap, hC₁_post, hC₁_rec⟩ := sys.cutMTr_pre_props hpre_m
  obtain ⟨hC₂_s, hC₂_pre, _, hC₂_rec, hC₁_proc_eq⟩ := sys.cutMTr_cross_props hcross_m
  obtain ⟨hmtr_post, hCf_snap, hbuf_inv⟩ := sys.cutMTr_post_props hpost_m
  have hC₁_eq : C₁.s = extractSnapshot S_final := by
    apply GlobalState.ext
    · funext p
      obtain ⟨s_p, hs_p⟩ := Option.isSome_iff_exists.mp (hcomp.1 p)
      rw [hC₁_proc_eq p (hC₁_snap ▸ hpre.1 p) s_p (hCf_snap ▸ hs_p)]
      simp [extractSnapshot, hs_p]
    · funext u v
      have hC₁_chan : C₁.s.chan u v = C₁.preChan u v := by
        simp [hv₁.1 u v, hC₁_post, ofSnap,
          postInFlight_eq_nil_of_unrecorded (hpre.1 u) (hpre.2.1 u v)]
      have hCf_pre : preInFlight S_final u v = [] :=
        preInFlight_eq_nil_of_recorded_of_notMem (hcomp.1 u)
          (sys.isSnapshotComplete_no_markers hinv_f hcomp u v)
      simpa [extractSnapshot, ofSnap, hCf_pre, hcomp.1 v, hC₂_rec, hC₁_rec, hpre.1 v, hC₂_pre,
        ← hC₁_chan] using (hbuf_inv u v).symm
  rw [← hC₁_eq]
  exact ⟨hmtr_pre, hC₂_s ▸ hmtr_post, hperm⟩

/-- **Chandy–Lamport consistent-cut reachability theorem ([ChandyLamport1985], §4, Theorem 1,
p. 72):** if a finite augmented execution starts before any snapshot action (`IsPreSnapshot S_init`)
and ends at a state where the global snapshot is complete (`IsSnapshotComplete S_final`), then in
the underlying FIFO system `sys.lts`, the assembled snapshot `S* = extractSnapshot S_final` is
reachable from `project S_init` and `project S_final` is reachable from `S*`. -/
theorem chandyLamport_consistent_cut [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_final : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init)
    (hmtr : sys.snapLts.MTr S_init xl S_final)
    (hcomp : IsSnapshotComplete S_final) :
    sys.lts.CanReach (project S_init) (extractSnapshot S_final) ∧
    sys.lts.CanReach (extractSnapshot S_final) (project S_final) :=
  let ⟨h₁, h₂, _⟩ := sys.chandyLamport_perm_mTr hpre hmtr hcomp
  ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

/-! ### Part 3: Stable-property detection corollary -/

/-- **Stable-property detection (`stablePred_transfer`, [ChandyLamport1985], §5, pp. 74–75):** for
every stable global predicate `Φ` of `sys`, if `Φ` holds in the recorded snapshot
`extractSnapshot S_final`, then `Φ` holds in the actual physical state `project S_final` once the
snapshot finishes; contrapositively (matching `y(S_ι) → definite` on p. 74), if `Φ` fails in
`extractSnapshot S_final`, then `Φ` had not yet become true at `project S_init`. -/
theorem stablePred_transfer [DecidableEq P] [DecidableRel sys.graph.Adj]
    {Φ : GlobalState P S M → Prop} (hΦ : IsStablePred sys Φ)
    {S_init S_final : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init)
    (hmtr : sys.snapLts.MTr S_init xl S_final)
    (hcomp : IsSnapshotComplete S_final) :
    (Φ (extractSnapshot S_final) → Φ (project S_final)) ∧
    (¬ Φ (extractSnapshot S_final) → ¬ Φ (project S_init)) :=
  let ⟨hr₁, hr₂⟩ := sys.chandyLamport_consistent_cut hpre hmtr hcomp
  ⟨hΦ.canReach hr₂, hΦ.not_of_canReach hr₁⟩

end System

end Cslib.Distributed.ChandyLamport
