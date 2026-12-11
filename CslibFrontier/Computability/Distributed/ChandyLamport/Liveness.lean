/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.Distributed.AsyncNet
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Chandy–Lamport Snapshot Completion Liveness and Fair Schedulers

This module establishes snapshot completion liveness for the Chandy–Lamport global snapshot
algorithm ([ChandyLamport1985], §3.3, p. 71): under weak FIFO channel delivery fairness
(`FairChannels`) on any finite strongly connected communication graph (and in particular on the
complete network `⊤`) with at least one process recording a snapshot, every process eventually
records its local state and every incoming channel recorder reaches `.done` permanently
(`snapshot_liveness`, `snapshot_liveness_complete`). It also constructs fair infinite executions
for every input-enabled system (`System.InputEnabled.exists_fair_snapOmegaExecution`).

## Main definitions

* `Cslib.Distributed.ChandyLamport.SnapEvent.deliversOn`,
  `Cslib.Distributed.ChandyLamport.FairChannels`: weak FIFO channel delivery fairness on infinite
  executions.
* `Cslib.Distributed.ChandyLamport.StronglyConnected`: strong connectivity of a `Digraph P`.
* `Cslib.Distributed.ChandyLamport.System.InputEnabled`: non-blocking receive assumption ensuring
  fair executions exist.

## Main results

* `Cslib.Distributed.ChandyLamport.System.snapState_stable_tr`,
  `Cslib.Distributed.ChandyLamport.System.chanRec_done_stable_tr`: write-once stability of recorded
  process states and finalized channel recorders.
* `Cslib.Distributed.ChandyLamport.System.snapshot_liveness`,
  `Cslib.Distributed.ChandyLamport.System.snapshot_liveness_complete`: eventual snapshot completion
  under fair FIFO channel delivery on strongly connected (and complete) networks.
* `Cslib.Distributed.ChandyLamport.System.InputEnabled.exists_fair_snapOmegaExecution`: every
  well-formed state of an input-enabled system extends to a fair infinite execution.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib Cslib.ωSequence

/-! ### Fair FIFO channel delivery & graph connectivity -/

/-- Whether augmented event `a` delivers the head message (application payload or `.marker`) on
channel `(src, dest)`. -/
@[expose] def SnapEvent.deliversOn {P S M : Type*} (a : SnapEvent P S M) (src dest : P) : Prop :=
  match a with
  | .app (.recv u v _ _ _) => u = src ∧ v = dest
  | .recvMarker u v => u = src ∧ v = dest
  | _ => False

instance instDecidableDeliversOn {P S M : Type*} [DecidableEq P]
    (a : SnapEvent P S M) (src dest : P) : Decidable (a.deliversOn src dest) :=
  match a with
  | .app (.recv _ _ _ _ _) => inferInstanceAs (Decidable (_ ∧ _))
  | .recvMarker _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .app (.internal _ _ _) | .initiateSnapshot _ | .stutter => isFalse id

/-- Weak FIFO channel delivery fairness: whenever channel `(src, dest)` is non-empty at step `k`,
some step `j ≥ k` delivers from the head of `(src, dest)`. -/
@[expose] def FairChannels {P S M : Type*}
    (ss : ωSequence (SnapGlobalState P S M)) (xs : ωSequence (SnapEvent P S M)) : Prop :=
  ∀ src dest k, (ss k).chan src dest ≠ [] → ∃ j, k ≤ j ∧ (xs j).deliversOn src dest

/-- A directed communication graph `G` is strongly connected if every vertex `v` is reachable from
every vertex `u` by a directed path (`Relation.ReflTransGen G.Adj u v`). -/
@[expose] def StronglyConnected {P : Type*} (G : Digraph P) : Prop :=
  ∀ u v : P, Relation.ReflTransGen G.Adj u v

/-- The complete directed graph `⊤` is strongly connected. -/
theorem stronglyConnected_top (P : Type*) : StronglyConnected (⊤ : Digraph P) :=
  fun _ _ => Relation.ReflTransGen.single trivial

namespace System

variable {P S M : Type*} (sys : System P S M)

/-! #### Monotonicity of recorded process states and completed channel recorders -/

/-- Once process `p` records `snapState = some s_p`, every subsequent transition of `sys.snapLts`
preserves `snapState = some s_p` (write-once local snapshot). -/
theorem snapState_stable_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {p : P} {s_p : S}
    (htr : sys.snapLts.Tr S₁ a S₂) (hs : (S₁.proc p).snapState = some s_p) :
    (S₂.proc p).snapState = some s_p := by
  obtain ⟨hen, rfl⟩ := htr
  cases a with
  | stutter => exact hs
  | app e => exact (applyApp_snapState S₁ e p).trans hs
  | initiateSnapshot q =>
    have hpq : p ≠ q := by
      rintro rfl
      rw [hen] at hs
      cases hs
    simp [stepSnap, applyInitiate, hpq, hs]
  | recvMarker src dest =>
    simp only [stepSnap, applyRecvMarker]
    rcases eq_or_ne p dest with rfl | hpd
    · simp [hs]
    · split <;> simp [hpd, hs]

private theorem snapState_isSome_omega [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) {p : P} {k j : ℕ} (hkj : k ≤ j)
    (hs : ((ss k).proc p).snapState.isSome = true) :
    ((ss j).proc p).snapState.isSome = true :=
  let ⟨_, hs_p⟩ := Option.isSome_iff_exists.mp hs
  by simp [omega_persist_of_not_serves (Done := fun _ => False)
    (fun htr h _ => sys.snapState_stable_tr htr h) hexec hkj hs_p fun _ _ _ => id]

/-- Once process `p` has recorded (`snapState.isSome`) and finalized incoming recorder
`chanRec q = .done saved`, every subsequent transition of `sys.snapLts` preserves `.done saved`. -/
theorem chanRec_done_stable_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {q p : P} {saved : List M}
    (htr : sys.snapLts.Tr S₁ a S₂)
    (hs : ((S₁.proc p).snapState).isSome = true)
    (hd : (S₁.proc p).chanRec q = .done saved) :
    (S₂.proc p).chanRec q = .done saved := by
  obtain ⟨hen, rfl⟩ := htr
  cases a with
  | stutter => exact hd
  | app e =>
    simp only [stepSnap]
    cases e with
    | internal r st' sent =>
      rcases eq_or_ne p r with rfl | hpr <;> simp_all [SnapGlobalState.applyApp]
    | recv src dest msg st' sent =>
      rcases eq_or_ne p dest with rfl | hpd <;> rcases eq_or_ne q src with rfl | hqs <;>
        simp_all [SnapGlobalState.applyApp, ChannelRec.recordApp]
  | initiateSnapshot r =>
    have hpr : p ≠ r := by
      rintro rfl
      rw [hen] at hs
      simp at hs
    simp [stepSnap, applyInitiate, hpr, hd]
  | recvMarker src dest =>
    simp only [stepSnap, applyRecvMarker]
    rcases eq_or_ne p dest with rfl | hpd
    · obtain ⟨s_p, hs_p⟩ := Option.isSome_iff_exists.mp hs
      rcases eq_or_ne q src with rfl | hqs <;> simp_all [ChannelRec.msgs]
    · split <;> simp [hpd, hd]

private theorem chanRec_isDone_omega [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) {q p : P} {k j : ℕ} (hkj : k ≤ j)
    (hs : ((ss k).proc p).snapState.isSome = true)
    (hd : (((ss k).proc p).chanRec q).isDone = true) :
    (((ss j).proc p).chanRec q).isDone = true := by
  obtain ⟨saved, hsaved⟩ : ∃ saved, ((ss k).proc p).chanRec q = .done saved := by
    cases h : ((ss k).proc p).chanRec q <;> simp_all [ChannelRec.isDone]
  suffices ((ss j).proc p).chanRec q = .done saved by simp [this, ChannelRec.isDone]
  induction hkj with
  | refl => exact hsaved
  | step hle ih =>
    exact sys.chanRec_done_stable_tr (hexec _) (sys.snapState_isSome_omega hexec hle hs) ih

/-! #### FIFO progress of `.marker` along a single edge -/

/-- Unified FIFO channel step equation: each step pops channel `(q, p)` iff `a.deliversOn q p`,
and appends zero or more newly sent messages at the tail. -/
private lemma chan_step_eq_append [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {q p : P}
    (htr : sys.snapLts.Tr S₁ a S₂) :
    ∃ extra, S₂.chan q p =
      (if a.deliversOn q p then (S₁.chan q p).tail else S₁.chan q p) ++ extra := by
  obtain ⟨_, rfl⟩ := htr
  cases a with
  | stutter => exact ⟨[], by simp [stepSnap, SnapEvent.deliversOn]⟩
  | initiateSnapshot r =>
    refine ⟨if q = r ∧ sys.graph.Adj r p then [.marker] else [], ?_⟩
    by_cases h : q = r ∧ sys.graph.Adj r p <;>
      simp [stepSnap, applyInitiate, SnapEvent.deliversOn, h]
  | recvMarker src dest =>
    have hiff : (src = q ∧ dest = p) ↔ (q = src ∧ p = dest) := by
      constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    simp only [stepSnap, applyRecvMarker, SnapEvent.deliversOn, hiff]
    cases (S₁.proc dest).snapState
    · refine ⟨if q = dest ∧ sys.graph.Adj dest p then [.marker] else [], ?_⟩
      by_cases h : q = dest ∧ sys.graph.Adj dest p <;> simp [h]
    · exact ⟨[], by simp⟩
  | app e =>
    refine ⟨if q = e.actor then (outgoingTo e.sent p).map WireMsg.app else [], ?_⟩
    rw [stepSnap, applyApp_chan]
    have hiff : e.popsFrom q p ↔ (SnapEvent.app e).deliversOn q p := by
      cases e with
      | internal _ _ _ => rfl
      | recv _ _ _ _ _ =>
        simp only [Event.popsFrom, SnapEvent.deliversOn]
        constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    simp [hiff]

private lemma chan_prefix_until_delivery [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) {q p : P} {k d : ℕ}
    (hnone : ∀ i < d, ¬ (xs (k + i)).deliversOn q p) :
    ∃ extra, (ss (k + d)).chan q p = (ss k).chan q p ++ extra := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨ex₁, hex₁⟩ := ih fun i hi => hnone i (Nat.lt_succ_of_lt hi)
    obtain ⟨ex₂, hex₂⟩ := sys.chan_step_eq_append (q := q) (p := p) (hexec (k + d))
    simp only [hnone d (Nat.lt_succ_self d), ↓reduceIte] at hex₂
    exact ⟨ex₁ ++ ex₂, by rw [Nat.add_succ, hex₂, hex₁, List.append_assoc]⟩

/-- Under channel fairness, a non-empty channel is eventually delivered from, and until then it
only grows at the back. -/
private lemma exists_delivery_prefix [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {q p : P} {k : ℕ} (hne : (ss k).chan q p ≠ []) :
    ∃ d extra, (xs (k + d)).deliversOn q p ∧ (ss (k + d)).chan q p = (ss k).chan q p ++ extra := by
  have hex_del : ∃ d, (xs (k + d)).deliversOn q p := by
    obtain ⟨j, hkj, hj⟩ := hfair q p k hne
    exact ⟨j - k, by rwa [Nat.add_sub_cancel' hkj]⟩
  obtain ⟨extra, hextra⟩ :=
    sys.chan_prefix_until_delivery hexec fun i hi => Nat.find_min hex_del hi
  exact ⟨_, extra, Nat.find_spec hex_del, hextra⟩

private lemma marker_eventually_delivered [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {q p : P} :
    ∀ n k (pre suf : List (WireMsg M)),
      pre.length = n →
      (ss k).chan q p = pre ++ .marker :: suf →
      ∃ j, k ≤ j ∧ ((ss j).proc p).snapState.isSome = true ∧
        (((ss j).proc p).chanRec q).isDone = true := by
  intro n
  induction n with
  | zero =>
    intro k pre suf hlen hch
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    obtain ⟨d, extra, hd_spec, hextra⟩ :=
      sys.exists_delivery_prefix hexec hfair (q := q) (p := p) (k := k) (by simp [hch])
    rw [hch, List.nil_append, List.cons_append] at hextra
    obtain ⟨hen, hstep⟩ := hexec (k + d)
    cases hxd : xs (k + d) with
    | stutter | initiateSnapshot _ =>
      rw [hxd] at hd_spec
      exact False.elim hd_spec
    | app e =>
      rw [hxd] at hd_spec hen
      cases e with
      | internal _ _ _ => exact False.elim hd_spec
      | recv u v msg _ _ =>
        rcases hd_spec with ⟨rfl, rfl⟩
        simpa [hextra] using hen.2.1
    | recvMarker u v =>
      rw [hxd] at hd_spec hstep
      rcases hd_spec with ⟨rfl, rfl⟩
      refine ⟨k + d + 1, by omega, ?_⟩
      rw [hstep]
      dsimp only [stepSnap, applyRecvMarker]
      cases ((ss (k + d)).proc v).snapState <;> simp [ChannelRec.isDone]
  | succ n ih =>
    rintro k (_ | ⟨w, pre'⟩) suf hlen hch
    · simp at hlen
    obtain ⟨d, ex₁, hd_spec, hex₁⟩ :=
      sys.exists_delivery_prefix hexec hfair (q := q) (p := p) (k := k) (by simp [hch])
    obtain ⟨ex₂, hex₂⟩ := sys.chan_step_eq_append (q := q) (p := p) (hexec (k + d))
    simp only [hd_spec, ↓reduceIte] at hex₂
    obtain ⟨j, hkj, hjs, hjd⟩ := ih (k + d + 1) pre' (suf ++ ex₁ ++ ex₂) (by simpa using hlen)
      (by
        rw [hex₂, hex₁, hch]
        simp)
    exact ⟨j, by omega, hjs, hjd⟩

private lemma edge_propagation [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {q p : P} (hadj : sys.graph.Adj q p) {k : ℕ}
    (hq : ((ss k).proc q).snapState.isSome = true) :
    ∃ j, k ≤ j ∧ ((ss j).proc p).snapState.isSome = true ∧
      (((ss j).proc p).chanRec q).isDone = true := by
  have hinv_k : sys.SnapInv (ss k) :=
    sys.snapInv_mTr hpre₀ (hexec.extract_mTr (Nat.zero_le k))
  rcases hinv_k.recordedSrc q p hq hadj with ⟨hmem, _⟩ | ⟨_, hp_some, ⟨sv, hsv⟩⟩
  · obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
    exact sys.marker_eventually_delivered hexec hfair pre.length k pre suf rfl hsplit
  · exact ⟨k, le_rfl, hp_some, by simp [hsv, ChannelRec.isDone]⟩

private lemma path_propagation [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {p₀ p : P} (hpath : Relation.ReflTransGen sys.graph.Adj p₀ p) {k₀ : ℕ}
    (hp₀ : ((ss k₀).proc p₀).snapState.isSome = true) :
    ∃ k, k₀ ≤ k ∧ ((ss k).proc p).snapState.isSome = true := by
  induction hpath with
  | refl => exact ⟨k₀, le_rfl, hp₀⟩
  | @tail u v _ hadj ih =>
    obtain ⟨k₁, hk₀₁, hu⟩ := ih
    obtain ⟨k₂, hk₁₂, hv, _⟩ := sys.edge_propagation hpre₀ hexec hfair hadj hu
    exact ⟨k₂, hk₀₁.trans hk₁₂, hv⟩

/-- **Chandy–Lamport snapshot completion liveness ([ChandyLamport1985], §3.3, p. 71):** on any
finite strongly connected communication graph, in any infinite execution starting from a
pre-snapshot state that satisfies weak FIFO channel delivery fairness (`FairChannels`, realizing
`(L1)` while atomic marker handling discharges `(L2)`) and in which at least one process records a
snapshot (`((ss k₀).proc p₀).snapState.isSome`), there exists a step `K` from which
`IsSnapshotComplete (ss k)` holds permanently (`∀ k ≥ K`). -/
theorem snapshot_liveness [Finite P] [DecidableEq P] [DecidableRel sys.graph.Adj]
    (hsc : StronglyConnected sys.graph)
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs)
    (hfair : FairChannels ss xs)
    {p₀ : P} {k₀ : ℕ} (hinit : ((ss k₀).proc p₀).snapState.isSome = true) :
    ∃ K, k₀ ≤ K ∧ ∀ k, K ≤ k → IsSnapshotComplete (ss k) := by
  cases nonempty_fintype P
  choose f_proc hf_proc using fun p => sys.path_propagation hpre₀ hexec hfair (hsc p₀ p) hinit
  let K₁ := max k₀ (Finset.univ.sup f_proc)
  have hK₁_all (p : P) : ((ss K₁).proc p).snapState.isSome = true :=
    sys.snapState_isSome_omega hexec
      ((Finset.le_sup (f := f_proc) (Finset.mem_univ p)).trans (le_max_right _ _)) (hf_proc p).2
  have hinv_K₁ : sys.SnapInv (ss K₁) :=
    sys.snapInv_mTr hpre₀ (hexec.extract_mTr (Nat.zero_le K₁))
  have hedge_ev : ∀ qp : P × P,
      ∃ j, K₁ ≤ j ∧ (((ss j).proc qp.2).chanRec qp.1).isDone = true := by
    rintro ⟨q, p⟩
    by_cases hadj : sys.graph.Adj q p
    · obtain ⟨j, hKj, _, hdone⟩ := sys.edge_propagation hpre₀ hexec hfair hadj (hK₁_all q)
      exact ⟨j, hKj, hdone⟩
    · have hdone := (hinv_K₁.nonEdge q p hadj).2 (hK₁_all p)
      exact ⟨K₁, le_rfl, by simp [hdone, ChannelRec.isDone]⟩
  choose f_edge hf_edge using hedge_ev
  let K := max K₁ ((Finset.univ : Finset (P × P)).sup f_edge)
  refine ⟨K, (le_max_left _ _).trans (le_max_left _ _), fun k hKk =>
    ⟨fun p => sys.snapState_isSome_omega hexec ((le_max_left _ _).trans hKk) (hK₁_all p),
     fun q p => ?_⟩⟩
  have hfj_le : f_edge (q, p) ≤ K :=
    (Finset.le_sup (f := f_edge) (Finset.mem_univ (q, p))).trans (le_max_right _ _)
  have hs_fj : ((ss (f_edge (q, p))).proc p).snapState.isSome = true :=
    sys.snapState_isSome_omega hexec (hf_edge (q, p)).1 (hK₁_all p)
  exact sys.chanRec_isDone_omega hexec (hfj_le.trans hKk) hs_fj (hf_edge (q, p)).2

/-- Specialization of `snapshot_liveness` to the complete directed network `sys.graph = ⊤`. -/
theorem snapshot_liveness_complete [Finite P] [DecidableEq P] [DecidableRel sys.graph.Adj]
    (htop : sys.graph = ⊤)
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs)
    (hfair : FairChannels ss xs)
    {p₀ : P} {k₀ : ℕ} (hinit : ((ss k₀).proc p₀).snapState.isSome = true) :
    ∃ K, k₀ ≤ K ∧ ∀ k, K ≤ k → IsSnapshotComplete (ss k) :=
  sys.snapshot_liveness (htop ▸ stronglyConnected_top P) hpre₀ hexec hfair hinit

/-! #### Non-vacuity: fair FIFO scheduler for input-enabled systems -/

/-- A `System` is *input-enabled* if receiving a message at the head of an incident channel is
never locally blocked: for every edge `(src, dest)`, local state `st`, and incoming message `msg`,
there exist `st'` and `sent` satisfying `sys.recv` and respecting `sys.graph`. -/
@[expose] def InputEnabled : Prop :=
  ∀ src dest, sys.graph.Adj src dest → ∀ st msg,
    ∃ st' sent, sys.recv src dest st msg st' sent ∧ ∀ rm ∈ sent, sys.graph.Adj dest rm.1

end System

/-! #### Round-robin channel-draining scheduler -/

private noncomputable def deliverHeadStep {P S M : Type*} [DecidableEq P]
    (sys : System P S M) [DecidableRel sys.graph.Adj]
    (hinp : sys.InputEnabled) (S_aug : SnapGlobalState P S M)
    (src dest : P) (hadj : sys.graph.Adj src dest) :
    Option (SnapEvent P S M × SnapGlobalState P S M) :=
  match S_aug.chan src dest with
  | [] => none
  | .marker :: _ =>
    some (.recvMarker src dest, sys.stepSnap S_aug (.recvMarker src dest))
  | .app msg :: _ =>
    let h := hinp src dest hadj (S_aug.proc dest).appState msg
    let st' := h.choose
    let sent := h.choose_spec.choose
    let a := SnapEvent.app (.recv src dest msg st' sent)
    some (a, sys.stepSnap S_aug a)

private lemma deliverHeadStep_spec {P S M : Type*} [DecidableEq P]
    (sys : System P S M) [DecidableRel sys.graph.Adj]
    (hinp : sys.InputEnabled) {S_aug : SnapGlobalState P S M}
    {src dest : P} (hadj : sys.graph.Adj src dest) (hne : S_aug.chan src dest ≠ []) :
    ∃ a S_aug',
      deliverHeadStep sys hinp S_aug src dest hadj = some (a, S_aug') ∧
      sys.snapLts.Tr S_aug a S_aug' ∧
      a.deliversOn src dest := by
  unfold deliverHeadStep
  cases hch : S_aug.chan src dest with
  | nil => exact absurd hch hne
  | cons w ws =>
    cases w with
    | marker =>
      exact ⟨.recvMarker src dest, _, rfl, ⟨⟨hadj, by simp [hch]⟩, rfl⟩, ⟨rfl, rfl⟩⟩
    | app msg =>
      let h := hinp src dest hadj (S_aug.proc dest).appState msg
      have hspec := h.choose_spec.choose_spec
      refine ⟨_, _, rfl, ⟨⟨hadj, by simp [hch], hspec.1, hspec.2⟩, rfl⟩, ⟨rfl, rfl⟩⟩

private noncomputable def drainEdges {P S M : Type*} [DecidableEq P]
    (sys : System P S M) [DecidableRel sys.graph.Adj]
    (hinp : sys.InputEnabled) (S_aug : SnapGlobalState P S M) :
    List (P × P) → List (SnapEvent P S M) × SnapGlobalState P S M
  | [] => ([], S_aug)
  | (src, dest) :: es =>
    if hadj : sys.graph.Adj src dest then
      match deliverHeadStep sys hinp S_aug src dest hadj with
      | none => drainEdges sys hinp S_aug es
      | some (a, S₁) =>
        let r := drainEdges sys hinp S₁ es
        (a :: r.1, r.2)
    else
      drainEdges sys hinp S_aug es

private lemma drainEdges_spec {P S M : Type*} [DecidableEq P]
    (sys : System P S M) [DecidableRel sys.graph.Adj]
    (hinp : sys.InputEnabled) (S_aug : SnapGlobalState P S M) (es : List (P × P))
    (hwf : sys.WellFormedSnapChan S_aug) :
    let r := drainEdges sys hinp S_aug es
    sys.snapLts.MTr S_aug r.1 r.2 ∧
    sys.WellFormedSnapChan r.2 ∧
    ∀ src dest, (src, dest) ∈ es → S_aug.chan src dest ≠ [] →
      ∃ a ∈ r.1, a.deliversOn src dest := by
  induction es generalizing S_aug with
  | nil =>
    exact ⟨.refl, hwf, fun _ _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons hd es ih =>
    rcases hd with ⟨u, v⟩
    by_cases hempty : S_aug.chan u v = []
    · have hdr : drainEdges sys hinp S_aug ((u, v) :: es) = drainEdges sys hinp S_aug es := by
        by_cases hadj : sys.graph.Adj u v <;> simp [drainEdges, hadj, deliverHeadStep, hempty]
      rw [hdr]
      obtain ⟨hmtr, hwf', hmem⟩ := ih S_aug hwf
      refine ⟨hmtr, hwf', fun src dest hin hne => ?_⟩
      rcases List.mem_cons.mp hin with ⟨rfl, rfl⟩ | hin'
      · exact absurd hempty hne
      · exact hmem src dest hin' hne
    · have hadj : sys.graph.Adj u v :=
        if h : sys.graph.Adj u v then h else absurd (hwf u v h) hempty
      obtain ⟨a₀, S₁, hdel, htr₀, hdel₀⟩ := deliverHeadStep_spec sys hinp hadj hempty
      simp only [drainEdges, hadj, ↓reduceDIte, hdel]
      have hwf₁ := sys.wellFormedSnapChan_mTr (LTS.MTr.single sys.snapLts htr₀) hwf
      obtain ⟨hmtr, hwf₂, hmem⟩ := ih S₁ hwf₁
      refine ⟨.stepL htr₀ hmtr, hwf₂, fun src dest hin hne => ?_⟩
      rcases List.mem_cons.mp hin with ⟨rfl, rfl⟩ | hin'
      · exact ⟨a₀, List.mem_cons_self, hdel₀⟩
      by_cases hd : a₀.deliversOn src dest
      · exact ⟨a₀, List.mem_cons_self, hd⟩
      obtain ⟨extra, hex⟩ := sys.chan_step_eq_append (q := src) (p := dest) htr₀
      simp only [hd, ↓reduceIte] at hex
      exact (hmem src dest hin' (hex ▸ List.append_ne_nil_of_left_ne_nil hne extra)).imp
        fun _ ⟨ha₂, hdel₂⟩ => ⟨List.mem_cons_of_mem a₀ ha₂, hdel₂⟩

/-- **Existence of fair infinite executions (non-vacuity of `FairChannels`):** if `sys` is
input-enabled, every augmented state `S₀` with well-formed channels extends to an infinite execution
`(ss, xs)` of `sys.snapLts` starting at `S₀` that satisfies `FairChannels ss xs`. -/
theorem System.InputEnabled.exists_fair_snapOmegaExecution
    {P S M : Type*} [Finite P] [DecidableEq P]
    {sys : System P S M} [DecidableRel sys.graph.Adj] (hinp : sys.InputEnabled)
    {S₀ : SnapGlobalState P S M} (hwf₀ : sys.WellFormedSnapChan S₀) :
    ∃ ss xs, ss 0 = S₀ ∧ sys.snapLts.OmegaExecution ss xs ∧ FairChannels ss xs := by
  cases nonempty_fintype P
  obtain ⟨ss, xs, h0, hexec, hfair, -⟩ :=
    exists_fair_omegaExecution_of_phase
      (lts := sys.snapLts) (Inv := sys.WellFormedSnapChan) (ActPred := fun _ => True)
      (Pending := fun qp : P × P => fun S => S.chan qp.1 qp.2 ≠ [])
      (Serves := fun qp a => a.deliversOn qp.1 qp.2)
      .stutter (fun S => drainEdges sys hinp S (Finset.univ : Finset (P × P)).toList)
      hwf₀ (fun _ _ => ⟨trivial, rfl⟩) trivial
      (fun S hwf => by
        obtain ⟨hmtr, hwf', hmem⟩ :=
          drainEdges_spec sys hinp S (Finset.univ : Finset (P × P)).toList hwf
        exact ⟨hmtr, hwf', fun _ _ => trivial, fun qp hne =>
          hmem qp.1 qp.2 (Finset.mem_toList.mpr (Finset.mem_univ qp)) hne⟩)
      (fun htr hne hnd => by
        obtain ⟨extra, hex⟩ := sys.chan_step_eq_append htr
        rw [ite_eq_right hnd] at hex
        exact hex ▸ List.append_ne_nil_of_left_ne_nil hne extra)
  exact ⟨ss, xs, h0, hexec, fun src dest k hne => hfair (src, dest) k hne⟩

end Cslib.Distributed.ChandyLamport
