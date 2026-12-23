/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CRDT.CvRDT
public import CslibFrontier.Computability.Distributed.CRDT.CmRDT
import CslibFrontier.Foundations.Relation.TopologicalOrder

/-!
# Mutual Emulation Between `CvRDT` and `CmRDT`

This module formalizes bidirectional state-based / operation-based CRDT emulations as foundational
steps toward #7502 (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011], §3.2, Theorems 3.1–3.2, and
[ShapiroPreguicaBaqueroZawirski2011R], §2.4, Specifications 3–4):

* `CvRDT.toCmRDT`: emulates any state-based `CvRDT` as an unconditionally commutative `CmRDT` by
  broadcasting post-update states and merging downstream via `(· ⊔ ·)`.
* `CmRDT.toCvRDT`: emulates any operation-based `CmRDT` as a state-based `CvRDT` over finite sets
  of `PreparedEvent UId Eff` records ordered by `(⊆)` with merge `(· ∪ ·)`. Local updates take
  `(uid, op)`, evaluate `C.prepare op` on the replica's current causally delivered state
  (`deliverablePrepared M`), record the delivered IDs as `deps`, and insert the prepared record;
  queries evaluate `C.evalCausalSet` over `deliverablePrepared M` (noncomputably via
  `Classical.choose`). Garbage collection of delivered records remains open under #7502.

## Main definitions

* `Cslib.Distributed.CRDT.CvRDT.toCmRDT`: op-based emulation of a `CvRDT`.
* `Cslib.Distributed.CRDT.PreparedEvent`, `Cslib.Distributed.CRDT.PreparedEvent.prec`,
  `Cslib.Distributed.CRDT.deliverablePreparedIter`,
  `Cslib.Distributed.CRDT.deliverablePrepared`, `Cslib.Distributed.CRDT.CmRDT.toCvRDT`:
  prepared-event state-based emulation of a `CmRDT` evaluating `C.prepare` on the local causally
  delivered state.

## Main results

* `Cslib.Distributed.CRDT.CvRDT.toCmRDT_effectsCommute`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_source_step`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_foldl_eq_evalHistory`: op-based emulation of any `CvRDT`.
* `Cslib.Distributed.CRDT.deliverableEvents_deps_closed`,
  `Cslib.Distributed.CRDT.deliverableEvents_isCausallyClosed`: `deps`-closure and causal closure of
  `deliverableEvents` on arbitrary (including out-of-order) event pools under `deps` completeness.
* `Cslib.Distributed.CRDT.deliverablePrepared_deps_closed`,
  `Cslib.Distributed.CRDT.deliverablePrepared_eq_self_of_closed`,
  `Cslib.Distributed.CRDT.deliverablePrepared_insert_fresh`: causal readiness and source-insertion
  properties for prepared-event pools.
* `Cslib.Distributed.CRDT.CmRDT.toCvRDT_query_eq`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_source_step`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_gossip_simulation`: out-of-order query evaluation,
  source-replica `prepare`+`effect` step, and `CvRDT.gossipLTS` causal-delivery simulation for
  `CmRDT.toCvRDT`.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/

public section

namespace Cslib.Distributed.CRDT

open Cslib.ForMathlib.Relation.Acyclic (of_trans_irrefl exists_minimal_mem)

/-! ### `CvRDT` ↔ `CmRDT` Emulation Steps -/

/-- Operation-based emulation of a state-based `CvRDT` (step toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.1 Theorem 3.1, p. 9;
[ShapiroPreguicaBaqueroZawirski2011R], §2.4.1 Specification 3, p. 12): `prepare` computes the
post-update state `C.update op s` at the source replica, and `effect` merges received states
downstream via semilattice supremum `(· ⊔ ·)`. -/
@[expose]
def CvRDT.toCmRDT {S Op Q : Type*} [SemilatticeSup S] (C : CvRDT S Op Q) : CmRDT S Op S Q where
  init := C.init
  query := C.query
  prepare := C.update
  effect s' s := s ⊔ s'

/-- State-to-op emulation commutativity step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.1 Theorem 3.1, p. 9): the downstream merge effects of
`C.toCmRDT` commute unconditionally on every state, requiring not even causal delivery order. -/
theorem CvRDT.toCmRDT_effectsCommute {S Op Q : Type*} [SemilatticeSup S] (C : CvRDT S Op Q) :
    EffectsCommute C.toCmRDT.effect :=
  fun s₁ s₂ s => by simp only [CvRDT.toCmRDT, sup_assoc, sup_comm s₂ s₁]

/-- Executing `prepare` followed immediately by `effect` at the source replica in `C.toCmRDT`
produces the exact same local state `C.update op s` as `C` itself. -/
@[simp]
theorem CvRDT.toCmRDT_source_step {S Op Q : Type*} [SemilatticeSup S]
    (C : CvRDT S Op Q) (op : Op) (s : S) :
    C.toCmRDT.effect (C.toCmRDT.prepare op s) s = C.update op s :=
  sup_eq_right.mpr (C.update_infl op s)

/-- Evaluating `C.toCmRDT` along any event sequence `l` whose set of events is `H` yields the exact
same semilattice state `evalHistory C.init post H` as state-based `C`. -/
theorem CvRDT.toCmRDT_foldl_eq_evalHistory {S Op Q UId : Type*} [SemilatticeSup S]
    (C : CvRDT S Op Q) (post : UId → S) (l : List UId) (H : Finset UId)
    (hmem : ∀ u, u ∈ l ↔ u ∈ H) :
    l.foldl (fun s u => C.toCmRDT.effect (post u) s) C.toCmRDT.init =
      evalHistory C.init post H :=
  foldl_sup_eq_evalHistory C.init post l H hmem

private theorem deliverableIter_deps_closed {Ev : Type*} [DecidableEq Ev]
    (deps : Ev → Finset Ev) (M : Finset Ev) :
    ∀ n e, e ∈ deliverableIter deps M n → deps e ⊆ deliverableIter deps M n
  | 0, _, he => absurd he (Finset.notMem_empty _)
  | n + 1, e, he => by
      simp only [deliverableIter, Finset.mem_union, Finset.mem_filter] at he ⊢
      rcases he with hD | ⟨_, hdeps⟩
      · exact (deliverableIter_deps_closed deps M n e hD).trans Finset.subset_union_left
      · exact hdeps.trans Finset.subset_union_left

/-- On any (possibly out-of-order) known-event pool `M`, `deliverableEvents deps M` is closed under
the dependency map `deps`. -/
theorem deliverableEvents_deps_closed {Ev : Type*} [DecidableEq Ev]
    (deps : Ev → Finset Ev) (M : Finset Ev) :
    ∀ e ∈ deliverableEvents deps M, deps e ⊆ deliverableEvents deps M :=
  deliverableIter_deps_closed deps M M.card

/-- Under `deps` completeness (`prec x e → Relation.TransGen (fun a b => a ∈ deps b) x e`),
`deliverableEvents deps M` is causally closed with respect to `prec` on every (including
out-of-order) known-event pool `M`. -/
theorem deliverableEvents_isCausallyClosed {Ev : Type*} [DecidableEq Ev]
    (prec : Ev → Ev → Prop) (deps : Ev → Finset Ev)
    (hcomplete : ∀ x e, prec x e → Relation.TransGen (fun a b => a ∈ deps b) x e)
    (M : Finset Ev) :
    IsCausallyClosed prec (deliverableEvents deps M) := by
  intro e he x hprec
  have hstep : ∀ {a b}, Relation.TransGen (fun u v => u ∈ deps v) a b →
      b ∈ deliverableEvents deps M → a ∈ deliverableEvents deps M := by
    intro a b htr
    induction htr with
    | single hab => exact fun hb => deliverableEvents_deps_closed deps M _ hb hab
    | tail _ hbc ih => exact fun hc => ih (deliverableEvents_deps_closed deps M _ hc hbc)
  exact hstep (hcomplete x e hprec) he

/-- A prepared downstream event record `(uid, deps, eff)` stored in the state-based `CvRDT`
emulation of a `CmRDT` (step toward #7502, after [ShapiroPreguicaBaqueroZawirski2011], §3.2.2
Theorem 3.2, pp. 9–10; [ShapiroPreguicaBaqueroZawirski2011R], §2.4.2 Specification 4, p. 13). -/
@[ext]
structure PreparedEvent (UId Eff : Type*) where
  /-- Unique event identifier allocated at the originating replica. -/
  uid : UId
  /-- Event identifiers already causally delivered at the source replica when `eff` was
  prepared. -/
  deps : Finset UId
  /-- Downstream effect payload computed by `CmRDT.prepare` at the source replica. -/
  eff : Eff
  deriving @[expose] DecidableEq

/-- Intrinsic causal precedence on `PreparedEvent`: `a` precedes `b` iff `a.uid ∈ b.deps` and
`a.deps ⊂ b.deps`. Unconditionally a strict partial order on `PreparedEvent UId Eff`, and
equivalent to `a.uid ∈ b.deps` on every `gossipLTS`-reachable prepared-event pool. -/
@[expose]
def PreparedEvent.prec {UId Eff : Type*} (a b : PreparedEvent UId Eff) : Prop :=
  a.uid ∈ b.deps ∧ a.deps ⊂ b.deps

instance {UId Eff : Type*} : IsStrictOrder (PreparedEvent UId Eff) PreparedEvent.prec where
  irrefl a h := lt_irrefl a.deps h.2
  trans _ _ _ hab hbc := ⟨le_of_lt hbc.2 hab.1, lt_trans hab.2 hbc.2⟩

/-- Iterated causal-readiness operator on a pool `M : Finset (PreparedEvent UId Eff)`: each round
adds all events in `M` whose `deps` are already present among delivered event IDs. -/
@[expose]
def deliverablePreparedIter {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) : ℕ → Finset (PreparedEvent UId Eff)
  | 0 => ∅
  | n + 1 =>
      let D := deliverablePreparedIter M n
      D ∪ M.filter (fun e => e.deps ⊆ D.image PreparedEvent.uid)

/-- Maximal `deps`-ready subset of a known prepared-event pool `M`, computed in `M.card` iterations
of `deliverablePreparedIter`. -/
@[expose]
def deliverablePrepared {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) : Finset (PreparedEvent UId Eff) :=
  deliverablePreparedIter M M.card

private theorem deliverablePreparedIter_subset {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) : ∀ n, deliverablePreparedIter M n ⊆ M
  | 0 => Finset.empty_subset M
  | n + 1 => Finset.union_subset (deliverablePreparedIter_subset M n) (Finset.filter_subset _ M)

private theorem deliverablePreparedIter_mono_nat {UId Eff : Type*} [DecidableEq UId]
    [DecidableEq Eff] (M : Finset (PreparedEvent UId Eff)) {m n : ℕ} (hmn : m ≤ n) :
    deliverablePreparedIter M m ⊆ deliverablePreparedIter M n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact (ih (Nat.le_add_right m k)).trans Finset.subset_union_left

private theorem deliverablePreparedIter_mono_pool {UId Eff : Type*} [DecidableEq UId]
    [DecidableEq Eff] {M₁ M₂ : Finset (PreparedEvent UId Eff)} (hM : M₁ ⊆ M₂) :
    ∀ n, deliverablePreparedIter M₁ n ⊆ deliverablePreparedIter M₂ n
  | 0 => Finset.Subset.refl _
  | n + 1 => Finset.union_subset_union (deliverablePreparedIter_mono_pool hM n) fun _ he =>
      Finset.mem_filter.mpr ⟨hM (Finset.mem_filter.mp he).1,
        (Finset.mem_filter.mp he).2.trans
          (Finset.image_subset_image (deliverablePreparedIter_mono_pool hM n))⟩

private theorem deliverablePreparedIter_deps_closed {UId Eff : Type*} [DecidableEq UId]
    [DecidableEq Eff] (M : Finset (PreparedEvent UId Eff)) :
    ∀ n e, e ∈ deliverablePreparedIter M n →
      e.deps ⊆ (deliverablePreparedIter M n).image PreparedEvent.uid
  | 0, _, he => absurd he (Finset.notMem_empty _)
  | n + 1, e, he => by
      simp only [deliverablePreparedIter, Finset.mem_union, Finset.mem_filter] at he ⊢
      rcases he with hD | ⟨_, hdeps⟩
      · exact (deliverablePreparedIter_deps_closed M n e hD).trans
          (Finset.image_subset_image Finset.subset_union_left)
      · exact hdeps.trans (Finset.image_subset_image Finset.subset_union_left)

private theorem deliverablePreparedIter_fixpoint {UId Eff : Type*} [DecidableEq UId]
    [DecidableEq Eff] (M : Finset (PreparedEvent UId Eff)) :
    deliverablePreparedIter M (M.card + 1) = deliverablePrepared M := by
  have hstab : ∀ k, deliverablePreparedIter M (k + 1) = deliverablePreparedIter M k →
      ∀ j, deliverablePreparedIter M (k + j) = deliverablePreparedIter M k := by
    intro k hk j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, deliverablePreparedIter, ih, ← deliverablePreparedIter, hk]
  by_cases hfp : ∃ k ≤ M.card, deliverablePreparedIter M (k + 1) = deliverablePreparedIter M k
  · obtain ⟨k, hk_le, hk_eq⟩ := hfp
    have h1 := hstab k hk_eq (M.card + 1 - k)
    have h2 := hstab k hk_eq (M.card - k)
    rw [show k + (M.card + 1 - k) = M.card + 1 by omega] at h1
    rw [show k + (M.card - k) = M.card by omega] at h2
    exact h1.trans h2.symm
  · exfalso
    have hlt : ∀ k ≤ M.card + 1, k ≤ (deliverablePreparedIter M k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hne : deliverablePreparedIter M (k + 1) ≠ deliverablePreparedIter M k :=
          fun heq => hfp ⟨k, by omega, heq⟩
        have hss : deliverablePreparedIter M k ⊂ deliverablePreparedIter M (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hne.symm⟩
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Finset.card_lt_card hss))
    have hle := Finset.card_le_card (deliverablePreparedIter_subset M (M.card + 1))
    have hge := hlt (M.card + 1) le_rfl
    omega

/-- Every deliverable prepared event belongs to the known pool `M`. -/
theorem deliverablePrepared_subset {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) : deliverablePrepared M ⊆ M :=
  deliverablePreparedIter_subset M M.card

/-- Growing the known prepared-event pool `M₁ ⊆ M₂` monotonically grows `deliverablePrepared`. -/
theorem deliverablePrepared_mono {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    {M₁ M₂ : Finset (PreparedEvent UId Eff)} (hM : M₁ ⊆ M₂) :
    deliverablePrepared M₁ ⊆ deliverablePrepared M₂ :=
  (deliverablePreparedIter_mono_pool hM M₁.card).trans
    (deliverablePreparedIter_mono_nat M₂ (Finset.card_le_card hM))

/-- On any (possibly out-of-order) pool `M`, every event in `deliverablePrepared M` has all of its
`deps` satisfied inside `(deliverablePrepared M).image PreparedEvent.uid`. -/
theorem deliverablePrepared_deps_closed {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) :
    ∀ e ∈ deliverablePrepared M, e.deps ⊆ (deliverablePrepared M).image PreparedEvent.uid :=
  deliverablePreparedIter_deps_closed M M.card

/-- When `M` is `deps`-closed (`∀ e ∈ M, e.deps ⊆ M.image PreparedEvent.uid`) and acyclic under
`PreparedEvent.prec` (`e₁.uid ∈ e₂.deps → e₁.deps ⊂ e₂.deps`), every event in `M` is deliverable
(`deliverablePrepared M = M`). -/
theorem deliverablePrepared_eq_self_of_closed {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    {M : Finset (PreparedEvent UId Eff)}
    (hclosed : ∀ e ∈ M, e.deps ⊆ M.image PreparedEvent.uid)
    (hacyc : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.uid ∈ e₂.deps → e₁.deps ⊂ e₂.deps) :
    deliverablePrepared M = M := by
  apply Finset.Subset.antisymm (deliverablePrepared_subset M)
  by_contra hnot_sub
  have hcard_ge : ∀ k ≤ M.card, k ≤ (deliverablePreparedIter M k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      set D := deliverablePreparedIter M k
      have hnot_D : ¬ M ⊆ D := fun hsub =>
        hnot_sub (hsub.trans (deliverablePreparedIter_mono_nat M (Nat.le_of_succ_le hk)))
      obtain ⟨m, hm_sdiff, hm_min⟩ :=
        exists_minimal_mem (of_trans_irrefl (r := PreparedEvent.prec))
          (Finset.sdiff_nonempty.mpr hnot_D)
      obtain ⟨hmM, hmNotD⟩ := Finset.mem_sdiff.mp hm_sdiff
      have hm_in_next : m ∈ deliverablePreparedIter M (k + 1) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmM, fun u hu => by
          obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp (hclosed m hmM hu)
          refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
          by_contra hyNotD
          exact hm_min y (Finset.mem_sdiff.mpr ⟨hyM, hyNotD⟩)
            (.single ⟨hu, hacyc y hyM m hmM hu⟩)⟩)
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr ⟨m, hm_in_next, hmNotD⟩)))
  exact hnot_sub
    (Finset.eq_of_subset_of_card_le (deliverablePrepared_subset M) (hcard_ge M.card le_rfl)).ge

/-- Inserting a fresh prepared event `e` whose `deps` equals `(deliverablePrepared M).image uid`
and whose `uid` does not appear anywhere in `M` delivers `e` immediately without unlocking any
other previously held-back event. -/
theorem deliverablePrepared_insert_fresh {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    {M : Finset (PreparedEvent UId Eff)} {e : PreparedEvent UId Eff}
    (he_deps : e.deps = (deliverablePrepared M).image PreparedEvent.uid)
    (hfresh : ∀ x ∈ M, x.uid ≠ e.uid ∧ e.uid ∉ x.deps) :
    deliverablePrepared (insert e M) = insert e (deliverablePrepared M) := by
  have he_not_M : e ∉ M := fun h => (hfresh e h).1 rfl
  have hcard : (insert e M).card = M.card + 1 := Finset.card_insert_of_notMem he_not_M
  apply Finset.Subset.antisymm
  · have hiter : ∀ n, deliverablePreparedIter (insert e M) n ⊆
        insert e (deliverablePreparedIter M n) := by
      intro n
      induction n with
      | zero => exact Finset.empty_subset _
      | succ n ih =>
        intro x hx
        simp only [deliverablePreparedIter, Finset.mem_union, Finset.mem_filter] at hx
        rcases hx with hprev | ⟨hx_ins, hx_deps⟩
        · rcases Finset.mem_insert.mp (ih hprev) with rfl | hx_M
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx_M)
        · rcases Finset.mem_insert.mp hx_ins with rfl | hx_M
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨hx_M, fun u hu => ?_⟩))
            have hu' := Finset.image_subset_image ih (hx_deps hu)
            rw [Finset.image_insert] at hu'
            rcases Finset.mem_insert.mp hu' with rfl | hu_D
            · exact absurd hu (hfresh x hx_M).2
            · exact hu_D
    simpa only [deliverablePrepared, hcard, deliverablePreparedIter_fixpoint] using
      hiter (M.card + 1)
  · refine Finset.insert_subset ?_ (deliverablePrepared_mono (Finset.subset_insert e M))
    rw [deliverablePrepared, hcard, deliverablePreparedIter]
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩)
    rw [he_deps]
    exact Finset.image_subset_image
      (deliverablePreparedIter_mono_pool (Finset.subset_insert e M) M.card)

/-- State-based `CvRDT` emulation of an operation-based `CmRDT` (step toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.2 Theorem 3.2, pp. 9–10;
[ShapiroPreguicaBaqueroZawirski2011R], §2.4.2 Specification 4, p. 13; `evalCausalSet` uses
`Classical.choose`, and garbage collection of delivered records remains open): replicas maintain
known `PreparedEvent UId Eff` records ordered by `(⊆)` with merge `(· ∪ ·)`, update locally on
`(uid, op)` by evaluating `C.prepare op` against the local causally delivered state
`deliverablePrepared M` and recording the delivered IDs as `deps`, and answer queries by evaluating
`C` over `deliverablePrepared M`. -/
@[expose]
noncomputable def CmRDT.toCvRDT {S Op Eff Q UId : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) :
    CvRDT (Finset (PreparedEvent UId Eff)) (UId × Op) Q where
  init := ∅
  query M := C.query (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff (deliverablePrepared M))
  update uo M :=
    let D := deliverablePrepared M
    let s := C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D
    insert ⟨uo.1, D.image PreparedEvent.uid, C.prepare uo.2 s⟩ M
  update_infl _ M := Finset.subset_insert _ M

/-- On any (possibly out-of-order) known prepared-event pool `M` whose causally deliverable subset
has commuting concurrent effects, `(C.toCvRDT).query M` returns the exact same query result as
applying `C.effect` along any causal linearization `l` of `deliverablePrepared M`. -/
theorem CmRDT.toCvRDT_query_eq {S Op Eff Q UId : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) {M : Finset (PreparedEvent UId Eff)}
    {l : List (PreparedEvent UId Eff)}
    (hcomm : ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((deliverablePrepared M : Finset (PreparedEvent UId Eff)) : Set (PreparedEvent UId Eff)))
    (hl : IsCausalLinearization PreparedEvent.prec (deliverablePrepared M) l) :
    (C.toCvRDT (UId := UId)).query M =
      C.query (l.foldl (fun s e => C.effect e.eff s) C.init) :=
  congrArg C.query (C.evalCausalSet_eq_foldl PreparedEvent.prec PreparedEvent.eff hcomm hl)

/-- Source-replica step for `CmRDT.toCvRDT` (analogue of `CvRDT.toCmRDT_source_step`): applying a
local update `(uid, op)` with fresh `uid` evaluates `C.prepare op` on the local causally delivered
state `s` and immediately applies `C.effect (C.prepare op s) s`. -/
theorem CmRDT.toCvRDT_source_step {S Op Eff Q UId : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) {M : Finset (PreparedEvent UId Eff)} {uid : UId} {op : Op}
    (hfresh : ∀ x ∈ M, x.uid ≠ uid ∧ uid ∉ x.deps)
    (hcomm : ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((deliverablePrepared ((C.toCvRDT (UId := UId)).update (uid, op) M) :
        Finset (PreparedEvent UId Eff)) : Set (PreparedEvent UId Eff))) :
    let D := deliverablePrepared M
    let s := C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D
    (C.toCvRDT (UId := UId)).query ((C.toCvRDT (UId := UId)).update (uid, op) M) =
      C.query (C.effect (C.prepare op s) s) := by
  intro D s
  let e : PreparedEvent UId Eff := ⟨uid, D.image PreparedEvent.uid, C.prepare op s⟩
  have hdel : deliverablePrepared (insert e M) = insert e D :=
    deliverablePrepared_insert_fresh rfl hfresh
  have he_not_D : e ∉ D := fun h => (hfresh e (deliverablePrepared_subset M h)).1 rfl
  have hmax : ∀ x ∈ D, ¬ PreparedEvent.prec e x :=
    fun x hx hprec => (hfresh x (deliverablePrepared_subset M hx)).2 hprec.1
  have hcomm_ins : ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((insert e D : Finset (PreparedEvent UId Eff)) : Set (PreparedEvent UId Eff)) := by
    change ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((deliverablePrepared (insert e M) : Finset (PreparedEvent UId Eff)) :
        Set (PreparedEvent UId Eff)) at hcomm
    rwa [hdel] at hcomm
  change C.query (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff
      (deliverablePrepared (insert e M))) = _
  rw [hdel, C.evalCausalSet_insert_max PreparedEvent.prec PreparedEvent.eff he_not_D hmax hcomm_ins]

private structure EmulGossipPoolInv {P UId S Op Eff Q : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) (s : GossipState P UId (Finset (PreparedEvent UId Eff)))
    (pool : Finset (PreparedEvent UId Eff)) : Prop where
  rep_sub : ∀ p, s.replica p ⊆ pool
  pkt_sub : ∀ pkt ∈ s.inFlight, pkt.payload ⊆ pool
  gen_bound : ∀ e ∈ pool, e.uid ∈ s.generated ∧ e.deps ⊆ s.generated ∧ e.uid ∉ e.deps
  uniq_uid : ∀ e₁ ∈ pool, ∀ e₂ ∈ pool, e₁.uid = e₂.uid → e₁ = e₂
  deps_ssub : ∀ e₁ ∈ pool, ∀ e₂ ∈ pool, e₁.uid ∈ e₂.deps → e₁.deps ⊂ e₂.deps
  prepared_origin : ∀ e ∈ pool, ∃ (op : Op) (D : Finset (PreparedEvent UId Eff)),
    D ⊆ pool ∧ e.deps = D.image PreparedEvent.uid ∧
      e.eff = C.prepare op (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D)

private theorem emulGossipPoolInv_update {P UId S Op Eff Q : Type*} [DecidableEq P]
    [DecidableEq UId] [DecidableEq Eff] (C : CmRDT S Op Eff Q)
    {s : GossipState P UId (Finset (PreparedEvent UId Eff))}
    {pool : Finset (PreparedEvent UId Eff)}
    (hinv : EmulGossipPoolInv C s pool) (p : P) (uid : UId) (op : Op)
    (hfresh : uid ∉ s.generated) :
    ∃ pool', EmulGossipPoolInv C
      ((C.toCvRDT (UId := UId)).gossipStep s (.update p uid (uid, op))) pool' := by
  let D := deliverablePrepared (s.replica p)
  let e : PreparedEvent UId Eff :=
    ⟨uid, D.image PreparedEvent.uid,
      C.prepare op (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D)⟩
  have hD_pool : D ⊆ pool := (deliverablePrepared_subset _).trans (hinv.rep_sub p)
  have hD_gen : D.image PreparedEvent.uid ⊆ s.generated := fun u hu => by
    obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hu
    exact (hinv.gen_bound x (hD_pool hxD)).1
  refine ⟨insert e pool, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rcases eq_or_ne q p with rfl | hqp
    · simpa only [CvRDT.gossipStep, CmRDT.toCvRDT, Function.update_self] using
        Finset.insert_subset_insert e (hinv.rep_sub q)
    · simpa only [CvRDT.gossipStep, Function.update_of_ne hqp] using
        (hinv.rep_sub q).trans (Finset.subset_insert e pool)
  · exact fun pkt hpkt => (hinv.pkt_sub pkt hpkt).trans (Finset.subset_insert e pool)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_pool
    · exact ⟨Finset.mem_insert_self _ _, hD_gen.trans (Finset.subset_insert _ _),
        fun h => hfresh (hD_gen h)⟩
    · obtain ⟨hu, hd, hnd⟩ := hinv.gen_bound x hx_pool
      exact ⟨Finset.mem_insert_of_mem hu, hd.trans (Finset.subset_insert _ _), hnd⟩
  · intro x₁ hx₁ x₂ hx₂ huid
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
    · rfl
    · exact absurd (huid.symm ▸ (hinv.gen_bound x₂ hx₂).1 : e.uid ∈ s.generated) hfresh
    · exact absurd (huid ▸ (hinv.gen_bound x₁ hx₁).1 : e.uid ∈ s.generated) hfresh
    · exact hinv.uniq_uid x₁ hx₁ x₂ hx₂ huid
  · intro x₁ hx₁ x₂ hx₂ hmem
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
    · exact absurd hmem (fun h => hfresh (hD_gen h))
    · exact absurd ((hinv.gen_bound x₂ hx₂).2.1 hmem) hfresh
    · obtain ⟨y, hyD, hy_uid⟩ := Finset.mem_image.mp hmem
      obtain rfl : x₁ = y := hinv.uniq_uid x₁ hx₁ y (hD_pool hyD) hy_uid.symm
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨deliverablePrepared_deps_closed (s.replica p) x₁ hyD,
          fun heq => (hinv.gen_bound x₁ hx₁).2.2 (heq ▸ hmem)⟩
    · exact hinv.deps_ssub x₁ hx₁ x₂ hx₂ hmem
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_pool
    · exact ⟨op, D, hD_pool.trans (Finset.subset_insert e pool), rfl, rfl⟩
    · obtain ⟨op₀, D₀, hsub, hdeps, heff⟩ := hinv.prepared_origin x hx_pool
      exact ⟨op₀, D₀, hsub.trans (Finset.subset_insert e pool), hdeps, heff⟩

private theorem emulGossipPoolInv_step {P UId S Op Eff Q : Type*} [DecidableEq P]
    [DecidableEq UId] [DecidableEq Eff] (C : CmRDT S Op Eff Q) {G : Digraph P}
    {s : GossipState P UId (Finset (PreparedEvent UId Eff))}
    {pool : Finset (PreparedEvent UId Eff)}
    {act : GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff))}
    (hinv : EmulGossipPoolInv C s pool)
    (hen : (C.toCvRDT (UId := UId)).GossipEnabled G s act)
    (hmatch : ∀ p uid u' op, act = .update p uid (u', op) → u' = uid) :
    ∃ pool', EmulGossipPoolInv C ((C.toCvRDT (UId := UId)).gossipStep s act) pool' := by
  cases act with
  | update p uid uo =>
    rcases uo with ⟨u', op⟩
    have hu : u' = uid := hmatch p uid u' op rfl
    subst hu
    exact emulGossipPoolInv_update C hinv p u' op hen
  | send src dst =>
    refine ⟨pool, hinv.rep_sub, fun pkt hpkt => ?_, hinv.gen_bound, hinv.uniq_uid, hinv.deps_ssub,
      hinv.prepared_origin⟩
    exact (Multiset.mem_cons.mp hpkt).elim (fun h => h ▸ hinv.rep_sub src) (hinv.pkt_sub pkt)
  | mergeConsume pkt =>
    refine ⟨pool, fun q => ?_, fun m hm => hinv.pkt_sub m (Multiset.mem_of_mem_erase hm),
      hinv.gen_bound, hinv.uniq_uid, hinv.deps_ssub, hinv.prepared_origin⟩
    rcases eq_or_ne q pkt.dest with rfl | hq
    · simpa only [CvRDT.gossipStep, Function.update_self] using
        Finset.union_subset (hinv.rep_sub _) (hinv.pkt_sub pkt hen)
    · simpa only [CvRDT.gossipStep, Function.update_of_ne hq] using hinv.rep_sub q
  | mergeDuplicate pkt =>
    refine ⟨pool, fun q => ?_, hinv.pkt_sub, hinv.gen_bound, hinv.uniq_uid, hinv.deps_ssub,
      hinv.prepared_origin⟩
    rcases eq_or_ne q pkt.dest with rfl | hq
    · simpa only [CvRDT.gossipStep, Function.update_self] using
        Finset.union_subset (hinv.rep_sub _) (hinv.pkt_sub pkt hen)
    · simpa only [CvRDT.gossipStep, Function.update_of_ne hq] using hinv.rep_sub q
  | drop pkt =>
    exact ⟨pool, hinv.rep_sub, fun m hm => hinv.pkt_sub m (Multiset.mem_of_mem_erase hm),
      hinv.gen_bound, hinv.uniq_uid, hinv.deps_ssub, hinv.prepared_origin⟩

/-- `CvRDT.gossipLTS` simulation for `CmRDT.toCvRDT`: along any valid gossip execution where each
`.update p uid (u', op)` stamps its fresh event ID (`u' = uid`), there exists a global pool of
prepared events containing every replica's known set such that:
1. distinct events in `pool` have distinct `uid`s and
   `PreparedEvent.prec e₁ e₂ ↔ e₁.uid ∈ e₂.deps`;
2. every event in `pool` was genuinely prepared by `C.prepare` against its source replica's
   delivered causal past `D ⊆ pool`;
3. at every replica `p`, `deliverablePrepared (s.replica p)` is causally closed inside `pool`; and
4. under `ConcurrentCommute` on `pool`, `(C.toCvRDT).query (s.replica p)` agrees with folding
   `C.effect` over any causal linearization of `deliverablePrepared (s.replica p)`. -/
theorem CmRDT.toCvRDT_gossip_simulation {P UId S Op Eff Q : Type*} [DecidableEq P]
    [DecidableEq UId] [DecidableEq Eff] (C : CmRDT S Op Eff Q) {G : Digraph P}
    {xl : List (GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff)))}
    {s : GossipState P UId (Finset (PreparedEvent UId Eff))}
    (hmtr : ((C.toCvRDT (UId := UId)).gossipLTS G).MTr (C.toCvRDT (UId := UId)).gossipInit xl s)
    (hmatch : ∀ p uid u' op, GossipAction.update p uid (u', op) ∈ xl → u' = uid) :
    ∃ pool : Finset (PreparedEvent UId Eff),
      (∀ p, s.replica p ⊆ pool) ∧
      (∀ e₁ ∈ pool, ∀ e₂ ∈ pool, e₁.uid = e₂.uid → e₁ = e₂) ∧
      (∀ e₁ ∈ pool, ∀ e₂ ∈ pool, PreparedEvent.prec e₁ e₂ ↔ e₁.uid ∈ e₂.deps) ∧
      (∀ e ∈ pool, ∃ (op : Op) (D : Finset (PreparedEvent UId Eff)),
        D ⊆ pool ∧ e.deps = D.image PreparedEvent.uid ∧
          e.eff = C.prepare op (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D)) ∧
      (∀ p, ∀ e ∈ deliverablePrepared (s.replica p), ∀ x ∈ pool,
        PreparedEvent.prec x e → x ∈ deliverablePrepared (s.replica p)) ∧
      (ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
          (pool : Set (PreparedEvent UId Eff)) →
        ∀ p l, IsCausalLinearization PreparedEvent.prec (deliverablePrepared (s.replica p)) l →
          (C.toCvRDT (UId := UId)).query (s.replica p) =
            C.query (l.foldl (fun st e => C.effect e.eff st) C.init)) := by
  have haux : ∀ {s₀ s₁ : GossipState P UId (Finset (PreparedEvent UId Eff))} {yl},
      ((C.toCvRDT (UId := UId)).gossipLTS G).MTr s₀ yl s₁ →
      (∀ p uid u' op, GossipAction.update p uid (u', op) ∈ yl → u' = uid) →
      (∃ pool₀, EmulGossipPoolInv C s₀ pool₀) →
      ∃ pool₁, EmulGossipPoolInv C s₁ pool₁ := by
    intro s₀ s₁ yl hm
    induction hm with
    | refl => exact fun _ h => h
    | @stepL u a v _ w htr _ ih =>
      intro hm' ⟨pool₀, hinv₀⟩
      rcases htr with ⟨hen, rfl⟩
      exact ih (fun p uid u' op h => hm' p uid u' op (List.mem_cons_of_mem a h))
        (emulGossipPoolInv_step C hinv₀ hen fun p uid u' op heq =>
          hm' p uid u' op (heq ▸ List.mem_cons_self))
  have hinit : EmulGossipPoolInv C ((C.toCvRDT (UId := UId)).gossipInit :
      GossipState P UId (Finset (PreparedEvent UId Eff))) ∅ := by
    refine ⟨fun _ => Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CvRDT.gossipInit]
  obtain ⟨pool, hinv⟩ := haux hmtr hmatch ⟨∅, hinit⟩
  refine ⟨pool, hinv.rep_sub, hinv.uniq_uid,
    fun e₁ h₁ e₂ h₂ => ⟨And.left, fun hm => ⟨hm, hinv.deps_ssub e₁ h₁ e₂ h₂ hm⟩⟩,
    hinv.prepared_origin, fun p e he x hx hprec => ?_, fun hcomm p l hl =>
      C.toCvRDT_query_eq (fun a ha b hb =>
        hcomm a (hinv.rep_sub p (deliverablePrepared_subset _ ha))
          b (hinv.rep_sub p (deliverablePrepared_subset _ hb))) hl⟩
  obtain ⟨y, hyD, hy_uid⟩ :=
    Finset.mem_image.mp (deliverablePrepared_deps_closed _ e he hprec.1)
  exact (hinv.uniq_uid x hx y (hinv.rep_sub p (deliverablePrepared_subset _ hyD))
    hy_uid.symm) ▸ hyD

end Cslib.Distributed.CRDT
