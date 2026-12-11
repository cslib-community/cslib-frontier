/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-!
# State-Based Convergent Replicated Data Types (`CvRDT`) and Asynchronous Gossip

This module formalizes state-based Convergent Replicated Data Types (`CvRDT`) and their
asynchronous gossip transition system over arbitrary directed communication graphs (`Digraph P`)
as foundational steps toward #7502 (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011], §§2.1–2.3, Theorem 2.1, and
[ShapiroPreguicaBaqueroZawirski2011R], §2.3.1, Proposition 2.1):

* order- and duplicate-independent semilattice list folding (`foldl_sup_eq_of_mem_iff`) and finite
  history evaluation (`evalHistory`),
* the asynchronous gossip LTS (`CvRDT.gossipLTS`) supporting packet reordering, loss, and
  duplication,
* **State-Based Strong Convergence (`CvRDT.replica_eq_evalHistory`, `CvRDT.strong_convergence`):**
  replicas with identical delivered update histories hold identical states and query results,
* **Strongly Connected Gossip Convergence (`CvRDT.converge_of_allPairsReachable`):** over any
  strongly connected `Digraph P`, a finite gossip wave converges all replicas to the global state
  supremum and global history union.

## Main definitions

* `Cslib.Distributed.CRDT.evalHistory`: semilattice supremum of `init` and `post` over a finite
  causal history `Finset UId`.
* `Cslib.Distributed.CRDT.CvRDT`: state-based convergent replicated data type over
  `[SemilatticeSup S]` with `update_infl : ∀ op s, s ≤ update op s`.
* `Cslib.Distributed.CRDT.GossipPacket`, `Cslib.Distributed.CRDT.GossipState`,
  `Cslib.Distributed.CRDT.GossipAction`, `Cslib.Distributed.CRDT.CvRDT.gossipLTS`: asynchronous
  state-based gossip transition system with reordering, packet loss, and arbitrary duplication.

## Main results

* `Cslib.Distributed.CRDT.foldl_sup_eq_of_mem_iff`,
  `Cslib.Distributed.CRDT.foldl_sup_eq_evalHistory`: order- and duplicate-independence of
  semilattice list merges.
* `Cslib.Distributed.CRDT.CvRDT.replica_eq_evalHistory`,
  `Cslib.Distributed.CRDT.CvRDT.strong_convergence`: state-based `SEC` step over `gossipLTS`.
* `Cslib.Distributed.CRDT.CvRDT.converge_of_allPairsReachable`: finite-wave gossip convergence step
  across any strongly connected `Digraph P`.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/

public section

namespace Cslib.Distributed.CRDT

open Cslib

/-! ### Semilattice list and history folding -/

section SemilatticeFold

variable {S α UId : Type*} [SemilatticeSup S]

private theorem foldl_sup_le_iff (s₀ : S) (f : α → S) (l : List α) {u : S} :
    l.foldl (fun s a => s ⊔ f a) s₀ ≤ u ↔ s₀ ≤ u ∧ ∀ a ∈ l, f a ≤ u := by
  induction l generalizing s₀ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, sup_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Order- and duplicate-independence of semilattice merges: folding `(· ⊔ ·)` over two lists
from `s₀` yields the exact same state whenever the lists have the same support set, regardless of
arrival order or multiplicity. -/
theorem foldl_sup_eq_of_mem_iff (s₀ : S) (f : α → S) {l₁ l₂ : List α}
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    l₁.foldl (fun s a => s ⊔ f a) s₀ = l₂.foldl (fun s a => s ⊔ f a) s₀ :=
  eq_of_forall_ge_iff fun u => by simp only [foldl_sup_le_iff, hmem]

/-- Evaluate the semilattice supremum of `init` together with the post-states `post u` of all
update identifiers `u ∈ H` ([ShapiroPreguicaBaqueroZawirski2011], §2.1 & §2.3, pp. 5–7). -/
@[expose]
def evalHistory (init : S) (post : UId → S) (H : Finset UId) : S :=
  H.fold (· ⊔ ·) init post

@[simp]
theorem evalHistory_empty (init : S) (post : UId → S) :
    evalHistory init post (∅ : Finset UId) = init :=
  Finset.fold_empty

/-- Universal least-upper-bound characterization of `evalHistory init post H`. -/
theorem evalHistory_le_iff {init : S} {post : UId → S}
    {H : Finset UId} {b : S} :
    evalHistory init post H ≤ b ↔ init ≤ b ∧ ∀ u ∈ H, post u ≤ b := by
  induction H using Finset.cons_induction with
  | empty => simp [evalHistory]
  | cons u H hu ih =>
    simp only [evalHistory, Finset.fold_cons hu, sup_le_iff, Finset.mem_cons, forall_eq_or_imp]
    rw [← evalHistory, ih]
    tauto

theorem init_le_evalHistory (init : S) (post : UId → S) (H : Finset UId) :
    init ≤ evalHistory init post H :=
  (evalHistory_le_iff.mp le_rfl).1

theorem mem_le_evalHistory {init : S} {post : UId → S}
    {H : Finset UId} {u : UId} (hu : u ∈ H) :
    post u ≤ evalHistory init post H :=
  (evalHistory_le_iff.mp le_rfl).2 u hu

@[simp]
theorem evalHistory_insert [DecidableEq UId] (init : S) (post : UId → S)
    (u : UId) (H : Finset UId) :
    evalHistory init post (insert u H) = post u ⊔ evalHistory init post H := by
  refine eq_of_forall_ge_iff fun b => ?_
  simp only [evalHistory_le_iff, sup_le_iff, Finset.mem_insert, forall_eq_or_imp]
  tauto

@[simp]
theorem evalHistory_union [DecidableEq UId] (init : S) (post : UId → S)
    (H₁ H₂ : Finset UId) :
    evalHistory init post (H₁ ∪ H₂) =
      evalHistory init post H₁ ⊔ evalHistory init post H₂ := by
  refine eq_of_forall_ge_iff fun b => ?_
  simp only [evalHistory_le_iff, sup_le_iff, Finset.mem_union, or_imp, forall_and]
  tauto

theorem evalHistory_congr (init : S) {post₁ post₂ : UId → S}
    {H : Finset UId} (h : ∀ u ∈ H, post₁ u = post₂ u) :
    evalHistory init post₁ H = evalHistory init post₂ H :=
  Finset.fold_congr h

theorem foldl_sup_eq_evalHistory (init : S) (post : UId → S)
    (l : List UId) (H : Finset UId) (hmem : ∀ u, u ∈ l ↔ u ∈ H) :
    l.foldl (fun s u => s ⊔ post u) init = evalHistory init post H :=
  eq_of_forall_ge_iff fun u => by simp only [foldl_sup_le_iff, evalHistory_le_iff, hmem]

end SemilatticeFold

/-! ### State-based Convergent Replicated Data Types (`CvRDT`) -/

/-- A state-based **Convergent Replicated Data Type (`CvRDT`)** (monotonic semilattice object,
after [ShapiroPreguicaBaqueroZawirski2011], §2.3, Definition 2.4, p. 6;
[ShapiroPreguicaBaqueroZawirski2011R], §2.3.1, p. 10) over Mathlib's `SemilatticeSup S`:
replicas start at `init`, answer local queries via `query`, merge remote payloads via semilattice
supremum `(· ⊔ ·)`, and advance monotonically across local updates (`s ≤ update op s`). -/
structure CvRDT (S Op Q : Type*) [SemilatticeSup S] where
  /-- Initial state `s⁰` of every replica. -/
  init : S
  /-- Side-effect-free local query `q : S → Q`. -/
  query : S → Q
  /-- Local mutating update operation `u : Op → S → S`. -/
  update : Op → S → S
  /-- Monotonicity (inflationarity) of updates in the semilattice: `s ≤ update op s`. -/
  update_infl : ∀ op s, s ≤ update op s

/-- An in-flight gossip packet addressed to `dest`, carrying state `payload : S` together with the
ghost causal history `ghostHist` of update identifiers reflected in `payload`
([ShapiroPreguicaBaqueroZawirski2011], §2.1, Definition 2.1, p. 5). Note that replica merge steps
inspect only `dest` and `payload`; `ghostHist` is purely a specification field. -/
@[ext]
structure GossipPacket (P UId S : Type*) where
  /-- Recipient replica identity. -/
  dest : P
  /-- Transmitted semilattice state payload. -/
  payload : S
  /-- Ghost causal history of updates reflected in `payload` (never read by protocol logic). -/
  ghostHist : Finset UId
  deriving @[expose] DecidableEq

/-- Global configuration of an asynchronous state-based `CvRDT` gossip network. -/
@[ext]
structure GossipState (P UId S : Type*) where
  /-- Current semilattice state at each replica. -/
  replica : P → S
  /-- Ghost causal history `c_p` of update identifiers delivered at each replica. -/
  history : P → Finset UId
  /-- Unordered multiset of in-flight state gossip packets. -/
  inFlight : Multiset (GossipPacket P UId S)
  /-- Ghost set of unique update identifiers generated so far across all replicas. -/
  generated : Finset UId
  /-- Ghost map recording the post-update state created when each `uid` executed at its source. -/
  postState : UId → S

/-- Transition labels of the asynchronous `CvRDT` gossip network: local updates, point-to-point
state gossip sends, consuming merges, duplicate-preserving merges, and packet drops. -/
inductive GossipAction (P UId Op S : Type*) where
  /-- Replica `p` executes `op` locally with fresh update identifier `uid`. -/
  | update (p : P) (uid : UId) (op : Op)
  /-- Replica `src` sends its current state to neighbor `dst`. -/
  | send (src dst : P)
  /-- Replica `pkt.dest` merges `pkt.payload` via `(· ⊔ ·)` and consumes `pkt` from `inFlight`. -/
  | mergeConsume (pkt : GossipPacket P UId S)
  /-- Replica `pkt.dest` merges `pkt.payload` via `(· ⊔ ·)` while keeping `pkt` in `inFlight`
  (modeling arbitrary network packet duplication). -/
  | mergeDuplicate (pkt : GossipPacket P UId S)
  /-- Network drops an in-flight packet `pkt` (modeling lossy links or temporary partitions). -/
  | drop (pkt : GossipPacket P UId S)
  deriving @[expose] DecidableEq

section CvRDTGossip

variable {P UId S Op Q : Type*} [DecidableEq P] [DecidableEq UId] [DecidableEq S]
  [SemilatticeSup S]

/-- Initial global gossip configuration for `C : CvRDT S Op Q`: all replicas start at `C.init` with
empty causal histories and empty channels. -/
@[expose]
def CvRDT.gossipInit (C : CvRDT S Op Q) : GossipState P UId S where
  replica := fun _ => C.init
  history := fun _ => ∅
  inFlight := 0
  generated := ∅
  postState := fun _ => C.init

/-- Deterministic state update for one `GossipAction` of `C : CvRDT S Op Q`. -/
@[expose]
def CvRDT.gossipStep (C : CvRDT S Op Q) (s : GossipState P UId S) :
    GossipAction P UId Op S → GossipState P UId S
  | .update p uid op =>
      let s' := C.update op (s.replica p)
      { replica := Function.update s.replica p s'
        history := Function.update s.history p (insert uid (s.history p))
        inFlight := s.inFlight
        generated := insert uid s.generated
        postState := Function.update s.postState uid s' }
  | .send src dst =>
      { s with inFlight := ⟨dst, s.replica src, s.history src⟩ ::ₘ s.inFlight }
  | .mergeConsume pkt =>
      let q := pkt.dest
      { s with
        replica := Function.update s.replica q (s.replica q ⊔ pkt.payload)
        history := Function.update s.history q (s.history q ∪ pkt.ghostHist)
        inFlight := s.inFlight.erase pkt }
  | .mergeDuplicate pkt =>
      let q := pkt.dest
      { s with
        replica := Function.update s.replica q (s.replica q ⊔ pkt.payload)
        history := Function.update s.history q (s.history q ∪ pkt.ghostHist) }
  | .drop pkt =>
      { s with inFlight := s.inFlight.erase pkt }

/-- Enabledness guard for `GossipAction` over directed communication graph `G : Digraph P`. -/
@[expose]
def CvRDT.GossipEnabled (_C : CvRDT S Op Q) (G : Digraph P) (s : GossipState P UId S) :
    GossipAction P UId Op S → Prop
  | .update _ uid _ => uid ∉ s.generated
  | .send src dst => G.Adj src dst
  | .mergeConsume pkt => pkt ∈ s.inFlight
  | .mergeDuplicate pkt => pkt ∈ s.inFlight
  | .drop pkt => pkt ∈ s.inFlight

instance (C : CvRDT S Op Q) (G : Digraph P) [DecidableRel G.Adj] (s : GossipState P UId S) :
    DecidablePred (C.GossipEnabled G s) := fun act =>
  match act with
  | .update _ _ _ => inferInstanceAs (Decidable (_ ∉ _))
  | .send _ _ => inferInstanceAs (Decidable (G.Adj _ _))
  | .mergeConsume _ => inferInstanceAs (Decidable (_ ∈ _))
  | .mergeDuplicate _ => inferInstanceAs (Decidable (_ ∈ _))
  | .drop _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Asynchronous gossip labelled transition system (`Cslib.LTS`) of `C : CvRDT S Op Q` over
communication graph `G : Digraph P`. -/
@[expose]
def CvRDT.gossipLTS (C : CvRDT S Op Q) (G : Digraph P) :
    LTS (GossipState P UId S) (GossipAction P UId Op S) where
  Tr s act s' := C.GossipEnabled G s act ∧ s' = C.gossipStep s act

/-- Fold a finite list of `GossipAction`s starting from `s₀`. -/
@[expose]
def CvRDT.gossipRun (C : CvRDT S Op Q) (s₀ : GossipState P UId S)
    (xl : List (GossipAction P UId Op S)) : GossipState P UId S :=
  xl.foldl C.gossipStep s₀

/-- Check whether every action in `xl` is enabled from `s₀` over communication graph `G`. -/
@[expose]
def CvRDT.gossipValidTrace (C : CvRDT S Op Q) (G : Digraph P) :
    GossipState P UId S → List (GossipAction P UId Op S) → Prop
  | _, [] => True
  | s, act :: xl => C.GossipEnabled G s act ∧ C.gossipValidTrace G (C.gossipStep s act) xl

instance instDecidableGossipValidTrace (C : CvRDT S Op Q) (G : Digraph P) [DecidableRel G.Adj]
    (s : GossipState P UId S) :
    (xl : List (GossipAction P UId Op S)) → Decidable (C.gossipValidTrace G s xl)
  | [] => isTrue trivial
  | act :: xl =>
      letI := instDecidableGossipValidTrace C G (C.gossipStep s act) xl
      inferInstanceAs
        (Decidable (C.GossipEnabled G s act ∧ C.gossipValidTrace G (C.gossipStep s act) xl))

/-- Equivalence between `LTS.MTr` on `C.gossipLTS G` and `C.gossipValidTrace` + `C.gossipRun`. -/
theorem CvRDT.gossipLTS_mTr_iff (C : CvRDT S Op Q) (G : Digraph P)
    (s₀ : GossipState P UId S) (xl : List (GossipAction P UId Op S)) (s : GossipState P UId S) :
    (C.gossipLTS G).MTr s₀ xl s ↔ C.gossipValidTrace G s₀ xl ∧ s = C.gossipRun s₀ xl := by
  induction xl generalizing s₀ with
  | nil => exact ⟨fun | .refl => ⟨trivial, rfl⟩, fun ⟨_, h⟩ => h ▸ .refl⟩
  | cons act xl ih =>
    exact
      ⟨fun | .stepL htr hmtr =>
             let ⟨hv, hs⟩ := htr.2 ▸ (ih _).mp hmtr
             ⟨⟨htr.1, hv⟩, hs⟩,
       fun ⟨⟨hen, hv⟩, h⟩ => .stepL ⟨hen, rfl⟩ ((ih _).mpr ⟨hv, h⟩)⟩

private structure GossipInv (C : CvRDT S Op Q) (s : GossipState P UId S) : Prop where
  hist_sub : ∀ p, s.history p ⊆ s.generated
  pkt_sub : ∀ pkt ∈ s.inFlight, pkt.ghostHist ⊆ s.generated
  rep_eq : ∀ p, s.replica p = evalHistory C.init s.postState (s.history p)
  pkt_eq : ∀ pkt ∈ s.inFlight, pkt.payload = evalHistory C.init s.postState pkt.ghostHist

omit [DecidableEq P] [DecidableEq UId] [DecidableEq S] in
private theorem gossipInv_init (C : CvRDT S Op Q) :
    GossipInv C (C.gossipInit : GossipState P UId S) where
  hist_sub _ := Finset.Subset.refl _
  pkt_sub _ hp := by simp [CvRDT.gossipInit] at hp
  rep_eq _ := by simp [CvRDT.gossipInit]
  pkt_eq _ hp := by simp [CvRDT.gossipInit] at hp

private theorem gossipInv_step (C : CvRDT S Op Q) {G : Digraph P}
    {s : GossipState P UId S} {act : GossipAction P UId Op S}
    (hinv : GossipInv C s) (hen : C.GossipEnabled G s act) :
    GossipInv C (C.gossipStep s act) := by
  have hmerge : ∀ pkt ∈ s.inFlight,
      (∀ q, Function.update s.history pkt.dest (s.history pkt.dest ∪ pkt.ghostHist) q ⊆
        s.generated) ∧
      (∀ q, Function.update s.replica pkt.dest (s.replica pkt.dest ⊔ pkt.payload) q =
        evalHistory C.init s.postState
          (Function.update s.history pkt.dest (s.history pkt.dest ∪ pkt.ghostHist) q)) := by
    intro pkt hpkt
    refine ⟨fun q => ?_, fun q => ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs with hq
    · exact Finset.union_subset (hinv.hist_sub _) (hinv.pkt_sub pkt hpkt)
    · exact hinv.hist_sub q
    · simp [evalHistory_union, ← hinv.rep_eq pkt.dest, ← hinv.pkt_eq pkt hpkt]
    · exact hinv.rep_eq q
  cases act with
  | update p uid op =>
    have hcongr {H : Finset UId} (hsub : H ⊆ s.generated) :
        evalHistory C.init (Function.update s.postState uid (C.update op (s.replica p))) H =
          evalHistory C.init s.postState H :=
      evalHistory_congr C.init fun u hu =>
        Function.update_of_ne (fun heq => hen (heq ▸ hsub hu : uid ∈ _)) _ _
    refine ⟨fun q => ?_,
      fun pkt hpkt => (hinv.pkt_sub pkt hpkt).trans (Finset.subset_insert uid s.generated),
      fun q => ?_,
      fun pkt hpkt => (hinv.pkt_eq pkt hpkt).trans (hcongr (hinv.pkt_sub pkt hpkt)).symm⟩
    · rcases eq_or_ne q p with rfl | hqp
      · simpa only [CvRDT.gossipStep, Function.update_self] using
          Finset.insert_subset_insert uid (hinv.hist_sub q)
      · simpa only [CvRDT.gossipStep, Function.update_of_ne hqp] using
          (hinv.hist_sub q).trans (Finset.subset_insert uid s.generated)
    · rcases eq_or_ne q p with rfl | hqp
      · simp only [CvRDT.gossipStep, Function.update_self, evalHistory_insert,
          hcongr (hinv.hist_sub q), ← hinv.rep_eq q]
        exact (sup_of_le_left (C.update_infl op (s.replica q))).symm
      · simpa only [CvRDT.gossipStep, Function.update_of_ne hqp,
          hcongr (hinv.hist_sub q)] using hinv.rep_eq q
  | send src dst =>
    refine ⟨hinv.hist_sub, fun pkt hpkt => ?_, hinv.rep_eq, fun pkt hpkt => ?_⟩
    · exact (Multiset.mem_cons.mp hpkt).elim (fun h => h ▸ hinv.hist_sub src) (hinv.pkt_sub pkt)
    · exact (Multiset.mem_cons.mp hpkt).elim (fun h => h ▸ hinv.rep_eq src) (hinv.pkt_eq pkt)
  | mergeConsume pkt =>
    exact ⟨(hmerge pkt hen).1, fun m hm => hinv.pkt_sub m (Multiset.mem_of_mem_erase hm),
      (hmerge pkt hen).2, fun m hm => hinv.pkt_eq m (Multiset.mem_of_mem_erase hm)⟩
  | mergeDuplicate pkt =>
    exact ⟨(hmerge pkt hen).1, hinv.pkt_sub, (hmerge pkt hen).2, hinv.pkt_eq⟩
  | drop pkt =>
    exact ⟨hinv.hist_sub, fun m hm => hinv.pkt_sub m (Multiset.mem_of_mem_erase hm),
      hinv.rep_eq, fun m hm => hinv.pkt_eq m (Multiset.mem_of_mem_erase hm)⟩

private theorem gossipInv_mTr (C : CvRDT S Op Q) {G : Digraph P}
    {s₀ s : GossipState P UId S} {xl : List (GossipAction P UId Op S)}
    (hinv₀ : GossipInv C s₀) (hmtr : (C.gossipLTS G).MTr s₀ xl s) :
    GossipInv C s := by
  induction hmtr with
  | refl => exact hinv₀
  | stepL htr _ ih =>
    rcases htr with ⟨hen, rfl⟩
    exact ih (gossipInv_step C hinv₀ hen)

/-- Semilattice causal-history invariant step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §2.3, Theorem 2.1, pp. 6–7): in any finite execution of
`C.gossipLTS G` from `C.gossipInit`, each replica's concrete payload equals the semilattice
supremum `evalHistory C.init s.postState (s.history p)` of its delivered update history. -/
theorem CvRDT.replica_eq_evalHistory (C : CvRDT S Op Q) {G : Digraph P}
    {xl : List (GossipAction P UId Op S)} {s : GossipState P UId S}
    (hmtr : (C.gossipLTS G).MTr C.gossipInit xl s) (p : P) :
    s.replica p = evalHistory C.init s.postState (s.history p) :=
  (gossipInv_mTr C (gossipInv_init C) hmtr).rep_eq p

/-- State-based Strong Eventual Consistency (`SEC`) strong-convergence step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §2.2 Definition 2.3 & §2.3 Theorem 2.1, pp. 5–7): along any
finite execution of `C.gossipLTS G` (allowing arbitrary packet delay, reordering, loss, and
duplication), any two replicas `p` and `q` that have delivered the same update set (`s.history p =
s.history q`) have identical states (`s.replica p = s.replica q`) and identical query results. -/
theorem CvRDT.strong_convergence (C : CvRDT S Op Q) {G : Digraph P}
    {xl : List (GossipAction P UId Op S)} {s : GossipState P UId S}
    (hmtr : (C.gossipLTS G).MTr C.gossipInit xl s) {p q : P}
    (hhist : s.history p = s.history q) :
    s.replica p = s.replica q ∧ C.query (s.replica p) = C.query (s.replica q) := by
  have hrep : s.replica p = s.replica q := by
    rw [C.replica_eq_evalHistory hmtr p, C.replica_eq_evalHistory hmtr q, hhist]
  exact ⟨hrep, congrArg C.query hrep⟩

/-- A pure-gossip (no-update) reachability wave from `s` to `s'` preserving `generated`,
monotonically inflating every replica's state and history, and respecting any global upper bound. -/
private structure GossipWave (C : CvRDT S Op Q) (G : Digraph P)
    (s s' : GossipState P UId S) : Prop where
  mtr : ∃ xl, (C.gossipLTS G).MTr s xl s'
  gen_eq : s'.generated = s.generated
  rep_mono : ∀ w, s.replica w ≤ s'.replica w
  hist_mono : ∀ w, s.history w ⊆ s'.history w
  rep_ub : ∀ b, (∀ w, s.replica w ≤ b) → ∀ w, s'.replica w ≤ b
  hist_ub : ∀ H, (∀ w, s.history w ⊆ H) → ∀ w, s'.history w ⊆ H

private theorem GossipWave.refl (C : CvRDT S Op Q) (G : Digraph P)
    (s : GossipState P UId S) : GossipWave C G s s where
  mtr := ⟨[], LTS.MTr.refl⟩
  gen_eq := rfl
  rep_mono _ := le_rfl
  hist_mono _ := Finset.Subset.refl _
  rep_ub _ hb := hb
  hist_ub _ hH := hH

private theorem GossipWave.trans {C : CvRDT S Op Q} {G : Digraph P}
    {s₁ s₂ s₃ : GossipState P UId S}
    (h₁ : GossipWave C G s₁ s₂) (h₂ : GossipWave C G s₂ s₃) :
    GossipWave C G s₁ s₃ where
  mtr :=
    let ⟨xl₁, hm₁⟩ := h₁.mtr
    let ⟨xl₂, hm₂⟩ := h₂.mtr
    ⟨xl₁ ++ xl₂, LTS.MTr.comp (C.gossipLTS G) hm₁ hm₂⟩
  gen_eq := h₂.gen_eq.trans h₁.gen_eq
  rep_mono w := le_trans (h₁.rep_mono w) (h₂.rep_mono w)
  hist_mono w := Finset.Subset.trans (h₁.hist_mono w) (h₂.hist_mono w)
  rep_ub b hb := h₂.rep_ub b (h₁.rep_ub b hb)
  hist_ub H hH := h₂.hist_ub H (h₁.hist_ub H hH)

private theorem gossip_edge_hop (C : CvRDT S Op Q) {G : Digraph P}
    (s : GossipState P UId S) {u v : P} (hadj : G.Adj u v) :
    ∃ s' : GossipState P UId S,
      GossipWave C G s s' ∧ s.replica u ≤ s'.replica v ∧ s.history u ⊆ s'.history v := by
  let pkt : GossipPacket P UId S := ⟨v, s.replica u, s.history u⟩
  let s₁ := C.gossipStep s (.send u v)
  let s₂ := C.gossipStep s₁ (.mergeConsume pkt)
  refine ⟨s₂, ⟨⟨[.send u v, .mergeConsume pkt],
    LTS.MTr.stepL ⟨hadj, rfl⟩ (LTS.MTr.stepL ⟨Multiset.mem_cons_self pkt s.inFlight, rfl⟩
      LTS.MTr.refl)⟩, rfl, fun w => ?_, fun w => ?_, fun b hb w => ?_, fun H hH w => ?_⟩, ?_, ?_⟩
  all_goals simp only [s₂, s₁, CvRDT.gossipStep, pkt, Function.update_apply]
  · split_ifs with hwv <;> simp [hwv]
  · split_ifs with hwv <;> simp [hwv]
  · split_ifs <;> simp [hb]
  · split_ifs <;> simp [hH]
  · exact le_sup_right
  · exact Finset.subset_union_right

private theorem gossip_walk_propagate (C : CvRDT S Op Q) {G : Digraph P}
    {u v : P} (hpath : Relation.ReflTransGen G.Adj u v) (s : GossipState P UId S) :
    ∃ s' : GossipState P UId S,
      GossipWave C G s s' ∧ s.replica u ≤ s'.replica v ∧ s.history u ⊆ s'.history v := by
  induction hpath generalizing s with
  | refl => exact ⟨s, GossipWave.refl C G s, le_rfl, Finset.Subset.refl _⟩
  | tail _ hadj ih =>
    obtain ⟨s₁, hw₁, hu_rep, hu_hist⟩ := ih s
    obtain ⟨s₂, hw₂, hmid_rep, hmid_hist⟩ := gossip_edge_hop C s₁ hadj
    exact ⟨s₂, hw₁.trans hw₂, le_trans hu_rep hmid_rep, Finset.Subset.trans hu_hist hmid_hist⟩

private theorem gossip_propagate_list (C : CvRDT S Op Q) {G : Digraph P}
    (hreach : ∀ p q : P, Relation.ReflTransGen G.Adj p q)
    (pairs : List (P × P)) (s : GossipState P UId S) :
    ∃ s' : GossipState P UId S,
      GossipWave C G s s' ∧
      ∀ p q, (p, q) ∈ pairs → s.replica p ≤ s'.replica q ∧ s.history p ⊆ s'.history q := by
  induction pairs generalizing s with
  | nil => exact ⟨s, GossipWave.refl C G s, by simp⟩
  | cons hd tl ih =>
    obtain ⟨u, v⟩ := hd
    obtain ⟨s₁, hw₁, huv_rep, huv_hist⟩ := gossip_walk_propagate C (hreach u v) s
    obtain ⟨s₂, hw₂, htl⟩ := ih s₁
    refine ⟨s₂, hw₁.trans hw₂, fun p q hpq => ?_⟩
    rcases List.mem_cons.mp hpq with hhd | hmem_tl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhd
      exact ⟨le_trans huv_rep (hw₂.rep_mono q), Finset.Subset.trans huv_hist (hw₂.hist_mono q)⟩
    · obtain ⟨hr, hh⟩ := htl p q hmem_tl
      exact ⟨le_trans (hw₁.rep_mono p) hr, Finset.Subset.trans (hw₁.hist_mono p) hh⟩

/-- Strongly connected gossip eventual-convergence step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §2.3 Theorem 2.1, pp. 6–7;
[ShapiroPreguicaBaqueroZawirski2011R], §2.3.1 Proposition 2.1, p. 10): from any state `s` over a
finite strongly connected graph `G : Digraph P` (`∀ p q, Relation.ReflTransGen G.Adj p q`), there
exists a finite gossip wave with no new client updates reaching `s'` where every replica holds the
global supremum `Finset.univ.sup' Finset.univ_nonempty s.replica` and the global history union
`Finset.univ.biUnion s.history`. -/
theorem CvRDT.converge_of_allPairsReachable [Fintype P] [Nonempty P]
    (C : CvRDT S Op Q) {G : Digraph P}
    (hreach : ∀ p q : P, Relation.ReflTransGen G.Adj p q)
    (s : GossipState P UId S) :
    ∃ (xl : List (GossipAction P UId Op S)) (s' : GossipState P UId S),
      (C.gossipLTS G).MTr s xl s' ∧
      s'.generated = s.generated ∧
      (∀ p : P, s'.replica p = Finset.univ.sup' Finset.univ_nonempty s.replica) ∧
      (∀ p : P, s'.history p = Finset.univ.biUnion s.history) := by
  let allPairs : List (P × P) := ((Finset.univ : Finset P) ×ˢ (Finset.univ : Finset P)).toList
  have hmem (q p : P) : (q, p) ∈ allPairs :=
    Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ q, Finset.mem_univ p⟩)
  obtain ⟨s', hw, hpairs⟩ := gossip_propagate_list C hreach allPairs s
  obtain ⟨xl, hmtr⟩ := hw.mtr
  exact ⟨xl, s', hmtr, hw.gen_eq,
    fun p => le_antisymm
      (hw.rep_ub _ (fun w => Finset.le_sup' s.replica (Finset.mem_univ w)) p)
      (Finset.sup'_le _ _ fun q _ => (hpairs q p (hmem q p)).1),
    fun p => Finset.Subset.antisymm
      (hw.hist_ub _ (fun w => Finset.subset_biUnion_of_mem s.history (Finset.mem_univ w)) p)
      (Finset.biUnion_subset.mpr fun q _ => (hpairs q p (hmem q p)).2)⟩

end CvRDTGossip

end Cslib.Distributed.CRDT
