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

/-!
# Mutual Emulation Between `CvRDT` and `CmRDT`

This module formalizes bidirectional state-based / operation-based CRDT emulations as foundational
steps toward #7502 (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011], §3.2, Theorems 3.1–3.2, and
[ShapiroPreguicaBaqueroZawirski2011R], §2.4, Specifications 3–4):

* `CvRDT.toCmRDT`: emulates any state-based `CvRDT` as an unconditionally commutative `CmRDT` by
  broadcasting post-update states and merging downstream via `(· ⊔ ·)`.
* `CmRDT.toCvRDT`: emulates any operation-based `CmRDT` as a state-based `CvRDT` over finite event
  sets `Finset Ev` ordered by `(⊆)` with merge `(· ∪ ·)`, querying via `CmRDT.evalCausalSet` over
  `deliverableEvents`.

## Main definitions

* `Cslib.Distributed.CRDT.CvRDT.toCmRDT`, `Cslib.Distributed.CRDT.CmRDT.toCvRDT`: bidirectional
  emulations between `CvRDT` and `CmRDT`.

## Main results

* `Cslib.Distributed.CRDT.CvRDT.toCmRDT_effectsCommute`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_source_step`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_foldl_eq_evalHistory`: op-based emulation of any `CvRDT`.
* `Cslib.Distributed.CRDT.CmRDT.toCvRDT_query_eq`: state-based emulation of any `CmRDT` on
  `deps`-closed histories.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/

public section

namespace Cslib.Distributed.CRDT

/-! ### Shapiro et al.'s `CvRDT` ↔ `CmRDT` Emulation Equivalence -/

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

/-- State-based `CvRDT` emulation of an operation-based `CmRDT` (step toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.2 Theorem 3.2, pp. 9–10;
[ShapiroPreguicaBaqueroZawirski2011R], §2.4.2 Specification 4, p. 13): replicas maintain known
unique events `M : Finset Ev` ordered by `(⊆)` with merge `(· ∪ ·)`, update locally by inserting a
newly generated event `insert e M`, and answer queries by evaluating `C` over the causally
deliverable subset `deliverableEvents deps M`. -/
@[expose]
noncomputable def CmRDT.toCvRDT {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (deps : Ev → Finset Ev) (effOf : Ev → Eff) :
    CvRDT (Finset Ev) Ev Q where
  init := ∅
  query M := C.query (C.evalCausalSet prec effOf (deliverableEvents deps M))
  update e M := insert e M
  update_infl e M := Finset.subset_insert e M

/-- On any `deps`-closed known-event history `M` whose concurrent events commute, the state-based
emulation `(C.toCvRDT prec deps effOf).query M` returns the exact same query result as applying `C`
along any causal linearization `l` of `M`. -/
theorem CmRDT.toCvRDT_query_eq {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (deps : Ev → Finset Ev) (hdeps_prec : ∀ e x, x ∈ deps e → prec x e)
    (effOf : Ev → Eff) {M : Finset Ev} (hclosed : ∀ e ∈ M, deps e ⊆ M)
    {l : List Ev} (hcomm : ConcurrentCommute C.effect prec effOf (M : Set Ev))
    (hl : IsCausalLinearization prec M l) :
    (C.toCvRDT prec deps effOf).query M =
      C.query (l.foldl (fun s e => C.effect (effOf e) s) C.init) := by
  simp only [CmRDT.toCvRDT, deliverableEvents_eq_self_of_closed prec deps hdeps_prec hclosed]
  exact congrArg C.query (C.evalCausalSet_eq_foldl prec effOf hcomm hl)

end Cslib.Distributed.CRDT
