/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.DijkstraScholten.Basic
public import Mathlib.Data.Finset.Card

/-!
# Structural invariants of the Dijkstra–Scholten overlay

This module defines the ghost-free accounting measures and proves the foundational reachability
invariants for the asynchronous single-parent Dijkstra–Scholten overlay defined in
`CslibFrontier/Computability/Distributed/DijkstraScholten/Basic.lean`, as a milestone step toward
`#7286` after [DijkstraScholten1980] (`EWD687a - 1`–`5`, PDF pp. 4–8):

1. **Root invariance (`Reachable.root_parent_eq_none`):** `root` never acquires a `parent` pointer.
2. **Neutrality invariant (`Reachable.neutral_of_parent_none`, `Reachable.attach_iff`):** every
   detached non-root process (`parent = none`) is idle with zero deficit (single-parent counterpart
   of invariant P3 in `EWD687a - 2`, PDF p. 5).
3. **Exact deficit conservation (`Reachable.deficit_eq_inFlight_add_children`):** for every `p`,
   `deficit p = inFlightBasicFrom p + inFlightSignalTo p + (children root p).card`, implying that
   zero-deficit processes have no attached children (`Reachable.parent_ne_of_deficit_eq_zero`).

## Main definitions

* `Cslib.Distributed.DijkstraScholten.State.inFlightBasicFrom`: count of in-flight basic messages
  sent by `p`.
* `Cslib.Distributed.DijkstraScholten.State.inFlightSignalTo`,
  `Cslib.Distributed.DijkstraScholten.State.inFlightSignals`: per-recipient and total in-flight
  signal counts.
* `Cslib.Distributed.DijkstraScholten.State.children`: set of non-root processes `q` with
  `parent q = some p`.
* `Cslib.Distributed.DijkstraScholten.State.engagedNodes`,
  `Cslib.Distributed.DijkstraScholten.State.engagedCount`: non-root processes currently engaged in
  the tree (`parent ≠ none`) and their count.
* `Cslib.Distributed.DijkstraScholten.State.drainMeasure`: exact potential
  `2 * engagedCount + inFlightSignals` strictly decreasing during signal/detach draining.
* `Cslib.Distributed.DijkstraScholten.State.ancestor?`: `k`-hop `parent`-pointer walk from `p`.

## Main results

* `Cslib.Distributed.DijkstraScholten.Reachable.root_parent_eq_none`: `root` never acquires a
  `parent` pointer in any reachable configuration.
* `Cslib.Distributed.DijkstraScholten.Reachable.neutral_of_parent_none`,
  `Cslib.Distributed.DijkstraScholten.Reachable.attach_iff`: detached non-root processes are idle
  with zero deficit, matching full local neutrality.
* `Cslib.Distributed.DijkstraScholten.Reachable.deficit_eq_inFlight_add_children`: exact
  per-process deficit conservation across in-flight messages, signals, and tree children.
* `Cslib.Distributed.DijkstraScholten.Reachable.parent_ne_of_deficit_eq_zero`: zero-deficit
  processes have no attached children.

## References

* [E. W. Dijkstra, C. S. Scholten,
  *Termination Detection for Diffusing Computations*][DijkstraScholten1980]
-/

public section

namespace Cslib.Distributed.DijkstraScholten

namespace State

variable {P : Type*}

/-- Number of in-flight basic messages sent by `p`. -/
@[expose]
def inFlightBasicFrom [DecidableEq P] (s : State P) (p : P) : ℕ :=
  (s.basicMsgs.filter fun m => m.src = p).card

/-- Number of in-flight acknowledgement signals addressed to `p`. -/
@[expose]
def inFlightSignalTo [DecidableEq P] (s : State P) (p : P) : ℕ :=
  s.signals.count p

/-- Total number of acknowledgement signals currently in flight. -/
@[expose]
def inFlightSignals (s : State P) : ℕ :=
  s.signals.card

/-- Finite set of non-root processes `q` currently attached with `parent = some p`. -/
@[expose]
def children [Fintype P] [DecidableEq P] (s : State P) (root p : P) : Finset P :=
  Finset.univ.filter fun q => q ≠ root ∧ (s.proc q).parent = some p

/-- Finite set of non-root processes currently engaged in the tree (`parent ≠ none`). -/
@[expose]
def engagedNodes [Fintype P] [DecidableEq P] (s : State P) (root : P) : Finset P :=
  Finset.univ.filter fun p => p ≠ root ∧ (s.proc p).parent ≠ none

/-- Number of non-root processes currently engaged in the tree. -/
@[expose]
def engagedCount [Fintype P] [DecidableEq P] (s : State P) (root : P) : ℕ :=
  (s.engagedNodes root).card

/-- Strict termination potential for control-traffic draining once basic computation ceases:
each `detach` reduces `engagedCount` by `1` and emits `1` signal (net `-1`), while each
`recvSignal` consumes `1` signal (net `-1`). -/
@[expose]
def drainMeasure [Fintype P] [DecidableEq P] (s : State P) (root : P) : ℕ :=
  2 * s.engagedCount root + s.inFlightSignals

/-- Follow `parent` pointers from `p` for `k` hops, returning `none` if `parent = none` is hit
before `k` hops complete. -/
@[expose]
def ancestor? (s : State P) : ℕ → P → Option P
  | 0, p => some p
  | k + 1, p =>
    match (s.proc p).parent with
    | none => none
    | some q => s.ancestor? k q

@[simp]
theorem ancestor?_zero (s : State P) (p : P) : s.ancestor? 0 p = some p := rfl

/-! ### State-level parent and deficit frame lemmas -/

private theorem parent_eq_of_update_same_parent [DecidableEq P] (s : State P)
    (u : P) (act : Bool) (defc : ℕ) (q : P) :
    (Function.update s.proc u { active := act, deficit := defc, parent := (s.proc u).parent }
      q).parent = (s.proc q).parent := by
  by_cases hq : q = u <;> simp [hq]

private theorem deficit_eq_of_update_same_deficit [DecidableEq P] (s : State P)
    (u : P) (act : Bool) (par : Option P) (q : P) :
    (Function.update s.proc u { active := act, deficit := (s.proc u).deficit, parent := par }
      q).deficit = (s.proc q).deficit := by
  by_cases hq : q = u <;> simp [Function.update, hq]

/-- `sendBasicState` preserves every process's `parent` pointer. -/
@[simp]
theorem sendBasicState_parent [DecidableEq P] (s : State P) (src dst q : P) :
    ((s.sendBasicState src dst).proc q).parent = (s.proc q).parent :=
  parent_eq_of_update_same_parent s src (s.proc src).active ((s.proc src).deficit + 1) q

/-- `becomeIdleState` preserves every process's `parent` pointer. -/
@[simp]
theorem becomeIdleState_parent [DecidableEq P] (s : State P) (p q : P) :
    ((s.becomeIdleState p).proc q).parent = (s.proc q).parent :=
  parent_eq_of_update_same_parent s p false (s.proc p).deficit q

/-- `recvSignalState` preserves every process's `parent` pointer. -/
@[simp]
theorem recvSignalState_parent [DecidableEq P] (s : State P) (p q : P) :
    ((s.recvSignalState p).proc q).parent = (s.proc q).parent :=
  parent_eq_of_update_same_parent s p (s.proc p).active ((s.proc p).deficit - 1) q

/-- Non-attaching `recvBasicState` preserves every process's `parent` pointer. -/
theorem recvBasicState_parent_of_not_attach [DecidableEq P] (s : State P) {root src dst : P}
    (h : ¬ (dst ≠ root ∧ (s.proc dst).parent = none)) (q : P) :
    ((s.recvBasicState root src dst).proc q).parent = (s.proc q).parent := by
  simp only [recvBasicState, h, ↓reduceIte]
  exact parent_eq_of_update_same_parent s dst true (s.proc dst).deficit q

/-- `recvBasicState` preserves every process's `deficit`. -/
theorem recvBasicState_deficit [DecidableEq P] (s : State P) (root src dst p : P) :
    ((s.recvBasicState root src dst).proc p).deficit = (s.proc p).deficit := by
  simp only [recvBasicState]
  split_ifs <;> exact deficit_eq_of_update_same_deficit s dst true _ p

end State

/-! ### Structural invariants: root parent, neutrality (P3), and exact deficit conservation -/

private theorem children_congr {P : Type*} [Fintype P] [DecidableEq P] {s₁ s₂ : State P}
    (hpar : ∀ q, (s₁.proc q).parent = (s₂.proc q).parent) (root p : P) :
    s₁.children root p = s₂.children root p := by
  ext q
  simp only [State.children, Finset.mem_filter, Finset.mem_univ, true_and, hpar q]

private theorem trInv_root_parent {P : Type*} [DecidableEq P] (root : P) :
    (lts root).TrInv (fun s => (s.proc root).parent = none) := by
  intro s a s' htr hinv
  cases a with
  | sendBasic src dst =>
    obtain ⟨_, rfl⟩ := tr_sendBasic_iff.mp htr
    exact (s.sendBasicState_parent src dst root).trans hinv
  | recvBasic src dst =>
    obtain ⟨_, rfl⟩ := tr_recvBasic_iff.mp htr
    by_cases hatt : dst ≠ root ∧ (s.proc dst).parent = none
    · simp [State.recvBasicState, hatt, Function.update_of_ne hatt.1.symm, hinv]
    · exact (s.recvBasicState_parent_of_not_attach hatt root).trans hinv
  | becomeIdle p =>
    obtain ⟨_, rfl⟩ := tr_becomeIdle_iff.mp htr
    exact (s.becomeIdleState_parent p root).trans hinv
  | recvSignal p =>
    obtain ⟨_, rfl⟩ := tr_recvSignal_iff.mp htr
    exact (s.recvSignalState_parent p root).trans hinv
  | detach p q =>
    obtain ⟨_, rfl⟩ := tr_detach_iff.mp htr
    by_cases h : root = p <;> simp [State.detachState, h, hinv]

/-- `root` never acquires a `parent` pointer in any reachable configuration. -/
theorem Reachable.root_parent_eq_none {P : Type*} [DecidableEq P] {root : P} {s : State P}
    (hr : Reachable root s) : (s.proc root).parent = none :=
  let ⟨tr, hmtr⟩ := hr
  LTS.mtrInv_of_trInv (trInv_root_parent root) _ tr s hmtr rfl

private theorem trInv_neutral_of_parent_none {P : Type*} [DecidableEq P] (root : P) :
    (lts root).TrInv (fun s =>
      ∀ p, p ≠ root → (s.proc p).parent = none →
        (s.proc p).active = false ∧ (s.proc p).deficit = 0) := by
  intro s a s' htr hinv p hp hpar
  cases a with
  | sendBasic src dst =>
    obtain ⟨hact, rfl⟩ := tr_sendBasic_iff.mp htr
    simp only [State.sendBasicState] at hpar ⊢
    rcases eq_or_ne p src with rfl | h
    · simp [(hinv p hp (by simpa using hpar)).1] at hact
    · simpa [h] using hinv p hp (by simpa [h] using hpar)
  | recvBasic src dst =>
    obtain ⟨_, rfl⟩ := tr_recvBasic_iff.mp htr
    simp only [State.recvBasicState] at hpar ⊢
    split_ifs at hpar ⊢ with hatt <;> rcases eq_or_ne p dst with rfl | h
    · simp at hpar
    · simpa [h] using hinv p hp (by simpa [h] using hpar)
    · exact False.elim (hatt ⟨hp, by simpa using hpar⟩)
    · simpa [h] using hinv p hp (by simpa [h] using hpar)
  | becomeIdle q =>
    obtain ⟨_, rfl⟩ := tr_becomeIdle_iff.mp htr
    simp only [State.becomeIdleState] at hpar ⊢
    rcases eq_or_ne p q with rfl | h
    · simp [(hinv p hp (by simpa using hpar)).2]
    · simpa [h] using hinv p hp (by simpa [h] using hpar)
  | recvSignal q =>
    obtain ⟨_, rfl⟩ := tr_recvSignal_iff.mp htr
    simp only [State.recvSignalState] at hpar ⊢
    rcases eq_or_ne p q with rfl | h
    · obtain ⟨ha, hd⟩ := hinv p hp (by simpa using hpar)
      simp [ha, hd]
    · simpa [h] using hinv p hp (by simpa [h] using hpar)
  | detach q r =>
    obtain ⟨⟨_, hact, hdef, _⟩, rfl⟩ := tr_detach_iff.mp htr
    simp only [State.detachState] at hpar ⊢
    rcases eq_or_ne p q with rfl | h
    · simp [hact, hdef]
    · simpa [h] using hinv p hp (by simpa [h] using hpar)

/-- Single-parent counterpart of invariant P3 after [DijkstraScholten1980] (`EWD687a - 2`,
PDF p. 5) toward `#7286`: in any reachable state, every detached non-root process (`parent = none`)
is idle and has zero deficit. -/
theorem Reachable.neutral_of_parent_none {P : Type*} [DecidableEq P] {root : P} {s : State P}
    (hr : Reachable root s) {p : P} (hp : p ≠ root) (hpar : (s.proc p).parent = none) :
    (s.proc p).active = false ∧ (s.proc p).deficit = 0 :=
  let ⟨tr, hmtr⟩ := hr
  LTS.mtrInv_of_trInv (trInv_neutral_of_parent_none root) _ tr s hmtr
    (fun q hq _ => by simp [initState, hq]) p hp hpar

/-- In any reachable state, the tree-attachment check `dst ≠ root ∧ parent dst = none` is
equivalent to full local neutrality (`dst ≠ root ∧ active = false ∧ deficit = 0 ∧ parent = none`).
-/
theorem Reachable.attach_iff {P : Type*} [DecidableEq P] {root : P} {s : State P}
    (hr : Reachable root s) (dst : P) :
    (dst ≠ root ∧ (s.proc dst).parent = none) ↔
      (dst ≠ root ∧ (s.proc dst).active = false ∧ (s.proc dst).deficit = 0 ∧
        (s.proc dst).parent = none) :=
  ⟨fun ⟨hdst, hpar⟩ =>
    let ⟨ha, hd⟩ := hr.neutral_of_parent_none hdst hpar
    ⟨hdst, ha, hd, hpar⟩,
   fun ⟨hdst, _, _, hpar⟩ => ⟨hdst, hpar⟩⟩

private theorem children_attach {P : Type*} [Fintype P] [DecidableEq P] (s : State P)
    {root src dst : P} (hdst : dst ≠ root) (hpar : (s.proc dst).parent = none) (p : P) :
    ((s.recvBasicState root src dst).children root p).card =
      (if src = p then 1 else 0) + (s.children root p).card := by
  have hnotMem : dst ∉ s.children root p := by simp [State.children, hpar]
  have heq : (s.recvBasicState root src dst).children root p =
      if src = p then insert dst (s.children root p) else s.children root p := by
    ext q
    by_cases hq : q = dst <;>
      split_ifs with h <;> simp [State.children, State.recvBasicState, hdst, hpar, h, hq]
  rw [heq]
  split_ifs <;> simp [Finset.card_insert_of_notMem hnotMem, Nat.add_comm]

private theorem children_detach {P : Type*} [Fintype P] [DecidableEq P] (s : State P)
    {root p q : P} (hp : p ≠ root) (hpar : (s.proc p).parent = some q) (r : P) :
    ((s.detachState p q).children root r).card + (if q = r then 1 else 0) =
      (s.children root r).card := by
  have heq : (s.detachState p q).children root r =
      if q = r then (s.children root r).erase p else s.children root r := by
    ext x
    by_cases hx : x = p <;>
      split_ifs with hqr <;>
        simp [State.children, State.detachState, Function.update_apply, hpar, hqr, hx]
  rw [heq]
  split_ifs with hqr
  · exact Finset.card_erase_add_one (by simp [State.children, hp, hqr ▸ hpar])
  · simp

private theorem trInv_deficit_conservation {P : Type*} [Fintype P] [DecidableEq P] (root : P) :
    (lts root).TrInv (fun s =>
      ∀ p : P, (s.proc p).deficit =
        s.inFlightBasicFrom p + s.inFlightSignalTo p + (s.children root p).card) := by
  intro s a s' htr hinv p
  cases a with
  | sendBasic src dst =>
    obtain ⟨_, rfl⟩ := tr_sendBasic_iff.mp htr
    have hcons := hinv p
    have hbasic : (s.sendBasicState src dst).inFlightBasicFrom p =
        (if src = p then 1 else 0) + s.inFlightBasicFrom p := by
      simp only [State.inFlightBasicFrom, State.sendBasicState, Multiset.filter_cons,
        Multiset.card_add, apply_ite Multiset.card, Multiset.card_singleton, Multiset.card_zero]
    rw [hbasic, children_congr (s.sendBasicState_parent src dst) root p]
    simp only [State.sendBasicState, State.inFlightSignalTo] at hcons ⊢
    rcases eq_or_ne p src with rfl | h
    · simp only [Function.update_self, ↓reduceIte]; omega
    · simp only [Function.update_of_ne h, Ne.symm h, ↓reduceIte]; omega
  | recvBasic src dst =>
    obtain ⟨hmem, rfl⟩ := tr_recvBasic_iff.mp htr
    have hcons := hinv p
    have hbasic : s.inFlightBasicFrom p =
        (if src = p then 1 else 0) +
          ((s.basicMsgs.erase ⟨src, dst⟩).filter fun m => m.src = p).card := by
      conv_lhs => rw [State.inFlightBasicFrom, ← Multiset.cons_erase hmem]
      simp only [Multiset.filter_cons, Multiset.card_add, apply_ite Multiset.card,
        Multiset.card_singleton, Multiset.card_zero]
    rw [s.recvBasicState_deficit]
    by_cases hatt : dst ≠ root ∧ (s.proc dst).parent = none
    · rw [children_attach s hatt.1 hatt.2 p]
      simp only [State.recvBasicState, ite_eq_left hatt, State.inFlightBasicFrom,
        State.inFlightSignalTo] at hcons hbasic ⊢
      omega
    · rw [children_congr (s.recvBasicState_parent_of_not_attach hatt) root p]
      simp only [State.recvBasicState, ite_eq_right hatt, State.inFlightBasicFrom,
        State.inFlightSignalTo, Multiset.count_cons, eq_comm (a := p)] at hcons hbasic ⊢
      omega
  | becomeIdle q =>
    obtain ⟨_, rfl⟩ := tr_becomeIdle_iff.mp htr
    rw [children_congr (s.becomeIdleState_parent q) root p]
    simpa only [State.becomeIdleState, State.inFlightBasicFrom, State.inFlightSignalTo,
      State.deficit_eq_of_update_same_deficit s q false (s.proc q).parent p] using hinv p
  | recvSignal q =>
    obtain ⟨hmem, rfl⟩ := tr_recvSignal_iff.mp htr
    have hcons := hinv p
    have hsig : s.inFlightSignalTo p =
        (s.recvSignalState q).inFlightSignalTo p + if p = q then 1 else 0 := by
      simp only [State.inFlightSignalTo, State.recvSignalState]
      conv_lhs => rw [← Multiset.cons_erase hmem, Multiset.count_cons]
    rw [children_congr (s.recvSignalState_parent q) root p]
    rcases eq_or_ne p q with rfl | hp
    · simp only [State.recvSignalState, State.inFlightBasicFrom, Function.update_self,
        ↓reduceIte] at hcons hsig ⊢
      omega
    · simp only [State.recvSignalState, State.inFlightBasicFrom, Function.update_of_ne hp, hp,
        ↓reduceIte] at hcons hsig ⊢
      omega
  | detach q r =>
    obtain ⟨⟨hq, _, _, hpar⟩, rfl⟩ := tr_detach_iff.mp htr
    have hcons := hinv p
    have hch := children_detach s hq hpar p
    have hsig : (s.detachState q r).inFlightSignalTo p =
        s.inFlightSignalTo p + if p = r then 1 else 0 :=
      Multiset.count_cons p r s.signals
    have hdef : ((s.detachState q r).proc p).deficit = (s.proc p).deficit :=
      State.deficit_eq_of_update_same_deficit s q (s.proc q).active none p
    change _ = s.inFlightBasicFrom p + _ + _
    rw [hdef, hsig]
    simp only [eq_comm (a := p)]
    omega

/-- Exact per-process deficit conservation for the single-parent asynchronous overlay after
[DijkstraScholten1980] (`EWD687a - 1`–`5`, PDF pp. 4–8) toward `#7286`: in every reachable
configuration, `deficit p` equals the sum of in-flight basic messages from `p`, in-flight signals
to `p`, and non-root children currently holding `parent = some p`. -/
theorem Reachable.deficit_eq_inFlight_add_children {P : Type*} [Fintype P] [DecidableEq P]
    {root : P} {s : State P} (hr : Reachable root s) (p : P) :
    (s.proc p).deficit =
      s.inFlightBasicFrom p + s.inFlightSignalTo p + (s.children root p).card := by
  obtain ⟨tr, hmtr⟩ := hr
  refine LTS.mtrInv_of_trInv (trInv_deficit_conservation root) _ tr s hmtr (fun q => ?_) p
  simp [State.inFlightBasicFrom, State.inFlightSignalTo, State.children, initState]

/-- In any reachable configuration, a process with zero deficit has no attached children. -/
theorem Reachable.parent_ne_of_deficit_eq_zero {P : Type*} [Finite P] [DecidableEq P]
    {root : P} {s : State P} (hr : Reachable root s) {q : P}
    (hdef : (s.proc q).deficit = 0) (c : P) :
    (s.proc c).parent ≠ some q := by
  cases nonempty_fintype P
  intro hc
  rcases eq_or_ne c root with rfl | hcr
  · simp [hr.root_parent_eq_none] at hc
  · have hpos : 0 < (s.children root q).card :=
      Finset.card_pos.mpr ⟨c, by simp [State.children, hcr, hc]⟩
    have hcons := hr.deficit_eq_inFlight_add_children q
    omega

end Cslib.Distributed.DijkstraScholten
