/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.CRDT.DeltaCRDT
import CslibFrontier.Computability.Distributed.CRDT.Registers
import CslibFrontier.Computability.Distributed.CRDT.RGA
import Mathlib.Tactic.FinCases

/-! Kernel-checked witnesses for `DeltaCRDT`, `Registers`, and `RGA` (checked as a `module` client
with ordinary imports):
1. `GCounter`, `PNCounter`, and `ORSetCv` `δ`-mutators, compact delta-support verification, and a
   `decide`-checked prefix delta-interval gossip convergence trace on `Fin 3` instantiating
   `DeltaMutator.strong_convergence` and `DeltaMutator.deltaInterval_causal_consistency`;
2. Non-causal single-delta reordering counterexample (`exists_singleDelta_noncausal_state`);
3. `LWWRegister` timestamp and lexicographic replica tie-breaking plus `LWWElementSet` concurrent
   equal-timestamp add-bias vs. remove-bias separation and `CvRDT.strong_convergence`;
4. `MVRegister` concurrent write preservation (`{10, 20}`) and causal overwrite retaining `{30}`
   even when merged with a stale ancestor;
5. `RGA` concurrent collaborative text editing over `List Char` converging to the exact same text
   under opposite causal linearizations, plus `rga_preserves_causal_insert_order`,
   `rga_concurrent_siblings_order`, `RGAState.delete_idem`, and `RGAState.tombstone_persistent`. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.DeltaCRDT

open Cslib Cslib.Distributed.CRDT

/-! ### 1. `GCounter` & `ORSetCv` `δ`-Mutators and Delta-Interval Convergence -/

/-- Complete 2-replica communication graph on `Fin 2`. -/
def fullGraph2 : Digraph (Fin 2) where
  Adj _ _ := True

instance : DecidableRel fullGraph2.Adj := fun _ _ => isTrue trivial

/-- Compact `GCounter (Fin 3)` and `ORSetCv (Fin 2) ℕ` delta-mutator decomposition checks:
`GCounter.deltaMutator` zeroes all peer slots while reproducing `GCounter.inc`, and
`ORSetCv.deltaMutator` emits single-tag add deltas and tombstone-only remove deltas. -/
theorem concrete_deltaMutators_verified :
    let gcD := GCounter.deltaMutator (Fin 3)
    let c0 : GCounter (Fin 3) := (GCounter.zero (Fin 3)).inc 1
    let d0 := gcD.delta 0 c0
    d0.counts 0 = 1 ∧ d0.counts 1 = 0 ∧ d0.counts 2 = 0 ∧
    (c0 ⊔ d0).value = 2 ∧
    (let orD := ORSetCv.deltaMutator (Fin 2) ℕ
     let s1 : ORSetCv (Fin 2) ℕ := (ORSetCv.empty).add 0 0 7
     let dAdd := orD.delta (.add 1 0 9) s1
     let dRem := orD.delta (.remove 7) s1
     dAdd.tombstones = ∅ ∧ dRem.entries = ∅ ∧
     (s1 ⊔ dAdd).elements = {7, 9} ∧ (s1 ⊔ dRem).elements = ∅) := by
  decide

/-- Prefix delta-interval gossip trace on `GCounter (Fin 2)`:
replica `0` increments twice (`uid = 10, 11`), ships contiguous prefix delta-interval `[0, 2)`
to replica `1`, replica `1` merges it, increments (`uid = 20`), and ships contiguous prefix
`[0, 2)` back to replica `0`. Both replicas converge to exact counter value `3` with causally
closed histories matching full-state `evalHistory`. -/
def gcDelta2 : DeltaMutator (GCounter.cvrdt (Fin 2)) := GCounter.deltaMutator (Fin 2)

def gcPkt0To1 : DeltaGossipPacket (Fin 2) ℕ (GCounter (Fin 2)) :=
  let s1 := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit [.update 0 10 0, .update 0 11 0]
  ⟨0, 1, deltaInterval ((s1.deltaBuf 0).map DeltaEntry.delta) 0 2,
    deltaIntervalHist (s1.deltaBuf 0) 0 2⟩

def gcPkt1To0 : DeltaGossipPacket (Fin 2) ℕ (GCounter (Fin 2)) :=
  let s2 := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit
    [.update 0 10 0, .update 0 11 0, .sendInterval 0 1 0 2, .mergeConsume gcPkt0To1,
     .update 1 20 1]
  ⟨1, 0, deltaInterval ((s2.deltaBuf 1).map DeltaEntry.delta) 0 2,
    deltaIntervalHist (s2.deltaBuf 1) 0 2⟩

def gcDeltaTrace : List (DeltaGossipAction (Fin 2) ℕ (Fin 2) (GCounter (Fin 2))) :=
  [.update 0 10 0,
   .update 0 11 0,
   .sendInterval 0 1 0 2,
   .mergeConsume gcPkt0To1,
   .update 1 20 1,
   .sendInterval 1 0 0 2,
   .mergeConsume gcPkt1To0]

theorem gcDeltaTrace_valid_and_converged :
    let sEnd := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit gcDeltaTrace
    gcDelta2.deltaGossipValidTrace fullGraph2 gcDelta2.deltaGossipInit gcDeltaTrace ∧
    sEnd.history 0 = {10, 11, 20} ∧
    sEnd.history 1 = {10, 11, 20} ∧
    (sEnd.replica 0).value = 3 ∧
    (sEnd.replica 1).value = 3 := by
  intro sEnd
  have hval : gcDelta2.deltaGossipValidTrace fullGraph2 gcDelta2.deltaGossipInit gcDeltaTrace := by
    simp only [gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, fullGraph2,
      DeltaMutator.deltaGossipValidTrace, DeltaMutator.deltaGossipRun, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, DeltaMutator.DeltaGossipEnabled, List.foldl_cons,
      List.foldl_nil, Function.update_self, List.nil_append, List.cons_append, List.length_cons,
      List.length_nil, Multiset.mem_cons_self, true_and, and_true]
    decide
  have hhist0 : sEnd.history 0 = {10, 11, 20} := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, deltaIntervalHist,
      List.foldl_cons, List.foldl_nil, Function.update_self, Function.update_of_ne, ne_eq,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, List.nil_append, List.cons_append,
      List.drop_zero, List.take_succ_cons, List.take_zero, Finset.empty_union]
    decide
  have hhist1 : sEnd.history 1 = {10, 11, 20} := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, deltaIntervalHist,
      List.foldl_cons, List.foldl_nil, Function.update_self, Function.update_of_ne, ne_eq,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, List.nil_append, List.cons_append,
      List.drop_zero, List.take_succ_cons, List.take_zero, Finset.empty_union]
    decide
  have hrep0 : (sEnd.replica 0).value = 3 := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, GCounter.deltaMutator,
      GCounter.cvrdt, GCounter.zero, GCounter.value, deltaInterval, deltaGroupJoin,
      List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, GCounter.counts_sup, bot_sup_eq, Pi.zero_apply]
    decide
  have hrep1 : (sEnd.replica 1).value = 3 := by
    simp only [sEnd, gcDelta2, gcDeltaTrace, gcPkt0To1, gcPkt1To0, DeltaMutator.deltaGossipRun,
      DeltaMutator.deltaGossipStep, DeltaMutator.deltaGossipInit, GCounter.deltaMutator,
      GCounter.cvrdt, GCounter.zero, GCounter.value, deltaInterval, deltaGroupJoin,
      List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append,
      Function.update_self, Function.update_of_ne, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, GCounter.counts_sup, bot_sup_eq, Pi.zero_apply]
    decide
  exact ⟨hval, hhist0, hhist1, hrep0, hrep1⟩

/-- Instantiate `DeltaMutator.strong_convergence` and
`DeltaMutator.deltaInterval_causal_consistency` on `gcDeltaTrace`. -/
theorem gcDeltaTrace_theorems_instantiated :
    let sEnd := gcDelta2.deltaGossipRun gcDelta2.deltaGossipInit gcDeltaTrace
    (sEnd.replica 0 = sEnd.replica 1 ∧
      (GCounter.cvrdt (Fin 2)).query (sEnd.replica 0) =
        (GCounter.cvrdt (Fin 2)).query (sEnd.replica 1)) ∧
    IsCausallyClosed (fun u v => u ∈ sEnd.deps v) (sEnd.history 0) ∧
    sEnd.replica 0 = evalHistory (GCounter.cvrdt (Fin 2)).init sEnd.postState (sEnd.history 0) := by
  intro sEnd
  have hv := gcDeltaTrace_valid_and_converged.1
  have hmtr : (gcDelta2.deltaGossipLTS fullGraph2).MTr gcDelta2.deltaGossipInit gcDeltaTrace sEnd :=
    (gcDelta2.deltaGossipLTS_mTr_iff fullGraph2 gcDelta2.deltaGossipInit gcDeltaTrace sEnd).mpr
      ⟨hv, rfl⟩
  have hhist : sEnd.history 0 = sEnd.history 1 := by
    rw [gcDeltaTrace_valid_and_converged.2.1, gcDeltaTrace_valid_and_converged.2.2.1]
  have hpre : ∀ act ∈ gcDeltaTrace, IsPrefixDeltaAction act := by
    intro act hact
    simp only [gcDeltaTrace, List.mem_cons, List.not_mem_nil, or_false] at hact
    rcases hact with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hcc := gcDelta2.deltaInterval_causal_consistency hmtr hpre 0
  exact ⟨gcDelta2.strong_convergence hmtr hhist, hcc.1, hcc.2⟩

/-! ### 2. Non-Causal Single-Delta Reordering Counterexample -/

/-- Instantiate `exists_singleDelta_noncausal_state` directly as a checked client witness. -/
theorem noncausal_single_delta_witness :
    let D := gsetDeltaMutator ℕ
    let G : Digraph (Fin 2) := ⟨fun _ _ => True⟩
    ∃ (xl : List (DeltaGossipAction (Fin 2) ℕ ℕ (Finset ℕ)))
      (s : DeltaGossipState (Fin 2) ℕ (Finset ℕ)),
      (D.deltaGossipLTS G).MTr D.deltaGossipInit xl s ∧
      20 ∈ s.replica 1 ∧ 10 ∉ s.replica 1 ∧
      ¬ IsCausallyClosed (fun u v => u ∈ s.deps v) (s.history 1) ∧
      s.replica 1 ≠ evalHistory (gsetCvRDT ℕ).init s.postState (s.history 1) :=
  exists_singleDelta_noncausal_state

/-! ### 3. `LWWRegister` and `LWWElementSet` Add-Bias vs. Remove-Bias Witnesses -/

/-- `LWWRegister` timestamp precedence and equal-timestamp replica tie-breaking, together with
`LWWElementSet` equal-timestamp separation showing `memAddBias` retains `7` while `memRemBias`
excludes `7` on the exact same merged state. -/
theorem lww_register_and_elementSet_witness :
    let eLow : LWWEntry ℕ (Fin 2) ℕ := ⟨⟨5, 0⟩, 100⟩
    let eTieHighRep : LWWEntry ℕ (Fin 2) ℕ := ⟨⟨5, 1⟩, 200⟩
    let eHighTs : LWWEntry ℕ (Fin 2) ℕ := ⟨⟨6, 0⟩, 300⟩
    (LWWRegister.ofEntry eLow ⊔ LWWRegister.ofEntry eTieHighRep).value = some 200 ∧
    (LWWRegister.ofEntry eTieHighRep ⊔ LWWRegister.ofEntry eHighTs).value = some 300 ∧
    (let s0 : LWWElementSet ℕ (Fin 2) ℕ := LWWElementSet.empty
     let ts : LWWStamp ℕ (Fin 2) := ⟨4, 1⟩
     let merged := (s0.add 7 ts) ⊔ (s0.remove 7 ts)
     merged.memAddBias 7 ∧ ¬ merged.memRemBias 7 ∧ ¬ s0.memAddBias 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg LWWRegister.value
      (LWWRegister.sup_wins_of_replica_lt (e₁ := ⟨⟨5, 0⟩, 100⟩) (e₂ := ⟨⟨5, 1⟩, 200⟩) rfl
        (by decide))
  · exact congrArg LWWRegister.value
      (LWWRegister.sup_wins_of_timestamp_lt (e₁ := ⟨⟨5, 1⟩, 200⟩) (e₂ := ⟨⟨6, 0⟩, 300⟩)
        (by decide))
  · exact LWWElementSet.addBias_wins_equal_ts _ 7 ⟨4, 1⟩ bot_le
  · exact LWWElementSet.remBias_wins_equal_ts _ 7 ⟨4, 1⟩ bot_le
  · intro h
    exact h.1 rfl

/-! ### 4. `MVRegister` Concurrent Preservation & Causal Overwrite Witnesses -/

/-- Two concurrent writes from replicas `0` and `1` are both preserved as `{10, 20}`, and a
subsequent causal write `30` overwrites both and resists resurrection upon merging the stale
ancestor `r1`. -/
theorem mvRegister_concurrent_and_overwrite_witness :
    let r0 : MVRegister (Fin 2) ℕ := MVRegister.empty
    let r1 := r0.assign 0 10
    let r2 := r0.assign 1 20
    let rMerged := r1 ⊔ r2
    let rFinal := rMerged.assign 0 30
    rMerged.values = {10, 20} ∧
    rFinal.values = {30} ∧
    (rFinal ⊔ r1).values = {30} := by
  intro r0 r1 r2 rMerged rFinal
  have hconc : rMerged.values = {10, 20} :=
    mvRegister_preserves_concurrent_writes r0 (by decide : (0 : Fin 2) ≠ 1) 10 20
  have hover := mvRegister_overwrites_causal_ancestor (le_sup_left : r1 ≤ rMerged) 0 30
  exact ⟨hconc, hover.1, hover.2⟩

/-! ### 5. `RGA` Concurrent Collaborative Text Editing Convergence & Order Preservation -/

/-- Four collaborative editing events on `Fin 2` replicas producing the word `"HI!"` with a
deleted typo `'X'`:
* `0`: replica `0` inserts `'H'` at head (`id = ⟨1, 0⟩`);
* `1` (`0 ≺ 1`): replica `0` inserts `'I'` after `'H'` (`id = ⟨2, 0⟩`);
* `2` (`0 ≺ 2`, concurrent with `1`): replica `1` concurrently inserts `'X'` after `'H'`
  (`id = ⟨2, 1⟩`, higher ID than `⟨2, 0⟩` so `'X'` orders before `'I'` until deleted);
* `3` (`2 ≺ 3`): replica `1` deletes `'X'` (`id = ⟨2, 1⟩`);
* `4` (`1 ≺ 4`): replica `0` inserts `'!'` after `'I'` (`id = ⟨3, 0⟩`). -/
def rgaEditPrec (a b : Fin 5) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)) ∨
  (a = 1 ∧ b = 4) ∨
  (a = 2 ∧ b = 3)

instance : DecidableRel rgaEditPrec := fun a b =>
  inferInstanceAs (Decidable ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)) ∨
    (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3)))

def rgaEditOp : Fin 5 → RGAOp (Fin 2) Char
  | 0 => .insertAfter none ⟨1, 0⟩ 'H'
  | 1 => .insertAfter (some ⟨1, 0⟩) ⟨2, 0⟩ 'I'
  | 2 => .insertAfter (some ⟨1, 0⟩) ⟨2, 1⟩ 'X'
  | 3 => .delete ⟨2, 1⟩
  | 4 => .insertAfter (some ⟨2, 0⟩) ⟨3, 0⟩ '!'

def rgaStateFinal : RGAState (Fin 2) Char :=
  ([0, 1, 4, 2, 3] : List (Fin 5)).foldl (fun s e => (rgaCmRDT (Fin 2) Char).effect (rgaEditOp e) s)
    (rgaCmRDT (Fin 2) Char).init

def rgaStateMid : RGAState (Fin 2) Char :=
  ([0, 1, 2] : List (Fin 5)).foldl (fun s e => (rgaCmRDT (Fin 2) Char).effect (rgaEditOp e) s)
    (rgaCmRDT (Fin 2) Char).init

theorem rgaStateFinal_toList : rgaStateFinal.toList = ['H', 'I', '!'] := by
  have hc_none : rgaStateFinal.childrenIds none = [⟨1, 0⟩] :=
    rgaStateFinal.childrenIds_eq_of_pairwise none (by decide) (by decide)
  have hc_H : rgaStateFinal.childrenIds (some ⟨1, 0⟩) = [⟨2, 1⟩, ⟨2, 0⟩] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨1, 0⟩) (by decide) (by decide)
  have hc_X : rgaStateFinal.childrenIds (some ⟨2, 1⟩) = [] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨2, 1⟩) List.Pairwise.nil (by decide)
  have hc_I : rgaStateFinal.childrenIds (some ⟨2, 0⟩) = [⟨3, 0⟩] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨2, 0⟩) (by decide) (by decide)
  have hc_bang : rgaStateFinal.childrenIds (some ⟨3, 0⟩) = [] :=
    rgaStateFinal.childrenIds_eq_of_pairwise (some ⟨3, 0⟩) List.Pairwise.nil (by decide)
  have hcard : rgaStateFinal.ids.card = 4 := by decide
  simp only [RGAState.toList, RGAState.toVisibleIds, RGAState.toVertexList, hcard,
    RGAState.subtreeIds, hc_none, hc_H, hc_X, hc_I, hc_bang, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append]
  decide

theorem rgaStateMid_toList : rgaStateMid.toList = ['H', 'X', 'I'] := by
  have hc_none : rgaStateMid.childrenIds none = [⟨1, 0⟩] :=
    rgaStateMid.childrenIds_eq_of_pairwise none (by decide) (by decide)
  have hc_H : rgaStateMid.childrenIds (some ⟨1, 0⟩) = [⟨2, 1⟩, ⟨2, 0⟩] :=
    rgaStateMid.childrenIds_eq_of_pairwise (some ⟨1, 0⟩) (by decide) (by decide)
  have hc_X : rgaStateMid.childrenIds (some ⟨2, 1⟩) = [] :=
    rgaStateMid.childrenIds_eq_of_pairwise (some ⟨2, 1⟩) List.Pairwise.nil (by decide)
  have hc_I : rgaStateMid.childrenIds (some ⟨2, 0⟩) = [] :=
    rgaStateMid.childrenIds_eq_of_pairwise (some ⟨2, 0⟩) List.Pairwise.nil (by decide)
  have hcard : rgaStateMid.ids.card = 3 := by decide
  simp only [RGAState.toList, RGAState.toVisibleIds, RGAState.toVertexList, hcard,
    RGAState.subtreeIds, hc_none, hc_H, hc_X, hc_I, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append]
  decide

/-- Opposite causal linearizations `[0, 1, 4, 2, 3]` and `[0, 2, 1, 3, 4]` converge via
`rga_cmrdt_strong_convergence` to the exact same `RGAState` and `toList = ['H', 'I', '!']`, while
before deleting `'X'`, `'H'` precedes `'I'` and concurrent sibling `'X'` (`⟨2, 1⟩`) precedes `'I'`
(`⟨2, 0⟩`). -/
theorem rga_collaborative_editing_verified :
    let C := rgaCmRDT (Fin 2) Char
    let s2 := ([0, 2, 1, 3, 4] : List (Fin 5)).foldl (fun s e => C.effect (rgaEditOp e) s) C.init
    rgaStateFinal = s2 ∧
    rgaStateFinal.toList = ['H', 'I', '!'] ∧
    s2.toList = ['H', 'I', '!'] ∧
    (rgaStateMid.toList = ['H', 'X', 'I'] ∧
     rgaStateMid.toVisibleIds.idxOf ⟨1, 0⟩ < rgaStateMid.toVisibleIds.idxOf ⟨2, 0⟩ ∧
     rgaStateMid.toVisibleIds.idxOf ⟨2, 1⟩ < rgaStateMid.toVisibleIds.idxOf ⟨2, 0⟩) ∧
    (rgaStateFinal.delete ⟨2, 1⟩ = rgaStateFinal) ∧
    (⟨2, 1⟩ ∉ (([.insertAfter (some ⟨3, 0⟩) ⟨4, 1⟩ '?'] : List (RGAOp (Fin 2) Char)).foldl
      (fun st op => st.applyOp op) rgaStateFinal).toVisibleIds) := by
  intro C s2
  have huniq : ∀ e₁ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)),
      ∀ e₂ ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)),
      ∀ p₁ id₁ v₁ p₂ id₂ v₂,
        rgaEditOp e₁ = .insertAfter p₁ id₁ v₁ → rgaEditOp e₂ = .insertAfter p₂ id₂ v₂ →
        id₁ = id₂ → e₁ = e₂ := by
    intro e₁ _ e₂ _ p₁ id₁ v₁ p₂ id₂ v₂ h1 h2 hid
    subst hid
    have hne : ∀ a b : Fin 5, a ≠ b →
        (match rgaEditOp a, rgaEditOp b with
         | .insertAfter _ i₁ _, .insertAfter _ i₂ _ => decide (i₁ ≠ i₂)
         | _, _ => true) = true := by decide
    by_contra hab
    have h := hne e₁ e₂ hab
    rw [h1, h2] at h
    exact of_decide_eq_true h rfl
  have hl1 : IsCausalLinearization rgaEditPrec {0, 1, 2, 3, 4} [0, 1, 4, 2, 3] := by
    refine ⟨by decide, by decide, ?_⟩
    intro e₁ _ e₂ _ hprec
    fin_cases e₁ <;> fin_cases e₂ <;> revert hprec <;> decide
  have hl2 : IsCausalLinearization rgaEditPrec {0, 1, 2, 3, 4} [0, 2, 1, 3, 4] := by
    refine ⟨by decide, by decide, ?_⟩
    intro e₁ _ e₂ _ hprec
    fin_cases e₁ <;> fin_cases e₂ <;> revert hprec <;> decide
  have hconv := rga_cmrdt_strong_convergence huniq hl1 hl2
  have hwf0 : (RGAState.empty : RGAState (Fin 2) Char).WellFormed := RGAState.wellFormed_empty
  have hwf1 : ((RGAState.empty : RGAState (Fin 2) Char).insertAfter none ⟨1, 0⟩ 'H').WellFormed :=
    hwf0.insertAfter (parent := none) (id := ⟨1, 0⟩) (by decide) (fun _ h => nomatch h) 'H'
  have hwf2 : (((RGAState.empty : RGAState (Fin 2) Char).insertAfter none ⟨1, 0⟩ 'H').insertAfter
      (some ⟨1, 0⟩) ⟨2, 0⟩ 'I').WellFormed :=
    hwf1.insertAfter (parent := some ⟨1, 0⟩) (id := ⟨2, 0⟩) (by decide)
      (fun _ h => Option.some.inj h ▸ ⟨by decide, by decide⟩) 'I'
  have hwfMid : rgaStateMid.WellFormed :=
    hwf2.insertAfter (parent := some ⟨1, 0⟩) (id := ⟨2, 1⟩) (by decide)
      (fun _ h => Option.some.inj h ▸ ⟨by decide, by decide⟩) 'X'
  have hord := rga_preserves_causal_insert_order hwfMid
    (a := ⟨1, 0⟩) (b := ⟨2, 0⟩) (pa := none) (va := 'H') (vb := 'I')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsib := rga_concurrent_siblings_order hwfMid
    (a := ⟨2, 1⟩) (b := ⟨2, 0⟩) (par := some ⟨1, 0⟩) (va := 'X') (vb := 'I')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htomb_mem : (⟨2, 1⟩ : RGAId (Fin 2)) ∈ rgaStateFinal.tombstones := by decide
  have hpers := rgaStateFinal.tombstone_persistent [.insertAfter (some ⟨3, 0⟩) ⟨4, 1⟩ '?'] htomb_mem
  have hdel_idem : rgaStateFinal.delete ⟨2, 1⟩ = rgaStateFinal := by
    let sPre := (((C.init.insertAfter none ⟨1, 0⟩ 'H').insertAfter (some ⟨1, 0⟩) ⟨2, 0⟩ 'I')
        |>.insertAfter (some ⟨2, 0⟩) ⟨3, 0⟩ '!') |>.insertAfter (some ⟨1, 0⟩) ⟨2, 1⟩ 'X'
    change (sPre.delete ⟨2, 1⟩).delete ⟨2, 1⟩ = sPre.delete ⟨2, 1⟩
    exact sPre.delete_idem ⟨2, 1⟩
  exact ⟨hconv.1, rgaStateFinal_toList, hconv.2.symm.trans rgaStateFinal_toList,
    ⟨rgaStateMid_toList, hord.1, hsib.1⟩, hdel_idem, hpers.2⟩

end CslibFrontierTests.Distributed.DeltaCRDT
