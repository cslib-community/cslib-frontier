/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerReplay
import Mathlib.Data.Finset.Card

/-!
# Running the proof-tree tally scan

Traverse a list of gates of one layer, carrying a count, total weight and optional weight of
a distinguished gate. Skip gates that have no supplied certificate. Reject if a supplied
certificate fails to replay. For a duplicate-free enumeration, the counters match the transcript
tally and the distinguished weight comes from its replay.

This is the executable tally loop in van Melkebeek and Prakriya [VanMelkebeekPrakriya2019],
preprint Appendix A, Algorithm 2, lines 1–12.
-/

public section

open Finset

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {k : ℕ}

/-- The running tally and the distinguished gate's weight in the layer scan. -/
structure LayerScanTally where
  /-- Number of selected gates checked so far. -/
  count : ℕ
  /-- Total weight of the checked replay trees. -/
  total : ℕ
  /-- Weight found for the distinguished gate, if its certificate has been replayed. -/
  targetWeight : Option ℕ

/-- Check the selected replays, accumulating their tally and recording the target weight. -/
@[expose] def LayerChoices.scan [DecidableEq G] [DecidableRel C.orChild] (w : G → ℕ)
    (branch : LayerChoices C k) (target : {g // C.layer g = k}) :
    List {g // C.layer g = k} → LayerScanTally → Option LayerScanTally
  | [], tally => some tally
  | g :: gates, tally =>
    match branch g with
    | none => branch.scan w target gates tally
    | some choices => do
      let weight ← replayAtLayerGate w g choices
      let targetWeight := if g = target then some weight else tally.targetWeight
      branch.scan w target gates ⟨tally.count + 1, tally.total + weight, targetWeight⟩

open Classical in
private theorem LayerChoices.scan_eq_some_iff [DecidableEq G] [DecidableRel C.orChild]
    (w : G → ℕ) (branch : LayerChoices C k) (target : {g // C.layer g = k})
    (gates : List {g // C.layer g = k}) (hn : gates.Nodup)
    (start finish : LayerScanTally) :
    let selected := gates.toFinset.filter fun g => (branch g).isSome
    let value := fun g : {g // C.layer g = k} =>
      (branch g).bind (replayAtLayerGate w g)
    branch.scan w target gates start = some finish ↔
      (∀ g ∈ selected, (value g).isSome) ∧
        finish.count = start.count + selected.card ∧
        finish.total = start.total + ∑ g ∈ selected, (value g).getD 0 ∧
        finish.targetWeight = (if target ∈ selected then value target else start.targetWeight) := by
  induction gates generalizing start with
  | nil =>
      cases start
      cases finish
      simp only [LayerChoices.scan, Option.some.injEq, List.toFinset_nil, Finset.filter_empty,
        Finset.notMem_empty, false_implies, implies_true, Finset.card_empty, Nat.add_zero,
        Finset.sum_empty, true_and, LayerScanTally.mk.injEq, ite_false]
      exact and_congr eq_comm (and_congr eq_comm eq_comm)
  | cons g rest ih =>
    have hnrest := (List.nodup_cons.mp hn).2
    have hg : g ∉ rest.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp hn).1
    simp only [List.toFinset_cons]
    cases hbranch : branch g with
    | none =>
      simp [LayerChoices.scan, Finset.filter_insert, hbranch, ih hnrest]
    | some choices =>
      let selected := rest.toFinset.filter fun i => (branch i).isSome
      have hnot : g ∉ selected := fun h => hg (mem_filter.mp h).1
      have hfilter :
          (insert g rest.toFinset).filter (fun i => (branch i).isSome) =
            insert g selected := by simp [selected, Finset.filter_insert, hbranch]
      rw [hfilter]
      simp only [LayerChoices.scan, hbranch, Option.bind_some, card_insert_of_notMem hnot,
        sum_insert hnot, forall_mem_insert]
      cases hr : replayAtLayerGate w g choices with
      | none => simp
      | some weight =>
        by_cases htarget : g = target
        · subst target
          simp [ih hnrest, selected, hnot, hbranch, hr, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]
        · simp [ih hnrest, selected, htarget, Ne.symm htarget, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]

/-- A complete scan checks the tally and returns the target's replayed weight when selected. -/
theorem LayerChoices.scan_eq_iff_passes [Fintype G] [DecidableEq G] [DecidableRel C.orChild]
    (w : G → ℕ) (branch : LayerChoices C k) (target : {g // C.layer g = k})
    (gates : List {g // C.layer g = k}) (hn : gates.Nodup) (hall : ∀ g, g ∈ gates)
    (expected : LayerScanTally) :
    branch.scan w target gates ⟨0, 0, none⟩ = some expected ↔
      branch.Passes w expected.count expected.total ∧
        expected.targetWeight = (branch target).bind (replayAtLayerGate w target) := by
  classical
  have hfull : gates.toFinset = univ := eq_univ_of_forall fun g => List.mem_toFinset.mpr (hall g)
  have h := scan_eq_some_iff w branch target gates hn ⟨0, 0, none⟩ expected
  dsimp only at h
  have htarget : (if target ∈ univ.filter (fun g => (branch g).isSome) then
      (branch target).bind (replayAtLayerGate w target) else none) =
      (branch target).bind (replayAtLayerGate w target) := by
    cases hc : branch target <;> simp [hc]
  rw [hfull, htarget] at h
  simpa only [Nat.zero_add, LayerChoices.Passes, eq_comm, and_assoc] using h

/-- In a min-isolated layer, the reference tally admits exactly one successful scan and the
scan returns the target's minimum weight whenever the target evaluates to true. -/
theorem existsUnique_layerScan_of_min_isolation [Fintype G] [DecidableEq G] [DecidableRel C.orChild]
    (w : G → ℕ) (target : {g // C.layer g = k}) (gates : List {g // C.layer g = k})
    (hn : gates.Nodup) (hall : ∀ g, g ∈ gates)
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    let minimum := LayerTranscript.minimum C k w
    ∃! branch : LayerChoices C k,
      branch.scan w target gates ⟨0, 0, none⟩ =
        some ⟨minimum.selected.card, ∑ g ∈ minimum.selected, minimum.weightAt w g,
          (minimum target).map (ProofTree.weight w)⟩ := by
  let minimum := LayerTranscript.minimum C k w
  let expected : LayerScanTally :=
    ⟨minimum.selected.card, ∑ g ∈ minimum.selected, minimum.weightAt w g,
      (minimum target).map (ProofTree.weight w)⟩
  have hscan (branch : LayerChoices C k) :
      branch.scan w target gates ⟨0, 0, none⟩ = some expected ↔
        branch.Passes w expected.count expected.total := by
    rw [branch.scan_eq_iff_passes w target gates hn hall expected]
    exact ⟨And.left, fun h =>
      ⟨h, (branch.replayAt_eq_minimum_of_passes w target hisolated h).symm⟩⟩
  exact (existsUnique_congr hscan).mpr (existsUnique_layerChoices_of_min_isolation w hisolated)


end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
