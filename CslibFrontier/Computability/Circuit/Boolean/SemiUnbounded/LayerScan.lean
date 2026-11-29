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
preprint Appendix A, Algorithm 2, lines 1–12. The file also proves the OR-child streaming
minimum and tie check used in Algorithm 3, lines 10–20. The accumulator records only whether
the least finite weight is repeated, which suffices for this check.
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


/-- The least finite child weight seen so far and whether it occurs at least twice.
The enclosing option is absent until a true child is encountered. -/
structure OrMinimum where
  /-- Least finite weight among the children already visited. -/
  weight : ℕ
  /-- Whether two or more of the visited children attain this weight. -/
  tied : Bool

/-- Update the OR minimum with the result of one child replay. A skipped child leaves the
minimum unchanged, and a strictly smaller weight clears an earlier tie. -/
@[expose] def OrMinimum.step (minimum : Option OrMinimum) (child : Option ℕ) :
    Option OrMinimum :=
  match child, minimum with
  | none, _ => minimum
  | some weight, none => some ⟨weight, false⟩
  | some weight, some best =>
    if weight < best.weight then some ⟨weight, false⟩
    else if weight = best.weight then some ⟨weight, true⟩
    else minimum

private def OrMinimum.matches (minimum : Option OrMinimum) (weights : List ℕ) : Prop :=
  match minimum with
  | none => weights = []
  | some best => best.weight ∈ weights ∧ (∀ w ∈ weights, best.weight ≤ w) ∧
      (best.tied = true ↔ 1 < weights.count best.weight)

private theorem OrMinimum.matches_step (minimum : Option OrMinimum) (child : Option ℕ)
    (weights : List ℕ) (h : OrMinimum.matches minimum weights) :
    OrMinimum.matches (OrMinimum.step minimum child) (child.toList ++ weights) := by
  cases child with
  | none => simpa only [OrMinimum.step, Option.toList, List.nil_append] using h
  | some weight =>
    change OrMinimum.matches (OrMinimum.step minimum (some weight)) (weight :: weights)
    cases minimum with
    | none =>
      obtain rfl : weights = [] := h
      simp [OrMinimum.step, OrMinimum.matches]
    | some best =>
      obtain ⟨hmem, hle, htied⟩ :
          best.weight ∈ weights ∧ (∀ w ∈ weights, best.weight ≤ w) ∧
            (best.tied = true ↔ 1 < weights.count best.weight) := h
      by_cases hlt : weight < best.weight
      · have hnot : weight ∉ weights := fun hw => (Nat.not_lt_of_ge (hle weight hw)) hlt
        have hcount := List.count_eq_zero_of_not_mem hnot
        simp only [OrMinimum.step, ite_eq_left hlt, OrMinimum.matches, List.mem_cons, true_or,
          true_and, List.count_cons_self, hcount, Nat.zero_add]
        exact ⟨fun w hw => hw.elim (fun he => he ▸ Nat.le_refl _) (fun hw =>
          (Nat.le_of_lt hlt).trans (hle w hw)), by simp⟩
      · by_cases he : weight = best.weight
        · subst weight
          have hcount := List.count_pos_iff.mpr hmem
          simp only [OrMinimum.step, lt_self_iff_false, ite_false, ite_true, OrMinimum.matches,
            List.mem_cons, true_or, true_and, List.count_cons_self]
          exact ⟨fun w hw => hw.elim (fun he => he ▸ Nat.le_refl _) (fun hw => hle w hw),
            ⟨fun _ => by omega, fun _ => trivial⟩⟩
        · simp only [OrMinimum.step, ite_eq_right hlt, ite_eq_right he, OrMinimum.matches,
            List.count_cons_of_ne he]
          exact ⟨List.mem_cons_of_mem _ hmem, fun w hw =>
            (List.mem_cons.mp hw).elim (fun hw => hw.symm ▸ Nat.le_of_not_gt hlt) (hle w), htied⟩

private theorem OrMinimum.matches_foldl (minimum : Option OrMinimum)
    (children : List (Option ℕ)) (weights : List ℕ) (h : OrMinimum.matches minimum weights) :
    OrMinimum.matches (children.foldl OrMinimum.step minimum)
      (children.reverse.flatMap Option.toList ++ weights) := by
  induction children generalizing minimum weights with
  | nil => simpa only [List.foldl_nil, List.reverse_nil, List.flatMap_nil, List.nil_append] using h
  | cons child children ih =>
    simpa only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc] using
      ih (OrMinimum.step minimum child) (child.toList ++ weights)
        (OrMinimum.matches_step minimum child weights h)

/-- Scanning the child weights of an OR gate returns no minimum when every child is false.
Otherwise the returned weight is minimum, and the tie flag detects repeated occurrences of it. -/
private theorem OrMinimum.foldl_spec (children : List (Option ℕ)) :
    let weights := children.filterMap id
    match children.foldl OrMinimum.step none with
    | none => weights = []
    | some best => best.weight ∈ weights ∧ (∀ w ∈ weights, best.weight ≤ w) ∧
        (best.tied = true ↔ 1 < weights.count best.weight) := by
  have h := OrMinimum.matches_foldl none children [] rfl
  have hreorder : (children.reverse.flatMap Option.toList).Perm (children.filterMap id) := by
    rw [← List.filterMap_eq_flatMap_toList]
    exact children.reverse_perm.filterMap id
  cases hm : children.foldl OrMinimum.step none with
  | none =>
    have hempty : children.reverse.flatMap Option.toList = [] := by
      simpa only [hm, List.append_nil, OrMinimum.matches] using h
    exact List.perm_nil.mp (hempty ▸ hreorder.symm)
  | some best =>
    simp only [hm, List.append_nil, OrMinimum.matches] at h
    exact ⟨hreorder.mem_iff.mp h.1, fun w hw => h.2.1 w (hreorder.mem_iff.mpr hw),
      (hreorder.count_eq best.weight) ▸ h.2.2⟩

/-- In a duplicate-free enumeration, a present minimum is tied exactly when two distinct
children have that weight. -/
private theorem OrMinimum.tied_iff {α : Type*} (children : List α) (hchildren : children.Nodup)
    (query : α → Option ℕ) {best : OrMinimum}
    (hbest : children.foldl (fun acc child => OrMinimum.step acc (query child)) none =
      some best) :
    best.tied = true ↔ ∃ u ∈ children, ∃ v ∈ children,
      u ≠ v ∧ query u = some best.weight ∧ query v = some best.weight := by
  have h := OrMinimum.foldl_spec (children.map query)
  simp only [List.foldl_map, hbest, List.filterMap_map, Function.id_comp] at h
  rw [h.2.2, List.count_filterMap, List.countP_eq_length_filter]
  let tiedChildren := children.filter fun u => query u == some best.weight
  change 1 < tiedChildren.length ↔ _
  have hnodup : tiedChildren.Nodup := hchildren.filter _
  have hmem (u : α) : u ∈ tiedChildren ↔ u ∈ children ∧ query u = some best.weight := by
    simp [tiedChildren]
  constructor
  · intro hlen
    cases hs : tiedChildren with
    | nil => simp [hs] at hlen
    | cons u rest =>
      cases hr : rest with
      | nil => simp [hs, hr] at hlen
      | cons v tail =>
        have hu : u ∈ tiedChildren := by simp [hs]
        have hv : v ∈ tiedChildren := by simp [hs, hr]
        have hpair : (u :: v :: tail).Nodup := by simpa only [hs, hr] using hnodup
        have huv : u ≠ v := fun h => (List.nodup_cons.mp hpair).1 (h ▸ List.mem_cons_self)
        exact ⟨u, (hmem u).mp hu |>.1, v, (hmem v).mp hv |>.1, huv,
          (hmem u).mp hu |>.2, (hmem v).mp hv |>.2⟩
  · rintro ⟨u, hu, v, hv, huv, hqu, hqv⟩
    have hum := (hmem u).mpr ⟨hu, hqu⟩
    have hvm := (hmem v).mpr ⟨hv, hqv⟩
    by_contra hlen
    have hpos := List.length_pos_of_mem hum
    have hone : tiedChildren.length = 1 := by omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hone
    simp only [hw, List.mem_singleton] at hum hvm
    exact huv (hum.trans hvm.symm)

/-- With exact minimum-weight queries and min-isolated children, the OR scan determines
whether the gate is false, or returns a minimum proof-tree weight and detects nonisolation. -/
theorem OrMinimum.or_gate_spec (w : G → ℕ) {g : G} (hkind : C.kind g = .or)
    (children : List G) (hnodup : children.Nodup)
    (hchildren : ∀ c, c ∈ children ↔ C.orChild g c) (query : G → Option ℕ)
    (hquery : ∀ c ∈ children, ∀ n, query c = some n ↔
      ∃ p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n)
    (hisolated : ∀ c ∈ children, C.Eval c →
      ∃! p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p) :
    match children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
    | none => ¬ C.Eval g
    | some best =>
      (∃ p : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ p ∧
        p.weight w = w g + best.weight) ∧
      (best.tied = false ↔ ∃! p : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ p) := by
  have h := OrMinimum.foldl_spec (children.map query)
  simp only [List.foldl_map, List.filterMap_map, Function.id_comp] at h
  cases hbest : children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
  | none =>
    rw [hbest] at h
    intro heval
    obtain ⟨c, hc, htrue⟩ := (C.eval_or hkind).mp heval
    have hmem := (hchildren c).mpr hc
    obtain ⟨p, hp, -⟩ := hisolated c hmem htrue
    have hw := List.mem_filterMap.mpr
      ⟨c, hmem, (hquery c hmem _).mpr ⟨p, hp, rfl⟩⟩
    rw [h] at hw
    exact List.not_mem_nil hw
  | some best =>
    rw [hbest] at h
    obtain ⟨hmem, hle, -⟩ := h
    obtain ⟨c, hc, hqc⟩ := List.mem_filterMap.mp hmem
    obtain ⟨p, _, hpw⟩ := (hquery c hc _).mp hqc
    have hchild := (hchildren c).mp hc
    have hleTree (u : G) (hu : C.orChild g u) (t : ProofTree C u) :
        p.weight w ≤ t.weight w := by
      have hmu := (hchildren u).mpr hu
      obtain ⟨q, hq, -⟩ := hisolated u hmu ((C.eval_iff_nonempty_proofTree u).mpr ⟨t⟩)
      have hwq := List.mem_filterMap.mpr
        ⟨u, hmu, (hquery u hmu _).mpr ⟨q, hq, rfl⟩⟩
      exact hpw ▸ (hle _ hwq).trans (isMinOn_univ_iff.mp hq t)
    have hmin := (isMinOn_orChoice_iff w hkind hchild p).mpr hleTree
    have huniq (q : ProofTree C c) (hq : IsMinOn (ProofTree.weight w) Set.univ q) : q = p := by
      obtain ⟨t, -, ht⟩ := hisolated c hc ((C.eval_iff_nonempty_proofTree c).mpr ⟨p⟩)
      exact (ht q hq).trans (ht p (isMinOn_orChoice_sub w hkind hchild hmin)).symm
    refine ⟨⟨.orChoice hkind hchild p, hmin, congrArg (w g + ·) hpw⟩, ?_⟩
    rw [existsUnique_isMinOn_orChoice_iff w hkind hchild p hleTree huniq]
    have htie := OrMinimum.tied_iff children hnodup query hbest
    constructor
    · intro hnot u hu hne q
      refine lt_of_le_of_ne (hleTree u hu q) fun he => ?_
      have hmu := (hchildren u).mpr hu
      have hq : IsMinOn (ProofTree.weight w) Set.univ q :=
        isMinOn_univ_iff.mpr fun t => he ▸ hleTree u hu t
      have hqu := (hquery u hmu _).mpr ⟨q, hq, he.symm.trans hpw⟩
      have ht := htie.mpr ⟨u, hmu, c, hc, hne, hqu, hqc⟩
      rw [hnot] at ht
      contradiction
    · intro hstrict
      cases hb : best.tied with
      | false => rfl
      | true =>
        obtain ⟨u, hu, v, hv, huv, hqu, hqv⟩ := htie.mp hb
        have hne (a : G) (ha : a ∈ children) (hqa : query a = some best.weight) : a = c := by
          by_contra hac
          obtain ⟨q, -, hqw⟩ := (hquery a ha _).mp hqa
          exact (Nat.not_lt_of_ge (hqw.trans hpw.symm).le)
            (hstrict a ((hchildren a).mp ha) hac q)
        exact (huv ((hne u hu hqu).trans (hne v hv hqv).symm)).elim

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
