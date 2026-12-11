/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.GreedySlotScore
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `(n + m)`-slot greedy schedule pass and Lemma 4.5 occupancy bounds

Defines the streaming `(n + m)`-slot greedy schedule construction and proves its well-formedness,
equivalence to `greedyLabelPass`, empty-scope factor normalization, and Lemma 4.5 occupancy bounds
for `CslibFrontier.Computability.PolyTime.GreedyLabelSchedule`:

* `slotOfIndex`, `ScheduleDims`, `ScheduleParams`, `OuterAcc`, `pendingSlotOfState`,
  `greedySlotStepBody`, `greedySchedulePass`, `normalizeEmptyFactorSchedules`,
  `constructBalancedSchedules`: outer `(n + m)`-slot pass and postprocessing.
* `run_greedySlotStepBody_params`, `run_greedySlotStepBody_wf`, `wf_constructBalancedSchedules`,
  `getD_constructBalancedSchedules_empty_factor`: prefix invariants and empty-scope reset.
* `greedySchedulePass_eq_greedyLabelPass`, `constructedVarSchedule`, `constructedFactorSchedule`,
  `constructedSchedules_eq_pass`, `constructedFactorSchedule_empty_factor`,
  `constructBalancedSchedules_score_le`, `constructBalancedSchedules_score_le_two`,
  `constructBalancedSchedules_balanced`: exact bridge to `greedyLabelPass` and Lemma 4.5 bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §4.4, Lemma 4.5, pp. 30–32.
-/

public section

namespace Cslib.BalancedSchedules

open Finset Cslib.GenericRAM Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 1: `(n + m)`-slot pass and empty-scope factor normalization -/

/-- Decode outer index `s < n + m` into `(false, s)` (`s < n`) or `(true, s - n)` (`n ≤ s < n + m`),
capping `s` at `n + m` so unary conversion stays bounded. -/
@[expose] def slotOfIndex (n m s : ℕ) : Option (Bool × ℕ) :=
  let sCap := min (n + m) s
  if s < n then some (false, sCap)
  else if s < n + m then some (true, sCap - n)
  else none

/-- Unary dimension parameters `(numVars, numFactors, wordLen)` for `ScheduleParams`. -/
structure ScheduleDims where
  /-- Variable count `n` (encoded in unary). -/
  numVars : ℕ
  /-- Factor count `m` (encoded in unary). -/
  numFactors : ℕ
  /-- Schedule word length `Q` (encoded in unary). -/
  wordLen : ℕ
  deriving DecidableEq

/-- Runtime input record `(numVars, numFactors, wordLen, alphabetSize, degreeCap, edges)` for full
balanced schedule construction. -/
structure ScheduleParams extends ScheduleDims, LabelBounds where
  /-- Variable-factor incidence list `(factor, variable)` (encoded in binary). -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

/-- Outer `IndexFold` accumulator carrying immutable `ScheduleParams` and current
`PartialSchedules`. -/
structure OuterAcc where
  /-- Immutable schedule construction parameters. -/
  params : ScheduleParams
  /-- Current partial variable and factor schedule tables. -/
  scheds : PartialSchedules
  deriving DecidableEq

/-- Return `some slot` when `s < n + m` points to a still-unassigned slot, or `none` otherwise. -/
@[expose] def pendingSlotOfState (state : ℕ × OuterAcc) : Option (Bool × ℕ) :=
  let p := state.2.params
  (slotOfIndex p.numVars p.numFactors state.1).elim none fun slot =>
    if (readSlotSchedule slot state.2.scheds).isSome then none else some slot

/-- Outer `IndexFold.run` callback fixing unassigned slot `s < n + m` via `streamBestSlotLabel`. -/
@[expose] def greedySlotStepBody (state : ℕ × OuterAcc) : OuterAcc :=
  let p := state.2.params
  let scheds := state.2.scheds
  (pendingSlotOfState state).elim state.2 fun slot =>
    let chosen := streamBestSlotLabel p.numVars p.wordLen p.alphabetSize p.degreeCap p.edges
      scheds slot
    ⟨p, updateSlotSchedules slot (some chosen) scheds⟩

/-- Full `(n + m)`-slot greedy partial-schedule pass implemented with `IndexFold.run`. -/
@[expose] def greedySchedulePass (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) : PartialSchedules :=
  (IndexFold.run greedySlotStepBody (n + m)
    ⟨⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩, ⟨List.replicate n none, List.replicate m none⟩⟩).2.scheds

/-- Replace schedules of empty-scope factors (`∀ e ∈ edges, e.1 ≠ f`) with `List.replicate Q 0`. -/
@[expose] def normalizeEmptyFactorSchedules (Q : ℕ) (edges : List (ℕ × ℕ))
    (facWords : List (List ℕ)) : List (List ℕ) :=
  (List.range facWords.length).map fun f =>
    if edges.any (fun e => decide (e.1 = f)) then facWords.getD f [] else List.replicate Q 0

/-- Construct complete balanced variable and factor schedules `(varWords, facWords)` over `[r]^Q`
by streaming all `r ^ Q` candidates at each slot and normalizing empty-scope factors (Lemma 4.5). -/
@[expose] def constructBalancedSchedules (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let raw := greedySchedulePass n m Q r C edges
  (raw.varSched.map fun o => o.getD (List.replicate Q 0),
    normalizeEmptyFactorSchedules Q edges (raw.facSched.map fun o => o.getD (List.replicate Q 0)))

/-! ### Section 2: Prefix invariants and Lemma 4.5 occupancy bounds -/

/-- `IndexFold.run greedySlotStepBody` preserves its immutable `ScheduleParams` field. -/
theorem run_greedySlotStepBody_params (params : ScheduleParams)
    (initScheds : PartialSchedules) (s : ℕ) :
    (IndexFold.run greedySlotStepBody s ⟨params, initScheds⟩).2.params = params := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [IndexFold.run_succ]; simp only [IndexFold.step, greedySlotStepBody]
    cases pendingSlotOfState _ <;> simp only [Option.elim_none, Option.elim_some, ih]

/-- Outer-loop prefix invariant: at every slot prefix `s`, `varSched` has length `n`, `facSched`
has length `m`, and every assigned word has length `Q` with digits `< max r 1`. -/
theorem run_greedySlotStepBody_wf (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) (s : ℕ) :
    let scheds := (IndexFold.run greedySlotStepBody s
      ⟨⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩, ⟨List.replicate n none, List.replicate m none⟩⟩).2.scheds
    scheds.varSched.length = n ∧ scheds.facSched.length = m ∧
      (∀ o ∈ scheds.varSched, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) ∧
      (∀ o ∈ scheds.facSched, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) := by
  induction s with
  | zero =>
    simp only [IndexFold.run_zero, List.length_replicate, true_and]
    have hnone (N : ℕ) : ∀ o ∈ List.replicate N (none : Option (List ℕ)),
        ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1 := fun o ho _ hw => by
      rcases List.mem_replicate.mp ho with ⟨_, rfl⟩; cases hw
    exact ⟨hnone n, hnone m⟩
  | succ s ih =>
    have hp := run_greedySlotStepBody_params ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
      ⟨List.replicate n none, List.replicate m none⟩ s
    rw [IndexFold.run_succ]; simp only [IndexFold.step, greedySlotStepBody]
    cases pendingSlotOfState _ with
    | none => exact ih
    | some slot =>
      simp only [Option.elim_some]; rw [hp]
      have hset {L : List (Option (List ℕ))} {idx : ℕ} {chosen : List ℕ}
          (hL : ∀ o ∈ L, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1)
          (hcl : chosen.length = Q) (hcm : ∀ x ∈ chosen, x < max r 1) :
          ∀ o ∈ L.set idx (some chosen), ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1 :=
        fun o ho w hw => by
          rcases List.mem_or_eq_of_mem_set ho with hmem | heq
          · exact hL o hmem w hw
          · rw [heq] at hw; injection hw with hw'; subst hw'; exact ⟨hcl, hcm⟩
      obtain ⟨h1, h2, hw1, hw2⟩ := ih
      rcases slot with ⟨isFac, idx⟩; cases isFac
      · simp only [updateSlotSchedules_false, List.length_set]
        exact ⟨h1, h2, hset hw1 (length_streamBestSlotLabel _ _ _ _ _ _ _)
          (fun _ hx => mem_streamBestSlotLabel_lt_max _ _ _ _ _ _ _ hx), hw2⟩
      · simp only [updateSlotSchedules_true, List.length_set]
        exact ⟨h1, h2, hw1, hset hw2 (length_streamBestSlotLabel _ _ _ _ _ _ _)
          (fun _ hx => mem_streamBestSlotLabel_lt_max _ _ _ _ _ _ _ hx)⟩

@[simp] theorem length_fst_constructBalancedSchedules (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    (constructBalancedSchedules n m Q r C edges).1.length = n := by
  simp only [constructBalancedSchedules, greedySchedulePass, List.length_map,
    (run_greedySlotStepBody_wf n m Q r C edges (n + m)).1]

@[simp] theorem length_snd_constructBalancedSchedules (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    (constructBalancedSchedules n m Q r C edges).2.length = m := by
  simp only [constructBalancedSchedules, normalizeEmptyFactorSchedules, List.length_map,
    List.length_range, greedySchedulePass, (run_greedySlotStepBody_wf n m Q r C edges (n + m)).2.1]

/-- Every variable and factor word produced by `constructBalancedSchedules` has exact length `Q`
and digits `< max r 1` (hence `< r` whenever `1 ≤ r`). -/
theorem wf_constructBalancedSchedules (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    (∀ w ∈ (constructBalancedSchedules n m Q r C edges).1,
      w.length = Q ∧ ∀ x ∈ w, x < max r 1) ∧
    (∀ w ∈ (constructBalancedSchedules n m Q r C edges).2,
      w.length = Q ∧ ∀ x ∈ w, x < max r 1) := by
  obtain ⟨_, hm_len, hwf1, hwf2⟩ := run_greedySlotStepBody_wf n m Q r C edges (n + m)
  have hrep : (List.replicate Q 0).length = Q ∧ ∀ x ∈ List.replicate Q 0, x < max r 1 :=
    ⟨List.length_replicate, fun x hx => by rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; omega⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · simp only [constructBalancedSchedules, greedySchedulePass, List.mem_map] at hw
    obtain ⟨o, ho, rfl⟩ := hw; cases o with
    | none => simpa only [Option.getD_none] using hrep
    | some u => simpa only [Option.getD_some] using hwf1 (some u) ho u rfl
  · simp only [constructBalancedSchedules, normalizeEmptyFactorSchedules, List.mem_map,
      List.mem_range, List.length_map, greedySchedulePass, hm_len] at hw
    obtain ⟨f, hf, hw_eq⟩ := hw; split_ifs at hw_eq
    · subst hw_eq
      let raw2 := (IndexFold.run greedySlotStepBody (n + m)
        ⟨⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩,
          ⟨List.replicate n none, List.replicate m none⟩⟩).2.scheds.facSched
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hm_len]; exact hf),
        List.getElem_map]
      have hmem : raw2[f] ∈ raw2 := List.getElem_mem (by rw [hm_len]; exact hf)
      cases ho : raw2[f] with
      | none => simpa only [Option.getD_none] using hrep
      | some u => rw [ho] at hmem; simpa only [Option.getD_some] using hwf2 (some u) hmem u rfl
    · subst hw_eq; exact hrep

/-- Concrete empty-factor normalization: any factor `f < m` absent from `edges` gets
`List.replicate Q 0`. -/
theorem getD_constructBalancedSchedules_empty_factor {n m Q r C f : ℕ} (hf : f < m)
    (edges : List (ℕ × ℕ)) (hempty : ∀ e ∈ edges, e.1 ≠ f) :
    ((constructBalancedSchedules n m Q r C edges).2).getD f [] = List.replicate Q 0 := by
  have hm := (run_greedySlotStepBody_wf n m Q r C edges (n + m)).2.1
  simp only [constructBalancedSchedules, normalizeEmptyFactorSchedules, greedySchedulePass]
  rw [List.getD_map_range _ [] (by simp only [List.length_map, hm]; exact hf)]
  have hany : edges.any (fun e => decide (e.1 = f)) = false :=
    List.any_eq_false.mpr fun e he => by
      simp only [Bool.not_eq_true, decide_eq_false_iff_not]; exact hempty e he
  simp only [hany, Bool.false_eq_true, ↓reduceIte]

/-- Exact bridge between the runtime `IndexFold.run` schedule pass `greedySchedulePass` and the
combinatorial specification `greedyLabelPass`. -/
theorem greedySchedulePass_eq_greedyLabelPass {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (C : ℕ) :
    greedySchedulePass n m Q r C (edgesOfFin edge) =
      let slots : List (Fin n ⊕ Fin m) :=
        (List.ofFn fun v : Fin n => Sum.inl v) ++ (List.ofFn fun f : Fin m => Sum.inr f)
      let res := greedyLabelPass edge C (candidateScheduleList hr Q) slots
        (fun _ => none, fun _ => none)
      ⟨partialScheduleListOfFin res.1, partialScheduleListOfFin res.2⟩ := by
  dsimp only
  let params : ScheduleParams := ⟨⟨n, m, Q⟩, ⟨r, C⟩, edgesOfFin edge⟩
  let toAcc (a : (Fin n → Option (Fin Q → Fin r)) × (Fin m → Option (Fin Q → Fin r))) : OuterAcc :=
    ⟨params, ⟨partialScheduleListOfFin a.1, partialScheduleListOfFin a.2⟩⟩
  let idxOf : Fin n ⊕ Fin m → ℕ
    | .inl v => v.val
    | .inr f => n + f.val
  let slots : List (Fin n ⊕ Fin m) :=
    (List.ofFn fun v : Fin n => Sum.inl v) ++ (List.ofFn fun f : Fin m => Sum.inr f)
  have hrange : List.range (n + m) = slots.map idxOf := by
    apply List.ext_getElem
      (by simp only [slots, List.length_range, List.length_map, List.length_append,
        List.length_ofFn])
    intro s hs _
    simp only [List.length_range] at hs
    simp only [List.getElem_range, List.getElem_map, slots]
    by_cases hsn : s < n
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hsn)]
      simp only [List.getElem_ofFn, idxOf]
    · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn, idxOf]; omega
  have hstep (a : (Fin n → Option (Fin Q → Fin r)) × (Fin m → Option (Fin Q → Fin r)))
      (s : Fin n ⊕ Fin m) :
      greedySlotStepBody (idxOf s, toAcc a) =
        toAcc (greedyLabelStep edge C (candidateScheduleList hr Q) a s) := by
    have hsl : slotOfIndex n m (idxOf s) =
        some (s.elim (fun v => (false, v.val)) (fun f => (true, f.val))) := by
      cases s with
      | inl v =>
        simp only [idxOf, slotOfIndex, v.isLt,
          min_eq_right (Nat.le_of_lt (Nat.lt_add_right m v.isLt)), ↓reduceIte, Sum.elim_inl]
      | inr f =>
        have hlt : n + f.val < n + m := Nat.add_lt_add_left f.isLt n
        simp only [idxOf, slotOfIndex, show ¬ n + f.val < n by omega, hlt,
          min_eq_right (Nat.le_of_lt hlt), Nat.add_sub_cancel_left, ↓reduceIte, Sum.elim_inr]
    simp only [greedySlotStepBody, pendingSlotOfState, toAcc, params, hsl, Option.elim_some]
    cases s with
    | inl v =>
      cases hv : a.1 v <;>
        simp only [Sum.elim_inl, readSlotSchedule_false, getD_partialScheduleListOfFin, hv,
          Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, Option.elim_none, Option.elim_some,
          greedyLabelStep, updateSlotSchedules_false]
      rw [set_partialScheduleListOfFin (hr := hr) a.1 v _ (length_streamBestSlotLabel ..)
        (fun _ hx => mem_streamBestSlotLabel_lt hr _ _ _ _ _ _ hx),
        streamBestSlotLabel_false_eq_bestVariableLabel hr edge a.1 a.2 C v]
    | inr f =>
      cases hf : a.2 f <;>
        simp only [Sum.elim_inr, readSlotSchedule_true, getD_partialScheduleListOfFin, hf,
          Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, Option.elim_none, Option.elim_some,
          greedyLabelStep, updateSlotSchedules_true]
      rw [set_partialScheduleListOfFin (hr := hr) a.2 f _ (length_streamBestSlotLabel ..)
        (fun _ hx => mem_streamBestSlotLabel_lt hr _ _ _ _ _ _ hx),
        streamBestSlotLabel_true_eq_bestFactorLabel hr edge a.1 a.2 C f]
  have hacc : (IndexFold.run greedySlotStepBody (n + m)
      (toAcc (fun _ => none, fun _ => none))).2 =
      toAcc (greedyLabelPass edge C (candidateScheduleList hr Q) slots
        (fun _ => none, fun _ => none)) := by
    rw [IndexFold.run_accumulator, hrange, List.foldl_map, greedyLabelPass]
    exact List.foldl_hom toAcc hstep
  simpa only [greedySchedulePass, toAcc, params, partialScheduleListOfFin_const_none] using
    congrArg OuterAcc.scheds hacc

/-- Typed variable schedule `Fin n → Fin Q → Fin r` extracted from `constructBalancedSchedules`. -/
@[expose] def constructedVarSchedule {r : ℕ} (hr : 1 ≤ r) (n m Q C : ℕ) (edges : List (ℕ × ℕ))
    (v : Fin n) : Fin Q → Fin r :=
  wordToSchedule hr Q (((constructBalancedSchedules n m Q r C edges).1).getD v.val [])

/-- Typed factor schedule `Fin m → Fin Q → Fin r` extracted from `constructBalancedSchedules`. -/
@[expose] def constructedFactorSchedule {r : ℕ} (hr : 1 ≤ r) (n m Q C : ℕ) (edges : List (ℕ × ℕ))
    (f : Fin m) : Fin Q → Fin r :=
  wordToSchedule hr Q (((constructBalancedSchedules n m Q r C edges).2).getD f.val [])

/-- Typed schedules extracted from `constructBalancedSchedules` coincide with completing and
normalizing `greedyLabelPass`. -/
theorem constructedSchedules_eq_pass {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (C : ℕ) :
    let g₀ : Fin r := ⟨0, hr⟩
    let slots : List (Fin n ⊕ Fin m) :=
      (List.ofFn fun v : Fin n => Sum.inl v) ++ (List.ofFn fun f : Fin m => Sum.inr f)
    let raw := greedyLabelPass edge C (candidateScheduleList hr Q) slots
      (fun _ => none, fun _ => none)
    constructedVarSchedule hr n m Q C (edgesOfFin edge) =
        completeLabels raw.1 (fun _ _ => g₀) ∧
      constructedFactorSchedule hr n m Q C (edgesOfFin edge) =
        normalizeEmptyFactors (fun e => (edge e).1) g₀ (completeLabels raw.2 (fun _ _ => g₀)) := by
  dsimp only
  let slots : List (Fin n ⊕ Fin m) :=
    (List.ofFn fun v : Fin n => Sum.inl v) ++ (List.ofFn fun f : Fin m => Sum.inr f)
  let raw := greedyLabelPass edge C (candidateScheduleList hr Q) slots
    (fun _ => none, fun _ => none)
  have hpass := greedySchedulePass_eq_greedyLabelPass (Q := Q) hr edge C
  have hw0 : wordToSchedule hr Q (List.replicate Q 0) = fun _ => ⟨0, hr⟩ := by
    funext t; rw [wordToSchedule]
    have hget : (List.replicate Q 0).getD t.val 0 = 0 := by grind
    rw [hget]; split_ifs <;> rfl
  refine ⟨funext fun v => ?_, funext fun f => ?_⟩
  · simp only [constructedVarSchedule]
    rw [List.getD_eq_getElem _ _ (by rw [length_fst_constructBalancedSchedules]; exact v.isLt)]
    simp only [constructBalancedSchedules, hpass, List.getElem_map, partialScheduleListOfFin,
      List.getElem_ofFn, completeLabels]
    cases raw.1 v <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, hw0, wordToSchedule_scheduleToWord]
  · simp only [constructedFactorSchedule]
    rw [List.getD_eq_getElem _ _ (by rw [length_snd_constructBalancedSchedules]; exact f.isLt)]
    simp only [constructBalancedSchedules, normalizeEmptyFactorSchedules, hpass,
      List.getElem_map, List.getElem_range]
    have hany_iff : (edgesOfFin edge).any (fun e => decide (e.1 = f.val)) = true ↔
        ∃ e : Fin E, (edge e).1 = f := by
      simp only [edgesOfFin, List.any_eq_true, List.mem_ofFn, decide_eq_true_eq, Fin.ext_iff]
      exact ⟨fun ⟨_, ⟨e, rfl⟩, he⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨_, ⟨e, rfl⟩, he⟩⟩
    by_cases hex : ∃ e : Fin E, (edge e).1 = f
    · simp only [hany_iff.mpr hex, ↓reduceIte]; obtain ⟨e, rfl⟩ := hex
      rw [normalizeEmptyFactors_factorOf (factorOf := fun e => (edge e).1),
        List.getD_eq_getElem _ _
          (by simp only [List.length_map, length_partialScheduleListOfFin]; exact (edge e).1.isLt)]
      simp only [List.getElem_map, partialScheduleListOfFin, List.getElem_ofFn, completeLabels]
      cases raw.2 (edge e).1 <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
        Option.getD_some, hw0, wordToSchedule_scheduleToWord]
    · have hany : (edgesOfFin edge).any (fun e => decide (e.1 = f.val)) = false :=
        Bool.eq_false_iff.mpr fun h => hex (hany_iff.mp h)
      rw [normalizeEmptyFactors_of_not_exists _ _ _ hex]
      simp only [hany, Bool.false_eq_true, ↓reduceIte, hw0]

/-- Empty-scope factor schedules are normalized to the constant zero group `⟨0, hr⟩`. -/
theorem constructedFactorSchedule_empty_factor {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (C : ℕ) {f : Fin m} (hf : ¬ ∃ e : Fin E, (edge e).1 = f) :
    constructedFactorSchedule hr n m Q C (edgesOfFin edge) f = fun _ => ⟨0, hr⟩ := by
  rw [(constructedSchedules_eq_pass (Q := Q) hr edge C).2]
  exact normalizeEmptyFactors_of_not_exists _ _ _ hf

/-- `constructBalancedSchedules` achieves joint normalized potential at most the initial
finite-uniform average over `(Fin n → Fin Q → Fin r) × (Fin m → Fin Q → Fin r)`. -/
theorem constructBalancedSchedules_score_le {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (C : ℕ) :
    let a := constructedVarSchedule hr n m Q C (edgesOfFin edge)
    let d := constructedFactorSchedule hr n m Q C (edgesOfFin edge)
    potential (fun e => (a (edge e).2, d (edge e).1)) / ((E : ℚ) * C) +
      (∑ t : Fin Q, potential (fun v => a v t)) / ((Q : ℚ) * n) ≤
      𝔼 a' : Fin n → Fin Q → Fin r, 𝔼 d' : Fin m → Fin Q → Fin r,
        (potential (fun e => (a' (edge e).2, d' (edge e).1)) / ((E : ℚ) * C) +
          (∑ t : Fin Q, potential (fun v => a' v t)) / ((Q : ℚ) * n)) := by
  dsimp only
  let g₀ : Fin r := ⟨0, hr⟩; let : Nonempty (Fin r) := ⟨g₀⟩
  let slots : List (Fin n ⊕ Fin m) :=
    (List.ofFn fun v : Fin n => Sum.inl v) ++ (List.ofFn fun f : Fin m => Sum.inr f)
  let raw := greedyLabelPass edge C (candidateScheduleList hr Q) slots
    (fun _ => none, fun _ => none)
  obtain ⟨hscore, hfill, -⟩ := greedyLabelPass_spec edge C (candidateScheduleList hr Q)
    (mem_candidateScheduleList hr Q) slots (fun _ => none, fun _ => none)
  have hvar (a' : Fin n → Fin Q → Fin r) :
      completeLabels raw.1 a' = completeLabels raw.1 (fun _ _ => g₀) := funext fun v => by
    obtain ⟨word, hw⟩ := hfill (.inl v) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨v, rfl⟩))
    change raw.1 v = some word at hw; simp only [completeLabels, hw, Option.getD_some]
  have hfac (d' : Fin m → Fin Q → Fin r) :
      completeLabels raw.2 d' = completeLabels raw.2 (fun _ _ => g₀) := funext fun f => by
    obtain ⟨word, hw⟩ := hfill (.inr f) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨f, rfl⟩))
    change raw.2 f = some word at hw; simp only [completeLabels, hw, Option.getD_some]
  have hout := normalizedPartialScore_eq_expect edge raw.1 raw.2 C
  simp only [hvar, hfac, Fintype.expect_const, Fintype.card_fin] at hout
  have hin := normalizedPartialScore_eq_expect (T := Fin Q) (G := Fin r) edge
    (fun _ => none) (fun _ => none) C
  simp only [completeLabels, Option.getD_none, Fintype.card_fin] at hin
  obtain ⟨ha_eq, hd_eq⟩ := constructedSchedules_eq_pass (Q := Q) hr edge C
  have hinc : (fun e => (constructedVarSchedule hr n m Q C (edgesOfFin edge) (edge e).2,
        constructedFactorSchedule hr n m Q C (edgesOfFin edge) (edge e).1)) =
      (fun e => (completeLabels raw.1 (fun _ _ => g₀) (edge e).2,
        completeLabels raw.2 (fun _ _ => g₀) (edge e).1)) := funext fun e => by
    rw [ha_eq, hd_eq, normalizeEmptyFactors_factorOf (factorOf := fun e => (edge e).1)]
  rw [hinc, ha_eq, ← hin]; exact hout.symm.trans_le hscore

/-- Under Lemma 4.5's degree hypotheses (`hb`, `hw`), `constructBalancedSchedules` achieves joint
normalized potential at most `2`. -/
theorem constructBalancedSchedules_score_le_two {E m n Q r : ℕ}
    (hr : 1 ≤ r) (hQ : 1 ≤ Q) (hn : 1 ≤ n) (hE : 0 < E)
    (edge : Fin E → Fin m × Fin n) {b w : ℕ}
    (hb : ∀ e : Fin E, #{e' : Fin E | (edge e').2 = (edge e).2} ≤ b)
    (hw : ∀ e : Fin E, #{e' : Fin E | (edge e').1 = (edge e).1} ≤ w)
    (hbw : 0 < b + w) :
    let a := constructedVarSchedule hr n m Q (b + w) (edgesOfFin edge)
    let d := constructedFactorSchedule hr n m Q (b + w) (edgesOfFin edge)
    potential (fun e => (a (edge e).2, d (edge e).1)) / ((E : ℚ) * (b + w : ℕ)) +
      (∑ t : Fin Q, potential (fun v => a v t)) / ((Q : ℚ) * n) ≤ 2 := by
  dsimp only; let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hx : (0 : ℚ) < (E : ℚ) * (b + w : ℕ) := by positivity
  have hy : (0 : ℚ) < (Q : ℚ) * n := by positivity
  have h1 : (𝔼 a' : Fin n → Fin Q → Fin r, 𝔼 d' : Fin m → Fin Q → Fin r,
      potential (fun e => (a' (edge e).2, d' (edge e).1)) / ((E : ℚ) * (b + w : ℕ))) ≤ 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]; rw [div_le_one hx]
    have h := expect_incidence_potential_le (L := Fin Q → Fin r)
      (fun e => (edge e).2) (fun e => (edge e).1) hb hw
    unfold incidenceLabel at h; simpa only [Fintype.card_fin, Nat.cast_add] using h
  have h2 : (𝔼 a' : Fin n → Fin Q → Fin r,
      (∑ t : Fin Q, potential (fun v => a' v t)) / ((Q : ℚ) * n)) ≤ 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]; rw [div_le_one hy]
    simpa only [Fintype.card_fin] using
      (expect_group_potential_le (T := Fin Q) (V := Fin n) (G := Fin r))
  apply (constructBalancedSchedules_score_le hr edge (b + w)).trans
  simp only [Finset.expect_add_distrib, Fintype.expect_const]; linarith

/-- **Lemma 4.5 correctness for `constructBalancedSchedules` ([OpenAI2026ETH], pp. 30–31)**:
under degree bounds `hb`, `hw`, `0 < b + w`, and size bounds (4.13)
`2 * (b + w) * ((r ^ Q) ^ 2) ^ 2 ≤ E` and `2 * Q * r ^ 2 ≤ n`, the runtime output satisfies
empty-factor normalization and both incidence and variable-group occupancy bounds. -/
theorem constructBalancedSchedules_balanced {E m n Q r : ℕ}
    (hr : 1 ≤ r) (hQ : 1 ≤ Q) (hn : 1 ≤ n)
    (edge : Fin E → Fin m × Fin n) {b w : ℕ}
    (hb : ∀ e : Fin E, #{e' : Fin E | (edge e').2 = (edge e).2} ≤ b)
    (hw : ∀ e : Fin E, #{e' : Fin E | (edge e').1 = (edge e).1} ≤ w)
    (hbw : 0 < b + w)
    (hincidenceSize : 2 * (b + w) * ((r ^ Q) ^ 2) ^ 2 ≤ E)
    (hgroupSize : 2 * Q * r ^ 2 ≤ n) :
    let a := constructedVarSchedule hr n m Q (b + w) (edgesOfFin edge)
    let d := constructedFactorSchedule hr n m Q (b + w) (edgesOfFin edge)
    (∀ f : Fin m, (¬ ∃ e : Fin E, (edge e).1 = f) → d f = fun _ => ⟨0, hr⟩) ∧
      (∀ u : (Fin Q → Fin r) × (Fin Q → Fin r),
        occupancy (fun e => (a (edge e).2, d (edge e).1)) u * (r ^ Q) ^ 2 ≤ 2 * E) ∧
      (∀ t : Fin Q, ∀ g : Fin r,
        occupancy (fun v => a v t) g * r ≤ 2 * n) := by
  dsimp only
  have hE : 0 < E :=
    (by positivity : 0 < 2 * (b + w) * ((r ^ Q) ^ 2) ^ 2).trans_le hincidenceSize
  have hcardB : Fintype.card ((Fin Q → Fin r) × (Fin Q → Fin r)) = (r ^ Q) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq]
  have hbounds := incidence_and_group_bounds
    (fun e => (constructedVarSchedule hr n m Q (b + w) (edgesOfFin edge) (edge e).2,
      constructedFactorSchedule hr n m Q (b + w) (edgesOfFin edge) (edge e).1))
    (fun t v => constructedVarSchedule hr n m Q (b + w) (edgesOfFin edge) v t)
    (b + w) (by simp only [Fintype.card_fin]; exact hE) hbw
    (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega)
    (by simpa only [Fintype.card_fin, hcardB] using hincidenceSize)
    (by simpa only [Fintype.card_fin] using hgroupSize)
    (by simpa only [Fintype.card_fin] using
      constructBalancedSchedules_score_le_two hr hQ hn hE edge hb hw hbw)
  refine ⟨fun f hf => constructedFactorSchedule_empty_factor hr edge (b + w) hf,
    fun u => ?_, fun t g => ?_⟩
  · simpa only [hcardB, Fintype.card_fin] using hbounds.1 u
  · simpa only [Fintype.card_fin] using hbounds.2 t g

end Cslib.BalancedSchedules
