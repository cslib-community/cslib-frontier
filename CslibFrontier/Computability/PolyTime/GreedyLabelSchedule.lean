/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.GreedySlotScore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Runtime construction of balanced label schedules

Completes the `(n + m)`-slot greedy pass and empty-scope factor normalization of Lemma 4.5 of
[OpenAI2026ETH] (printed pp. 30–32) on top of
`CslibFrontier.Computability.PolyTime.GreedySlotScore`.

1. **Streaming `(n + m)`-slot pass**: `greedySchedulePass` iterates `greedySlotStepBody` via
   `Cslib.GenericRAM.IndexFold.run` across all `n` variable and `m` factor slots using
   `streamBestSlotLabel`, and `constructBalancedSchedules` normalizes empty-scope factors
   (`∀ e ∈ edges, e.1 ≠ f`) to `List.replicate Q 0`.
2. **Lemma 4.5 occupancy bounds**: `constructBalancedSchedules_balanced` bridges the runtime pass
   to `greedyLabelPass`, proving empty-factor normalization and both occupancy bounds under (4.13).
3. **Bit-length bounds and native certificates**: `length_encOuterState_run_le`,
   `length_encOuterState_run_valid_le`, `greedySchedulePassCertificate`, and
   `constructBalancedSchedulesCertificate` certify `O((r ^ Q + 1) * poly(|input|))` native time and
   polynomial workspace (`ComputableInPolySpace`).

Public encoded `ComputableInPolyTime`, `NativeCertificate`, `ComputableInO`, and
`ComputableInPolySpace` theorems govern `slotOfIndex`, `greedySchedulePass`,
`constructBalancedSchedules`, and their certificates (built on the concrete list/integer step and
postprocessing subroutines `pendingSlotOfState`, `greedySlotStepBody`, and
`normalizeEmptyFactorSchedules`) under `encScheduleParams` and `encOuterAcc`, whereas
`constructedVarSchedule` and `constructedFactorSchedule` are unencoded typed specification
bridges (`Fin n → Fin Q → Fin r` and `Fin m → Fin Q → Fin r`) to `greedyLabelPass`,
`completeLabels`, `normalizeEmptyFactors`, `potential`, and `occupancy`. Total fallback conventions:
`slotOfIndex` caps `s` at `n + m` via `min (n + m) s` before unary subtraction and returns `none`
for `s ≥ n + m`; `pendingSlotOfState` and `greedySlotStepBody` leave assigned or out-of-range
indices unchanged; when `r = 0` (`Q > 0`, so `r ^ Q = 0`) or a slot is `none`, fallback words are
`List.replicate Q 0` (when `Q = 0`, every word is `[]`); `normalizeEmptyFactorSchedules` sets every
empty-scope factor (`∀ e ∈ edges, e.1 ≠ f`) to `List.replicate Q 0` (group `⟨0, hr⟩` for
`d_f(t) = 1`); and `constructedVarSchedule` / `constructedFactorSchedule` clamp out-of-range digits
or missing positions to `0` via `wordToSchedule`.

## Main definitions

* `slotOfIndex`, `ScheduleParams`, `pendingSlotOfState`, `greedySlotStepBody`: outer `(n + m)`-slot
  decoding and single-slot step callback over `IndexFold.run`.
* `greedySchedulePass`, `normalizeEmptyFactorSchedules`, `constructBalancedSchedules`: full greedy
  pass, empty-scope factor normalization, and complete schedule constructor.
* `constructedVarSchedule`, `constructedFactorSchedule`: typed schedule bridges.
* `encScheduleParams`, `encOuterAcc`, `encCompleteSchedules`, `greedySchedulePassCertificate`,
  `constructBalancedSchedulesCertificate`: encodings and uniform `NativeCertificate`s.

## Main results

* `run_greedySlotStepBody_wf`, `wf_constructBalancedSchedules`,
  `getD_constructBalancedSchedules_empty_factor`: word well-formedness and empty-scope factor reset.
* `greedySchedulePass_eq_greedyLabelPass`, `constructedSchedules_eq_pass`,
  `constructedFactorSchedule_empty_factor`: exact agreement with `greedyLabelPass` and completion.
* `constructBalancedSchedules_score_le`, `constructBalancedSchedules_score_le_two`,
  `constructBalancedSchedules_balanced`: potential and Lemma 4.5 occupancy bounds under (4.13).
* `length_encEdges_le_of_lt`, `length_encPartialSchedules_le`,
  `length_encSlotSelectState_run_valid_le`, `length_encOuterState_run_valid_le`,
  `length_encOuterState_run_le`: encoded bit-length bounds across inner and outer loop prefixes.
* `computableInPolyTime_slotOfIndex`, `greedySchedulePassCertificate_factorTimePolySpace`,
  `greedySchedulePassCertificate_bounds`, `computableInO_greedySchedulePass`,
  `computableInPolySpace_greedySchedulePass`,
  `constructBalancedSchedulesCertificate_factorTimePolySpace`,
  `constructBalancedSchedulesCertificate_bounds`, `computableInO_constructBalancedSchedules`,
  `computableInPolySpace_constructBalancedSchedules`: native time and workspace bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §4.4, Lemma 4.5, pp. 30–32.
-/

@[expose] public section

namespace Cslib.BalancedSchedules

open Finset Cslib.GenericRAM Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 1: `(n + m)`-slot pass and empty-scope factor normalization -/

/-- Decode outer index `s < n + m` into `(false, s)` (`s < n`) or `(true, s - n)` (`n ≤ s < n + m`),
capping `s` at `n + m` so unary conversion stays bounded. -/
def slotOfIndex (n m s : ℕ) : Option (Bool × ℕ) :=
  let sCap := min (n + m) s
  if s < n then some (false, sCap)
  else if s < n + m then some (true, sCap - n)
  else none

/-- Runtime input tuple `((n, m, Q), (r, C), edges)` for full schedule construction. -/
abbrev ScheduleParams : Type := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)

/-- Variable count `n` in `ScheduleParams`. -/
abbrev ScheduleParams.numVars (p : ScheduleParams) : ℕ := p.1.1

/-- Factor count `m` in `ScheduleParams`. -/
abbrev ScheduleParams.numFactors (p : ScheduleParams) : ℕ := p.1.2.1

/-- Schedule word length `Q` in `ScheduleParams`. -/
abbrev ScheduleParams.wordLen (p : ScheduleParams) : ℕ := p.1.2.2

/-- Alphabet size `r` in `ScheduleParams`. -/
abbrev ScheduleParams.alphabetSize (p : ScheduleParams) : ℕ := p.2.1.1

/-- Degree bound `C` in `ScheduleParams`. -/
abbrev ScheduleParams.degreeCap (p : ScheduleParams) : ℕ := p.2.1.2

/-- Variable-factor incidence list `edges` in `ScheduleParams`. -/
abbrev ScheduleParams.edges (p : ScheduleParams) : List (ℕ × ℕ) := p.2.2

/-- Extract the immutable `ScheduleParams` component of an outer `IndexFold` slot state. -/
abbrev slotStateParams
    (state : ℕ × (ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ))))) :
    ScheduleParams :=
  state.2.1

/-- Extract the `(varSched, facSched)` pair of an outer `IndexFold` slot state. -/
abbrev slotStateSchedules
    (state : ℕ × (ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ))))) :
    List (Option (List ℕ)) × List (Option (List ℕ)) :=
  state.2.2

/-- Return `some slot` when `s < n + m` points to a still-unassigned slot, or `none` otherwise. -/
def pendingSlotOfState
    (state : ℕ × (ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ))))) :
    Option (Bool × ℕ) :=
  let p := slotStateParams state
  (slotOfIndex (ScheduleParams.numVars p) (ScheduleParams.numFactors p) state.1).elim none
    fun slot =>
      if (readSlotSchedule slot (slotStateSchedules state)).isSome then none else some slot

/-- Outer `IndexFold.run` callback fixing unassigned slot `s < n + m` via `streamBestSlotLabel`. -/
def greedySlotStepBody
    (state : ℕ × (ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ))))) :
    ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ))) :=
  let p := slotStateParams state
  let scheds := slotStateSchedules state
  (pendingSlotOfState state).elim state.2 fun slot =>
    let chosen := streamBestSlotLabel (ScheduleParams.numVars p) (ScheduleParams.wordLen p)
      (ScheduleParams.alphabetSize p) (ScheduleParams.degreeCap p) (ScheduleParams.edges p)
      scheds slot
    (p, updateSlotSchedules slot (some chosen) scheds)

/-- Full `(n + m)`-slot greedy partial-schedule pass implemented with `IndexFold.run`. -/
def greedySchedulePass (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    List (Option (List ℕ)) × List (Option (List ℕ)) :=
  slotStateSchedules (IndexFold.run greedySlotStepBody (n + m)
    (((n, m, Q), (r, C), edges), (List.replicate n none, List.replicate m none)))

/-- Replace schedules of empty-scope factors (`∀ e ∈ edges, e.1 ≠ f`) with `List.replicate Q 0`. -/
def normalizeEmptyFactorSchedules (Q : ℕ) (edges : List (ℕ × ℕ))
    (facWords : List (List ℕ)) : List (List ℕ) :=
  (List.range facWords.length).map fun f =>
    if edges.any (fun e => decide (e.1 = f)) then facWords.getD f [] else List.replicate Q 0

/-- Construct complete balanced variable and factor schedules `(varWords, facWords)` over `[r]^Q`
by streaming all `r ^ Q` candidates at each slot and normalizing empty-scope factors (Lemma 4.5). -/
def constructBalancedSchedules (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let raw := greedySchedulePass n m Q r C edges
  (raw.1.map fun o => o.getD (List.replicate Q 0),
    normalizeEmptyFactorSchedules Q edges (raw.2.map fun o => o.getD (List.replicate Q 0)))

/-! ### Section 2: Prefix invariants and Lemma 4.5 occupancy bounds -/

private theorem run_greedySlotStepBody_params (params : ScheduleParams)
    (initScheds : List (Option (List ℕ)) × List (Option (List ℕ))) (s : ℕ) :
    (IndexFold.run greedySlotStepBody s (params, initScheds)).2.1 = params := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [IndexFold.run_succ]; simp only [IndexFold.step, greedySlotStepBody]
    cases pendingSlotOfState _ <;> simp only [Option.elim_none, Option.elim_some, ih]

/-- Outer-loop prefix invariant: at every slot prefix `s`, `varSched` has length `n`, `facSched`
has length `m`, and every assigned word has length `Q` with digits `< max r 1`. -/
theorem run_greedySlotStepBody_wf (n m Q r C : ℕ) (edges : List (ℕ × ℕ)) (s : ℕ) :
    let scheds := slotStateSchedules (IndexFold.run greedySlotStepBody s
      (((n, m, Q), (r, C), edges), (List.replicate n none, List.replicate m none)))
    scheds.1.length = n ∧ scheds.2.length = m ∧
      (∀ o ∈ scheds.1, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) ∧
      (∀ o ∈ scheds.2, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) := by
  induction s with
  | zero =>
    simp only [IndexFold.run_zero, List.length_replicate, true_and]
    have hnone (N : ℕ) : ∀ o ∈ List.replicate N (none : Option (List ℕ)),
        ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1 := fun o ho _ hw => by
      rcases List.mem_replicate.mp ho with ⟨_, rfl⟩; cases hw
    exact ⟨hnone n, hnone m⟩
  | succ s ih =>
    have hp := run_greedySlotStepBody_params ((n, m, Q), (r, C), edges)
      (List.replicate n none, List.replicate m none) s
    rw [IndexFold.run_succ]; simp only [IndexFold.step, greedySlotStepBody]
    cases pendingSlotOfState _ with
    | none => exact ih
    | some slot =>
      simp only [Option.elim_some, slotStateParams, slotStateSchedules]; rw [hp]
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
      · simp only [updateSlotSchedules, Bool.false_eq_true, ↓reduceIte, List.length_set]
        exact ⟨h1, h2, hset hw1 (length_streamBestSlotLabel _ _ _ _ _ _ _)
          (fun _ hx => mem_streamBestSlotLabel_lt_max _ _ _ _ _ _ _ hx), hw2⟩
      · simp only [updateSlotSchedules, ↓reduceIte, List.length_set]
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
  dsimp only [slotStateSchedules] at hm_len hwf1 hwf2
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
        (((n, m, Q), (r, C), edges), (List.replicate n none, List.replicate m none))).2.2.2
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
      (partialScheduleListOfFin res.1, partialScheduleListOfFin res.2) := by
  dsimp only
  let toLists (assigned : (Fin n → Option (Fin Q → Fin r)) × (Fin m → Option (Fin Q → Fin r))) :=
    (partialScheduleListOfFin assigned.1, partialScheduleListOfFin assigned.2)
  let slotKey : Fin n ⊕ Fin m → Bool × ℕ
    | .inl v => (false, v.val)
    | .inr f => (true, f.val)
  have hstep (assigned : (Fin n → Option (Fin Q → Fin r)) × (Fin m → Option (Fin Q → Fin r)))
      (s : Fin n ⊕ Fin m) :
      (if (readSlotSchedule (slotKey s) (toLists assigned)).isSome then toLists assigned
        else updateSlotSchedules (slotKey s)
          (some (streamBestSlotLabel n Q r C (edgesOfFin edge) (toLists assigned) (slotKey s)))
          (toLists assigned)) =
        toLists (greedyLabelStep edge C (candidateScheduleList hr Q) assigned s) := by
    have hlen := length_streamBestSlotLabel n Q r C (edgesOfFin edge) (toLists assigned) (slotKey s)
    have hlt : ∀ x ∈ streamBestSlotLabel n Q r C (edgesOfFin edge) (toLists assigned) (slotKey s),
        x < r := fun _ hx => mem_streamBestSlotLabel_lt hr _ _ _ _ _ _ hx
    have hread : readSlotSchedule (slotKey s) (toLists assigned) =
        (s.elim assigned.1 assigned.2).map scheduleToWord := by
      cases s <;>
        simp only [slotKey, toLists, readSlotSchedule, Bool.false_eq_true, ↓reduceIte,
          partialScheduleListOfFin, List.getD_ofFn, Sum.elim_inl, Sum.elim_inr]
    rw [hread]; dsimp only [toLists]
    cases hval : s.elim assigned.1 assigned.2 with
    | some _ =>
      cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] at hval <;>
        simp only [Option.map_some, Option.isSome_some, ↓reduceIte, greedyLabelStep, hval]
    | none =>
      cases s with
      | inl v =>
        simp only [Sum.elim_inl] at hval
        simp only [slotKey, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          greedyLabelStep, hval, updateSlotSchedules]
        rw [set_partialScheduleListOfFin (hr := hr) assigned.1 v _ hlen hlt,
          streamBestSlotLabel_false_eq_bestVariableLabel hr edge assigned.1 assigned.2 C v]
      | inr f =>
        simp only [Sum.elim_inr] at hval
        simp only [slotKey, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          greedyLabelStep, hval, updateSlotSchedules]
        rw [set_partialScheduleListOfFin (hr := hr) assigned.2 f _ hlen hlt,
          streamBestSlotLabel_true_eq_bestFactorLabel hr edge assigned.1 assigned.2 C f]
  let slotFin (s : ℕ) (hs : s < n + m) : Fin n ⊕ Fin m :=
    if h : s < n then .inl ⟨s, h⟩ else .inr ⟨s - n, by omega⟩
  have hslots_eq : (List.ofFn fun v : Fin n => (Sum.inl v : Fin n ⊕ Fin m)) ++
      (List.ofFn fun f : Fin m => Sum.inr f) =
      List.ofFn fun i : Fin (n + m) => slotFin i.val i.isLt := by
    apply List.ext_getElem (by simp only [List.length_append, List.length_ofFn])
    intro s _ hsm; simp only [List.length_ofFn] at hsm
    simp only [List.getElem_ofFn]; by_cases hsn : s < n
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hsn)]
      simp only [List.getElem_ofFn, slotFin, hsn, ↓reduceDIte]
    · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn, slotFin, hsn, ↓reduceDIte]
  rw [hslots_eq, greedySchedulePass]
  let params : ScheduleParams := ((n, m, Q), (r, C), edgesOfFin edge)
  let initScheds := (List.replicate n (none : Option (List ℕ)),
    List.replicate m (none : Option (List ℕ)))
  have hrep_ofFn (N : ℕ) : List.replicate N (none : Option (List ℕ)) =
      partialScheduleListOfFin (Q := Q) (r := r) (fun _ : Fin N => none) := by
    simp only [partialScheduleListOfFin, Option.map_none, List.ofFn_const]
  have hloop : ∀ k (hk : k ≤ n + m),
      (IndexFold.run greedySlotStepBody k (params, initScheds)).2.2 =
        toLists (greedyLabelPass edge C (candidateScheduleList hr Q)
          (List.ofFn fun i : Fin k => slotFin i.val (lt_of_lt_of_le i.isLt hk))
          (fun _ => none, fun _ => none)) := by
    intro k hk; induction k with
    | zero =>
      simp only [IndexFold.run_zero, List.ofFn_zero, greedyLabelPass, List.foldl_nil, initScheds,
        toLists]
      exact Prod.ext (hrep_ofFn n) (hrep_ofFn m)
    | succ k ih =>
      have hk_lt : k < n + m := by omega
      let prev := greedyLabelPass edge C (candidateScheduleList hr Q)
        (List.ofFn fun i : Fin k => slotFin i.val (lt_trans i.isLt hk_lt))
        (fun _ => none, fun _ => none)
      have hst_eta : IndexFold.run greedySlotStepBody k (params, initScheds) =
          (k, (params, toLists prev)) :=
        Prod.ext (IndexFold.run_index _ _ _)
          (Prod.ext (run_greedySlotStepBody_params _ _ _) (ih (Nat.le_of_lt hk_lt)))
      have hsnoc : greedyLabelPass edge C (candidateScheduleList hr Q)
          (List.ofFn fun i : Fin (k + 1) => slotFin i.val (lt_of_lt_of_le i.isLt hk))
          (fun _ => none, fun _ => none) =
          greedyLabelStep edge C (candidateScheduleList hr Q) prev (slotFin k hk_lt) := by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.val_castSucc, Fin.val_last, greedyLabelPass, List.foldl_append,
          List.foldl_cons, List.foldl_nil, prev]
      rw [hsnoc, IndexFold.run_succ, hst_eta]
      simp only [IndexFold.step, greedySlotStepBody, pendingSlotOfState, params]
      have hsl : slotOfIndex n m k = some (slotKey (slotFin k hk_lt)) := by
        by_cases hkn : k < n <;>
          simp only [slotOfIndex, min_eq_right (Nat.le_of_lt hk_lt), slotFin, slotKey, hkn, hk_lt,
            ↓reduceIte, ↓reduceDIte]
      have hst := hstep prev (slotFin k hk_lt)
      simp only [hsl, Option.elim_some]
      cases hcond : (readSlotSchedule (slotKey (slotFin k hk_lt)) (toLists prev)).isSome <;>
        simpa only [hcond, ↓reduceIte, Bool.false_eq_true, Option.elim_none,
          Option.elim_some] using hst
  exact hloop (n + m) le_rfl

/-- Typed variable schedule `Fin n → Fin Q → Fin r` extracted from `constructBalancedSchedules`. -/
def constructedVarSchedule {r : ℕ} (hr : 1 ≤ r) (n m Q C : ℕ) (edges : List (ℕ × ℕ))
    (v : Fin n) : Fin Q → Fin r :=
  wordToSchedule hr Q (((constructBalancedSchedules n m Q r C edges).1).getD v.val [])

/-- Typed factor schedule `Fin m → Fin Q → Fin r` extracted from `constructBalancedSchedules`. -/
def constructedFactorSchedule {r : ℕ} (hr : 1 ≤ r) (n m Q C : ℕ) (edges : List (ℕ × ℕ))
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

/-! ### Section 3: Hypergraph-valid bit-length bounds and native machine certificates -/

/-- Encoding of runtime inputs `((n, m, Q), (r, C), edges)` to `constructBalancedSchedules`. -/
def encScheduleParams : ScheduleParams ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary))
    (encProd (encProd encNat encNat) (encList (encProd encNat encNat)))

/-- Encoding of outer `IndexFold` accumulator `(ScheduleParams, (varSched, facSched))`. -/
def encOuterAcc :
    (ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ)))) ↪ List Bool :=
  encProd encScheduleParams encPartialSchedules

/-- Encoding of a pair `(varSched, facSched)` of complete schedule tables, with labels in binary:
the framed list of variable schedule words, then the list of factor schedule words. Each list is
the concatenation of its framed words, each word the concatenation of its framed labels. -/
abbrev encCompleteSchedules : List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))

end Cslib.BalancedSchedules

end

public section

namespace Cslib.BalancedSchedules

open Finset Cslib.GenericRAM Turing.MultiTapeTM

/-- Encoded bit-length bound for an incidence list `edges` with endpoints `< m` and `< n`. -/
theorem length_encEdges_le_of_lt {n m : ℕ} {edges : List (ℕ × ℕ)}
    (h : ∀ e ∈ edges, e.1 < m ∧ e.2 < n) :
    (encList (encProd encNat encNat) edges).length ≤
      edges.length * (6 * (encNat (n + m)).length + 3) := by
  rw [length_encList]
  have hle : ∀ x ∈ edges.map (fun e => 2 * (encProd encNat encNat e).length + 1),
      x ≤ 6 * (encNat (n + m)).length + 3 := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain ⟨hf, hv⟩ := h e he
    have h1 := length_encNat_mono (by omega : e.1 ≤ n + m)
    have h2 := length_encNat_mono (by omega : e.2 ≤ n + m)
    enc_len
  simpa only [List.length_map, smul_eq_mul] using
    List.sum_le_length_nsmul _ (6 * (encNat (n + m)).length + 3) hle

/-- Encoded bit-length bound for partial schedule tables `(varSched, facSched)` of lengths `n, m`
whose assigned words have length `Q` and digits `< max r 1`. -/
theorem length_encPartialSchedules_le {n m Q r : ℕ}
    {scheds : List (Option (List ℕ)) × List (Option (List ℕ))}
    (h1 : scheds.1.length = n) (h2 : scheds.2.length = m)
    (hw1 : ∀ o ∈ scheds.1, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1)
    (hw2 : ∀ o ∈ scheds.2, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) :
    (encPartialSchedules scheds).length ≤
      2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1 := by
  have hlist {L : List (Option (List ℕ))} {N : ℕ} (hN : L.length = N)
      (hw : ∀ o ∈ L, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) :
      (encList (encSilentOption (encList encNat)) L).length ≤
        N * (2 * Q * (2 * (encNat r).length + 1) + 3) := by
    rw [length_encList, ← hN]
    have hle : ∀ x ∈ L.map (fun o => 2 * (encSilentOption (encList encNat) o).length + 1),
        x ≤ 2 * Q * (2 * (encNat r).length + 1) + 3 := by
      intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx; cases o with
      | none => enc_len
      | some w =>
        obtain ⟨hlw, hmw⟩ := hw (some w) ho w rfl
        have hwl := length_encList_word_le hlw hmw
        enc_len [Nat.mul_assoc 2 Q]
    simpa only [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul _ (2 * Q * (2 * (encNat r).length + 1) + 3) hle
  rw [encPartialSchedules, length_encProd]
  have hb1 := hlist h1 hw1; have hb2 := hlist h2 hw2
  calc 2 * (encList (encSilentOption (encList encNat)) scheds.1).length + 1 +
        (encList (encSilentOption (encList encNat)) scheds.2).length
      ≤ 2 * (n * (2 * Q * (2 * (encNat r).length + 1) + 3)) + 1 +
          m * (2 * Q * (2 * (encNat r).length + 1) + 3) := by omega
    _ = (2 * n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1 := by ring
    _ ≤ 2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1

/-- Explicit `O((n + m + 1) * (Q + 1) * log(r + 2) + |E| * log(n + m + 2) + log(C + 2))` inner-loop
prefix bit-length bound for valid hypergraph incidences and partial schedules. -/
theorem length_encSlotSelectState_run_valid_le {n m Q r C : ℕ} {edges : List (ℕ × ℕ)}
    {scheds : List (Option (List ℕ)) × List (Option (List ℕ))} {slot : Bool × ℕ} {j : ℕ}
    (hj : j ≤ r ^ Q) (hslot : slot.2 ≤ n + m)
    (hedges : ∀ e ∈ edges, e.1 < m ∧ e.2 < n)
    (h1 : scheds.1.length = n) (h2 : scheds.2.length = m)
    (hw1 : ∀ o ∈ scheds.1, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1)
    (hw2 : ∀ o ∈ scheds.2, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) :
    (encProd encNat encSlotSelectAcc
      (IndexFold.run selectSlotStep j
        (((n, Q), (r, C), edges), (slot, (scheds, none))))).length ≤
      36 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) +
        28 * edges.length * ((encNat (n + m)).length + 1) + 9 * (encNat C).length + 60 := by
  have hed := length_encEdges_le_of_lt hedges
  have hsch := length_encPartialSchedules_le h1 h2 hw1 hw2
  have helen := length_encNat_le_self edges.length
  have hnlen := length_encNat_le_self n; have hQlen := length_encNat_le_self Q
  have hcub : 2 * (2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
      8 * Q * (encNat r).length + 22 * (n + m) + 14 * Q + 18 * (encNat r).length + 34 ≤
      36 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) := by
    rw [show 36 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) =
      (2 * (2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
        8 * Q * (encNat r).length + 22 * (n + m) + 14 * Q + 18 * (encNat r).length + 34) +
      (20 * ((n + m) * Q * (encNat r).length) + 28 * ((n + m) * Q) +
        36 * ((n + m) * (encNat r).length) + 28 * (Q * (encNat r).length) +
        2 * (n + m) + 22 * Q + 18 * (encNat r).length) by ring]
    exact Nat.le_add_right _ _
  have hed' : 4 * (encList (encProd encNat encNat) edges).length +
      2 * (encNat edges.length).length ≤ 28 * edges.length * ((encNat (n + m)).length + 1) := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left 4 hed) (Nat.mul_le_mul_left 2 helen)).trans ?_
    rw [show 28 * edges.length * ((encNat (n + m)).length + 1) =
      (4 * (edges.length * (6 * (encNat (n + m)).length + 3)) + 2 * edges.length) +
      (4 * (edges.length * (encNat (n + m)).length) + 14 * edges.length) by ring]
    exact Nat.le_add_right _ _
  refine (length_encSlotSelectState_run_le n Q r C edges scheds slot hj).trans ?_
  enc_len [encStreamSlotIn, encScoreParams]

/-- All-prefix live-state bit-length bound for the outer `(n + m)`-slot `IndexFold.run` loop across
every visited slot prefix `s ≤ n + m`, in terms of input parameters and valid edges. -/
theorem length_encOuterState_run_valid_le {n m Q r C : ℕ} {edges : List (ℕ × ℕ)}
    {s : ℕ} (hs : s ≤ n + m) (hedges : ∀ e ∈ edges, e.1 < m ∧ e.2 < n) :
    (encProd encNat encOuterAcc
      (IndexFold.run greedySlotStepBody s
        (((n, m, Q), (r, C), edges), (List.replicate n none, List.replicate m none)))).length ≤
      24 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) +
        28 * edges.length * ((encNat (n + m)).length + 1) + 8 * (encNat C).length + 40 := by
  have hp := run_greedySlotStepBody_params ((n, m, Q), (r, C), edges)
    (List.replicate n none, List.replicate m none) s
  obtain ⟨h1, h2, hw1, hw2⟩ := run_greedySlotStepBody_wf n m Q r C edges s
  have hsch := length_encPartialSchedules_le h1 h2 hw1 hw2
  dsimp only [slotStateSchedules] at hsch
  have hed := length_encEdges_le_of_lt hedges
  have hslen := (length_encNat_le_self s).trans hs
  have hcub : (2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
      10 * (n + m) + 4 * Q + 8 * (encNat r).length + 23 ≤
      24 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) := by
    have hring : 24 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) =
        ((2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
          10 * (n + m) + 4 * Q + 8 * (encNat r).length + 23) +
        (16 * ((n + m) * Q * (encNat r).length) + 20 * ((n + m) * Q) +
          24 * ((n + m) * (encNat r).length) + 24 * (Q * (encNat r).length) +
          8 * (n + m) + 20 * Q + 16 * (encNat r).length) := by ring
    rw [hring]
    exact Nat.le_add_right _ _
  have hed' : 2 * (encList (encProd encNat encNat) edges).length ≤
      28 * edges.length * ((encNat (n + m)).length + 1) := by
    refine (Nat.mul_le_mul_left 2 hed).trans ?_
    have hring : 28 * edges.length * ((encNat (n + m)).length + 1) =
        2 * (edges.length * (6 * (encNat (n + m)).length + 3)) +
        (16 * (edges.length * (encNat (n + m)).length) + 22 * edges.length) := by ring
    rw [hring]
    exact Nat.le_add_right _ _
  rw [IndexFold.length_run]
  enc_len [encOuterAcc, hp, encScheduleParams]

private theorem scheduleParams_parts_le (p : ScheduleParams) :
    p.numVars + p.numFactors ≤ (encScheduleParams p).length ∧
      p.wordLen ≤ (encScheduleParams p).length ∧
      (encNat p.alphabetSize).length ≤ (encScheduleParams p).length ∧
      (encNat p.degreeCap).length ≤ (encScheduleParams p).length ∧
      (encList (encProd encNat encNat) p.edges).length ≤ (encScheduleParams p).length := by
  simp only [ScheduleParams.numVars, ScheduleParams.numFactors, ScheduleParams.wordLen,
    ScheduleParams.alphabetSize, ScheduleParams.degreeCap, ScheduleParams.edges,
    encScheduleParams, length_encProd, encUnary_apply, List.length_replicate]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Unconditional all-prefix live-state bit-length bound for the outer `(n + m)`-slot
`IndexFold.run` loop in terms of input bit length `L = |encScheduleParams p|`. -/
theorem length_encOuterState_run_le (p : ScheduleParams) {s : ℕ}
    (hs : let ((n, m, _), _) := p; s ≤ n + m) :
    (encProd encNat encOuterAcc
      (IndexFold.run greedySlotStepBody s
        (let ((n, m, _), _) := p; (p, (List.replicate n none, List.replicate m none))))).length ≤
      8 * (encScheduleParams p).length ^ 3 + 4 * (encScheduleParams p).length ^ 2 +
        10 * (encScheduleParams p).length + 3 := by
  rcases p with ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
  obtain ⟨hnm, hQ, hr, -, -⟩ := scheduleParams_parts_le ((n, m, Q), (r, C), edges)
  set L := (encScheduleParams ((n, m, Q), (r, C), edges)).length with hL
  have hp := run_greedySlotStepBody_params ((n, m, Q), (r, C), edges)
    (List.replicate n none, List.replicate m none) s
  obtain ⟨h1, h2, hw1, hw2⟩ := run_greedySlotStepBody_wf n m Q r C edges s
  have hsch := length_encPartialSchedules_le h1 h2 hw1 hw2
  have hslen : (encNat s).length ≤ L := (length_encNat_le_self s).trans (hs.trans hnm)
  have hprod : 2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) ≤
      8 * L ^ 3 + 4 * L ^ 2 + 6 * L :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnm)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 1)) 3)).trans_eq (by ring)
  dsimp only [slotStateSchedules] at hsch ⊢
  rw [IndexFold.length_run]
  enc_len [encOuterAcc, hp, ← hL]

/-- Structured input `(numVars, numFactors, stepIdx)` to `slotOfIndex`. -/
private structure SlotIdxIn where
  /-- Number of variable slots `n` (encoded in unary). -/
  numVars : ℕ
  /-- Number of factor slots `m` (encoded in unary). -/
  numFactors : ℕ
  /-- Outer step index `s` (encoded in binary). -/
  stepIdx : ℕ

/-- Purely private flat encoding of `SlotIdxIn`: framed unary `numVars`, framed unary
`numFactors`, then binary `stepIdx`. -/
private enc_structure encSlotIdxIn : SlotIdxIn where
  numVars : encUnary, numFactors : encUnary, stepIdx : encNat

/-- `slotOfIndex` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_slotOfIndex :
    ComputableInPolyTime (fun ((n, m), s) => slotOfIndex n m s)
      (encProd (encProd encUnary encUnary) encNat)
        (encSilentOption (encProd encBool encUnary)) := by
  let encOut := encSilentOption (encProd encBool encUnary)
  have _ := ComputableInPolyTime.binary_min_unary'
    (by polytime : ComputableInPolyTime (fun q : SlotIdxIn => q.numVars + q.numFactors)
      encSlotIdxIn encUnary)
    (by polytime : ComputableInPolyTime SlotIdxIn.stepIdx encSlotIdxIn encNat)
  have hlt {f : SlotIdxIn → ℕ} (hf : ComputableInPolyTime f encSlotIdxIn encUnary) :=
    ComputableInPolyTime.binary_lt'
      (by polytime : ComputableInPolyTime SlotIdxIn.stepIdx encSlotIdxIn encNat)
      (ComputableInPolyTime.unary_to_binary.comp' hf)
  have hstruct : ComputableInPolyTime
      (fun q : SlotIdxIn => slotOfIndex q.numVars q.numFactors q.stepIdx) encSlotIdxIn encOut := by
    refine ((hlt (f := SlotIdxIn.numVars) (by polytime)).ite'
      (by polytime : ComputableInPolyTime
        (fun q : SlotIdxIn => some (false, min (q.numVars + q.numFactors) q.stepIdx)) _ encOut)
      ((hlt (f := fun q => q.numVars + q.numFactors) (by polytime)).ite'
        (by polytime : ComputableInPolyTime
          (fun q : SlotIdxIn => some (true, min (q.numVars + q.numFactors) q.stepIdx - q.numVars))
          _ encOut)
        (.const none))).of_enc_eq fun q => ?_
    unfold slotOfIndex
    by_cases h1 : q.stepIdx < q.numVars
    · simp only [h1, decide_true, ↓reduceIte, encOut]
    · by_cases h2 : q.stepIdx < q.numVars + q.numFactors <;>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, encOut]
  exact (hstruct.comp (by polytime : ComputableInPolyTime
    (fun ((n, m), s) => SlotIdxIn.mk n m s)
    (encProd (encProd encUnary encUnary) encNat) encSlotIdxIn)).of_enc_eq fun ((_, _), _) => rfl

private abbrev OuterAcc : Type :=
  ScheduleParams × (List (Option (List ℕ)) × List (Option (List ℕ)))
private abbrev OuterSt : Type := ℕ × OuterAcc
private abbrev encOuterSt : OuterSt ↪ List Bool := encProd encNat encOuterAcc
private abbrev encSlotOpt : Option (Bool × ℕ) ↪ List Bool := encSilentOption
    (encProd encBool encUnary)

/-- Structured view of the outer `IndexFold` accumulator `(params, (varSched, facSched))`. -/
private structure OuterAccView where
  /-- Immutable schedule construction parameters. -/
  params : ScheduleParams
  /-- Current partial variable schedules. -/
  varSched : List (Option (List ℕ))
  /-- Current partial factor schedules. -/
  facSched : List (Option (List ℕ))

/-- Bit-for-bit encoding of `OuterAccView` matching `encOuterAcc`: framed `encScheduleParams`,
framed partial variable schedules, then partial factor schedules. -/
private enc_structure encOuterAccView : OuterAccView where
  params : encScheduleParams,
  varSched : (encList (encSilentOption (encList encNat))),
  facSched : (encList (encSilentOption (encList encNat)))

/-- Structured view of the outer `IndexFold` loop state `(stepIdx, (params, (varSched,
facSched)))`. -/
private structure OuterState where
  /-- Outer loop index `s` (encoded in binary). -/
  stepIdx : ℕ
  /-- Immutable schedule construction parameters. -/
  params : ScheduleParams
  /-- Current partial variable schedules. -/
  varSched : List (Option (List ℕ))
  /-- Current partial factor schedules. -/
  facSched : List (Option (List ℕ))

/-- Bit-for-bit encoding of `OuterState` matching `encProd encNat encOuterAcc`: framed binary
`stepIdx`, framed `encScheduleParams`, framed partial variable schedules, then partial factor
schedules. -/
private enc_structure encOuterState : OuterState where
  stepIdx : encNat,
  params : encScheduleParams,
  varSched : (encList (encSilentOption (encList encNat))),
  facSched : (encList (encSilentOption (encList encNat)))

/-- Structured pair of an outer loop state and a selected `(isFactor, slotIdx)` slot. -/
private structure OuterSlot where
  /-- Current outer loop state. -/
  state : OuterState
  /-- Whether the selected slot is a factor slot (`true`) or variable slot (`false`). -/
  isFactor : Bool
  /-- Slot index within its side (encoded in unary). -/
  slotIdx : ℕ

/-- Bit-for-bit encoding of `OuterSlot` matching `encProd encOuterSt (encProd encBool encUnary)`:
framed `encOuterState`, framed `encBool` `isFactor`, then unary `slotIdx`. -/
private enc_structure encOuterSlot : OuterSlot where
  state : encOuterState,
  isFactor : encBool,
  slotIdx : encUnary

private abbrev encFinIn : (OuterSlot × List ℕ) ↪ List Bool :=
  encProd encOuterSlot (encList encNat)

private def outerStateOfSt (st : OuterSt) : OuterState :=
  let (s, (p, (vs, fs))) := st
  ⟨s, p, vs, fs⟩

private def outerSlotOfPair (q : OuterSt × (Bool × ℕ)) : OuterSlot :=
  let (st, (isFac, idx)) := q
  ⟨outerStateOfSt st, isFac, idx⟩

private def outerAccViewOfAcc (q : OuterAcc) : OuterAccView :=
  let (p, (vs, fs)) := q
  ⟨p, vs, fs⟩

@[local fun_prop]
private theorem computableInPolyTime_schedNumVars :
    ComputableInPolyTime ScheduleParams.numVars encScheduleParams encUnary := by
  polytime [encScheduleParams]

@[local fun_prop]
private theorem computableInPolyTime_schedNumFactors :
    ComputableInPolyTime ScheduleParams.numFactors encScheduleParams encUnary := by
  polytime [encScheduleParams]

@[local fun_prop]
private theorem computableInPolyTime_schedWordLen :
    ComputableInPolyTime ScheduleParams.wordLen encScheduleParams encUnary := by
  polytime [encScheduleParams]

@[local fun_prop]
private theorem computableInPolyTime_schedAlphabetSize :
    ComputableInPolyTime ScheduleParams.alphabetSize encScheduleParams encNat := by
  polytime [encScheduleParams]

@[local fun_prop]
private theorem computableInPolyTime_schedDegreeCap :
    ComputableInPolyTime ScheduleParams.degreeCap encScheduleParams encNat := by
  polytime [encScheduleParams]

@[local fun_prop]
private theorem computableInPolyTime_schedEdges :
    ComputableInPolyTime ScheduleParams.edges encScheduleParams
      (encList (encProd encNat encNat)) := by
  polytime [encScheduleParams]

private theorem computableInPolyTime_pendingSlotOfState :
    ComputableInPolyTime pendingSlotOfState encOuterSt encSlotOpt := by
  have hstruct : ComputableInPolyTime
      (fun st : OuterState => pendingSlotOfState (st.stepIdx, (st.params, (st.varSched,
        st.facSched))))
      encOuterState encSlotOpt := by
    unfold pendingSlotOfState slotStateParams slotStateSchedules
    have hsl := computableInPolyTime_slotOfIndex.comp' (by polytime :
      ComputableInPolyTime
        (fun st : OuterState => ((st.params.numVars, st.params.numFactors), st.stepIdx))
        encOuterState _)
    have _ := (computableInPolyTime_readSlotSchedule.comp' (by polytime [encPartialSchedules] :
      ComputableInPolyTime
        (fun q : OuterState × (Bool × ℕ) => (q.2, (q.1.varSched, q.1.facSched)))
        (encProd encOuterState (encProd encBool encUnary)) _)).optionIsSome
    exact ComputableInPolyTime.optionElimWithInput hsl (.const none) (by polytime [encSlotOpt])
  exact (hstruct.comp (.of_eq (f := outerStateOfSt) fun (_, (_, (_, _))) => rfl)).of_enc_eq
    fun (_, (_, (_, _))) => rfl

private def streamSlotInOfOuter (q : OuterSlot) : StreamSlotIn :=
  let p := q.state.params
  (((p.numVars, p.wordLen), (p.alphabetSize, p.degreeCap), p.edges),
    ((q.isFactor, q.slotIdx), (q.state.varSched, q.state.facSched)))

private def finishGreedySlotStep (q : OuterSlot × List ℕ) : OuterAcc :=
  (q.1.state.params,
    updateSlotSchedules (q.1.isFactor, q.1.slotIdx) (some q.2)
      (q.1.state.varSched, q.1.state.facSched))

private theorem computableInPolyTime_streamSlotInOfOuter :
    ComputableInPolyTime streamSlotInOfOuter encOuterSlot encStreamSlotIn := by
  polytime [streamSlotInOfOuter, encStreamSlotIn, encPartialSchedules, encScoreParams]

private theorem computableInPolyTime_finishGreedySlotStep :
    ComputableInPolyTime finishGreedySlotStep encFinIn encOuterAcc := by
  have _ := computableInPolyTime_updateSlotSchedules.comp'
    (by polytime [encFinIn, encPartialSchedules] : ComputableInPolyTime
      (fun q : OuterSlot × List ℕ =>
        (((q.1.isFactor, q.1.slotIdx), some q.2), (q.1.state.varSched, q.1.state.facSched)))
      encFinIn _)
  polytime [finishGreedySlotStep, encFinIn, encOuterAcc]

private noncomputable def greedySlotStepBodyCertificate :
    NativeCertificate greedySlotStepBody encOuterSt encOuterAcc :=
  let cToSlot :
      NativeCertificate outerSlotOfPair (encProd encOuterSt (encProd encBool encUnary))
        encOuterSlot :=
    NativeCertificate.ofPolyTime (.of_eq fun ((_, (_, (_, _))), (_, _)) => rfl)
  let cId : NativeCertificate id encOuterSlot encOuterSlot :=
    NativeCertificate.linear (ComputableInO.of_linear (.of_eq fun _ => rfl))
  NativeCertificate.option
    (NativeCertificate.ofPolyTime computableInPolyTime_pendingSlotOfState)
    (NativeCertificate.linear (ComputableInO.snd encNat encOuterAcc))
    ((((NativeCertificate.ofPolyTime computableInPolyTime_finishGreedySlotStep).comp
      (cId.prod (streamBestSlotCertificate.comp
        (NativeCertificate.ofPolyTime computableInPolyTime_streamSlotInOfOuter)))).comp
      cToSlot).congr fun ((_, (_, (_, _))), (_, _)) => rfl)

private def outerCount (p : ScheduleParams) : ℕ := p.numVars + p.numFactors

private def outerInit (p : ScheduleParams) : OuterAcc :=
  (p, (List.replicate p.numVars none, List.replicate p.numFactors none))

private def finalizeBalancedSchedulesView (q : OuterAccView) : List (List ℕ) × List (List ℕ) :=
  let Q := q.params.wordLen; let edges := q.params.edges
  (q.varSched.map fun o => o.getD (List.replicate Q 0),
    normalizeEmptyFactorSchedules Q edges (q.facSched.map fun o => o.getD (List.replicate Q 0)))

private def finalizeBalancedSchedules (q : OuterAcc) : List (List ℕ) × List (List ℕ) :=
  finalizeBalancedSchedulesView (outerAccViewOfAcc q)

private theorem computableInPolyTime_outerCount :
    ComputableInPolyTime outerCount encScheduleParams encNat := by
  polytime [outerCount, encScheduleParams]

private theorem computableInPolyTime_outerInit :
    ComputableInPolyTime outerInit encScheduleParams encOuterAcc := by
  polytime [outerInit, encOuterAcc, encScheduleParams, encPartialSchedules]

private theorem computableInPolyTime_finalizeBalancedSchedules :
    ComputableInPolyTime finalizeBalancedSchedules encOuterAcc encCompleteSchedules := by
  have hview : ComputableInPolyTime finalizeBalancedSchedulesView encOuterAccView
      encCompleteSchedules := by
    polytime [finalizeBalancedSchedulesView, normalizeEmptyFactorSchedules, encCompleteSchedules]
  exact hview.comp (.of_eq fun (_, (_, _)) => rfl)

private noncomputable def outerAccCertificate :
    NativeCertificate
      (fun p : ScheduleParams => (IndexFold.run greedySlotStepBody (outerCount p) (outerInit p)).2)
      encScheduleParams encOuterAcc :=
  NativeCertificate.snd (IndexFold.certificate
    (NativeCertificate.ofPolyTime computableInPolyTime_outerCount)
    (NativeCertificate.ofPolyTime computableInPolyTime_outerInit)
    greedySlotStepBodyCertificate)

/-- Uniform native machine certificate for `greedySchedulePass`. -/
noncomputable def greedySchedulePassCertificate :
    NativeCertificate
      (fun ((n, m, Q), (r, C), edges) => greedySchedulePass n m Q r C edges)
      encScheduleParams encPartialSchedules :=
  NativeCertificate.snd outerAccCertificate

/-- Uniform native machine certificate for `constructBalancedSchedules` ([OpenAI2026ETH],
Lemma 4.5, p. 31). -/
noncomputable def constructBalancedSchedulesCertificate :
    NativeCertificate
      (fun ((n, m, Q), (r, C), edges) =>
        constructBalancedSchedules n m Q r C edges)
      encScheduleParams encCompleteSchedules :=
  ((NativeCertificate.ofPolyTime computableInPolyTime_finalizeBalancedSchedules).comp
    outerAccCertificate).congr fun ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩ => by
      have hp := run_greedySlotStepBody_params ((n, m, Q), (r, C), edges)
        (List.replicate n none, List.replicate m none) (n + m)
      dsimp only [Function.comp_apply, outerCount, outerInit, finalizeBalancedSchedules,
        finalizeBalancedSchedulesView, outerAccViewOfAcc, constructBalancedSchedules,
        greedySchedulePass]
      rw [hp]

private theorem greedySlotStepBodyCertificate_factorTimePolySpace :
    greedySlotStepBodyCertificate.FactorTimePolySpace
      (fun st : OuterSt =>
        (outerStateOfSt st).params.alphabetSize ^ (outerStateOfSt st).params.wordLen + 1) := by
  have hIn := streamBestSlotCertificate_factorTimePolySpace.comp_polyPre
    computableInPolyTime_streamSlotInOfOuter fun _ => Nat.succ_pos _
  have hId := (NativeCertificate.FactorTimePolySpace.ofIsPolynomial
    (NativeCertificate.linear_isPolynomial
      (ComputableInO.of_linear (.of_eq fun _ => rfl) :
        ComputableInO id encOuterSlot encOuterSlot _ _))).mono
    fun q : OuterSlot =>
      Nat.succ_pos (q.state.params.alphabetSize ^ q.state.params.wordLen)
  have hYesSlot := (hId.prod_same hIn).comp_ofPolyTime (fun _ => Nat.succ_pos _)
    computableInPolyTime_finishGreedySlotStep
  have hYes := (hYesSlot.comp_polyPre
    (.of_eq fun ((_, (_, (_, _))), (_, _)) => rfl :
      ComputableInPolyTime outerSlotOfPair (encProd encOuterSt (encProd encBool encUnary))
        encOuterSlot)
    fun _ => Nat.succ_pos _).congr fun ((_, (_, (_, _))), (_, _)) => rfl
  exact NativeCertificate.FactorTimePolySpace.option (fun _ => Nat.succ_pos _)
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      computableInPolyTime_pendingSlotOfState).mono fun _ => Nat.succ_pos _)
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.linear_isPolynomial (ComputableInO.snd encNat encOuterAcc))).mono
      fun _ => Nat.succ_pos _)
    hYes fun (_, (_, (_, _))) _ _ => le_rfl

private theorem outerAccCert_factorTimePolySpace :
    outerAccCertificate.FactorTimePolySpace
      (fun p : ScheduleParams => p.alphabetSize ^ p.wordLen + 1) := by
  let bOuter (L : ℕ) := 8 * L ^ 3 + 4 * L ^ 2 + 10 * L + 3
  refine (IndexFold.certificate_factorTimePolySpace_of_polyBounded
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_outerCount)
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_outerInit)
    greedySlotStepBodyCertificate_factorTimePolySpace
    (by unfold encScheduleParams; growth_poly)
    (fun _ => Nat.succ_pos _) (B := fun p => bOuter (encScheduleParams p).length)
    (by growth_poly) (fun p s _ => ?_) (fun p s hs => ?_)).snd
  · have hp := run_greedySlotStepBody_params p
      (List.replicate p.numVars none, List.replicate p.numFactors none) s
    exact Nat.le_of_eq (by dsimp only [outerInit, outerStateOfSt]; rw [hp])
  · have h := length_encOuterState_run_le p hs
    change (encProd encNat encOuterAcc (IndexFold.run greedySlotStepBody s (outerInit p))).length ≤
      bOuter (encScheduleParams p).length at h
    enc_len at h ⊢

/-- `greedySchedulePassCertificate` runs in `(r ^ Q + 1) * poly(|input|)` native time and
polynomial workspace. -/
theorem greedySchedulePassCertificate_factorTimePolySpace :
    greedySchedulePassCertificate.FactorTimePolySpace
      (fun p : ScheduleParams => let ((_, _, Q), (r, _), _) := p; r ^ Q + 1) :=
  outerAccCert_factorTimePolySpace.snd

/-- `constructBalancedSchedulesCertificate` runs in `(r ^ Q + 1) * poly(|input|)` native time and
polynomial workspace. -/
theorem constructBalancedSchedulesCertificate_factorTimePolySpace :
    constructBalancedSchedulesCertificate.FactorTimePolySpace
      (fun p : ScheduleParams => let ((_, _, Q), (r, _), _) := p; r ^ Q + 1) :=
  (outerAccCert_factorTimePolySpace.comp_ofPolyTime (fun _ => Nat.succ_pos _)
    computableInPolyTime_finalizeBalancedSchedules).congr _

/-- Trajectory-maximum time and polynomial-workspace bounds for `greedySchedulePassCertificate`:
`O((r ^ Q + 1) * poly(|input|))` native time and polynomial workspace. -/
theorem greedySchedulePassCertificate_bounds :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧ Monotone poly ∧
      ∀ p : ScheduleParams,
        let ((_, _, Q), (r, _), _) := p
        greedySchedulePassCertificate.time p ≤
          (r ^ Q + 1) * poly (encScheduleParams p).length ∧
        greedySchedulePassCertificate.space p ≤ poly (encScheduleParams p).length :=
  greedySchedulePassCertificate_factorTimePolySpace.exists_mono_poly

/-- `greedySchedulePass` runs in `O((r ^ Q + 1) * poly(|input|))` native time and polynomial
workspace. -/
theorem computableInO_greedySchedulePass :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInO
        (fun ((n, m, Q), (r, C), edges) => greedySchedulePass n m Q r C edges)
        encScheduleParams encPartialSchedules
        (fun p => let ((_, _, Q), (r, _), _) := p; (r ^ Q + 1) * poly (encScheduleParams p).length)
        (fun p => poly (encScheduleParams p).length) :=
  greedySchedulePassCertificate_factorTimePolySpace.exists_poly_computableInO

/-- `greedySchedulePass` runs in polynomial workspace (`ComputableInPolySpace`). -/
theorem computableInPolySpace_greedySchedulePass :
    ComputableInPolySpace
      (fun ((n, m, Q), (r, C), edges) => greedySchedulePass n m Q r C edges)
      encScheduleParams encPartialSchedules :=
  greedySchedulePassCertificate_factorTimePolySpace.computableInPolySpace

/-- Trajectory-maximum time and polynomial-workspace bounds for
`constructBalancedSchedulesCertificate` ([OpenAI2026ETH], Lemma 4.5, pp. 30–31). -/
theorem constructBalancedSchedulesCertificate_bounds :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧ Monotone poly ∧
      ∀ p : ScheduleParams,
        let ((_, _, Q), (r, _), _) := p
        constructBalancedSchedulesCertificate.time p ≤
          (r ^ Q + 1) * poly (encScheduleParams p).length ∧
        constructBalancedSchedulesCertificate.space p ≤ poly (encScheduleParams p).length :=
  constructBalancedSchedulesCertificate_factorTimePolySpace.exists_mono_poly

/-- `constructBalancedSchedules` runs in `O((r ^ Q + 1) * poly(|input|))` native time
and polynomial workspace. For valid incidence endpoints, this gives
`poly(n, m, |E|, D, Q, r, C)` bit operations, where `D = r ^ (2 * Q)`. -/
theorem computableInO_constructBalancedSchedules :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInO
        (fun ((n, m, Q), (r, C), edges) =>
          constructBalancedSchedules n m Q r C edges)
        encScheduleParams encCompleteSchedules
        (fun p => let ((_, _, Q), (r, _), _) := p; (r ^ Q + 1) * poly (encScheduleParams p).length)
        (fun p => poly (encScheduleParams p).length) :=
  constructBalancedSchedulesCertificate_factorTimePolySpace.exists_poly_computableInO

/-- `constructBalancedSchedules` runs in polynomial workspace (`ComputableInPolySpace`) without
materializing `r ^ Q` candidate words. -/
theorem computableInPolySpace_constructBalancedSchedules :
    ComputableInPolySpace
      (fun ((n, m, Q), (r, C), edges) =>
        constructBalancedSchedules n m Q r C edges)
      encScheduleParams encCompleteSchedules :=
  constructBalancedSchedulesCertificate_factorTimePolySpace.computableInPolySpace

end Cslib.BalancedSchedules

end
