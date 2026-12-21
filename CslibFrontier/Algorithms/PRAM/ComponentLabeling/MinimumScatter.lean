/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.Block
public import Mathlib.Order.Bounds.Defs
public import CslibFrontier.Computability.PRAM.Specification
import CslibFrontier.Computability.PRAM.StageSpec
import CslibFrontier.Algorithms.PRAM.SortedRuns

/-!
# Minimum scatter of indexed proposals

The input consists of destination and candidate columns. The number of
destinations serves as the sentinel for disabled records. Each enabled record
proposes its candidate to a destination. Each destination must have a proposal.
A default proposal per vertex gives this property in the hook step.

## Main results

* `crcw_spec` gives the minimum at every destination in at most 13 steps.
* `crew_spec` uses sorted proposals. Only the first proposal for a destination
  writes, so all writes are exclusive. This takes at most 19 steps.

For `k` proposals both stages use `O(k + 1)` work and `O(k)` local words.
The exact bounds are `limit` and `crewLimit`.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.MinimumScatter

open WordRAM (Fits)

variable {n k M P w : ℕ}

/-- A candidate vertex to be installed at a destination vertex. -/
structure Proposal (n : ℕ) where
  /-- Destination index in the output block. -/
  target : Fin n
  /-- Candidate at that destination. -/
  candidate : Fin n

/-- Address blocks for the proposal records. -/
structure Columns (k M : ℕ) where
  /-- One target index per slot. -/
  target : Block k M
  /-- One candidate index per slot. -/
  candidate : Block k M

/-- Disabled slots follow all real target indices under numerical sorting. -/
@[expose] def targetKey (proposals : Fin k → Option (Proposal n)) (i : Fin k) : ℕ :=
  ((proposals i).map (·.target.val)).getD n

/-- The target sentinel is n. A disabled slot's candidate word is unrestricted. -/
structure Columns.Reads (columns : Columns k M) (memory : Memory M w)
    (proposals : Fin k → Option (Proposal n)) : Prop where
  /-- Each slot holds its destination or the sentinel. -/
  target (i : Fin k) :
    (memory (columns.target.cell i)).val = targetKey proposals i
  /-- A live slot holds its proposed value. -/
  candidate {i : Fin k} {p : Proposal n} (enabled : proposals i = some p) :
    (memory (columns.candidate.cell i)).val = p.candidate.val

/-- The candidates that submitted a proposal to the specified vertex. -/
@[expose] def values (proposals : Fin k → Option (Proposal n)) (v : Fin n) : Set (Fin n) :=
  {c | ∃ i, proposals i = some ⟨v, c⟩}

/-- The output stores the least candidate at each covered destination. -/
structure ReadsMinima (output : Block n M) (proposals : Fin k → Option (Proposal n))
    (memory : Memory M w) : Prop where
  /-- Each output word is a candidate and is least among the proposals to its cell. -/
  minimum (v : Fin n) : ∃ candidate : Fin n,
    (memory (output.cell v)).val = candidate.val ∧ IsLeast (values proposals v) candidate

private def scatterLane (columns : Columns k M) (output : Block n M) (i : Fin k) : Lane :=
  let target := Expr.readAt (columns.target.cell i)
  .branch (.less target (.literal n))
    (.store (.bin .add (.literal output.base) target) (.readAt (columns.candidate.cell i)))
    .idle

/-- One processor per proposal submits to the computed target under minimum arbitration. -/
def crcw (columns : Columns k M) (output : Block n M) : Program P :=
  .stage (Stage.prefix P (scatterLane columns output))

/-- The bound for the scatter stage, including its barrier. -/
@[expose] def limit (k M : ℕ) : Usage := ⟨13, 1 + k * 12, M + k * 2⟩

private def submission (output : Block n M) (width : Fits w M) (p : Proposal n) : Write M w :=
  ⟨output.cell p.target, ⟨p.candidate.val,
    width.of_le (p.candidate.isLt.le.trans output.length_le)⟩⟩

private theorem lane_eval (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : Fits w M) {proposals : Fin k → Option (Proposal n)}
    (reads : columns.Reads memory proposals) (i : Fin k) :
    ∃ result, (scatterLane columns output i).eval memory = some result ∧
      result.value = (proposals i).map (submission output width) ∧
      result.steps ≤ 12 ∧ result.registers ≤ 2 := by
  have one : Fits w 1 := width.of_le (Fin.pos (columns.target.cell i))
  have hit := Expr.eval_readAt memory (columns.target.cell i)
    (width.of_le (columns.target.cell i).isLt.le)
  have bound : Fits w n := width.of_le output.length_le
  have test := Expr.eval_less_of_eval hit (Expr.eval_literal memory bound)
    (one.of_le (by split <;> decide))
  cases h : proposals i with
  | none =>
    have target : (memory (columns.target.cell i)).val = n := by
      simpa [targetKey, h] using reads.target i
    have result : (Expr.less (.readAt (columns.target.cell i)) (.literal n)).eval memory =
        some ⟨⟨0, Nat.two_pow_pos w⟩, 4, 2⟩ := by simpa [target] using test
    exact ⟨_, Lane.eval_branch_of_eval
        (yes := .store (.bin .add (.literal output.base) (.readAt (columns.target.cell i)))
          (.readAt (columns.candidate.cell i))) (no := .idle)
        result (Lane.eval_idle memory), rfl, show 5 ≤ 12 by decide, le_rfl⟩
  | some p =>
    have target : (memory (columns.target.cell i)).val = p.target.val := by
      simpa [targetKey, h] using reads.target i
    have result : (Expr.less (.readAt (columns.target.cell i)) (.literal n)).eval memory =
        some ⟨⟨1, one⟩, 4, 2⟩ := by simpa [target, p.target.isLt] using test
    have targetEval : Evaluates memory (.readAt (columns.target.cell i)) p.target.val 2 1 :=
      ⟨_, hit, target, le_rfl, le_rfl⟩
    have address := Evaluates.bin (op := .add)
      (Evaluates.literal memory (width.of_le ((Nat.le_add_right _ _).trans output.bounds)))
      targetEval (width.of_le (output.cell p.target).isLt.le)
    have candidate := Evaluates.readAt memory (columns.candidate.cell i)
      (width.of_le (columns.candidate.cell i).isLt.le)
    obtain ⟨out, run, ⟨⟨cell, word⟩, wrote, dest, val⟩, time, space⟩ :=
      Evaluates.store address candidate (output.cell p.target).isLt
    refine ⟨_, Lane.eval_branch_of_eval (no := .idle) result run, ?_,
      Nat.add_le_add_left time 5, max_le le_rfl space⟩
    have hc : cell = output.cell p.target := Fin.ext dest
    have hw : word = (submission output width p).word := Subtype.ext (val.trans (reads.candidate h))
    rw [wrote, hc, hw]
    rfl

private theorem scatter_spec (output : Block n M)
    {memory : Memory M w} (width : Fits w M) (workers : k ≤ P)
    {proposals assigned : Fin k → Option (Proposal n)} {rule : WriteRule}
    {lanes : Fin k → Lane} (steps live : ℕ)
    (evaluated : ∀ i, ∃ result, (lanes i).eval memory = some result ∧
      result.value = (assigned i).map (submission output width) ∧
      result.steps ≤ steps ∧ result.registers ≤ live)
    (source : ∀ {i p}, assigned i = some p → proposals i = some p)
    (dominates : ∀ {i p}, proposals i = some p →
      ∃ j q, assigned j = some q ∧ q.target = p.target ∧ q.candidate ≤ p.candidate)
    (exclusive : rule = .crew → ∀ {i j p q},
      assigned i = some p → assigned j = some q → p.target = q.target → i = j)
    (covered : ∀ v, ∃ c, c ∈ values proposals v) :
    (Program.stage (Stage.prefix P lanes)).FramedSpec rule memory (Set.range output.cell)
      ⟨1 + steps, 1 + k * steps, M + k * live⟩ (ReadsMinima output proposals) := by
  classical
  choose row run writes time space using evaluated
  have active {i : Fin k} {write : Write M w} (h : (row i).value = some write) :
      ∃ p, assigned i = some p ∧ submission output width p = write := by
    rw [writes] at h
    exact Option.mem_map.mp h
  have submitted {i : Fin k} {p : Proposal n} (h : assigned i = some p) :
      (row i).value = some (submission output width p) := by
    rw [writes, h, Option.map_some]
  refine Stage.prefix_framedSpec workers row run ?_ ?_ time space ?_
  · intro crew i j left right hleft hright eq
    obtain ⟨p, hl, rfl⟩ := active hleft
    obtain ⟨q, hr, rfl⟩ := active hright
    exact exclusive crew hl hr (output.cell_injective eq)
  · intro i write hw
    obtain ⟨p, _, rfl⟩ := active hw
    exact ⟨p.target, rfl⟩
  · intro after commits
    constructor
    intro v
    obtain ⟨candidate, i, hi⟩ := covered v
    obtain ⟨j, proposal, hj, destination, _⟩ := dominates hi
    obtain ⟨⟨q, winner, hq, same, installed⟩, _⟩ := commits.minimum (submitted hj)
    obtain ⟨p, hp, rfl⟩ := active hq
    have target : p.target = v := (output.cell_injective same).trans destination
    cases p with
    | mk target' candidate =>
      change target' = v at target
      subst target'
      have wrote : after (output.cell v) = (submission output width ⟨v, candidate⟩).word := by
        simpa only [submission, destination] using installed
      refine ⟨candidate, congrArg Subtype.val wrote, ⟨⟨q, source hp⟩, ?_⟩⟩
      intro other ho
      obtain ⟨slot', hs⟩ := ho
      obtain ⟨j', p', assigned', target', smaller⟩ := dominates hs
      have least := (commits.minimum (submitted assigned')).2
      change (after (output.cell p'.target)).val ≤ p'.candidate.val at least
      rw [target', wrote] at least
      exact least.trans smaller

/-- A minimum-combining scatter has one barrier and a constant instruction count
per active lane. Every destination must have a proposal. -/
theorem crcw_spec (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : Fits w M) (workers : k ≤ P)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (covered : ∀ v, ∃ c, c ∈ values proposals v) :
    (crcw columns output : Program P).FramedSpec .minCrcw memory (Set.range output.cell)
      (limit k M) (ReadsMinima output proposals) := by
  apply scatter_spec (assigned := proposals) output width workers 12 2 _ _ _ _ covered
  · exact lane_eval columns output memory width reads
  · exact fun h => h
  · exact fun {i p} h => ⟨i, p, h, rfl, le_rfl⟩
  · intro h
    cases h

/-- Sorting a proposal array groups targets and puts the least candidate first
within each enabled run. -/
structure Sorted (proposals : Fin k → Option (Proposal n)) : Prop where
  /-- Target keys increase weakly. -/
  targets : Monotone (targetKey proposals)
  /-- Candidates increase weakly within a target run. -/
  candidates {i j : Fin k} {p q : Proposal n} :
    i ≤ j → proposals i = some p → proposals j = some q → p.target = q.target →
      p.candidate ≤ q.candidate

private def headProposal (proposals : Fin k → Option (Proposal n)) (i : Fin k) :
    Option (Proposal n) :=
  if SortedRuns.IsHead (targetKey proposals) i then proposals i else none

private def crewLane (columns : Columns k M) (output : Block n M) (i : Fin k) : Lane :=
  if i.val = 0 then scatterLane columns output i else
    .branch (.equal (.readAt (columns.target.cell (SortedRuns.previous i)))
      (.readAt (columns.target.cell i))) .idle (scatterLane columns output i)

/-- The first slot of each target run publishes its candidate. -/
def crew (columns : Columns k M) (output : Block n M) : Program P :=
  .stage (Stage.prefix P (crewLane columns output))

/-- The bound for run-head detection followed by exclusive scatter. -/
@[expose] def crewLimit (k M : ℕ) : Usage := ⟨19, 1 + k * 18, M + k * 2⟩

private theorem crewLane_eval (columns : Columns k M) (output : Block n M)
    (memory : Memory M w) (width : Fits w M)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (i : Fin k) : ∃ result, (crewLane columns output i).eval memory = some result ∧
    result.value = (headProposal proposals i).map (submission output width) ∧
    result.steps ≤ 18 ∧ result.registers ≤ 2 := by
  obtain ⟨chosen, he, value, charge, words⟩ := lane_eval columns output memory width reads i
  by_cases zero : i.val = 0
  · have head : SortedRuns.IsHead (targetKey proposals) i := .inl zero
    refine ⟨_, ?_, ?_, charge.trans (by decide), words⟩
    · simpa only [crewLane, ite_eq_left zero] using he
    · simpa only [headProposal, ite_eq_left head] using value
  · let prev := SortedRuns.previous i
    let here := columns.target.cell i
    let there := columns.target.cell prev
    have ht := Expr.eval_readAt memory there (width.of_le there.isLt.le)
    have hh := Expr.eval_readAt memory here (width.of_le here.isLt.le)
    have one : Fits w 1 := width.of_le (Fin.pos (columns.target.cell i))
    have test := Expr.eval_equal_of_eval ht hh (one.of_le (by split <;> decide))
    by_cases eq : targetKey proposals prev = targetKey proposals i
    · have matchKeys : (memory there).val = (memory here).val := by
        simpa only [there, here, reads.target] using eq
      simp only [ite_eq_left matchKeys] at test
      have he' := Lane.eval_branch_of_eval (yes := .idle) (no := scatterLane columns output i)
        test (Lane.eval_idle memory)
      have noHead : ¬ SortedRuns.IsHead (targetKey proposals) i := by
        exact fun h => h.elim zero (fun different => different eq)
      exact ⟨_, by simpa only [crewLane, ite_eq_right zero] using he',
        by simp only [headProposal, ite_eq_right noHead, Option.map_none],
        (show 6 ≤ 18 by decide), le_rfl⟩
    · have different : (memory there).val ≠ (memory here).val := by
        simpa only [there, here, reads.target] using eq
      simp only [ite_eq_right different] at test
      have he' := Lane.eval_branch_of_eval (yes := .idle)
        (no := scatterLane columns output i) test he
      have head : SortedRuns.IsHead (targetKey proposals) i := .inr eq
      refine ⟨⟨chosen.value, 2 + 2 + 1 + 1 + chosen.steps,
        max (max 1 (1 + 1)) chosen.registers⟩, ?_, ?_, ?_, ?_⟩
      · simpa only [crewLane, ite_eq_right zero, here, there, prev] using he'
      · simpa only [headProposal, ite_eq_left head] using value
      · exact Nat.add_le_add_left charge 6
      · exact max_le le_rfl words

/-- Exclusive scatter of a sorted proposal array realizes the same minima as
minimum-combining scatter, including when several slots hold the minimum. -/
theorem crew_spec (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : Fits w M) (workers : k ≤ P)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (sorted : Sorted proposals) (covered : ∀ v, ∃ c, c ∈ values proposals v) :
    (crew columns output : Program P).FramedSpec .crew memory (Set.range output.cell)
      (crewLimit k M) (ReadsMinima output proposals) := by
  have readHead {i : Fin k} {p : Proposal n} (h : headProposal proposals i = some p) :
      SortedRuns.IsHead (targetKey proposals) i ∧ proposals i = some p := by
    unfold headProposal at h
    split at h
    next head => exact ⟨head, h⟩
    next => cases h
  have key {i : Fin k} {p : Proposal n} (h : proposals i = some p) :
      targetKey proposals i = p.target.val := by simp [targetKey, h]
  apply scatter_spec (assigned := headProposal proposals) output width workers 18 2
    (crewLane_eval columns output memory width reads) (fun h => (readHead h).2) ?_ ?_ covered
  · intro i p proposal
    obtain ⟨j, le, head, eq⟩ := SortedRuns.exists_head (targetKey proposals) i
    have hj : targetKey proposals j = p.target.val := eq.trans (key proposal)
    cases h : proposals j with
    | none =>
      have impossible : n = p.target.val := by simpa [targetKey, h] using hj
      exact ((p.target.isLt).ne impossible.symm).elim
    | some q =>
      have same : q.target = p.target := Fin.ext ((key h).symm.trans hj)
      exact ⟨j, q, by simpa only [headProposal, ite_eq_left head] using h,
        same, sorted.candidates le h proposal same⟩
  · intro _ i j p q hi hj eq
    obtain ⟨left, hp⟩ := readHead hi
    obtain ⟨right, hq⟩ := readHead hj
    exact SortedRuns.head_unique sorted.targets left right
      ((key hp).trans ((congrArg Fin.val eq).trans (key hq).symm))

/-- A minimum-scatter implementation. Outside `written` the final memory
agrees with the initial snapshot. -/
structure Backend (columns : Columns k M) (output : Block n M) (written : Set (Fin M))
    (rule : WriteRule) (P w : ℕ) where
  /-- Scatter program. -/
  code : Program P
  /-- The cost bound includes any proposal reordering. -/
  limit : Usage
  /-- A covered proposal array gives the same minima under either rule. -/
  correct {memory : Memory M w} {proposals : Fin k → Option (Proposal n)} :
    Fits w M → columns.Reads memory proposals →
    (∀ v, ∃ c, c ∈ values proposals v) →
    code.FramedSpec rule memory written limit (ReadsMinima output proposals)

/-- Direct use of minimum arbitration without rearranging the proposal array. -/
@[expose] def Backend.crcw (columns : Columns k M) (output : Block n M) {written : Set (Fin M)}
    (workers : k ≤ P) (included : Set.range output.cell ⊆ written) :
    Backend columns output written .minCrcw P w where
  code := MinimumScatter.crcw columns output
  limit := MinimumScatter.limit k M
  correct width reads covered := by
    have spec := crcw_spec columns output _ width workers reads covered
    exact spec.mono included le_rfl (fun {_} h => h)

end Cslib.PRAM.ComponentLabeling.MinimumScatter
