/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.Space
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time–space lower bounds for ordered write-only sorting on branching programs and `MultiTapeTM`

This module formalizes multi-output `R`-way deterministic branching programs emitting a sequential
write-only output stream (`MultiOutputBranchingProgram`) and proves unconditional quadratic
time–space lower bounds `T · S = Ω(n²)` for **ordered write-only sorting** of `n` integers in
`Fin R` (`4 * n ≤ R`, including the canonical `R = n ^ 2` range) on both multi-output `R`-way
branching programs and canonical multi-tape Turing machines (`Turing.MultiTapeTM`), after
[BorodinCook1982] (*SIAM J. Comput.* 11(2):287–297).

## Model scope and comparison with [BorodinCook1982]

Borodin and Cook [BorodinCook1982] prove `T · S = Ω(n² / log n)` for sorting/ranking `n` integers
in `[1, n²]` on `R`-way branching programs that may emit `(index, rank)` pairs in **arbitrary
order** (subsequently tightened to `Ω(n²)` in the arbitrary-order model by Beame, 1991). The
`R`-way branching-program theorems in this module instead require **strictly ordered write-only
output** (`P.eval x = sortedList x`, or `encodeSortedList b x` in the bit-stream variant): this
narrower branching-program output convention directly yields `T · S = Ω(n²)` without a `log n`
factor because each contiguous phase output slice determines `k` consecutive sorted elements from
only a single starting offset (`n` or `n * b` choices) rather than an arbitrary `k`-element subset.
The arbitrary-order `(index, rank)` `R`-way branching-program bound of [BorodinCook1982] is not
formalized here.

On canonical `Turing.MultiTapeTM`, the one-way write-only output tape inherently enforces
sequential ordered emission (`output = encodeSortedList b x`), so the `MultiTapeTM` sorting lower
bounds below hold directly for standard write-only sorting Turing machines without any extra
output-order assumption.

1. **Multi-output `R`-way deterministic branching programs**
   (`MultiOutputBranchingProgram`, `MultiOutputBranchingProgram.eval`, `evalTime`, `RunsInTime`,
   `ofBranchingProgram`, `Graph.exists_program_runsInTime`): extends `BranchingProgram` cleanly to
   sequential write-only output streams (`List Out`) emitted along branch edges and sinks, with
   single-bit `BranchingProgram` embedding via `ofBranchingProgram` and ranked-graph compilation
   preserving node count and time bound.
2. **Borodin–Cook `k`-output decision-tree counting lemma**: on block-offset inputs
   `x(π, c) i = (π i) * 4 + c (π i) ∈ Fin R` (`4 * n ≤ R`, `π ∈ Perm (Fin n)`, `c : Fin n → Fin 4`),
   any `q`-step execution starting from a fixed node (`q ≤ n / 8`) can correctly reconstruct `k`
   fixed consecutive sorted offsets `c j₀, …, c (j₀ + k - 1)` on at most a
   `((1 + 8 * q / n) / 4) ^ k ≤ (1 / 2) ^ k` fraction of all `n! * 4 ^ n` inputs.
3. **Unconditional ordered write-only `R`-way sorting time–space lower bounds (`T · S = Ω(n²)`)**:
   - `borodinCook_sorting_timeSpace_lower_bound`: every
     `MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R)` (`2 ≤ n`, `4 * n ≤ R`) that outputs
     `sortedList x = (List.ofFn x).mergeSort (· ≤ ·)` in strictly sorted order in time `T`
     satisfies `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size`.
   - `borodinCook_sorting_sq_range_timeSpace_lower_bound`: specialization to canonical `R = n ^ 2`
     (`4 ≤ n`).
   - `borodinCook_bitStream_sorting_timeSpace_lower_bound`: bit-stream variant emitting `b`-bit
     binary encodings (`R ≤ 2 ^ b`, `1 ≤ b`) in strictly sorted order, yielding
     `n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2)`.
4. **Native `Turing.MultiTapeTM` compilation and sorting lower bound**:
   - `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`: compiles any `T`-step,
     visited-space-`s` `MultiTapeTM` reading `encodeWordVec b x` into a bit-stream
     `MultiOutputBranchingProgram (Fin n) (Fin R) Bool` reusing `Turing.SpaceConfigNode`.
   - `Turing.MultiTapeTM.borodinCook_sorting_timeSpace_lower_bound` and
     `Turing.MultiTapeTM.borodinCook_sorting_linearSpace_lower_bound`: unconditional
     `T · (s + log T + log (n * b)) = Ω(n²)` lower bound directly on canonical `MultiTapeTM`.

## Main definitions

* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Step`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Nodes`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram`: multi-output deterministic `R`-way
  branching programs with sequential write-only output streams.
* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.eval`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.evalTime`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.RunsInTime`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.ofBranchingProgram`: output stream, query
  time, and embedding of single-bit `BranchingProgram`.
* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Graph`: ranked graph representation.
* `Cslib.BranchingPrograms.sortedList`, `Cslib.BranchingPrograms.encodeWordVec`,
  `Cslib.BranchingPrograms.encodeSortedList`: canonical sorting output and `b`-bit binary word
  encoding.

## Main results

* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Graph.exists_program_runsInTime`:
  time-bounded compilation of ranked graphs to `MultiOutputBranchingProgram`.
* `Cslib.BranchingPrograms.borodinCook_sorting_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.borodinCook_sorting_sq_range_timeSpace_lower_bound`: unconditional
  `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size` lower bound for ordered write-only sorting on `R`-way
  branching programs (after [BorodinCook1982]).
* `Cslib.BranchingPrograms.borodinCook_bitStream_sorting_timeSpace_lower_bound`: bit-stream
  ordered write-only `R`-way sorting time–space lower bound.
* `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`,
  `Turing.MultiTapeTM.borodinCook_sorting_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.borodinCook_sorting_linearSpace_lower_bound`: native `MultiTapeTM`
  multi-output branching-program compilation and write-only sorting time–space lower bounds.

## References

* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Function
open scoped BigOperators

/-! ### Part 1: Multi-output deterministic `R`-way branching programs -/

/-- The action at a node of a multi-output deterministic branching program over inputs `ι → α`
emitting symbols in `Out` and transitioning to `Node`: either a sink emitting a final list of
outputs, or a query reading coordinate `i`, emitting `emit (x i)`, and moving to `next (x i)`. -/
inductive MultiOutputBranchingProgram.Step (ι α Out Node : Type*) where
  /-- A sink emitting `emit` and halting. -/
  | sink (emit : List Out)
  /-- A query reading `i`, emitting `emit (x i)`, and moving to `next (x i)`. -/
  | branch (i : ι) (emit : α → List Out) (next : α → Node)

namespace MultiOutputBranchingProgram

variable {ι α Out Node : Type*}

/-- A topologically ordered sequence of `n` nodes of a multi-output branching program: every branch
node moves only to strictly earlier nodes. -/
inductive Nodes (ι α Out : Type*) : ℕ → Type _ where
  /-- The empty sequence. -/
  | empty : Nodes ι α Out 0
  /-- Appending a node acting by `step` to `P`. -/
  | node {n : ℕ} (P : Nodes ι α Out n) (step : Step ι α Out (Fin n)) : Nodes ι α Out (n + 1)

namespace Nodes

/-- The output stream emitted starting from node `v` on input `x`. -/
@[expose]
def eval (x : ι → α) : {n : ℕ} → Nodes ι α Out n → Fin n → List Out
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink out => out
        | .branch i em next => em (x i) ++ P.eval x (next (x i)))
      (P.eval x) v

/-- The number of input queries made from node `v` on input `x` before reaching a sink. -/
@[expose]
def evalTime (x : ι → α) : {n : ℕ} → Nodes ι α Out n → Fin n → ℕ
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => 0
        | .branch i _ next => P.evalTime x (next (x i)) + 1)
      (P.evalTime x) v

/-- The action at node `v`, with successors lifted into `Fin n`. -/
@[expose]
def stepOf : {n : ℕ} → Nodes ι α Out n → Fin n → Step ι α Out (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink out => .sink out
        | .branch i em next => .branch i em fun a => (next a).castSucc)
      (fun u => match P.stepOf u with
        | .sink out => .sink out
        | .branch i em next => .branch i em fun a => (next a).castSucc)
      v

/-- Build a node sequence from a step function indexing into strictly earlier nodes. -/
@[expose]
def ofFn : {n : ℕ} → ((k : ℕ) → k < n → Step ι α Out (Fin k)) → Nodes ι α Out n
  | 0, _ => .empty
  | n + 1, f => .node (ofFn fun k hk => f k (Nat.lt_succ_of_lt hk)) (f n (Nat.lt_succ_self n))

@[simp]
theorem eval_node_castSucc {n : ℕ} (P : Nodes ι α Out n) (step : Step ι α Out (Fin n))
    (x : ι → α) (v : Fin n) : (P.node step).eval x v.castSucc = P.eval x v := by
  simp only [eval, Fin.lastCases_castSucc]

@[simp]
theorem eval_node_last_sink {n : ℕ} (P : Nodes ι α Out n) (out : List Out) (x : ι → α) :
    (P.node (.sink out)).eval x (Fin.last n) = out := by
  simp only [eval, Fin.lastCases_last]

@[simp]
theorem eval_node_last_branch {n : ℕ} (P : Nodes ι α Out n) (i : ι) (em : α → List Out)
    (next : α → Fin n) (x : ι → α) :
    (P.node (.branch i em next)).eval x (Fin.last n) = em (x i) ++ P.eval x (next (x i)) := by
  simp only [eval, Fin.lastCases_last]

@[simp]
theorem evalTime_node_castSucc {n : ℕ} (P : Nodes ι α Out n) (step : Step ι α Out (Fin n))
    (x : ι → α) (v : Fin n) : (P.node step).evalTime x v.castSucc = P.evalTime x v := by
  simp only [evalTime, Fin.lastCases_castSucc]

@[simp]
theorem evalTime_node_last_sink {n : ℕ} (P : Nodes ι α Out n) (out : List Out) (x : ι → α) :
    (P.node (.sink out)).evalTime x (Fin.last n) = 0 := by
  simp only [evalTime, Fin.lastCases_last]

@[simp]
theorem evalTime_node_last_branch {n : ℕ} (P : Nodes ι α Out n) (i : ι) (em : α → List Out)
    (next : α → Fin n) (x : ι → α) :
    (P.node (.branch i em next)).evalTime x (Fin.last n) = P.evalTime x (next (x i)) + 1 := by
  simp only [evalTime, Fin.lastCases_last]

/-- A sink of `ofFn f` emits its output list. -/
theorem eval_ofFn_sink (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {out : List Out},
      f k hk = .sink out → (ofFn f).eval x ⟨k, hk⟩ = out
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, out, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (eval_node_castSucc _ _ x ⟨k, hlt⟩).trans
        (eval_ofFn_sink x (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf)
    · rw [ofFn, hf]
      exact eval_node_last_sink _ out x

/-- A query node of `ofFn f` emits `em (x i)` followed by the output from `next (x i)`. -/
theorem eval_ofFn_branch (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {i : ι}
      {em : α → List Out} {next : α → Fin k}, f k hk = .branch i em next →
        (ofFn f).eval x ⟨k, hk⟩ = em (x i) ++ (ofFn f).eval x ((next (x i)).castLE hk.le)
  | 0, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, i, em, next, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (eval_node_castSucc _ _ x ⟨k, hlt⟩).trans
        ((eval_ofFn_branch x (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf).trans
          (congrArg (em (x i) ++ ·) (eval_node_castSucc _ _ x _).symm))
    · rw [ofFn, hf]
      exact (eval_node_last_branch _ i em next x).trans
        (congrArg (em (x i) ++ ·) (eval_node_castSucc _ _ x _).symm)

/-- A sink of `ofFn f` makes `0` queries. -/
theorem evalTime_ofFn_sink (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {out : List Out},
      f k hk = .sink out → (ofFn f).evalTime x ⟨k, hk⟩ = 0
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, out, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (evalTime_node_castSucc _ _ x ⟨k, hlt⟩).trans
        (evalTime_ofFn_sink x (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf)
    · rw [ofFn, hf]
      exact evalTime_node_last_sink _ out x

/-- A query node of `ofFn f` makes one query plus the queries from `next (x i)`. -/
theorem evalTime_ofFn_branch (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {i : ι}
      {em : α → List Out} {next : α → Fin k}, f k hk = .branch i em next →
        (ofFn f).evalTime x ⟨k, hk⟩ = (ofFn f).evalTime x ((next (x i)).castLE hk.le) + 1
  | 0, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, i, em, next, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (evalTime_node_castSucc _ _ x ⟨k, hlt⟩).trans
        ((evalTime_ofFn_branch x (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf).trans
          (congrArg (· + 1) (evalTime_node_castSucc _ _ x _).symm))
    · rw [ofFn, hf]
      exact (evalTime_node_last_branch _ i em next x).trans
        (congrArg (· + 1) (evalTime_node_castSucc _ _ x _).symm)

private theorem eval_and_evalTime_of_stepOf {n : ℕ} (P : Nodes ι α Out n) (x : ι → α) (v : Fin n) :
    match P.stepOf v with
    | .sink out => P.eval x v = out ∧ P.evalTime x v = 0
    | .branch i em next =>
        P.eval x v = em (x i) ++ P.eval x (next (x i)) ∧
        P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink out =>
        simp only [stepOf, Fin.lastCases_last, eval_node_last_sink, evalTime_node_last_sink,
          and_self]
      | branch i em next =>
        simp only [stepOf, Fin.lastCases_last, eval_node_last_branch, evalTime_node_last_branch,
          eval_node_castSucc, evalTime_node_castSucc, and_self]
    | cast u =>
      specialize ih u
      simp only [stepOf, Fin.lastCases_castSucc]
      cases hsu : P.stepOf u with
      | sink out =>
        rw [hsu] at ih
        simp only [eval_node_castSucc, evalTime_node_castSucc, ih, and_self]
      | branch i em next =>
        rw [hsu] at ih
        simp only [eval_node_castSucc, evalTime_node_castSucc, ih, and_self]

/-- At a sink of `P.stepOf v`, `P.eval x v` emits the sink list and `P.evalTime x v = 0`. -/
theorem eval_of_stepOf_sink {n : ℕ} (P : Nodes ι α Out n) (x : ι → α)
    {v : Fin n} {out : List Out} (h : P.stepOf v = .sink out) :
    P.eval x v = out ∧ P.evalTime x v = 0 := by
  simpa only [h] using P.eval_and_evalTime_of_stepOf x v

/-- At a branch of `P.stepOf v`, `P.eval x v` prepends `em (x i)` and `P.evalTime` increments
by one. -/
theorem eval_of_stepOf_branch {n : ℕ} (P : Nodes ι α Out n) (x : ι → α)
    {v : Fin n} {i : ι} {em : α → List Out} {next : α → Fin n}
    (h : P.stepOf v = .branch i em next) :
    P.eval x v = em (x i) ++ P.eval x (next (x i)) ∧
      P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  simpa only [h] using P.eval_and_evalTime_of_stepOf x v

/-- Set of input coordinates queried when executing `P` from node `v` on input `x`. -/
@[expose]
def queriedCoords [DecidableEq ι] (x : ι → α) : {n : ℕ} → Nodes ι α Out n → Fin n → Finset ι
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => ∅
        | .branch i _ next => insert i (P.queriedCoords x (next (x i))))
      (P.queriedCoords x) v

/-- The number of queried coordinates starting from `v` is at most `P.evalTime x v`. -/
theorem card_queriedCoords_le [DecidableEq ι] (x : ι → α) :
    ∀ {n : ℕ} (P : Nodes ι α Out n) (v : Fin n), (P.queriedCoords x v).card ≤ P.evalTime x v
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => simp only [queriedCoords, Fin.lastCases_last, Finset.card_empty, Nat.zero_le]
      | branch i _ next =>
        simp only [queriedCoords, Fin.lastCases_last, evalTime_node_last_branch]
        exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (P.card_queriedCoords_le x _) 1)
    | cast u =>
      simp only [queriedCoords, Fin.lastCases_castSucc, evalTime_node_castSucc]
      exact P.card_queriedCoords_le x u

/-- Two inputs agreeing on every coordinate in `P.queriedCoords x v` produce the same output from
node `v`. -/
theorem eval_eq_of_eq_on_queriedCoords [DecidableEq ι] {x y : ι → α} :
    ∀ {n : ℕ} (P : Nodes ι α Out n) (v : Fin n),
      (∀ i ∈ P.queriedCoords x v, y i = x i) → P.eval y v = P.eval x v
  | _, .empty, v, _ => v.elim0
  | _, .node P step, v, h => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => simp only [eval_node_last_sink]
      | branch i em next =>
        simp only [queriedCoords, Fin.lastCases_last, Finset.mem_insert] at h
        have hi : y i = x i := h i (Or.inl rfl)
        simp only [eval_node_last_branch, hi]
        exact congrArg (em (x i) ++ ·)
          (P.eval_eq_of_eq_on_queriedCoords (next (x i)) fun j hj => h j (Or.inr hj))
    | cast u =>
      simp only [queriedCoords, Fin.lastCases_castSucc] at h
      simp only [eval_node_castSucc]
      exact P.eval_eq_of_eq_on_queriedCoords u h

private theorem evalTime_lt {n : ℕ} (P : Nodes ι α Out n) (x : ι → α) (v : Fin n) :
    P.evalTime x v < n := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => rw [evalTime_node_last_sink]; exact Nat.zero_lt_succ _
      | branch i em next =>
        rw [evalTime_node_last_branch]
        exact Nat.succ_lt_succ (ih (next (x i)))
    | cast u =>
      rw [evalTime_node_castSucc]
      exact (ih u).trans (Nat.lt_succ_self _)

/-- Lift single-bit `BranchingProgram.Nodes` into `MultiOutputBranchingProgram.Nodes` emitting
`[b]` at each `.sink b`. -/
private def ofBranchingProgramNodes : {n : ℕ} → BranchingProgram.Nodes ι α n → Nodes ι α Bool n
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (ofBranchingProgramNodes P) (.sink [b])
  | _, .node P (.branch i next) => .node (ofBranchingProgramNodes P) (.branch i (fun _ => []) next)

private theorem eval_ofBranchingProgramNodes (x : ι → α) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n),
      (ofBranchingProgramNodes P).eval x v = [P.eval x v]
  | _, .empty, v => v.elim0
  | _, .node P (.sink b), v => by
    induction v using Fin.lastCases with
    | last =>
      rw [ofBranchingProgramNodes, eval_node_last_sink, BranchingProgram.Nodes.eval_node_last_sink]
    | cast u =>
      rw [ofBranchingProgramNodes, eval_node_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
      exact eval_ofBranchingProgramNodes x P u
  | _, .node P (.branch i next), v => by
    induction v using Fin.lastCases with
    | last =>
      rw [ofBranchingProgramNodes, eval_node_last_branch, List.nil_append,
        BranchingProgram.Nodes.eval_node_last_branch]
      exact eval_ofBranchingProgramNodes x P (next (x i))
    | cast u =>
      rw [ofBranchingProgramNodes, eval_node_castSucc, BranchingProgram.Nodes.eval_node_castSucc]
      exact eval_ofBranchingProgramNodes x P u

end Nodes

end MultiOutputBranchingProgram

/-- A *multi-output deterministic `R`-way branching program* over inputs `ι → α` emitting a
sequential write-only output stream in `List Out`: a topologically ordered DAG of `size` nodes with
a start node (an ordered write-only variant of the multi-output `R`-way branching-program model of
[BorodinCook1982]). -/
structure MultiOutputBranchingProgram (ι α Out : Type*) where
  /-- Number of nodes in the branching program. -/
  {size : ℕ}
  /-- Nodes in topological order. -/
  nodes : MultiOutputBranchingProgram.Nodes ι α Out size
  /-- Start node. -/
  start : Fin size

namespace MultiOutputBranchingProgram

variable {ι α Out Node : Type*}

/-- The output stream produced by `P` on input `x`. -/
@[expose]
def eval (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) : List Out :=
  P.nodes.eval x P.start

/-- The number of input queries made by `P` on input `x`. -/
@[expose]
def evalTime (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) : ℕ :=
  P.nodes.evalTime x P.start

/-- `P` runs in time `T` when it makes at most `T` input queries on every input; canonical
`Turing.MultiTapeTM` machines lower directly to this bound via
`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`. -/
@[expose]
def RunsInTime (P : MultiOutputBranchingProgram ι α Out) (T : ℕ) : Prop :=
  ∀ x, P.evalTime x ≤ T

/-- The action at node `v` of `P`. -/
private def stepOf (P : MultiOutputBranchingProgram ι α Out) (v : Fin P.size) :
    Step ι α Out (Fin P.size) :=
  P.nodes.stepOf v

/-- Every execution of a DAG branching program makes strictly fewer than `P.size` queries. -/
theorem evalTime_lt_size (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    P.evalTime x < P.size :=
  P.nodes.evalTime_lt x P.start

/-- Canonical embedding of a single-bit `BranchingProgram` as a `MultiOutputBranchingProgram`. -/
def ofBranchingProgram (P : BranchingProgram ι α) : MultiOutputBranchingProgram ι α Bool where
  nodes := Nodes.ofBranchingProgramNodes P.nodes
  start := P.start

@[simp]
theorem size_ofBranchingProgram (P : BranchingProgram ι α) :
    (ofBranchingProgram P).size = P.size := by rfl

@[simp]
theorem eval_ofBranchingProgram (P : BranchingProgram ι α) (x : ι → α) :
    (ofBranchingProgram P).eval x = [P.eval x] :=
  Nodes.eval_ofBranchingProgramNodes x P.nodes P.start

/-! #### Phase stepping with once-only sink emission -/

/-- Advance execution state `(v, done)` by one step on input `x`. Reaching a sink for the first
time flips `done` to `true` so its output is emitted exactly once. -/
private def oneStepState (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (st : Fin P.size × Bool) : Fin P.size × Bool :=
  if st.2 then st
  else match P.stepOf st.1 with
    | .sink _ => (st.1, true)
    | .branch i _ next => (next (x i), false)

/-- Iterated execution state after `t` steps. -/
private def iterState (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (t : ℕ)
    (st : Fin P.size × Bool) : Fin P.size × Bool :=
  (P.oneStepState x)^[t] st

/-- Output symbols emitted during `t` steps starting from state `st`. -/
private def emitFromState (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    Fin P.size × Bool → ℕ → List Out
  | _, 0 => []
  | (_, true), _ + 1 => []
  | (v, false), t + 1 =>
    match P.stepOf v with
    | .sink out => out
    | .branch i em next => em (x i) ++ P.emitFromState x (next (x i), false) t

private theorem iterState_true (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (v : Fin P.size) (t : ℕ) : P.iterState x t (v, true) = (v, true) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterState, Function.iterate_succ_apply, oneStepState]
    exact ih

private theorem emitFromState_true (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (v : Fin P.size) (t : ℕ) : P.emitFromState x (v, true) t = [] := by
  cases t <;> rfl

private theorem emitFromState_branch (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    {v : Fin P.size} {i : ι} {em : α → List Out} {next : α → Fin P.size} (q : ℕ)
    (h : P.stepOf v = .branch i em next) :
    P.emitFromState x (v, false) (q + 1) =
      em (x i) ++ P.emitFromState x (next (x i), false) q := by
  simp only [emitFromState, h]

private theorem emitFromState_add (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    ∀ (t₁ t₂ : ℕ) (st : Fin P.size × Bool),
      P.emitFromState x st (t₁ + t₂) =
        P.emitFromState x st t₁ ++ P.emitFromState x (P.iterState x t₁ st) t₂
  | 0, _, _ => by
    simp only [Nat.zero_add, emitFromState, List.nil_append, iterState, Function.iterate_zero_apply]
  | t₁ + 1, t₂, (v, true) => by
    rw [Nat.succ_add, emitFromState_true, emitFromState_true, iterState_true, emitFromState_true,
      List.nil_append]
  | t₁ + 1, t₂, (v, false) => by
    rw [Nat.succ_add]
    have hL : P.emitFromState x (v, false) (t₁ + t₂ + 1) =
        match P.stepOf v with
        | .sink out => out
        | .branch i em next => em (x i) ++ P.emitFromState x (next (x i), false) (t₁ + t₂) := rfl
    have hR : P.emitFromState x (v, false) (t₁ + 1) =
        match P.stepOf v with
        | .sink out => out
        | .branch i em next => em (x i) ++ P.emitFromState x (next (x i), false) t₁ := rfl
    rw [hL, hR]
    cases h : P.stepOf v with
    | sink out =>
      have hst : P.iterState x (t₁ + 1) (v, false) = (v, true) := by
        rw [iterState, Function.iterate_succ_apply, oneStepState]
        simp only [Bool.false_eq_true, ↓reduceIte, h]
        exact iterState_true P x v t₁
      rw [hst, emitFromState_true, List.append_nil]
    | branch i em next =>
      have hst : P.iterState x (t₁ + 1) (v, false) = P.iterState x t₁ (next (x i), false) := by
        rw [iterState, Function.iterate_succ_apply, oneStepState]
        simp only [Bool.false_eq_true, ↓reduceIte, h]
        rfl
      rw [hst, List.append_assoc]
      exact congrArg (em (x i) ++ ·) (emitFromState_add P x t₁ t₂ (next (x i), false))

private theorem emitFromState_eq_eval_of_evalTime_lt (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.evalTime x v < t →
      P.emitFromState x (v, false) t = P.nodes.eval x v
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | t + 1, v, ht => by
    unfold emitFromState
    have hstep := Nodes.eval_and_evalTime_of_stepOf P.nodes x v
    cases h : P.stepOf v with
    | sink out =>
      rw [stepOf] at h
      rw [h] at hstep
      exact hstep.1.symm
    | branch i em next =>
      rw [stepOf] at h
      rw [h] at hstep
      rw [hstep.1]
      exact congrArg (em (x i) ++ ·)
        (emitFromState_eq_eval_of_evalTime_lt P x t (next (x i)) (by omega))

private theorem emitFromState_mul_eq_flatMap (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (q : ℕ) :
    ∀ (r : ℕ) (st : Fin P.size × Bool),
      P.emitFromState x st (r * q) =
        ((List.range r).map fun p => P.emitFromState x (P.iterState x (p * q) st) q).flatten
  | 0, _ => by
    simp only [zero_mul, emitFromState, List.range_zero, List.map_nil, List.flatten_nil]
  | r + 1, st => by
    rw [Nat.succ_mul, emitFromState_add, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, emitFromState_mul_eq_flatMap P x q r st]

/-! #### Ranked graph compilation (`Graph`) -/

/-- A multi-output branching program described as a ranked acyclic graph on `Node`. -/
structure Graph (ι α Out Node : Type*) where
  /-- Start node. -/
  start : Node
  /-- Action at each node. -/
  node : Node → Step ι α Out Node
  /-- Rank strictly decreasing along every branch edge. -/
  rank : Node → ℕ
  /-- Every branch edge strictly decreases `rank`. -/
  rank_lt : ∀ v i em next a, node v = .branch i em next → rank (next a) < rank v

namespace Graph

/-- Evaluate a ranked graph starting from node `v` by well-founded recursion on `G.rank v`. -/
@[expose]
def evalNode (G : Graph ι α Out Node) (x : ι → α) (v : Node) : List Out :=
  match _h : G.node v with
  | .sink out => out
  | .branch i em next => em (x i) ++ G.evalNode x (next (x i))
termination_by G.rank v
decreasing_by exact G.rank_lt v i em next (x i) _h

theorem evalNode_sink (G : Graph ι α Out Node) (x : ι → α) {v : Node} {out : List Out}
    (h : G.node v = .sink out) : G.evalNode x v = out := by
  rw [evalNode]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem evalNode_branch (G : Graph ι α Out Node) (x : ι → α) {v : Node} {i : ι}
    {em : α → List Out} {next : α → Node} (h : G.node v = .branch i em next) :
    G.evalNode x v = em (x i) ++ G.evalNode x (next (x i)) := by
  rw [evalNode]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

@[instance_reducible]
private noncomputable def rankOrder [Fintype Node] (G : Graph ι α Out Node) : LinearOrder Node :=
  LinearOrder.lift' (fun v => toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h =>
    (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).2) h)

private noncomputable def index [Fintype Node] (G : Graph ι α Out Node) :
    Node ≃ Fin (Fintype.card Node) :=
  letI := G.rankOrder
  (monoEquivOfFin Node rfl).symm.toEquiv

private theorem index_lt_index [Fintype Node] (G : Graph ι α Out Node) {u v : Node}
    (h : G.rank u < G.rank v) : G.index u < G.index v := by
  let := G.rankOrder
  exact (monoEquivOfFin Node rfl).symm.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private noncomputable def stepAt [Fintype Node] (G : Graph ι α Out Node)
    (k : ℕ) (hk : k < Fintype.card Node) : Step ι α Out (Fin k) :=
  match h : G.node (G.index.symm ⟨k, hk⟩) with
  | .sink out => .sink out
  | .branch i em next => .branch i em fun a =>
    ⟨G.index (next a), by
      have hlt := G.index_lt_index (G.rank_lt _ i em next a h)
      rw [Equiv.apply_symm_apply] at hlt
      exact hlt⟩

private theorem stepAt_sink [Fintype Node] (G : Graph ι α Out Node) {v : Node} {out : List Out}
    (h : G.node v = .sink out) :
    G.stepAt (G.index v).val (G.index v).isLt = .sink out := by
  have hk : G.node (G.index.symm ⟨(G.index v).val, (G.index v).isLt⟩) = .sink out := by
    rw [Fin.eta, Equiv.symm_apply_apply, h]
  unfold stepAt
  split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
  rfl

private theorem stepAt_branch [Fintype Node] (G : Graph ι α Out Node) {v : Node} {i : ι}
    {em : α → List Out} {next : α → Node} (h : G.node v = .branch i em next) :
    G.stepAt (G.index v).val (G.index v).isLt =
      .branch i em
        (fun a => ⟨(G.index (next a)).val, G.index_lt_index (G.rank_lt v i em next a h)⟩) := by
  have hk : G.node (G.index.symm ⟨(G.index v).val, (G.index v).isLt⟩) = .branch i em next := by
    rw [Fin.eta, Equiv.symm_apply_apply, h]
  unfold stepAt
  split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
  rfl

private theorem eval_and_evalTime_stepAt [Fintype Node] (G : Graph ι α Out Node) (x : ι → α)
    (v : Node) :
    (Nodes.ofFn G.stepAt).eval x (G.index v) = G.evalNode x v ∧
    (Nodes.ofFn G.stepAt).evalTime x (G.index v) ≤ G.rank v := by
  cases hnv : G.node v with
  | sink out =>
    have hst := G.stepAt_sink hnv
    exact ⟨(Nodes.eval_ofFn_sink x G.stepAt _ _ hst).trans (G.evalNode_sink x hnv).symm,
      (Nodes.evalTime_ofFn_sink x G.stepAt _ _ hst).trans_le (Nat.zero_le _)⟩
  | branch i em next =>
    have hst := G.stepAt_branch hnv
    have hlt : G.rank (next (x i)) < G.rank v := G.rank_lt v i em next (x i) hnv
    obtain ⟨heval, htime⟩ := G.eval_and_evalTime_stepAt x (next (x i))
    refine ⟨?_, ?_⟩
    · rw [G.evalNode_branch x hnv, ← heval]
      exact Nodes.eval_ofFn_branch x G.stepAt _ _ hst
    · rw [Nodes.evalTime_ofFn_branch x G.stepAt _ _ hst]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt htime hlt)
termination_by G.rank v

/-- **Time-bounded compilation of a ranked graph**: any finite ranked graph compiles to a
`MultiOutputBranchingProgram` of size `Fintype.card Node` computing `G.evalNode · G.start` in time
at most `G.rank G.start`. -/
theorem exists_program_runsInTime [Fintype Node]
    (G : Graph ι α Out Node) :
    ∃ P : MultiOutputBranchingProgram ι α Out,
      P.size = Fintype.card Node ∧
      (∀ x, P.eval x = G.evalNode x G.start) ∧
      P.RunsInTime (G.rank G.start) :=
  ⟨⟨Nodes.ofFn G.stepAt, G.index G.start⟩, rfl,
    fun x => (G.eval_and_evalTime_stepAt x G.start).1,
    fun x => (G.eval_and_evalTime_stepAt x G.start).2⟩

end Graph

end MultiOutputBranchingProgram

/-! ### Part 2: Sorting specification, binary word encoding, and block-offset family -/

/-- The canonical sorted list of the `n` values of `x : Fin n → Fin R`. -/
@[expose]
def sortedList {n R : ℕ} (x : Fin n → Fin R) : List (Fin R) :=
  (List.ofFn x).mergeSort (· ≤ ·)

/-- Encode `n` values in `Fin R` as a flat `n * b`-bit word (`b` little-endian bits per value). -/
@[expose]
def encodeWordVec {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) : List Bool :=
  (List.ofFn x).flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val

/-- Encode the sorted output of `x : Fin n → Fin R` as a flat `n * b`-bit word. -/
@[expose]
def encodeSortedList {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) : List Bool :=
  (sortedList x).flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val

private theorem length_encodeWordVec {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) :
    (encodeWordVec b x).length = n * b := by
  simp only [encodeWordVec, List.length_flatMap, List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul]

private theorem getElem_encodeWordVec {n R : ℕ} {b : ℕ} (hb : 1 ≤ b) (x : Fin n → Fin R)
    (idx : ℕ) (hidx : idx < n * b) :
    (encodeWordVec b x)[idx]'(by rw [length_encodeWordVec]; exact hidx) =
      (x ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩).val.testBit (idx % b) := by
  induction n generalizing idx with
  | zero => simp only [zero_mul] at hidx; exact absurd hidx (Nat.not_lt_zero _)
  | succ n ih =>
    have henc : encodeWordVec b x =
        (List.ofFn fun r : Fin b => (x 0).val.testBit r.val) ++
          encodeWordVec b (fun i => x i.succ) := by
      simp only [encodeWordVec, List.ofFn_succ, List.flatMap_cons]
    simp only [henc]
    by_cases hlt : idx < b
    · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      have hq : idx / b = 0 := Nat.div_eq_of_lt hlt
      have hr : idx % b = idx := Nat.mod_eq_of_lt hlt
      simp only [hq, hr]
      rfl
    · have hge : (List.ofFn fun r : Fin b => (x 0).val.testBit r.val).length ≤ idx := by
        rw [List.length_ofFn]; omega
      rw [List.getElem_append_right hge]
      have hlen0 : (List.ofFn fun r : Fin b => (x 0).val.testBit r.val).length = b :=
        List.length_ofFn
      have hidx' : idx - b < n * b := by rw [Nat.succ_mul] at hidx; omega
      have heq := ih (fun i => x i.succ) (idx - b) hidx'
      have hq : idx / b = (idx - b) / b + 1 := by
        have := Nat.div_eq_sub_div (by omega) (by omega : b ≤ idx)
        omega
      have hr : idx % b = (idx - b) % b := Nat.mod_eq_sub_mod (by omega : b ≤ idx)
      simp only [hlen0, heq, hq, hr]
      rfl

/-- Decode the first `b` little-endian bits of `l` into a natural number. -/
private def decodeBits : List Bool → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | bit :: rest, b + 1 => (if bit then 1 else 0) + 2 * decodeBits rest b

private theorem decodeBits_ofFn_testBit (a b : ℕ) (ha : a < 2 ^ b) :
    decodeBits (List.ofFn fun r : Fin b => a.testBit r.val) b = a := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    simp only [decodeBits]
    omega
  | succ b ih =>
    rw [List.ofFn_succ, decodeBits]
    have hshift :
        (List.ofFn fun r : Fin b => a.testBit r.succ.val) =
          List.ofFn fun r : Fin b => (a / 2).testBit r.val := by
      congr 1
      funext r
      exact Nat.testBit_succ a r.val
    rw [hshift, ih (a / 2) (by rw [pow_succ'] at ha; omega)]
    rw [Fin.val_zero, Nat.testBit_zero]
    have hmod := Nat.div_add_mod a 2
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · simp only [h1, decide_true, ↓reduceIte]
      omega

private theorem decodeBits_append (l₁ l₂ : List Bool) (b : ℕ) (hl₁ : l₁.length = b) :
    decodeBits (l₁ ++ l₂) b = decodeBits l₁ b := by
  induction b generalizing l₁ with
  | zero => simp only [decodeBits]
  | succ b ih =>
    cases l₁ with
    | nil => simp only [List.length_nil] at hl₁; omega
    | cons bit rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₁
      simp only [List.cons_append, decodeBits, ih rest hl₁]

/-- Block-offset sorting input `x(π, c) i = (π i) * 4 + c (π i) ∈ Fin R` for `4 * n ≤ R`. -/
private def blockOffsetInput {n R : ℕ} (hnR : 4 * n ≤ R)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) (i : Fin n) : Fin R :=
  ⟨(e.1 i).val * 4 + (e.2 (e.1 i)).val, by
    have h1 := (e.1 i).isLt
    have h2 := (e.2 (e.1 i)).isLt
    omega⟩

/-- The exact sorted output of `blockOffsetInput hnR (π, c)` is `j ↦ j * 4 + c j`. -/
private theorem sortedList_blockOffsetInput {n R : ℕ} (hnR : 4 * n ≤ R)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) :
    sortedList (blockOffsetInput hnR e) =
      List.ofFn fun j : Fin n =>
        (⟨j.val * 4 + (e.2 j).val, by
          have h1 := j.isLt; have h2 := (e.2 j).isLt; omega⟩ : Fin R) := by
  set target : List (Fin R) := List.ofFn fun j : Fin n =>
    (⟨j.val * 4 + (e.2 j).val, by have h1 := j.isLt; have h2 := (e.2 j).isLt; omega⟩ : Fin R)
  have hperm : (List.ofFn (blockOffsetInput hnR e)).Perm target := by
    rw [List.perm_iff_count]
    intro a
    have hcount_ofFn {m : ℕ} (f : Fin m → Fin R) :
        (List.ofFn f).count a = #{i : Fin m | f i = a} := by
      rw [List.count_eq_length_filter, Finset.card_filter]
      induction m with
      | zero => simp only [List.ofFn_zero, List.filter_nil, List.length_nil,
          Finset.univ_eq_empty, Finset.sum_empty]
      | succ m ih =>
        rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
        by_cases h0 : f 0 = a
        · simp only [h0, beq_self_eq_true, List.length_cons, ↓reduceIte, ih (fun i => f i.succ)]
          omega
        · have hbeq : (f 0 == a) = false := beq_eq_false_iff_ne.mpr h0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, h0, zero_add, ih (fun i => f i.succ)]
    rw [hcount_ofFn, hcount_ofFn]
    refine Finset.card_bij (fun i _ => e.1 i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi
    · intro i _ j _ hij
      exact e.1.injective hij
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨e.1.symm j, ?_, e.1.apply_symm_apply j⟩
      simp only [mem_filter, mem_univ, true_and]
      simpa only [blockOffsetInput, Equiv.apply_symm_apply] using hj
  have hsorted_target : target.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [target, List.getElem_ofFn, Fin.le_iff_val_le_val]
    have h1 := (e.2 ⟨i, by rw [List.length_ofFn] at hi; exact hi⟩).isLt
    have h2 := (e.2 ⟨j, by rw [List.length_ofFn] at hj; exact hj⟩).isLt
    omega
  have hmerge_perm : (sortedList (blockOffsetInput hnR e)).Perm target :=
    (List.mergeSort_perm _ _).trans hperm
  have hmerge_sorted : (sortedList (blockOffsetInput hnR e)).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Fin R => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a b)
      (List.ofFn (blockOffsetInput hnR e))
    exact h.imp fun h => of_decide_eq_true h
  exact hmerge_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    hmerge_sorted hsorted_target

/-! ### Part 3: Borodin–Cook `k`-output decision-tree counting lemma -/

/-- Extension of a fixed assignment `base` outside `U` by a bijection `π : U ≃ V` and offset table
`c : V → Fin 4` on `U`. -/
private def extendBlock {n R : ℕ} (hnR : 4 * n ≤ R) (base : Fin n → Fin R)
    (U V : Finset (Fin n)) (e : (U ≃ V) × (V → Fin 4)) (i : Fin n) : Fin R :=
  if hi : i ∈ U then
    ⟨(e.1 ⟨i, hi⟩).val.val * 4 + (e.2 (e.1 ⟨i, hi⟩)).val, by
      have h1 := (e.1 ⟨i, hi⟩).val.isLt
      have h2 := (e.2 (e.1 ⟨i, hi⟩)).isLt
      omega⟩
  else base i

/-- Division-free Bernoulli lower bound: `a ^ k + k * δ * a ^ (k - 1) ≤ (a + δ) ^ k`. -/
private theorem pow_add_mul_le_add_pow {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    ∀ k : ℕ, 1 ≤ k → a ^ k + (k : ℝ) * δ * a ^ (k - 1) ≤ (a + δ) ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, le_rfl]
  | k + 2, _ => by
    have ih := pow_add_mul_le_add_pow ha hδ (k + 1) (by omega)
    have hstep : (a + δ) ^ (k + 2) = (a + δ) * (a + δ) ^ (k + 1) := pow_succ' _ _
    rw [hstep]
    have hmul : (a + δ) * (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * δ * a ^ k) ≤
        (a + δ) * (a + δ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * δ ^ 2 * a ^ k := by positivity
    have hexp :
        (a + δ) * (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * δ * a ^ k) =
          a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * δ * a ^ (k + 1) +
            ((k + 1 : ℕ) : ℝ) * δ ^ 2 * a ^ k := by
      push_cast
      rw [pow_succ a (k + 1), pow_succ a k]
      ring
    change a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * δ * a ^ (k + 1) ≤ (a + δ) * (a + δ) ^ (k + 1)
    linarith

/-- Equivalence splitting `U ≃ V` along the image `b = π i` of a chosen element `i ∈ U`. -/
private def equivSplitAt {α : Type*} [DecidableEq α] {U V : Finset α} {i : α} (hi : i ∈ U)
    (b : V) :
    {π : U ≃ V // π ⟨i, hi⟩ = b} ≃ ((U.erase i : Finset α) ≃ (V.erase b.val : Finset α)) where
  toFun p :=
    { toFun := fun u =>
        ⟨(p.val ⟨u.val, mem_of_mem_erase u.property⟩).val,
          mem_erase.2 ⟨fun heq => (mem_erase.1 u.property).1 <| by
            have := p.val.injective (Subtype.ext (heq.trans (congrArg Subtype.val p.property).symm))
            exact congrArg Subtype.val this,
          (p.val ⟨u.val, mem_of_mem_erase u.property⟩).property⟩⟩
      invFun := fun v =>
        ⟨(p.val.symm ⟨v.val, mem_of_mem_erase v.property⟩).val,
          mem_erase.2 ⟨fun heq => (mem_erase.1 v.property).1 <| by
            have h1 : p.val.symm ⟨v.val, mem_of_mem_erase v.property⟩ = ⟨i, hi⟩ := Subtype.ext heq
            have h2 := congrArg p.val h1
            rw [Equiv.apply_symm_apply, p.property] at h2
            exact congrArg Subtype.val h2,
          (p.val.symm ⟨v.val, mem_of_mem_erase v.property⟩).property⟩⟩
      left_inv := fun u => by ext; simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun v => by ext; simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  invFun σ :=
    ⟨{ toFun := fun u =>
        if hu : u.val = i then b
        else ⟨(σ ⟨u.val, mem_erase.2 ⟨hu, u.property⟩⟩).val, mem_of_mem_erase (σ _).property⟩
       invFun := fun v =>
        if hv : v.val = b.val then ⟨i, hi⟩
        else ⟨(σ.symm ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩).val,
            mem_of_mem_erase (σ.symm _).property⟩
       left_inv := fun u => by
        by_cases hu : u.val = i
        · simp only [hu, ↓reduceDIte]; exact Subtype.ext hu.symm
        · have hne : (σ ⟨u.val, mem_erase.2 ⟨hu, u.property⟩⟩).val ≠ b.val :=
            (mem_erase.1 (σ ⟨u.val, mem_erase.2 ⟨hu, u.property⟩⟩).property).1
          simp only [hu, hne, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
       right_inv := fun v => by
        by_cases hv : v.val = b.val
        · simp only [hv, ↓reduceDIte]; exact Subtype.ext hv.symm
        · have hne : (σ.symm ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩).val ≠ i :=
            (mem_erase.1 (σ.symm ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩).property).1
          simp only [hv, hne, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] },
     by change (if _ : i = i then b else _) = b; exact dite_eq_left rfl⟩
  left_inv p := Subtype.ext (Equiv.ext fun u => by
    change (if hu : u.val = i then b else _) = p.val u
    by_cases hu : u.val = i
    · rw [dite_eq_left hu]
      exact ((congrArg p.val (Subtype.ext hu)).trans p.property).symm
    · rw [dite_eq_right hu]
      rfl)
  right_inv σ := Equiv.ext fun u => by
    change (⟨(if hu : u.val = i then b else _).val, _⟩ : V.erase b.val) = σ u
    have hu : u.val ≠ i := (mem_erase.1 u.property).1
    apply Subtype.ext
    dsimp only
    rw [dite_eq_right hu]

/-- Number of bijections between finite types of equal cardinality. -/
private theorem card_equiv_eq_factorial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card β).factorial := by
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq h) (Equiv.refl β)),
    Fintype.card_perm]

/-- Equivalence splitting `V → Fin 4` along the value `val = c b` at `b : V`. -/
private def funSplitAt {α : Type*} [DecidableEq α] {V : Finset α} (b : V) (val : Fin 4) :
    {c : V → Fin 4 // c b = val} ≃ (↥(V.erase b.val) → Fin 4) where
  toFun p v := p.val ⟨v.val, mem_of_mem_erase v.property⟩
  invFun c' :=
    ⟨fun v => if hv : v.val = b.val then val else c' ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩,
     by dsimp only; exact dite_eq_left rfl⟩
  left_inv p := Subtype.ext (funext fun v => by
    dsimp only
    by_cases hv : v.val = b.val
    · rw [dite_eq_left hv]
      exact ((congrArg p.val (Subtype.ext hv)).trans p.property).symm
    · rw [dite_eq_right hv])
  right_inv c' := funext fun v => by
    dsimp only
    rw [dite_eq_right (mem_erase.1 v.property).1]

/-- Constant-answer counting on `(U ≃ V) × (V → Fin 4)`: fixing `c` on `J ⊆ V` cuts the space by
exactly `1 / 4 ^ #J`. -/
private theorem card_filter_eq_const_on_subset {n : ℕ} (U V J : Finset (Fin n)) (hUV : #U = #V)
    (hJV : J ⊆ V) (ans : Fin n → Fin 4) :
    (#{e : (U ≃ V) × (V → Fin 4) | ∀ b : V, b.val ∈ J → e.2 b = ans b.val} : ℝ) /
      (Fintype.card ((U ≃ V) × (V → Fin 4)) : ℝ) = (1 / 4 : ℝ) ^ #J := by
  have hcard_c :
      #{c : V → Fin 4 | ∀ b : V, b.val ∈ J → c b = ans b.val} = 4 ^ (#V - #J) := by
    let eFun : {c : V → Fin 4 // ∀ b : V, b.val ∈ J → c b = ans b.val} ≃
        ((V \ J : Finset (Fin n)) → Fin 4) :=
      { toFun := fun p v => p.val ⟨v.val, (mem_sdiff.1 v.property).1⟩
        invFun := fun g =>
          ⟨fun v => if hv : v.val ∈ J then ans v.val else g ⟨v.val, mem_sdiff.2 ⟨v.property, hv⟩⟩,
           fun b hb => by dsimp only; exact dite_eq_left hb⟩
        left_inv := fun p => Subtype.ext (funext fun v => by
          dsimp only
          by_cases hv : v.val ∈ J
          · rw [dite_eq_left hv]; exact (p.property v hv).symm
          · rw [dite_eq_right hv])
        right_inv := fun g => funext fun v => by
          dsimp only
          rw [dite_eq_right (mem_sdiff.1 v.property).2] }
    rw [← Fintype.card_subtype, Fintype.card_congr eFun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, card_sdiff_of_subset hJV]
  have hprod :
      #{e : (U ≃ V) × (V → Fin 4) | ∀ b : V, b.val ∈ J → e.2 b = ans b.val} =
        Fintype.card (U ≃ V) * #{c : V → Fin 4 | ∀ b : V, b.val ∈ J → c b = ans b.val} := by
    have heq :
        (univ.filter fun e : (U ≃ V) × (V → Fin 4) => ∀ b : V, b.val ∈ J → e.2 b = ans b.val) =
          (univ : Finset (U ≃ V)) ×ˢ
            (univ.filter fun c : V → Fin 4 => ∀ b : V, b.val ∈ J → c b = ans b.val) := by
      ext ⟨π, c⟩
      simp only [mem_filter, mem_univ, true_and, mem_product]
    rw [heq, card_product, card_univ]
  have hne : Fintype.card (U ≃ V) ≠ 0 := by
    rw [card_equiv_eq_factorial (by simp only [Fintype.card_coe, hUV]), Fintype.card_coe]
    exact Nat.factorial_ne_zero _
  have hle : #J ≤ #V := card_le_card hJV
  rw [hprod, hcard_c, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  push_cast
  have hneR : (Fintype.card (U ≃ V) : ℝ) ≠ 0 := by exact_mod_cast hne
  rw [mul_div_mul_left _ _ hneR]
  have hpow : (4 : ℝ) ^ #V = (4 : ℝ) ^ (#V - #J) * (4 : ℝ) ^ #J := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, one_div, inv_pow, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num)), one_div]

private theorem card_extSpace_eq {n : ℕ} {U V : Finset (Fin n)} (hUV : #U = #V) :
    Fintype.card ((U ≃ V) × (V → Fin 4)) = (#V).factorial * 4 ^ #V := by
  rw [Fintype.card_prod,
    card_equiv_eq_factorial (by simp only [Fintype.card_coe, hUV]),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private theorem card_extSpace_ratio {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hUV : #U = #V)
    (hi : i ∈ U) (b : V) :
    (Fintype.card ((U ≃ V) × (V → Fin 4)) : ℝ) =
      ((#V : ℝ) * 4) *
        (Fintype.card ((↥(U.erase i) ≃ ↥(V.erase b.val)) × (↥(V.erase b.val) → Fin 4)) : ℝ) := by
  have hVpos : 1 ≤ #V := card_pos.2 ⟨b.val, b.property⟩
  have hU'V' : #(U.erase i) = #(V.erase b.val) := by
    rw [card_erase_of_mem hi, card_erase_of_mem b.property, hUV]
  have hnat :
      Fintype.card ((U ≃ V) × (V → Fin 4)) =
        (#V * 4) *
          Fintype.card ((↥(U.erase i) ≃ ↥(V.erase b.val)) × (↥(V.erase b.val) → Fin 4)) := by
    rw [card_extSpace_eq hUV, card_extSpace_eq hU'V', card_erase_of_mem b.property]
    have hfac : (#V).factorial = #V * (#V - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : #V ≠ 0)).symm
    have hpow4 : 4 ^ #V = 4 * 4 ^ (#V - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hVpos]
    rw [hfac, hpow4]
    ring
  exact_mod_cast hnat

private def fiberSplitEquiv {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (b : V)
    (val : Fin 4) :
    {e : (U ≃ V) × (V → Fin 4) // e.1 ⟨i, hi⟩ = b ∧ e.2 b = val} ≃
      (↥(U.erase i) ≃ ↥(V.erase b.val)) × (↥(V.erase b.val) → Fin 4) where
  toFun p := (equivSplitAt hi b ⟨p.val.1, p.property.1⟩, funSplitAt b val ⟨p.val.2, p.property.2⟩)
  invFun e' :=
    ⟨((equivSplitAt hi b).symm e'.1 |>.val, (funSplitAt b val).symm e'.2 |>.val),
     ⟨(equivSplitAt hi b).symm e'.1 |>.property, (funSplitAt b val).symm e'.2 |>.property⟩⟩
  left_inv p := by
    ext : 1
    exact Prod.ext
      (congrArg Subtype.val ((equivSplitAt hi b).symm_apply_apply ⟨p.val.1, p.property.1⟩))
      (congrArg Subtype.val ((funSplitAt b val).symm_apply_apply ⟨p.val.2, p.property.2⟩))
  right_inv e' :=
    Prod.ext ((equivSplitAt hi b).apply_symm_apply e'.1)
      ((funSplitAt b val).apply_symm_apply e'.2)

private theorem extendBlock_fiberSplitEquiv {n R : ℕ} (hnR : 4 * n ≤ R) (base : Fin n → Fin R)
    {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (b : V) (val : Fin 4)
    (p : {e : (U ≃ V) × (V → Fin 4) // e.1 ⟨i, hi⟩ = b ∧ e.2 b = val}) :
    extendBlock hnR base U V p.val =
      extendBlock hnR
        (Function.update base i
          ⟨b.val.val * 4 + val.val, by have := b.val.isLt; have := val.isLt; omega⟩)
        (U.erase i) (V.erase b.val) (fiberSplitEquiv hi b val p) := by
  funext j
  by_cases hj : j = i
  · subst hj
    have hj' : j ∉ U.erase j := notMem_erase j U
    simp only [extendBlock, hi, hj', ↓reduceDIte, update_self, p.property.1, p.property.2]
  · by_cases hjU : j ∈ U
    · have hjU' : j ∈ U.erase i := mem_erase.2 ⟨hj, hjU⟩
      simp only [extendBlock, hjU, hjU', ↓reduceDIte]
      have h1 : ((fiberSplitEquiv hi b val p).1 ⟨j, hjU'⟩).val = (p.val.1 ⟨j, hjU⟩).val := rfl
      have h2 : (fiberSplitEquiv hi b val p).2 ((fiberSplitEquiv hi b val p).1 ⟨j, hjU'⟩) =
          p.val.2 (p.val.1 ⟨j, hjU⟩) := rfl
      simp only [h1, h2]
    · have hjU' : j ∉ U.erase i := fun h => hjU (mem_of_mem_erase h)
      simp only [extendBlock, hjU, hjU', ↓reduceDIte, update_of_ne hj]

private theorem card_filter_partition_at {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U)
    (good : (U ≃ V) × (V → Fin 4) → Prop) [DecidablePred good] :
    #{e : (U ≃ V) × (V → Fin 4) | good e} =
      ∑ p : V × Fin 4,
        #{e : (U ≃ V) × (V → Fin 4) | (e.1 ⟨i, hi⟩ = p.1 ∧ e.2 p.1 = p.2) ∧ good e} := by
  rw [← card_sigma]
  refine Finset.card_bij (fun e _ => ⟨(e.1 ⟨i, hi⟩, e.2 (e.1 ⟨i, hi⟩)), e⟩) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ⟨rfl, rfl⟩, he⟩⟩
  · intro _ _ _ _ h
    exact congrArg Sigma.snd h
  · rintro ⟨⟨b, val⟩, e⟩ hp
    obtain ⟨_, he⟩ := mem_sigma.1 hp
    obtain ⟨_, ⟨hb, hval⟩, hgood⟩ := mem_filter.1 he
    refine ⟨e, mem_filter.2 ⟨mem_univ _, hgood⟩, ?_⟩
    have hval' : e.2 (e.1 ⟨i, hi⟩) = val := by rw [hb, hval]
    exact Sigma.ext (Prod.ext hb hval') HEq.rfl

private theorem sum_fiber_bound_eq {n : ℕ} {V J : Finset (Fin n)} (hJV : J ⊆ V) (hVpos : 1 ≤ #V)
    (a : ℝ) :
    ∑ p : V × Fin 4,
        (1 / ((#V : ℝ) * 4)) * a ^ (if p.1.val ∈ J then #J - 1 else #J) =
      ((#J : ℝ) / (#V : ℝ)) * a ^ (#J - 1) + ((#V - #J : ℕ) : ℝ) / (#V : ℝ) * a ^ #J := by
  calc ∑ p : V × Fin 4, (1 / ((#V : ℝ) * 4)) * a ^ (if p.1.val ∈ J then #J - 1 else #J)
      = ∑ b : V, ∑ _val : Fin 4,
          (1 / ((#V : ℝ) * 4)) * a ^ (if b.val ∈ J then #J - 1 else #J) :=
        Fintype.sum_prod_type _
    _ = ∑ b : V, (1 / (#V : ℝ)) * a ^ (if b.val ∈ J then #J - 1 else #J) := by
        refine sum_congr rfl fun b _ => ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hVne : (#V : ℝ) ≠ 0 := by exact_mod_cast (by omega : #V ≠ 0)
        push_cast
        field_simp
    _ = ((#J : ℝ) / (#V : ℝ)) * a ^ (#J - 1) + ((#V - #J : ℕ) : ℝ) / (#V : ℝ) * a ^ #J := by
        rw [← sum_filter_add_sum_filter_not (univ : Finset V) (fun b : V => b.val ∈ J)]
        have hc1 : #{b : V | b.val ∈ J} = #J :=
          Finset.card_bij (fun b _ => b.val) (fun b hb => (mem_filter.1 hb).2)
            (fun _ _ _ _ h => Subtype.ext h) fun x hx =>
              ⟨⟨x, hJV hx⟩, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
        have hc2 : #{b : V | b.val ∉ J} = #V - #J := by
          have := card_filter_add_card_filter_not (s := (univ : Finset V))
            (fun b : V => b.val ∈ J)
          rw [hc1, card_univ, Fintype.card_coe] at this
          omega
        have hs1 :
            ∑ b ∈ univ.filter (fun b : V => b.val ∈ J),
              (1 / (#V : ℝ)) * a ^ (if b.val ∈ J then #J - 1 else #J) =
            ((#J : ℝ) / (#V : ℝ)) * a ^ (#J - 1) := by
          trans ∑ _b ∈ univ.filter (fun b : V => b.val ∈ J), (1 / (#V : ℝ)) * a ^ (#J - 1)
          · exact sum_congr rfl fun b hb => by simp only [(mem_filter.1 hb).2, ↓reduceIte]
          · rw [sum_const, hc1, nsmul_eq_mul]
            ring
        have hs2 :
            ∑ b ∈ univ.filter (fun b : V => b.val ∉ J),
              (1 / (#V : ℝ)) * a ^ (if b.val ∈ J then #J - 1 else #J) =
            ((#V - #J : ℕ) : ℝ) / (#V : ℝ) * a ^ #J := by
          trans ∑ _b ∈ univ.filter (fun b : V => b.val ∉ J), (1 / (#V : ℝ)) * a ^ #J
          · exact sum_congr rfl fun b hb => by simp only [(mem_filter.1 hb).2, ↓reduceIte]
          · rw [sum_const, hc2, nsmul_eq_mul]
            ring
        rw [hs1, hs2]

private theorem weighted_bernoulli_step {n q k v : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hv : 1 ≤ v)
    (hn2v : n ≤ 2 * v) :
    ((k : ℝ) / (v : ℝ)) * ((1 + 8 * (q : ℝ) / n) / 4) ^ (k - 1) +
        ((v - k : ℕ) : ℝ) / (v : ℝ) * ((1 + 8 * (q : ℝ) / n) / 4) ^ k ≤
      ((1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4) ^ k := by
  have hn2V : (n : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast hn2v
  have hfrac_le : (1 : ℝ) / (v : ℝ) ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hv) (by exact_mod_cast hn)]
    linarith
  have hVsub_le : ((v - k : ℕ) : ℝ) / (v : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hv)]
    exact_mod_cast Nat.sub_le v k
  set a : ℝ := (1 + 8 * (q : ℝ) / n) / 4
  set δ : ℝ := (8 / (n : ℝ)) / 4
  have hnext_eq : (1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4 = a + δ := by
    dsimp only [a, δ]
    push_cast
    ring
  rw [hnext_eq]
  have hterm1 : ((k : ℝ) / (v : ℝ)) * a ^ (k - 1) ≤ (k : ℝ) * δ * a ^ (k - 1) := by
    have h1 : (k : ℝ) / (v : ℝ) ≤ (k : ℝ) * δ := by
      have hδ : δ = 2 / (n : ℝ) := by
        dsimp only [δ]
        ring
      rw [hδ, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hterm2 : ((v - k : ℕ) : ℝ) / (v : ℝ) * a ^ k ≤ a ^ k :=
    mul_le_of_le_one_left (by positivity) hVsub_le
  calc ((k : ℝ) / (v : ℝ)) * a ^ (k - 1) + ((v - k : ℕ) : ℝ) / (v : ℝ) * a ^ k
      ≤ (k : ℝ) * δ * a ^ (k - 1) + a ^ k := add_le_add hterm1 hterm2
    _ = a ^ k + (k : ℝ) * δ * a ^ (k - 1) := add_comm _ _
    _ ≤ (a + δ) ^ k := pow_add_mul_le_add_pow (by positivity) (by positivity) k hk

private theorem card_fiber_solved_le {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ) (v : Fin P.size)
    {i : Fin n} {em : Fin R → List Out} {next : Fin R → Fin P.size}
    (hst : P.stepOf v = .branch i em next) (prefixOut : List Out)
    (extract : List Out → Fin n → Fin 4) (base : Fin n → Fin R)
    {U V J : Finset (Fin n)} (hUV : #U = #V) (hi : i ∈ U) (b : V) (val : Fin 4) :
    let a_val : Fin R :=
      ⟨b.val.val * 4 + val.val, by have := b.val.isLt; have := val.isLt; omega⟩
    #{e : (U ≃ V) × (V → Fin 4) |
      (e.1 ⟨i, hi⟩ = b ∧ e.2 b = val) ∧
        ∀ b₀ : V, b₀.val ∈ J →
          e.2 b₀ = extract (prefixOut ++
            P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1)) b₀.val} ≤
      #{e' : (↥(U.erase i) ≃ ↥(V.erase b.val)) × (↥(V.erase b.val) → Fin 4) |
        ∀ b' : ↥(V.erase b.val), b'.val ∈ (if b.val ∈ J then J.erase b.val else J) →
          e'.2 b' = extract ((prefixOut ++ em a_val) ++
            P.emitFromState
              (extendBlock hnR (Function.update base i a_val) (U.erase i) (V.erase b.val) e')
              (next a_val, false) q) b'.val} := by
  intro a_val
  have hU'V' : #(U.erase i) = #(V.erase b.val) := by
    rw [card_erase_of_mem hi, card_erase_of_mem b.property, hUV]
  let eFiber := fiberSplitEquiv hi b val
  refine Finset.card_le_card_of_injOn
    (fun e => if h : e.1 ⟨i, hi⟩ = b ∧ e.2 b = val then eFiber ⟨e, h⟩
      else (Equiv.ofBijective _
        (Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hU'V'] :
          Fintype.card ↥(U.erase i) = Fintype.card ↥(V.erase b.val))).bijective, fun _ => 0)) ?_ ?_
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    rcases he with ⟨hfix, hgood⟩
    simp only [hfix]
    intro b' hb'
    have hb'J : b'.val ∈ J := by
      split_ifs at hb'
      · exact mem_of_mem_erase hb'
      · exact hb'
    have hgood_b' := hgood ⟨b'.val, mem_of_mem_erase b'.property⟩ hb'J
    have hxi : extendBlock hnR base U V e i = a_val := by
      simp only [extendBlock, hi, ↓reduceDIte, hfix.1, hfix.2, a_val]
    have hemit_step :
        P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1) =
          em a_val ++
            P.emitFromState
              (extendBlock hnR (Function.update base i a_val) (U.erase i) (V.erase b.val)
                (eFiber ⟨e, hfix⟩))
              (next a_val, false) q := by
      rw [P.emitFromState_branch _ q hst, hxi,
        extendBlock_fiberSplitEquiv hnR base hi b val ⟨e, hfix⟩]
    rw [hemit_step, ← List.append_assoc] at hgood_b'
    exact hgood_b'
  · intro e₁ he₁ e₂ he₂ heq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he₁ he₂
    simp only [he₁.1, he₂.1] at heq
    exact congrArg Subtype.val (eFiber.injective heq)

/-- **Borodin–Cook `k`-output decision-tree counting lemma**: for any `q`-step execution of a
`MultiOutputBranchingProgram` starting at state `st`, any prefix `prefixOut`, any fixed target
subset `J ⊆ V`, and any extractor `extract : List Out → Fin n → Fin 4`, whenever
`n ≤ 2 * (#U - q)`, at most a `((1 + 8 * q / n) / 4) ^ #J` fraction of all `(U ≃ V) × (V → Fin 4)`
extensions match `extract` on all `b ∈ J`. -/
private theorem card_solved_le_of_emitFromState {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ) :
    ∀ (st : Fin P.size × Bool) (prefixOut : List Out) (extract : List Out → Fin n → Fin 4)
      (base : Fin n → Fin R) (U V : Finset (Fin n)), #U = #V →
      ∀ (J : Finset (Fin n)), J ⊆ V → n ≤ 2 * (#U - q) →
      (#{e : (U ≃ V) × (V → Fin 4) |
        ∀ b : V, b.val ∈ J →
          e.2 b = extract (prefixOut ++ P.emitFromState (extendBlock hnR base U V e) st q) b.val} :
        ℝ) /
        (Fintype.card ((U ≃ V) × (V → Fin 4)) : ℝ) ≤
      ((1 + 8 * (q : ℝ) / n) / 4) ^ #J := by
  induction q with
  | zero =>
    intro st prefixOut extract base U V hUV J hJV _
    have hconst :
        (#{e : (U ≃ V) × (V → Fin 4) |
          ∀ b : V, b.val ∈ J →
            e.2 b = extract (prefixOut ++ P.emitFromState (extendBlock hnR base U V e) st 0) b.val}
                :
          ℝ) / (Fintype.card ((U ≃ V) × (V → Fin 4)) : ℝ) = (1 / 4 : ℝ) ^ #J := by
      simpa only [MultiOutputBranchingProgram.emitFromState, List.append_nil] using
        card_filter_eq_const_on_subset U V J hUV hJV (extract prefixOut)
    rw [hconst]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, le_rfl]
  | succ q ih =>
    intro ⟨v, done⟩ prefixOut extract base U V hUV J hJV hsize
    have hmono_base : (1 + 8 * (q : ℝ) / n) / 4 ≤ (1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      gcongr
      exact Nat.le_succ q
    have hbase_nonneg : 0 ≤ (1 + 8 * (q : ℝ) / n) / 4 := by positivity
    by_cases hJ0 : #J = 0
    · rw [hJ0, pow_zero]
      have htot_pos : (0 : ℝ) < Fintype.card ((U ≃ V) × (V → Fin 4)) := by
        rw [card_extSpace_eq hUV]
        exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (by positivity)
      rw [div_le_one htot_pos]
      exact_mod_cast (card_filter_le _ _).trans_eq card_univ
    have hJpos : 1 ≤ #J := Nat.pos_of_ne_zero hJ0
    have hVpos : 1 ≤ #V := hJpos.trans (card_le_card hJV)
    have hn_pos : 1 ≤ n := by
      have : n ≠ 0 := by
        rintro rfl
        have := (card_le_univ U).trans_eq (Fintype.card_fin 0)
        omega
      omega
    have hquarter_le : (1 / 4 : ℝ) ^ #J ≤ ((1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4) ^ #J :=
      pow_le_pow_left₀ (by positivity) (by
        have : 0 ≤ 8 * ((q + 1 : ℕ) : ℝ) / n := by positivity
        linarith) #J
    cases done with
    | true =>
      have hconst :
          (#{e : (U ≃ V) × (V → Fin 4) |
            ∀ b : V, b.val ∈ J →
              e.2 b = extract (prefixOut ++
                P.emitFromState (extendBlock hnR base U V e) (v, true) (q + 1)) b.val} : ℝ) /
            (Fintype.card ((U ≃ V) × (V → Fin 4)) : ℝ) = (1 / 4 : ℝ) ^ #J := by
        simpa only [MultiOutputBranchingProgram.emitFromState_true, List.append_nil] using
          card_filter_eq_const_on_subset U V J hUV hJV (extract prefixOut)
      exact hconst.trans_le hquarter_le
    | false =>
      cases hst : P.stepOf v with
      | sink out =>
        have hconst :
            (#{e : (U ≃ V) × (V → Fin 4) |
              ∀ b : V, b.val ∈ J →
                e.2 b = extract (prefixOut ++
                  P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1)) b.val} : ℝ) /
              (Fintype.card ((U ≃ V) × (V → Fin 4)) : ℝ) = (1 / 4 : ℝ) ^ #J := by
          have hemit (e : (U ≃ V) × (V → Fin 4)) :
              P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1) = out := by
            simp only [MultiOutputBranchingProgram.emitFromState, hst]
          simp_rw [hemit]
          exact card_filter_eq_const_on_subset U V J hUV hJV (extract (prefixOut ++ out))
        exact hconst.trans_le hquarter_le
      | branch i em next =>
        by_cases hi : i ∈ U
        · set Ntot : ℕ := Fintype.card ((U ≃ V) × (V → Fin 4))
          let good : (U ≃ V) × (V → Fin 4) → Prop := fun e =>
            ∀ b : V, b.val ∈ J →
              e.2 b = extract (prefixOut ++
                P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1)) b.val
          have hfiber (p : V × Fin 4) :
              (#{e : (U ≃ V) × (V → Fin 4) |
                (e.1 ⟨i, hi⟩ = p.1 ∧ e.2 p.1 = p.2) ∧ good e} : ℝ) / (Ntot : ℝ) ≤
                (1 / ((#V : ℝ) * 4)) *
                  ((1 + 8 * (q : ℝ) / n) / 4) ^ (if p.1.val ∈ J then #J - 1 else #J) := by
            rcases p with ⟨b, val⟩
            set U' : Finset (Fin n) := U.erase i
            set V' : Finset (Fin n) := V.erase b.val
            have hU'V' : #U' = #V' := by
              rw [card_erase_of_mem hi, card_erase_of_mem b.property, hUV]
            have hsub_size : n ≤ 2 * (#U' - q) := by
              rw [card_erase_of_mem hi]
              omega
            let a_val : Fin R := ⟨b.val.val * 4 + val.val, by
              have h1 := b.val.isLt
              have h2 := val.isLt
              omega⟩
            let base' : Fin n → Fin R := Function.update base i a_val
            let J' : Finset (Fin n) := if b.val ∈ J then J.erase b.val else J
            have hJ'V' : J' ⊆ V' := by
              dsimp only [J', V']
              split_ifs with hbJ
              · exact erase_subset_erase b.val hJV
              · exact subset_erase.2 ⟨hJV, hbJ⟩
            have hJ'card : #J' = if b.val ∈ J then #J - 1 else #J := by
              dsimp only [J']
              split_ifs with hbJ
              · exact card_erase_of_mem hbJ
              · rfl
            have hcard_le := card_fiber_solved_le hnR P q v hst prefixOut extract base (J := J)
              hUV hi b val
            set Nsub : ℕ := Fintype.card ((U' ≃ V') × (V' → Fin 4))
            have hNratio : (Ntot : ℝ) = ((#V : ℝ) * 4) * (Nsub : ℝ) :=
              card_extSpace_ratio hUV hi b
            have hih := ih (next a_val, false) (prefixOut ++ em a_val) extract base' U' V' hU'V'
              J' hJ'V' hsub_size
            rw [hJ'card] at hih
            have hcardR :
                (#{e : (U ≃ V) × (V → Fin 4) | (e.1 ⟨i, hi⟩ = b ∧ e.2 b = val) ∧ good e} : ℝ) ≤
                  (#{e' : (U' ≃ V') × (V' → Fin 4) |
                    ∀ b' : V', b'.val ∈ J' →
                      e'.2 b' = extract ((prefixOut ++ em a_val) ++
                        P.emitFromState (extendBlock hnR base' U' V' e')
                          (next a_val, false) q) b'.val} : ℝ) := by exact_mod_cast hcard_le
            calc (#{e : (U ≃ V) × (V → Fin 4) | (e.1 ⟨i, hi⟩ = b ∧ e.2 b = val) ∧ good e} : ℝ) /
                  (Ntot : ℝ)
                ≤ (1 / ((#V : ℝ) * 4)) *
                    ((#{e' : (U' ≃ V') × (V' → Fin 4) |
                      ∀ b' : V', b'.val ∈ J' →
                        e'.2 b' = extract ((prefixOut ++ em a_val) ++
                          P.emitFromState (extendBlock hnR base' U' V' e')
                            (next a_val, false) q) b'.val} : ℝ) / (Nsub : ℝ)) := by
                  rw [hNratio, one_div_mul_eq_div, div_div, mul_comm (Nsub : ℝ)]
                  exact div_le_div_of_nonneg_right hcardR (by positivity)
              _ ≤ (1 / ((#V : ℝ) * 4)) *
                    ((1 + 8 * (q : ℝ) / n) / 4) ^ (if b.val ∈ J then #J - 1 else #J) :=
                  mul_le_mul_of_nonneg_left hih (by positivity)
          have hpartR :
              (#{e : (U ≃ V) × (V → Fin 4) | good e} : ℝ) / (Ntot : ℝ) =
                ∑ p : V × Fin 4,
                  (#{e : (U ≃ V) × (V → Fin 4) |
                    (e.1 ⟨i, hi⟩ = p.1 ∧ e.2 p.1 = p.2) ∧ good e} : ℝ) / (Ntot : ℝ) := by
            rw [← sum_div]
            congr 1
            exact_mod_cast card_filter_partition_at hi good
          calc (#{e : (U ≃ V) × (V → Fin 4) | good e} : ℝ) / (Ntot : ℝ)
              = ∑ p : V × Fin 4,
                  (#{e : (U ≃ V) × (V → Fin 4) |
                    (e.1 ⟨i, hi⟩ = p.1 ∧ e.2 p.1 = p.2) ∧ good e} : ℝ) / (Ntot : ℝ) := hpartR
            _ ≤ ∑ p : V × Fin 4, (1 / ((#V : ℝ) * 4)) *
                  ((1 + 8 * (q : ℝ) / n) / 4) ^ (if p.1.val ∈ J then #J - 1 else #J) :=
                sum_le_sum fun p _ => hfiber p
            _ = ((#J : ℝ) / (#V : ℝ)) * ((1 + 8 * (q : ℝ) / n) / 4) ^ (#J - 1) +
                  ((#V - #J : ℕ) : ℝ) / (#V : ℝ) * ((1 + 8 * (q : ℝ) / n) / 4) ^ #J :=
                sum_fiber_bound_eq hJV hVpos _
            _ ≤ ((1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4) ^ #J :=
                weighted_bernoulli_step hn_pos hJpos hVpos (by rw [← hUV]; omega)
        · have hemit (e : (U ≃ V) × (V → Fin 4)) :
              P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1) =
                em (base i) ++
                  P.emitFromState (extendBlock hnR base U V e) (next (base i), false) q := by
            have hxi : extendBlock hnR base U V e i = base i := by
              simp only [extendBlock, hi, ↓reduceDIte]
            rw [P.emitFromState_branch _ q hst, hxi]
          simp_rw [hemit, ← List.append_assoc]
          exact (ih (next (base i), false) (prefixOut ++ em (base i)) extract base U V hUV J hJV
            (by omega)).trans (pow_le_pow_left₀ hbase_nonneg hmono_base #J)

/-- Specialized to the full input space `Equiv.Perm (Fin n) × (Fin n → Fin 4)` at `q = n / 8`:
at most a `(1 / 2) ^ #J` fraction of inputs match `extract` on `J`. -/
private theorem card_blockOffset_solved_le {n R : ℕ} {Out : Type*} (hn8 : 8 ≤ n) (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (st : Fin P.size × Bool)
    (extract : List Out → Fin n → Fin 4) (J : Finset (Fin n)) :
    (#{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
      ∀ j ∈ J, e.2 j = extract (P.emitFromState (blockOffsetInput hnR e) st (n / 8)) j} : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Fin 4)) : ℝ) ≤ (1 / 2 : ℝ) ^ #J := by
  let U : Finset (Fin n) := univ
  let eFull : (Equiv.Perm (Fin n) × (Fin n → Fin 4)) ≃ ((U ≃ U) × (U → Fin 4)) :=
    { toFun := fun ⟨π, c⟩ =>
        ({ toFun := fun u => ⟨π u.val, mem_univ _⟩
           invFun := fun v => ⟨π.symm v.val, mem_univ _⟩
           left_inv := fun u => Subtype.ext (π.symm_apply_apply u.val)
           right_inv := fun v => Subtype.ext (π.apply_symm_apply v.val) }, fun v => c v.val)
      invFun := fun ⟨σ, c'⟩ =>
        ({ toFun := fun i => (σ ⟨i, mem_univ _⟩).val
           invFun := fun j => (σ.symm ⟨j, mem_univ _⟩).val
           left_inv := fun i => congrArg Subtype.val (σ.symm_apply_apply ⟨i, mem_univ _⟩)
           right_inv := fun j => congrArg Subtype.val (σ.apply_symm_apply ⟨j, mem_univ _⟩) },
         fun j => c' ⟨j, mem_univ _⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hbase_eq (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) :
      blockOffsetInput hnR e =
        extendBlock hnR (fun _ => ⟨0, by omega⟩) U U (eFull e) := by
    funext i
    simp only [blockOffsetInput, extendBlock, U, mem_univ, ↓reduceDIte, eFull, Equiv.coe_fn_mk]
  have hcard_eq :
      #{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
        ∀ j ∈ J, e.2 j = extract (P.emitFromState (blockOffsetInput hnR e) st (n / 8)) j} =
      #{e' : (U ≃ U) × (U → Fin 4) |
        ∀ b : U, b.val ∈ J →
          e'.2 b = extract ([] ++ P.emitFromState
            (extendBlock hnR (fun _ => ⟨0, by omega⟩) U U e') st (n / 8)) b.val} := by
    refine Finset.card_bij (fun e _ => eFull e) ?_ (fun _ _ _ _ h => eFull.injective h) ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and, List.nil_append] at he ⊢
      intro b hb
      rw [← hbase_eq e]
      exact he b.val hb
    · intro e' he'
      simp only [mem_filter, mem_univ, true_and, List.nil_append] at he'
      refine ⟨eFull.symm e', ?_, eFull.apply_symm_apply e'⟩
      simp only [mem_filter, mem_univ, true_and]
      intro j hj
      rw [hbase_eq, eFull.apply_symm_apply]
      exact he' ⟨j, mem_univ j⟩ hj
  rw [hcard_eq, Fintype.card_congr eFull]
  have hmain := card_solved_le_of_emitFromState hnR P (n / 8) st [] extract
    (fun _ => ⟨0, by omega⟩) U U rfl J (subset_univ J)
    (by simp only [U, card_univ, Fintype.card_fin]; omega)
  refine hmain.trans (pow_le_pow_left₀ (by positivity) ?_ #J)
  have h8 : (8 * (n / 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 8
  have hdiv : 8 * ((n / 8 : ℕ) : ℝ) / n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]
    exact h8
  linarith

/-! ### Part 4: Unconditional `R`-way and bit-stream sorting time–space lower bounds -/

/-- List of input coordinates queried along the run from node `v` on input `x`. -/
private def queryList {ι α Out : Type*} (x : ι → α) :
    {m : ℕ} → MultiOutputBranchingProgram.Nodes ι α Out m → Fin m → List ι
  | _, .empty, v => v.elim0
  | _, .node P' step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => []
        | .branch i _ next => i :: queryList x P' (next (x i)))
      (queryList x P') v

/-- Every input coordinate must be queried on every `blockOffsetInput` when `P` uniquely determines
all `n` offsets `c 0, …, c (n - 1)`. -/
private theorem le_evalTime_of_determines_offsets {n R : ℕ} {Out : Type*}
    (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) :
    n ≤ P.evalTime (blockOffsetInput hnR e) := by
  have hqLen : ∀ {m : ℕ} (nodes : MultiOutputBranchingProgram.Nodes (Fin n) (Fin R) Out m)
      (v : Fin m) (x : Fin n → Fin R), (queryList x nodes v).length = nodes.evalTime x v := by
    intro m nodes
    induction nodes with
    | empty => intro v; exact v.elim0
    | node P' step ih =>
      intro v x
      induction v using Fin.lastCases with
      | last =>
        cases step with
        | sink _ =>
          simp only [queryList, Fin.lastCases_last, List.length_nil,
            MultiOutputBranchingProgram.Nodes.evalTime_node_last_sink]
        | branch i em next =>
          simp only [queryList, Fin.lastCases_last, List.length_cons,
            MultiOutputBranchingProgram.Nodes.evalTime_node_last_branch, ih]
      | cast u =>
        simp only [queryList, Fin.lastCases_castSucc,
          MultiOutputBranchingProgram.Nodes.evalTime_node_castSucc, ih]
  have hqDep : ∀ {m : ℕ} (nodes : MultiOutputBranchingProgram.Nodes (Fin n) (Fin R) Out m)
      (v : Fin m) (x y : Fin n → Fin R), (∀ i ∈ queryList x nodes v, y i = x i) →
        nodes.eval y v = nodes.eval x v := by
    intro m nodes
    induction nodes with
    | empty => intro v; exact v.elim0
    | node P' step ih =>
      intro v x y hxy
      induction v using Fin.lastCases with
      | last =>
        cases step with
        | sink _ =>
          simp only [MultiOutputBranchingProgram.Nodes.eval_node_last_sink]
        | branch i em next =>
          simp only [queryList, Fin.lastCases_last, List.mem_cons] at hxy
          have hi : y i = x i := hxy i (Or.inl rfl)
          simp only [MultiOutputBranchingProgram.Nodes.eval_node_last_branch, hi]
          exact congrArg (em (x i) ++ ·) (ih (next (x i)) x y fun j hj => hxy j (Or.inr hj))
      | cast u =>
        simp only [queryList, Fin.lastCases_castSucc] at hxy
        simp only [MultiOutputBranchingProgram.Nodes.eval_node_castSucc]
        exact ih u x y hxy
  have hcov : ∀ i : Fin n, i ∈ queryList (blockOffsetInput hnR e) P.nodes P.start := by
    intro i
    by_contra hnot
    let j := e.1 i
    let altVal : Fin 4 := if e.2 j = 0 then 1 else 0
    have halt : altVal ≠ e.2 j := by
      dsimp only [altVal]
      split_ifs with h0
      · rw [h0]; decide
      · exact Ne.symm h0
    let e' : Equiv.Perm (Fin n) × (Fin n → Fin 4) := (e.1, Function.update e.2 j altVal)
    have hagree : ∀ i' ∈ queryList (blockOffsetInput hnR e) P.nodes P.start,
        blockOffsetInput hnR e' i' = blockOffsetInput hnR e i' := by
      intro i' hi'
      have hne : i' ≠ i := fun h => hnot (h ▸ hi')
      have hjne : e.1 i' ≠ j := fun h => hne (e.1.injective h)
      simp only [blockOffsetInput, e', update_of_ne hjne]
    have heval : P.eval (blockOffsetInput hnR e') = P.eval (blockOffsetInput hnR e) :=
      hqDep P.nodes P.start (blockOffsetInput hnR e) (blockOffsetInput hnR e') hagree
    have hc := congrFun (hdet e' e heval) j
    simp only [e', update_self] at hc
    exact halt hc
  have hsub :
      (univ : Finset (Fin n)) ⊆ (queryList (blockOffsetInput hnR e) P.nodes P.start).toFinset :=
    fun i _ => List.mem_toFinset.2 (hcov i)
  have hcard : n ≤ (queryList (blockOffsetInput hnR e) P.nodes P.start).length := by
    calc n = #(univ : Finset (Fin n)) := (Fintype.card_fin n).symm
      _ ≤ #(queryList (blockOffsetInput hnR e) P.nodes P.start).toFinset := card_le_card hsub
      _ ≤ (queryList (blockOffsetInput hnR e) P.nodes P.start).length := List.toFinset_card_le _
  rwa [hqLen] at hcard

/-- Every program determining all `n` block offsets requires time `≥ n` and size `≥ n + 1`. -/
private theorem le_time_and_size_of_determines_offsets {n R T : ℕ} {Out : Type*}
    (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hT : P.RunsInTime T)
    (hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2) :
    n ≤ T ∧ n + 1 ≤ P.size := by
  have h0 := le_evalTime_of_determines_offsets hnR P hdet (1, fun _ => 0)
  exact ⟨h0.trans (hT _), Nat.succ_le_of_lt (h0.trans_lt (P.evalTime_lt_size _))⟩

/-- Ceiling-division multiple bounds: `a ≤ ⌈a / d⌉ * d ≤ a + d - 1` for `1 ≤ d`. -/
private theorem ceilDiv_mul_bounds {a d : ℕ} (hd : 1 ≤ d) :
    a ≤ ((a + d - 1) / d) * d ∧ ((a + d - 1) / d) * d ≤ a + d - 1 := by
  refine ⟨?_, Nat.div_mul_le_self (a + d - 1) d⟩
  have h1 : a + d - 1 < ((a + d - 1) / d + 1) * d := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ _ hd
  rw [Nat.succ_mul] at h1
  omega

/-- Pigeonhole on flattened phase emissions: if `l = (List.range r).map f |>.flatten` has length
`L` and `r * B < L`, then some `p < r` has `B < (f p).length` and `(f p)` is the contiguous slice
of `l` starting at `off = ((List.range p).map (fun i => (f i).length)).sum`. -/
private theorem exists_phase_length_gt {α : Type*} (f : ℕ → List α) (r B : ℕ)
    (hL : r * B < ((List.range r).map f).flatten.length) :
    ∃ p < r, B < (f p).length ∧
      let off := ((List.range p).map fun i => (f i).length).sum
      ∃ hoff_le : off + (f p).length ≤ ((List.range r).map f).flatten.length,
        ∀ (t : ℕ) (ht : t < (f p).length),
          (f p)[t]'ht = (((List.range r).map f).flatten)[off + t]'(by omega) := by
  have hsum_len (m : ℕ) :
      ((List.range m).map f).flatten.length = ((List.range m).map fun i => (f i).length).sum := by
    rw [List.length_flatten, List.map_map]; rfl
  have hex : ∃ p < r, B < (f p).length := by
    by_contra! hall
    have hle : ((List.range r).map fun i => (f i).length).sum ≤ r * B := by
      have h1 (m : ℕ) : ((List.range m).map fun i => (f i).length).sum =
          ∑ p ∈ range m, (f p).length := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih, sum_range_succ]
      rw [h1 r]
      calc ∑ p ∈ range r, (f p).length ≤ ∑ _p ∈ range r, B :=
            sum_le_sum fun p hp => hall p (mem_range.1 hp)
        _ = r * B := by rw [sum_const, card_range, smul_eq_mul]
    rw [hsum_len] at hL
    omega
  obtain ⟨p, hpr, hpB⟩ := hex
  have hsplit :
      ((List.range r).map f).flatten =
        ((List.range p).map f).flatten ++ f p ++
          (((List.range (r - p - 1)).map fun j => f (p + 1 + j)).flatten) := by
    have hr : List.range r = List.range p ++ [p] ++ (List.range (r - p - 1)).map (p + 1 + ·) := by
      refine List.ext_getElem (by
        simp only [List.length_append, List.length_range, List.length_singleton, List.length_map]
        omega) fun i hi _ => ?_
      rw [List.length_range] at hi
      by_cases h1 : i < p
      · have hlt_pp : i < (List.range p ++ [p]).length := by
          simp only [List.length_append, List.length_range, List.length_singleton]; omega
        rw [List.getElem_append_left hlt_pp,
          List.getElem_append_left (by rw [List.length_range]; exact h1),
          List.getElem_range, List.getElem_range]
      · by_cases h2 : i = p
        · subst h2
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_range, List.length_singleton]; omega),
            List.getElem_append_right (by simp only [List.length_range]; exact le_rfl)]
          simp only [List.length_range, Nat.sub_self, List.getElem_singleton, List.getElem_range]
        · rw [List.getElem_append_right (by
              simp only [List.length_append, List.length_range, List.length_singleton]; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          omega
    rw [hr, List.map_append, List.map_append, List.map_singleton, List.map_map,
      List.flatten_append, List.flatten_append, List.flatten_singleton]
    rfl
  refine ⟨p, hpr, hpB, ?_, ?_⟩
  · rw [hsplit, List.length_append, List.length_append, hsum_len p]
    omega
  · intro t ht
    have hpre : ((List.range p).map f).flatten.length =
        ((List.range p).map fun i => (f i).length).sum := hsum_len p
    simp only [hsplit]
    rw [List.getElem_append_left (by rw [List.length_append, hpre]; omega),
      List.getElem_append_right (by rw [hpre]; exact Nat.le_add_right _ _)]
    simp only [hpre, Nat.add_sub_cancel_left]

/-- Union-bound contradiction over `blockOffsetInput` executions: if fewer than `2 ^ k` indexed
`(node, target-set, extractor)` pairs cover all `n! * 4 ^ n` block-offset inputs (`#JOf p = k`),
we contradict `card_blockOffset_solved_le`. -/
private theorem not_cover_blockOffset_of_card_lt_two_pow {n R k : ℕ} {Out ι : Type*}
    (hn8 : 8 ≤ n) (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (idxSet : Finset ι) (nodeOf : ι → Fin P.size) (extOf : ι → List Out → Fin n → Fin 4)
    (JOf : ι → Finset (Fin n)) (hcard : ∀ p ∈ idxSet, #(JOf p) = k)
    (hidx_lt : #idxSet < 2 ^ k)
    (hcov : ∀ e : Equiv.Perm (Fin n) × (Fin n → Fin 4),
      ∃ p ∈ idxSet, ∀ j ∈ JOf p,
        e.2 j = extOf p (P.emitFromState (blockOffsetInput hnR e) (nodeOf p, false) (n / 8)) j) :
    False := by
  let Nall : ℕ := Fintype.card (Equiv.Perm (Fin n) × (Fin n → Fin 4))
  have hNall_pos : (0 : ℝ) < Nall := by
    simp only [Nall, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos n) (by positivity)
  have hsub :
      (univ : Finset (Equiv.Perm (Fin n) × (Fin n → Fin 4))) ⊆
        idxSet.biUnion fun p =>
          univ.filter fun e =>
            ∀ j ∈ JOf p,
              e.2 j =
                extOf p (P.emitFromState (blockOffsetInput hnR e) (nodeOf p, false) (n / 8)) j := by
    intro e _
    obtain ⟨p, hp, hmatch⟩ := hcov e
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨mem_univ e, hmatch⟩⟩
  have hsum_card :
      (Nall : ℝ) ≤
        ∑ p ∈ idxSet,
          (#{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
            ∀ j ∈ JOf p,
              e.2 j =
                extOf p (P.emitFromState (blockOffsetInput hnR e) (nodeOf p, false) (n / 8)) j} :
            ℝ) := by
    have hnat : Nall ≤ _ :=
      (card_univ (α := Equiv.Perm (Fin n) × (Fin n → Fin 4))).symm.le.trans
        ((card_le_card hsub).trans card_biUnion_le)
    exact_mod_cast hnat
  have hone_le : (1 : ℝ) ≤ (#idxSet : ℝ) * (1 / 2 : ℝ) ^ k := by
    conv_lhs => rw [← div_self hNall_pos.ne']
    calc (Nall : ℝ) / (Nall : ℝ)
        ≤ (∑ p ∈ idxSet,
            (#{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
              ∀ j ∈ JOf p,
                e.2 j =
                  extOf p (P.emitFromState (blockOffsetInput hnR e) (nodeOf p, false) (n / 8)) j} :
              ℝ)) / (Nall : ℝ) := div_le_div_of_nonneg_right hsum_card hNall_pos.le
      _ = ∑ p ∈ idxSet,
            (#{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
              ∀ j ∈ JOf p,
                e.2 j =
                  extOf p (P.emitFromState (blockOffsetInput hnR e) (nodeOf p, false) (n / 8)) j} :
              ℝ) / (Nall : ℝ) := sum_div _ _ _
      _ ≤ ∑ _p ∈ idxSet, (1 / 2 : ℝ) ^ k := by
          refine sum_le_sum fun p hp => ?_
          simpa only [hcard p hp] using
            card_blockOffset_solved_le hn8 hnR P (nodeOf p, false) (extOf p) (JOf p)
      _ = (#idxSet : ℝ) * (1 / 2 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
  have hlt_one : (#idxSet : ℝ) * (1 / 2 : ℝ) ^ k < 1 := by
    have hR : (#idxSet : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hidx_lt
    rw [one_div, inv_pow, mul_inv_lt_iff₀ (by positivity), one_mul]
    exact hR
  linarith

/-- If `P` finishes in `< r * q` steps on `x` and emits more than `r * B` output symbols, then some
`q`-step phase starts from an unfinished node `(v, false)` and emits a contiguous slice
`out = P.emitFromState x (v, false) q` of `P.eval x` of length `> B` at some offset `off`. -/
private theorem exists_heavy_phase_slice {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (q r B : ℕ)
    (ht : P.evalTime x < r * q) (hL : r * B < (P.eval x).length) :
    ∃ (v : Fin P.size) (off : ℕ),
      let out := P.emitFromState x (v, false) q
      B < out.length ∧
      ∃ hoff_le : off + out.length ≤ (P.eval x).length,
        ∀ (t : ℕ) (ht : t < out.length),
          out[t]'ht = (P.eval x)[off + t]'(by omega) := by
  let f : ℕ → List Out := fun p =>
    P.emitFromState x (P.iterState x (p * q) (P.start, false)) q
  have hflat : ((List.range r).map f).flatten = P.eval x := by
    rw [← P.emitFromState_mul_eq_flatMap x q r (P.start, false)]
    exact P.emitFromState_eq_eval_of_evalTime_lt x (r * q) P.start ht
  obtain ⟨p, _, hp_gt, hoff_le, hget⟩ :=
    exists_phase_length_gt f r B (by rw [hflat]; exact hL)
  rcases hst : P.iterState x (p * q) (P.start, false) with ⟨v, flg⟩
  cases flg with
  | true =>
    have hemp : f p = [] := by
      dsimp only [f]
      rw [hst]
      exact MultiOutputBranchingProgram.emitFromState_true P x v q
    rw [hemp, List.length_nil] at hp_gt
    exact absurd hp_gt (Nat.not_lt_zero _)
  | false =>
    have hfp : f p = P.emitFromState x (v, false) q := by
      dsimp only [f]
      rw [hst]
    refine ⟨v, ((List.range p).map fun i => (f i).length).sum,
      hfp ▸ hp_gt, by rw [← hfp, ← hflat]; exact hoff_le, fun t ht => ?_⟩
    have hgt := hget t (hfp ▸ ht)
    simp only [← hfp, hgt, hflat]

/-- Contiguous length-`k` index window `[j₀, j₀ + k)` inside `Fin n`. -/
private def finWindow (n j₀ k : ℕ) : Finset (Fin n) :=
  univ.filter fun j : Fin n => j₀ ≤ j.val ∧ j.val < j₀ + k

private theorem card_finWindow {n j₀ k : ℕ} (hjk : j₀ + k ≤ n) :
    #(finWindow n j₀ k) = k := by
  dsimp only [finWindow]
  refine (Finset.card_bij (t := range k) (fun (j : Fin n) _ => j.val - j₀) ?_ ?_ ?_).trans
    (card_range k)
  · intro j hj
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hj
    exact mem_range.2 (by omega)
  · intro j₁ hj₁ j₂ hj₂ hsub
    obtain ⟨_, h1, _⟩ := mem_filter.1 hj₁
    obtain ⟨_, h2, _⟩ := mem_filter.1 hj₂
    exact Fin.ext (by omega)
  · intro t ht
    have htk : t < k := mem_range.1 ht
    refine ⟨⟨j₀ + t, by omega⟩,
      mem_filter.2 ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
      by dsimp only; omega⟩

/-- Union-bound contradiction specialized to contiguous length-`k` windows
`finWindow n (startOf u) k` indexed by `(v : Fin P.size, u : Fin m)` when `P.size * m < 2 ^ k`. -/
private theorem not_cover_finWindow_of_mul_lt_two_pow {n R k m : ℕ} {Out : Type*}
    (hn8 : 8 ≤ n) (hnR : 4 * n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (startOf : Fin m → ℕ) (extOf : Fin m → List Out → Fin n → Fin 4)
    (hlt : P.size * m < 2 ^ k)
    (hcov : ∀ e : Equiv.Perm (Fin n) × (Fin n → Fin 4),
      ∃ (v : Fin P.size) (u : Fin m),
        startOf u + k ≤ n ∧
        ∀ j ∈ finWindow n (startOf u) k,
          e.2 j = extOf u (P.emitFromState (blockOffsetInput hnR e) (v, false) (n / 8)) j) :
    False := by
  let idxSet := (univ : Finset (Fin P.size)) ×ˢ
    ((univ : Finset (Fin m)).filter fun u => startOf u + k ≤ n)
  have hidx_lt : #idxSet < 2 ^ k := by
    have hnat : #idxSet ≤ P.size * m := by
      dsimp only [idxSet]
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _
        ((card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin]))
    exact hnat.trans_lt hlt
  exact not_cover_blockOffset_of_card_lt_two_pow hn8 hnR P idxSet
    (fun p => p.1) (fun p => extOf p.2) (fun p => finWindow n (startOf p.2) k)
    (fun p hp => card_finWindow (mem_filter.1 (mem_product.1 hp).2).2)
    hidx_lt fun e => by
      obtain ⟨v, u, hjk, hmatch⟩ := hcov e
      exact ⟨(v, u), mem_product.2 ⟨mem_univ v, mem_filter.2 ⟨mem_univ u, hjk⟩⟩, hmatch⟩

/-- Combine `n ≤ r * M` with `r = ⌈(T + 1) / (n / 8)⌉` to obtain `n ^ 2 ≤ 32 * T * M`,
discharging the small-`n` (`n < 8`) and large-`M` (`n ≤ M`) regimes upfront. -/
private theorem sq_le_of_not_small_phases {n T M : ℕ} (hT_ge : n ≤ T) (hM_pos : 2 ≤ M)
    (hstep : 8 ≤ n → M < n →
      let q := n / 8
      let r := (T + 1 + q - 1) / q
      T + 1 ≤ r * q → n ≤ r * M) :
    n ^ 2 ≤ 32 * T * M := by
  by_cases hn8 : n < 8
  · nlinarith
  push Not at hn8
  by_cases hbigM : n ≤ M
  · nlinarith
  push Not at hbigM
  set q := n / 8
  have hq_pos : 1 ≤ q := Nat.div_pos hn8 (by norm_num)
  set r := (T + 1 + q - 1) / q
  have hbounds := ceilDiv_mul_bounds (a := T + 1) hq_pos
  have hrq : T + 1 ≤ r * q := hbounds.1
  have hr_le : r * q ≤ T + q := by
    have h2 : r * q ≤ T + 1 + q - 1 := hbounds.2
    omega
  have hge : n ≤ r * M := hstep hn8 hbigM hrq
  have hnq : n * q ≤ (T + q) * M :=
    calc n * q ≤ (r * M) * q := Nat.mul_le_mul_right q hge
      _ = (r * q) * M := by ring
      _ ≤ (T + q) * M := Nat.mul_le_mul_right M hr_le
  have hTadd : T + q ≤ 2 * T := by omega
  have hn_le_16q : n ≤ 16 * q := by dsimp only [q]; omega
  calc n ^ 2 = n * n := sq n
    _ ≤ n * (16 * q) := Nat.mul_le_mul_left n hn_le_16q
    _ = 16 * (n * q) := by ring
    _ ≤ 16 * ((T + q) * M) := Nat.mul_le_mul_left 16 hnq
    _ ≤ 16 * ((2 * T) * M) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right M hTadd)
    _ = 32 * T * M := by ring

/-- **Ordered write-only `R`-way branching-program sorting time–space lower bound
(`T · S = Ω(n²)`)**, after [BorodinCook1982] (*SIAM J. Comput.* 11(2):287–297): for every `n ≥ 2`,
`R ≥ 4 * n`, and every multi-output `R`-way deterministic branching program `P` that outputs
`sortedList x` sequentially in strictly sorted order on every input `x : Fin n → Fin R` within `T`
queries, `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size`.

Unlike Borodin and Cook's `Ω(n² / log n)` lower bound for arbitrary-order `(index, rank)` outputs,
requiring strictly ordered write-only emission (`P.eval x = sortedList x`) yields the `Ω(n²)`
bound directly without a `log n` factor. -/
theorem borodinCook_sorting_timeSpace_lower_bound {n R T : ℕ} (hn2 : 2 ≤ n) (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R))
    (hT : P.RunsInTime T) (hsort : ∀ x : Fin n → Fin R, P.eval x = sortedList x) :
    n ^ 2 ≤ 64 * T * Nat.clog 2 P.size := by
  have hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2 := by
    intro e₁ e₂ heq
    rw [hsort, hsort, sortedList_blockOffsetInput, sortedList_blockOffsetInput] at heq
    funext j
    have hget := congrArg (fun l => l[j.val]?) heq
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta, Option.some.injEq,
      Fin.ext_iff] at hget
    have h1 := (e₁.2 j).isLt
    have h2 := (e₂.2 j).isLt
    exact Fin.ext (by omega)
  obtain ⟨hT_ge, hP_ge⟩ := le_time_and_size_of_determines_offsets hnR P hT hdet
  set S := Nat.clog 2 P.size
  have hS_pos : 2 ≤ S := by
    have : 3 ≤ P.size := by omega
    have hpow : P.size ≤ 2 ^ S := Nat.le_pow_clog one_lt_two P.size
    by_contra hlt
    have hle : S ≤ 1 := by omega
    have : 2 ^ S ≤ 2 := Nat.pow_le_pow_right two_pos hle
    omega
  set k := 2 * S
  have hsq : n ^ 2 ≤ 32 * T * k :=
    sq_le_of_not_small_phases hT_ge (by dsimp only [k]; omega) fun hn8 _ hrq => by
      set q := n / 8
      set r := (T + 1 + q - 1) / q
      have hnot_small : ¬ r * (k - 1) < n := by
        intro hrk
        let extOf (j₀ : Fin n) (out : List (Fin R)) (j : Fin n) : Fin 4 :=
          ⟨(out.getD (j.val - j₀.val) ⟨0, by omega⟩).val % 4, Nat.mod_lt _ (by decide)⟩
        have hmul_lt : P.size * n < 2 ^ k := by
          have h1 : P.size ≤ 2 ^ S := Nat.le_pow_clog one_lt_two P.size
          have h2 : n < 2 ^ S := by omega
          have h3 : P.size * n < 2 ^ S * 2 ^ S :=
            Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.two_pow_pos S)
          rwa [← pow_add, ← two_mul] at h3
        exact not_cover_finWindow_of_mul_lt_two_pow hn8 hnR P Fin.val extOf hmul_lt fun e => by
          set x := blockOffsetInput hnR e
          have hlen_eval : (P.eval x).length = n := by
            rw [hsort x, sortedList_blockOffsetInput, List.length_ofFn]
          obtain ⟨v, off, hp_gt, hoff_le, hget⟩ := exists_heavy_phase_slice P x q r (k - 1)
            (Nat.lt_of_le_of_lt (hT x) (by omega)) (by rw [hlen_eval]; exact hrk)
          have hoff_lt : off < n := by rw [hlen_eval] at hoff_le; omega
          refine ⟨v, ⟨off, hoff_lt⟩,
            by dsimp only; rw [hlen_eval] at hoff_le; omega, fun j hj => ?_⟩
          dsimp only [finWindow] at hj
          obtain ⟨_, hj1, hj2⟩ := mem_filter.1 hj
          have ht_lt : j.val - off < (P.emitFromState x (v, false) q).length := by omega
          dsimp only [extOf]
          rw [List.getD_eq_getElem _ _ ht_lt, hget (j.val - off) ht_lt]
          have hidx : off + (j.val - off) = j.val := Nat.add_sub_cancel' hj1
          have hget_sort : (P.eval x)[off + (j.val - off)]'(by omega) =
              (sortedList x)[j.val]'(by
                rw [sortedList_blockOffsetInput, List.length_ofFn]; exact j.isLt) := by
            simp only [hsort x, hidx]
          rw [hget_sort]
          simp only [x, sortedList_blockOffsetInput, List.getElem_ofFn, Fin.eta]
          have hmod : (j.val * 4 + (e.2 j).val) % 4 = (e.2 j).val := by
            have := (e.2 j).isLt
            omega
          exact Fin.ext hmod.symm
      exact (not_lt.1 hnot_small).trans (Nat.mul_le_mul_left r (Nat.sub_le k 1))
  calc n ^ 2 ≤ 32 * T * (2 * S) := hsq
    _ = 64 * T * S := by ring

/-- **Ordered write-only `R`-way sorting time–space lower bound on `Fin (n ^ 2)`**, after
[BorodinCook1982]: specialization of `borodinCook_sorting_timeSpace_lower_bound` to `R = n ^ 2`
(`4 ≤ n`) for multi-output branching programs emitting `sortedList x` sequentially in strictly
sorted order, yielding `n ^ 2 ≤ 64 * T * Nat.clog 2 P.size`. -/
theorem borodinCook_sorting_sq_range_timeSpace_lower_bound {n T : ℕ} (hn4 : 4 ≤ n)
    (P : MultiOutputBranchingProgram (Fin n) (Fin (n ^ 2)) (Fin (n ^ 2)))
    (hT : P.RunsInTime T) (hsort : ∀ x : Fin n → Fin (n ^ 2), P.eval x = sortedList x) :
    n ^ 2 ≤ 64 * T * Nat.clog 2 P.size :=
  borodinCook_sorting_timeSpace_lower_bound (by omega) (by nlinarith) P hT hsort

private theorem decodeBits_take (l : List Bool) (m : ℕ) :
    decodeBits (l.take m) m = decodeBits l m := by
  induction m generalizing l with
  | zero => simp only [decodeBits]
  | succ m ihm =>
    cases l with
    | nil => rfl
    | cons bit rest => simp only [List.take_succ_cons, decodeBits, ihm rest]

private theorem decodeBits_drop_flatMap_testBit {R b : ℕ} (hRb : R ≤ 2 ^ b) (l : List (Fin R))
    (j : ℕ) (hj : j < l.length) :
    decodeBits ((l.flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val).drop (j * b))
      b = (l[j]'hj).val := by
  have hsplit : l = l.take j ++ [l[j]'hj] ++ l.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
    rw [List.append_assoc, List.singleton_append]
  have htake_len :
      ((l.take j).flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val).length =
        j * b := by
    simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_take, Nat.min_eq_left hj.le]
  conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_append, List.append_assoc]
  rw [List.drop_left' htake_len, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    decodeBits_append _ _ b List.length_ofFn]
  exact decodeBits_ofFn_testBit (l[j]'hj).val b ((l[j]'hj).isLt.trans_le hRb)

/-- **Ordered write-only bit-stream `R`-way sorting time–space lower bound**, after
[BorodinCook1982]: for every `n`, `4 * n ≤ R`, `1 ≤ b` with `R ≤ 2 ^ b`, and every bit-emitting
`R`-way branching program `P` that outputs `encodeSortedList b x` sequentially in strictly sorted
order on every input `x : Fin n → Fin R` within `T` queries,
`n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2)`. -/
theorem borodinCook_bitStream_sorting_timeSpace_lower_bound {n R b T : ℕ}
    (hnR : 4 * n ≤ R) (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T) (hsort : ∀ x : Fin n → Fin R, P.eval x = encodeSortedList b x) :
    n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2) := by
  have hlen_enc (x : Fin n → Fin R) : (encodeSortedList b x).length = n * b := by
    simp only [encodeSortedList, List.length_flatMap, List.length_ofFn, List.map_const',
      List.sum_replicate, smul_eq_mul, sortedList, List.length_mergeSort, List.length_ofFn]
  have hdet : ∀ (e₁ e₂ : Equiv.Perm (Fin n) × (Fin n → Fin 4)),
      P.eval (blockOffsetInput hnR e₁) = P.eval (blockOffsetInput hnR e₂) → e₁.2 = e₂.2 := by
    intro e₁ e₂ heq
    rw [hsort, hsort] at heq
    funext j
    have h1 := decodeBits_drop_flatMap_testBit hRb (sortedList (blockOffsetInput hnR e₁)) j.val
      (by
        rw [sortedList_blockOffsetInput, List.length_ofFn]
        exact j.isLt)
    have h2 := decodeBits_drop_flatMap_testBit hRb (sortedList (blockOffsetInput hnR e₂)) j.val
      (by
        rw [sortedList_blockOffsetInput, List.length_ofFn]
        exact j.isLt)
    have heq' : decodeBits ((encodeSortedList b (blockOffsetInput hnR e₁)).drop (j.val * b)) b =
        decodeBits ((encodeSortedList b (blockOffsetInput hnR e₂)).drop (j.val * b)) b := by
      rw [heq]
    dsimp only [encodeSortedList] at heq'
    rw [h1, h2] at heq'
    simp only [sortedList_blockOffsetInput, List.getElem_ofFn, Fin.eta] at heq'
    have hlt1 := (e₁.2 j).isLt
    have hlt2 := (e₂.2 j).isLt
    exact Fin.ext (by omega)
  obtain ⟨hT_ge, hP_ge⟩ := le_time_and_size_of_determines_offsets hnR P hT hdet
  set S := Nat.clog 2 P.size + Nat.clog 2 b + 2
  set k := 2 * S
  have hsq : n ^ 2 ≤ 32 * T * (k + 2) :=
    sq_le_of_not_small_phases hT_ge (by
      dsimp only [k, S]
      omega) fun hn8 _ hrq => by
      set q := n / 8
      set r := (T + 1 + q - 1) / q
      have hnot_small : ¬ r * ((k + 2) * b - 1) < n * b := by
        intro hrk
        let startOf (off : Fin (n * b)) : ℕ := (off.val + b - 1) / b
        let extOf (off : Fin (n * b)) (out : List Bool) (j : Fin n) : Fin 4 :=
          ⟨decodeBits (out.drop (j.val * b - off.val)) b % 4, Nat.mod_lt _ (by decide)⟩
        have hmul_lt : P.size * (n * b) < 2 ^ k := by
          have h1 : P.size ≤ 2 ^ Nat.clog 2 P.size := Nat.le_pow_clog one_lt_two P.size
          have h2 : n < 2 ^ Nat.clog 2 P.size := by omega
          have h3 : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog one_lt_two b
          have hmul1 : P.size * n < 2 ^ (2 * Nat.clog 2 P.size) := by
            rw [two_mul, pow_add]
            exact Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.two_pow_pos _)
          have hmul2 : P.size * (n * b) < 2 ^ (2 * Nat.clog 2 P.size + Nat.clog 2 b) := by
            rw [← mul_assoc, pow_add]
            exact Nat.mul_lt_mul_of_lt_of_le hmul1 h3 (Nat.two_pow_pos _)
          exact hmul2.trans_le (Nat.pow_le_pow_right two_pos (by
            dsimp only [k, S]
            omega))
        exact not_cover_finWindow_of_mul_lt_two_pow hn8 hnR P startOf extOf hmul_lt fun e => by
          set x := blockOffsetInput hnR e
          have hlen_eval : (P.eval x).length = n * b := by rw [hsort x, hlen_enc]
          obtain ⟨v, off, hp_gt, hoff_le, hget⟩ := exists_heavy_phase_slice P x q r
            ((k + 2) * b - 1) (Nat.lt_of_le_of_lt (hT x) (by omega)) (by
              rw [hlen_eval]
              exact hrk)
          have hkb_le : (k + 2) * b ≤ (P.emitFromState x (v, false) q).length := by
            have : 1 ≤ (k + 2) * b := Nat.mul_pos (by omega) hb1
            omega
          have hoff_lt : off < n * b := by
            rw [hlen_eval] at hoff_le
            omega
          set j₀ := (off + b - 1) / b
          have hj₀_bounds := ceilDiv_mul_bounds (a := off) hb1
          have hj₀_lo : off ≤ j₀ * b := hj₀_bounds.1
          have hj₀_hi : j₀ * b ≤ off + b - 1 := hj₀_bounds.2
          have hj₀k_out : (j₀ + k) * b ≤ off + (P.emitFromState x (v, false) q).length := by
            rw [Nat.add_mul]
            calc j₀ * b + k * b ≤ off + b + k * b := by omega
              _ ≤ off + (k + 2) * b := by
                rw [Nat.add_mul]
                omega
              _ ≤ off + (P.emitFromState x (v, false) q).length := Nat.add_le_add_left hkb_le off
          have hj₀k_le : j₀ + k ≤ n :=
            Nat.le_of_mul_le_mul_right
              (hj₀k_out.trans (by
                rw [hlen_eval] at hoff_le
                exact hoff_le)) hb1
          refine ⟨v, ⟨off, hoff_lt⟩, hj₀k_le, fun j hj => ?_⟩
          dsimp only [finWindow, startOf] at hj
          obtain ⟨_, hj1, hj2⟩ := mem_filter.1 hj
          have hj1' : j₀ ≤ j.val := hj1
          have hj2' : j.val < j₀ + k := hj2
          have hslice_eq :
              ((P.emitFromState x (v, false) q).drop (j.val * b - off)).take b =
                ((encodeSortedList b x).drop (j.val * b)).take b := by
            have hjb_ge : off ≤ j.val * b := hj₀_lo.trans (Nat.mul_le_mul_right b hj1')
            have hjb_hi : j.val * b + b ≤ off + (P.emitFromState x (v, false) q).length := by
              have : (j.val + 1) * b ≤ (j₀ + k) * b := Nat.mul_le_mul_right b (by omega)
              rw [Nat.succ_mul] at this
              omega
            have hlen1 :
                (((P.emitFromState x (v, false) q).drop (j.val * b - off)).take b).length = b := by
              rw [List.length_take, List.length_drop]
              omega
            have hlen2 : (((encodeSortedList b x).drop (j.val * b)).take b).length = b := by
              rw [List.length_take, List.length_drop, hlen_enc]
              have : (j.val + 1) * b ≤ n * b := Nat.mul_le_mul_right b (by omega)
              rw [Nat.succ_mul] at this
              omega
            refine List.ext_getElem (by rw [hlen1, hlen2]) fun t ht _ => ?_
            rw [hlen1] at ht
            simp only [List.getElem_take, List.getElem_drop]
            have ht_out : j.val * b - off + t < (P.emitFromState x (v, false) q).length := by omega
            have hgt := hget (j.val * b - off + t) ht_out
            have hidx : off + (j.val * b - off + t) = j.val * b + t := by omega
            simp only [hgt, hsort x, hidx]
          have hdec_eq : decodeBits ((P.emitFromState x (v, false) q).drop (j.val * b - off)) b =
              decodeBits ((encodeSortedList b x).drop (j.val * b)) b := by
            rw [← decodeBits_take, hslice_eq, decodeBits_take]
          apply Fin.ext
          dsimp only [extOf]
          rw [hdec_eq]
          dsimp only [encodeSortedList]
          rw [decodeBits_drop_flatMap_testBit hRb (sortedList x) j.val
            (by
              rw [sortedList_blockOffsetInput, List.length_ofFn]
              exact j.isLt)]
          simp only [x, sortedList_blockOffsetInput, List.getElem_ofFn, Fin.eta]
          have := (e.2 j).isLt
          omega
      have hge_nb : n * b ≤ r * ((k + 2) * b) :=
        (not_lt.1 hnot_small).trans (Nat.mul_le_mul_left r (Nat.sub_le _ 1))
      refine Nat.le_of_mul_le_mul_right ?_ hb1
      rwa [← mul_assoc] at hge_nb
  have hk2_le : k + 2 ≤ 4 * S := by
    dsimp only [k, S]
    omega
  calc n ^ 2 ≤ 32 * T * (k + 2) := hsq
    _ ≤ 32 * T * (4 * S) := Nat.mul_le_mul_left (32 * T) hk2_le
    _ = 128 * T * S := by ring

end Cslib.BranchingPrograms

/-! ### Part 5: Native `Turing.MultiTapeTM` compilation and sorting time–space tradeoff -/

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

/-- Output symbols emitted by a single step of `tm` from timed configuration core `v` on reading
input symbol `inp : Option Bool`. -/
private noncomputable def stepEmit {k n s T : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (v : SpaceConfigNode k State n s T) (inp : Option Bool) : List Bool :=
  let st := Storage.ofBounded v.storage
  match st.state with
  | none => []
  | some q => (tm.tr q inp (fun i => st.workTapes i (st.workTapePos i))).output.toList

private theorem stepEmit_ofCfg {k n s T : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {x : Fin n → Bool} {t : Fin (T + 1)} {c : Cfg k Bool State (List.ofFn x)}
    (hc : c.storage.FitsIn (fun _ => s)) :
    (tm.step c).output = c.output ++ tm.stepEmit (SpaceConfigNode.ofCfg (T := T) s t c)
      c.inputSymbol := by
  have hst : Storage.ofBounded (SpaceConfigNode.ofCfg (T := T) s t c).storage = c.storage :=
    Storage.ofBounded_toBounded hc
  dsimp only [stepEmit]
  rw [hst]
  cases hq : c.state with
  | none =>
    have hstate : c.storage.state = none := hq
    rw [hstate, step_of_halt hq, List.append_nil]
  | some q =>
    have hstate : c.storage.state = some q := hq
    rw [hstate, step_of_state hq]
    rfl

/-- Ranked multi-output graph on `SpaceConfigNode k State (n * b) s T` simulating `T` steps of `tm`
reading `encodeWordVec b x` and emitting its exact write-only output tape stream. -/
private noncomputable def wordVecOutputGraph {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (n R b s T : ℕ) (hn : 0 < n) :
    MultiOutputBranchingProgram.Graph (Fin n) (Fin R) Bool (SpaceConfigNode k State (n * b) s T)
    where
  start := SpaceConfigNode.init tm (n * b) s T
  node v :=
    if ht : v.step.val < T then
      if hpos : 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ n * b then
        let idx := v.inputPos.val - 1
        .branch ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          (fun a => tm.stepEmit v (some (a.val.testBit (idx % b))))
          (fun a => v.stepNode tm (some (a.val.testBit (idx % b))) ht)
      else
        .branch ⟨0, hn⟩ (fun _ => tm.stepEmit v none) (fun _ => v.stepNode tm none ht)
    else
      .sink []
  rank v := T - v.step.val
  rank_lt v i em next a h := by
    split_ifs at h with ht hpos <;> cases h <;>
      · dsimp only [SpaceConfigNode.stepNode]
        split <;> exact Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)

/-- **Native `MultiTapeTM` compilation to a bit-stream `R`-way `MultiOutputBranchingProgram`**:
every `k`-tape binary `MultiTapeTM` running for `T` steps within visited work-tape space `s` on
`encodeWordVec b x` compiles into a `MultiOutputBranchingProgram (Fin n) (Fin R) Bool` of size
`(T + 1) * (n * b + 2) * Fintype.card (BoundedStorage Bool State (fun _ => s)) * 3` running in time
at most `T` and reproducing `(tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output`. -/
theorem exists_multiOutputBranchingProgram_runsInTime {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) {n R b : ℕ} (hn : 0 < n) (hb : 1 ≤ b) (s T : ℕ) :
    ∃ P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool,
      P.size = (T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3 ∧
      P.RunsInTime T ∧
      ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s →
        P.eval x = (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output := by
  let G := tm.wordVecOutputGraph n R b s T hn
  obtain ⟨P, hsize, heval, htime⟩ := G.exists_program_runsInTime
  have hrank : G.rank G.start = T := by
    simp only [G, wordVecOutputGraph, SpaceConfigNode.init, Nat.sub_zero]
  rw [hrank] at htime
  refine ⟨P, by rw [hsize, SpaceConfigNode.card_eq], htime, fun x hs => ?_⟩
  rw [heval x]
  let w : Fin (n * b) → Bool := fun idx =>
    (encodeWordVec b x)[idx.val]'(by rw [length_encodeWordVec]; exact idx.isLt)
  have hw_eq : List.ofFn w = encodeWordVec b x := by
    refine List.ext_getElem (by rw [List.length_ofFn, length_encodeWordVec]) fun i hi _ => ?_
    rw [List.getElem_ofFn]
  have hs' : tm.RunsInSpace (List.ofFn w) s := hw_eq.symm ▸ hs
  have hrec : ∀ (rem : ℕ) (t : Fin (T + 1)), T - t.val = rem →
      (tm.runFrom (tm.initCfg (List.ofFn w)) t.val).output ++
        G.evalNode x (SpaceConfigNode.ofCfg s t (tm.runFrom (tm.initCfg (List.ofFn w)) t.val)) =
      (tm.runFrom (tm.initCfg (List.ofFn w)) T).output := by
    intro rem
    induction rem with
    | zero =>
      intro t hrem
      have ht : t.val = T := by have := t.isLt; omega
      have hnotlt : ¬ t.val < T := by omega
      have hnode : G.node (SpaceConfigNode.ofCfg s t
          (tm.runFrom (tm.initCfg (List.ofFn w)) t.val)) = .sink [] := by
        simp only [G, wordVecOutputGraph, SpaceConfigNode.ofCfg, hnotlt, ↓reduceDIte]
      rw [G.evalNode_sink x hnode, List.append_nil, ht]
    | succ rem ih =>
      intro t hrem
      have ht : t.val < T := by omega
      set c := tm.runFrom (tm.initCfg (List.ofFn w)) t.val
      set v := SpaceConfigNode.ofCfg (T := T) s t c
      have hvt : v.step.val < T := ht
      have hc : c.storage.FitsIn (fun _ => s) := tm.fitsIn_runFrom hs' t.val
      have hstep := SpaceConfigNode.stepNode_ofCfg (tm := tm) (T := T) (s := s) ht hc
      have hemit := stepEmit_ofCfg (tm := tm) (T := T) (s := s) (t := t) hc
      have hnext : tm.step c = tm.runFrom (tm.initCfg (List.ofFn w)) (t.val + 1) := by
        rw [runFrom, Function.iterate_succ_apply', ← runFrom]
      by_cases hpos : 1 ≤ v.inputPos.val ∧ v.inputPos.val ≤ n * b
      · set idx := v.inputPos.val - 1
        have hidx_lt : idx < n * b := by omega
        have hnode : G.node v =
            .branch ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)⟩
              (fun a => tm.stepEmit v (some (a.val.testBit (idx % b))))
              (fun a => v.stepNode tm (some (a.val.testBit (idx % b))) ht) := by
          dsimp only [G, wordVecOutputGraph]
          rw [dite_eq_left hvt, dite_eq_left hpos]
        have hinp : c.inputSymbol =
            some ((x ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)⟩).val.testBit
              (idx % b)) := by
          have hv : v.inputPos.val = c.inputPos.val := rfl
          have h1 : c.inputPos.val = 1 + idx := by omega
          have h2 : idx < (List.ofFn w).length := by rw [List.length_ofFn]; exact hidx_lt
          rw [inputSymbolInner idx h1 h2, List.getElem_ofFn]
          exact congrArg some (getElem_encodeWordVec hb x idx hidx_lt)
        rw [G.evalNode_branch x hnode, ← hinp, ← List.append_assoc, ← hemit, hstep, hnext]
        exact ih ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)
      · have hnode : G.node v =
            .branch ⟨0, hn⟩ (fun _ => tm.stepEmit v none) (fun _ => v.stepNode tm none ht) := by
          simp only [G, wordVecOutputGraph, hvt, hpos, ↓reduceDIte]
        have hinp : c.inputSymbol = none := by
          have hv : v.inputPos.val = c.inputPos.val := rfl
          have hlt := c.inputPos.isLt
          have hlen : (List.ofFn w).length = n * b := List.length_ofFn
          exact inputSymbol_eq_none_of_boundary (by omega)
        rw [G.evalNode_branch x hnode, ← hinp, ← List.append_assoc, ← hemit, hstep, hnext]
        exact ih ⟨t.val + 1, Nat.succ_lt_succ ht⟩ (by dsimp only; omega)
  have h0 := hrec T ⟨0, Nat.zero_lt_succ T⟩ (Nat.sub_zero T)
  have hstart : SpaceConfigNode.ofCfg (T := T) s ⟨0, Nat.zero_lt_succ T⟩
      (tm.runFrom (tm.initCfg (List.ofFn w)) 0) = G.start := by
    ext <;> rfl
  have hout0 : (tm.runFrom (tm.initCfg (List.ofFn w)) 0).output = [] := rfl
  rw [hstart, hout0, List.nil_append] at h0
  rw [← hw_eq]
  exact h0

/-- **Native `Turing.MultiTapeTM` write-only sorting time–space lower bound**, after
[BorodinCook1982]: every `k`-tape `State`-state `MultiTapeTM` that sorts `encodeWordVec b x` onto
its write-only output tape as `encodeSortedList b x` on all `x : Fin n → Fin R` (`2 ≤ n`,
`4 * n ≤ R`, `1 ≤ b`, `R ≤ 2 ^ b`) within `T` steps and visited work-tape space `s` satisfies
`n ^ 2 ≤ 128 * T * (Nat.clog 2 ((T + 1) * (n * b + 2) * |BoundedStorage| * 3) + Nat.clog 2 b + 2)`.
Because `MultiTapeTM`'s one-way write-only output tape inherently enforces sequential ordered
emission, no extra output-order restriction is imposed on the machine. -/
theorem borodinCook_sorting_timeSpace_lower_bound {k n R b s T : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (hn2 : 2 ≤ n) (hnR : 4 * n ≤ R) (hb1 : 1 ≤ b)
    (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hsort : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeSortedList b x) :
    n ^ 2 ≤ 128 * T *
      (Nat.clog 2 ((T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) +
        Nat.clog 2 b + 2) := by
  obtain ⟨P, hsize, hT, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (R := R) (by omega : 0 < n) hb1 s T
  rw [← hsize]
  exact borodinCook_bitStream_sorting_timeSpace_lower_bound hnR hb1 hRb P hT
    fun x => (heval x (hspace x)).trans (hsort x)

/-- Logarithmic upper bound on the compiled `MultiOutputBranchingProgram` state count
`(T + 1) * (n * b + 2) * |BoundedStorage Bool State (fun _ : Fin k => s)| * 3` in terms of
linear visited work-tape space `s`. -/
theorem clog_boundedStorage_config_card_le {k n b s T : ℕ} {State : Type*} [Fintype State] :
    Nat.clog 2 ((T + 1) * (n * b + 2) *
      Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) ≤
      storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + 2 := by
  set B := storageBoundBase Bool State k
  set E := storageBoundExp Bool k
  set D := E * (k + 1)
  have hsbk : Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) ≤ B * 2 ^ (D * s) := by
    have hcard : Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) ≤
        storageBound Bool State k (k * s) :=
      card_boundedStorage_le (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, le_rfl])
    refine hcard.trans ((storageBound_le_base_mul_pow (k * s)).trans (Nat.mul_le_mul_left B ?_))
    refine Nat.pow_le_pow_right two_pos ?_
    dsimp only [D, E]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ (Nat.le_succ k))
  refine Nat.clog_le_of_le_pow ?_
  have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog one_lt_two _
  have h2 : n * b + 2 ≤ 2 ^ Nat.clog 2 (n * b + 2) := Nat.le_pow_clog one_lt_two _
  have h3 : B ≤ 2 ^ Nat.clog 2 B := Nat.le_pow_clog one_lt_two _
  have h4 : 3 ≤ 2 ^ 2 := by norm_num
  calc (T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3
      ≤ 2 ^ Nat.clog 2 (T + 1) * 2 ^ Nat.clog 2 (n * b + 2) *
          (2 ^ Nat.clog 2 B * 2 ^ (D * s)) * 2 ^ 2 := by
        gcongr
        exact hsbk.trans (Nat.mul_le_mul_right _ h3)
    _ = 2 ^ (D * s + Nat.clog 2 B + Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + 2) := by
        simp only [← pow_add]
        congr 1
        omega

/-- **Linear-space-parameter form of the native `MultiTapeTM` write-only sorting lower bound**,
after [BorodinCook1982]: eliminates `Fintype.card (BoundedStorage ...)` explicitly in terms of
visited work-tape space `s`, yielding `n ^ 2 ≤ 128 * T * (storageBoundExp Bool k * (k + 1) * s +
Nat.clog 2 (storageBoundBase Bool State k) + Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) +
Nat.clog 2 b + 4)`. -/
theorem borodinCook_sorting_linearSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State) (hn2 : 2 ≤ n) (hnR : 4 * n ≤ R)
    (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hsort : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeSortedList b x) :
    n ^ 2 ≤ 128 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + Nat.clog 2 b + 4) := by
  have hbase := borodinCook_sorting_timeSpace_lower_bound tm hn2 hnR hb1 hRb hspace hsort
  have hclog := clog_boundedStorage_config_card_le (k := k) (n := n) (b := b) (s := s) (T := T)
    (State := State)
  exact hbase.trans (Nat.mul_le_mul_left _ (by omega))

end Turing.MultiTapeTM
