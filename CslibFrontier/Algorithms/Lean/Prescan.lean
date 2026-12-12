/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Scheduling.Brent
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Basic

/-!
# Ordered exclusive scan on array ranges

`prescanRange` computes exclusive prefix products on a range of fixed-size arrays (`Vector`).
An indexed upsweep caches subtree products. The downsweep passes the incoming product to the
left child and its product with the left subtree's total to the right child, writing each leaf
to its original array position. Nearly equal halves handle every length without padding.

This is an executable functional refinement of the tree prescan in [Blelloch1993], §1.2,
Theorem 1.1 and Figure 1.4 (pp. 41–43), with immutable input and a separate output array.
The input operation may be noncommutative. The range and frame specifications, including
commutation for disjoint ranges, are original extensions of that correctness argument.
The staged dependency graph computes child totals before the parent reduction and transfers
each incoming prefix before the corresponding downsweep. The left child inherits its parent's
prefix cell. Jobs read immutable inputs, use separate temporary total and prefix cells, and write
distinct output cells. The abstract jobs charge unit-cost operations on preallocated arrays.
The executable scan still traverses its subtrees serially. A concurrent implementation,
machine-level race-freedom, and machine work and span bounds remain open in #11886.

## Main definitions

* `Cslib.Algorithms.Lean.prescanRange`: exclusive scan into a selected output range.
* `Cslib.Algorithms.Lean.prescan`: exclusive scan of a whole array.
* `Cslib.Algorithms.Lean.prescanRangeJobs`: staged unit jobs of the two sweeps.

## Main results

* `Cslib.Algorithms.Lean.getElem_prescanRange`: ordered prefixes inside the range and unchanged
  output outside it.
* `Cslib.Algorithms.Lean.prescanRange_comm`: scans into disjoint output ranges commute.
* `Cslib.Algorithms.Lean.prescanRangeJobs_spec`: exact unit-job count and output write list.
* `Cslib.Algorithms.Lean.exists_prescanRange_schedule`: Brent's bound for the staged jobs.
* `Cslib.Algorithms.Lean.prescanRangeScatter_getD`: committing the scan's write effects
  recovers the existing output semantics.
-/

public section

namespace Cslib.Algorithms.Lean

variable {α : Type*} {n : Nat}

private inductive PrescanTree (α : Type*) (n : Nat) where
  | empty
  | leaf (index : Fin n) (value : α)
  | node (total : α) (left right : PrescanTree α n)

private def PrescanTree.total [One α] : PrescanTree α n → α
  | .empty => 1
  | .leaf _ value => value
  | .node total _ _ => total

private def PrescanTree.join [One α] [Mul α]
    (left right : PrescanTree α n) : PrescanTree α n :=
  .node (left.total * right.total) left right

private def PrescanTree.upsweep [One α] [Mul α] (xs : Vector α n) (start count : Nat)
    (valid : start + count ≤ n) : PrescanTree α n :=
  match count with
  | 0 => .empty
  | 1 => .leaf ⟨start, by lia⟩ xs[start]
  | count + 2 =>
    let half := (count + 2) / 2
    join (upsweep xs start half (by dsimp [half]; lia))
      (upsweep xs (start + half) (count + 2 - half) (by dsimp [half]; lia))
termination_by count
decreasing_by all_goals dsimp [half]; lia

private def PrescanTree.downsweep [One α] [Mul α] :
    PrescanTree α n → α → Vector α n → Vector α n
  | .empty, _, out => out
  | .leaf index _, acc, out => out.set index.val acc index.isLt
  | .node _ left right, acc, out =>
    right.downsweep (acc * left.total) (left.downsweep acc out)

private theorem extract_prod_split [Monoid α] (xs : Array α) {start mid stop : Nat}
    (left : start ≤ mid) (right : mid ≤ stop) :
    (xs.extract start stop).prod = (xs.extract start mid).prod * (xs.extract mid stop).prod := by
  rw [← Array.prod_append, Array.extract_append_extract,
    Nat.min_eq_left left, Nat.max_eq_right right]

private theorem PrescanTree.upsweep_spec [Monoid α] (xs : Vector α n) (start count : Nat)
    (valid : start + count ≤ n) :
    (upsweep xs start count valid).total = (xs.toArray.extract start (start + count)).prod ∧
      ∀ (acc : α) (out : Vector α n) (i : Nat) (hi : i < n),
        ((upsweep xs start count valid).downsweep acc out)[i] =
          if start ≤ i ∧ i < start + count then
            acc * (xs.toArray.extract start i).prod else out[i] := by
  induction count using Nat.strong_induction_on generalizing start with
  | ind count ih =>
    match count with
    | 0 => simp [upsweep, total, downsweep, Array.extract_empty_of_stop_le_start le_rfl]
    | 1 =>
      have singleton : xs.toArray.extract start (start + 1) = #[xs[start]] := by
        rw [Array.extract_succ_right (by lia) (by simpa using (show start < n by lia)),
          Array.extract_empty_of_stop_le_start le_rfl]
        rfl
      constructor
      · simp [upsweep, total, singleton]
      · intro acc out i hi
        simp only [upsweep, downsweep, Vector.getElem_set]
        by_cases h : start = i
        · subst i
          simp [Array.extract_empty_of_stop_le_start le_rfl]
        · have outside : ¬ (start ≤ i ∧ i < start + 1) := by lia
          rw [ite_eq_right h, ite_eq_right outside]
    | count + 2 =>
      let half := (count + 2) / 2
      have hhalf : half < count + 2 := by dsimp [half]; lia
      have hrest : count + 2 - half < count + 2 := by dsimp [half]; lia
      have hend : start + half + (count + 2 - half) = start + (count + 2) := by
        dsimp [half]; lia
      obtain ⟨leftTotal, leftScan⟩ := ih half hhalf start (by lia)
      obtain ⟨rightTotal, rightScan⟩ := ih (count + 2 - half) hrest (start + half) (by lia)
      rw [upsweep]
      change (join (upsweep xs start half _) (upsweep xs (start + half) _ _)).total = _ ∧ _
      constructor
      · change (upsweep xs start half _).total *
          (upsweep xs (start + half) (count + 2 - half) _).total = _
        rw [leftTotal, rightTotal, hend]
        exact (extract_prod_split xs.toArray (by lia) (by lia)).symm
      · intro acc out i hi
        change ((upsweep xs (start + half) (count + 2 - half) _).downsweep
          (acc * (upsweep xs start half _).total)
          ((upsweep xs start half _).downsweep acc out))[i] = _
        rw [rightScan, leftScan, leftTotal, hend]
        by_cases hr : start + half ≤ i ∧ i < start + (count + 2)
        · have inside : start ≤ i ∧ i < start + (count + 2) := by lia
          rw [ite_eq_left hr, ite_eq_left inside]
          rw [extract_prod_split xs.toArray (by lia : start ≤ start + half) hr.1,
            mul_assoc]
        · by_cases hl : start ≤ i ∧ i < start + half
          · have inside : start ≤ i ∧ i < start + (count + 2) := by lia
            simp [hl, inside]
          · have outside : ¬ (start ≤ i ∧ i < start + (count + 2)) := by lia
            simp [hr, hl, outside]

/-- Write exclusive products of `xs[start … start + count)` into the corresponding cells of
`out`, beginning with `init`. The input and output are fixed-size arrays, and every indexed
read and write is checked. The other output cells are preserved. -/
def prescanRange [Monoid α] (xs : Vector α n) (start count : Nat) (init : α)
    (out : Vector α n) (valid : start + count ≤ n) : Vector α n :=
  (PrescanTree.upsweep xs start count valid).downsweep init out

/-- Inside the selected range, the output is the incoming product followed by all preceding
inputs in their original order. Every other output cell retains its original value. -/
theorem getElem_prescanRange [Monoid α] (xs : Vector α n) (start count : Nat) (init : α)
    (out : Vector α n) (valid : start + count ≤ n) (i : Nat) (hi : i < n) :
    (prescanRange xs start count init out valid)[i] =
      if start ≤ i ∧ i < start + count then
        init * (xs.toArray.extract start i).prod else out[i] :=
  (PrescanTree.upsweep_spec xs start count valid).2 init out i hi

/-- Scans with fixed input arrays and disjoint output ranges commute. This is a functional
statement about their writes; it does not posit a concurrent runtime or memory model. -/
theorem prescanRange_comm [Monoid α] (xs ys : Vector α n) (a ac b bc : Nat) (x y : α)
    (out : Vector α n) (ha : a + ac ≤ n) (hb : b + bc ≤ n)
    (disjoint : Disjoint (Set.Ico a (a + ac)) (Set.Ico b (b + bc))) :
    prescanRange xs a ac x (prescanRange ys b bc y out hb) ha =
      prescanRange ys b bc y (prescanRange xs a ac x out ha) hb := by
  ext i hi
  simp only [getElem_prescanRange]
  by_cases h : a ≤ i ∧ i < a + ac
  · have h' : ¬ (b ≤ i ∧ i < b + bc) := fun hb => Set.disjoint_left.mp disjoint h hb
    simp [h, h']
  · simp [h]

/-- Exclusive prefix products of a fixed-size array, computed by indexed upsweep and downsweep.
The first output is `1`; an empty input returns an empty array. -/
def prescan [Monoid α] (xs : Vector α n) : Vector α n :=
  prescanRange xs 0 n 1 xs (by lia)

/-- Each output is the ordered product of all inputs at strictly smaller indices. -/
theorem getElem_prescan [Monoid α] (xs : Vector α n) (i : Nat) (hi : i < n) :
    (prescan xs)[i] = (xs.toArray.extract 0 i).prod := by
  simp [prescan, getElem_prescanRange, hi]

/-! ## Staged unit jobs for the two sweeps -/

/-- Each scan operation reads immutable inputs or temporary cells. Subtree totals are
indexed by start and length. Prefixes are indexed by the start of the receiving subtree. -/
inductive PrescanOp (n : ℕ) where
  /-- Read one input into its length-one total cell. -/
  | read (index : Fin n)
  /-- Multiply adjacent subtree totals in left-to-right order. -/
  | reduce (start leftLength rightLength : ℕ)
  /-- Install the supplied initial prefix at the start of the range. -/
  | seed (start : ℕ)
  /-- Multiply the incoming prefix by the left total to supply the right subtree. -/
  | advance (start leftLength : ℕ)
  /-- Copy the prefix at this leaf into its output cell. -/
  | write (index : Fin n)

/-- Output index of an operation that writes to the result array. -/
@[expose] def PrescanOp.writeIndex : PrescanOp n → Option ℕ
  | .write i => some i.val
  | _ => none

/-- An indexed operation and its stage in the scan's dependency graph. -/
structure PrescanJob (n : ℕ) where
  /-- All jobs in earlier stages precede this job. -/
  stage : ℕ
  /-- The operation executed by the job. -/
  op : PrescanOp n

private def prescanSweepJobs (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) : List (PrescanJob n) :=
  match count with
  | 0 => []
  | 1 => [⟨up, .read ⟨start, by omega⟩⟩, ⟨down, .write ⟨start, by omega⟩⟩]
  | count + 2 =>
    let half := (count + 2) / 2
    let rest := count + 2 - half
    ⟨up, .reduce start half rest⟩ :: ⟨down, .advance start half⟩ ::
      (prescanSweepJobs start half (by dsimp [half]; omega) (up - 1) (down + 1) ++
        prescanSweepJobs (start + half) rest (by dsimp [rest, half]; omega) (up - 1) (down + 1))
termination_by count
decreasing_by all_goals dsimp [rest, half]; omega

private theorem prescanSweepJobs_spec (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) (hcount : count ≤ 2 ^ up) :
    let jobs := prescanSweepJobs start count valid up down
    jobs.length = 2 * (2 * count - 1) ∧
      (∀ j ∈ jobs, j.stage < down + up + 1) ∧
      jobs.filterMap (fun j => j.op.writeIndex) = List.range' start count := by
  induction up generalizing start count down with
  | zero =>
    have h : count = 0 ∨ count = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hcount
    rcases h with rfl | rfl <;> simp [prescanSweepJobs, PrescanOp.writeIndex, List.range']
  | succ up ih =>
    match count with
    | 0 => simp [prescanSweepJobs]
    | 1 => simp [prescanSweepJobs, PrescanOp.writeIndex, List.range']
    | count + 2 =>
      change count + 2 ≤ 2 ^ up * 2 at hcount
      let half := (count + 2) / 2
      let rest := count + 2 - half
      have hleft : start + half ≤ n := by dsimp [half]; omega
      have hright : start + half + rest ≤ n := by dsimp [half, rest]; omega
      have hend : half + rest = count + 2 := by dsimp [half, rest]; omega
      obtain ⟨hl, hlStage, hlWrite⟩ :=
        ih start half hleft (down + 1) (by dsimp [half]; omega)
      obtain ⟨hr, hrStage, hrWrite⟩ :=
        ih (start + half) rest hright (down + 1) (by dsimp [half, rest]; omega)
      dsimp only
      rw [prescanSweepJobs]
      change
        (⟨up + 1, .reduce start half rest⟩ :: ⟨down, .advance start half⟩ ::
          (prescanSweepJobs start half hleft up (down + 1) ++
            prescanSweepJobs (start + half) rest hright up (down + 1))).length = _ ∧ _ ∧ _
      simp only [List.length_cons, List.length_append, hl, hr]
      refine ⟨by dsimp [half, rest]; omega, ?_, ?_⟩
      · intro j hj
        simp only [List.mem_cons, List.mem_append] at hj
        rcases hj with rfl | rfl | hj | hj
        · change up + 1 < down + (up + 1) + 1
          omega
        · change down < down + (up + 1) + 1
          omega
        · have h := hlStage j hj
          omega
        · have h := hrStage j hj
          omega
      · change
          List.filterMap (fun j => j.op.writeIndex)
            (prescanSweepJobs start half hleft up (down + 1) ++
              prescanSweepJobs (start + half) rest hright up (down + 1)) = _
        rw [List.filterMap_append, hlWrite, hrWrite, List.range'_append_1, hend]

/-- Unit operation occurrences in a balanced exclusive scan. Earlier stages are prerequisites.
The list supplies identifiers for scheduling and its order does not prescribe execution order. -/
def prescanRangeJobs (start count : ℕ) (valid : start + count ≤ n) : List (PrescanJob n) :=
  let height := Nat.clog 2 count
  ⟨height + 1, .seed start⟩ :: prescanSweepJobs start count valid height (height + 2)

/-- Precedence between two unit jobs of the staged scan. -/
@[expose] def prescanRangePrecedes {start count : ℕ} {valid : start + count ≤ n}
    (left right : Fin (prescanRangeJobs start count valid).length) : Prop :=
  (prescanRangeJobs start count valid)[left.val].stage <
    (prescanRangeJobs start count valid)[right.val].stage

/-- The scan has one seed and two operations per node of its unpadded binary tree. Every
output index in the selected half-open interval is written exactly once in the job list. -/
theorem prescanRangeJobs_spec (start count : ℕ) (valid : start + count ≤ n) :
    let jobs := prescanRangeJobs start count valid
    jobs.length = 2 * (2 * count - 1) + 1 ∧
      jobs.filterMap (fun j => j.op.writeIndex) = List.range' start count := by
  obtain ⟨hcount, _, hwrites⟩ := prescanSweepJobs_spec start count valid (Nat.clog 2 count)
    (Nat.clog 2 count + 2) (Nat.le_pow_clog (by decide) count)
  exact ⟨congrArg Nat.succ hcount, hwrites⟩

private theorem prescanRangeJob_stage_lt {start count : ℕ} {valid : start + count ≤ n}
    (j : Fin (prescanRangeJobs start count valid).length) :
    (prescanRangeJobs start count valid)[j.val].stage < 2 * Nat.clog 2 count + 3 := by
  let height := Nat.clog 2 count
  have hm : (prescanRangeJobs start count valid)[j.val] = ⟨height + 1, .seed start⟩ ∨
      (prescanRangeJobs start count valid)[j.val] ∈
        prescanSweepJobs start count valid height (height + 2) :=
    List.mem_cons.mp (List.getElem_mem (l := prescanRangeJobs start count valid) j.isLt)
  obtain ⟨_, hstage, _⟩ := prescanSweepJobs_spec start count valid (Nat.clog 2 count)
    (Nat.clog 2 count + 2) (Nat.le_pow_clog (by decide) count)
  rcases hm with heq | hm
  · rw [heq]
    dsimp [height]
    omega
  · have h := hstage _ hm
    omega

open Scheduling.Precedence in
/-- The staged scan has logarithmic span in the library's unit-job scheduling model. -/
theorem prescanRange_span_le (start count : ℕ) (valid : start + count ≤ n) :
    span (prescanRangePrecedes (valid := valid)) (fun _ => 1) ≤
      ((2 * Nat.clog 2 count + 3 : ℕ) : ℕ∞) := by
  let jobs := prescanRangeJobs start count valid
  let rank (j : Fin jobs.length) : Fin (2 * Nat.clog 2 count + 3) :=
    ⟨jobs[j.val].stage, prescanRangeJob_stage_lt j⟩
  have hwf : WellFounded (prescanRangePrecedes (valid := valid)) :=
    InvImage.wf (fun j : Fin jobs.length => jobs[j.val].stage) wellFounded_lt
  obtain ⟨chain, hc, hspan⟩ := exists_chain_sum_eq_span hwf (fun _ => 1)
  have hr : (chain.map rank).IsChain (· < ·) :=
    List.isChain_map_of_isChain rank (fun _ _ h => h) hc
  have hcard := (nodup_of_isChain wellFounded_lt hr).length_le_card
  rw [← hspan]
  exact ENat.natCast_le_natCast.mpr (by simpa using hcard)

open Scheduling.Precedence in
/-- Brent's bound for the staged exclusive scan on a positive number of processors. -/
theorem exists_prescanRange_schedule (start count : ℕ) (valid : start + count ≤ n)
    (processors : ℕ) (hp : 0 < processors) :
    ∃ schedule,
      IsFeasible processors (prescanRangePrecedes (valid := valid)) (fun _ => 1) schedule ∧
      processors * makespan (fun _ => 1) schedule ≤
        2 * (2 * count - 1) + 1 + (processors - 1) * (2 * Nat.clog 2 count + 3) := by
  let jobs := prescanRangeJobs start count valid
  have hwf : WellFounded (prescanRangePrecedes (valid := valid)) :=
    InvImage.wf (fun j : Fin jobs.length => jobs[j.val].stage) wellFounded_lt
  obtain ⟨schedule, feasible, bound⟩ := exists_isFeasible_mul_makespan_le processors hp hwf
  have hspan := prescanRange_span_le start count valid
  have hwork := (prescanRangeJobs_spec start count valid).1
  have h : ((processors * makespan (fun _ => 1) schedule : ℕ) : ℕ∞) ≤
      ((2 * (2 * count - 1) + 1 +
        (processors - 1) * (2 * Nat.clog 2 count + 3) : ℕ) : ℕ∞) := by
    calc
      _ ≤ (Fintype.card (Fin jobs.length) : ℕ∞) +
          ((processors - 1 : ℕ) : ℕ∞) *
            span (prescanRangePrecedes (valid := valid)) (fun _ => 1) := bound
      _ ≤ _ := by
        simp only [jobs, Fintype.card_fin, hwork, Nat.cast_add, Nat.cast_mul]
        gcongr
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hspan
  exact ⟨schedule, feasible, ENat.natCast_le_natCast.mp h⟩

/-- Functional interpretation of the downsweep's write effects. Each branch receives its own
incoming product and emits a partial output. The union is interpreted pointwise. -/
private def PrescanTree.scatter [One α] [Mul α] :
    PrescanTree α n → α → Fin n → Option α
  | .empty, _, _ => none
  | .leaf j _, acc, i => if i = j then some acc else none
  | .node _ left right, acc, i =>
    (right.scatter (acc * left.total) i).or (left.scatter acc i)

private theorem PrescanTree.scatter_getD [One α] [Mul α] (t : PrescanTree α n)
    (acc : α) (out : Vector α n) (i : Fin n) :
    (t.scatter acc i).getD out[i.val] = (t.downsweep acc out)[i.val] := by
  induction t generalizing acc out with
  | empty => rfl
  | leaf j x =>
    by_cases h : i = j
    · subst i
      simp [scatter, downsweep]
    · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [scatter, downsweep, h, Ne.symm hv]
  | node total left right hl hr =>
    simp only [scatter, downsweep, ← hr, ← hl]
    cases right.scatter (acc * left.total) i <;> rfl

/-- The write effects of the two-pass scan, with no effect at indices outside the requested
range. Apply the partial output to an existing array by preserving each unwritten cell. -/
def prescanRangeScatter [Monoid α] (xs : Vector α n) (start count : ℕ)
    (init : α) (valid : start + count ≤ n) : Fin n → Option α :=
  (PrescanTree.upsweep xs start count valid).scatter init

/-- Committing the scan's partial output to the initial array recovers `prescanRange`. -/
theorem prescanRangeScatter_getD [Monoid α] (xs : Vector α n) (start count : ℕ)
    (init : α) (out : Vector α n) (valid : start + count ≤ n) (i : Fin n) :
    (prescanRangeScatter xs start count init valid i).getD out[i.val] =
      (prescanRange xs start count init out valid)[i.val] :=
  PrescanTree.scatter_getD _ _ _ _

private theorem PrescanTree.scatter_isSome_range [Monoid α] (xs : Vector α n)
    (start count : ℕ) (valid : start + count ≤ n) (init : α) (i : Fin n) :
    ((upsweep xs start count valid).scatter init i).isSome ↔
      start ≤ i.val ∧ i.val < start + count := by
  match count with
  | 0 => simp [upsweep, scatter]
  | 1 =>
    rw [upsweep, scatter]
    by_cases h : i = ⟨start, by omega⟩
    · subst i
      simp
    · rw [ite_eq_right h]
      have hv : i.val ≠ start := fun e => h (Fin.ext e)
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      omega
  | count + 2 =>
    let half := (count + 2) / 2
    have hl : start + half ≤ n := by dsimp [half]; omega
    have hr : start + half + (count + 2 - half) ≤ n := by dsimp [half]; omega
    have hleft := scatter_isSome_range xs start half hl init i
    have hright := scatter_isSome_range xs (start + half) (count + 2 - half) hr
      (init * (upsweep xs start half hl).total) i
    rw [upsweep, join, scatter, Option.isSome_or, Bool.or_eq_true]
    rw [show ((upsweep xs start half hl).scatter init i).isSome = true ↔ _
      from hleft]
    rw [show ((upsweep xs (start + half) (count + 2 - half) hr).scatter
      (init * (upsweep xs start half hl).total) i).isSome = true ↔ _ from hright]
    dsimp [half]
    omega
termination_by count
decreasing_by all_goals omega

/-- The partial output is defined exactly at the indices written by the staged jobs. -/
theorem prescanRangeScatter_isSome [Monoid α] (xs : Vector α n) (start count : ℕ)
    (init : α) (valid : start + count ≤ n) (i : Fin n) :
    (prescanRangeScatter xs start count init valid i).isSome ↔
      i.val ∈ (prescanRangeJobs start count valid).filterMap (fun j => j.op.writeIndex) := by
  rw [(prescanRangeJobs_spec start count valid).2, List.mem_range'_1]
  exact PrescanTree.scatter_isSome_range xs start count valid init i

end Cslib.Algorithms.Lean
