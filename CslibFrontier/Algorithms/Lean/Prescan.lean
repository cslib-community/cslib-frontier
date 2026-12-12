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
The staged job generator and the serial evaluator use the same balanced interval split.
Every temporary read in the staged plan has one writer in an earlier stage. The reference
execution starts with an empty store and reads from an immutable input array. Every feasible
unit-job schedule computes the serial scan. Each job is counted as one operation, and the span
bound includes stage barriers. Concurrent machine refinement and costs remain open in #11886.

## Main definitions

* `Cslib.Algorithms.Lean.prescanRange`: exclusive scan into a selected output range.
* `Cslib.Algorithms.Lean.prescan`: exclusive scan of a whole array.
* `Cslib.Algorithms.Lean.prescanRangeJobs`: staged unit jobs of the two sweeps.
* `Cslib.Algorithms.Lean.prescanRangeRun`: synchronous reference execution of a schedule.

## Main results

* `Cslib.Algorithms.Lean.getElem_prescanRange`: ordered prefixes inside the range and unchanged
  output outside it.
* `Cslib.Algorithms.Lean.prescanRange_comm`: scans into disjoint output ranges commute.
* `Cslib.Algorithms.Lean.prescanRangeJobs_spec`: exact unit-job count and output write list.
* `Cslib.Algorithms.Lean.prescanRangeJobs_dataflow`: unique writers and earlier operand producers.
* `Cslib.Algorithms.Lean.exists_prescanRangeJobs_schedule`: Brent's bound for the staged jobs.
* `Cslib.Algorithms.Lean.prescanRangeRun_getD`: the scheduled output agrees with the serial scan.
-/

public section

namespace Cslib.Algorithms.Lean

variable {α : Type*} {n : Nat}

-- Both the serial evaluator and the staged job generator use this interval split.
private def prescanLeftSize (count : ℕ) : ℕ := count / 2

private theorem prescanLeftSize_bounds (count : ℕ) :
    2 * prescanLeftSize count ≤ count ∧ count ≤ 2 * prescanLeftSize count + 1 := by
  unfold prescanLeftSize
  omega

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
    let half := prescanLeftSize (count + 2)
    join (upsweep xs start half (by dsimp [half, prescanLeftSize]; lia))
      (upsweep xs (start + half) (count + 2 - half) (by dsimp [half, prescanLeftSize]; lia))
termination_by count
decreasing_by all_goals dsimp [half, prescanLeftSize]; lia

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

private theorem extract_prod_singleton [Monoid α] (xs : Vector α n) (i : Fin n) :
    (xs.toArray.extract i.val (i.val + 1)).prod = xs[i.val] := by
  rw [Array.extract_succ_right (by omega) (by simp),
    Array.extract_empty_of_stop_le_start le_rfl]
  simp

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
      constructor
      · simpa only [upsweep, total] using (extract_prod_singleton xs ⟨start, by omega⟩).symm
      · intro acc out i hi
        simp only [upsweep, downsweep, Vector.getElem_set]
        by_cases h : start = i
        · subst i
          simp [Array.extract_empty_of_stop_le_start le_rfl]
        · have outside : ¬ (start ≤ i ∧ i < start + 1) := by lia
          rw [ite_eq_right h, ite_eq_right outside]
    | count + 2 =>
      let half := prescanLeftSize (count + 2)
      have hhalf : half < count + 2 := by dsimp [half, prescanLeftSize]; lia
      have hrest : count + 2 - half < count + 2 := by dsimp [half, prescanLeftSize]; lia
      have hend : start + half + (count + 2 - half) = start + (count + 2) := by
        dsimp [half, prescanLeftSize]; lia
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

/-- Symbolic destinations in the staged scan. The input array is immutable and separate. -/
inductive PrescanCell where
  /-- Total of the subtree covering this interval. -/
  | total (start length : ℕ)
  /-- Incoming prefix at this index. -/
  | prefix (index : ℕ)
  /-- Output at this index. -/
  | output (index : ℕ)
  deriving DecidableEq

/-- The cell written by an operation. -/
@[expose] def PrescanOp.target : PrescanOp n → PrescanCell
  | .read i => .total i.val 1
  | .reduce start left right => .total start (left + right)
  | .seed start => .prefix start
  | .advance start left => .prefix (start + left)
  | .write i => .output i.val

/-- The output index of a cell, if it is an output. -/
@[expose] def PrescanCell.outputIndex : PrescanCell → Option ℕ
  | .output i => some i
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
    let half := prescanLeftSize (count + 2)
    let rest := count + 2 - half
    ⟨up, .reduce start half rest⟩ :: ⟨down, .advance start half⟩ ::
      (prescanSweepJobs start half (by dsimp [half, prescanLeftSize]; omega) (up - 1) (down + 1) ++
        prescanSweepJobs (start + half) rest (by dsimp [rest, half, prescanLeftSize]; omega)
          (up - 1) (down + 1))
termination_by count
decreasing_by all_goals dsimp [rest, half, prescanLeftSize]; omega

private theorem prescanSweepJobs_spec (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) (hcount : count ≤ 2 ^ up) :
    let jobs := prescanSweepJobs start count valid up down
    jobs.length = 2 * (2 * count - 1) ∧
      (∀ j ∈ jobs, j.stage < down + up + 1) ∧
      jobs.filterMap (fun j => j.op.target.outputIndex) = List.range' start count := by
  induction up generalizing start count down with
  | zero =>
    have h : count = 0 ∨ count = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hcount
    rcases h with rfl | rfl <;>
      simp [prescanSweepJobs, PrescanOp.target, PrescanCell.outputIndex, List.range']
  | succ up ih =>
    match count with
    | 0 => simp [prescanSweepJobs]
    | 1 => simp [prescanSweepJobs, PrescanOp.target, PrescanCell.outputIndex, List.range']
    | count + 2 =>
      change count + 2 ≤ 2 ^ up * 2 at hcount
      let half := prescanLeftSize (count + 2)
      let rest := count + 2 - half
      have hleft : start + half ≤ n := by dsimp [half, prescanLeftSize]; omega
      have hright : start + half + rest ≤ n := by dsimp [half, rest, prescanLeftSize]; omega
      have hend : half + rest = count + 2 := by dsimp [half, rest, prescanLeftSize]; omega
      obtain ⟨hl, hlStage, hlWrite⟩ :=
        ih start half hleft (down + 1) (by dsimp [half, prescanLeftSize]; omega)
      obtain ⟨hr, hrStage, hrWrite⟩ :=
        ih (start + half) rest hright (down + 1) (by dsimp [half, rest, prescanLeftSize]; omega)
      dsimp only
      rw [prescanSweepJobs]
      change
        (⟨up + 1, .reduce start half rest⟩ :: ⟨down, .advance start half⟩ ::
          (prescanSweepJobs start half hleft up (down + 1) ++
            prescanSweepJobs (start + half) rest hright up (down + 1))).length = _ ∧ _ ∧ _
      simp only [List.length_cons, List.length_append, hl, hr]
      refine ⟨by dsimp [half, rest, prescanLeftSize]; omega, ?_, ?_⟩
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
          List.filterMap (fun j => j.op.target.outputIndex)
            (prescanSweepJobs start half hleft up (down + 1) ++
              prescanSweepJobs (start + half) rest hright up (down + 1)) = _
        rw [List.filterMap_append, hlWrite, hrWrite, List.range'_append_1, hend]

/-- Operands that require a producer job. The input of a leaf read is supplied by the
immutable input array, and the input of a seed is supplied by the caller. -/
@[expose] def PrescanOp.dependencies : PrescanOp n → List PrescanCell
  | .reduce start left right => [.total start left, .total (start + left) right]
  | .advance start left => [.prefix start, .total start left]
  | .write i => [.prefix i.val]
  | _ => []

private def PrescanCell.inSubtree (start count : ℕ) : PrescanCell → Prop
  | .total i len => start ≤ i ∧ 0 < len ∧ i + len ≤ start + count
  | .prefix i => start < i ∧ i < start + count
  | .output i => start ≤ i ∧ i < start + count

private theorem prescanSweepJobs_targets {n : ℕ} (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) :
    let cells := (prescanSweepJobs start count valid up down).map (fun j => j.op.target)
    cells.Nodup ∧ ∀ c ∈ cells, c.inSubtree start count := by
  match count with
  | 0 => simp [prescanSweepJobs]
  | 1 => simp [prescanSweepJobs, PrescanOp.target, PrescanCell.inSubtree]
  | count + 2 =>
    let half := prescanLeftSize (count + 2)
    let rest := count + 2 - half
    have hsplit : 2 * half ≤ count + 2 ∧ count + 2 ≤ 2 * half + 1 := prescanLeftSize_bounds _
    have hleft : start + half ≤ n := by omega
    have hright : start + half + rest ≤ n := by omega
    have hhalf : 0 < half := by omega
    have hrest : 0 < rest := by omega
    have hsum : half + rest = count + 2 := by omega
    let left := (prescanSweepJobs start half hleft (up - 1) (down + 1)).map (fun j => j.op.target)
    let right := (prescanSweepJobs (start + half) rest hright (up - 1) (down + 1)).map
      (fun j => j.op.target)
    obtain ⟨hl, hlmem⟩ := prescanSweepJobs_targets start half hleft (up - 1) (down + 1)
    obtain ⟨hr, hrmem⟩ :=
      prescanSweepJobs_targets (start + half) rest hright (up - 1) (down + 1)
    let root := PrescanCell.total start (count + 2)
    let turn := PrescanCell.prefix (start + half)
    let targets := root :: turn :: (left ++ right)
    have htargets :
        (prescanSweepJobs start (count + 2) valid up down).map (fun j => j.op.target) =
          targets := by
      rw [prescanSweepJobs]
      simp only [List.map_cons, List.map_append, PrescanOp.target]
      change PrescanCell.total start (half + rest) :: turn :: (left ++ right) = targets
      rw [hsum]
    have hroot : root ∉ turn :: (left ++ right) := by
      simp only [List.mem_cons, List.mem_append, not_or]
      refine ⟨by simp [root, turn], ?_, ?_⟩
      · intro hm
        have h := hlmem _ hm
        simp only [root, PrescanCell.inSubtree] at h
        omega
      · intro hm
        have h := hrmem _ hm
        simp only [root, PrescanCell.inSubtree] at h
        omega
    have hturn : turn ∉ left ++ right := by
      simp only [List.mem_append, not_or]
      exact ⟨fun hm => (Nat.lt_irrefl _) (hlmem _ hm).2,
        fun hm => (Nat.lt_irrefl _) (hrmem _ hm).1⟩
    have hsep : ∀ l ∈ left, ∀ r ∈ right, l ≠ r := by
      intro l hL r hR heq
      subst r
      have hL := hlmem _ hL
      have hR := hrmem _ hR
      cases l <;> simp only [PrescanCell.inSubtree] at hL hR <;> omega
    dsimp only
    rw [htargets]
    refine ⟨List.nodup_cons.mpr ⟨hroot, List.nodup_cons.mpr
      ⟨hturn, List.nodup_append.mpr ⟨hl, hr, hsep⟩⟩⟩, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [root, PrescanCell.inSubtree]
    rcases List.mem_cons.mp hc with rfl | hc
    · change start < start + half ∧ start + half < start + (count + 2)
      omega
    rcases List.mem_append.mp hc with hc | hc
    · have h := hlmem _ hc
      cases c <;> simp only [PrescanCell.inSubtree] at h ⊢ <;> omega
    · have h := hrmem _ hc
      cases c <;> simp only [PrescanCell.inSubtree] at h ⊢ <;> omega
termination_by count
decreasing_by all_goals dsimp [half, rest, prescanLeftSize]; omega

private theorem prescanSweepJobs_total {n : ℕ} (start count : ℕ) (valid : start + count ≤ n)
    (up down : ℕ) (hp : 0 < count) :
    ∃ j ∈ prescanSweepJobs start count valid up down,
      j.op.target = .total start count ∧ j.stage = up := by
  match count with
  | 0 => omega
  | 1 =>
    rw [prescanSweepJobs]
    exact ⟨_, List.mem_cons_self, rfl, rfl⟩
  | count + 2 =>
    let half := prescanLeftSize (count + 2)
    have hsum : half + (count + 2 - half) = count + 2 := by
      dsimp [half, prescanLeftSize]
      omega
    rw [prescanSweepJobs]
    refine ⟨_, List.mem_cons_self, ?_, rfl⟩
    exact congrArg (PrescanCell.total start) hsum

private theorem prescanSweepJobs_dependencies {n : ℕ} (start count : ℕ)
    (valid : start + count ≤ n) (up down : ℕ) (horder : up < down) (hcount : count ≤ 2 ^ up)
    (job : PrescanJob n) (hj : job ∈ prescanSweepJobs start count valid up down)
    (cell : PrescanCell) (hc : cell ∈ job.op.dependencies) :
    (cell = .prefix start ∧ down ≤ job.stage) ∨
      ∃ writer ∈ prescanSweepJobs start count valid up down,
        writer.op.target = cell ∧ writer.stage < job.stage := by
  match count with
  | 0 => simp [prescanSweepJobs] at hj
  | 1 =>
    rw [prescanSweepJobs] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simp [PrescanOp.dependencies] at hc
    · obtain rfl := List.mem_singleton.mp hj
      exact Or.inl ⟨List.mem_singleton.mp hc, le_rfl⟩
  | count + 2 =>
    let half := prescanLeftSize (count + 2)
    let rest := count + 2 - half
    have hsplit : 2 * half ≤ count + 2 ∧ count + 2 ≤ 2 * half + 1 := prescanLeftSize_bounds _
    have hleft : start + half ≤ n := by omega
    have hright : start + half + rest ≤ n := by omega
    have hzero : 0 < up := by
      by_contra h
      have h' : up = 0 := by omega
      simp [h'] at hcount
    have hpower : count + 2 ≤ 2 ^ (up - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hzero]
      exact hcount
    let left := prescanSweepJobs start half hleft (up - 1) (down + 1)
    let right := prescanSweepJobs (start + half) rest hright (up - 1) (down + 1)
    let reduce : PrescanJob n := ⟨up, .reduce start half rest⟩
    let advance : PrescanJob n := ⟨down, .advance start half⟩
    have heq : prescanSweepJobs start (count + 2) valid up down =
        reduce :: advance :: (left ++ right) := by rw [prescanSweepJobs]
    rw [heq] at hj ⊢
    have lmem {j} (h : j ∈ left) : j ∈ reduce :: advance :: (left ++ right) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have rmem {j} (h : j ∈ right) : j ∈ reduce :: advance :: (left ++ right) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    obtain ⟨rootL, hL, htL, hsL⟩ := prescanSweepJobs_total start half hleft (up - 1) (down + 1)
      (by omega)
    obtain ⟨rootR, hR, htR, hsR⟩ := prescanSweepJobs_total (start + half) rest hright
      (up - 1) (down + 1) (by omega)
    simp only [List.mem_cons, List.mem_append] at hj
    rcases hj with rfl | rfl | hj | hj
    · change cell ∈ [PrescanCell.total start half, .total (start + half) rest] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr ⟨rootL, lmem hL, htL, by change rootL.stage < up; omega⟩
      obtain rfl := List.mem_singleton.mp hc
      exact Or.inr ⟨rootR, rmem hR, htR, by change rootR.stage < up; omega⟩
    · change cell ∈ [PrescanCell.prefix start, .total start half] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl ⟨rfl, le_rfl⟩
      obtain rfl := List.mem_singleton.mp hc
      exact Or.inr ⟨rootL, lmem hL, htL, by change rootL.stage < down; omega⟩
    · rcases prescanSweepJobs_dependencies start half hleft (up - 1) (down + 1)
        (by omega) (by omega) job hj cell hc with h | h
      · exact Or.inl ⟨h.1, by have := h.2; omega⟩
      · obtain ⟨writer, hm, hw⟩ := h
        exact Or.inr ⟨writer, lmem hm, hw⟩
    · rcases prescanSweepJobs_dependencies (start + half) rest hright (up - 1) (down + 1)
        (by omega) (by omega) job hj cell hc with h | h
      · exact Or.inr ⟨advance, List.mem_cons_of_mem _ List.mem_cons_self, h.1.symm,
          by change down < job.stage; have := h.2; omega⟩
      · obtain ⟨writer, hm, hw⟩ := h
        exact Or.inr ⟨writer, rmem hm, hw⟩
termination_by count
decreasing_by all_goals dsimp [half, rest, prescanLeftSize]; omega

/-- Unit operation occurrences in a balanced exclusive scan. Earlier stages are prerequisites.
The list supplies identifiers for scheduling and its order does not prescribe execution order. -/
def prescanRangeJobs (start count : ℕ) (valid : start + count ≤ n) : List (PrescanJob n) :=
  let height := Nat.clog 2 count
  if count = 0 then []
  else ⟨height + 1, .seed start⟩ :: prescanSweepJobs start count valid height (height + 2)

/-- Precedence between two unit jobs of the staged scan. -/
@[expose] def prescanRangePrecedes {start count : ℕ} {valid : start + count ≤ n}
    (left right : Fin (prescanRangeJobs start count valid).length) : Prop :=
  (prescanRangeJobs start count valid)[left.val].stage <
    (prescanRangeJobs start count valid)[right.val].stage

private theorem prescanRangeJobs_nonempty (start count : ℕ) (valid : start + count ≤ n)
    (hn : count ≠ 0) :
    let height := Nat.clog 2 count
    prescanRangeJobs start count valid =
      ⟨height + 1, .seed start⟩ :: prescanSweepJobs start count valid height (height + 2) := by
  simp [prescanRangeJobs, hn]

/-- Each cell written by the staged scan has a single producer, and every temporary operand
is produced by a prerequisite of the job that reads it. -/
theorem prescanRangeJobs_dataflow (start count : ℕ) (valid : start + count ≤ n) :
    let jobs := prescanRangeJobs start count valid
    (jobs.map (fun j => j.op.target)).Nodup ∧
      ∀ (reader : Fin jobs.length) (cell : PrescanCell),
        cell ∈ jobs[reader.val].op.dependencies →
          ∃ writer : Fin jobs.length, jobs[writer.val].op.target = cell ∧
            prescanRangePrecedes (valid := valid) writer reader := by
  by_cases hn : count = 0
  · subst count
    simp [prescanRangeJobs]
  let height := Nat.clog 2 count
  let seed : PrescanJob n := ⟨height + 1, .seed start⟩
  let sweep := prescanSweepJobs start count valid height (height + 2)
  let jobs := prescanRangeJobs start count valid
  have heq : jobs = seed :: sweep := prescanRangeJobs_nonempty start count valid hn
  obtain ⟨hnd, hinside⟩ := prescanSweepJobs_targets start count valid height (height + 2)
  have hseed : seed.op.target ∉ sweep.map (fun j => j.op.target) := by
    intro h
    have h := hinside _ h
    exact (Nat.lt_irrefl start) h.1
  refine ⟨by change (jobs.map (fun j => j.op.target)).Nodup
             rw [heq, List.map_cons, List.nodup_cons]
             exact ⟨hseed, hnd⟩, ?_⟩
  intro reader cell hc
  let job := jobs[reader.val]
  have hmem : job ∈ seed :: sweep := by
    rw [← heq]
    exact List.getElem_mem reader.isLt
  rcases List.mem_cons.mp hmem with h | h
  · have hc' : cell ∈ seed.op.dependencies := h ▸ hc
    simp [seed, PrescanOp.dependencies] at hc'
  · have supply (writer : PrescanJob n) (hw : writer ∈ seed :: sweep)
        (ht : writer.op.target = cell) (hs : writer.stage < job.stage) :
        ∃ i : Fin jobs.length, jobs[i.val].op.target = cell ∧
          prescanRangePrecedes (valid := valid) i reader := by
      rw [← heq] at hw
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
      exact ⟨⟨i, hi⟩, by rw [he]; exact ht,
        by change jobs[i].stage < job.stage; rw [he]; exact hs⟩
    rcases prescanSweepJobs_dependencies start count valid height (height + 2)
      (by omega) (Nat.le_pow_clog (by decide) count) job h cell hc with hprefix | hw
    · refine supply seed List.mem_cons_self hprefix.1.symm ?_
      change height + 1 < job.stage
      have := hprefix.2
      omega
    · obtain ⟨w, hw, ht, hs⟩ := hw
      exact supply w (List.mem_cons_of_mem _ hw) ht hs

/-- The staged scan's total job count, and its output write indices in increasing order.
For the empty range, natural-number subtraction makes the count zero. -/
theorem prescanRangeJobs_spec (start count : ℕ) (valid : start + count ≤ n) :
    let jobs := prescanRangeJobs start count valid
    jobs.length = 4 * count - 1 ∧
      jobs.filterMap (fun j => j.op.target.outputIndex) = List.range' start count := by
  by_cases hn : count = 0
  · subst count
    simp [prescanRangeJobs]
  obtain ⟨hcount, _, hwrites⟩ := prescanSweepJobs_spec start count valid (Nat.clog 2 count)
    (Nat.clog 2 count + 2) (Nat.le_pow_clog (by decide) count)
  dsimp only
  rw [prescanRangeJobs_nonempty start count valid hn]
  refine ⟨?_, hwrites⟩
  rw [List.length_cons, hcount]
  omega

private theorem prescanRangeJob_stage_lt {start count : ℕ} {valid : start + count ≤ n}
    (j : Fin (prescanRangeJobs start count valid).length) :
    (prescanRangeJobs start count valid)[j.val].stage < 2 * Nat.clog 2 count + 3 := by
  by_cases hn : count = 0
  · subst count
    have h := j.isLt
    simp [prescanRangeJobs] at h
  let height := Nat.clog 2 count
  have hm : (prescanRangeJobs start count valid)[j.val] = ⟨height + 1, .seed start⟩ ∨
      (prescanRangeJobs start count valid)[j.val] ∈
        prescanSweepJobs start count valid height (height + 2) :=
    List.mem_cons.mp (by
      rw [← prescanRangeJobs_nonempty start count valid hn]
      exact List.getElem_mem j.isLt)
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
theorem prescanRangeJobs_span_le (start count : ℕ) (valid : start + count ≤ n) :
    span (prescanRangePrecedes (valid := valid)) (fun _ => 1) ≤
      ((2 * Nat.clog 2 count + 3 : ℕ) : ℕ∞) := by
  let jobs := prescanRangeJobs start count valid
  let rank (j : Fin jobs.length) : Fin (2 * Nat.clog 2 count + 3) :=
    ⟨jobs[j.val].stage, prescanRangeJob_stage_lt j⟩
  exact span_unit_le_of_rank rank (fun _ _ h => h)

open Scheduling.Precedence in
/-- Brent's bound for the staged exclusive scan on a positive number of processors. -/
theorem exists_prescanRangeJobs_schedule (start count : ℕ) (valid : start + count ≤ n)
    (processors : ℕ) (hp : 0 < processors) :
    ∃ schedule,
      IsFeasible processors (prescanRangePrecedes (valid := valid)) (fun _ => 1) schedule ∧
      processors * makespan (fun _ => 1) schedule ≤
        4 * count - 1 + (processors - 1) * (2 * Nat.clog 2 count + 3) := by
  let jobs := prescanRangeJobs start count valid
  have hwf : WellFounded (prescanRangePrecedes (valid := valid)) :=
    InvImage.wf (fun j : Fin jobs.length => jobs[j.val].stage) wellFounded_lt
  obtain ⟨schedule, feasible, bound⟩ := exists_isFeasible_mul_makespan_le processors hp hwf
  have hspan := prescanRangeJobs_span_le start count valid
  have hwork := (prescanRangeJobs_spec start count valid).1
  have h : ((processors * makespan (fun _ => 1) schedule : ℕ) : ℕ∞) ≤
      ((4 * count - 1 +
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

/-- Compute one operation's value from the immutable input, initial prefix and current store.
A read from an unwritten temporary cell returns `none`. -/
@[expose] def PrescanOp.eval [Mul α] (op : PrescanOp n) (xs : Vector α n) (init : α)
    (store : PrescanCell → Option α) : Option α :=
  match op with
  | .read i => some xs[i.val]
  | .reduce start left right => do
    let x ← store (.total start left)
    let y ← store (.total (start + left) right)
    pure (x * y)
  | .seed _ => some init
  | .advance start left => do
    let acc ← store (.prefix start)
    let x ← store (.total start left)
    pure (acc * x)
  | .write i => store (.prefix i.val)

private theorem PrescanOp.eval_congr [Mul α] (op : PrescanOp n) (xs : Vector α n)
    (init : α) {a b : PrescanCell → Option α} (h : ∀ c ∈ op.dependencies, a c = b c) :
    op.eval xs init a = op.eval xs init b := by
  cases op <;> simp_all [PrescanOp.eval, PrescanOp.dependencies]

private def prescanCellValue [Monoid α] (xs : Vector α n) (base : ℕ) (init : α) :
    PrescanCell → α
  | .total start count => (xs.toArray.extract start (start + count)).prod
  | .prefix i | .output i => init * (xs.toArray.extract base i).prod

-- All operands use the original scan start, even inside a right subtree.
private theorem prescanSweepJobs_eval [Monoid α] (xs : Vector α n) (base start count : ℕ)
    (valid : start + count ≤ n) (hbase : base ≤ start) (up down : ℕ) (j : PrescanJob n)
    (hj : j ∈ prescanSweepJobs start count valid up down) (init : α) :
    j.op.eval xs init (some ∘ prescanCellValue xs base init) =
      some (prescanCellValue xs base init j.op.target) := by
  match count with
  | 0 => simp [prescanSweepJobs] at hj
  | 1 =>
    rw [prescanSweepJobs] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact congrArg some (extract_prod_singleton xs ⟨start, by omega⟩).symm
    · obtain rfl := List.mem_singleton.mp hj
      rfl
  | count + 2 =>
    let half := prescanLeftSize (count + 2)
    let rest := count + 2 - half
    have hsplit := prescanLeftSize_bounds (count + 2)
    change 2 * half ≤ count + 2 ∧ count + 2 ≤ 2 * half + 1 at hsplit
    have hl : start + half ≤ n := by omega
    have hr : start + half + rest ≤ n := by omega
    rw [prescanSweepJobs] at hj
    change j ∈ ⟨up, .reduce start half rest⟩ :: ⟨down, .advance start half⟩ ::
      (prescanSweepJobs start half hl (up - 1) (down + 1) ++
        prescanSweepJobs (start + half) rest hr (up - 1) (down + 1)) at hj
    simp only [List.mem_cons, List.mem_append] at hj
    rcases hj with rfl | rfl | hj | hj
    · have hs : start + (half + rest) = start + half + rest := by omega
      simp [PrescanOp.eval, PrescanOp.target, prescanCellValue, hs,
        extract_prod_split xs.toArray (Nat.le_add_right start half)
          (Nat.le_add_right (start + half) rest)]
    · simp [PrescanOp.eval, PrescanOp.target, prescanCellValue,
        extract_prod_split xs.toArray hbase (Nat.le_add_right start half), mul_assoc]
    · exact prescanSweepJobs_eval xs base start half hl hbase (up - 1) (down + 1) j hj init
    · exact prescanSweepJobs_eval xs base (start + half) rest hr (by omega)
        (up - 1) (down + 1) j hj init
termination_by count
decreasing_by all_goals dsimp [half, rest, prescanLeftSize]; omega

private theorem prescanRangeJobs_eval [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) (j : PrescanJob n)
    (hj : j ∈ prescanRangeJobs start count valid) :
    j.op.eval xs init (some ∘ prescanCellValue xs start init) =
      some (prescanCellValue xs start init j.op.target) := by
  by_cases hn : count = 0
  · simp [prescanRangeJobs, hn] at hj
  rw [prescanRangeJobs_nonempty start count valid hn] at hj
  rcases List.mem_cons.mp hj with rfl | hj
  · simp [PrescanOp.eval, PrescanOp.target, prescanCellValue,
      Array.extract_empty_of_stop_le_start le_rfl]
  · exact prescanSweepJobs_eval xs start start count valid le_rfl _ _ j hj init

/-- Store after `time` unit slots of the given schedule. Jobs in a slot read the store from
the start of that slot. Cells start unwritten. The per-cell lookup describes the slot's
writes and serves as a reference semantics for the unit-job model. -/
def prescanRangeRun [Mul α] (xs : Vector α n) (start count : ℕ) (valid : start + count ≤ n)
    (init : α) (schedule : Fin (prescanRangeJobs start count valid).length → ℕ) :
    ℕ → PrescanCell → Option α
  | 0 => fun _ => none
  | time + 1 => fun cell =>
    let jobs := prescanRangeJobs start count valid
    let store := prescanRangeRun xs start count valid init schedule time
    match (List.finRange jobs.length).find? (fun j =>
        decide (schedule j = time ∧ jobs[j.val].op.target = cell)) with
    | some j => jobs[j.val].op.eval xs init store
    | none => store cell

open Scheduling.Precedence in
private theorem prescanRangeRun_spec [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangePrecedes (valid := valid)) (fun _ => 1) schedule)
    (time : ℕ) (cell : PrescanCell) :
    let jobs := prescanRangeJobs start count valid
    prescanRangeRun xs start count valid init schedule time cell =
      if ∃ j : Fin jobs.length, schedule j < time ∧ jobs[j.val].op.target = cell then
        some (prescanCellValue xs start init cell) else none := by
  classical
  let jobs := prescanRangeJobs start count valid
  induction time generalizing cell with
  | zero => simp [prescanRangeRun]
  | succ time ih =>
    dsimp only
    rw [prescanRangeRun]
    let writer? := (List.finRange jobs.length).find? (fun j =>
      decide (schedule j = time ∧ jobs[j.val].op.target = cell))
    change (match writer? with
      | some j =>
        jobs[j.val].op.eval xs init (prescanRangeRun xs start count valid init schedule time)
      | none => prescanRangeRun xs start count valid init schedule time cell) = _
    cases hfind : writer? with
    | none =>
      have hmiss := List.find?_eq_none.mp hfind
      have hiff : (∃ j : Fin jobs.length, schedule j < time + 1 ∧
          jobs[j.val].op.target = cell) ↔
          (∃ j : Fin jobs.length, schedule j < time ∧ jobs[j.val].op.target = cell) := by
        constructor
        · rintro ⟨j, hj, ht⟩
          have hne : schedule j ≠ time :=
            fun h => hmiss j (List.mem_finRange j) (decide_eq_true ⟨h, ht⟩)
          exact ⟨j, by omega, ht⟩
        · rintro ⟨j, hj, ht⟩
          exact ⟨j, by omega, ht⟩
      dsimp only
      simp only [jobs] at hiff
      simpa only [hiff] using ih cell
    | some j =>
      have hwriter := List.find?_some hfind
      have ⟨hj, ht⟩ : schedule j = time ∧ jobs[j.val].op.target = cell :=
        of_decide_eq_true hwriter
      dsimp only
      rw [ite_eq_left ⟨j, by omega, ht⟩, ← ht]
      have hready := (prescanRangeJobs_dataflow start count valid).2
      refine (PrescanOp.eval_congr _ _ _ fun c hc => ?_).trans
        (prescanRangeJobs_eval xs start count valid init _ (List.getElem_mem j.isLt))
      obtain ⟨writer, hw, hp⟩ := hready j c hc
      have htime : schedule writer < time := by have := hf.prec_le writer j hp; omega
      rw [ih, ite_eq_left ⟨writer, htime, hw⟩]
      rfl

open Scheduling.Precedence in
/-- At the end of any feasible unit-job schedule, the partial output contains the exclusive
prefix product at each selected index. Every output outside the selected range is unwritten. -/
theorem prescanRangeRun_output [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangePrecedes (valid := valid)) (fun _ => 1) schedule)
    (i : Fin n) :
    prescanRangeRun xs start count valid init schedule (makespan (fun _ => 1) schedule)
        (.output i.val) =
      if start ≤ i.val ∧ i.val < start + count then
        some (init * (xs.toArray.extract start i.val).prod) else none := by
  classical
  let jobs := prescanRangeJobs start count valid
  have hout (c : PrescanCell) : c.outputIndex = some i.val ↔ c = .output i.val := by
    cases c <;> simp [PrescanCell.outputIndex]
  have hwrites : (∃ j : Fin jobs.length, jobs[j.val].op.target = .output i.val) ↔
      i.val ∈ jobs.filterMap (fun j => j.op.target.outputIndex) := by
    simp only [List.mem_filterMap, List.exists_mem_iff_get, List.get_eq_getElem, hout]
  have htime (j : Fin jobs.length) : schedule j < makespan (fun _ => 1) schedule :=
    le_makespan (fun _ => 1) schedule j
  have hrange : jobs.filterMap (fun j => j.op.target.outputIndex) = List.range' start count :=
    (prescanRangeJobs_spec start count valid).2
  rw [prescanRangeRun_spec xs start count valid init hf]
  change (if ∃ j : Fin jobs.length, schedule j < makespan (fun _ => 1) schedule ∧
    jobs[j.val].op.target = .output i.val then some (prescanCellValue xs start init (.output i.val))
    else none) = _
  simp only [htime, true_and, hwrites, hrange, List.mem_range'_1, prescanCellValue]

open Scheduling.Precedence in
/-- Committing the scheduled jobs' partial output to the initial array recovers the serial
exclusive scan, for every feasible schedule of the same jobs. -/
theorem prescanRangeRun_getD [Monoid α] (xs out : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) (init : α) {processors : ℕ}
    {schedule : Fin (prescanRangeJobs start count valid).length → ℕ}
    (hf : IsFeasible processors (prescanRangePrecedes (valid := valid)) (fun _ => 1) schedule)
    (i : Fin n) :
    (prescanRangeRun xs start count valid init schedule (makespan (fun _ => 1) schedule)
        (.output i.val)).getD out[i.val] = (prescanRange xs start count init out valid)[i.val] := by
  rw [prescanRangeRun_output xs start count valid init hf, getElem_prescanRange]
  split <;> rfl

end Cslib.Algorithms.Lean
