/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Basic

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
The dependency graph runs the upsweep children in parallel before combining their totals.
After the root prefix is seeded, the left downsweep and the right prefix multiplication can
start together. Leaves emit disjoint writes. The analysis charges one operation per input read,
output write, multiplication and root seed. It models already allocated arrays and unit-cost
monoid multiplication.

## Main definitions

* `Cslib.Algorithms.Lean.prescanRange`: exclusive scan into a selected output range.
* `Cslib.Algorithms.Lean.prescan`: exclusive scan of a whole array.
* `Cslib.Algorithms.Lean.prescanRangeGraph`: series-parallel graph of the two sweeps.

## Main results

* `Cslib.Algorithms.Lean.getElem_prescanRange`: ordered prefixes inside the range and unchanged
  output outside it.
* `Cslib.Algorithms.Lean.prescanRange_comm`: scans into disjoint output ranges commute.
* `Cslib.Algorithms.Lean.prescanRangeGraph_spec`: exact work, logarithmic span, and disjoint
  parallel writes within the selected interval.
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
          simp [h, outside]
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

/-! ## Dependency graph of the two sweeps -/

/-- Series-parallel graph of the unit operations of an indexed prescan. A sequential composition
joins the predecessor subgraph before starting the successor. Parallel composition orders neither
subgraph before the other. Reads are from the immutable input, and writes target the output. -/
inductive PrescanGraph (n : ℕ) where
  | empty
  | read (index : Fin n)
  | write (index : Fin n)
  | multiply
  | seed
  | seq (first next : PrescanGraph n)
  | par (left right : PrescanGraph n)

/-- Number of unit operations in the graph. -/
def PrescanGraph.work : PrescanGraph n → ℕ
  | .empty => 0
  | .seq left right | .par left right => left.work + right.work
  | _ => 1

/-- Length of a critical path, with a unit cost for each atomic operation. -/
def PrescanGraph.span : PrescanGraph n → ℕ
  | .empty => 0
  | .seq first next => first.span + next.span
  | .par left right => max left.span right.span
  | _ => 1

/-- Indices written in the output array. -/
def PrescanGraph.writes : PrescanGraph n → Set ℕ
  | .write i => {i.val}
  | .seq first next | .par first next => first.writes ∪ next.writes
  | _ => ∅

/-- Every pair of unordered writes in the graph targets distinct output indices. -/
def PrescanGraph.DisjointWrites : PrescanGraph n → Prop
  | .seq first next => first.DisjointWrites ∧ next.DisjointWrites
  | .par left right =>
      left.DisjointWrites ∧ right.DisjointWrites ∧ Disjoint left.writes right.writes
  | _ => True

private def PrescanTree.upGraph : PrescanTree α n → PrescanGraph n
  | .empty => .empty
  | .leaf i _ => .read i
  | .node _ left right => .seq (.par left.upGraph right.upGraph) .multiply

private def PrescanTree.downGraph : PrescanTree α n → PrescanGraph n
  | .empty => .empty
  | .leaf i _ => .write i
  | .node _ left right => .par left.downGraph (.seq .multiply right.downGraph)

private theorem PrescanTree.upGraph_writes (t : PrescanTree α n) : t.upGraph.writes = ∅ := by
  induction t with
  | empty => rfl
  | leaf => rfl
  | node _ _ _ hl hr => simp [upGraph, PrescanGraph.writes, hl, hr]

private theorem PrescanTree.upGraph_disjoint (t : PrescanTree α n) :
    t.upGraph.DisjointWrites := by
  induction t with
  | empty => trivial
  | leaf => trivial
  | node _ l r hl hr =>
    simp [upGraph, PrescanGraph.DisjointWrites, upGraph_writes, hl, hr]

private theorem PrescanTree.downGraph_range [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) :
    let graph := (upsweep xs start count valid).downGraph
    graph.DisjointWrites ∧ graph.writes ⊆ Set.Ico start (start + count) := by
  cases count with
  | zero => simp [upsweep, downGraph, PrescanGraph.writes, PrescanGraph.DisjointWrites]
  | succ count =>
    cases count with
    | zero =>
      simp [upsweep, downGraph, PrescanGraph.writes, PrescanGraph.DisjointWrites]
    | succ count =>
      let half := (count + 2) / 2
      have hleft : start + half ≤ n := by dsimp [half]; omega
      have hright : start + half + (count + 2 - half) ≤ n := by dsimp [half]; omega
      have hl := downGraph_range xs start half hleft
      have hr := downGraph_range xs (start + half) (count + 2 - half) hright
      dsimp only at hl hr ⊢
      rw [upsweep]
      simp only [join, downGraph, PrescanGraph.DisjointWrites, PrescanGraph.writes,
        Set.empty_union, true_and]
      refine ⟨⟨hl.1, hr.1, Set.disjoint_left.mpr ?_⟩, ?_⟩
      · intro i hil hir
        exact (Nat.not_lt_of_ge (hr.2 hir).1) (hl.2 hil).2
      · intro i hi
        rcases hi with hi | hi
        · have h := hl.2 hi
          exact ⟨h.1, by have := h.2; dsimp [half] at *; omega⟩
        · have h := hr.2 hi
          exact ⟨by have := h.1; omega, by have := h.2; dsimp [half] at *; omega⟩
termination_by count
decreasing_by all_goals omega

private theorem PrescanTree.graph_bounds [Monoid α] (xs : Vector α n) (start count k : ℕ)
    (valid : start + count ≤ n) (hk : count ≤ 2 ^ k) :
    let tree := upsweep xs start count valid
    tree.upGraph.work = 2 * count - 1 ∧ tree.downGraph.work = 2 * count - 1 ∧
    tree.upGraph.span ≤ k + 1 ∧ tree.downGraph.span ≤ k + 1 := by
  induction k generalizing start count with
  | zero =>
    have h : count = 0 ∨ count = 1 := by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp hk)
    rcases h with rfl | rfl <;>
      simp [upsweep, upGraph, downGraph, PrescanGraph.work, PrescanGraph.span]
  | succ k ih =>
    cases count with
    | zero => simp [upsweep, upGraph, downGraph, PrescanGraph.work, PrescanGraph.span]
    | succ count =>
      cases count with
      | zero => simp [upsweep, upGraph, downGraph, PrescanGraph.work, PrescanGraph.span]
      | succ count =>
        change count + 2 ≤ 2 ^ k * 2 at hk
        let half := (count + 2) / 2
        have hleft : start + half ≤ n := by dsimp [half]; omega
        have hright : start + half + (count + 2 - half) ≤ n := by dsimp [half]; omega
        obtain ⟨hlu, hld, hlsu, hlsd⟩ := ih start half hleft (by dsimp [half]; omega)
        obtain ⟨hru, hrd, hrsu, hrsd⟩ :=
          ih (start + half) (count + 2 - half) hright (by dsimp [half]; omega)
        dsimp [half] at hlu hld hru hrd hlsu hlsd hrsu hrsd
        dsimp only
        rw [upsweep]
        simp only [join, upGraph, downGraph, PrescanGraph.work, PrescanGraph.span,
          hlu, hld, hru, hrd, max_le_iff]
        constructor
        · omega
        constructor
        · omega
        constructor <;> omega

/-- The two-sweep dependency graph of `prescanRange`, with a unit operation to seed the root
prefix. The balanced interval split uses no padding. The graph describes the algorithm's
dependencies on already allocated arrays, with unit-cost reads, writes and monoid multiplication. -/
def prescanRangeGraph [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) : PrescanGraph n :=
  let tree := PrescanTree.upsweep xs start count valid
  .seq tree.upGraph (.seq .seed tree.downGraph)

/-- The ordered prescan plan has linear work, logarithmic span and disjoint parallel output
writes confined to the requested interval. -/
theorem prescanRangeGraph_spec [Monoid α] (xs : Vector α n) (start count : ℕ)
    (valid : start + count ≤ n) :
    let graph := prescanRangeGraph xs start count valid
    graph.work = 2 * (2 * count - 1) + 1 ∧ graph.span ≤ 2 * Nat.clog 2 count + 3 ∧
    graph.DisjointWrites ∧ graph.writes ⊆ Set.Ico start (start + count) := by
  have h := PrescanTree.graph_bounds xs start count (Nat.clog 2 count) valid
    (Nat.le_pow_clog (by decide) count)
  have hw := PrescanTree.downGraph_range xs start count valid
  dsimp only at h hw
  simp only [prescanRangeGraph, PrescanGraph.work, PrescanGraph.span, PrescanGraph.writes,
    PrescanGraph.DisjointWrites, PrescanTree.upGraph_writes, PrescanTree.upGraph_disjoint,
    Set.empty_union, h.1, h.2.1, hw.1, hw.2, and_true]
  omega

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

private theorem PrescanTree.scatter_isSome [One α] [Mul α] (t : PrescanTree α n)
    (acc : α) (i : Fin n) : (t.scatter acc i).isSome ↔ i.val ∈ t.downGraph.writes := by
  induction t generalizing acc with
  | empty => simp [scatter, downGraph, PrescanGraph.writes]
  | leaf j x =>
    by_cases h : i = j
    · subst i
      simp [scatter, downGraph, PrescanGraph.writes]
    · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
      simp [scatter, downGraph, PrescanGraph.writes, h, hv]
  | node total left right hl hr =>
    rw [scatter, downGraph]
    simp only [PrescanGraph.writes, Set.empty_union, Set.mem_union, Option.isSome_or,
      Bool.or_eq_true, hl, hr, or_comm]

/-- The write effects of the two-pass scan, with no effect at indices outside the requested
range. Apply the partial output to an existing array by preserving each unwritten cell. -/
def prescanRangeScatter [Monoid α] (xs : Vector α n) (start count : ℕ)
    (init : α) (valid : start + count ≤ n) : Fin n → Option α :=
  (PrescanTree.upsweep xs start count valid).scatter init

/-- Committing the scan's partial output to the initial array recovers `prescanRange`.
The disjoint writes of the graph allow the branches' effects to be joined in parallel. -/
theorem prescanRangeScatter_getD [Monoid α] (xs : Vector α n) (start count : ℕ)
    (init : α) (out : Vector α n) (valid : start + count ≤ n) (i : Fin n) :
    (prescanRangeScatter xs start count init valid i).getD out[i.val] =
      (prescanRange xs start count init out valid)[i.val] :=
  PrescanTree.scatter_getD _ _ _ _

/-- The graph's write footprint is exactly the set of cells with a scan effect. -/
theorem prescanRangeScatter_isSome [Monoid α] (xs : Vector α n) (start count : ℕ)
    (init : α) (valid : start + count ≤ n) (i : Fin n) :
    (prescanRangeScatter xs start count init valid i).isSome ↔
      i.val ∈ (prescanRangeGraph xs start count valid).writes := by
  simpa only [prescanRangeScatter, prescanRangeGraph, PrescanGraph.writes,
    PrescanTree.upGraph_writes, Set.empty_union] using
    (PrescanTree.upsweep xs start count valid).scatter_isSome init i

end Cslib.Algorithms.Lean
