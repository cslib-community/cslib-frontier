/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.LiuTarjanProposals
import CslibFrontier.Computability.PRAM.Loop
import CslibFrontier.Computability.PRAM.BlockWrite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.PRAM.IndexedRead

/-!
# Shared-memory implementation of Liu–Tarjan S

The implementation saves the old representative links, resets parents to
identity, and evaluates successive hook-and-flatten rounds. Each round
scatters proposal minima and makes a fixed number of shortcuts, the
ceiling of the binary logarithm of the vertex count.
The outer loop tests whether any edge still crosses between labels, initially
and after each round. This lets the program stop as soon as every component
has one label, without running a final round to detect unchanged parents.

The scatter operation determines the write rule. Minimum arbitration
publishes directly from the proposal array.

## Main results

* `Workspace.program_spec` gives flat component labels. For `n > 0` vertices,
  *e* extra edge slots and largest component diameter *d* including the old
  links, the cost uses at most `min (2 * Nat.clog 2 n) d` rounds.
  With `MinimumScatter.Backend.crcw`, `L = 1 + log(n + e + 1)` and
  `R = 1 + min(d, log(n + 1))`, this gives `O(R L)` steps, `O(R (n + e + 1) L)`
  work and `O(n + e)` local words. The span in `labelingLimitWithin_time`
  includes the initial test. `labelingLimitWithin_work` and `labelingLimitWithin_space`
  bound work and peak storage for the same round count.
* `Workspace.crcwBackend` includes the empty graph. Its worst-case bound is
  `crcwLimit`, with `2 * n + e` lanes sufficient.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.LiuTarjan

open Algorithms.LiuTarjan Function Relation MinimumScatter
open WordRAM (Fits)

variable {n e M P w : ℕ} {graph : ComponentLabeling.Layout n e M}

/-- The old labels and the two proposal columns require linear shared storage. -/
@[expose] def workspaceSize (n e : ℕ) : ℕ := n + 2 * (n + (n + e))

/-- A contiguous workspace following the four input blocks. -/
structure Workspace (graph : ComponentLabeling.Layout n e M) where
  /-- Start of the private region. -/
  base : ℕ
  /-- The region fits in shared memory. -/
  fits : base + workspaceSize n e ≤ M
  /-- The parent column is outside scratch. -/
  labelsBefore : graph.labels.base + n ≤ base
  /-- The left edge endpoints are outside scratch. -/
  leftBefore : graph.left.base + e ≤ base
  /-- The right edge endpoints are outside scratch. -/
  rightBefore : graph.right.base + e ≤ base
  /-- The edge flags are outside scratch. -/
  flagsBefore : graph.flags.base + e ≤ base

/-- The saved links and the two proposal columns in the workspace. -/
@[expose] def Workspace.proposalLayout (work : Workspace graph) : ProposalLayout n e M where
  graph := graph
  previous := ⟨work.base, by have := work.fits; simp only [workspaceSize] at this; omega⟩
  output :=
    ⟨⟨work.base + n, by have := work.fits; simp only [workspaceSize] at this; omega⟩,
     ⟨work.base + n + (n + (n + e)), by
        have := work.fits
        simp only [workspaceSize] at this
        omega⟩⟩

/-- The layout reserves a suffix for labeling and any sorter used in its hook. -/
@[expose] def Workspace.scratch (work : Workspace graph) : Set (Fin M) :=
  {a | work.base ≤ a.val}

/-- Cells that may differ after a round. The saved representative links are preserved. -/
@[expose] def Workspace.roundCells (work : Workspace graph) : Set (Fin M) :=
  Set.range graph.labels.cell ∪
    {a | work.base + n ≤ a.val}

private theorem Workspace.source_lt (work : Workspace graph) {a : Fin M}
    (ha : a ∈ work.proposalLayout.sourceCells) : a.val < work.base + n := by
  rcases ha with ((((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · change (graph.labels.cell v).val < work.base + n
    have bound := (graph.labels.cell_bounds v).2.trans_le work.labelsBefore
    omega
  · exact (work.proposalLayout.previous.cell_bounds v).2
  · change (graph.left.cell i).val < work.base + n
    have bound := (graph.left.cell_bounds i).2.trans_le work.leftBefore
    omega
  · change (graph.right.cell i).val < work.base + n
    have bound := (graph.right.cell_bounds i).2.trans_le work.rightBefore
    omega
  · change (graph.flags.cell i).val < work.base + n
    have bound := (graph.flags.cell_bounds i).2.trans_le work.flagsBefore
    omega

private theorem Workspace.targetsSeparate (work : Workspace graph) :
    Disjoint (Set.range work.proposalLayout.output.target.cell)
      work.proposalLayout.sourceCells := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v, rfl⟩ source
  exact (work.source_lt source).not_ge (work.proposalLayout.output.target.cell_bounds v).1

private theorem Workspace.columnsSeparate (work : Workspace graph) :
    Disjoint (Set.range work.proposalLayout.output.candidate.cell)
      (Set.range work.proposalLayout.output.target.cell) :=
  (Block.cells_disjoint_of_before le_rfl).symm

/-- Both proposal columns lie in the region available to a hook round. -/
theorem Workspace.outputSubset (work : Workspace graph) :
    Set.range work.proposalLayout.output.target.cell ∪
      Set.range work.proposalLayout.output.candidate.cell
      ⊆ work.roundCells := by
  rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact .inr (work.proposalLayout.output.target.cell_bounds i).1
  · exact .inr ((Nat.le_add_right _ _).trans
      (work.proposalLayout.output.candidate.cell_bounds i).1)

private theorem Workspace.edgeCells_unchanged (work : Workspace graph) {before after : Memory M w}
    (frame : Modifies work.roundCells before after) {b : Block e M}
    (beforeWork : b.base + e ≤ work.base)
    (separate : Disjoint (Set.range graph.labels.cell) (Set.range b.cell)) (i : Fin e) :
    after (b.cell i) = before (b.cell i) := by
  apply frame
  rintro (labels | scratch)
  · exact Set.disjoint_left.mp separate labels ⟨i, rfl⟩
  · have le : work.base + n ≤ (b.cell i).val := scratch
    have lt := (b.cell_bounds i).2.trans_le beforeWork
    omega

private theorem Workspace.previous_unchanged (work : Workspace graph) {before after : Memory M w}
    (frame : Modifies work.roundCells before after) (v : Fin n) :
    after (work.proposalLayout.previous.cell v) = before (work.proposalLayout.previous.cell v) := by
  apply frame
  rintro (⟨i, eq⟩ | scratch)
  · have lt := (graph.labels.cell_bounds i).2.trans_le work.labelsBefore
    exact (eq ▸ lt).not_ge (work.proposalLayout.previous.cell_bounds v).1
  · exact (work.proposalLayout.previous.cell_bounds v).2.not_ge scratch

/-- The input blocks must survive writes to the parent column. -/
structure ParentSeparate (graph : ComponentLabeling.Layout n e M) : Prop where
  /-- The left endpoints are read-only. -/
  left : Disjoint (Set.range graph.labels.cell) (Set.range graph.left.cell)
  /-- The right endpoints are read-only. -/
  right : Disjoint (Set.range graph.labels.cell) (Set.range graph.right.cell)
  /-- Edge flags are read-only. -/
  flags : Disjoint (Set.range graph.labels.cell) (Set.range graph.flags.cell)

/-- A parent column before the edge columns is disjoint from each of them. -/
theorem ParentSeparate.ofBefore (graph : ComponentLabeling.Layout n e M)
    (left : graph.labels.base + n ≤ graph.left.base)
    (right : graph.labels.base + n ≤ graph.right.base)
    (flags : graph.labels.base + n ≤ graph.flags.base) : ParentSeparate graph :=
  ⟨Block.cells_disjoint_of_before left, Block.cells_disjoint_of_before right,
    Block.cells_disjoint_of_before flags⟩

private theorem Workspace.readsWithParents (work : Workspace graph)
    (separate : ParentSeparate graph) {input : Input n e} {parent next : Fin n → Fin n}
    {before after : Memory M w} (reads : work.proposalLayout.Reads input parent before)
    (frame : Modifies work.roundCells before after)
    (parents : ∀ v, (after (graph.labels.cell v)).val = (next v).val) :
    work.proposalLayout.Reads input next after where
  parent := parents
  previous v := by rw [work.previous_unchanged frame v]; exact reads.previous v
  left i := by
    change (after (graph.left.cell i)).val = _
    rw [work.edgeCells_unchanged frame work.leftBefore separate.left i]
    exact reads.left i
  right i := by
    change (after (graph.right.cell i)).val = _
    rw [work.edgeCells_unchanged frame work.rightBefore separate.right i]
    exact reads.right i
  enabled i := by
    change (after (graph.flags.cell i)).val = _
    rw [work.edgeCells_unchanged frame work.flagsBefore separate.flags i]
    exact reads.enabled i

private def shortcutCode (block : Block n M) (i : Fin n) : Expr :=
  .readIndexed block.base (.readAt (block.cell i))

private def shortcutProgram (block : Block n M) : Program P :=
  .stage (block.write (shortcutCode block))

private theorem shortcut_spec (block : Block n M) (lanes : n ≤ P)
    (memory : Memory M w) (width : Fits w M) (parent : Fin n → Fin n)
    (reads : ∀ v, (memory (block.cell v)).val = (parent v).val) (rule : WriteRule) :
    (shortcutProgram block : Program P).FramedSpec rule memory (Set.range block.cell)
      ⟨8, 1 + n * 7, M + n * 3⟩
      (fun m => ∀ v, (m (block.cell v)).val = (shortcut parent v).val) := by
  have read (v : Fin n) := (Evaluates.readAt memory (block.cell v)
    (Fin.val_lt_of_le _ width.le)).readIndexed
    (base := block.base) (addr := block.cell (parent v))
    (congrArg (block.base + ·) (reads v).symm) (Fin.val_lt_of_le _ width.le)
  exact (block.write_spec lanes (fun _ => Fin.val_lt_of_le _ width.le) read rule).map
    fun {_} stored v => (stored v).trans (reads (parent v))

private def shortcutLimit (n M k : ℕ) : Usage :=
  ⟨k * 8, k * (1 + n * 7), M + n * 3⟩

private theorem shortcuts_spec (block : Block n M) (lanes : n ≤ P)
    (memory : Memory M w) (width : Fits w M) (parent : Fin n → Fin n)
    (reads : ∀ v, (memory (block.cell v)).val = (parent v).val) (rule : WriteRule) (k : ℕ) :
    ((shortcutProgram block : Program P).repeat k).FramedSpec rule memory (Set.range block.cell)
      (shortcutLimit n M k)
      (fun m => ∀ v, (m (block.cell v)).val = (shortcut^[k] parent v).val) := by
  let State (i : ℕ) (snapshot : Memory M w) :=
    ∀ v, (snapshot (block.cell v)).val = (shortcut^[i] parent v).val
  have step (i : ℕ) (snapshot : Memory M w) (state : State i snapshot) :
      (shortcutProgram block : Program P).FramedSpec rule snapshot (Set.range block.cell)
        ⟨8, 1 + n * 7, M + n * 3⟩ (State (i + 1)) := by
    simpa only [State, Function.iterate_succ_apply'] using
      shortcut_spec block lanes snapshot width (shortcut^[i] parent) state rule
  have spec := Program.FramedSpec.repeat (State := State) reads step k
  simpa [shortcutLimit, max_eq_right (Nat.le_add_right _ _)] using spec

private def Input.decode (graph : ComponentLabeling.Layout n e M) (memory : Memory M w)
    (old : Fin n → Fin n) (valid : graph.ValidEdges memory) : Input n e where
  previous := old
  left i := ⟨(memory (graph.left.cell i)).val, (valid i).1⟩
  right i := ⟨(memory (graph.right.cell i)).val, (valid i).2.1⟩
  enabled i := decide ((memory (graph.flags.cell i)).val = 1)

private theorem Input.decode_edge (graph : ComponentLabeling.Layout n e M) (memory : Memory M w)
    (old : Fin n → Fin n) (valid : graph.ValidEdges memory) :
    (Input.decode graph memory old valid).Edge =
      fun a b => old a = b ∨ graph.EnabledEdge memory a b := by
  apply Input.edge_eq
  · intro i
    rfl
  · intro i
    rfl
  · intro i
    simp [Input.decode]

private def Workspace.initialize (work : Workspace graph) : Program P :=
  (Program.stage (work.proposalLayout.previous.write fun v => .readAt (graph.labels.cell v))).seq
    (Program.stage (graph.labels.write fun v => .literal v.val))

private def setupLimit (n M : ℕ) : Usage :=
  (⟨5, 1 + n * 4, M + n * 2⟩ : Usage).thenDo ⟨4, 1 + n * 3, M + n * 2⟩

private theorem Workspace.initialize_spec (work : Workspace graph) (lanes : n ≤ P)
    (separate : ParentSeparate graph) {memory : Memory M w} (width : Fits w M)
    {old : Fin n → Fin n} (labels : ∀ v, (memory (graph.labels.cell v)).val = (old v).val)
    (valid : graph.ValidEdges memory) (rule : WriteRule) :
    (work.initialize : Program P).FramedSpec rule memory
      (Set.range graph.labels.cell ∪ work.scratch) (setupLimit n M)
      (work.proposalLayout.Reads (Input.decode graph memory old valid) id) := by
  obtain ⟨saved, saveRun, saveFrame, saveCost, savedValues⟩ :=
    work.proposalLayout.previous.write_spec lanes
      (fun _ => Fin.val_lt_of_le _ width.le)
      (fun v => Evaluates.readAt memory (graph.labels.cell v) (Fin.val_lt_of_le _ width.le)) rule
  have nFits := width.of_le graph.labels.length_le
  obtain ⟨reset, resetRun, resetFrame, resetCost, resetValues⟩ :=
    graph.labels.write_spec lanes (fun _ => Fin.val_lt_of_le _ width.le)
      (fun v => Evaluates.literal saved.memory (nFits.of_le v.isLt.le)) rule
  have keepSaved (v : Fin n) : reset.memory (work.proposalLayout.previous.cell v) =
      saved.memory (work.proposalLayout.previous.cell v) :=
    resetFrame.eqOn (Block.cells_disjoint_of_before
      (right := work.proposalLayout.previous) work.labelsBefore) ⟨v, rfl⟩
  have keepEdge {b : Block e M} (below : b.base + e ≤ work.base)
      (sep : Disjoint (Set.range graph.labels.cell) (Set.range b.cell)) (i : Fin e) :
      reset.memory (b.cell i) = memory (b.cell i) :=
    (resetFrame.eqOn sep ⟨i, rfl⟩).trans
      (saveFrame.eqOn (Block.cells_disjoint_of_before (left := b)
        (right := work.proposalLayout.previous) below).symm ⟨i, rfl⟩)
  refine ⟨_, Program.run_seq saveRun resetRun, ?_, Usage.thenDo_mono saveCost resetCost, ?_⟩
  · apply (saveFrame.union resetFrame).mono
    rintro a (⟨v, rfl⟩ | hl)
    · exact .inr (work.proposalLayout.previous.cell_bounds v).1
    · exact .inl hl
  · constructor
    · intro v
      exact resetValues v
    · intro v
      rw [keepSaved, savedValues]
      exact labels v
    · intro i
      change (reset.memory (graph.left.cell i)).val = _
      rw [keepEdge work.leftBefore separate.left i]
      rfl
    · intro i
      change (reset.memory (graph.right.cell i)).val = _
      rw [keepEdge work.rightBefore separate.right i]
      rfl
    · intro i
      change (reset.memory (graph.flags.cell i)).val = _
      rw [keepEdge work.flagsBefore separate.flags i]
      have bound := (valid i).2.2
      change (memory (graph.flags.cell i)).val =
        (decide ((memory (graph.flags.cell i)).val = 1)).toNat
      have bit : (memory (graph.flags.cell i)).val = 0 ∨
          (memory (graph.flags.cell i)).val = 1 := by omega
      rcases bit with zero | one
      · simp [zero]
      · simp [one]

private def Workspace.roundCode (work : Workspace graph) (scatter : Program P) : Program P :=
  (work.proposalLayout.emit.seq scatter).seq
    ((shortcutProgram graph.labels).repeat (Nat.clog 2 n))

private def roundLimit (n e M : ℕ) (scatter : Usage) : Usage :=
  ((emitLimit n e M).thenDo scatter).thenDo (shortcutLimit n M (Nat.clog 2 n))

private theorem Workspace.roundCode_spec (work : Workspace graph)
    (lanes : n + (n + e) ≤ P) (separate : ParentSeparate graph) {input : Input n e}
    {parent : Fin n → Fin n} {memory : Memory M w} (width : Fits w M)
    (reads : work.proposalLayout.Reads input parent memory)
    (h : ParentInvariant input.Edge parent) {rule : WriteRule}
    (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels work.roundCells
      rule P w) :
    (work.roundCode scatter.code).FramedSpec rule memory work.roundCells
      (roundLimit n e M scatter.limit)
      (work.proposalLayout.Reads input (round input.Edge parent)) := by
  have emit := work.proposalLayout.emit_spec lanes width reads work.targetsSeparate
    work.columnsSeparate rule
  obtain ⟨proposed, emitRun, emitFrame, emitCost, proposals⟩ := emit
  obtain ⟨hooked, hookRun, hookFrame, hookCost, minima⟩ :=
    scatter.correct width proposals (fun v => ⟨_, input.covered parent v⟩)
  have hookValues (v : Fin n) : (hooked.memory (graph.labels.cell v)).val =
      (hook input.Edge parent v).val := by
    obtain ⟨value, read, least⟩ := minima.minimum v
    exact read.trans (congrArg Fin.val (input.minimum_eq_hook h.decreases least))
  let vertices : n ≤ P := (Nat.le_add_right _ _).trans lanes
  obtain ⟨out, flatRun, flatFrame, flatCost, parents⟩ :=
    shortcuts_spec graph.labels vertices hooked.memory width (hook input.Edge parent) hookValues
      rule (Nat.clog 2 n)
  have frame := (emitFrame.mono work.outputSubset).trans
    (hookFrame.trans (flatFrame.mono Set.subset_union_left))
  exact ⟨_, Program.run_seq (Program.run_seq emitRun hookRun) flatRun, frame,
    Usage.thenDo_mono (Usage.thenDo_mono emitCost hookCost) flatCost,
    work.readsWithParents separate reads frame parents⟩

private def Workspace.crossingScratch (work : Workspace graph) (positive : 0 < n) :
    Block (2 ^ (n + e).log2) M :=
  ⟨work.base + n, by
    have capacity := work.fits
    have pad := Nat.log2_self_le (show n + e ≠ 0 by omega)
    unfold workspaceSize at capacity
    omega⟩

private def Workspace.crossingRoot (work : Workspace graph) (positive : 0 < n) : Fin M :=
  (work.crossingScratch positive).cell ⟨0, Nat.two_pow_pos _⟩

private def Workspace.checkCrossing (work : Workspace graph) (positive : 0 < n) : Program P :=
  work.proposalLayout.crossingTest (by omega) (work.crossingScratch positive)

private theorem Workspace.checkCrossing_spec (work : Workspace graph) (positive : 0 < n)
    (lanes : n + (n + e) ≤ P) (separate : ParentSeparate graph) (rule : WriteRule)
    {input : Input n e} {parent : Fin n → Fin n} {memory : Memory M w} (width : Fits w M)
    (reads : work.proposalLayout.Reads input parent memory) :
    (work.checkCrossing positive : Program P).FramedSpec rule memory work.roundCells
      (crossingLimit n e M) (fun after => work.proposalLayout.Reads input parent after ∧
        ((after (work.crossingRoot positive)).val = 1 ↔
          ∃ a b, input.Edge a b ∧ parent a ≠ parent b) ∧
        (after (work.crossingRoot positive)).val ≤ 1) := by
  obtain ⟨out, ran, frame, cost, bit, crossing⟩ :=
    work.proposalLayout.crossingTest_spec (by omega) (work.crossingScratch positive)
      ((Nat.log2_self_le (by omega : n + e ≠ 0)).trans ((Nat.le_add_left _ _).trans lanes))
      rule width reads
  have included : Set.range (work.crossingScratch positive).cell ⊆ work.roundCells := by
    rintro _ ⟨i, rfl⟩
    exact .inr ((work.crossingScratch positive).cell_bounds i).1
  have parents (v : Fin n) : (out.memory (graph.labels.cell v)).val = (parent v).val := by
    have disj : Disjoint (Set.range graph.labels.cell)
        (Set.range (work.crossingScratch positive).cell) :=
      Block.cells_disjoint_of_before (work.labelsBefore.trans (Nat.le_add_right _ _))
    rw [frame.eqOn disj.symm ⟨v, rfl⟩]
    exact reads.parent v
  exact ⟨out, ran, frame.mono included, cost,
    work.readsWithParents separate reads (frame.mono included) parents, crossing, bit⟩

private def checkGuard (M : ℕ) : Usage := ⟨3, 3, M + 1⟩

/-- The cost includes initialization, the initial crossing test and a crossing
test after each hook-and-flatten round. -/
def labelingLimitWithin (n e M : ℕ) (scatter : Usage) (rounds : ℕ) : Usage :=
  ((setupLimit n M).thenDo (crossingLimit n e M)).thenDo
    ((checkGuard M).loopLimit ((roundLimit n e M scatter).thenDo (crossingLimit n e M)) rounds)

/-- The bound is monotone in the number of rounds. -/
private theorem labelingLimitWithin_mono {scatter : Usage} {rounds more : ℕ} (le : rounds ≤ more) :
    labelingLimitWithin n e M scatter rounds ≤ labelingLimitWithin n e M scatter more := by
  unfold labelingLimitWithin
  gcongr

/-- Worst-case bound for the checked hook-and-flatten loop. -/
@[expose] def labelingLimit (n e M : ℕ) (scatter : Usage) : Usage :=
  labelingLimitWithin n e M scatter (2 * Nat.clog 2 n)

/-- Resource bound for the minimum-combining implementation. -/
@[expose] def crcwLimit (n e M : ℕ) : Usage :=
  labelingLimit n e M (MinimumScatter.limit (n + (n + e)) M)

/-- The loop saves the representative edges and checks for crossings initially and
after each round. Its fuel suffices for the worst case. -/
def Workspace.program (work : Workspace graph) (positive : 0 < n)
    (scatter : Program P) : Program P :=
  let check : Program P := work.checkCrossing positive
  let guard := Expr.readAt (work.crossingRoot positive)
  (work.initialize.seq check).seq
    (.whileWithin (2 * Nat.clog 2 n) guard ((work.roundCode scatter).seq check))

/-- The program returns flat labels with a resource bound for the smaller
of the maximum component diameter and the logarithmic round bound. The
diameter includes both the incoming links and enabled explicit edges.
The incoming links can be any map on the vertices. -/
theorem Workspace.program_spec (work : Workspace graph) (positive : 0 < n)
    (lanes : n + (n + e) ≤ P) (separate : ParentSeparate graph) {memory : Memory M w}
    (width : Fits w M) {old : Fin n → Fin n}
    (labels : ∀ v, (memory (graph.labels.cell v)).val = (old v).val)
    (valid : graph.ValidEdges memory)
    {rule : WriteRule} (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels
      work.roundCells rule P w) :
    let edge := fun a b => old a = b ∨ graph.EnabledEdge memory a b
    let rounds := min (2 * Nat.clog 2 n) (maxComponentDiameter edge)
    (work.program positive scatter.code).FramedSpec rule memory
      (Set.range graph.labels.cell ∪ work.scratch) (labelingLimitWithin n e M scatter.limit rounds)
      (fun out => ∃ next, graph.ReadsFlatLabels out next ∧
        Setoid.ker next = EqvGen.setoid edge) := by
  let input := Input.decode graph memory old valid
  have edge : input.Edge = (fun a b => old a = b ∨ graph.EnabledEdge memory a b) :=
    Input.decode_edge graph memory old valid
  let clock := 2 * Nat.clog 2 n
  let rounds := min clock (maxComponentDiameter input.Edge)
  let parents (i : ℕ) := (round input.Edge)^[i] id
  let test := work.crossingRoot positive
  let state (k : ℕ) (mem : Memory M w) := k ≤ rounds ∧
    work.proposalLayout.Reads input (parents (rounds - k)) mem ∧
    ((mem test).val = 1 ↔ ∃ a b, input.Edge a b ∧
      parents (rounds - k) a ≠ parents (rounds - k) b) ∧ (mem test).val ≤ 1
  have initial : ParentInvariant input.Edge id := ⟨fun _ => le_rfl, EqvGen.refl⟩
  have stable : Setoid.ker (parents rounds) = EqvGen.setoid input.Edge := by
    by_cases h : clock ≤ maxComponentDiameter input.Edge
    · dsimp only [parents, rounds]
      rw [min_eq_left h]
      exact round_iterate_ker initial
    · dsimp only [parents, rounds]
      rw [min_eq_right (le_of_not_ge h)]
      exact round_iterate_ker_of_diameter _ _ le_rfl
  have guard {k mem} (inv : state k mem) :
      ∃ t, (Expr.readAt test).eval mem = some t ∧
        (guardUsage M t) ≤ (checkGuard M) ∧ (k = 0 → t.value.val = 0) := by
    refine ⟨⟨mem test, 2, 1⟩, Expr.eval_readAt mem test (width.of_le test.isLt.le),
      le_rfl, ?_⟩
    rintro rfl
    have stop : (mem test).val ≠ 1 := by
      intro crossing
      obtain ⟨a, b, h, ne⟩ := inv.2.2.1.mp crossing
      simp only [Nat.sub_zero] at ne
      exact ne (show (Setoid.ker (parents rounds)).r a b by rw [stable]; exact .rel _ _ h)
    change (mem test).val = 0
    have bit := inv.2.2.2
    omega
  have next {k : ℕ} {mem : Memory M w} (inv : state (k + 1) mem) :
      ((work.roundCode scatter.code).seq (work.checkCrossing positive)).FramedSpec
        rule mem work.roundCells ((roundLimit n e M scatter.limit).thenDo (crossingLimit n e M))
        (state k) := by
    have old := round_iterate_invariant initial (rounds - (k + 1))
    have later : rounds - k = rounds - (k + 1) + 1 := by have := inv.1; omega
    refine ((work.roundCode_spec lanes separate width inv.2.1 old scatter).seqWithin
      Set.Subset.rfl
      (fun {_} h => work.checkCrossing_spec positive lanes separate rule width h)).map ?_
    intro out post
    refine ⟨by have := inv.1; omega, ?_⟩
    simpa only [parents, later, iterate_succ_apply'] using post
  have started := (work.initialize_spec ((Nat.le_add_right _ _).trans lanes) separate
    width labels valid rule).seq
      (fun {_} h => work.checkCrossing_spec positive lanes separate rule width h)
  have included : work.roundCells ⊆ Set.range graph.labels.cell ∪ work.scratch := by
    rintro a (left | right)
    · exact .inl left
    · exact .inr ((Nat.le_add_right _ _).trans right)
  have composed := started.seq fun {mem} (post : _) => by
    have beginState : state rounds mem := by
      refine ⟨le_rfl, ?_⟩
      simpa only [parents, Nat.sub_self, iterate_zero, id_eq] using post
    exact Program.FramedSpec.whileWithin (Invariant := state)
      (fun {k mem} h => guard (k := k) (mem := mem) h)
      (fun {k mem _} inv _ _ => next (k := k) (mem := mem) inv) (min_le_left _ _) beginState
  refine composed.mono (Set.union_subset (Set.union_subset (fun _ h => h) included) included) ?_ ?_
  · rw [← edge]
    exact le_rfl
  · intro out done
    obtain ⟨⟨k, _, reads, crossing, bit⟩, stop, eval, stopped⟩ := done
    have word : (out test).val = 0 := by
      have actual := Expr.eval_readAt out test (width.of_le test.isLt.le)
      rw [actual] at eval
      simpa only [← Option.some.inj eval] using stopped
    let parent := parents (rounds - k)
    have valid := round_iterate_invariant initial (rounds - k)
    have ker : Setoid.ker parent = EqvGen.setoid input.Edge := by
      apply ker_eq_of_edges valid.connected
      intro a b h
      by_contra ne
      have nonzero := crossing.mpr ⟨a, b, h, ne⟩
      omega
    have flat := round_iterate_flat (edge := input.Edge) (parent := id) (fun _ => rfl)
      (rounds - k)
    exact ⟨parent, ⟨reads.parent, flat⟩, ker.trans (congrArg EqvGen.setoid edge)⟩

/-- A minimum-scatter program suffices for component labeling. Empty graphs
use the empty program. The other cases run the bounded crossing-test loop. -/
@[expose] def Workspace.backend (work : Workspace graph) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) {rule : WriteRule}
    (scatter : MinimumScatter.Backend work.proposalLayout.output graph.labels work.roundCells
      rule P w) : ComponentLabeling.Backend graph work.scratch rule P w where
  code := if empty : n = 0 then .skip
    else work.program (Nat.pos_of_ne_zero empty) scatter.code
  limit := labelingLimit n e M scatter.limit
  correct := by
    intro memory old width labels valid
    by_cases empty : n = 0
    · rw [dite_eq_left empty]
      subst n
      refine ⟨_, Program.run_skip _ _, Modifies.refl _ _, ?_, old, labels, ?_⟩
      · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
        change M ≤ max (max (max (M + 0 * 2) (M + 0 * 2)) _) _
        exact (((Nat.le_add_right M _).trans (le_max_left _ _)).trans
          (le_max_left _ _)).trans (le_max_left _ _)
      · apply Setoid.ext
        intro a
        exact Fin.elim0 a
    · rw [dite_eq_right empty]
      exact (work.program_spec (Nat.pos_of_ne_zero empty) lanes separate width
        labels.1 valid scatter).mono Set.Subset.rfl
          (labelingLimitWithin_mono (min_le_left _ _)) (fun {_} h => h)

/-- Minimum-combining component labeling for an arbitrary initial partition. -/
def Workspace.crcwBackend (work : Workspace graph) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) : ComponentLabeling.Backend graph work.scratch .minCrcw P w :=
  work.backend lanes separate
    (.crcw work.proposalLayout.output graph.labels lanes Set.subset_union_left)

/-- The bound includes initialization and the worst-case number of rounds. -/
theorem Workspace.crcwBackend_limit (work : Workspace graph) (lanes : n + (n + e) ≤ P)
    (separate : ParentSeparate graph) :
    (work.crcwBackend (w := w) lanes separate).limit = crcwLimit n e M := by
  simp only [Workspace.crcwBackend, Workspace.backend, crcwLimit, MinimumScatter.Backend.crcw]

/-- Each round includes one scatter, a sequence of shortcuts and a crossing test.
The fixed cost includes initialization, the initial crossing test and the last guard. -/
theorem labelingLimitWithin_time (n e M : ℕ) (scatter : Usage) (rounds : ℕ) :
    (labelingLimitWithin n e M scatter rounds).time =
      48 + 8 * (n + e).log2 + rounds *
        (85 + scatter.time + Nat.clog 2 n * 8 + 8 * (n + e).log2) := by
  simp only [labelingLimitWithin, setupLimit, checkGuard, roundLimit, shortcutLimit, emitLimit,
    crossingLimit, Usage.loopLimit, Usage.thenDo]
  ring

/-- Work charges only active lanes, even when a larger processor pool is available. -/
theorem labelingLimitWithin_work (n e M : ℕ) (scatter : Usage) (rounds : ℕ) :
    (labelingLimitWithin n e M scatter rounds).work =
      6 + 7 * n + 44 * (n + e) + rounds *
        (6 + 44 * (n + (n + e)) + scatter.work + Nat.clog 2 n * (1 + 7 * n) + 44 * (n + e)) := by
  simp only [labelingLimitWithin, setupLimit, checkGuard, roundLimit, shortcutLimit, emitLimit,
    crossingLimit, Usage.loopLimit, Usage.thenDo]
  ring

/-- Shared memory and the largest set of simultaneously live lane words. -/
theorem labelingLimitWithin_space (n e M : ℕ) (scatter : Usage) (rounds : ℕ) :
    (labelingLimitWithin n e M scatter rounds).liveWords =
      max (M + max 1 (max (4 * (n + (n + e))) (5 * (n + e)))) scatter.liveWords := by
  simp only [labelingLimitWithin, setupLimit, checkGuard, roundLimit, shortcutLimit, emitLimit,
    crossingLimit, Usage.loopLimit, Usage.thenDo]
  omega

-- Two enabled copies of 0 → 1 and a disabled edge 1 → 2 leave vertex 2 isolated.
private def flagged : ComponentLabeling.Layout 3 3 33 :=
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩⟩

private def flaggedMemory : Memory 33 6 :=
  let words := #[0, 1, 2, 0, 0, 1, 1, 1, 2, 1, 1, 0]
  fun i => ⟨(words[i.val]?.getD 0) % 64, Nat.mod_lt _ (by decide)⟩

private def flaggedWork : Workspace flagged :=
  ⟨12, by decide, by decide, by decide, by decide, by decide⟩

private example :
    let backend := flaggedWork.crcwBackend (P := 9) (w := 6) (by decide)
      (.ofBefore flagged (by decide) (by decide) (by decide))
    backend.code.FramedSpec .minCrcw flaggedMemory
      (Set.range flagged.labels.cell ∪ flaggedWork.scratch) backend.limit
      (fun m => ∃ next, flagged.ReadsFlatLabels m next ∧ next 0 = next 1 ∧ next 0 ≠ next 2) := by
  intro backend
  have initial : flagged.ReadsFlatLabels flaggedMemory id := by
    unfold Layout.ReadsFlatLabels
    decide
  have valid : flagged.ValidEdges flaggedMemory := by unfold Layout.ValidEdges; decide
  refine (backend.correct (by decide) initial valid).map ?_
  rintro m ⟨next, reads, same⟩
  have isolated : Setoid.ker next ≤ Setoid.ker (fun i : Fin 3 => decide (i = 2)) := by
    rw [same]
    apply Setoid.eqvGen_le
    change ∀ i j : Fin 3, i = j ∨ flagged.EnabledEdge flaggedMemory i j →
      decide (i = 2) = decide (j = 2)
    unfold Layout.EnabledEdge
    decide
  refine ⟨next, reads, ?_, fun eq => Bool.false_ne_true (isolated eq)⟩
  change (Setoid.ker next).r 0 1
  rw [same]
  exact EqvGen.rel _ _ (.inr ⟨0, rfl, rfl, rfl⟩)

end Cslib.PRAM.ComponentLabeling.LiuTarjan
