/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Scan
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Pruned.Steps
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Node invariants, child dispatch and frame preservation for the native controller

This module packages the node-level register and memory invariants, nonempty and empty child
transitions, recursive write-footprint framing, post-child accumulation and term completion, and
the entry/return assertions for the recursive node induction.

## Main definitions

* `PrunedQuery.KernelRegs`: unchanged native parameters and computed workspace pointers.
* `PrunedQuery.nodeWrites`: the descendant rows that one node may change.
* `PrunedQuery.NodeReady`: the actual stored frame and timestamped query representation.
* `PrunedQuery.NodeResult`: register, value and spatial conclusions after returning.

## Main results

* `PrunedQuery.KernelRegs.exec_loadFrame`: frame loading at depth `d` in the fixed workspace.
* `PrunedQuery.exec_node_zero`: terminal node case with the existing mathematical result.
* `PrunedQuery.exec_node_child`: nonempty child scan and push transition.
* `PrunedQuery.exec_node_emptyChild`: empty child scan and term advance.
* `PrunedQuery.nodeWrites_child_subset`: a recursive child's writes stay in its parent's frame.
* `PrunedQuery.notMem_nodeWrites_list`: a node's request list remains read-only.
* `PrunedQuery.notMem_nodeWrites_ancestor_values`: a child preserves its parent's accumulators.
* `PrunedQuery.exec_node_finish`: return after all ten child terms.
* `PrunedQuery.exec_node_return`: accumulate a returned child into its parent's values.
* `PrunedQuery.exec_ready_zero`: terminal induction case for arbitrary supplied arrays.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery

open Cslib.WordRAM Cslib.WordRAM.Signed Finset
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Memory and register invariants for actual controller nodes -/

/-- Fixed caller parameters and the explicit workspace partition computed by `locate`.
This is a register-value assertion, with no assumed execution or resource guarantee. -/
structure KernelRegs (L f a b : ℕ) (x : Data registers) : Prop where
  /-- Original recursion depth. -/
  depth_eq : x.regs inputDepth = L
  /-- Actual source-array and row capacity. -/
  span_eq : x.regs span = 10 ^ L
  /-- Left input-array pointer. -/
  left_eq : x.regs arrayA = a
  /-- Right input-array pointer. -/
  right_eq : x.regs arrayB = b
  /-- First stored frame. -/
  frames_eq : x.regs frames = f
  /-- First query row, after the four-word frames. -/
  lists_eq : x.regs lists = f + 4 * (L + 1)
  /-- First value row, after all query rows. -/
  values_eq : x.regs values = f + 4 * (L + 1) + (L + 1) * 10 ^ L
  /-- Shared timestamp directory, after all value rows. -/
  stamps_eq : x.regs stamps = f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L
  /-- Constant zero. -/
  nil_eq : x.regs nil = 0
  /-- Constant one. -/
  one_eq : x.regs one = 1
  /-- Constant ten. -/
  ten_eq : x.regs ten = 10
  /-- Constant inner-output digit. -/
  nine_eq : x.regs nine = 9
  /-- Four ordinary words per frame. -/
  frameWidth_eq : x.regs frameWidth = 4

/-- The exact permitted workspace rows for a node at depth `d`. Its own query row is read-only;
descendant query rows, current/descendant value rows, frame suffix and timestamps may change. -/
def nodeWrites (L f d : ℕ) : Finset ℕ :=
  (Block.mk (f + 4 * d) (4 * (L + 1 - d))).footprint ∪
  (Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) ((L - d) * 10 ^ L)).footprint ∪
  (Block.mk (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L)
    ((L + 1 - d) * 10 ^ L)).footprint ∪
  (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint

/-- Every branch of the actual controller preserves the fixed caller parameters. -/
theorem KernelRegs.of_step {w T L f a b : ℕ} {x y : Data registers}
    (h : KernelRegs L f a b x) (he : ExecWithin w step x y T) : KernelRegs L f a b y := by
  regs_frame

/-- Basic `10 ^ L` monotonicity facts shared by the controller-step proofs. -/
theorem depth_span_bounds {L d : ℕ} (hd : d ≤ L) :
    1 ≤ 10 ^ L ∧ L + 1 ≤ (L + 1) * 10 ^ L ∧ (d + 1) * 10 ^ L ≤ (L + 1) * 10 ^ L :=
  have hpow : 1 ≤ 10 ^ L := Nat.one_le_pow L _ (by decide)
  ⟨hpow, Nat.le_mul_of_pos_right _ hpow, Nat.mul_le_mul_right _ (by omega)⟩

/-- `exec_loadFrame` for a controller state at depth `d ≤ L`: the loaded frame words and the
computed row pointers, written in the fixed workspace layout of `KernelRegs`. -/
theorem KernelRegs.exec_loadFrame {w L f a b d : ℕ} {x : Data registers}
    (hregs : KernelRegs L f a b x) (hd : x.regs level = d) (hdL : d ≤ L)
    (hw : Fits w (8 * f + 64 * (L + 1) * 10 ^ L + 128)) :
    ∃ u, ExecWithin w loadFrame x u 17 ∧ u.mem = x.mem ∧
      u.regs frame = f + 4 * d ∧ u.regs count = x.mem (f + 4 * d) ∧
      u.regs leafPrefix = x.mem (f + 4 * d + 1) ∧ u.regs stride = x.mem (f + 4 * d + 2) ∧
      u.regs term = x.mem (f + 4 * d + 3) ∧
      u.regs listBase = f + 4 * (L + 1) + d * 10 ^ L ∧
      u.regs valueBase = f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L ∧
      u.regs nextLevel = d + 1 ∧
      u.regs childList = f + 4 * (L + 1) + (d + 1) * 10 ^ L ∧
      u.regs childValues = f + 4 * (L + 1) + (L + 1) * 10 ^ L + (d + 1) * 10 ^ L ∧
      (∀ i, ¬LoadFrameLocal i → u.regs i = x.regs i) := by
  obtain ⟨hpow, hL, hmul⟩ := depth_span_bounds hdL
  obtain ⟨u, hu, humem, huf, huc, hup, hus, hut, hul, huv, hun, huch, hucv, hureg⟩ :=
    PrunedQuery.exec_loadFrame x hregs.one_eq hregs.frameWidth_eq (hw.of_le (by
      rw [hregs.frames_eq, hregs.lists_eq, hregs.values_eq, hregs.span_eq, hd]
      nlinarith only [hpow, hL, hmul]))
  simp only [hregs.frames_eq, hregs.lists_eq, hregs.values_eq, hregs.span_eq, hd]
    at huf huc hup hus hut hul huv hun huch hucv
  exact ⟨u, hu, humem, huf, huc, hup, hus, hut, hul, huv, hun, huch, hucv, hureg⟩
/-- The terminal induction case is a proved actual controller iteration. The requested values
are the existing `Pruned.result`; an empty set leaves the value row untouched. The memory
frame and timestamp bound hold at the same final state as the charged execution prefix. -/
theorem exec_node_zero {w L f a0 b0 p E : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (hab : GenericRAM.Signed.Fits w (a * b))
    (S : Finset (OutStr 0)) (x : Data registers) (hregs : KernelRegs L f a0 b0 x)
    (hd : x.regs level = L) (hm : x.regs mode = 0) (hactive : x.regs active = 1)
    (hcount : x.mem (f + 4 * L) = S.card) (hpref : x.mem (f + 4 * L + 1) = p)
    (hleft : x.mem (a0 + p) = encode a) (hright : x.mem (b0 + p) = encode b)
    (hE : x.regs epoch = E)
    (hmarks : ∀ q < 10 ^ L,
      x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ E)
    (hw : Fits (w + 2) (f + 4 * (L + 1) + (f + 4 * (L + 1)) +
      (f + 4 * (L + 1) + (L + 1) * 10 ^ L) + (L + 1) * 10 ^ L + L +
      a0 + p + b0 + p + 12)) :
    ∃ y, KernelRegs L f a0 b0 y ∧
      y.regs level = (if L = 0 then 0 else L - 1) ∧
      y.regs mode = (if L = 0 then 0 else 2) ∧
      y.regs active = (if L = 0 then 0 else 1) ∧ y.regs epoch = E ∧
      (∀ q < 10 ^ L,
        y.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ E) ∧
      (∀ q ∈ S, y.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + L * 10 ^ L +
        (queryIndex q).val) = encode (Pruned.result 0 (fun _ => a) (fun _ => b) S q)) ∧
      Modifies (nodeWrites L f L) x.mem y.mem ∧
      (∀ i, ¬LeafStepLocal i → y.regs i = x.regs i) ∧
      LoopPrefix (w + 2) (.lt nil active) step x y (traceWeight S) := by
  obtain ⟨y, hmem, hyl, hym, hya, hreg, hrun⟩ := exec_controller_leaf ha hb hab x
    hregs.nil_eq hregs.one_eq hregs.frameWidth_eq hm (hd.trans hregs.depth_eq.symm)
    hactive
    (by simpa only [hregs.frames_eq, hd] using hpref)
    (by simpa only [hregs.left_eq] using hleft)
    (by simpa only [hregs.right_eq] using hright)
    (by simpa only [hregs.frames_eq, hregs.lists_eq, hregs.values_eq, hregs.span_eq,
      hregs.left_eq, hregs.right_eq, hd] using hw)
  have hm' : y.mem = if S.card = 0 then x.mem else
      Function.update x.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + L * 10 ^ L)
        (encode (a * b)) := by
    simpa only [hregs.frames_eq, hd, hcount, hregs.values_eq, hregs.span_eq] using hmem
  have hpow : 0 < (10 : ℕ) ^ L := by positivity
  refine ⟨y, by regs_frame, hd ▸ hyl, hd ▸ hym, hd ▸ hya, by regs_frame,
    fun q hq => ?_, fun q hq => ?_, fun c hc => ?_, hreg,
    hrun.mono (by rw [traceWeight_zero]; lia)⟩
  · rw [hm']; split_ifs
    · exact hmarks q hq
    · rw [Function.update_of_ne (by nlinarith)]; exact hmarks q hq
  · have hc : S.card ≠ 0 := Finset.card_ne_zero.mpr ⟨q, hq⟩
    have hq0 : (queryIndex q).val = 0 := by have := (queryIndex q).isLt; omega
    simp only [hm', hc, ↓reduceIte, hq0, Nat.add_zero, Function.update_self,
      Pruned.result, Pruned.run, Finset.piecewise, hq]
  · rw [hm']; split_ifs
    · rfl
    · refine Function.update_of_ne (fun he => hc ?_) _ _
      simp only [nodeWrites, Finset.mem_union, Block.mem_footprint, Block.Owns,
        Nat.add_sub_cancel_left]
      omega

/-- Enter an internal node by clearing only its listed accumulators and storing the actual
zero term counter. This is a complete controller step, including frame loads and comparisons.
Its displayed address budget contains only ordinary workspace parameters and list length. -/
theorem exec_node_enter {w L f a0 b0 d N : ℕ} (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hd : x.regs level = d) (hdL : d < L)
    (hm : x.regs mode = 0) (hN : x.mem (f + 4 * d) = N) (hcap : N ≤ 10 ^ L)
    (input : ℕ → ℕ)
    (hinput : ∀ i < N, x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i)
    (hcodes : ∀ i < N, input i < 10 ^ L)
    (hw : Fits w (8 * f + 64 * (L + 1) * 10 ^ L + 128)) :
    ∃ y, ExecWithin w step x y (7 * N + 28) ∧ KernelRegs L f a0 b0 y ∧
      y.regs level = d ∧ y.regs mode = 1 ∧ y.regs epoch = x.regs epoch ∧
      y.regs active = x.regs active ∧
      y.mem = Function.update
        (zeroQueryPrefix x.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L)
          input N) (f + 4 * d + 3) 0 ∧
      (∀ i < N, y.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i) ∧
      Modifies (nodeWrites L f d) x.mem y.mem := by
  obtain ⟨hpow, hL, hmul⟩ := depth_span_bounds hdL.le
  refine WP.exists_execWithin ?_
  unfold step
  wram_call (hregs.exec_loadFrame hd hdL.le hw)
    with u ⟨humem, huf', huc, _, _, _, hul', huv', _, _, _, hureg⟩
  refine WP.branch_eq (by regs_frame : u.regs mode = 0) (by regs_frame : u.regs nil = 0)
    (fun _ => ?_) (fun h => by omega)
  unfold enter
  refine WP.branch_eq (by regs_frame : u.regs level = d) (by regs_frame : u.regs inputDepth = L)
    (fun h => by omega) (fun _ => ?_)
  have hc : u.regs count = N := huc.trans hN
  wram_call (exec_clearValues u input hc (by simpa only [hul', humem] using hinput) hcodes
      (Or.inl (by rw [hul', huv']; nlinarith only [hpow, hmul, hL, hdL, hcap]))
      (Or.inl (by rw [huf', hul']; omega))
      (by regs_frame) (by regs_frame) (by regs_frame)
      (hw.of_le (by rw [hul', huv']; nlinarith only [hpow, hmul, hL, hdL, hcap]))
      (hw.of_le (by rw [huf']; nlinarith only [hpow, hmul, hL, hdL, hcap])))
    with y ⟨_, _, hym, hymem, hyread, _⟩
  have hmem : y.mem = Function.update
      (zeroQueryPrefix x.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L)
        input N) (f + 4 * d + 3) 0 := by
    simpa only [humem, huv', huf'] using hymem
  refine ⟨by omega, by regs_frame, by regs_frame, hym, by regs_frame, by regs_frame, hmem,
    by simpa only [hul'] using hyread, fun c hc' => ?_⟩
  have hrem := Nat.mul_le_mul_right (10 ^ L) (by omega : 1 ≤ L + 1 - d)
  simp only [nodeWrites, Finset.mem_union, Block.mem_footprint, Block.Owns] at hc'
  rw [hmem, Function.update_of_ne (by omega)]
  exact zeroQueryPrefix_outside hcodes (by simp only [Block.Owns]; omega)

/-! ### Computed nonempty-child transitions of the native controller -/

/-- Only the next query row, timestamps and the next four-word frame may change during a
nonempty-child transition. In particular, parent queries, accumulators and frame survive. -/
def childWrites (L f d : ℕ) : Finset ℕ :=
  (Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) (10 ^ L)).footprint ∪
  (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint ∪
  (Block.mk (f + 4 * (d + 1)) 4).footprint

/-- Load the current frame, execute the native child scan, and package the post-scan state `v`
together with the branch-dispatch wrapper that turns a `push`/`advance` branch execution on `v`
into a full `step` execution on `x`. -/
theorem exec_loadScanChild {w L f a0 b0 d N k : ℕ} (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hd : x.regs level = d) (hdL : d < L)
    (hm : x.regs mode = 1)
    (hN : x.mem (f + 4 * d) = N) (hcap : N ≤ 10 ^ L)
    (hterm : x.mem (f + 4 * d + 3) = k) (hk : k < 10)
    (input : ℕ → ℕ)
    (hinput : ∀ i < N, x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i)
    (hcodes : ∀ i < N, input i < 10 ^ L)
    (hmarks : ∀ q < 10 ^ L,
      x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ x.regs epoch)
    (hw : Fits w (8 * f + 64 * (L + 1) * 10 ^ L + x.regs epoch + 128)) :
    ∃ v,
      (∀ {y T}, ExecWithin w
          (ram[ if nil < childCount then [ ⟪push⟫ ] else [ ⟪advance⟫ ] ]) v y T →
        ExecWithin w step x y (20 * N + T + 26)) ∧
      v.regs frames = f ∧ v.regs frame = f + 4 * d ∧ v.regs level = d ∧
      v.regs nextLevel = d + 1 ∧ v.regs leafPrefix = x.mem (f + 4 * d + 1) ∧
      v.regs stride = x.mem (f + 4 * d + 2) ∧ v.regs term = k ∧
      v.regs active = x.regs active ∧ v.regs epoch = x.regs epoch + 1 ∧
      v.regs nil = 0 ∧ v.regs one = 1 ∧ v.regs frameWidth = 4 ∧ v.regs ten = 10 ∧
      v.regs childCount = (scanSet true k input N).card ∧
      ScanMemory v.mem (f + 4 * (L + 1) + (d + 1) * 10 ^ L)
        (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (x.regs epoch + 1) (10 ^ L)
        (scanSet true k input N) ∧
      Modifies ((Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) (10 ^ L)).footprint ∪
        (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint)
        x.mem v.mem := by
  obtain ⟨hpow, hL, hmul⟩ := depth_span_bounds hdL.le
  obtain ⟨u, hu, humem, huf', huc, hup', hstride', hut, hul', _, hun', huch', _, hureg⟩ :=
    hregs.exec_loadFrame (w := w) hd hdL.le (by fits)
  have hus' : u.regs stamps = f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L := by regs_frame
  have hue : u.regs epoch = x.regs epoch := by regs_frame
  have hut' : u.regs term = k := hut.trans hterm
  obtain ⟨v, hv, _, hve, hvc, htable, _, hscanFrame, hvreg⟩ :=
    exec_scan (w := w) (N := N) (capacity := 10 ^ L) true u input (huc.trans hN)
      (by simpa only [hul', humem] using hinput)
      (fun i hi => (Nat.div_le_self _ _).trans_lt (hcodes i hi))
      (Or.inl (by rw [huch', hus']; nlinarith only [hmul, hpow]))
      (Or.inl (by rw [hul', huch']; nlinarith only [hcap]))
      (Or.inl (by rw [hul', hus']; nlinarith only [hcap, hmul, hpow]))
      (by simpa only [hus', humem, hue] using hmarks)
      (by regs_frame) (by regs_frame) (by regs_frame)
      (by fits [hul', huch', hus', hue, Nat.mul_le_mul_right (10 ^ L) hdL.le])
  refine ⟨v, fun htail => WP.execWithin ?_,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, hue ▸ hve,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    hut' ▸ hvc, by simpa only [huch', hus', hue, hut'] using htable, fun c hc => ?_⟩
  · unfold step
    wram_call hu
    refine WP.branch_eq (by regs_frame : u.regs mode = 1) (by regs_frame : u.regs nil = 0)
      (fun h => by omega) (fun _ => ?_)
    refine WP.branch_eq (by regs_frame : u.regs mode = 1) (by regs_frame : u.regs one = 1)
      (fun _ => ?_) (fun h => by omega)
    unfold dispatch
    refine WP.branch_lt hut' (by regs_frame : u.regs ten = 10)
      (fun _ => ?_) (fun h => absurd hk h)
    wram_call hv
    wram_call htail
    exact ⟨by omega, trivial⟩
  · obtain ⟨h1, h2⟩ := Finset.notMem_union.mp hc
    rw [hscanFrame c (by simpa only [Block.mem_footprint, huch'] using h1)
      (by simpa only [Block.mem_footprint, hus'] using h2), humem]

/-- Any four-word frame write below `f + 4 * (L + 1)` preserves the scanned child-list and stamp
blocks and composes with the scan footprint. -/
theorem postScan_memory {L f d E g : ℕ} {S : Finset ℕ} {μ₀ μ ν : ℕ → ℕ}
    (htable : ScanMemory μ (f + 4 * (L + 1) + (d + 1) * 10 ^ L)
      (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) E (10 ^ L) S)
    (hscan : Modifies ((Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) (10 ^ L)).footprint ∪
      (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint) μ₀ μ)
    (hframe : Modifies (Block.mk g 4).footprint μ ν)
    (hg : g + 4 ≤ f + 4 * (L + 1)) :
    ScanMemory ν (f + 4 * (L + 1) + (d + 1) * 10 ^ L)
      (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) E (10 ^ L) S ∧
    Modifies ((Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) (10 ^ L)).footprint ∪
      (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint ∪
      (Block.mk g 4).footprint) μ₀ ν ∧
    ∀ a < f + 4 * (L + 1), μ a = μ₀ a := by
  have hAway (a : ℕ) (ha : f + 4 * (L + 1) ≤ a) : a ∉ (Block.mk g 4).footprint := by
    simp only [Block.mem_footprint, Block.Owns]
    omega
  refine ⟨htable.congr (fun i _ => hframe _ (hAway _ (by omega)))
      (fun q _ => hframe _ (hAway _ (by omega))),
    fun c hc => (Finset.notMem_union.mp hc).elim fun h1 h2 => (hframe c h2).trans (hscan c h1),
    fun a ha => hscan a ?_⟩
  simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]
  omega

/-- This is the actual full controller transition, not a callee execution assumption. All
three controller comparisons, the complete native scan, four frame stores and index work
fit in `20 N + 42` instructions. The produced directory describes the same final memory. -/
theorem exec_node_child {w L f a0 b0 d N p k : ℕ} (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hd : x.regs level = d) (hdL : d < L)
    (hm : x.regs mode = 1)
    (hN : x.mem (f + 4 * d) = N) (hcap : N ≤ 10 ^ L)
    (hpref : x.mem (f + 4 * d + 1) = p) (hp : p < 10 ^ d)
    (hstride : x.mem (f + 4 * d + 2) = 10 ^ d)
    (hterm : x.mem (f + 4 * d + 3) = k) (hk : k < 10)
    (input : ℕ → ℕ)
    (hinput : ∀ i < N, x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i)
    (hcodes : ∀ i < N, input i < 10 ^ L)
    (hmarks : ∀ q < 10 ^ L,
      x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ x.regs epoch)
    (hne : (scanSet true k input N).Nonempty)
    (hw : Fits w (8 * f + 64 * (L + 1) * 10 ^ L + x.regs epoch + 128)) :
    ∃ y, ExecWithin w step x y (20 * N + 42) ∧ KernelRegs L f a0 b0 y ∧
      y.regs level = d + 1 ∧ y.regs mode = 0 ∧ y.regs active = x.regs active ∧
      y.regs epoch = x.regs epoch + 1 ∧
      ScanMemory y.mem (f + 4 * (L + 1) + (d + 1) * 10 ^ L)
        (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (x.regs epoch + 1) (10 ^ L)
        (scanSet true k input N) ∧
      y.mem (f + 4 * (d + 1)) = (scanSet true k input N).card ∧
      y.mem (f + 4 * (d + 1) + 1) = p + k * 10 ^ d ∧
      y.mem (f + 4 * (d + 1) + 2) = 10 ^ (d + 1) ∧
      y.mem (f + 4 * (d + 1) + 3) = 0 ∧
      Modifies (childWrites L f d) x.mem y.mem := by
  obtain ⟨hpow, hL, hmul⟩ := depth_span_bounds hdL.le
  have hnext : (10 : ℕ) ^ d * 10 ≤ 10 ^ L :=
    pow_succ 10 d ▸ Nat.pow_le_pow_right (by decide : 1 ≤ (10 : ℕ)) hdL
  have hnewp : p + k * 10 ^ d < 10 ^ L := by nlinarith only [hp, hk, hnext]
  obtain ⟨v, hstep, hvf, _, _, hvn, hvp, hvst, hvt, hva, hve,
      hv0, hv1, hv4, hv10, hvc', htable', hscanMod⟩ :=
    exec_loadScanChild x hregs hd hdL hm hN hcap hterm hk input hinput hcodes hmarks hw
  rw [hpref] at hvp; rw [hstride] at hvst
  obtain ⟨y, hy, hyl, hym, _, _, _, hmem, hpushFrame, _⟩ := exec_push (w := w) v hv0 hv1 hv4 hv10
    (by
      rw [hvf, hvn, hvp, hvst, hvt]
      fits [hnewp, hnext])
  have he : ExecWithin w step x y (20 * N + 42) := (hstep (hy.branch_pos
    (by simpa only [Cond.holds_lt, hv0, hvc'] using Finset.card_pos.mpr hne))).mono (by omega)
  have hfbase : v.regs frames + v.regs nextLevel * 4 = f + 4 * (d + 1) := by rw [hvf, hvn]; omega
  obtain ⟨hymem, hymod, _⟩ := postScan_memory htable' hscanMod (hfbase ▸ hpushFrame) (by omega)
  refine ⟨y, he, hregs.of_step he, hyl.trans hvn, hym, by regs_frame, by regs_frame,
    hymem, ?_, ?_, ?_, ?_, hymod⟩ <;> rw [hmem, hfbase] <;> simp [hvc', hvp, hvt, hvst, pow_succ]

/-! ### Actual empty-child transitions -/

/-- An empty-child transition may change the temporary child list, shared stamps and the
parent frame. Its first three frame words are also explicitly preserved below. -/
def emptyChildWrites (L f d : ℕ) : Finset ℕ :=
  (Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) (10 ^ L)).footprint ∪
  (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint ∪
  (Block.mk (f + 4 * d) 4).footprint

/-- The program itself observes its computed zero child count and skips the recursive push.
Every scan, comparison, increment and stored counter is charged. -/
theorem exec_node_emptyChild {w L f a0 b0 d N k : ℕ} (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hd : x.regs level = d) (hdL : d < L)
    (hm : x.regs mode = 1)
    (hN : x.mem (f + 4 * d) = N) (hcap : N ≤ 10 ^ L)
    (hterm : x.mem (f + 4 * d + 3) = k) (hk : k < 10)
    (input : ℕ → ℕ)
    (hinput : ∀ i < N, x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i)
    (hcodes : ∀ i < N, input i < 10 ^ L)
    (hmarks : ∀ q < 10 ^ L,
      x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ x.regs epoch)
    (hempty : scanSet true k input N = ∅)
    (hw : Fits w (8 * f + 64 * (L + 1) * 10 ^ L + x.regs epoch + 128)) :
    ∃ y, ExecWithin w step x y (20 * N + 33) ∧ KernelRegs L f a0 b0 y ∧
      y.regs level = d ∧ y.regs mode = 1 ∧ y.regs active = x.regs active ∧
      y.regs epoch = x.regs epoch + 1 ∧
      ScanMemory y.mem (f + 4 * (L + 1) + (d + 1) * 10 ^ L)
        (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (x.regs epoch + 1) (10 ^ L) ∅ ∧
      (∀ j < 3, y.mem (f + 4 * d + j) = x.mem (f + 4 * d + j)) ∧
      y.mem (f + 4 * d + 3) = k + 1 ∧
      Modifies (emptyChildWrites L f d) x.mem y.mem := by
  have hpow : 1 ≤ (10 : ℕ) ^ L := Nat.one_le_pow L _ (by decide)
  have hL : L + 1 ≤ (L + 1) * 10 ^ L := by nlinarith only [hpow]
  obtain ⟨v, hstep, _, hvf, hvl, _, _, _, hvt, hva, hve,
      hv0, hv1, hv4, _, hvc, htable, hscanMod⟩ :=
    exec_loadScanChild x hregs hd hdL hm hN hcap hterm hk input hinput hcodes hmarks hw
  rw [hempty] at hvc htable
  simp only [Finset.card_empty] at hvc
  obtain ⟨y, hy, _, hym, hmem, _⟩ := exec_advance (w := w) v hv1 hv4
    (by fits [hvt]) (by fits [hvf])
  have hskip : ExecWithin w
      (ram[ if nil < childCount then [ ⟪push⟫ ] else [ ⟪advance⟫ ] ]) v y 7 :=
    hy.branch_neg (by simp only [Cond.holds_lt, hv0, hvc, lt_self_iff_false, not_false_eq_true])
  have he : ExecWithin w step x y (20 * N + 33) := (hstep hskip).mono (by omega)
  have hmem' : y.mem = Function.update v.mem (f + 4 * d + 3) (k + 1) := by
    simpa only [hvf, hvt] using hmem
  have hframe : Modifies (Block.mk (f + 4 * d) 4).footprint v.mem y.mem :=
    hmem' ▸ Modifies.write_of_owns (by constructor <;> omega) _
  obtain ⟨hymem, hymod, hbelow⟩ := postScan_memory htable hscanMod hframe (by omega)
  refine ⟨y, he, hregs.of_step he, by regs_frame, hym, by regs_frame, by regs_frame,
    hymem, fun j hj => ?_, by simp only [hmem', Function.update_self], hymod⟩
  rw [hmem', Function.update_of_ne (by omega : f + 4 * d + j ≠ f + 4 * d + 3)]
  exact hbelow _ (by omega)

/-! ### Frames for the recursive controller proof -/

/-- Normalize every row interval to its fixed workspace endpoint. -/
theorem mem_nodeWrites_iff {L f d c : ℕ} (hd : d ≤ L) : c ∈ nodeWrites L f d ↔
    (((f + 4 * d ≤ c ∧ c < f + 4 * (L + 1)) ∨
      (f + 4 * (L + 1) + (d + 1) * 10 ^ L ≤ c ∧
        c < f + 4 * (L + 1) + (L + 1) * 10 ^ L)) ∨
      (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L ≤ c ∧
        c < f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L)) ∨
      (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L ≤ c ∧
        c < f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + 10 ^ L) := by
  have hf : f + 4 * d + 4 * (L + 1 - d) = f + 4 * (L + 1) := by omega
  have hl : f + 4 * (L + 1) + (d + 1) * 10 ^ L + (L - d) * 10 ^ L =
      f + 4 * (L + 1) + (L + 1) * 10 ^ L := by
    have hd1 : d + 1 + (L - d) = L + 1 := by omega
    calc
      _ = f + 4 * (L + 1) + (d + 1 + (L - d)) * 10 ^ L := by ring
      _ = _ := by rw [hd1]
  have hv : f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L +
      (L + 1 - d) * 10 ^ L = f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L := by
    have hd2 : d + (L + 1 - d) = L + 1 := by omega
    calc
      _ = f + 4 * (L + 1) + ((L + 1) + (d + (L + 1 - d))) * 10 ^ L := by ring
      _ = _ := by rw [hd2]; ring
  simp only [nodeWrites, Finset.mem_union, Block.mem_footprint, Block.Owns, hf, hl, hv]

/-- The recursive child's full writable frame is contained in the parent's frame. -/
theorem nodeWrites_child_subset {L f d : ℕ} (hd : d < L) :
    nodeWrites L f (d + 1) ⊆ nodeWrites L f d := by
  intro c hc
  rw [mem_nodeWrites_iff (by omega : d + 1 ≤ L)] at hc
  rw [mem_nodeWrites_iff hd.le]
  have hv := Nat.mul_le_mul_right (10 ^ L) (by omega : d ≤ d + 1)
  have hl := Nat.mul_le_mul_right (10 ^ L) (by omega : d + 1 ≤ d + 1 + 1)
  omega

/-- A scan transition writes the child query row, the timestamps and one four-word frame at
depth `e ∈ {d, d + 1}`; all of these lie in the current node's frame. -/
private theorem scanWrites_subset_nodeWrites {L f d e : ℕ} (hd : d < L) (hde : d ≤ e)
    (he : e ≤ d + 1) :
    (Block.mk (f + 4 * (L + 1) + (d + 1) * 10 ^ L) (10 ^ L)).footprint ∪
      (Block.mk (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) (10 ^ L)).footprint ∪
      (Block.mk (f + 4 * e) 4).footprint ⊆ nodeWrites L f d := by
  intro c hc
  simp only [Finset.mem_union, Block.mem_footprint, Block.Owns] at hc
  rw [mem_nodeWrites_iff hd.le]
  have hprod := Nat.mul_le_mul_right (10 ^ L) (by omega : d + 2 ≤ L + 1)
  have hstep : (d + 1) * 10 ^ L + 10 ^ L = (d + 2) * 10 ^ L := by ring
  rcases hc with (hc | hc) | hc
  · exact Or.inl (Or.inl (Or.inr ⟨hc.1, by omega⟩))
  · exact Or.inr hc
  · exact Or.inl (Or.inl (Or.inl (by omega)))

/-- The scan-and-push transition changes only cells in the current node's frame. -/
theorem childWrites_subset_nodeWrites {L f d : ℕ} (hd : d < L) :
    childWrites L f d ⊆ nodeWrites L f d :=
  scanWrites_subset_nodeWrites hd (Nat.le_succ d) le_rfl

/-- The scan-and-skip transition also stays inside the current node's frame. -/
theorem emptyChildWrites_subset_nodeWrites {L f d : ℕ} (hd : d < L) :
    emptyChildWrites L f d ⊆ nodeWrites L f d :=
  scanWrites_subset_nodeWrites hd le_rfl (Nat.le_succ d)

/-- No node changes the original input or any other cell below the workspace. -/
theorem notMem_nodeWrites_before {L f d c : ℕ} (hc : c < f) :
    c ∉ nodeWrites L f d := by
  simp only [nodeWrites, Finset.mem_union, Block.mem_footprint, Block.Owns]; omega

/-- A node preserves every occupied or unoccupied cell of its own request row. -/
theorem notMem_nodeWrites_list {L f d q : ℕ} (hd : d ≤ L) (hq : q < 10 ^ L) :
    f + 4 * (L + 1) + d * 10 ^ L + q ∉ nodeWrites L f d := by
  rw [mem_nodeWrites_iff hd]
  have hnext : d * 10 ^ L + q < (d + 1) * 10 ^ L := by nlinarith only [hq]
  have hvals : d * 10 ^ L + q < (L + 1) * 10 ^ L :=
    hnext.trans_le (Nat.mul_le_mul_right (10 ^ L) (Nat.succ_le_succ hd))
  have hsplit : (L + 1) * 10 ^ L ≤ 2 * (L + 1) * 10 ^ L := by rw [Nat.mul_assoc]; omega
  omega

/-- Returning from a child preserves all four words of every ancestor frame. -/
theorem notMem_nodeWrites_ancestor_frame {L f d e j : ℕ} (hd : d ≤ L) (he : e < d)
    (hj : j < 4) : f + 4 * e + j ∉ nodeWrites L f d := by
  rw [mem_nodeWrites_iff hd]; omega

/-- Returning from a child preserves every value-directory cell in an ancestor's row. -/
theorem notMem_nodeWrites_ancestor_values {L f d e q : ℕ} (hd : d ≤ L) (he : e < d)
    (hq : q < 10 ^ L) :
    f + 4 * (L + 1) + (L + 1) * 10 ^ L + e * 10 ^ L + q ∉ nodeWrites L f d := by
  rw [mem_nodeWrites_iff hd]
  have hlt : e * 10 ^ L + q < d * 10 ^ L :=
    (by nlinarith only [hq] : e * 10 ^ L + q < (e + 1) * 10 ^ L).trans_le
      (Nat.mul_le_mul_right (10 ^ L) he)
  have hprodL := Nat.mul_le_mul_right (10 ^ L) (Nat.le_succ_of_le hd)
  have : (L + 1) * 10 ^ L + e * 10 ^ L + q < 2 * (L + 1) * 10 ^ L := by
    nlinarith only [hlt, hprodL]
  omega

/-! ### Actual return after all ten child terms -/

/-- The stored term counter is read and compared with ten. The controller then either
terminates the root or selects the parent's accumulation phase, within 26 instructions. -/
theorem exec_node_finish {w L f a0 b0 d : ℕ} (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hd : x.regs level = d) (hdL : d ≤ L)
    (hm : x.regs mode = 1) (hterm : x.mem (f + 4 * d + 3) = 10)
    (hw : Fits w (8 * f + 64 * (L + 1) * 10 ^ L + 128)) :
    ∃ y, ExecWithin w step x y 26 ∧ KernelRegs L f a0 b0 y ∧ y.mem = x.mem ∧
      y.regs level = (if d = 0 then 0 else d - 1) ∧
      y.regs mode = (if d = 0 then 1 else 2) ∧
      y.regs active = (if d = 0 then 0 else x.regs active) ∧
      y.regs epoch = x.regs epoch := by
  have hL : L + 1 ≤ (L + 1) * 10 ^ L := by
    nlinarith only [Nat.one_le_pow L 10 (by decide)]
  obtain ⟨u, hu, humem, _, _, _, _, hut, _, _, _, _, _, hureg⟩ :=
    hregs.exec_loadFrame hd hdL hw
  have fixed (i : Fin registers) (hi : ¬LoadFrameLocal i) : u.regs i = x.regs i :=
    hureg i hi
  have hut' : u.regs term = 10 := hut.trans hterm
  have hu0 : u.regs nil = 0 := by regs_frame
  have hu1 : u.regs one = 1 := by regs_frame
  have hu10 : u.regs ten = 10 := by regs_frame
  have hum : u.regs mode = 1 := by regs_frame
  have hud : u.regs level = d := by regs_frame
  obtain ⟨y, hy, hymem, hyl, hym, hya, _⟩ := exec_pop u hu0 hu1
    (hw.of_le (by rw [hud]; nlinarith only [hL, hdL]))
  have hcall : ExecWithin w dispatch u y 6 := hy.branch_neg
    (by simp only [Cond.holds_lt, hut', hu10, lt_self_iff_false, not_false_eq_true])
  have hbranch : ExecWithin w
      (ram[ if mode = nil then [ ⟪enter⟫ ] else [
        if mode = one then [ ⟪dispatch⟫ ] else [ ⟪accumulate⟫ ] ] ]) u y 9 :=
    (hcall.branch_pos (by simp only [Cond.holds_eq, hum, hu1])).branch_neg
      (by simp only [Cond.holds_eq, hum, hu0]; decide)
  have he : ExecWithin w step x y 26 := hu.seq hbranch
  exact ⟨y, he, hregs.of_step he, hymem.trans humem,
    by simpa only [hud] using hyl, by simpa only [hud, hum] using hym,
    by simpa only [hud, fixed active (by decide)] using hya,
    by regs_frame⟩

/-! ### Controller phase after a child returns -/

/-- The complete parent-return phase, including its real frame loads, two mode comparisons,
signed indexed-add loop and stored counter increment. Unselected child cells are not read. -/
theorem exec_node_return {w L f a0 b0 d N k : ℕ} (x : Data registers)
    (hregs : KernelRegs L f a0 b0 x) (hd : x.regs level = d) (hdL : d < L)
    (hm : x.regs mode = 2) (hN : x.mem (f + 4 * d) = N) (hcap : N ≤ 10 ^ L)
    (hterm : x.mem (f + 4 * d + 3) = k) (hk : k < 10)
    (input : ℕ → ℕ) (V B : ℕ → ℤ)
    (hinput : ∀ i < N, x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = input i)
    (hcodes : ∀ i < N, input i < 10 ^ L) (hinj : Set.InjOn input {i | i < N})
    (hparent : ∀ i < N,
      x.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + input i) =
        encode (V (input i)))
    (hchild : ∀ i < N, selected true k (input i) →
      x.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + (d + 1) * 10 ^ L + input i / 10) =
        encode (B (input i / 10)))
    (hV : ∀ i < N, GenericRAM.Signed.Fits w (V (input i)))
    (hB : ∀ i < N, GenericRAM.Signed.Fits w (B (input i / 10)))
    (hw : Fits (w + 2) (8 * f + 64 * (L + 1) * 10 ^ L + 128)) :
    ∃ y, ExecWithin (w + 2) step x y (31 * N + 29) ∧ KernelRegs L f a0 b0 y ∧
      y.regs level = d ∧ y.regs mode = 1 ∧ y.regs active = x.regs active ∧
      y.regs epoch = x.regs epoch ∧
      (∀ i < N,
        y.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + input i) =
          encode (V (input i) + if selected true k (input i) then B (input i / 10) else 0)) ∧
      (∀ j < 3, y.mem (f + 4 * d + j) = x.mem (f + 4 * d + j)) ∧
      y.mem (f + 4 * d + 3) = k + 1 ∧
      (∀ q < 10 ^ L,
        y.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) =
          x.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q)) ∧
      Modifies (nodeWrites L f d) x.mem y.mem := by
  obtain ⟨hpow, hL, hmul⟩ := depth_span_bounds hdL.le
  let vb := f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L
  refine WP.exists_execWithin ?_
  unfold step
  wram_call (hregs.exec_loadFrame hd hdL.le hw)
    with u ⟨humem, huf', huc, _, _, hut, hul', (huv' : u.regs valueBase = vb), _, _, huch', _⟩
  have huc' : u.regs count = N := huc.trans hN
  have hut' : u.regs term = k := hut.trans hterm
  refine WP.branch_eq (by regs_frame : u.regs mode = 2) (by regs_frame : u.regs nil = 0)
    (fun h => by omega) (fun _ => ?_)
  refine WP.branch_eq (by regs_frame : u.regs mode = 2) (by regs_frame : u.regs one = 1)
    (fun h => by omega) (fun _ => ?_)
  unfold accumulate
  wram_call (exec_accumulateLoop u input V B huc'
      (by simpa only [hul', humem] using hinput) hcodes hinj
      (by simpa only [huv', humem] using hparent)
      (by simpa only [huch', humem, hut'] using hchild) hV hB
      (Or.inl (by rw [hul', huv']; dsimp [vb]; nlinarith only [hcap, hpow]))
      (Or.inl (by rw [huv', huch']; dsimp [vb]; nlinarith only []))
      (by regs_frame) (by regs_frame) (by regs_frame)
      (by rw [hul', huv', huch']; dsimp [vb]; fits))
    with v ⟨_, hvmem, hvFrame, _, _⟩
  obtain ⟨hvf, hvt⟩ : v.regs frame = f + 4 * d ∧ v.regs term = k := by regs_frame
  wram_call (exec_advance v (by regs_frame) (by regs_frame)
      (by fits [hvt]) (by fits [hvf]))
    with y ⟨_, hym, hymem, _⟩
  let written := ((range N).filter fun i => selected true k (input i)).image (fun i => vb + input i)
  have hvmem' : v.mem = written.piecewise
      (fun a => encode (V (a - vb) + B ((a - vb) / 10))) x.mem := by
    rwa [huv', hut', humem] at hvmem
  have hyframe : Modifies (Block.mk (f + 4 * d) 4).footprint v.mem y.mem :=
    hymem ▸ hvf ▸ Modifies.write_of_owns (by constructor <;> omega) _
  have hvframe := huv' ▸ humem ▸ hvFrame
  have frameBeforeValue : f + 4 * d + 4 ≤ vb := by dsimp [vb]; omega
  refine ⟨by omega, by regs_frame, by regs_frame, hym, by regs_frame, by regs_frame,
    fun i hi => ?_, fun j hj => ?_, by simp only [hymem, hvf, hvt, Function.update_self],
    fun q _ => ?_, fun c hc => ?_⟩
  · change y.mem (vb + input i) = _
    rw [hyframe _ (by simp only [Block.mem_footprint, Block.Owns]; omega), hvmem']
    by_cases hsel : selected true k (input i)
    · have hmem : vb + input i ∈ written := mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hsel⟩, rfl⟩
      simp only [piecewise, hmem, hsel, ↓reduceIte, Nat.add_sub_cancel_left]
    · have hmem : vb + input i ∉ written := fun h =>
        let ⟨_, hj, hji⟩ := mem_image.mp h; hsel (Nat.add_left_cancel hji ▸ (mem_filter.mp hj).2)
      simpa only [piecewise, hmem, hsel, ↓reduceIte, add_zero] using hparent i hi
  · rw [hymem, hvf, Function.update_of_ne (by omega : f + 4 * d + j ≠ f + 4 * d + 3)]
    exact hvframe _ (by simp only [Block.mem_footprint, Block.Owns]; omega)
  · have hafter : vb + 10 ^ L ≤ f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q := by
      dsimp only [vb]; nlinarith only [hmul]
    exact (hyframe _ (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans
      (hvframe _ (by simp only [Block.mem_footprint, Block.Owns]; omega))
  · refine (hvframe.trans hyframe) c fun hc' => hc ?_
    have hlen := Nat.mul_le_mul_right (10 ^ L) (by omega : 1 ≤ L + 1 - d)
    simp only [nodeWrites, mem_union, Block.mem_footprint, Block.Owns] at hc' ⊢
    rcases hc' with hc' | hc'
    · exact Or.inl (Or.inr ⟨hc'.1, by dsimp [vb] at hc' ⊢; omega⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hc'.1, by omega⟩))

/-! ### Entry and return assertions for the native node induction -/

/-- Entry to one node, as established by the native root scan or a native child push. -/
structure NodeReady (L f a0 b0 n d p E : ℕ) (S : Finset (OutStr n))
    (x : Data registers) : Prop where
  /-- The computed workspace pointers and constant registers. -/
  regs : KernelRegs L f a0 b0 x
  /-- The two tuple lengths agree with the original depth. -/
  depth_add : d + n = L
  /-- The leaf prefix is within its already processed digit space. -/
  prefix_lt : p < 10 ^ d
  /-- The actual cursor points to this frame. -/
  level_eq : x.regs level = d
  /-- This node has not begun its entry phase. -/
  mode_eq : x.regs mode = 0
  /-- The traversal is still active. -/
  active_eq : x.regs active = 1
  /-- Current actual timestamp generation. -/
  epoch_eq : x.regs epoch = E
  /-- Four stored words: count, prefix, stride and first term. -/
  frame : (Block.mk (f + 4 * d) 4).Realizes x.mem ![S.card, p, 10 ^ d, 0]
  /-- The actual list and directory represent exactly the requested numerical codes. -/
  requests : ScanMemory x.mem (f + 4 * (L + 1) + d * 10 ^ L)
    (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L) E (10 ^ L)
    (S.image fun q => (queryIndex q).val)

/-- The spatial and mathematical result of one node. This is a postcondition on the actual
data, with no execution or time claim embedded in it. -/
structure NodeResult (L f a0 b0 n d E : ℕ) (S : Finset (OutStr n))
    (a b : Leaf n → ℤ) (x y : Data registers) : Prop where
  /-- Constant parameters remain unchanged. -/
  regs : KernelRegs L f a0 b0 y
  /-- Return to the parent, keeping zero at the root. -/
  level_eq : y.regs level = if d = 0 then 0 else d - 1
  /-- A parent resumes accumulation after a non-root node. -/
  mode_eq : 0 < d → y.regs mode = 2
  /-- Only returning from the root stops traversal. -/
  active_eq : y.regs active = if d = 0 then 0 else 1
  /-- Timestamp generations do not go backwards. -/
  epoch_le : E ≤ y.regs epoch
  /-- All fresh generations are covered by the remaining-depth allowance. -/
  epoch_upper : y.regs epoch ≤ E + epochAllowance n
  /-- The directory is ready for the next fresh-generation scan. -/
  timestamps : ∀ q < 10 ^ L,
    y.mem (f + 4 * (L + 1) + 2 * (L + 1) * 10 ^ L + q) ≤ y.regs epoch
  /-- Every requested cell holds the existing pruned result, in its original code position. -/
  values : ∀ q ∈ S,
    y.mem (f + 4 * (L + 1) + (L + 1) * 10 ^ L + d * 10 ^ L + (queryIndex q).val) =
      encode (Pruned.result n a b S q)
  /-- Caller memory, including ancestor rows, is preserved outside the concrete node frame. -/
  frame : Modifies (nodeWrites L f d) x.mem y.mem

/-- A ready frame's stored count cannot exceed its actual list row capacity. -/
theorem NodeReady.card_le {L f a0 b0 n d p E : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x) : S.card ≤ 10 ^ L := by
  simpa only [card_image_queryIndex] using h.requests.card_le

/-- The occupied words of the actual row encode exactly the requested output strings. -/
theorem NodeReady.image_read {L f a0 b0 n d p E : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x) :
    (Finset.range S.card).image (fun i =>
      x.mem (f + 4 * (L + 1) + d * 10 ^ L + i)) =
        S.image (fun q => (queryIndex q).val) := by
  simpa only [card_image_queryIndex] using h.requests.image_read

/-- Every occupied source-list word comes from one of the requested mathematical outputs. -/
theorem NodeReady.exists_of_read {L f a0 b0 n d p E i : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x) (hi : i < S.card) :
    ∃ q ∈ S, (queryIndex q).val = x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) :=
  Finset.mem_image.mp (h.image_read ▸ Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

/-- Actual query words fit the remaining query space, not only the original workspace row. -/
theorem NodeReady.read_lt {L f a0 b0 n d p E i : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x) (hi : i < S.card) :
    x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) < 10 ^ n := by
  obtain ⟨q, _, hq⟩ := h.exists_of_read hi
  exact hq ▸ (queryIndex q).isLt

/-- Every requested output occurs at a concrete occupied position of the native list. -/
theorem NodeReady.exists_read {L f a0 b0 n d p E : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x) {q : OutStr n} (hq : q ∈ S) :
    ∃ i < S.card, x.mem (f + 4 * (L + 1) + d * 10 ^ L + i) = (queryIndex q).val := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (h.image_read ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  exact ⟨i, Finset.mem_range.mp hi, he⟩

/-- Distinct occupied positions cannot name the same parent query. -/
theorem NodeReady.injOn_read {L f a0 b0 n d p E : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x) :
    Set.InjOn (fun i => x.mem (f + 4 * (L + 1) + d * 10 ^ L + i)) {i | i < S.card} := by
  simpa only [card_image_queryIndex] using h.requests.injOn_read

/-- Each strided input address remains inside the original input block below the workspace. -/
theorem NodeReady.source_before {L f a0 b0 n d p E base : ℕ} {S : Finset (OutStr n)}
    {x : Data registers} (h : NodeReady L f a0 b0 n d p E S x)
    (hbase : base + 10 ^ L ≤ f) (v : Leaf n) :
    base + p + 10 ^ d * (Encoding.leafIndex v).val < f := by
  have hs : (10 : ℕ) ^ d * 10 ^ n = 10 ^ L := by rw [← pow_add, h.depth_add]
  have hv := leafAddress_lt h.prefix_lt hs v
  omega

/-- The terminal node proof obtains its signed fits from the common original magnitude
envelope. The same returned memory satisfies the result and the charged native execution prefix. -/
theorem exec_ready_zero {w L f a0 b0 d p E A B : ℕ} (S : Finset (OutStr 0))
    (a b : Leaf 0 → ℤ) (x : Data registers) (hx : NodeReady L f a0 b0 0 d p E S x)
    (hleft : ∀ v, x.mem (a0 + p + 10 ^ d * (Encoding.leafIndex v).val) = encode (a v))
    (hright : ∀ v, x.mem (b0 + p + 10 ^ d * (Encoding.leafIndex v).val) = encode (b v))
    (ha : ∀ v, |a v| ≤ (A : ℤ)) (hb : ∀ v, |b v| ≤ (B : ℤ))
    (hw : 0 < w) (hmag : magnitudeBound L A B < 2 ^ (w - 1))
    (hfit : Fits (w + 2) (nodeBudget L f a0 b0 E 0)) :
    ∃ y, NodeResult L f a0 b0 0 d E S a b x y ∧
      LoopPrefix (w + 2) (.lt nil active) step x y (traceWeight S) := by
  obtain rfl : d = L := (Nat.add_zero d).symm.trans hx.depth_add
  have henv := magnitudeBound_fits hw hmag
  have hi : (Encoding.leafIndex (Fin.elim0 : Leaf 0)).val = 0 := by decide
  have hA : x.mem (a0 + p) = encode (a Fin.elim0) := by
    simpa only [hi, Nat.mul_zero, Nat.add_zero] using hleft Fin.elim0
  have hB : x.mem (b0 + p) = encode (b Fin.elim0) := by
    simpa only [hi, Nat.mul_zero, Nat.add_zero] using hright Fin.elim0
  have hpref : x.mem (f + 4 * d + 1) = p := hx.frame 1
  have hpow : 1 ≤ (10 : ℕ) ^ d := Nat.one_le_pow d _ (by decide)
  have hL : d + 1 ≤ (d + 1) * 10 ^ d := by nlinarith only [hpow]
  obtain ⟨y, hregs, hyl, hym, hya, hye, hmarks, hvalue, hframe, _, hrun⟩ :=
    exec_node_zero (fits_left henv (ha Fin.elim0)) (fits_right henv (hb Fin.elim0))
      (fits_product henv (ha Fin.elim0) (hb Fin.elim0)) S x hx.regs hx.level_eq
      hx.mode_eq hx.active_eq (hx.frame 0) hpref hA hB hx.epoch_eq hx.requests.stamp_le
      (hfit.of_le (by
        unfold nodeBudget
        rw [epochAllowance_zero]
        nlinarith only [hpow, hL, hx.prefix_lt]))
  refine ⟨y, ⟨hregs, hyl, fun hLpos => ?_, hya, by omega, ?_, fun q hq => hye ▸ hmarks q hq,
    hvalue, hframe⟩, hrun⟩
  · simpa only [ite_eq_right hLpos.ne'] using hym
  · simp only [hye, epochAllowance_zero, Nat.add_zero, le_refl]

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.PrunedQuery
