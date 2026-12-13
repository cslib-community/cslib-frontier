/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Program
import CslibFrontier.Computability.WordRAM.Power.Rename
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Strassen envelopes, explicit frame access, root setup, and stack invariants

Original-parameter magnitude and address envelopes, seven-word frame store/load lemmas via
`Cslib.WordRAM.storeRecord` and `Cslib.WordRAM.loadRecord`, native root initialization via
`Power.program`, and the intermediate state structures (`NodeLayout`, `NodeHeader`, `NodeReady`,
`NodeWrites`, `NodeResult`) together with the native instruction budget `traceBudget`.

The factor two in `magnitudeBound` leaves room to bound an accumulated quarter and its next child
separately, giving polynomial `16^k` growth in the padded matrix side. Root readiness follows
from `exec_setup`; child readiness is derived from actual operand writes and frame pushes.

## Main definitions

* `magnitudeBound`, `addressBound`: original-parameter signed magnitude and address envelopes.
* `field`, `LoadLocal`: seven-word explicit frame field ordering and load register footprint.
* `NodeLayout`, `NodeHeader`, `NodeReady`, `NodeWrites`, `NodeResult`: explicit-stack invariants
  and postconditions for one recursive node.
* `traceBudget`: native instruction budget established by the controller traversal proof.

## Main results

* `exec_storeFrame`, `exec_loadFrame`, `exec_loadCurrent`: charged seven-word frame access.
* `exec_setup`, `exec_setup_ready`: native root power computation and root-frame initialization.
* `traceBudget_potential_le`: `O(7^k)` arithmetic bound for `traceBudget`.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM

/-- An input-derived envelope for every signed arithmetic operand in a depth-k node. -/
@[expose] def magnitudeBound (p A B k : ℕ) : ℕ :=
  2 * CyclicConvolution.magnitudeBound p A B * 16 ^ k

/-- A uniform address envelope for the current node and all its actual descendant frames.
`frames` is the first stack address; coefficient scratch ends before it. -/
@[expose] def addressBound (frames frame k : ℕ) : ℕ := frames + frame + 7 * (k + 1) + 16

/-- There is always positive signed slack, even for zero original coefficient arrays. -/
theorem magnitudeBound_pos (p A B k : ℕ) : 0 < magnitudeBound p A B k := by
  unfold magnitudeBound CyclicConvolution.magnitudeBound
  positivity

/-- Twice the scalar convolution bound fits the node magnitude envelope at every depth. -/
theorem two_scalar_le_magnitudeBound (p A B k : ℕ) :
    2 * CyclicConvolution.magnitudeBound p A B ≤ magnitudeBound p A B k := by
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- Stepping up one recursion level multiplies the scalar factor in `magnitudeBound` by `16`. -/
theorem magnitudeBound_succ (p A B k : ℕ) :
    magnitudeBound p A B (k + 1) = 32 * CyclicConvolution.magnitudeBound p A B * 16 ^ k := by
  rw [magnitudeBound, pow_succ]
  ring

/-- Both native operand-form sums have enough signed range. -/
theorem forms_le_magnitudeBound (p A B k : ℕ) :
    A + A ≤ magnitudeBound p A B k ∧ B + B ≤ magnitudeBound p A B k := by
  have hm := two_scalar_le_magnitudeBound p A B k
  have ha := CyclicConvolution.le_magnitudeBound_left p A B
  have hb := CyclicConvolution.le_magnitudeBound_right p A B
  omega

/-- Original coefficient operands fit the node envelope at every depth. -/
theorem inputs_le_magnitudeBound (p A B k : ℕ) :
    A ≤ magnitudeBound p A B k ∧ B ≤ magnitudeBound p A B k := by
  have h := forms_le_magnitudeBound p A B k
  omega

/-- At scalar leaves the original cyclic kernel admission follows from the node admission. -/
theorem scalar_le_magnitudeBound (p A B : ℕ) :
    CyclicConvolution.magnitudeBound p A B ≤ magnitudeBound p A B 0 := by
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (two_scalar_le_magnitudeBound p A B 0)

/-- Every child's envelope follows from the original parent's, including doubled input forms. -/
theorem child_magnitudeBound_le (p A B k : ℕ) :
    magnitudeBound p (2 * A) (2 * B) k ≤ magnitudeBound p A B (k + 1) := by
  rw [magnitudeBound_succ, magnitudeBound]
  refine Nat.mul_le_mul_right (16 ^ k) ?_
  unfold CyclicConvolution.magnitudeBound
  nlinarith [Nat.zero_le ((p + 1) * (A * B))]

/-- Four previous child contributions and one next contribution fit without relying on
an unproved cancellation or sparsity bound. -/
theorem accumulation_le_magnitudeBound (p A B k : ℕ) :
    5 * (p * ((2 * A) * (2 * B)) * 16 ^ k) ≤ magnitudeBound p A B (k + 1) := by
  rw [show 5 * (p * ((2 * A) * (2 * B)) * 16 ^ k) = 20 * (p * (A * B)) * 16 ^ k by ring,
    magnitudeBound_succ]
  refine Nat.mul_le_mul_right (16 ^ k) ?_
  unfold CyclicConvolution.magnitudeBound
  nlinarith [Nat.zero_le (A * B)]

/-- The actual child-buffer advancement and its child size exactly fill the parent scratch span. -/
theorem child_scratch_end (scratch p k : ℕ) :
    scratch + 3 * (4 ^ k * p) + 4 ^ k * p = scratch + 4 ^ (k + 1) * p := by
  rw [pow_succ]
  ring

/-- An actual seven-word push leaves the numerical descendant address envelope unchanged. -/
theorem addressBound_child (frames frame k : ℕ) :
    addressBound frames (frame + 7) k = addressBound frames frame (k + 1) := by
  unfold addressBound
  ring

/-- The fixed order of the seven register fields stored in an explicit frame. -/
@[expose] def field : Fin 7 → Fin 64
  | 0 => Reg.inputA
  | 1 => Reg.inputB
  | 2 => Reg.output
  | 3 => Reg.scratch
  | 4 => Reg.depth
  | 5 => Reg.size
  | 6 => Reg.phase

/-- Store every current field, charge all seven stores and all seven address instructions,
and preserve memory outside exactly this frame. -/
theorem exec_storeFrame {w : ℕ} (x : Data 64) (h1 : x.regs Reg.one = 1)
    (hfit : Fits w (x.regs Reg.frame + 7)) :
    ∃ y, ExecWithin w storeFrame x y 14 ∧
      (∀ j : Fin 7, y.mem (x.regs Reg.frame + j.val) = x.regs (field j)) ∧
      (∀ a, a < x.regs Reg.frame ∨ x.regs Reg.frame + 7 ≤ a → y.mem a = x.mem a) ∧
      ∀ i, i ≠ Reg.address → y.regs i = x.regs i := by
  obtain ⟨y, hy, hymem, hymod, _, hyregs⟩ := storeRecord_exec (w := w) Reg.frame Reg.address
    Reg.one field x (by decide) (by decide) h1 (by fits)
  exact ⟨y, hy.within, fun j => by rw [hymem, writeWords_add_fin], fun a ha =>
    hymod a (by simp only [Block.mem_footprint, Block.Owns]; omega), hyregs⟩

/-- Registers loaded by the actual frame-read block, including its address temporary. -/
@[expose] def LoadLocal (i : Fin 64) : Prop := i = Reg.address ∨ 32 ≤ i.val ∧ i.val ≤ 38

instance (i : Fin 64) : Decidable (LoadLocal i) :=
  inferInstanceAs (Decidable (i = Reg.address ∨ 32 ≤ i.val ∧ i.val ≤ 38))

/-- Read every field from the actual current frame in fourteen instructions, without stores. -/
theorem exec_loadFrame {w : ℕ} (x : Data 64) (h1 : x.regs Reg.one = 1)
    (hfit : Fits w (x.regs Reg.frame + 7)) :
    ∃ y, ExecWithin w loadFrame x y 14 ∧ y.mem = x.mem ∧
      (∀ j : Fin 7, y.regs (field j) = x.mem (x.regs Reg.frame + j.val)) ∧
      ∀ i, ¬LoadLocal i → y.regs i = x.regs i := by
  obtain ⟨y, hy, hymem, hyfields, _, hyregs⟩ := loadRecord_exec (w := w) Reg.frame Reg.address
    Reg.one field x (by decide) (by decide) (by decide) (by decide) h1 (by fits)
  refine ⟨y, hy.within, hymem, hyfields, fun i hi => hyregs i ?_⟩
  rintro (rfl | ⟨j, rfl⟩)
  · exact hi (Or.inl rfl)
  · revert hi; revert j; decide

/-- Loading a frame just stored by the controller restores the same current parameters.
This assertion is produced by native setup/push and maintained by the node proof. -/
theorem exec_loadCurrent {w : ℕ} (x : Data 64) (h1 : x.regs Reg.one = 1)
    (hfit : Fits w (x.regs Reg.frame + 7))
    (hframe : ∀ j : Fin 7, x.mem (x.regs Reg.frame + j.val) = x.regs (field j)) :
    ∃ y, ExecWithin w loadFrame x y 14 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ Reg.address → y.regs i = x.regs i := by
  obtain ⟨y, hy, hymem, hyregs⟩ := loadRecord_exec_self (w := w) Reg.frame Reg.address Reg.one
    field x (by decide) (by decide) (by decide) (by decide) h1 hframe (by fits)
  exact ⟨y, hy.within, hymem, hyregs⟩

/-- Compute the runtime length, constants and explicit root frame in at most `4L+30`
instructions, including the actual power call and every frame store. -/
theorem exec_setup {w : ℕ} (x : Data 64)
    (hw : Fits w (x.regs Reg.scratch + x.regs Reg.modulus * 4 ^ x.regs Reg.depth +
      4 ^ x.regs Reg.depth + x.regs Reg.depth + 16)) :
    ∃ y, ExecWithin w setup x y (4 * x.regs Reg.depth + 30) ∧
      y.regs Reg.size = x.regs Reg.modulus * 4 ^ x.regs Reg.depth ∧
      y.regs Reg.frames = x.regs Reg.scratch + x.regs Reg.modulus * 4 ^ x.regs Reg.depth ∧
      y.regs Reg.frame = y.regs Reg.frames ∧ y.regs Reg.phase = 0 ∧ y.regs Reg.active = 1 ∧
      y.regs Reg.zero = 0 ∧ y.regs Reg.one = 1 ∧ y.regs Reg.four = 4 ∧
      y.regs Reg.frameWidth = 7 ∧
      (∀ i, i ∈ [Reg.inputA, Reg.inputB, Reg.output, Reg.scratch, Reg.depth, Reg.modulus] →
        y.regs i = x.regs i) ∧
      (∀ j : Fin 7, y.mem (y.regs Reg.frame + j.val) = y.regs (field j)) ∧
      ∀ a, a < y.regs Reg.frame ∨ y.regs Reg.frame + 7 ≤ a → y.mem a = x.mem a := by
  have hpow : 0 < 4 ^ x.regs Reg.depth := by positivity
  have h7 : Fits w 7 := hw.of_le (by omega)
  have hmul := Nat.mul_comm (4 ^ x.regs Reg.depth) (x.regs Reg.modulus)
  have hsize : Fits w (4 ^ x.regs Reg.depth * x.regs Reg.modulus) := by fits [hpow, hmul]
  have hframe_fit : Fits w (x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus) := by
    fits [hpow, hmul]
  unfold setup powerArguments locateRoot
  wram_exec
  refine WP.name fun r hr => ?_
  let f : Fin 5 → Fin 64 := Fin.castLE (by decide)
  wram_call (Power.exec_rename f (Fin.castLE_injective _) 4 (x.regs Reg.depth) (by decide) r
    (by simp +decide [hr, f, Power.base, Reg.powerBase, Reg.powerExponent])
    (by simp [hr, f, Power.exponent, Reg.powerExponent]) (hw.of_le (by omega)))
    with s ⟨hsvalue, _, _, hsmem, _, _, hframe⟩
  have hsval : s.regs Reg.powerValue = 4 ^ x.regs Reg.depth := hsvalue
  wram_exec * [hr]
  refine WP.name fun u hu => ?_
  wram_call (exec_storeFrame u (by rw [hu]; regs_frame)
    (by wram_simp [hu]; exact hw.of_le (by omega)))
    with y ⟨values, frame, regs⟩
  have hyframe : y.regs Reg.frame =
      x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus := by rw [hu] at *; regs_frame
  have hyframes : y.regs Reg.frames =
      x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus := by rw [hu] at *; regs_frame
  refine ⟨by omega, ?_, by simpa only [Nat.mul_comm] using hyframes, hyframe.trans hyframes.symm,
    by rw [hu] at *; regs_frame, by rw [hu] at *; regs_frame,
    by rw [hu, hr] at *; regs_frame, by rw [hu, hr] at *; regs_frame,
    by rw [hu, hr] at *; regs_frame, by rw [hu, hr] at *; regs_frame, ?_, ?_, ?_⟩
  · have : y.regs Reg.size = 4 ^ x.regs Reg.depth * x.regs Reg.modulus := by
      rw [hu] at *; regs_frame
    simpa only [Nat.mul_comm] using this
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hu, hr] at *; regs_frame)
  · intro j
    rw [regs Reg.frame (by decide), values j, regs (field j) (by fin_cases j <;> decide)]
  · intro a ha
    have huframe : u.regs Reg.frame =
        x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus := by wram_simp [hu]
    rw [frame a (by simpa only [hyframe, huframe] using ha)]
    simpa only [hu, hr, Data.set_mem] using congrFun hsmem a

/-- Numerical separation maintained by the actual Strassen buffers and frame stack. -/
structure NodeLayout (p k a b out scratch frames frame : ℕ) : Prop where
  /-- Scalar cyclic ring length is positive. -/
  modulus_pos : 0 < p
  /-- The complete first input is protected below current scratch. -/
  left_before : a + 4 ^ k * p ≤ scratch
  /-- The complete second input is protected below current scratch. -/
  right_before : b + 4 ^ k * p ≤ scratch
  /-- The output also ends before current scratch. -/
  output_before : out + 4 ^ k * p ≤ scratch
  /-- Recursive coefficient buffers end before the actual stack base. -/
  scratch_before : scratch + 4 ^ k * p ≤ frames
  /-- Older frames precede the current frame. -/
  frames_before : frames ≤ frame
  /-- The output is disjoint from the first input. -/
  left_disjoint : a + 4 ^ k * p ≤ out ∨ out + 4 ^ k * p ≤ a
  /-- The output is disjoint from the second input. -/
  right_disjoint : b + 4 ^ k * p ≤ out ∨ out + 4 ^ k * p ≤ b

/-- The actual three-buffer advancement gives the child all separation properties. -/
theorem NodeLayout.child {p k a b out scratch frames frame : ℕ}
    (h : NodeLayout p (k + 1) a b out scratch frames frame) :
    NodeLayout p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
      (scratch + 3 * (4 ^ k * p)) frames (frame + 7) := by
  have hf := h.frames_before
  exact ⟨h.modulus_pos, by omega, by omega, by omega,
    by simpa only [child_scratch_end] using h.scratch_before, by omega,
    Or.inl (by omega), Or.inl (by omega)⟩

/-- Every index of either input array lies outside the output block and strictly below `scratch`. -/
theorem NodeLayout.input_outside {p k a b out scratch frames frame i : ℕ}
    (hl : NodeLayout p k a b out scratch frames frame) (hi : i < 4 ^ k * p) :
    ((a + i < out ∨ out + 4 ^ k * p ≤ a + i) ∧ a + i < scratch) ∧
      ((b + i < out ∨ out + 4 ^ k * p ≤ b + i) ∧ b + i < scratch) := by
  have ha := hl.left_before
  have hb := hl.right_before
  refine ⟨⟨?_, by omega⟩, ⟨?_, by omega⟩⟩
  · rcases hl.left_disjoint with h | h <;> omega
  · rcases hl.right_disjoint with h | h <;> omega

/-- Both input arrays lie outside the current output block, so any state whose memory agrees
outside `[out, out + 4 ^ k * p)` retains both input arrays. -/
theorem NodeLayout.inputs_of_outside {p k a b out scratch frames frame : ℕ}
    (hl : NodeLayout p k a b out scratch frames frame) {μ ν : ℕ → ℕ}
    (hν : ∀ d, d < out ∨ out + 4 ^ k * p ≤ d → ν d = μ d) :
    (∀ i < 4 ^ k * p, ν (a + i) = μ (a + i)) ∧
      (∀ i < 4 ^ k * p, ν (b + i) = μ (b + i)) :=
  ⟨fun _ hi => hν _ (hl.input_outside hi).1.1,
    fun _ hi => hν _ (hl.input_outside hi).2.1⟩

/-- Both parent input arrays precede `scratch` and `frame` and are disjoint from `out`, so
stage executions that modify only output, child scratch and current/child frame preserve them. -/
theorem NodeLayout.inputs_of_stage {p k a b out scratch frames frame : ℕ}
    (hl : NodeLayout p (k + 1) a b out scratch frames frame) {μ ν : ℕ → ℕ}
    (hν : ∀ d, (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) →
      (d < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ d) →
      (d < frame + 6 ∨ frame + 14 ≤ d) → ν d = μ d) :
    (∀ i < 4 ^ (k + 1) * p, ν (a + i) = μ (a + i)) ∧
      (∀ i < 4 ^ (k + 1) * p, ν (b + i) = μ (b + i)) := by
  have hs := hl.scratch_before
  have hf := hl.frames_before
  exact ⟨fun _ hi =>
      have h := (hl.input_outside hi).1
      hν _ h.1 (Or.inl h.2) (Or.inl (by omega)),
    fun _ hi =>
      have h := (hl.input_outside hi).2
      hν _ h.1 (Or.inl h.2) (Or.inl (by omega))⟩

/-- Current matrix parameters and fixed controller constants, before phase-specific work. -/
structure NodeHeader (p k a b out scratch frames frame : ℕ) (x : Data 64) : Prop where
  /-- First input pointer. -/
  inputA_eq : x.regs Reg.inputA = a
  /-- Second input pointer. -/
  inputB_eq : x.regs Reg.inputB = b
  /-- Output pointer. -/
  output_eq : x.regs Reg.output = out
  /-- Current scratch pointer. -/
  scratch_eq : x.regs Reg.scratch = scratch
  /-- Actual runtime cyclic length. -/
  modulus_eq : x.regs Reg.modulus = p
  /-- Current depth. -/
  depth_eq : x.regs Reg.depth = k
  /-- Actual computed coefficient-array length. -/
  size_eq : x.regs Reg.size = 4 ^ k * p
  /-- First real frame address. -/
  frames_eq : x.regs Reg.frames = frames
  /-- Current real frame address. -/
  frame_eq : x.regs Reg.frame = frame
  /-- Current traversal is active. -/
  active_eq : x.regs Reg.active = 1
  /-- Raw/canonical zero constant. -/
  zero_eq : x.regs Reg.zero = 0
  /-- Counter constant. -/
  one_eq : x.regs Reg.one = 1
  /-- Quadrant radix. -/
  four_eq : x.regs Reg.four = 4
  /-- Real frame width. -/
  frameWidth_eq : x.regs Reg.frameWidth = 7

/-- Reuse the common header after a real helper call preserving its high register bank. -/
theorem NodeHeader.of_regs_eq {p k a b out scratch frames frame : ℕ} {x y : Data 64}
    (h : NodeHeader p k a b out scratch frames frame x)
    (hr : ∀ i, 32 ≤ i.val → i.val < 50 → y.regs i = x.regs i) :
    NodeHeader p k a b out scratch frames frame y := by regs_frame

/-- Frame loads and output clearing may change the two cursors, which are not parameters
of the current node. All actual header fields are preserved. -/
theorem NodeHeader.of_regs_eq_cursors {p k a b out scratch frames frame : ℕ} {x y : Data 64}
    (h : NodeHeader p k a b out scratch frames frame x)
    (hr : ∀ i, i ≠ Reg.address → i ≠ Reg.index → y.regs i = x.regs i) :
    NodeHeader p k a b out scratch frames frame y := by regs_frame

/-- Actual current fields and frame words at a newly entered root or pushed child. -/
structure NodeReady (p k a b out scratch frames frame : ℕ) (x : Data 64) : Prop
    extends NodeHeader p k a b out scratch frames frame x where
  /-- Entry dispatch phase. -/
  phase_eq : x.regs Reg.phase = 0
  /-- Words actually written by native root setup or child push. -/
  frame_words : ∀ j : Fin 7, x.mem (frame + j.val) = x.regs (field j)

/-- Only current output, recursive coefficient scratch and current/descendant frames may
change during this node. Older parent frames are protected. -/
@[expose] def NodeWrites (p k out scratch frames frame a : ℕ) : Prop :=
  (out ≤ a ∧ a < out + 4 ^ k * p) ∨ (scratch ≤ a ∧ a < frames) ∨
    (frame ≤ a ∧ a < frame + 7 * (k + 1))

/-- Semantic/memory result of a node return, independent of an execution or time claim. -/
structure NodeResult (p k out scratch frames frame : ℕ)
    (u v : ℕ → ℤ) (x y : Data 64) : Prop where
  /-- Every actual result coefficient agrees with the existing finite product. -/
  values : ∀ i < 4 ^ k * p, y.mem (out + i) =
    Signed.encode (Cslib.Algorithms.MatrixMultiplication.Strassen.multiply p k u v i)
  /-- Actual preserved caller/parent memory. -/
  outside : ∀ a, ¬NodeWrites p k out scratch frames frame a → y.mem a = x.mem a
  /-- The current output pointer is the returned native address. -/
  output_eq : y.regs Reg.output = out
  /-- The cyclic length is preserved. -/
  modulus_eq : y.regs Reg.modulus = p
  /-- Root stack address is preserved. -/
  frames_eq : y.regs Reg.frames = frames
  /-- The actual return is a parent pop or the unchanged root pointer. -/
  frame_eq : y.regs Reg.frame = if frames < frame then frame - 7 else frame
  /-- Only root return clears the actual traversal flag. -/
  active_eq : y.regs Reg.active = if frames < frame then 1 else 0
  /-- Raw/canonical zero survives all low-bank helper calls. -/
  zero_eq : y.regs Reg.zero = 0
  /-- Counter constant survives. -/
  one_eq : y.regs Reg.one = 1
  /-- Quadrant radix survives. -/
  four_eq : y.regs Reg.four = 4
  /-- Frame width survives. -/
  frameWidth_eq : y.regs Reg.frameWidth = 7

/-- Native instruction budget established by the subsequent controller composition proof.
Its definition alone supplies no execution or source Light instruction-count theorem. -/
@[expose] def traceBudget (p : ℕ) : ℕ → ℕ
  | 0 => 42 * p * p + 9 * p + 28
  | k + 1 => 7 * traceBudget p k + 692 * (4 ^ k * p) + 900

/-- Arithmetic bound for the native budget. The strengthened potential pays the linear
quarter-size work; the actual execution theorem is proved separately in `Strassen.Exec`. -/
theorem traceBudget_potential_le (p k : ℕ) :
    traceBudget p k + 231 * p * 4 ^ k + 150 ≤ (42 * p * p + 240 * p + 178) * 7 ^ k := by
  induction k with
  | zero => simp only [traceBudget, pow_zero, Nat.mul_one]; omega
  | succ k ih =>
    calc _ ≤ traceBudget p (k + 1) + 231 * p * 4 ^ (k + 1) + 150 + p * 4 ^ k :=
          Nat.le_add_right _ _
      _ = 7 * (traceBudget p k + 231 * p * 4 ^ k + 150) := by rw [traceBudget, pow_succ]; ring
      _ ≤ 7 * ((42 * p * p + 240 * p + 178) * 7 ^ k) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- The actual native setup constructs root readiness, rather than taking it as a premise. -/
theorem exec_setup_ready {w : ℕ} (x : Data 64)
    (hw : Fits w (x.regs Reg.scratch + x.regs Reg.modulus * 4 ^ x.regs Reg.depth +
      4 ^ x.regs Reg.depth + x.regs Reg.depth + 16)) :
    ∃ y, ExecWithin w setup x y (4 * x.regs Reg.depth + 30) ∧
      NodeReady (x.regs Reg.modulus) (x.regs Reg.depth) (x.regs Reg.inputA)
        (x.regs Reg.inputB) (x.regs Reg.output) (x.regs Reg.scratch)
        (x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus)
        (x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus) y ∧
      ∀ a, a < y.regs Reg.frame ∨ y.regs Reg.frame + 7 ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, hy, hsize, hframes, hframe, hphase, hactive, hzero, hone, hfour, hwidth,
    hparams, hfields, hmem⟩ := exec_setup x hw
  have hf : y.regs Reg.frame =
      x.regs Reg.scratch + 4 ^ x.regs Reg.depth * x.regs Reg.modulus := by
    simpa only [Nat.mul_comm] using hframe.trans hframes
  exact ⟨y, hy, {
    inputA_eq := hparams _ (by decide)
    inputB_eq := hparams _ (by decide)
    output_eq := hparams _ (by decide)
    scratch_eq := hparams _ (by decide)
    modulus_eq := hparams _ (by decide)
    depth_eq := hparams _ (by decide)
    size_eq := by simpa only [Nat.mul_comm] using hsize
    frames_eq := by simpa only [Nat.mul_comm] using hframes
    frame_eq := hf
    phase_eq := hphase
    active_eq := hactive
    zero_eq := hzero
    one_eq := hone
    four_eq := hfour
    frameWidth_eq := hwidth
    frame_words := by simpa only [hf] using hfields }, hmem⟩

end Cslib.Algorithms.WordRAM.Strassen
