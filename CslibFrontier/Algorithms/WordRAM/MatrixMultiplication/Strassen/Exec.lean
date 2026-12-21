/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Stages
public import CslibFrontier.Computability.WordRAM.LoopPrefix
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Complete native cyclic-coefficient Strassen execution

The actual fixed program computes its root power/size and frame address, initializes the
dirty root frame, executes all seven-product recursion through the explicit native stack,
and exits the real controller loop. This module combines the depth-zero base case, parent-frame
restoration, pending-child invariants, parent resumption steps, the full depth/phase traversal
induction, and the top-level caller theorem.

Callers supply ordinary pointers and canonical signed coefficient arrays with numerical
separation and fits. No layout, multiplication, execution or time certificate is an algorithm
argument. The result agrees with the existing finite Strassen recursion, whose separate
correctness theorem identifies cyclic-ring matrix product.

The CountPrime product uses this kernel on its prepared coefficient arrays.

## Main definitions

* `PendingChild`: invariant relating a newly pushed child state to its protected parent data.

## Main results

* `exec_ready_zero`: depth-zero scalar base case of the loop-prefix traversal induction.
* `exec_restore_parent`: reload of the protected parent frame after a child returns.
* `exec_first_pending`, `exec_step_resume_next`, `exec_step_resume_finish`: parent entry and
  resumption iterations across the seven recursive children.
* `exec_ready`: complete recursive loop-prefix traversal of any ready node.
* `exec`, `exec_budget_le`: complete native Strassen execution and `O(p² · 7^k)` instruction bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- The all-coefficient native scalar node, with its actual return and complete footprint.
No multiplication or execution field occurs in its hypotheses. -/
theorem exec_ready_zero {w p A B a b out scratch frames frame : ℕ}
    (x : Data 64) (u v : ℕ → ℤ) (hx : NodeReady p 0 a b out scratch frames frame x)
    (hl : NodeLayout p 0 a b out scratch frames frame)
    (hu : ∀ i < p, (u i).natAbs ≤ A) (hv : ∀ i < p, (v i).natAbs ≤ B)
    (hleft : ∀ i < p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B 0 : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame 0)) :
    ∃ y, NodeResult p 0 out scratch frames frame u v x y ∧
      LoopPrefix (w + 2) (.lt Reg.zero Reg.active) step x y (traceBudget p 0) := by
  have hs : scratch + p ≤ frames := by simpa only [pow_zero, Nat.one_mul] using hl.scratch_before
  have ha : a + p ≤ scratch := by simpa only [pow_zero, Nat.one_mul] using hl.left_before
  have hb : b + p ≤ scratch := by simpa only [pow_zero, Nat.one_mul] using hl.right_before
  have ho : out + p ≤ scratch := by simpa only [pow_zero, Nat.one_mul] using hl.output_before
  have hf := hl.frames_before
  have hcyclic : GenericRAM.Signed.Fits w (CyclicConvolution.magnitudeBound p A B : ℤ) :=
    hmag.of_natAbs_le (by
      rw [Int.natAbs_natCast]
      exact scalar_le_magnitudeBound p A B)
  obtain ⟨y, hy, values, outside, hyframe, hyactive, hyregs⟩ := exec_step_leaf x u v
    hx.zero_eq hx.one_eq hx.frameWidth_eq hx.depth_eq
    (by simpa only [hx.frame_eq] using hx.frame_words)
    (by rw [hx.frame_eq]; exact haddr.of_le (by unfold addressBound; omega))
    hx.modulus_eq hcyclic hu hv
    (by simpa only [hx.inputA_eq] using hleft)
    (by simpa only [hx.inputB_eq] using hright)
    (haddr.of_le (by unfold addressBound; omega))
    (by rw [hx.inputA_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (by rw [hx.inputB_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (by rw [hx.output_eq]; exact haddr.of_le (by unfold addressBound; omega))
    (by simpa only [hx.inputA_eq, hx.output_eq, pow_zero, Nat.one_mul] using hl.left_disjoint)
    (by simpa only [hx.inputB_eq, hx.output_eq, pow_zero, Nat.one_mul] using hl.right_disjoint)
  refine ⟨y, ⟨?_, fun q hq => outside q ?_, by regs_frame, by regs_frame, by regs_frame,
    by simpa only [hx.frames_eq, hx.frame_eq] using hyframe,
    by simpa only [hx.frames_eq, hx.frame_eq, hx.active_eq] using hyactive,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩, ?_⟩
  · simpa only [hx.output_eq, pow_zero, Nat.one_mul,
      Cslib.Algorithms.MatrixMultiplication.Strassen.multiply] using values
  · have hno : ¬(out ≤ q ∧ q < out + p) := fun h =>
      hq (Or.inl (by simpa only [pow_zero, Nat.one_mul] using h))
    rw [hx.output_eq]; omega
  · have hc : (Cond.lt Reg.zero Reg.active).Holds x := by
      simp only [Cond.holds_lt, hx.zero_eq, hx.active_eq]; decide
    exact (LoopPrefix.single hc hy).mono (by simp only [traceBudget]; lia)

/-- Every earlier parent word is outside the child's actual write footprint. -/
theorem NodeResult.parent_frame {p k a b out scratch frames frame : ℕ}
    {u v : ℕ → ℤ} {x y : Data 64}
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (h : NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7) u v x y) (j : Fin 7) :
    y.mem (frame + j.val) = x.mem (frame + j.val) := by
  apply h.outside
  have hs := hl.scratch_before
  have hf := hl.frames_before
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  rw [hsize] at hs
  unfold NodeWrites
  omega

/-- Read the real saved parent frame after the actual child return. Every parent parameter,
return phase and frame-readback fact follows from the charged loads and protected words. -/
theorem exec_restore_parent {w p k a b out scratch frames frame : ℕ}
    (phase : Fin 7) (parent child returned : Data 64) (u v : ℕ → ℤ)
    (hp : NodeHeader p (k + 1) a b out scratch frames frame parent)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hchild : NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7) u v child returned)
    (hwords : ∀ j : Fin 7, child.mem (frame + j.val) =
      if j.val = 6 then phase.val + 1 else parent.regs (field j))
    (haddr : Fits w (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin w loadFrame returned y 14 ∧ y.mem = returned.mem ∧
      NodeHeader p (k + 1) a b out scratch frames frame y ∧
      y.regs Reg.phase = phase.val + 1 ∧
      (∀ j : Fin 7, y.mem (frame + j.val) = y.regs (field j)) ∧
      ∀ i, ¬LoadLocal i → y.regs i = returned.regs i := by
  have hf := hl.frames_before
  have hlt : frames < frame + 7 := by omega
  have hreturn : returned.regs Reg.frame = frame := by
    simpa only [hlt, ite_true, Nat.add_sub_cancel_right] using hchild.frame_eq
  obtain ⟨y, hy, hm, fields, regs⟩ := exec_loadFrame returned hchild.one_eq
    (by rw [hreturn]; exact haddr.of_le (by unfold addressBound; omega))
  have hfields (j : Fin 7) : y.regs (field j) =
      if j.val = 6 then phase.val + 1 else parent.regs (field j) := by
    rw [fields j, hreturn, hchild.parent_frame hl j, hwords j]
  have hyphase : y.regs Reg.phase = phase.val + 1 := by
    simpa [field] using hfields 6
  have hyheader : NodeHeader p (k + 1) a b out scratch frames frame y := {
    inputA_eq := by simpa [field, hp.inputA_eq] using hfields 0
    inputB_eq := by simpa [field, hp.inputB_eq] using hfields 1
    output_eq := by simpa [field, hp.output_eq] using hfields 2
    scratch_eq := by simpa [field, hp.scratch_eq] using hfields 3
    depth_eq := by simpa [field, hp.depth_eq] using hfields 4
    size_eq := by simpa [field, hp.size_eq] using hfields 5
    modulus_eq := by regs_frame
    frames_eq := by regs_frame
    frame_eq := by regs_frame
    active_eq := (regs Reg.active (by decide)).trans (by
      simpa only [hlt, ite_true] using hchild.active_eq)
    zero_eq := by regs_frame
    one_eq := by regs_frame
    four_eq := by regs_frame
    frameWidth_eq := by regs_frame }
  refine ⟨y, hy, hm, hyheader, hyphase, ?_, regs⟩
  intro j
  rw [hm, ← hreturn, fields j]

/-- Current native child and protected parent data, after both form loops and frame push. -/
structure PendingChild (p k a b out scratch frames frame : ℕ) (phase : Fin 7)
    (u v : ℕ → ℤ) (parent child : Data 64) : Prop where
  /-- Entire child frame really exists and is ready for the controller. -/
  ready : NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
    (scratch + 3 * (4 ^ k * p)) frames (frame + 7) child
  /-- Actual first formed operand. -/
  left : ∀ j < 4 ^ k * p, child.mem (scratch + j) = encode
    (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u phase j)
  /-- Actual second formed operand. -/
  right : ∀ j < 4 ^ k * p, child.mem (scratch + 4 ^ k * p + j) = encode
    (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v phase j)
  /-- Original parent first input remains readable. -/
  original_left : ∀ j < 4 ^ (k + 1) * p, child.mem (a + j) = encode (u j)
  /-- Original parent second input remains readable. -/
  original_right : ∀ j < 4 ^ (k + 1) * p, child.mem (b + j) = encode (v j)
  /-- Earlier returned children have already contributed to the real parent output. -/
  partial_words : ∀ s j, j < 4 ^ k * p → child.mem (out + s.val * (4 ^ k * p) + j) = encode
    (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k phase.val u v s j)
  /-- Parent fields are protected and its phase word was actually updated by the push. -/
  saved : ∀ j : Fin 7, child.mem (frame + j.val) =
    if j.val = 6 then phase.val + 1 else parent.regs (field j)

/-- Every descendant write is within the parent's complete output/scratch/frame footprint. -/
theorem NodeWrites.child_subset {p k a b out scratch frames frame d : ℕ}
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (h : NodeWrites p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7) d) : NodeWrites p (k + 1) out scratch frames frame d := by
  have hs := hl.scratch_before
  rw [show 4 ^ (k + 1) * p = 4 * (4 ^ k * p) by rw [pow_succ]; ring] at hs
  unfold NodeWrites at h ⊢
  omega

/-- The three concrete stage-write envelopes all lie inside the parent footprint. -/
theorem NodeLayout.outside_stage {p k a b out scratch frames frame d : ℕ}
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (h : ¬NodeWrites p (k + 1) out scratch frames frame d) :
    (d < out ∨ out + 4 ^ (k + 1) * p ≤ d) ∧
      (d < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ d) ∧
      (d < frame + 6 ∨ frame + 14 ≤ d) := by
  have hs := hl.scratch_before
  rw [show 4 ^ (k + 1) * p = 4 * (4 ^ k * p) by rw [pow_succ]; ring] at hs
  unfold NodeWrites at h
  omega

/-- A completed child preserves the original parent arrays and its earlier partial sum.
Its own returned values are exactly the current finite child product. -/
theorem PendingChild.after_result {p k a b out scratch frames frame : ℕ}
    {phase : Fin 7} {u v : ℕ → ℤ} {parent child returned : Data 64}
    (h : PendingChild p k a b out scratch frames frame phase u v parent child)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hr : NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7)
      (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u phase)
      (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v phase) child returned) :
    (∀ j < 4 ^ (k + 1) * p, returned.mem (a + j) = encode (u j)) ∧
      (∀ j < 4 ^ (k + 1) * p, returned.mem (b + j) = encode (v j)) ∧
      (∀ s j, j < 4 ^ k * p → returned.mem (out + s.val * (4 ^ k * p) + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k phase.val u v s j)) ∧
      (∀ j < 4 ^ k * p, returned.mem (scratch + 2 * (4 ^ k * p) + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.childProduct p k u v phase j)) := by
  have ha := hl.left_before
  have hb := hl.right_before
  have ho := hl.output_before
  have hs := hl.scratch_before
  have hf := hl.frames_before
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  have hbelow (d : ℕ) (hd : d < scratch) : returned.mem d = child.mem d := by
    apply hr.outside
    unfold NodeWrites
    omega
  refine ⟨fun j hj => (hbelow _ (by omega)).trans (h.original_left j hj),
    fun j hj => (hbelow _ (by omega)).trans (h.original_right j hj), fun t j hj => ?_, hr.values⟩
  have ht := Nat.mul_le_mul_right (4 ^ k * p) (Nat.succ_le_of_lt t.isLt)
  rw [Nat.succ_mul, ← hsize] at ht
  exact (hbelow _ (by omega)).trans (h.partial_words t j hj)

/-- The actual first controller iteration establishes the first pending child from original
parent coefficient arrays and its actual freshly written frame, even with dirty output. -/
theorem exec_first_pending {w p k A B a b out scratch frames frame : ℕ}
    (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeReady p (k + 1) a b out scratch frames frame x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) step x y (68 * (4 ^ k * p) + 77) ∧
      PendingChild p k a b out scratch frames frame 0 u v x y ∧
      (∀ d, ¬NodeWrites p (k + 1) out scratch frames frame d → y.mem d = x.mem d) := by
  have ho := hl.output_before
  have hs := hl.scratch_before
  have hf := hl.frames_before
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  obtain ⟨y, he, ready, leftValues, rightValues, zeros, parentPhase, memory⟩ :=
    exec_step_entry x u v hx hl hu hv hleft hright hmag haddr
  obtain ⟨hleft', hright'⟩ := hl.inputs_of_stage memory
  refine ⟨y, he, ⟨ready, leftValues, rightValues,
    fun j hj => (hleft' j hj).trans (hleft j hj),
    fun j hj => (hright' j hj).trans (hright j hj), ?_, ?_⟩, fun d hd => ?_⟩
  · intro t j hj
    have ht := Nat.mul_le_mul_right (4 ^ k * p) (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at ht
    rw [Nat.add_assoc, zeros _ (by rw [hsize]; omega)]
    change 0 = encode (Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue p k 0 u v t j)
    rw [Cslib.Algorithms.MatrixMultiplication.Strassen.partialValue_zero]
    rfl
  · intro j
    by_cases heq : j.val = 6
    · obtain rfl : j = 6 := Fin.ext heq
      simpa using parentPhase
    · rw [ite_eq_right heq, memory _ (Or.inr (by omega)) (Or.inr (by rw [hsize] at hs; omega))
        (Or.inl (by omega))]
      exact hx.frame_words j
  · obtain ⟨ho', hs', hf'⟩ := hl.outside_stage hd
    exact memory d ho' hs' hf'

/-- Reload the parent frame, locate the child product, and dispatch to the continuation
for this child. The native prefix leaves memory untouched and charges at most 42 instructions. -/
private theorem resumeParent {w p k a b out scratch frames frame : ℕ} {u v : ℕ → ℤ}
    (phase : Fin 7) {parent child returned : Data 64}
    (hp : NodeHeader p (k + 1) a b out scratch frames frame parent)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hc : NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7) u v child returned)
    (saved : ∀ j : Fin 7, child.mem (frame + j.val) =
      if j.val = 6 then phase.val + 1 else parent.regs (field j))
    (haddr : Fits w (addressBound frames frame (k + 1))) :
    ∃ z, NodeHeader p (k + 1) a b out scratch frames frame z ∧ ChildBuffers p k scratch z ∧
      z.mem = returned.mem ∧ ∀ {y T}, ExecWithin w (stage phase.succ) z y T →
      ExecWithin w step returned y (T + 42) := by
  obtain ⟨s, load, sm, sh, sphase, _, _⟩ :=
    exec_restore_parent phase parent child returned u v hp hl hc saved haddr
  obtain ⟨r, locate, rh, rc, rm, rr⟩ := exec_locateChild_header s sh hl haddr
  refine ⟨dispatchState phase.succ r,
    rh.of_regs_eq (fun i _ hi => dispatchState_regs _ r i (by rintro rfl; contradiction)),
    rc.of_regs_eq (fun i _ hi => dispatchState_regs _ r i (by rintro rfl; contradiction)),
    (dispatchState_mem _ r).trans (rm.trans sm), fun run => ?_⟩
  have hphase : r.regs Reg.phase = phase.succ.val := by regs_frame
  have dispatched := exec_dispatch phase.succ r _ rh.zero_eq hphase
    (haddr.of_le (by unfold addressBound; lia)) run
  have depthTest : ¬(Cond.eq Reg.depth Reg.zero).Holds s := by
    simp only [Cond.holds_eq, sh.depth_eq, sh.zero_eq]; lia
  have : dispatchBudget phase.succ ≤ 20 := by unfold dispatchBudget; split <;> lia
  exact (load.seq (ExecWithin.branch_neg depthTest (locate.seq dispatched))).mono (by lia)

/-- The next actual parent iteration derives the next pending child from the previous
actual child return. Every load, comparison, tag, accumulation, form and push is charged. -/
theorem exec_step_resume_next {w p k A B a b out scratch frames frame : ℕ}
    (phase : Fin 6) (parent child returned : Data 64) (u v : ℕ → ℤ)
    (hp : NodeHeader p (k + 1) a b out scratch frames frame parent)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (pending : PendingChild p k a b out scratch frames frame ⟨phase.val, by omega⟩
      u v parent child)
    (hchild : NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7)
      (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u ⟨phase.val, by omega⟩)
      (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v ⟨phase.val, by omega⟩)
      child returned)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) step returned y
        (receiveBudget ⟨phase.val, by omega⟩ (4 ^ k * p) + 52 * (4 ^ k * p) + 92) ∧
      PendingChild p k a b out scratch frames frame ⟨phase.val + 1, by omega⟩ u v parent y ∧
      (∀ d, ¬NodeWrites p (k + 1) out scratch frames frame d → y.mem d = returned.mem d) := by
  let current : Fin 7 := ⟨phase.val, by omega⟩
  let next : Fin 7 := ⟨phase.val + 1, by omega⟩
  have ho := hl.output_before
  have hs := hl.scratch_before
  have hf := hl.frames_before
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  obtain ⟨originalA, originalB, partialWords, productWords⟩ := pending.after_result hl hchild
  obtain ⟨z, zh, zc, zm, resume⟩ := resumeParent current hp hl hchild pending.saved haddr
  obtain ⟨y, stageRun, ready, leftValues, rightValues, outputs, parentPhase, memory⟩ :=
    exec_stage_next phase z u v zh zc hl hu hv
      (by simpa only [zm] using originalA) (by simpa only [zm] using originalB)
      (by simpa only [zm] using partialWords) (by simpa only [zm] using productWords) hmag haddr
  have he := resume stageRun
  obtain ⟨hleft', hright'⟩ := hl.inputs_of_stage memory
  refine ⟨y, he.mono (by lia), ⟨ready, leftValues, rightValues,
    fun j hj => (hleft' j hj).trans ((congrFun zm _).trans (originalA j hj)),
    fun j hj => (hright' j hj).trans ((congrFun zm _).trans (originalB j hj)),
    outputs, ?_⟩, ?_⟩
  · intro j
    by_cases heq : j.val = 6
    · have hj : j = 6 := Fin.ext heq
      subst j
      simpa [next] using parentPhase
    · rw [ite_eq_right heq, memory _ (Or.inr (by omega))
        (Or.inr (by rw [hsize] at hs; omega)) (Or.inl (by omega)), zm,
        hchild.parent_frame hl j, pending.saved j, ite_eq_right heq]
  · intro d hd
    obtain ⟨ho', hs', hf'⟩ := hl.outside_stage hd
    simpa only [zm] using memory d ho' hs' hf'

/-- The last actual parent iteration consumes the seventh returned child and returns the
complete product. Its frame/flag and every outside word are the actual final-state ones. -/
theorem exec_step_resume_finish {w p k A B a b out scratch frames frame : ℕ}
    (parent child returned : Data 64) (u v : ℕ → ℤ)
    (hp : NodeHeader p (k + 1) a b out scratch frames frame parent)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (pending : PendingChild p k a b out scratch frames frame 6 u v parent child)
    (hchild : NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
      frames (frame + 7)
      (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u 6)
      (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v 6) child returned)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) step returned y (26 * (4 ^ k * p) + 55) ∧
      NodeResult p (k + 1) out scratch frames frame u v returned y := by
  obtain ⟨_, _, partialWords, productWords⟩ := pending.after_result hl hchild
  obtain ⟨z, zh, zc, zm, resume⟩ := resumeParent 6 hp hl hchild pending.saved haddr
  obtain ⟨y, stageRun, result⟩ := exec_stage_finish z u v zh zc hl hu hv
    (by simpa [zm] using partialWords) (by simpa only [zm] using productWords) hmag haddr
  exact ⟨y, (resume stageRun).mono (by lia), { result with
    outside := fun d hd => by simpa only [zm] using result.outside d hd }⟩

/-- Internal remaining-work budget, including each real child and its parent return step.
The five double updates and two single updates account for exactly twelve coefficient loops. -/
private def suffixBudget (p k : ℕ) : Fin 7 → ℕ :=
  let q := 4 ^ k * p
  let child := traceBudget p k
  Fin.reverseInduction (motive := fun _ : Fin 7 => ℕ) (child + (26 * q + 55 + 2))
    fun phase rest => child + ((receiveBudget phase.castSucc q + 52 * q + 92 + 2) + rest)

/-- Complete native execution of one ready node, including every recursively executed
child, stack access, phase decision, operand loop, accumulation and return. The loop prefix ends
at the returning node and includes every guard test, leaving the parent free to resume. -/
theorem exec_ready (k : ℕ) {w p A B a b out scratch frames frame : ℕ}
    (x : Data 64) (u v : ℕ → ℤ) (hx : NodeReady p k a b out scratch frames frame x)
    (hl : NodeLayout p k a b out scratch frames frame)
    (hu : ∀ i < 4 ^ k * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ k * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ k * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ k * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B k : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame k)) :
    ∃ y, NodeResult p k out scratch frames frame u v x y ∧
      LoopPrefix (w + 2) (.lt Reg.zero Reg.active) step x y (traceBudget p k) := by
  induction k generalizing A B a b out scratch frame x u v with
  | zero =>
    exact exec_ready_zero x u v hx hl
      (by simpa only [pow_zero, Nat.one_mul] using hu)
      (by simpa only [pow_zero, Nat.one_mul] using hv)
      (by simpa only [pow_zero, Nat.one_mul] using hleft)
      (by simpa only [pow_zero, Nat.one_mul] using hright) hmag haddr
  | succ k ih =>
    have childFits : GenericRAM.Signed.Fits w (magnitudeBound p (2 * A) (2 * B) k : ℤ) :=
      hmag.of_natAbs_le (by
        rw [Int.natAbs_natCast]
        exact child_magnitudeBound_le p A B k)
    have childAddr : Fits (w + 2) (addressBound frames (frame + 7) k) := by
      simpa only [addressBound_child] using haddr
    have runChild (phase : Fin 7) (child : Data 64)
        (pending : PendingChild p k a b out scratch frames frame phase u v x child) :
        ∃ returned, NodeResult p k (scratch + 2 * (4 ^ k * p)) (scratch + 3 * (4 ^ k * p))
            frames (frame + 7)
            (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u phase)
            (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v phase)
            child returned ∧
          LoopPrefix (w + 2) (.lt Reg.zero Reg.active) step child returned (traceBudget p k) ∧
          (Cond.lt Reg.zero Reg.active).Holds returned := by
      obtain ⟨returned, childResult, childExecution⟩ := ih child _ _ pending.ready hl.child
        (fun j hj => (Cslib.Algorithms.MatrixMultiplication.Strassen.operands_natAbs_le
          u phase hu hj).1)
        (fun j hj => (Cslib.Algorithms.MatrixMultiplication.Strassen.operands_natAbs_le
          v phase hv hj).2) pending.left pending.right childFits childAddr
      refine ⟨returned, childResult, childExecution, ?_⟩
      have hf := hl.frames_before
      simp only [Cond.holds_lt, childResult.zero_eq, childResult.active_eq,
        ite_eq_left (by omega : frames < frame + 7)]
      decide
    have remaining (phase : Fin 7) : ∀ child : Data 64,
        PendingChild p k a b out scratch frames frame phase u v x child →
        ∃ y, NodeResult p (k + 1) out scratch frames frame u v child y ∧
          LoopPrefix (w + 2) (.lt Reg.zero Reg.active) step child y (suffixBudget p k phase) := by
      refine Fin.reverseInduction ?_ ?_ phase
      · intro child pending
        obtain ⟨returned, childResult, childExecution, active⟩ := runChild 6 child pending
        obtain ⟨y, stepRun, finalResult⟩ := exec_step_resume_finish x child returned u v
          hx.toNodeHeader hl pending childResult hu hv hmag haddr
        refine ⟨y, { finalResult with outside := (fun d hd =>
            (finalResult.outside d hd).trans
              (childResult.outside d (fun h => hd (NodeWrites.child_subset hl h)))) }, ?_⟩
        rw [suffixBudget, Fin.reverseInduction_last]
        exact childExecution.trans (LoopPrefix.single active stepRun)
      · intro current inductionRemaining child pending
        obtain ⟨returned, childResult, childExecution, active⟩ :=
          runChild current.castSucc child pending
        obtain ⟨nextChild, stepRun, nextPending, stepOutside⟩ := exec_step_resume_next current
          x child returned u v hx.toNodeHeader hl pending childResult hu hv hmag haddr
        obtain ⟨y, result, rest⟩ := inductionRemaining nextChild nextPending
        refine ⟨y, { result with outside := (fun d hd =>
            ((result.outside d hd).trans (stepOutside d hd)).trans
              (childResult.outside d (fun h => hd (NodeWrites.child_subset hl h)))) }, ?_⟩
        rw [suffixBudget, Fin.reverseInduction_castSucc]
        exact childExecution.trans ((LoopPrefix.single active stepRun).trans rest)
    obtain ⟨first, firstStep, firstPending, firstOutside⟩ :=
      exec_first_pending x u v hx hl hu hv hleft hright hmag haddr
    obtain ⟨y, result, rest⟩ := remaining 0 first firstPending
    have active : (Cond.lt Reg.zero Reg.active).Holds x := by
      simp only [Cond.holds_lt, hx.zero_eq, hx.active_eq]
      decide
    refine ⟨y, { result with outside := (fun d hd =>
        (result.outside d hd).trans (firstOutside d hd)) },
      ((LoopPrefix.single active firstStep).trans rest).mono
        (by
          change 68 * (4 ^ k * p) + 77 + 2 + _ ≤ 7 * traceBudget p k + 692 * (4 ^ k * p) + 900
          unfold suffixBudget
          dsimp [Fin.reverseInduction, Fin.reverseInduction.go, receiveBudget]
          lia)⟩

/-- Execute the complete native Strassen program from its actual runtime arguments.
Output and recursive workspace may be dirty. The bound includes setup and loop exit,
while a final flat halt, when appended by a caller, costs one additional instruction. -/
theorem exec {w p k A B a b out scratch : ℕ} (x : Data 64) (u v : ℕ → ℤ)
    (hp : 0 < p) (hpr : x.regs Reg.modulus = p) (hkr : x.regs Reg.depth = k)
    (har : x.regs Reg.inputA = a) (hbr : x.regs Reg.inputB = b)
    (hor : x.regs Reg.output = out) (hsr : x.regs Reg.scratch = scratch)
    (ha : a + 4 ^ k * p ≤ scratch) (hb : b + 4 ^ k * p ≤ scratch)
    (ho : out + 4 ^ k * p ≤ scratch)
    (hdisjA : a + 4 ^ k * p ≤ out ∨ out + 4 ^ k * p ≤ a)
    (hdisjB : b + 4 ^ k * p ≤ out ∨ out + 4 ^ k * p ≤ b)
    (hu : ∀ i < 4 ^ k * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ k * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ k * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ k * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B k : ℤ))
    (haddr : Fits (w + 2) (addressBound (scratch + 4 ^ k * p) (scratch + 4 ^ k * p) k)) :
    ∃ y, ExecWithin (w + 2) program x y (traceBudget p k + 4 * k + 32) ∧
      NodeResult p k out scratch (scratch + 4 ^ k * p) (scratch + 4 ^ k * p) u v x y := by
  let frames := scratch + 4 ^ k * p
  have hpow : 4 ^ k ≤ 4 ^ k * p := Nat.le_mul_of_pos_right _ hp
  have hsetupFit : Fits (w + 2) (x.regs Reg.scratch + x.regs Reg.modulus *
      4 ^ x.regs Reg.depth + 4 ^ x.regs Reg.depth + x.regs Reg.depth + 16) := by
    rw [hsr, hpr, hkr, Nat.mul_comm p]
    exact haddr.of_le (by unfold addressBound; omega)
  obtain ⟨s, setupRun, ready, setupFrame⟩ := exec_setup_ready x hsetupFit
  have ready' : NodeReady p k a b out scratch frames frames s := by
    simpa only [hpr, hkr, har, hbr, hor, hsr] using ready
  have layout : NodeLayout p k a b out scratch frames frames :=
    ⟨hp, ha, hb, ho, Nat.le_refl _, Nat.le_refl _, hdisjA, hdisjB⟩
  have smem (d : ℕ) (hd : d < frames ∨ frames + 7 ≤ d) : s.mem d = x.mem d :=
    setupFrame d (by simpa only [ready'.frame_eq] using hd)
  obtain ⟨y, result, runNode⟩ := exec_ready k s u v ready' layout hu hv
    (by intro i hi; rw [smem _ (Or.inl (by omega))]; exact hleft i hi)
    (by intro i hi; rw [smem _ (Or.inl (by omega))]; exact hright i hi) hmag haddr
  have hexit : ¬(Cond.lt Reg.zero Reg.active).Holds y := by
    simp [Cond.holds_lt, result.zero_eq, result.active_eq]
  have he : ExecWithin (w + 2) program x y (traceBudget p k + 4 * k + 32) :=
    (setupRun.seq (runNode.finish hexit)).mono (by rw [hkr]; omega)
  refine ⟨y, he, { result with outside := fun d hd => (result.outside d hd).trans (smem d ?_) }⟩
  have : ¬(frames ≤ d ∧ d < frames + 7 * (k + 1)) := fun h => hd (Or.inr (Or.inr h))
  omega

/-- The proved native instruction count is polynomial in the cyclic coefficient length
and grows as seven to the matrix depth. This bound concerns the actual execution in `exec`. -/
theorem exec_budget_le (p k : ℕ) : traceBudget p k + 4 * k + 32 ≤
    (42 * p * p + 240 * p + 178) * 7 ^ k + 4 * k + 32 := by
  have h := traceBudget_potential_le p k
  omega

end Cslib.Algorithms.WordRAM.Strassen
