/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.Resume

/-!
# Native Strassen traversal induction

The explicit native controller executes all seven children, real parent resumptions and
the final pop. The proof inducts on matrix depth and the actual remaining child phases.
Every recursive execution comes from that induction; there is no assumed multiplication,
execution or time field in the final result. Root setup and initialized counter composition
must separately derive the entry invariants from original input data.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM Cslib.WordRAM.Signed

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

end Cslib.Algorithms.WordRAM.Strassen
