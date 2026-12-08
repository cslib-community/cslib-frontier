/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Step
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# Complete charged native sparse-query loop

The loop repeatedly executes the actual proved pop/expand/consume block. Each iteration
decreases the work of the pending prefixes represented by the occupied native stack words.
The initialized frontier accounts for the complete original allowed-leaf sum, and
all original arrays and retained table words remain protected throughout execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Complete actual query traversal, charging every real controller iteration and loop exit. -/
theorem exec_loop {w L m t AA BB D V K F A B : ℕ} (x : Data registers)
    (η : OutStr L) (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hx : Ready η m t AA BB D V K F a b [] [[]] x)
    (hK : K = (boxes L m t).card) (hF : F = V + K)
    (hAA : AA + 10 ^ L ≤ F) (hBB : BB + 10 ^ L ≤ F)
    (hD : D + (m - t + 1) * 10 ^ L ≤ F)
    (hfit : Fits (w + 2) (queryAddressBound L t AA BB D V K))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt BoxTable.Reg.nil Reg.top) body) x y
        (258 * (L + 1) * (queryLeaves m t η).card + 2) ∧
      Parameters L t (PrunedQuery.queryIndex η).val AA BB D V K F y ∧
      y.regs Reg.top = 0 ∧ y.regs Reg.answer = Signed.encode (queryValue m t η a b) ∧
      Readback m t D V AA BB a b y.mem ∧
      (∀ q, ¬(F ≤ q ∧ q < F + 5 * stackCapacity L) → y.mem q = x.mem q) := by
  let I (tasks : List (List Term)) (y : Data registers) : Prop :=
    ∃ finished, Ready η m t AA BB D V K F a b finished tasks y ∧
      ∀ q, ¬(F ≤ q ∧ q < F + 5 * stackCapacity L) → y.mem q = x.mem q
  obtain ⟨tasks, y, hy, ⟨finished, hready, hframe⟩, hstop⟩ :=
    ExecWithin.loop_invariant_state (cond := .lt BoxTable.Reg.nil Reg.top) (body := body)
      (w := w + 2) (T := 256) I (frontierWork η t) (by
        rintro (_ | ⟨xs, tasks⟩) y ⟨finished, ready, frame⟩ hc
        · simp [Cond.holds_lt, ready.parameters.nil, ready.top] at hc
        obtain ⟨z, fs, ts, hz, hr, ht, hf⟩ :=
          exec_step y η hη a b ha hb finished xs tasks ready hK hF hAA hBB hD hfit hmag
        exact ⟨ts, z, hz, ⟨fs, hr, fun q hq => (hf q hq).trans (frame q hq)⟩, ht⟩)
      (s := [[]]) (x := x) ⟨[], hx, fun _ _ => rfl⟩
  have htop : y.regs Reg.top = 0 := by
    simp only [Cond.holds_lt, hready.parameters.nil, not_lt] at hstop
    omega
  obtain rfl : tasks = [] := List.length_eq_zero_iff.mp (hready.top.symm.trans htop)
  have hvalue : (finished.map (leafQueryValue m t η a b)).sum = queryValue m t η a b := by
    have hv := hready.frontier.finished_value
    rwa [possibleLeaves_root_eq_queryLeaves η hη] at hv
  refine ⟨y, ?_, hready.parameters, htop, hready.answer.trans
    (congrArg Signed.encode hvalue), hready.table, hframe⟩
  simpa only [frontierWork_root, possibleLeaves_root_eq_queryLeaves η hη,
    Nat.reduceAdd, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hy

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
