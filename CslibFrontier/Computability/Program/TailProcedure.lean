/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Structured

/-!
# Verifying a self-tail call compiled to a loop

The body establishes the recursive equation for the answer and pays for one iteration from a
decreasing instruction budget. The base case reads back the result at loop exit.
-/

namespace Cslib.Program

/-- Verify a guarded tail procedure from its base case and one recursive step. The functional
answer is threaded through all calls by the rule. The budget pays the step and the loop back
edge; the final guard costs two instructions. -/
public theorem ExecWithin.tailProcedure
    {I : InstructionSet} {guard : I.Test} {body : Code I.Op I.Test}
    {x : I.Data} {α : Type*} (P : I.Data → Prop) (answer : I.Data → α)
    (budget : I.Data → ℕ) (post : α → I.Data → Prop)
    (base : ∀ s, P s → ¬I.Holds guard s → post (answer s) s)
    (step : ∀ s, P s → I.Holds guard s → ∃ t n, ExecWithin I body s t n ∧
      P t ∧ answer t = answer s ∧ n + 2 + budget t ≤ budget s)
    (hx : P x) : ∃ y, ExecWithin I (.loop guard body) x y (budget x + 2) ∧ post (answer x) y := by
  obtain ⟨y, run, ⟨hy, eq⟩, stop⟩ := ExecWithin.loop_potential
    (fun s => P s ∧ answer s = answer x) budget (fun s ⟨hs, eq⟩ go => by
      obtain ⟨t, n, h, ht, same, cost⟩ := step s hs go
      exact ⟨t, n, h, ⟨ht, same.trans eq⟩, cost⟩) ⟨hx, rfl⟩
  exact ⟨y, run, eq ▸ base y hy stop⟩

end Cslib.Program
