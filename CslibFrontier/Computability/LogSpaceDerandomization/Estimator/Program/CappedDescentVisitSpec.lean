/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentEdge
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentBelow

/-!
# The specification of the edge procedure of the visits of the capped descent

The visits of the vertex test run the descent tour from a candidate with kept registers (the
stack of the visit and the registers of the vertex test), and each visit passes only a region of
the tour (`PositionDescent.Below`). One procedure serves all of them, so its specification
(`PositionDescent.visEdgeSpec`) reads the kept values from the global registers it is called
with, and its budget from the node there and its first argument (`PositionDescent.nodeNeed`): a
visit of a low region then pays only for the row procedures of that region.

## Main definitions

* `PositionDescent.visEdgeSpec`: the specification of the edge procedure of the visits.

## Main results

* `PositionDescent.visEdgeSpec_need`: the budget of the edge procedure at registers that hold the
  packing of a node.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour

namespace PositionDescent

variable {ρ σ : Type}

variable (D : PositionDescent ρ ℕ) (root : ρ) in
/-- **The specification of the edge procedure of the visits.** On `[k, i]` at a legal state `z`
in the layout `CtxRb` with the kept registers `X` holding the values of the global registers
themselves, below `2 ^ u`: the postcondition of the edge procedure
(`Turing.CounterProgram.WithCalls.Tour.EdgeOK`) in that layout, so the kept registers keep their
values (`CtxRb` fixes them in every outcome), and the budget of the node in the register `node`
(`PositionDescent.heldNode`) for the step (`k ≠ 1`) or the predecessor step (`k = 1`)
(`PositionDescent.nodeNeed`) plus the frame of the edge procedure. -/
noncomputable def visEdgeSpec (Lb : ℕ → Prop) (Lg cur ctx v : ℕ) (X : ℕ → Prop)
    (u node B K : ℕ) (nRow nRoute : List Record → ℕ → ℕ) : Spec where
  pre _ g args := (∀ j, X j → g.getD j 0 < 2 ^ u) ∧ ∃ k i z, args = [k, i] ∧
    EdgeR (CtxRb Lg cur node ctx v X (g.getD · 0)) node (D.pk root B) g z ∧ D.Legal root Lb z ∧
    (k ≤ 5 ∨ k = 8) ∧ (k = 1 → i < nc z.2) ∧ i ≤ nc z.2
  post _ g args := EdgeOK (D.tour root) (EdgeR (CtxRb Lg cur node ctx v X (g.getD · 0)) node
    (D.pk root B)) (EdgeRb (CtxRb Lg cur node ctx v X (g.getD · 0)) node) .start (.done []) port
    (args.getD 0 0) (args.getD 1 0) g
  need _ g args := width [B + K + 8, B + K + 8] + 1 +
    D.nodeNeed nRow nRoute (D.heldNode root B node g) (args.getD 0 0)

/-- The budget of the edge procedure of the visits at registers that hold the packing of a node
`k` is that of `k` for its first argument. -/
theorem visEdgeSpec_need {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop}
    {Lg cur node ctx v u B K p : ℕ} {X : ℕ → Prop} {nRow nRoute : List Record → ℕ → ℕ}
    (hB : 7 ≤ B) {g args : List ℕ} {k : Node} (h : g.getD node 0 = D.pk root B k) :
    (D.visEdgeSpec root Lb Lg cur ctx v X u node B K nRow nRoute).need p g args =
      width [B + K + 8, B + K + 8] + 1 + D.nodeNeed nRow nRoute k (args.getD 0 0) := by
  simp only [visEdgeSpec, heldNode_eq hB h]

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
