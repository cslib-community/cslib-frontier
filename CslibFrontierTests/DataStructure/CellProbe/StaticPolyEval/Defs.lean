/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.CellProbe.StaticPolyEval.Defs

/-!
# Client Witnesses for `StaticPolyEval.Defs`

Non-vacuity checks for adaptive cell-probe decision trees over arbitrary alphabet size `Fin W`.
-/

public section

namespace CslibFrontierTests.DataStructure.CellProbe.StaticPolyEval.Defs

open Cslib.DataStructure.CellProbe.StaticPolyEval

/-- Non-vacuity witness: a depth-1 `ProbeTree` reading cell `0`. -/
@[expose] def readCell0 : ProbeTree 2 4 (Fin 4) :=
  .probe ⟨0, by decide⟩ fun v => .leaf v

theorem readCell0_eval :
    readCell0.eval (fun i => if i.val = 0 then ⟨3, by decide⟩ else ⟨1, by decide⟩) =
      ⟨3, by decide⟩ :=
  rfl

theorem readCell0_depth : readCell0.depth = 1 := by
  decide

theorem readCell0_map_eval (m : Fin 2 → Fin 4) :
    (readCell0.map (fun v => v.val + 1)).eval m = (readCell0.eval m).val + 1 :=
  ProbeTree.eval_map _ _ _

end CslibFrontierTests.DataStructure.CellProbe.StaticPolyEval.Defs
