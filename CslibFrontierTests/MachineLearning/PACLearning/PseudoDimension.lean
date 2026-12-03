/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.MachineLearning.PACLearning.PseudoDimension

/-! # Tests for Pollard's pseudo-dimension -/

namespace CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension

open Cslib.MachineLearning.PACLearning

/-- Constant real-valued functions `{x ↦ c | c ∈ ℝ}` on `Unit` have pseudo-dimension `1`. -/
def constRealClass : Set (Unit → ℝ) :=
  Set.range fun c : ℝ => fun _ : Unit => c

theorem pseudoDim_constRealClass : pseudoDim constRealClass = 1 := by
  apply le_antisymm
  · refine pseudoDim_le_iff.mpr fun d x _ h => ?_
    have hcard : d ≤ 1 := by simpa using Fintype.card_le_of_injective x h.injective
    exact_mod_cast hcard
  · have h1 : PseudoShatters constRealClass (fun _ : Fin 1 => ()) (fun _ => 0) := fun b =>
      ⟨fun _ => if b 0 then 1 else -1, ⟨_, rfl⟩, fun i => by
        fin_cases i; cases hb : b 0 <;> simp [hb]⟩
    exact h1.le_pseudoDim

end CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension
