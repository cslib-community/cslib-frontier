/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.MachineLearning.PACLearning.NoFreeLunch
import CslibFrontier.MachineLearning.PACLearning.PseudoDimension

/-! # Tests for Pollard's pseudo-dimension and No-Free-Lunch lower bounds -/

namespace CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension

open Cslib.MachineLearning.PACLearning Cslib.Probability MeasureTheory
open scoped ENNReal

/-- Constant real-valued functions `{x ↦ c | c ∈ ℝ}` on `Unit` have pseudo-dimension `1`, and by
`pseudoDim_eq_evcDim_subgraphClass` their binary subgraph class also has VC dimension `1`. -/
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

example : evcDim (subgraphClass constRealClass) = 1 := by
  rw [← pseudoDim_eq_evcDim_subgraphClass, pseudoDim_constRealClass]

/-- Tight `W.card = 2 * m` (`|Bool| = 2, m = 1`) instantiation of
`exists_concept_uniformOfFinset_prob_error_ge` on `W = {false, true}`: every deterministic
one-sample learner fails with error `≥ 1 / 4` and probability `≥ 1 / 2` under the explicit
uniform measure `(PMF.uniformOfFinset Finset.univ Finset.univ_nonempty).toMeasure`. -/
example (A : LabeledSample Bool Bool 1 → Bool → Bool) :
    let P : Measure Bool :=
      (PMF.uniformOfFinset (Finset.univ : Finset Bool) Finset.univ_nonempty).toMeasure
    ∃ c : Bool → Bool, (1 / 2 : ℝ≥0∞) ≤
      Measure.pi (fun _ : Fin 1 => P)
        {xs : Fin 1 → Bool |
          (1 / 4 : ℝ≥0∞) ≤ P {x : Bool | A (fun i => (xs i, c (xs i))) x ≠ c x}} := by
  classical
  have hsh : SetShatters (Set.univ : ConceptClass Bool Bool)
      ((Finset.univ : Finset Bool) : Set Bool) := fun U _ =>
    ⟨fun x => decide (x ∈ U), Set.mem_univ _, by ext x; simp⟩
  obtain ⟨c, -, hc⟩ := exists_concept_uniformOfFinset_prob_error_ge Finset.univ_nonempty hsh
    (m := 1) (by decide) A
  exact ⟨c, hc⟩

/-- Textbook `(1 / 8, 1 / 7)` No-Free-Lunch theorem on `Fin 3` with `m = 1` (`2 * 1 < 3`). -/
example (A : LabeledSample (Fin 3) Bool 1 → Fin 3 → Bool) :
    ∃ (f : Fin 3 → Bool) (D : Measure (Fin 3 × Bool)),
      IsProbabilityMeasure D ∧ error D f = 0 ∧
        (1 / 7 : ℝ≥0∞) ≤
          Measure.pi (fun _ : Fin 1 => D) {S | (1 / 8 : ℝ≥0∞) ≤ error D (A S)} :=
  no_free_lunch (by decide) A

end CslibFrontierTests.MachineLearning.PACLearning.PseudoDimension
