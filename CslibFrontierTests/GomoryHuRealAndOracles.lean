/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test file)

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GomoryHu.Real
public import CslibFrontier.Algorithms.Lean.GomoryHu.Oracles
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin

public section

namespace CslibFrontierTests.GomoryHuRealAndOracles

open Cslib.Algorithms.Lean.GomoryHu
open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-- Four-vertex multigraph whose Gomory–Hu tree rooted at `0` is non-star (`parent 3 = 1`)
with three distinct minimum cut weights (`3, 4, 5`). -/
def W4 : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 2
  | 1, 0 => 2
  | 0, 2 => 3
  | 2, 0 => 3
  | 1, 3 => 4
  | 3, 1 => 4
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 0

private theorem pushRelabelGomoryHu_W4 :
    pushRelabelGomoryHu W4 0 = ⟨#v[0, 0, 0, 1], #v[0, 3, 4, 5]⟩ := by
  decide

private theorem dinitzGomoryHu_W4 :
    dinitzGomoryHu W4 0 = ⟨#v[0, 0, 0, 1], #v[0, 3, 4, 5]⟩ := by
  decide

theorem isMultigraph_W4 : IsMultigraph W4 := by
  unfold IsMultigraph
  decide

-- The certified weights are minimum cut values `λ(u, parent u)`.
example : minCutBetween W4 3 1 = 5 := by
  have h := vget_dinitzGomoryHu_weight isMultigraph_W4 0 (u := 3) (by decide)
  rw [dinitzGomoryHu_W4] at h
  exact h.symm

example : minCutBetween W4 2 0 = 4 := by
  have h := vget_pushRelabelGomoryHu_weight isMultigraph_W4 0 (u := 2) (by decide)
  rw [pushRelabelGomoryHu_W4] at h
  exact h.symm

noncomputable def WReal : Fin 2 → Fin 2 → ℝ
  | 0, 1 => Real.sqrt 2
  | 1, 0 => Real.sqrt 2
  | _, _ => 0

theorem exists_real_tree : ∃ T, IsGomoryHuTree (Cslib.WeightedCut.cutWeight WReal) T :=
  exists_isGomoryHuTree_cutWeight_of_symm (by intro u v; fin_cases u <;> fin_cases v <;> rfl)
    (by intro u v; fin_cases u <;> fin_cases v <;> simp [WReal])

theorem WReal_nonneg (u v : Fin 2) : 0 ≤ WReal u v := by
  fin_cases u <;> fin_cases v <;> simp [WReal]

/-- The only cut separating `0` from `1` is `{0}`, of weight `√2`. -/
theorem minRealCutBetween_WReal : minRealCutBetween WReal 0 1 = Real.sqrt 2 := by
  have hcut : ∀ X : Finset (Fin 2), 0 ∈ X → 1 ∉ X → cutWeight WReal X = Real.sqrt 2 := by
    intro X h0 h1
    have hX : X = {0} := by
      ext x
      fin_cases x <;> simp [h0, h1]
    subst hX
    simp [cutWeight, WReal, Fin.sum_univ_two]
  obtain ⟨X, h0, h1, hX⟩ := exists_cutWeight_eq_minRealCutBetween WReal (s := 0) (t := 1)
    (by decide)
  rw [← hX, hcut X h0 h1]

/-- Max-flow min-cut with an irrational capacity: the maximum flow value is `√2`. -/
example : IsMaxRealFlow WReal 0 1 (Real.sqrt 2) :=
  minRealCutBetween_WReal ▸ isMaxRealFlow_minRealCutBetween WReal_nonneg (by decide)

end CslibFrontierTests.GomoryHuRealAndOracles
