/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ExplicitObstructions

/-!
# Tests for Sharp Thresholds for Explicit Obstructions

Concrete table evaluations, validity boundary witnesses, non-vacuity realizations for
`orSensitivityObstruction` and `hammingLayerObstruction`, concrete `polyHashMod` evaluation, and
end-to-end client composition of the Chen–Jin–Williams sharp-threshold equivalences.
-/

namespace CslibFrontierTests.Computability.Complexity.ExplicitObstructions

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Filter Turing.MultiTapeTM

/-- Concrete evaluations of `orSensitivityObstruction 3` and `polyHashMod` in `𝔽₂[X] / (1+X+X²)`. -/
example :
    orSensitivityObstruction 3 =
      [([false, false, false], false), ([true, false, false], true),
        ([false, true, false], true), ([false, false, true], true)] ∧
    polyHashMod [true, true, true] [false, true] [true, false, true] = [false, true] :=
  ⟨rfl, rfl⟩

/-- Boundary witnesses: duplicate inputs and wrong input widths fail `IsValidObstructionTable`. -/
example :
    ¬ IsValidObstructionTable 2 [([false, false], false), ([false, false], true)] ∧
    ¬ IsValidObstructionTable 2 [([false], false)] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnd := h.2
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, not_true_eq_false,
      false_and] at hnd
  · have hlen := h.1 ([false], false) (by simp)
    simp at hlen

/-- `orSensitivityObstruction 3` obstructs `1`-gate circuits while `OR₃` realizes the table. -/
example :
    IsCircuitObstruction 3 1 (orSensitivityObstruction 3) ∧
    AgreesWithTable (fun x : BitString 3 => x 0 || x 1 || x 2) (orSensitivityObstruction 3) := by
  refine ⟨isCircuitObstruction_orSensitivityObstruction (by omega), fun x b hmem => ?_⟩
  change (List.ofFn x, b) ∈
    [([false, false, false], false), ([true, false, false], true),
      ([false, true, false], true), ([false, false, true], true)] at hmem
  have hof : List.ofFn x = [x 0, x 1, x 2] := by rfl
  rw [hof] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
    and_true] at hmem
  rcases hmem with ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ |
      ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ <;>
    simp [h0, h1, h2]

/-- `hammingLayerObstruction 1 3` obstructs `3`-leaf De Morgan formulas while `MAJ₃` realizes it. -/
example :
    IsFormulaObstruction 3 3 (hammingLayerObstruction 1 3) ∧
    AgreesWithTable
      (fun x : BitString 3 => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2))
      (hammingLayerObstruction 1 3) := by
  refine ⟨isFormulaObstruction_hammingLayerObstruction (by omega) (by omega), fun x b hmem => ?_⟩
  change (List.ofFn x, b) ∈
    [([true, false, false], false), ([false, true, false], false), ([false, false, true], false),
      ([true, true, false], true), ([true, false, true], true), ([false, true, true], true)]
    at hmem
  have hof : List.ofFn x = [x 0, x 1, x 2] := by rfl
  rw [hof] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
    and_true] at hmem
  rcases hmem with ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ |
      ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ | ⟨⟨h0, h1, h2⟩, rfl⟩ <;>
    simp [h0, h1, h2]

/-- End-to-end sharp-threshold compositions and unconditional sub-threshold obstructions. -/
example :
    ((∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m)) ∧
    ((∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m))) ∧
    HasExplicitFormulaObstructionAE (fun n => 2 * n) ∧
    HasExplicitCircuitObstructionAE (fun n => n - 2) :=
  ⟨exists_explicitFormulaObstructionIO_superquad_iff_forall_poly.trans
      forall_poly_explicitFormulaObstructionIO_iff_E_hard,
    exists_explicitCircuitObstructionAE_superlin_iff_forall_poly.trans
      forall_poly_explicitCircuitObstructionAE_iff_E_hard,
    exists_explicitFormulaObstructionAE_linear 2,
    exists_explicitCircuitObstructionAE_sublinear⟩

end CslibFrontierTests.Computability.Complexity.ExplicitObstructions
