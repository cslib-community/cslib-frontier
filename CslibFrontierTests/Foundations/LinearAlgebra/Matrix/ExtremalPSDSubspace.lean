/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Extremal Integer PSD Subspace Compression -/

public section

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace

open _root_.Matrix Cslib.Matrix

example :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun _ => !![1, 0; 0, 1]
    ∃ S : Finset (Fin 2), S.Nonempty ∧
      (Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (2 : ℝ) / 2 := by
  obtain ⟨S, hSne, hstretch, -⟩ := exists_extremal_subset_gap
    (B := fun _ : Fin 2 => (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ)) (by norm_num)
    fun _ => by decide
  exact ⟨S, hSne, hstretch⟩

example :
    let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℤ := fun _ => !![1, 0; 0, 0]
    let W := psdRangeSub B {0}
    ∃ Q : Matrix (Fin 2) (Fin (Module.finrank ℝ W)) ℝ,
      Qᵀ * Q = 1 ∧ (∑ e ∈ ({0} : Finset (Fin 1)), Qᵀ * (B e).map Int.cast * Q).PosDef := by
  obtain ⟨Q, hQo, _, _, _, _, _, hPD⟩ := exists_orthonormal_compression
    (B := fun _ : Fin 1 => !![(1 : ℤ), 0; 0, 0])
    (fun _ => by
      have h : (!![(1 : ℤ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) =
          Matrix.vecMulVec ![1, 0] ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]
      simpa [h] using Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 0])
    (fun _ => by decide) (S := {0})
  exact ⟨Q, hQo, hPD⟩

/--
info: 'Cslib.Matrix.psdRangeSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.psdRangeSub

/--
info: 'Cslib.Matrix.SubspaceGap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.SubspaceGap

/--
info: 'Cslib.Matrix.exists_extremal_subset_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.exists_extremal_subset_gap

/--
info: 'Cslib.Matrix.abs_entry_le_trace_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.abs_entry_le_trace_of_posSemidef

/--
info: 'Cslib.Matrix.hasDerivAt_log_det_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.hasDerivAt_log_det_add_smul

/--
info: 'Cslib.Matrix.sum_range_sub_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.sum_range_sub_fin

/--
info: 'Cslib.Matrix.abel_sum_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.abel_sum_identity

/--
info: 'Cslib.Matrix.exists_orthonormal_compression' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Matrix.exists_orthonormal_compression

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace
