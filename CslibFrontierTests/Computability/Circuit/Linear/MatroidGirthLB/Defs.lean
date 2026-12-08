/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for Systematic Matroid Invariants and Linear Circuit Models

Concrete witness checks for `CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs`
under a strict `module` import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.Defs

open Cslib.Circuits.Linear.MatroidGirthLB

/-- `extendedHamming84` has `matroidGirth ≤ 4`, witnessed by `e₀ = ![1, 0, 0, 0]`. -/
example : matroidGirth extendedHamming84 ≤ 4 := by
  let x : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  have hx : x ≠ 0 := fun h => by
    have h0 := congr_fun h 0
    simp only [x, Matrix.cons_val_zero, Pi.zero_apply, one_ne_zero] at h0
  have hle := matroidGirth_le extendedHamming84 hx
  have hwx : hammingWeight x = 1 := by
    rw [hammingWeight_eq_hammingNorm]
    decide
  have hwm : hammingWeight (extendedHamming84.mulVec x) = 3 := by
    rw [hammingWeight_eq_hammingNorm]
    decide
  omega

/-- A single-gate `XORCircuit 2` computes `![1, 1]` at wire `2` with depth `1`. -/
example : ∃ C : XORCircuit 2,
    C.Computes (Matrix.of fun (_ : Fin 1) => ![1, 1]) ∧ C.depth = 1 := by
  let C : XORCircuit 2 := ⟨1, fun _ => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Nat.zero_lt_one⟩⟩
  have hv0 : ∀ j : Fin 2, C.wireVec 0 j = if j.val = 0 then 1 else 0 := fun j => by
    rw [XORCircuit.wireVec.eq_def]
    simp [C]
  have hv1 : ∀ j : Fin 2, C.wireVec 1 j = if j.val = 1 then 1 else 0 := fun j => by
    rw [XORCircuit.wireVec.eq_def]
    simp [C]
  have hd0 : C.wireDepth 0 = 0 := by
    rw [XORCircuit.wireDepth.eq_def]
    simp [C]
  have hd1 : C.wireDepth 1 = 0 := by
    rw [XORCircuit.wireDepth.eq_def]
    simp [C]
  have hd2 : C.wireDepth 2 = 1 := by
    rw [XORCircuit.wireDepth.eq_def, dite_eq_right (fun h => by simp [C] at h)]
    change 1 + max (C.wireDepth 0) (C.wireDepth 1) = 1
    rw [hd0, hd1]
    norm_num
  refine ⟨C, fun i => Or.inr ⟨2, ?_⟩, ?_⟩
  · fin_cases i
    ext j
    rw [XORCircuit.wireVec.eq_def, dite_eq_right (fun h => by simp [C] at h)]
    change C.wireVec 0 j + C.wireVec 1 j = (![1, 1] : Fin 2 → ZMod 2) j
    rw [hv0, hv1]
    fin_cases j <;> decide
  · apply le_antisymm
    · refine Finset.sup_le fun w _ => ?_
      fin_cases w
      · exact le_trans hd0.le (by omega)
      · exact le_trans hd1.le (by omega)
      · exact hd2.le
    · exact le_trans hd2.symm.le (Finset.le_sup (f := C.wireDepth) (Finset.mem_univ (2 : Fin 3)))

/-- Bypass `Depth2Circuit` and `Depth3Circuit` bound wire complexity of `extendedHamming84`. -/
example :
    depth2WireComplexity extendedHamming84 ≤ matrixNNZ extendedHamming84 ∧
      depth3WireComplexity extendedHamming84 ≤ matrixNNZ extendedHamming84 := by
  let C2 : Depth2Circuit (ZMod 2) 4 4 := ⟨0, 0, 0, extendedHamming84⟩
  let C3 : Depth3Circuit (ZMod 2) 4 4 := ⟨0, 0, 0, 0, 0, 0, 0, extendedHamming84⟩
  have h0 {a b : ℕ} : matrixNNZ (0 : Matrix (Fin a) (Fin b) (ZMod 2)) = 0 := by
    simp [matrixNNZ]
  have h2 : depth2WireComplexity extendedHamming84 ≤ C2.wireCount :=
    depth2WireComplexity_le C2 (by simp only [Depth2Circuit.matrix, Matrix.zero_mul, zero_add, C2])
  have h3 : depth3WireComplexity extendedHamming84 ≤ C3.wireCount :=
    depth3WireComplexity_le C3 (by simp only [Depth3Circuit.matrix, Matrix.mul_zero, zero_add, C3])
  simp only [Depth2Circuit.wireCount, Depth3Circuit.wireCount, C2, C3, h0, zero_add] at h2 h3
  exact ⟨h2, h3⟩

/-- `gvRateHalf` lies in `[0, 1 / 2]` and `binaryEntropy (1 / 2) = 1`. -/
example : 0 ≤ gvRateHalf ∧ gvRateHalf ≤ 1 / 2 ∧ binaryEntropy (1 / 2) = 1 := by
  refine ⟨gvRateHalf_mem_Icc.1, gvRateHalf_mem_Icc.2, ?_⟩
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp only [binaryEntropy]
  split_ifs with h
  · have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    field_simp [hlog]
    ring
  · exfalso; apply h; norm_num

/-- `extendedHamming84` attains its `matroidBranchWidth` via a valid `BranchTree`. -/
example : ∃ t : BranchTree (Fin 4 ⊕ Fin 4),
    t.IsValid ∧ t.width (matroidConnectivity extendedHamming84) =
      matroidBranchWidth extendedHamming84 :=
  matroidBranchWidth_exists (by omega) extendedHamming84

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.Defs
