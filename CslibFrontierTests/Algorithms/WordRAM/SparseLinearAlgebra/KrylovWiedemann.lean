/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for `CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann`

Exercises `krylov_solvable_iff`, `inputFits_encodeProjectedKrylovInput`,
`inputFits_encodeAdaptiveInput`, `projectedKrylovStepCode_exec`,
`projectedKrylovStepProgram_executesList`, `projectedKrylovStepProgram_computesListInTime`,
`adaptiveKrylovCode_exec`, `adaptiveKrylovProgram_executesList`,
`adaptiveKrylovProgram_computesListInTime`, and the public output-list decoders and specification
theorems (`projectedKrylovStepOutput_*`, `adaptiveKrylovOutput_*`, `decodeProjectedKrylov*`,
`decodeAdaptive*`) on concrete finite-field witnesses (including `ProjectedSparseSystem` and
`PrimeSparseSystem` in characteristic `2` and `5`).
-/

namespace CslibFrontierTests.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann

open Cslib.Algorithms.WordRAM Cslib.Algorithms.WordRAM.SparseLinearAlgebra Cslib.WordRAM Matrix

public section

/-- Primality fact for the `ZMod 5` test witnesses. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Nonsingular `2 × 2` system over `ZMod 5` has a solution in `krylovSubspace A b`. -/
theorem krylov_solvable_zmod5 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![2, 1; 0, 3]
    let b : Fin 2 → ZMod 5 := ![1, 2]
    ∃ x ∈ krylovSubspace A b, A *ᵥ x = b := by
  intro A b
  have hdet : IsUnit A.det := by
    rw [show A.det = 1 by simp [A, Matrix.det_fin_two]; rfl]; exact isUnit_one
  obtain ⟨hiff, _⟩ := krylov_solvable_iff A b
  exact hiff.mp (minpolyVec_coeff_zero_ne_zero_of_isUnit_det A b hdet)

/-- Nilpotent `2 × 2` system over `ZMod 2` yields a certified nonzero kernel vector. -/
theorem krylov_kernel_nilpotent_zmod2 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    let b : Fin 2 → ZMod 2 := ![0, 1]
    let z := (Polynomial.aeval A (Polynomial.divX (minpolyVec A b))).mulVec b
    z ≠ 0 ∧ A *ᵥ z = 0 := by
  intro A b; obtain ⟨hiff, hker⟩ := krylov_solvable_iff A b
  refine hker ?_; by_contra hne; obtain ⟨x, _, hAx⟩ := hiff.mp hne
  have h1 := congr_fun hAx 1; simp [A, b, Matrix.mulVec, dotProduct] at h1

/-- Deterministic single-projection Krylov step solves a concrete `2 × 2` sparse system over
`ZMod 5` from `Data.init` / `State.init` given a caller-supplied separating projection `u`, with
canonical `< 5` outputs and halting `ExecutesList`. -/
theorem projected_krylov_step_zmod5 :
    let S : SparseModPSystem :=
      { dim := 2, modulus := 5, rows := ![[(0, 2), (1, 1)], [(1, 3)]], rhs := ![1, 2] }
    let u : Fin 2 → ℕ := ![1, 0]
    (∃ y, ExecWithin 16 projectedKrylovStepCode (Data.init (encodeProjectedKrylovInput S u)) y
        (projectedKrylovStepTime S.dim (CSR.m S.dim S.rows) S.modulus) ∧
        outputList y.mem (y.regs rOut) = projectedKrylovStepOutput S u ∧
        (∀ i : Fin 2, y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) < S.modulus) ∧
        y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
    (∃ steps ≤ projectedKrylovStepTime S.dim (CSR.m S.dim S.rows) S.modulus + 1,
        ExecutesList 16 projectedKrylovStepProgram (State.init (encodeProjectedKrylovInput S u))
          (projectedKrylovStepOutput S u) steps) := by
  intro S u
  have hcan : S.IsCanonical :=
    ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
  have hu_lt : ∀ i : Fin 2, u i < S.modulus := fun i => by fin_cases i <;> decide
  have hmod : Fits 16 (S.modulus * S.modulus + S.modulus + 4) := by decide
  have hspace : Fits 16 (CSR.dbase S.dim S.rows + 10 * S.dim + 24) := by
    change CSR.dbase 2 S.rows + 10 * 2 + 24 < 2 ^ 16; decide
  constructor
  · obtain ⟨y, hexec, -, -, hlist, hlt, hst1, -, hok⟩ :=
      projectedKrylovStepCode_exec S u hcan hu_lt hmod hspace
    have hdet : IsUnit S.toMatrix.det := by
      rw [show S.toMatrix.det = 1 by simp [S, SparseModPSystem.toMatrix, Matrix.det_fin_two]; rfl]
      exact isUnit_one
    have hsep : IsKrylovSeparating S.toMatrix S.toRhs (fun i => (u i : ZMod S.modulus)) := by
      intro g hg
      have h0 := hg 0 (by decide); rw [annihilatesSeq_of_mul_vec] at h0
      have h1 := hg 1 (by decide); rw [annihilatesSeq_of_mul_vec] at h1
      set v := (Polynomial.aeval S.toMatrix g).mulVec S.toRhs
      have hv0 : v 0 = 0 := by simpa [S, u, v, dotProduct, Fin.sum_univ_two] using h0
      have hv1 : v 1 = 0 := by
        have h1' : (S.toMatrix *ᵥ v) 0 = 0 := by
          simpa [S, u, v, dotProduct, Fin.sum_univ_two] using h1
        have hrow : (S.toMatrix *ᵥ v) 0 = 2 * v 0 + v 1 := by
          simp [S, SparseModPSystem.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hrow, hv0, mul_zero, zero_add] at h1'; exact h1'
      ext i; fin_cases i <;> assumption
    exact ⟨y, hexec, hlist, hlt, hok hdet hsep, hst1 (hok hdet hsep)⟩
  · exact projectedKrylovStepProgram_executesList S u hcan hu_lt hmod hspace

/-- Deterministic coordinate-adaptive Krylov solves invertible and singular `ZMod 2` systems from
`Data.init` / `State.init` with exact `rDeg`, canonical `< 2` outputs, and halting
`ExecutesList`. -/
theorem adaptive_krylov_zmod2 :
    let S₁ : SparseModPSystem :=
      { dim := 2, modulus := 2, rows := ![[(0, 1), (1, 1)], [(1, 1)]], rhs := ![0, 1] }
    let S₂ : SparseModPSystem :=
      { dim := 2, modulus := 2, rows := ![[(1, 1)], []], rhs := ![0, 1] }
    (∃ y, ExecWithin 16 adaptiveKrylovCode (Data.init (encodeAdaptiveInput S₁)) y
        (adaptiveKrylovTime S₁.dim (CSR.m S₁.dim S₁.rows)
          (minpolyVec S₁.toMatrix S₁.toRhs).natDegree S₁.modulus) ∧
        outputList y.mem (y.regs rOut) = adaptiveKrylovOutput S₁ ∧
        y.regs rDeg = (minpolyVec S₁.toMatrix S₁.toRhs).natDegree ∧
        decodePoly S₁ y = minpolyVec S₁.toMatrix S₁.toRhs ∧
        (∀ i : Fin 2, y.mem (CSR.dbase S₁.dim S₁.rows + 2 * S₁.dim + i.val) < S₁.modulus) ∧
        y.regs rStatus = 1 ∧ S₁.toMatrix *ᵥ decodeVec S₁ y = S₁.toRhs) ∧
    (∃ steps ≤ adaptiveKrylovTime S₁.dim (CSR.m S₁.dim S₁.rows)
          (minpolyVec S₁.toMatrix S₁.toRhs).natDegree S₁.modulus + 1,
        ExecutesList 16 adaptiveKrylovProgram (State.init (encodeAdaptiveInput S₁))
          (adaptiveKrylovOutput S₁) steps) ∧
    (∃ y, ExecWithin 16 adaptiveKrylovCode (Data.init (encodeAdaptiveInput S₂)) y
        (adaptiveKrylovTime S₂.dim (CSR.m S₂.dim S₂.rows)
          (minpolyVec S₂.toMatrix S₂.toRhs).natDegree S₂.modulus) ∧
        outputList y.mem (y.regs rOut) = adaptiveKrylovOutput S₂ ∧
        y.regs rDeg = (minpolyVec S₂.toMatrix S₂.toRhs).natDegree ∧
        decodePoly S₂ y = minpolyVec S₂.toMatrix S₂.toRhs ∧
        (∀ i : Fin 2, y.mem (CSR.dbase S₂.dim S₂.rows + 2 * S₂.dim + i.val) < S₂.modulus) ∧
        y.regs rStatus = 2 ∧ decodeVec S₂ y ≠ 0 ∧ S₂.toMatrix *ᵥ decodeVec S₂ y = 0) := by
  intro S₁ S₂
  have hcan1 : S₁.IsCanonical :=
    ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
  have hcan2 : S₂.IsCanonical :=
    ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
  have hmod1 : Fits 16 (S₁.modulus * S₁.modulus + S₁.modulus + 4) := by decide
  have hspace1 : Fits 16 (CSR.dbase S₁.dim S₁.rows + 10 * S₁.dim + 32) := by
    change CSR.dbase 2 S₁.rows + 10 * 2 + 32 < 2 ^ 16; decide
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨y, hexec, -, -, hlist, hdeg, hpoly, hlt, -, hnz, -⟩ :=
      adaptiveKrylovCode_exec S₁ hcan1 hmod1 hspace1
    have hdet : IsUnit S₁.toMatrix.det := by
      rw [show S₁.toMatrix.det = 1 by simp [S₁, SparseModPSystem.toMatrix, Matrix.det_fin_two]]
      exact isUnit_one
    obtain ⟨hs1, hsol⟩ := hnz (minpolyVec_coeff_zero_ne_zero_of_isUnit_det _ _ hdet)
    exact ⟨y, hexec, hlist, hdeg, hpoly, hlt, hs1, hsol⟩
  · exact adaptiveKrylovProgram_executesList S₁ hcan1 hmod1 hspace1
  · have hmod2 : Fits 16 (S₂.modulus * S₂.modulus + S₂.modulus + 4) := by decide
    have hspace2 : Fits 16 (CSR.dbase S₂.dim S₂.rows + 10 * S₂.dim + 32) := by
      change CSR.dbase 2 S₂.rows + 10 * 2 + 32 < 2 ^ 16; decide
    obtain ⟨y, hexec, -, -, hlist, hdeg, hpoly, hlt, -, -, hzero⟩ :=
      adaptiveKrylovCode_exec S₂ hcan2 hmod2 hspace2
    have hc0 : (minpolyVec S₂.toMatrix S₂.toRhs).coeff 0 = 0 := by
      obtain ⟨hiff, _⟩ := krylov_solvable_iff S₂.toMatrix S₂.toRhs
      by_contra hne; obtain ⟨x, _, hAx⟩ := hiff.mp hne; have h1 := congr_fun hAx 1
      simp [S₂, SparseModPSystem.toMatrix, SparseModPSystem.toRhs, Matrix.mulVec, dotProduct] at h1
    obtain ⟨hs2, hne, hker⟩ := hzero hc0
    exact ⟨y, hexec, hlist, hdeg, hpoly, hlt, hs2, hne, hker⟩

/-- Concrete non-vacuity witnesses for `ProjectedSparseSystem`,
`inputFits_encodeProjectedKrylovInput`, `projectedKrylovStepProgram_computesListInTime`, and
public decoding of `projectedKrylovStepOutput` directly on the `Program` output lists (both
invertible solution `status = 1` over `ZMod 5` and singular kernel witness `status = 2` over
`ZMod 2`, under explicit `IsKrylovSeparating` certificates). -/
theorem projected_krylov_step_computesListInTime_witness :
    let inst₁ : ProjectedSparseSystem :=
      { system := { dim := 2, modulus := 5, rows := ![[(0, 2), (1, 1)], [(1, 3)]], rhs := ![1, 2] }
        modulusPrime := by decide
        proj := ![1, 0] }
    let inst₂ : ProjectedSparseSystem :=
      { system := { dim := 2, modulus := 2, rows := ![[(1, 1)], []], rhs := ![0, 1] }
        modulusPrime := by decide
        proj := ![1, 0] }
    (∃ ws steps,
        ExecutesList 16 projectedKrylovStepProgram
          (State.init (encodeProjectedKrylovInput inst₁.system inst₁.proj)) ws steps ∧
        steps ≤ projectedKrylovStepTime inst₁.system.dim (CSR.m inst₁.system.dim inst₁.system.rows)
          inst₁.system.modulus + 1 ∧
        ws.length = inst₁.system.dim + 1 ∧
        decodeProjectedKrylovStatus ws = 1 ∧
        inst₁.system.toMatrix *ᵥ decodeProjectedKrylovVec inst₁.system ws = inst₁.system.toRhs) ∧
    (∃ ws steps,
        ExecutesList 16 projectedKrylovStepProgram
          (State.init (encodeProjectedKrylovInput inst₂.system inst₂.proj)) ws steps ∧
        steps ≤ projectedKrylovStepTime inst₂.system.dim (CSR.m inst₂.system.dim inst₂.system.rows)
          inst₂.system.modulus + 1 ∧
        ws.length = inst₂.system.dim + 1 ∧
        decodeProjectedKrylovStatus ws = 2 ∧
        decodeProjectedKrylovVec inst₂.system ws ≠ 0 ∧
        inst₂.system.toMatrix *ᵥ decodeProjectedKrylovVec inst₂.system ws = 0) := by
  intro inst₁ inst₂
  constructor
  · have hcan : inst₁.system.IsCanonical :=
      ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
    have hu_lt : ∀ i : Fin inst₁.system.dim, inst₁.proj i < inst₁.system.modulus :=
      fun i => by fin_cases i <;> decide
    have hmod : Fits 16 (inst₁.system.modulus * inst₁.system.modulus + inst₁.system.modulus + 4) :=
      by decide
    have hspace :
        Fits 16 (CSR.dbase inst₁.system.dim inst₁.system.rows + 10 * inst₁.system.dim + 24) := by
      change CSR.dbase 2 inst₁.system.rows + 10 * 2 + 24 < 2 ^ 16; decide
    have hfits : InputFits 16 (encodeProjectedKrylovInput inst₁.system inst₁.proj) :=
      inputFits_encodeProjectedKrylovInput inst₁.system inst₁.proj hcan hu_lt hmod hspace
    obtain ⟨steps, hexec, hle⟩ :=
      projectedKrylovStepProgram_computesListInTime inst₁ 16 ⟨hcan, hu_lt, hmod, hspace⟩ hfits
    have : Fact inst₁.system.modulus.Prime := ⟨inst₁.modulusPrime⟩
    have hdet : IsUnit inst₁.system.toMatrix.det := by
      rw [show inst₁.system.toMatrix.det = 1 by
        simp [inst₁, SparseModPSystem.toMatrix, Matrix.det_fin_two]; rfl]
      exact isUnit_one
    have hsep : IsKrylovSeparating inst₁.system.toMatrix inst₁.system.toRhs
        (fun i => (inst₁.proj i : ZMod inst₁.system.modulus)) := by
      intro g hg
      have h0 := hg 0 (by decide); rw [annihilatesSeq_of_mul_vec] at h0
      have h1 := hg 1 (by decide); rw [annihilatesSeq_of_mul_vec] at h1
      set v := (Polynomial.aeval inst₁.system.toMatrix g).mulVec inst₁.system.toRhs
      have hv0 : v 0 = 0 := by simpa [inst₁, v, dotProduct, Fin.sum_univ_two] using h0
      have hv1 : v 1 = 0 := by
        have h1' : (inst₁.system.toMatrix *ᵥ v) 0 = 0 := by
          simpa [inst₁, v, dotProduct, Fin.sum_univ_two] using h1
        have hrow : (inst₁.system.toMatrix *ᵥ v) 0 = 2 * v 0 + v 1 := by
          simp [inst₁, SparseModPSystem.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hrow, hv0, mul_zero, zero_add] at h1'; exact h1'
      ext i; fin_cases i <;> assumption
    have hst :
        decodeProjectedKrylovStatus (projectedKrylovStepOutput inst₁.system inst₁.proj) = 1 :=
      projectedKrylovStepOutput_status_eq_one_of_isKrylovSeparating
        inst₁.system inst₁.proj hdet hsep
    exact ⟨projectedKrylovStepOutput inst₁.system inst₁.proj, steps, hexec, hle,
      projectedKrylovStepOutput_length inst₁.system inst₁.proj, hst,
      projectedKrylovStepOutput_sol_of_status_eq_one inst₁.system inst₁.proj hst⟩
  · have hcan : inst₂.system.IsCanonical :=
      ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
    have hu_lt : ∀ i : Fin inst₂.system.dim, inst₂.proj i < inst₂.system.modulus :=
      fun i => by fin_cases i <;> decide
    have hmod : Fits 16 (inst₂.system.modulus * inst₂.system.modulus + inst₂.system.modulus + 4) :=
      by decide
    have hspace :
        Fits 16 (CSR.dbase inst₂.system.dim inst₂.system.rows + 10 * inst₂.system.dim + 24) := by
      change CSR.dbase 2 inst₂.system.rows + 10 * 2 + 24 < 2 ^ 16; decide
    have hfits : InputFits 16 (encodeProjectedKrylovInput inst₂.system inst₂.proj) :=
      inputFits_encodeProjectedKrylovInput inst₂.system inst₂.proj hcan hu_lt hmod hspace
    obtain ⟨steps, hexec, hle⟩ :=
      projectedKrylovStepProgram_computesListInTime inst₂ 16 ⟨hcan, hu_lt, hmod, hspace⟩ hfits
    have : Fact inst₂.system.modulus.Prime := ⟨inst₂.modulusPrime⟩
    have hc0 : (minpolyVec inst₂.system.toMatrix inst₂.system.toRhs).coeff 0 = 0 := by
      obtain ⟨hiff, _⟩ := krylov_solvable_iff inst₂.system.toMatrix inst₂.system.toRhs
      by_contra hne; obtain ⟨x, _, hAx⟩ := hiff.mp hne; have h1 := congr_fun hAx 1
      simp [inst₂, SparseModPSystem.toMatrix, SparseModPSystem.toRhs,
        Matrix.mulVec, dotProduct] at h1
    have hsep : IsKrylovSeparating inst₂.system.toMatrix inst₂.system.toRhs
        (fun i => (inst₂.proj i : ZMod inst₂.system.modulus)) := by
      intro g hg
      have h0 := hg 0 (by decide); rw [annihilatesSeq_of_mul_vec] at h0
      have h1 := hg 1 (by decide); rw [annihilatesSeq_of_mul_vec] at h1
      set v := (Polynomial.aeval inst₂.system.toMatrix g).mulVec inst₂.system.toRhs
      have hv0 : v 0 = 0 := by simpa [inst₂, v, dotProduct, Fin.sum_univ_two] using h0
      have hv1 : v 1 = 0 := by
        have h1' : (inst₂.system.toMatrix *ᵥ v) 0 = 0 := by
          simpa [inst₂, v, dotProduct, Fin.sum_univ_two] using h1
        have hrow : (inst₂.system.toMatrix *ᵥ v) 0 = v 1 := by
          simp [inst₂, SparseModPSystem.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rwa [hrow] at h1'
      ext i; fin_cases i <;> assumption
    have hst :
        decodeProjectedKrylovStatus (projectedKrylovStepOutput inst₂.system inst₂.proj) = 2 :=
      projectedKrylovStepOutput_status_eq_two_of_isKrylovSeparating inst₂.system inst₂.proj hc0 hsep
    obtain ⟨hne, hker⟩ :=
      projectedKrylovStepOutput_kernel_of_status_eq_two inst₂.system inst₂.proj hst
    exact ⟨projectedKrylovStepOutput inst₂.system inst₂.proj, steps, hexec, hle,
      projectedKrylovStepOutput_length inst₂.system inst₂.proj, hst, hne, hker⟩

/-- Concrete non-vacuity witnesses for `PrimeSparseSystem`, `inputFits_encodeAdaptiveInput`,
`adaptiveKrylovProgram_computesListInTime`, and public decoding of `adaptiveKrylovOutput` directly
on the `Program` output lists (recovering `minpolyVec` and certifying both solved `status = 1` and
kernel `status = 2` over `ZMod 2`). -/
theorem adaptive_krylov_computesListInTime_witness :
    let P₁ : PrimeSparseSystem :=
      { system := { dim := 2, modulus := 2, rows := ![[(0, 1), (1, 1)], [(1, 1)]], rhs := ![0, 1] }
        modulusPrime := by decide }
    let P₂ : PrimeSparseSystem :=
      { system := { dim := 2, modulus := 2, rows := ![[(1, 1)], []], rhs := ![0, 1] }
        modulusPrime := by decide }
    (∃ ws steps,
        ExecutesList 16 adaptiveKrylovProgram
          (State.init (encodeAdaptiveInput P₁.system)) ws steps ∧
        steps ≤ adaptiveKrylovTime P₁.system.dim (CSR.m P₁.system.dim P₁.system.rows)
          (minpolyVec P₁.system.toMatrix P₁.system.toRhs).natDegree P₁.system.modulus + 1 ∧
        ws.length = P₁.system.dim + (minpolyVec P₁.system.toMatrix P₁.system.toRhs).natDegree + 3 ∧
        decodeAdaptiveDeg ws = (minpolyVec P₁.system.toMatrix P₁.system.toRhs).natDegree ∧
        decodeAdaptivePoly P₁.system ws = minpolyVec P₁.system.toMatrix P₁.system.toRhs ∧
        decodeAdaptiveStatus ws = 1 ∧
        P₁.system.toMatrix *ᵥ decodeAdaptiveVec P₁.system ws = P₁.system.toRhs) ∧
    (∃ ws steps,
        ExecutesList 16 adaptiveKrylovProgram
          (State.init (encodeAdaptiveInput P₂.system)) ws steps ∧
        steps ≤ adaptiveKrylovTime P₂.system.dim (CSR.m P₂.system.dim P₂.system.rows)
          (minpolyVec P₂.system.toMatrix P₂.system.toRhs).natDegree P₂.system.modulus + 1 ∧
        ws.length = P₂.system.dim + (minpolyVec P₂.system.toMatrix P₂.system.toRhs).natDegree + 3 ∧
        decodeAdaptiveDeg ws = (minpolyVec P₂.system.toMatrix P₂.system.toRhs).natDegree ∧
        decodeAdaptivePoly P₂.system ws = minpolyVec P₂.system.toMatrix P₂.system.toRhs ∧
        decodeAdaptiveStatus ws = 2 ∧
        decodeAdaptiveVec P₂.system ws ≠ 0 ∧
        P₂.system.toMatrix *ᵥ decodeAdaptiveVec P₂.system ws = 0) := by
  intro P₁ P₂
  constructor
  · have hcan : P₁.system.IsCanonical :=
      ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
    have hmod : Fits 16 (P₁.system.modulus * P₁.system.modulus + P₁.system.modulus + 4) := by decide
    have hspace : Fits 16 (CSR.dbase P₁.system.dim P₁.system.rows + 10 * P₁.system.dim + 32) := by
      change CSR.dbase 2 P₁.system.rows + 10 * 2 + 32 < 2 ^ 16; decide
    have hfits : InputFits 16 (encodeAdaptiveInput P₁.system) :=
      inputFits_encodeAdaptiveInput P₁.system hcan hmod hspace
    obtain ⟨steps, hexec, hle⟩ :=
      adaptiveKrylovProgram_computesListInTime P₁ 16 ⟨hcan, hmod, hspace⟩ hfits
    have : Fact P₁.system.modulus.Prime := ⟨P₁.modulusPrime⟩
    have hdet : IsUnit P₁.system.toMatrix.det := by
      rw [show P₁.system.toMatrix.det = 1 by
        simp [P₁, SparseModPSystem.toMatrix, Matrix.det_fin_two]]
      exact isUnit_one
    have hst : decodeAdaptiveStatus (adaptiveKrylovOutput P₁.system) = 1 :=
      decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_of_isUnit_det P₁.system hdet
    exact ⟨adaptiveKrylovOutput P₁.system, steps, hexec, hle,
      adaptiveKrylovOutput_length P₁.system,
      decodeAdaptiveDeg_adaptiveKrylovOutput P₁.system,
      decodeAdaptivePoly_adaptiveKrylovOutput P₁.system, hst,
      adaptiveKrylovOutput_sol_of_status_eq_one P₁.system hst⟩
  · have hcan : P₂.system.IsCanonical :=
      ⟨fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
    have hmod : Fits 16 (P₂.system.modulus * P₂.system.modulus + P₂.system.modulus + 4) := by decide
    have hspace : Fits 16 (CSR.dbase P₂.system.dim P₂.system.rows + 10 * P₂.system.dim + 32) := by
      change CSR.dbase 2 P₂.system.rows + 10 * 2 + 32 < 2 ^ 16; decide
    have hfits : InputFits 16 (encodeAdaptiveInput P₂.system) :=
      inputFits_encodeAdaptiveInput P₂.system hcan hmod hspace
    obtain ⟨steps, hexec, hle⟩ :=
      adaptiveKrylovProgram_computesListInTime P₂ 16 ⟨hcan, hmod, hspace⟩ hfits
    have : Fact P₂.system.modulus.Prime := ⟨P₂.modulusPrime⟩
    have hc0 : (minpolyVec P₂.system.toMatrix P₂.system.toRhs).coeff 0 = 0 := by
      obtain ⟨hiff, _⟩ := krylov_solvable_iff P₂.system.toMatrix P₂.system.toRhs
      by_contra hne; obtain ⟨x, _, hAx⟩ := hiff.mp hne; have h1 := congr_fun hAx 1
      simp [P₂, SparseModPSystem.toMatrix, SparseModPSystem.toRhs, Matrix.mulVec, dotProduct] at h1
    have hst : decodeAdaptiveStatus (adaptiveKrylovOutput P₂.system) = 2 :=
      (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff P₂.system).mpr hc0
    obtain ⟨hne, hker⟩ := adaptiveKrylovOutput_kernel_of_status_eq_two P₂.system hst
    exact ⟨adaptiveKrylovOutput P₂.system, steps, hexec, hle,
      adaptiveKrylovOutput_length P₂.system,
      decodeAdaptiveDeg_adaptiveKrylovOutput P₂.system,
      decodeAdaptivePoly_adaptiveKrylovOutput P₂.system, hst, hne, hker⟩

/-- Concrete boundary witness: `IsKrylovSeparating` is genuinely non-trivial even on an invertible
system — on `A = diag(1, 2)` and `b = ![1, 1]` over `ZMod 5`, the projection `u = ![1, 0]` is not
Krylov-separating. -/
theorem not_isKrylovSeparating_invertible_zmod5 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 0; 0, 2]
    let b : Fin 2 → ZMod 5 := ![1, 1]
    let u : Fin 2 → ZMod 5 := ![1, 0]
    IsUnit A.det ∧ ¬ IsKrylovSeparating A b u := by
  intro A b u
  refine ⟨?_, ?_⟩
  · rw [show A.det = 2 by simp [A, Matrix.det_fin_two]]
    exact isUnit_iff_ne_zero.mpr (by decide)
  · intro hsep
    have hpow0 : ∀ k : ℕ, ((A ^ k) *ᵥ b) 0 = 1 := by
      intro k
      induction k with
      | zero => simp [b]
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ih
    have hproj : ∀ k : ℕ, u ⬝ᵥ ((A ^ k) *ᵥ b) = 1 := fun k => by
      simpa [u, dotProduct, Fin.sum_univ_two] using hpow0 k
    have hdeg : (Polynomial.X - 1 : Polynomial (ZMod 5)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    have hann := hsep (Polynomial.X - 1) fun k _ => by
      rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one, hproj, hproj]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
    have h1 : (2 : ZMod 5) - 1 = 0 := by
      simpa [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hann 1
    exact absurd h1 (by decide)

/-- Concrete boundary checks for public `projectedKrylovStepOutput` (status `0` on a non-separating
projection over `ZMod 2`) and public `adaptiveKrylovOutput` (`decodeAdaptiveVec` lies in
`krylovSubspace` without `import all`). -/
private theorem krylov_output_public_decoders_boundary :
    let inst₁ : ProjectedSparseSystem :=
      { system := { dim := 1, modulus := 2, rows := ![[(0, 1)]], rhs := ![1] }
        modulusPrime := by decide
        proj := ![0] }
    let inst₂ : PrimeSparseSystem :=
      { system := { dim := 2, modulus := 2, rows := ![[(0, 1)], []], rhs := ![1, 0] }
        modulusPrime := by decide }
    letI : Fact inst₁.system.modulus.Prime := ⟨inst₁.modulusPrime⟩
    letI : Fact inst₂.system.modulus.Prime := ⟨inst₂.modulusPrime⟩
    decodeProjectedKrylovStatus (projectedKrylovStepOutput inst₁.system inst₁.proj) = 0 ∧
      decodeAdaptiveVec inst₂.system (adaptiveKrylovOutput inst₂.system) ∈
        krylovSubspace inst₂.system.toMatrix inst₂.system.toRhs := by
  intro inst₁ inst₂
  have : Fact inst₁.system.modulus.Prime := ⟨inst₁.modulusPrime⟩
  have : Fact inst₂.system.modulus.Prime := ⟨inst₂.modulusPrime⟩
  constructor
  · rw [decodeProjectedKrylovStatus_projectedKrylovStepOutput]
    unfold wiedemannStreamStatus wiedemannStreamVec
    dsimp only
    have hseq : (fun k =>
        (fun i => (inst₁.proj i : ZMod inst₁.system.modulus)) ⬝ᵥ
          ((inst₁.system.toMatrix ^ k) *ᵥ inst₁.system.toRhs)) = 0 := by
      ext k; simp [inst₁, dotProduct]
    rw [hseq, Cslib.LinearRecurringSeq.minpoly_eq_one_iff.mpr rfl]
    have hne : (0 : Fin 1 → ZMod 2) ≠ inst₁.system.toRhs := by
      intro h; have h0 := congr_fun h 0; simp [inst₁, SparseModPSystem.toRhs] at h0
    simp [hne]
  · rw [decodeAdaptiveVec_adaptiveKrylovOutput]
    unfold adaptiveKrylovVec
    dsimp only
    have hz :
        (Polynomial.aeval inst₂.system.toMatrix
          (minpolyVec inst₂.system.toMatrix inst₂.system.toRhs).divX).mulVec
          inst₂.system.toRhs ∈ krylovSubspace inst₂.system.toMatrix inst₂.system.toRhs :=
      (mem_krylovSubspace_iff_exists_aeval _ _ _).mpr ⟨_, rfl⟩
    split_ifs
    · exact hz
    · exact Submodule.smul_mem _ _ hz

end

end CslibFrontierTests.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann
