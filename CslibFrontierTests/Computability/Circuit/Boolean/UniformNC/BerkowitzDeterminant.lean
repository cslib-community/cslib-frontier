/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.BerkowitzDeterminant

/-!
# Tests for `UniformNC.BerkowitzDeterminant`

Concrete algebraic, two's-complement, circuit-evaluation, and `STCON`-to-determinant boundary
witnesses exercising `Cslib.Circuits.Boolean.Berkowitz`.
-/

namespace CslibFrontierTests.BerkowitzDeterminant

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Berkowitz
open Cslib.Complexity Matrix

/-- Concrete `2 × 2` integer matrix check for `berkowitz_prod_eq_charpoly`:
`det !![1, 2; 3, 4] = -2`. -/
example :
    ((List.ofFn (berkowitzMatrix (!![(1 : ℤ), 2; 3, 4]))).prod) ⟨2, by decide⟩ 0 = -2 := by
  rw [berkowitz_prod_eq_charpoly]
  decide

/-- Concrete `2 × 2` Boolean matrices witness both membership and non-membership in
`boolMatDetZero` and `boolMatDetOdd`. -/
example :
    [true, false, false, true] ∉ boolMatDetZero ∧
    [true, false, false, true] ∈ boolMatDetOdd ∧
    [true, true, true, true] ∈ boolMatDetZero ∧
    [true, true, true, true] ∉ boolMatDetOdd := by
  have hsq : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hdet := h.2
    rw [show [true, false, false, true].length = 4 from rfl, hsq] at hdet
    exact absurd ((show (decodeBoolMat 2 [true, false, false, true]).det = 1 by decide).symm.trans
      hdet) (by decide)
  · refine ⟨by rw [show [true, false, false, true].length = 4 from rfl, hsq], ?_⟩
    rw [show [true, false, false, true].length = 4 from rfl, hsq]
    decide
  · refine ⟨by rw [show [true, true, true, true].length = 4 from rfl, hsq], ?_⟩
    rw [show [true, true, true, true].length = 4 from rfl, hsq]
    decide
  · intro h
    have hdet := h.2
    rw [show [true, true, true, true].length = 4 from rfl, hsq] at hdet
    exact hdet (by decide)

/-- Concrete `1 × 1` signed matrix `-1` (`[true, true]` in 2-bit two's complement) evaluates
correctly through `berkowitzDetCircuit` and witnesses `signedMatDetNonneg 1` failure. -/
example :
    twoComplementVal ((berkowitzDetCircuit 1 1).eval interpretation (fun _ => true)) = -1 ∧
    [true, true] ∉ signedMatDetNonneg 1 := by
  constructor
  · rw [eval_berkowitzDetCircuit_eq 1 1 (fun _ => true)]
    decide
  · intro h
    have hnn := h.2
    rw [show ([true, true].length / (1 + 1)).sqrt = 1 from Nat.sqrt_one] at hnn
    have hdet : (decodeSignedMat 1 1 [true, true]).det = -1 := by decide
    rw [hdet] at hnn
    omega

/-- Reachable and unreachable `2`-vertex `STCONInstance`s witness both directions of
`det_stconToDetMatrix_eq_zero_iff`. -/
example :
    let reach : STCONInstance :=
      { n := 2, adj := fun u v => decide (u = 0 ∧ v = 1), s := 0, t := 1 }
    let unreach : STCONInstance := { n := 2, adj := fun _ _ => false, s := 0, t := 1 }
    (stconToDetMatrix reach).det ≠ 0 ∧ (stconToDetMatrix unreach).det = 0 := by
  intro reach unreach
  constructor
  · intro h
    have h0 := (det_stconToDetMatrix_eq_zero_iff reach).mp h
    exact h0 (Relation.ReflTransGen.single rfl)
  · rw [det_stconToDetMatrix_eq_zero_iff]
    intro h
    have hmem : ∀ x y : Fin 2, Relation.ReflTransGen unreach.Adj x y → x = y := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | tail _ hstep _ => cases hstep
    exact absurd (hmem 0 1 h) (by decide)

/-- Public `LogspaceUniformNC 2`, `DSPACE((log₂ n)²)`, and `NL`-hardness headlines. -/
example :
    boolMatDetZero ∈ LogspaceUniformNC 2 ∧
    intMatDetZero ∈ LogspaceUniformNC 2 ∧
    (intMatDetZero : Set (List Bool)) ∈
      DSPACE Turing.MultiTapeTM.encBits (fun n => Nat.log2 n ^ 2) ∧
    LogSpaceReducible encSTCON Turing.MultiTapeTM.encBits STCONᶜ intMatDetZero :=
  ⟨boolMatDetZero_mem_LogspaceUniformNC_two, intMatDetZero_mem_LogspaceUniformNC_two,
    intMatDetZero_mem_DSPACE_log2_sq, STCON_compl_logSpaceReducible_intMatDetZero⟩

end CslibFrontierTests.BerkowitzDeterminant
