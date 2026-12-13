/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.BinaryXorComplexity
import Mathlib.Tactic.FinCases

/-!
# Tests for Binary XOR Circuit Complexity and Transposition Duality

Client-level concrete witnesses for
`CslibFrontier.Computability.Circuit.Linear.BinaryXorComplexity`:
exact `1 × 2` complexity via transposition duality on `Cslib.Circuits.linearComplexity`,
zero-row penalty tightness, and unconditional `linearComplexity_mul_le` with a zero row.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.BinaryXorComplexity

open Matrix Cslib.Circuits Cslib.Circuits.Linear

/-- Exact `1 × 2` linear complexity (`1`) by transposition duality on `linearComplexity`, with
tight optimal affine circuit witness. -/
example :
    let M : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ => 1
    linearComplexity M = 1 ∧ zeroRowPenalty M = 0 ∧
      ∃ c : Circuit (affineSignature (ZMod 2)) 2 1,
        c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (M *ᵥ ·) ∧
        c.multiarySize = 1 ∧ c.size = 1 := by
  intro M
  have hrow : nonzeroRowCount M = 1 := by
    simpa using nonzeroRowCount_eq_of_forall_ne_zero (M := M) fun _ h =>
      one_ne_zero (congrFun h 0)
  have hcol : nonzeroColCount M = 2 := by
    simpa using nonzeroColCount_eq_of_forall_ne_zero (M := M) fun _ h =>
      one_ne_zero (congrFun h 0)
  have hT : linearComplexity Mᵀ = 0 := Nat.eq_zero_of_le_zero <| by
    let cT : Circuit (affineSignature (ZMod 2)) 1 2 :=
      ⟨Program.empty, fun _ => Wire.input 0⟩
    have hcompT : cT.Computes (affineInterpretation (ZMod 2)) (Mᵀ *ᵥ ·) := fun x =>
      funext fun j => by
        fin_cases j <;> simp [cT, Circuit.eval, Matrix.mulVec, dotProduct, M]
    simpa [cT, Circuit.multiarySize, Program.multiaryGates] using
      linearComplexity_le_multiarySize cT trivial hcompT
  have hdual := linearComplexity_add_nonzeroRowCount_eq_transpose M
  rw [hrow, hcol, hT] at hdual
  have hlc : linearComplexity M = 1 := by omega
  have hzp : zeroRowPenalty M = 0 := zeroRowPenalty_eq_zero fun _ h => one_ne_zero (congrFun h 0)
  obtain ⟨c, hfan, hc, hm, hs⟩ := exists_affineCircuit_eq_linearComplexity M
  exact ⟨hlc, hzp, c, hfan, hc, hm.trans hlc, by omega⟩

/-- Adding a zero row keeps `linearComplexity = 1` and raises tight total `size` to `2`, and
`linearComplexity_mul_le` applies unconditionally even when the right factor has a zero row. -/
example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i _ => if i = 0 then 1 else 0
    linearComplexity M = 1 ∧ zeroRowPenalty M = 1 ∧
      (∀ c : Circuit (affineSignature (ZMod 2)) 2 2,
        c.FanInAtMost 2 → c.Computes (affineInterpretation (ZMod 2)) (M *ᵥ ·) →
        1 ≤ c.multiarySize ∧ 2 ≤ c.size) ∧
      (∃ c : Circuit (affineSignature (ZMod 2)) 2 2,
        c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (M *ᵥ ·) ∧
        c.multiarySize = 1 ∧ c.size = 2) ∧
      linearComplexity (M * M) ≤ 2 := by
  classical
  intro M
  have hrow : nonzeroRowCount M = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 => M i ≠ 0) = {0} := by
      ext i; fin_cases i
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => rfl, fun _ h => one_ne_zero (congrFun h 0)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => absurd (funext fun j => by fin_cases j <;> rfl) h, fun h => by cases h⟩
    simp only [nonzeroRowCount, hfilt, Finset.card_singleton]
  have hcol : nonzeroColCount M = 2 := by
    simpa using nonzeroColCount_eq_of_forall_ne_zero (M := M) fun _ h =>
      one_ne_zero (congrFun h 0)
  have hT : linearComplexity Mᵀ = 0 := Nat.eq_zero_of_le_zero <| by
    let cT : Circuit (affineSignature (ZMod 2)) 2 2 :=
      ⟨Program.empty, fun _ => Wire.input 0⟩
    have hcompT : cT.Computes (affineInterpretation (ZMod 2)) (Mᵀ *ᵥ ·) := fun x =>
      funext fun j => by
        fin_cases j <;> simp [cT, Circuit.eval, Matrix.mulVec, dotProduct, M]
    simpa [cT, Circuit.multiarySize, Program.multiaryGates] using
      linearComplexity_le_multiarySize cT trivial hcompT
  have hdual := linearComplexity_add_nonzeroRowCount_eq_transpose M
  rw [hrow, hcol, hT] at hdual
  have hlc : linearComplexity M = 1 := by omega
  have hzp : zeroRowPenalty M = 1 :=
    zeroRowPenalty_eq_one ⟨1, funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨c, hfan, hc, hm, hs⟩ := exists_affineCircuit_eq_linearComplexity M
  have hmul : linearComplexity (M * M) ≤ 2 := by
    have := linearComplexity_mul_le M M
    omega
  exact ⟨hlc, hzp, fun d hdf hdc => ⟨hlc ▸ linearComplexity_le_multiarySize d hdf hdc, by
    have := linearComplexity_add_zeroRowPenalty_le_size hdf hdc; omega⟩,
    ⟨c, hfan, hc, hm.trans hlc, by omega⟩, hmul⟩

end CslibFrontierTests.Computability.Circuit.Linear.BinaryXorComplexity
