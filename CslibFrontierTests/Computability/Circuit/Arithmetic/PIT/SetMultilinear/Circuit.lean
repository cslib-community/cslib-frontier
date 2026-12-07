/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Circuit
public import Mathlib.Data.ZMod.Basic

/-!
# Tests for `CslibFrontier.Computability.Circuit.Arithmetic.PIT.SetMultilinear.Circuit`

Concrete witnesses exercising `SMCircuit`, `evalAt_indicator_eq_coeff`,
`poly_eq_zero_iff_eval_allOnes_t_one`, `mapConsts`, and `DegZeroCircuit.foldDegZero`.
-/

@[expose] public section

namespace CslibFrontierTests.SetMultilinearCircuit

open Cslib.Circuits.Arithmetic.SetMultilinearPIT Finset

/-- A 3-gate `SMCircuit ℤ 2 2` computing `2 * X (0, 0) * X (1, 1)`. -/
def sampleSM : SMCircuit ℤ 2 2 where
  size := 3
  gates
    | ⟨0, _⟩ => .var 0 0 2
    | ⟨1, _⟩ => .var 1 1 1
    | ⟨2, _⟩ => .mul ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  blocks
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
    | ⟨2, _⟩ => {0, 1}
  blocks_nonempty i := by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  typed i := by
    fin_cases i
    · rfl
    · rfl
    · exact ⟨by decide, by decide⟩
  root := ⟨2, by decide⟩

/-- Indicator evaluation reads out the `blockMon` coefficient of `sampleSM`. -/
theorem coeff_sampleSM :
    sampleSM.poly.coeff
      (blockMon (sampleSM.blocks sampleSM.root) fun b => if b.val = 0 then 0 else 1) = 2 := by
  rw [SMCircuit.poly, ← SMCircuit.evalAt_indicator_eq_coeff sampleSM sampleSM.root]
  rw [SMCircuit.evalAt_eq]
  change (sampleSM.evalAt _ (liftChild ⟨0, Nat.zero_lt_two⟩)) *
    (sampleSM.evalAt _ (liftChild ⟨1, Nat.one_lt_two⟩)) = 2
  rw [SMCircuit.evalAt_eq, SMCircuit.evalAt_eq]
  simp [sampleSM, indicatorAssign]

/-- Ring homomorphisms commute with `SMCircuit.mapConsts` and `SMCircuit.poly`. -/
theorem poly_mapConsts_sampleSM :
    (sampleSM.mapConsts (Int.castRingHom (ZMod 4))).poly =
      MvPolynomial.map (Int.castRingHom (ZMod 4)) sampleSM.poly :=
  SMCircuit.poly_mapConsts _ sampleSM

/-- When `t = 1`, `C.poly = 0` iff `C.eval (fun _ _ => 1) = 0`. -/
theorem zero_iff_allOnes_t_one :
    let C : SMCircuit ℤ 2 1 :=
      { size := 1
        gates := fun _ => .zero {0, 1}
        blocks := fun _ => {0, 1}
        blocks_nonempty := fun _ => ⟨0, by simp⟩
        typed := fun _ => rfl
        root := ⟨0, by decide⟩ }
    C.poly = 0 :=
  (SMCircuit.poly_eq_zero_iff_eval_allOnes_t_one _).mpr
    (by rw [SMCircuit.eval, SMCircuit.evalAt_eq])

/-- `DegZeroCircuit.foldDegZero` preserves the root polynomial and block set over `ZMod 4`. -/
theorem foldDegZero_sample :
    let C : DegZeroCircuit (ZMod 4) 1 2 :=
      { size := 3
        gates
          | ⟨0, _⟩ => .const 3
          | ⟨1, _⟩ => .var 0 1 2
          | ⟨2, _⟩ => .mul ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
        blocks
          | ⟨0, _⟩ => ∅
          | ⟨1, _⟩ => {0}
          | ⟨2, _⟩ => {0}
        typed := fun i => by
          fin_cases i
          · rfl
          · rfl
          · exact ⟨by decide, by decide⟩
        root := ⟨2, by decide⟩
        root_nonempty := ⟨0, by simp⟩ }
    C.foldDegZero.poly = C.poly ∧ C.foldDegZero.blocks C.foldDegZero.root = C.blocks C.root :=
  ⟨DegZeroCircuit.poly_foldDegZero _, DegZeroCircuit.blocks_root_foldDegZero _⟩

end CslibFrontierTests.SetMultilinearCircuit
