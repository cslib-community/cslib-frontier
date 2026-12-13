/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance
meta import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance
import CslibFrontier.Computability.WordRAM.Structured.FastEval
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval

/-!
# Tests and Concrete Non-Vacuity Witnesses for Word-RAM `CircuitImbalance`

1. Multi-scale `Cslib.WordRAM` execution traces (`Code.eval`) on full-rank `1 × 3`, rank-deficient
   `2 × 3`, and full-rank `3 × 5` integer systems across `2 ^ 0` and `2 ^ 50` objective scales,
   confirming strict bit-length independence (`0` step-count sensitivity to `L`).
2. Concrete non-vacuity witness instantiating `ValidProjectionInput`, `ProjectionRegs`,
   `EncodesKernelProjection`, and `bareissKernelProjectCode_execWithin` on a `Data 32` state.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.LinearProgramming.CircuitImbalance

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.WordRAM.LinearProgramming

/-! ### 1. Multi-scale `Code.eval` WordRAM traces (strict `L`-independence) -/

/-- Construct an initial `Data 32` state encoding `matEntries` and `objEntries` in memory. -/
@[expose] def loadProjectionData (rows cols : ℕ) (matEntries objEntries : List ℤ) : Data 32 :=
  let matBase := 10
  let objBase := matBase + rows * cols + 2
  let wsBase := objBase + cols + 2
  let d0 : Data 32 :=
    (((((Data.init []).set ProjReg.rows rows).set ProjReg.cols cols).set
      ProjReg.matBase matBase).set ProjReg.objBase objBase).set ProjReg.wsBase wsBase
  let d1 := (List.range matEntries.length).foldl
    (fun d k => d.write (matBase + k) (encode (matEntries.getD k 0))) d0
  (List.range objEntries.length).foldl
    (fun d j => d.write (objBase + j) (encode (objEntries.getD j 0))) d1

/-- Run `bareissKernelProjectCode` via `Code.eval` and decode `(steps, p_num, p_den)`. -/
private def runProjectionTrace (w fuel rows cols : ℕ) (matEntries objEntries : List ℤ) :
    Option (ℕ × List ℤ × ℤ) :=
  let x := loadProjectionData rows cols matEntries objEntries
  match bareissKernelProjectCode.eval w fuel x with
  | none => none
  | some (y, t) =>
    let out := y.regs ProjReg.outBase
    let pNums := (List.range cols).map fun j => decode (y.mem (out + j))
    let pDen := decode (y.mem (out + cols))
    some (t, pNums, pDen)

/--
info: some (536, [9, 0, -9], 3)
-/
#guard_msgs in
#eval runProjectionTrace 48 5000 1 3 [1, 1, 1] [4, 1, -2]

/--
info: some (536, [9216, 0, -9216], 3)
-/
#guard_msgs in
#eval runProjectionTrace 48 5000 1 3 [1, 1, 1] [4096, 1024, -2048]

/--
info: some (536, [10133099161583616, 0, -10133099161583616], 3)
-/
#guard_msgs in
#eval runProjectionTrace 512 5000 1 3 [1, 1, 1]
  [4 * (2 : ℤ) ^ 50, 1 * (2 : ℤ) ^ 50, -2 * (2 : ℤ) ^ 50]

/--
info: some (1351, [2, -2, 10], 2)
-/
#guard_msgs in
#eval runProjectionTrace 48 5000 2 3 [1, 1, 0, 2, 2, 0] [3, 1, 5]

/--
info: some (5214, [4, 8, 0, -4, -8], 4)
-/
#guard_msgs in
#eval runProjectionTrace 64 20000 3 5
  [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] [2, 4, 3, 0, 0]

/--
info: some (5214, [4503599627370496, 9007199254740992, 0,
  -4503599627370496, -9007199254740992], 4)
-/
#guard_msgs (whitespace := lax) in
#eval runProjectionTrace 1024 20000 3 5
  [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
  [2 * (2 : ℤ) ^ 50, 4 * (2 : ℤ) ^ 50, 3 * (2 : ℤ) ^ 50, 0, 0]

/-! ### 2. Concrete Non-Vacuity Witness for `bareissKernelProjectCode_execWithin` -/

/-- Concrete `1 × 2` integer projection instance for non-vacuity testing. -/
@[expose] def inst1x2 : ProjectionInstance where
  rows := 1
  cols := 2
  matEntries := [1, 1]
  objEntries := [3, -1]

/-- Concrete non-vacuity instantiation of `ValidProjectionInput`, `ProjectionRegs`,
`EncodesKernelProjection`, and `bareissKernelProjectCode_execWithin` on `inst1x2`. -/
theorem inst1x2_execWithin_witness :
    let w := bareissGramWidth (inst1x2.rows + inst1x2.cols) 2
    let x := loadProjectionData 1 2 [1, 1] [3, -1]
    ∃ y, ExecWithin w bareissKernelProjectCode x y
        (184 * (inst1x2.rows + inst1x2.cols + 1) ^ 3) ∧
      ProjectionRegs inst1x2 x y ∧
      EncodesKernelProjection w y inst1x2 ∧
      Modifies (workspaceFootprint inst1x2 x) x.mem y.mem := by
  intro w x
  have hMagA : ∀ z ∈ inst1x2.matEntries, z.natAbs < 2 ^ 2 := by
    simp [inst1x2]
  have hMagC : ∀ z ∈ inst1x2.objEntries, z.natAbs < 2 ^ 2 := by
    simp [inst1x2]
  have hLayout : ValidProjectionInput w inst1x2 x := by
    have hw32 : 32 ≤ w := by decide
    have hpow : 64 ≤ 2 ^ w := le_trans (by decide : 64 ≤ 2 ^ 32)
      (Nat.pow_le_pow_right (by decide) hw32)
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 10 + 1 * 2 < 2 ^ w; omega
    · change 14 + 2 < 2 ^ w; omega
    · change 18 + (1 * 2 + 2 + 3) < 2 ^ w; omega
    · decide
    · decide
    · intro k hk
      dsimp only [inst1x2] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · intro j hj
      dsimp only [inst1x2] at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  exact bareissKernelProjectCode_execWithin inst1x2 2 w le_rfl hMagA hMagC x hLayout

end CslibFrontierTests.Algorithms.WordRAM.LinearProgramming.CircuitImbalance
