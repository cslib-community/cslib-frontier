/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.PackedFieldScan

/-! The native field reader preserves memory and keeps a failed verdict after a valid digit. -/

namespace CslibFrontierTests.WordRAMPackedFieldScan

open Cslib.WordRAM

private def tape (a : ℕ) : ℕ :=
  if a = 4 ∨ a = 6 then 1 else if a = 5 then 2 else 0

-- The reader visits addresses 6, 5, 4. It treats the middle cell as zero and
-- the final valid digit does not clear the failure.
example : ∃ y, ExecWithin 4 PackedFieldScan.code (PackedFieldScan.initial 4 3 tape) y 35 ∧
    y.regs PackedFieldScan.value = 5 ∧ y.regs PackedFieldScan.verdict = 0 ∧ y.mem = tape := by
  obtain ⟨y, hExec, hMem, hValue, hBound, hValid⟩ :=
    PackedFieldScan.exec (w := 4) 4 3 tape (by decide) (by decide)
  have hInvalid : y.regs PackedFieldScan.verdict ≠ 1 := by
    intro h
    exact (by decide : ¬ tape (4 + 1) < 2) (hValid.mp h 1 (by decide))
  have hDecoded : (Cslib.BitString.equivFin 3 (PackedFieldScan.bits tape 4 3)).val = 5 := by
    decide
  exact ⟨y, hExec, hValue.trans hDecoded, by omega, hMem⟩

end CslibFrontierTests.WordRAMPackedFieldScan
