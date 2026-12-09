/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.BoundedAllocation

/-!
# BoundedAllocation Regression Tests

Non-vacuous unit tests for `readAt_execBounded`, `writeAt_execBounded`, and
`zeroFillSliceCode_execBounded` (including nonzero memory clearing, outside preservation,
top-of-memory `base + len = 2 ^ w`, aliased `rBase = rLen` with word-valid width-`3` data, and
`¬ReadsWidth`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMBoundedAllocation

open Cslib.WordRAM

example :
    let x : Data 4 := ⟨![0, 0, 2, 3], fun a => a + 10⟩
    ∃ y, ExecBounded 4 10 (readAt 0 1 2 3) x y 2 ∧
      y.regs 0 = 5 ∧ y.regs 1 = 15 ∧ y.regs 2 = 2 ∧ y.regs 3 = 3 := by
  intro x
  refine ⟨_, readAt_execBounded (r := 4) (w := 4) (L := 10)
    (tmp := 0) (dst := 1) (ptr := 2) (idx := 3) (x := x) (by decide) (by decide), ?_⟩
  simp [x, Data.set]

example :
    let x : Data 4 := ⟨![0, 11, 2, 3], fun a => a + 10⟩
    ∃ y, ExecBounded 4 10 (writeAt 0 2 3 1) x y 2 ∧
      y.regs 0 = 5 ∧ y.mem 5 = 11 ∧ y.mem 4 = 14 ∧ y.mem ≠ x.mem := by
  intro x
  refine ⟨_, writeAt_execBounded (r := 4) (w := 4) (L := 10)
    (tmp := 0) (ptr := 2) (idx := 3) (src := 1) (x := x) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨by simp [x, Data.set, Data.write], by simp [x, Data.set, Data.write],
    by simp [x, Data.set, Data.write], ?_⟩
  intro hmem
  have h5 := congrFun hmem 5
  simp [x, Data.set, Data.write] at h5

example :
    let x : Data 6 := ⟨![4, 3, 9, 8, 7, 77], fun a => a + 10⟩
    (∃ y, ExecBounded 8 100 (zeroFillSliceCode 0 1 2 3 4) x y 23 ∧
        y.mem 4 = 0 ∧ y.mem 5 = 0 ∧ y.mem 6 = 0 ∧
        y.mem 3 = 13 ∧ y.mem 7 = 17 ∧ y.mem ≠ x.mem ∧
        y.regs 0 = 4 ∧ y.regs 1 = 3 ∧ y.regs 4 = 1 ∧ y.regs 5 = 77) ∧
      ¬(zeroFillSliceCode (r := 6) 0 1 2 3 4).ReadsWidth := by
  intro x
  obtain ⟨y, hy, hout, hin, hr0, hr1, hr4, hother⟩ :=
    zeroFillSliceCode_execBounded (w := 8) (L := 100) (x := x) 0 1 2 3 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨y, hy, hin 4 (by decide) (by decide), hin 5 (by decide) (by decide),
      hin 6 (by decide) (by decide), hout 3 (by decide), hout 7 (by decide), ?_,
      hr0, hr1, hr4, hother 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    zeroFillSliceCode_not_readsWidth 0 1 2 3 4⟩
  intro hmem
  have h4 := congrFun hmem 4
  rw [hin 4 (by decide) (by decide)] at h4
  exact absurd h4 (by decide)

example :
    let x : Data 4 := ⟨![4, 5, 6, 7], fun a => a % 7 + 1⟩
    ∃ y, ExecBounded 3 8 (zeroFillSliceCode 0 0 1 2 3) x y 29 ∧
      y.mem 3 = 4 ∧ y.mem 4 = 0 ∧ y.mem 7 = 0 ∧ y.mem 8 = 2 ∧
      y.regs 0 = 4 ∧ y.regs 3 = 1 := by
  intro x
  obtain ⟨y, hy, hout, hin, hr0, _, hr3, _⟩ :=
    zeroFillSliceCode_execBounded (w := 3) (L := 8) (x := x) 0 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, hout 3 (by decide), hin 4 (by decide) (by decide),
    hin 7 (by decide) (by decide), hout 8 (by decide), hr0, hr3⟩

end CslibFrontierTests.WordRAMBoundedAllocation
