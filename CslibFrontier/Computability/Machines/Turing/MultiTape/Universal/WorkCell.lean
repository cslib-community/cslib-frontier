/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Layout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkCell.Motion

/-!
# Reading, writing and moving a logical work-tape head

These native binary machines use a reusable positive width on tape `2`. In a read, the logical
tape is tape `0` and its symbol is copied to scratch tape `1`. A write uses the same machine with
scratch as tape `0` and the logical tape as tape `1`. Separate tape embeddings select the two
directions. A move updates the physical position from `w * p` to `w * (p + d)`.

The exact halting times and the visited intervals refer to the runs that perform these operations.
-/

public section

namespace Turing.MultiTapeTM.Universal.WorkCell

variable {input : List Bool} (c : Cfg 3 Bool Unit input) {w : ℕ}

/-- Read one logical cell to scratch at the origin. Previously stored scratch data may occupy the
whole destination block. Its exterior must be blank for the result to be a standalone word. -/
theorem read_run (hw : 0 < w) (T : ℤ → Option ℕ) (p : ℤ)
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hsrc : c.workTapes 0 = tape w T) (hp : c.workTapePos 0 = w * p)
    (hdst : c.workTapePos 1 = 0) (hout : ∀ z, z < 0 ∨ (w : ℤ) ≤ z → c.workTapes 1 z = none)
    (hfit : (eSym (T p)).length ≤ w) :
    BlockRun transfer c
      { c with workTapes := Function.update c.workTapes 1 (tapeOfList (eSym (T p))) }
      (2 * w + 3) (transferCells c w) := by
  have h := transfer_run c w hwidth
  simpa only [transferred, hdst, hsrc, hp, readBlock hw T p hfit (c.workTapes 1) hout] using h

/-- Write a symbol block into one logical cell, restoring the three heads. The source may
be a field of a larger word. A subsequent read recovers the whole symbol when it fits. -/
theorem write_run (hw : 0 < w) (T : ℤ → Option ℕ) (p : ℤ) (v : Option ℕ)
    (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hsrc : SymbolAt w (c.workTapes 0) (c.workTapePos 0) v)
    (hdst : c.workTapes 1 = tape w T) (hp : c.workTapePos 1 = w * p) :
    BlockRun transfer c
      { c with workTapes := Function.update c.workTapes 1 (tape w (Function.update T p v)) }
      (2 * w + 3) (transferCells c w) := by
  have h := transfer_run c w hwidth
  have hblock : CopyBlock.writeBlock (tape w T) (w * p)
      (fun j => c.workTapes 0 (c.workTapePos 0 + j)) w = tape w (Function.update T p v) := by
    rw [← writeBlock hw T p v]
    funext z
    by_cases hz : (w : ℤ) * p ≤ z ∧ z < w * p + w
    · simpa [CopyBlock.writeBlock, hz] using hsrc (z - w * p) (by omega) (by omega)
    · simp [CopyBlock.writeBlock, hz]
  simpa only [transferred, hdst, hp, hblock] using h

/-- A single logical head motion, with no tape writes. The endpoint holds on both sides of zero. -/
theorem move_run (p : ℤ) (d : SignType) (hwidth : WidthAt (c.workTapes 2) (c.workTapePos 2) w)
    (hp : c.workTapePos 0 = w * p) :
    BlockRun (shift d) c
      { c with workTapePos := Function.update c.workTapePos 0 (w * (p + (d : ℤ))) }
      (2 * w + 4) (shiftCells c w d) := by
  have h := shift_run c w d hwidth
  simpa only [shifted, hp, mul_add] using h

end Turing.MultiTapeTM.Universal.WorkCell
