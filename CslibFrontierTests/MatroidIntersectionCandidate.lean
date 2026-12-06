/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Candidate
import Mathlib.Data.Fin.Embedding

/-!
# Word-RAM candidate buffers for matroid intersection

The sample callee reads the old and new candidate positions and writes its second answer
outside the buffer. A read at the old position distinguishes the insertion and exchange cases.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionCandidate

open Cslib.WordRAM Cslib.Algorithms.WordRAM.MatroidIntersection

private def sample : Data 9 where
  regs := ![3, 0, 2, 0, 1, 0, 0, 0, 8]
  mem := fun a => if a = 3 ∨ a = 4 then 1 else 0

private def observe : Code .standard 9 :=
  .seq (readAt 5 6 0 1) (.seq (readAt 5 7 0 2) (.op (.store 8 7)))

private def results (exchange : Bool) : Option (List ℕ) :=
  let code := withCandidate (Fin.castAddEmb 3) exchange observe
  (code.eval 4 0 sample).map fun (d, t) =>
    [t, d.regs 6, d.regs 7, d.mem 3, d.mem 4, d.mem 5, d.mem 8]

/-- The insertion exposes (one, one) to the callee, then restores (one, one, zero). -/
example : results false = some [9, 1, 1, 1, 1, 0, 1] := by decide

/-- An exchange clears the erased index temporarily and preserves both callee outputs. -/
example : results true = some [13, 0, 1, 1, 1, 0, 1] := by decide

/-- At two bits the addition computing address five faults before the callee is run. -/
example : ((withCandidate (Fin.castAddEmb 3) false observe).eval 2 0
    (sample.set 8 3)).isNone = true := by decide

end CslibFrontierTests.MatroidIntersectionCandidate
