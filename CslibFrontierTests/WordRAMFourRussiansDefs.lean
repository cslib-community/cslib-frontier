/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.Defs
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses

/-!
# Four-Russians BitOp Predicates and Concrete Witness Tests

Covers runtime input-width capping and out-of-domain faults in `extendBitOps` / `capBitOps`,
and concrete non-trivial `BitOp` evaluations (`popcountBitOp`, `countZerosBitOp`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansDefs

open Cslib.WordRAM Cslib.WordRAM.FourRussians

private def sampleBitOp : BitOp := fun k x => k + x.val % 2

/-! ## Runtime `capBitOps` fault semantics and concrete `BitOp` checks -/

example : (extendBitOps .standard ![sampleBitOp] (fun _ => some 2)).interp 16 (.inr 0) ![3, 5] =
    none := rfl

example : (extendBitOps .standard ![sampleBitOp] (fun _ => some 2)).interp 16 (.inr 0) ![2, 4] =
    none := rfl

example : (extendBitOps .standard ![sampleBitOp] (fun _ => some 2)).interp 16 (.inr 0) ![2, 3] =
    some 3 := rfl

example : (capBitOps 1 (.op (.alu (.inr 0) 0 ![1, 2])) :
    Code (extendBitOps .standard ![sampleBitOp] (fun _ => some 1)) 3).eval 16 1
      ((Data.init []).set 1 2 |>.set 2 3) = none := by
  decide

example : (extendBitOps .standard ![sampleBitOp, popcountBitOp] ![some 1, none]).interp 16
    (.inr 0) ![2, 3] = none := by
  decide

example : (extendBitOps .standard ![sampleBitOp, popcountBitOp] ![some 1, none]).interp 16
    (.inr 1) ![4, 13] = some 3 := by
  decide

example : popcountBitOp 0 ⟨0, by decide⟩ = 0 := by decide
example : popcountBitOp 4 ⟨13, by decide⟩ = 3 := by decide
example : countZerosBitOp 0 ⟨0, by decide⟩ = 0 := by decide
example : countZerosBitOp 4 ⟨13, by decide⟩ = 1 := by decide
example : countZerosBitOp 2 ⟨1, by decide⟩ = 1 := by decide
example : countZerosBitOp 4 ⟨1, by decide⟩ = 3 := by decide

end CslibFrontierTests.WordRAMFourRussiansDefs
