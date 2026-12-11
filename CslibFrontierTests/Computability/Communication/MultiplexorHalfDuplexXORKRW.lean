/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW
import Mathlib.Data.Fin.VecNotation

/-!
# Tests: Multiplexor Relation, Half-Duplex KW Games, and XOR-KRW Reductions

Concrete positive, negative, and boundary witnesses for
`CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW`.
-/

namespace CslibFrontierTests.Computability.Communication.MultiplexorHalfDuplexXORKRW

open Cslib Cslib.Communication

/-! ### Multiplexor relation -/

example :
    let T : BitString 4 := ![false, false, true, true]
    let T' : BitString 4 := ![true, false, true, true]
    let x : BitString 2 := ![true, false]
    let y : BitString 2 := ![false, false]
    MuxRel 2 (T, x) (T, y) 0 ∧ ¬ MuxRel 2 (T, x) (T, y) 1 ∧ MuxRel 2 (T, x) (T', y) 1 := by
  intro T T' x y
  refine ⟨muxRel_iff.mpr fun _ => differsAt_iff.mpr (by decide), fun h => ?_,
    muxRel_iff.mpr fun h => absurd (congrFun h.1 0) (by decide)⟩
  have hd := muxRel_iff.mp h ⟨rfl, by decide, by decide⟩
  exact absurd (differsAt_iff.mp hd) (by decide)

/-! ### Silent half-duplex channel -/

example :
    hdStep (.send true) (.send false) = (.sent, .sent) ∧
      hdStep .recv .recv = (.sil, .sil) ∧
      hdStep .recv (.send true) = (.got true, .sent) :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Computability.Communication.MultiplexorHalfDuplexXORKRW
