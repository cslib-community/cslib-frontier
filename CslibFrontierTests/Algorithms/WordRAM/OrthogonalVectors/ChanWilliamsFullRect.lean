/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: local-only (tests)
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRectEncode
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRect
/-! # Finite witness and axiom tests for `ChanWilliamsFullRect` (Slice 2/3) -/
set_option linter.privateModule false
namespace CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRect
open Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.Algorithms.MatrixMultiplication.Schonhage
example : QueryDigits.pack 1 0 1 2 = 5 ∧ QueryDigits.pack 1 1 1 2 = 9 := by decide
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.packProg_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packProg_spec
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.fullRectProg_realizes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fullRectProg_realizes
/-- info: 'Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams.fullRectProg_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fullRectProg_spec
end CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRect
