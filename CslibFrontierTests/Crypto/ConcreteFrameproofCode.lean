/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.FrameproofCode.Concrete

/-!
# Concrete instantiation checks for frameproof codes

Non-vacuous finite-parameter instantiations of concrete transfers and coalition-merging refutations
in `CslibFrontier/Crypto/Primitives/FrameproofCode/Concrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcreteFrameproofCode

open Cslib.Crypto
open Cslib.Crypto.Primitives.FrameproofCode
open scoped NNReal

theorem frameproof_twoWayMerge_concrete_one :
    Game.SuccWithin (framingGame (fun _ => 1) (fun _ => twoWayMergeCode))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_twoWayMergeCode_one

theorem frameproof_twoWayMerge_refutes_two :
    ¬ Game.SuccWithin (framingGame (fun _ => 2) (fun _ => twoWayMergeCode))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_framingGame_twoWayMerge (n := 1) (r := ()) (le_refl 2) trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteFrameproofCode
