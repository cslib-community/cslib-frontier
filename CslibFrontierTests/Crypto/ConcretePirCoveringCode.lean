/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.PIR.CoveringCode.Concrete

/-!
# Concrete instantiation checks for covering-code PIR

Non-vacuous finite-parameter instantiations of `RadiusOneCover.cubeThree`, `cubeFour`, and
unmasked server-query breaks in `CslibFrontier/Crypto/Protocols/PIR/CoveringCode/Concrete.lean`.
-/

namespace CslibFrontierTests.Crypto.ConcretePirCoveringCode

open Cslib.Crypto
open Cslib.Crypto.Protocols.PIR
open scoped NNReal

theorem pir_cubeThree_private_concrete :
    Game.IndistinguishableWithin
      (fun D n => serverQueryGame (RadiusOneCover.cubeThree.scheme (Fin 2)) true
        (fun _ => 0) (fun _ => 1) D false n)
      (fun D n => serverQueryGame (RadiusOneCover.cubeThree.scheme (Fin 2)) true
        (fun _ => 0) (fun _ => 1) D true n)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_serverQueryGame_cubeThree true (fun _ => 0) (fun _ => 1)

theorem pir_cubeFour_correct_concrete :
    Game.SuccWithin (correctnessFailureGame (RadiusOneCover.cubeFour.scheme (Fin 2)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_correctnessFailureGame_scheme RadiusOneCover.cubeFour

theorem pir_unmasked_refutes :
    ¬ Game.IndistinguishableWithin
        (fun D n => serverQueryGame (unmaskedSingleServerScheme (Fin 2)) () 0 1 D false n)
        (fun D n => serverQueryGame (unmaskedSingleServerScheme (Fin 2)) () 0 1 D true n)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_unmaskedSingleServerScheme (n := 1) (r := ()) (i₀ := (0 : Fin 2))
    (i₁ := 1) (by decide) trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcretePirCoveringCode
