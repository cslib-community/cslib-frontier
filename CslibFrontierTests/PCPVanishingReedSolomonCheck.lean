/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

import CslibFrontier.Computability.PCP.VanishingReedSolomonCheck
import Mathlib.Algebra.Field.Rat

namespace CslibFrontierTests.PCPVanishingReedSolomonCheck

open Cslib.PCP

-- The two subchecks fail on the same seed, so there is just one rejecting seed.
example :
    {seed : Bool | vanishingReedSolomonCheck (fun _ : Bool => (0 : ℚ)) ∅ id
      (fun _ (_ : Unit) seed => !seed) (fun i => if i then 1 else 0) (fun _ => 0) () seed =
        false} = {true} := by
  ext seed
  cases seed <;> simp [vanishingReedSolomonCheck, Lagrange.nodal_empty]

end CslibFrontierTests.PCPVanishingReedSolomonCheck
