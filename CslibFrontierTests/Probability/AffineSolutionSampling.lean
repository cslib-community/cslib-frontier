/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Probability.AffineSolutionSampling
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod

/-!
# Affine sampling distribution clients

The projection from two field coordinates to the first admits the nonlinear section
`y ↦ (y, y²)`. Over `ZMod 3`, the sampled free coordinate is uniform despite this
nonlinearity, and the joint law keeps the shifted target independent of the solution.
A fixed zero shift distinguishes two sections, so the uniform-shift condition matters.
-/

namespace Cslib.LinearAlgebra.AffineSolutionDistributionTests

open Cslib.Probability

variable {K : Type*} [Field K]

private def projection : (K × K) →ₗ[K] K := LinearMap.fst K K K

private def sectionSolver (g : K → K) : AffineSolutionSolver (projection (K := K)) where
  solve y := some (y, g y)
  map_eq_of_solve_eq_some := by
    intro y x h
    cases Option.some.inj h
    rfl
  solve_eq_none_iff_not_surjective _ := by
    simp only [Option.some_ne_none, false_iff, not_not]
    exact fun y => ⟨(y, g y), rfl⟩

-- The section in the distribution client is genuinely nonlinear.
example : (((1 + 1 : ZMod 3), (1 + 1 : ZMod 3) ^ 2) : ZMod 3 × ZMod 3) ≠
    ((1, (1 : ZMod 3) ^ 2) + (1, (1 : ZMod 3) ^ 2)) := by
  decide +kernel

-- The nonlinear solver really produces the ordinary uniform law on the free coordinate.
example (y : ZMod 3) :
    (PMF.uniformOfFintype (ZMod 3 × ZMod 3)).map
        ((sectionSolver (fun v => v ^ 2)).sampleSolution y) =
      (PMF.uniformOfFintype (ZMod 3)).map (fun z => some (y, z)) := by
  calc
    _ = (PMF.uniformOfFintype (ZMod 3 × ZMod 3)).map
        ((sectionSolver (fun _ => 0)).sampleSolution y) :=
      AffineSolutionSolver.uniformOfFintype_map_sampleSolution_eq _ _ y
    _ = _ := by
      rw [← PMF.uniformOfFintype_prod_map_snd (α := ZMod 3) (β := ZMod 3), PMF.map_comp]
      congr 1
      funext r
      rcases r with ⟨r₁, r₂⟩
      simp [AffineSolutionSolver.sampleSolution, sectionSolver, projection]

-- The same conclusion would be false for a deterministic zero shift.
example : (sectionSolver (K := ZMod 3) (fun v => v ^ 2)).sampleSolution 1 0 ≠
    (sectionSolver (K := ZMod 3) (fun _ => 0)).sampleSolution 1 0 := by
  decide +kernel

end Cslib.LinearAlgebra.AffineSolutionDistributionTests
