/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.AffineSolutionSampling
public import CslibFrontier.Probability.Uniform.Fiber
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.Choose

/-!
# Distribution of shifted affine solutions

The deterministic `AffineSolutionSolver.sampleSolution` operation becomes an exact uniform
sampler when its explicit shift is uniform. For a surjective system, the returned solution
is uniform in the target affine fiber and independent of the shifted target supplied to
the deterministic solver. This holds even when the solver chooses its canonical solutions
nonlinearly. For a nonsurjective system, every shift still produces failure.

These are information-theoretic laws for the existing abstract solver contract. They do not
replace a concrete elimination algorithm, specify how randomness is generated, or assert a
security theorem for a signature scheme.

## Main results

* `Cslib.LinearAlgebra.AffineSolutionSolver.uniformOfFintype_map_target_sampleSolution`:
  exact product law of the shifted target and the sampled solution.
* `Cslib.LinearAlgebra.AffineSolutionSolver.uniformOfFintype_map_sampleSolution_eq`:
  all solvers for the same linear map have the same sampled-output distribution.
-/

public section

namespace Cslib.LinearAlgebra.AffineSolutionSolver

open Cslib.Probability

variable {F U V : Type*} [Field F]
  [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [Fintype U] [Fintype V] {A : U →ₗ[F] V}

open Classical in
/-- For a surjective system, a uniform shift yields a uniform affine solution independently
of the shifted target passed to the solver. The right side uses any particular solution `x₀`
and an independent uniform kernel element. -/
theorem uniformOfFintype_map_target_sampleSolution (solver : AffineSolutionSolver A)
    (hA : Function.Surjective A) (y : V) (x₀ : U) (hx₀ : A x₀ = y) :
    (PMF.uniformOfFintype U).map (fun r => (y - A r, solver.sampleSolution y r)) =
      (PMF.uniformOfFintype V).bind fun z =>
        (PMF.uniformOfFintype A.toAddMonoidHom.ker).map fun k => (z, some (x₀ + k.val)) := by
  have hex (v : V) : ∃ u, solver.solve v = some u := by
    cases h : solver.solve v with
    | none => exact ((solver.solve_eq_none_iff_not_surjective v).mp h hA).elim
    | some u => exact ⟨u, rfl⟩
  choose s hs using hex
  have hsec : Function.RightInverse s A.toAddMonoidHom :=
    fun v => solver.map_eq_of_solve_eq_some (hs v)
  have h := PMF.uniformOfFintype_map_shifted_section A.toAddMonoidHom s hsec y x₀ hx₀
  have hmap := congrArg (fun p : _root_.PMF (V × U) => p.map fun q => (q.1, some q.2)) h
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, LinearMap.toAddMonoidHom_coe,
    sampleSolution, hs, Option.map_some] using hmap

omit [Fintype V] in
/-- Uniformly shifted sampling has the same distribution for every deterministic solver of
the same linear map. The codomain need not be finite. This includes nonsurjective systems,
where both laws are pure failure. -/
theorem uniformOfFintype_map_sampleSolution_eq (solver₁ solver₂ : AffineSolutionSolver A)
    (y : V) :
    (PMF.uniformOfFintype U).map (solver₁.sampleSolution y) =
      (PMF.uniformOfFintype U).map (solver₂.sampleSolution y) := by
  classical
  by_cases hA : Function.Surjective A
  · let : Fintype V := Fintype.ofSurjective A hA
    obtain ⟨x₀, hx₀⟩ := hA y
    have h := (solver₁.uniformOfFintype_map_target_sampleSolution hA y x₀ hx₀).trans
      (solver₂.uniformOfFintype_map_target_sampleSolution hA y x₀ hx₀).symm
    simpa only [PMF.map_comp, Function.comp_def] using congrArg (fun p => p.map Prod.snd) h
  · have h₁ : solver₁.sampleSolution y = fun _ => none :=
      funext fun r => (solver₁.sampleSolution_eq_none_iff y r).mpr hA
    have h₂ : solver₂.sampleSolution y = fun _ => none :=
      funext fun r => (solver₂.sampleSolution_eq_none_iff y r).mpr hA
    rw [h₁, h₂]

end Cslib.LinearAlgebra.AffineSolutionSolver
