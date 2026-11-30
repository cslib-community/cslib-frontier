/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Probability.SDPI.VectorChannel

/-!
# Ordinary-Import Boundary Tests for Vector Channel SDPI

Exercises `conditionalEntropy_erasureVecChannel_le_noisyVecChannel` at the channel boundaries
`ρ = 0` (full noise / full erasure) and `ρ = 1` (noiseless / zero erasure), as well as the
Boolean Fano bound `conditionalEntropy_le_binEntropy_error`.
-/

namespace CslibFrontierTests.Probability.SDPI

open Cslib.Probability

/-- Boundary check at `ρ = 0` (full noise / full erasure): `H(g(X) | E_0(X)) ≤ H(g(X) | N_0(X))`
for a 1-bit input and parity function. -/
theorem sdpi_boundary_rho_zero (μ : PMF (Fin 1 → Bool)) :
    let ρ : Fin 1 → ℝ := fun _ => 0
    let hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
    let g : (Fin 1 → Bool) → Bool := fun x => x 0
    let jointZ := μ.bind fun x =>
      (erasureVecChannel 1 (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (noisyVecChannel 1 ρ hρ x).map (·, g x)
    PMF.conditionalEntropy jointZ ≤ PMF.conditionalEntropy jointY :=
  conditionalEntropy_erasureVecChannel_le_noisyVecChannel 1 (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun x => x 0) μ

/-- Boundary check at `ρ = 1` (noiseless / zero erasure): `H(g(X) | E_1(X)) ≤ H(g(X) | N_1(X))`
for a 1-bit input and parity function. -/
theorem sdpi_boundary_rho_one (μ : PMF (Fin 1 → Bool)) :
    let ρ : Fin 1 → ℝ := fun _ => 1
    let hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    let g : (Fin 1 → Bool) → Bool := fun x => x 0
    let jointZ := μ.bind fun x =>
      (erasureVecChannel 1 (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (noisyVecChannel 1 ρ hρ x).map (·, g x)
    PMF.conditionalEntropy jointZ ≤ PMF.conditionalEntropy jointY :=
  conditionalEntropy_erasureVecChannel_le_noisyVecChannel 1 (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun x => x 0) μ

/-- Ordinary-import check of `conditionalEntropy_le_binEntropy_error` without the unused error
bound hypothesis. -/
theorem fano_bool_check (ν : PMF (Bool × Bool)) :
    let p_err := ∑ p : Bool × Bool, (ν p).toReal * if p.1 = p.2 then 0 else 1
    PMF.conditionalEntropy ν ≤ Real.binEntropy p_err / Real.log 2 :=
  conditionalEntropy_le_binEntropy_error ν id

end CslibFrontierTests.Probability.SDPI
