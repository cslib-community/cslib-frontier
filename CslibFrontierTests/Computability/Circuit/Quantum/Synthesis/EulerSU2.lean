/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Quantum.Synthesis.EulerSU2
import CslibFrontier.Computability.Circuit.Quantum.Approximation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `CslibFrontier.Computability.Circuit.Quantum.Synthesis.EulerSU2`

Strict-`module` client tests exercising single-qubit axis-angle rotations (`rotX`, `rotY`, `rotZ`),
determinants, group laws (`rotAxis_add`), Clifford conjugations (`hadamard_conj_rotZ`,
`phaseS_conj_rotX`), non-trivial operator norms (`norm_rotAxis_sub_one`), global-phase invariance
(`Circuit.measureProb_run_smul_unit` via `phaseT_eq_globalPhase_rotZ`), and exact `SU(2)`
commutator factorization (`su2_commutator_factor`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.Synthesis.EulerSU2

open Cslib.Quantum
open Cslib.Quantum.Synthesis
open Matrix
open scoped Matrix.Norms.L2Operator

example : rotX 0 = 1 := by
  rw [rotX_eq_rotAxis, rotAxis_zero]

example (θ : ℝ) : det (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
  rw [rotZ_eq_rotAxis]
  exact det_rotAxis ![0, 0, 1] (by norm_num) θ

example : rotX (Real.pi / 2) * rotX (Real.pi / 2) = rotX Real.pi := by
  rw [rotX_eq_rotAxis, rotX_eq_rotAxis, rotX_eq_rotAxis, ← rotAxis_add]
  ring_nf

example : ‖(rotZ (2 * Real.pi) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ = 2 := by
  rw [rotZ_eq_rotAxis, norm_rotAxis_sub_one]
  have h : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  rw [h, Real.sin_pi_div_two]
  norm_num

example (θ : ℝ) :
    Gate.phaseS * (Gate.hadamard * rotZ θ * Gate.hadamard) * star Gate.phaseS =
      rotY θ := by
  rw [hadamard_conj_rotZ, phaseS_conj_rotX]

example :
    ∃ V W : Gate 1,
      det (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        det (W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 ∧
        rotX (Real.pi / 2) = V * W * star V * star W ∧
        ‖(V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ≤
          Real.sqrt ‖(rotX (Real.pi / 2) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ∧
        ‖(W : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ ≤
          Real.sqrt ‖(rotX (Real.pi / 2) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - 1‖ :=
  su2_commutator_factor (by rw [rotX_eq_rotAxis]; exact det_rotAxis ![1, 0, 0] (by norm_num) _)

example (x : Fin 1 → Bool) (S : Finset (Fin 1 → Bool)) :
    measureProb
        (Circuit.run ([⟨1, Gate.phaseT, Function.Embedding.refl _⟩] : Circuit 1) x) S =
      measureProb
        (Circuit.run ([⟨1, rotZ (Real.pi / 4), Function.Embedding.refl _⟩] : Circuit 1) x) S := by
  refine Circuit.measureProb_run_smul_unit
    (z := Complex.exp (Complex.I * (Real.pi / 8))) ?_ ?_ x S
  · rw [show Complex.I * ((Real.pi : ℂ) / 8) = ((Real.pi / 8 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · ext y x'
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix, place_apply,
      Function.Embedding.refl_apply, Matrix.smul_apply, smul_eq_mul, phaseT_eq_globalPhase_rotZ]
    have hcomp : ∀ z : Fin 1 → Bool, z ∘ ⇑(Function.Embedding.refl (Fin 1)) = z := fun _ => rfl
    simp [hcomp]

end CslibFrontierTests.Computability.Circuit.Quantum.Synthesis.EulerSU2
