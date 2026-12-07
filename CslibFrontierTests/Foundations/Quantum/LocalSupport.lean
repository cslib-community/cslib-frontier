/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.LocalSupport

/-!
# Tests for `CslibFrontier.Foundations.Quantum.LocalSupport`

Concrete 2-qubit witnesses exercising `liftOp_mul_apply_of_disjoint`,
`isSupportedOn_comm_of_disjoint`, `isSupportedOn_mul_diag_of_disjoint`, and
`isSupportedOn_empty_exists_smul`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.LocalSupport

open Matrix Finset Cslib.Quantum Cslib.Quantum.ErrorCorrection

/-- Lifted single-site operators on disjoint sites `{0}` and `{1}` of a 2-qubit register commute
and factorize on computational-basis diagonal entries. -/
example (A₀ : Matrix (({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2)
      (({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2) ℂ)
    (B₀ : Matrix (({(1 : Fin 2)} : Finset (Fin 2)) → Fin 2)
      (({(1 : Fin 2)} : Finset (Fin 2)) → Fin 2) ℂ)
    (x : QuditConfig 2 2) :
    liftOp ({0} : Finset (Fin 2)) A₀ * liftOp ({1} : Finset (Fin 2)) B₀ =
      liftOp ({1} : Finset (Fin 2)) B₀ * liftOp ({0} : Finset (Fin 2)) A₀ ∧
    (liftOp ({0} : Finset (Fin 2)) A₀ * liftOp ({1} : Finset (Fin 2)) B₀) x x =
      liftOp ({0} : Finset (Fin 2)) A₀ x x * liftOp ({1} : Finset (Fin 2)) B₀ x x := by
  have hdisj : Disjoint ({(0 : Fin 2)} : Finset (Fin 2)) {1} := by decide
  exact ⟨isSupportedOn_comm_of_disjoint hdisj ⟨A₀, rfl⟩ ⟨B₀, rfl⟩,
    isSupportedOn_mul_diag_of_disjoint hdisj ⟨A₀, rfl⟩ ⟨B₀, rfl⟩ x⟩

/-- A concrete operator supported on the empty subset of a 2-qubit register is a scalar multiple
of `1`. -/
example :
    ∃ c : ℂ, liftOp (∅ : Finset (Fin 2)) (fun _ _ => (3 : ℂ)) = c • (1 : QuditOp 2 2) :=
  isSupportedOn_empty_exists_smul ⟨fun _ _ => 3, rfl⟩

end CslibFrontierTests.Foundations.Quantum.LocalSupport
