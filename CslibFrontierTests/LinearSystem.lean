/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.LinearSystem
import CslibFrontier.Computability.PCP.TwoProverGame.LinearSystemConverse

/-! # Linear constraint system games: concrete non-vacuity instances

Provides concrete instances of `LinearSystem` (`evenPair`), `AlgState ℂ` (`complexState`),
`OperatorSolution` (`ofAssignment`, both scalar and `1 × 1` `maxEntangledStrategy`), and the
round-trip `StateSolution` from a satisfying assignment.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearSystem

open Cslib Cslib.Quantum Cslib.PCP
open scoped ComplexOrder MatrixOrder

private noncomputable def complexState : AlgState ℂ where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ h := h
  map_one' := rfl

private def evenPair : LinearSystem (Fin 2) Unit where
  support _ := Finset.univ
  parity _ := false

private theorem evenPair_satisfies : ∀ e, evenPair.Satisfies e (fun _ => false) := by
  intro e; cases e; decide

/-- Concrete `1 × 1` matrix `OperatorSolution` instance winning via `maxEntangledStrategy`. -/
example (μ : PMF (Unit × Fin 2)) :
    (evenPair.game μ).commutingWinProb
      (((LinearSystem.OperatorSolution.ofAssignment (fun _ => false) evenPair_satisfies).map
        (StarAlgHom.ofId ℂ (Matrix (Fin 1) (Fin 1) ℂ))).maxEntangledStrategy) = 1 :=
  LinearSystem.OperatorSolution.commutingWinProb_maxEntangledStrategy _ μ

/-- Round trip from a satisfying assignment of `evenPair` to a `StateSolution` in `ℂ`. -/
noncomputable example (μ : PMF (Unit × Fin 2)) (hμ : ∀ q, μ q ≠ 0) :
    evenPair.StateSolution complexState :=
  let X := LinearSystem.OperatorSolution.ofAssignment (fun _ => false) evenPair_satisfies
  CommutingStrategy.stateSolution (μ := μ) evenPair
    (X.strategy X.op X.isSelfAdjoint X.mul_self complexState fun _ _ => Commute.all _ _)
    (fun _ => ⟨0, hμ _⟩) (fun _ _ _ => hμ _)
    X.isProjective_eqMeasurement
    (fun v => Measurement.isProjective_ofInvolution (X.isSelfAdjoint v) (X.mul_self v))
    (X.commutingWinProb_strategy_of_agreement _ _ _ _ _ (fun _ => AlgState.approx_self _ _) _)

end CslibFrontierTests.LinearSystem
