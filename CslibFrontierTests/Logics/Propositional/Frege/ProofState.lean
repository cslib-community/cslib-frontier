/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege
import CslibFrontier.Logics.Propositional.Frege.Completeness
import CslibFrontier.Logics.Propositional.Frege.ProofState

/-!
# Client tests for `CslibFrontier.Logics.Propositional.Frege.ProofState`

Exercises `DepthProofState` (`.empty`, `.push`, `.extends_push`, `.Extends.refl`, `.trans`, `.mono`,
and strict budget failure) on concrete propositional Frege instances from a strict `module` client.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.ProofState

open Cslib.Logic.PL
open Cslib.Logic.PL.Frege

/-- `DepthProofState.empty`, `.push`, `.extends_push`, `.Extends.refl`, `.trans`, and `.mono` on a
concrete two-line Frege proof with formula-size bound `d = 5`, together with a failing budget check
showing `Extends` enforces the size bound. -/
example :
    let φ₁ : Formula ℕ := Formula.imp (Formula.var 0) (Formula.imp (Formula.var 1) (Formula.var 0))
    let s₀ : DepthProofState (Frege.IsProof (V := ℕ)) Proposition.size Frege.proofSize [] 5 :=
      DepthProofState.empty Frege.IsProof.nil
    let s₁ := s₀.push φ₁ (s₀.proof.ax (Frege.IsAxiom.k _ _)) (by decide)
    s₀.Extends s₁ 6 ∧ ¬ s₀.Extends s₁ 4 := by
  intro φ₁ s₀ s₁
  have e0 : s₀.Extends s₀ 0 := DepthProofState.Extends.refl s₀
  have e1 : s₀.Extends s₁ φ₁.size :=
    s₀.extends_push φ₁ (s₀.proof.ax (Frege.IsAxiom.k _ _)) (by decide) rfl
  refine ⟨(e0.trans e1).mono (by decide), fun h => ?_⟩
  have hsz : Frege.proofSize s₁.lines ≤ Frege.proofSize s₀.lines + 4 := h.2
  have h1 : Frege.proofSize s₁.lines = 5 := rfl
  have h0 : Frege.proofSize s₀.lines = 0 := rfl
  omega

end CslibFrontierTests.Logics.Propositional.Frege.ProofState
