/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Space
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic

/-!
# Tests for polynomial calculus and PCR monomial space

Exercises non-vacuity, soundness, minimum-space boundary, size-to-space replay, and the ABRW
resolution-space simulation for
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Space` over multiple coefficient
rings (`ZMod 2`, `ℚ`, `ℤ`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.Space

open Cslib.Logic.PL MvPolynomial

/-- Direct space-`1` PC refutation of the singleton system `[1]` over `ℚ`, certifying non-vacuity of
`PC.RefutableInTotalSpace` and `PC.RefutableInSpace`. -/
example : PC.RefutableInTotalSpace ([1] : List (MvPolynomial (Fin 1) ℚ)) 1 := by
  classical
  refine ⟨[.download 1], {1}, .stepL ⟨PC.ConfigStep.download (List.mem_singleton_self _)
    (fun _ => Finset.mem_insert), ?_⟩ .refl, Finset.mem_singleton_self 1⟩
  simp [PC.totalMonomialSpace]

/-- Soundness boundary: the satisfiable system `[X 0]` has no bounded-space PC refutation over `ℚ`
(for any space bound `s`). -/
example (s : ℕ) : ¬ PC.RefutableInSpace ([X 0] : List (MvPolynomial (Fin 1) ℚ)) s := by
  intro h
  obtain ⟨f, hf, hne⟩ := h.exists_eval_ne_zero (fun _ => 0)
  rw [List.mem_singleton] at hf
  subst hf
  simp at hne

/-- Minimum-space boundary: no PC system over a nontrivial ring is refutable in space `0`. -/
example (F : List (MvPolynomial (Fin 1) ℤ)) : ¬ PC.RefutableInSpace F 0 := fun h =>
  Nat.not_succ_le_zero 0 h.one_le

/-- Concrete 1-variable unsatisfiable CNF `x₀ ∧ ¬x₀` has a resolution refutation in clause space
`3`, and hence a PCR refutation in total monomial space `11` over `ZMod 2` and distinct-monomial
space `11` over `ℚ` by the ABRW simulation. -/
private def unitContradiction : CNF (Fin 1) := [[(0, true)], [(0, false)]]

private theorem unitContradiction_refutableInSpace : unitContradiction.RefutableInSpace 3 := by
  refine ⟨[.download [(0, true)], .download [(0, false)], .infer [(0, true)] [(0, false)] 0],
    {[], [(0, false)], [(0, true)]}, ?_, Finset.mem_insert_self _ _⟩
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.infer 0 (by simp) (by simp) (by simp) (by simp), ?_⟩ .refl
  decide

example : PC.RefutableInTotalSpace (unitContradiction.toPCRPolys (ZMod 2)) 11 :=
  unitContradiction_refutableInSpace.pcr_refutableInTotalSpace

example : PC.RefutableInSpace (unitContradiction.toPCRPolys ℚ) 11 :=
  unitContradiction_refutableInSpace.pcr_refutableInSpace

/-- Soundness certifies unsatisfiability directly from the PCR space refutation. -/
example : ¬ unitContradiction.Satisfiable :=
  CNF.not_satisfiable_of_pcr_refutableInSpace
    (unitContradiction_refutableInSpace.pcr_refutableInSpace (R := ZMod 2))

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.Space
