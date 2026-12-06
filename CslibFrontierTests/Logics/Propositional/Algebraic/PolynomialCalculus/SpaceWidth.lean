/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Client tests for polynomial calculus space–width lower bounds

Exercises the public surface of
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth` from a strict `module`
client using ordinary `import` (zero `import all`, zero `native_decide`):

* Concrete PCR refutation of `x₀ ∧ ¬x₀` in space `11` over `ZMod 2` yielding both resolution width
  and PCR degree upper bounds via `PC.RefutableInSpace.refutableInWidth` and
  `PC.RefutableInSpace.pcr_refutableInDegree`.
* Quantitative extended pigeonhole lower bounds (`EPHP^{101}_{100}` requires distinct-monomial PCR
  space at least `9`) over `ZMod 2`, `ZMod 3`, `ℚ`, and `ℤ`.
* Concrete Tseitin expander instantiation at `n = 4392000`, showing an unsatisfiable `120`-CNF
  requiring distinct-monomial PCR space at least `7` over both `ZMod 2` and `ℚ`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth

open Cslib.Logic.PL

private def unitContradiction : CNF (Fin 1) := [[(0, true)], [(0, false)]]

private theorem unitContradiction_refutableInSpace : unitContradiction.RefutableInSpace 3 := by
  refine ⟨[.download [(0, true)], .download [(0, false)], .infer [(0, true)] [(0, false)] 0],
    {[], [(0, false)], [(0, true)]}, ?_, Finset.mem_insert_self _ _⟩
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.download (by simp [unitContradiction]), by decide⟩ ?_
  refine .stepL ⟨CNF.ConfigStep.infer 0 (by simp) (by simp) (by simp) (by simp), ?_⟩ .refl
  decide

/-- Concrete space-`11` PCR refutation of `x₀ ∧ ¬x₀` yields resolution width `142` and PCR degree
`143` over `ZMod 2`. -/
example :
    unitContradiction.RefutableInWidth 142 ∧
    PC.RefutableInDegree (unitContradiction.toPCRPolys (ZMod 2)) 143 := by
  have hk : ∀ c ∈ unitContradiction, c.width ≤ 1 := by
    intro c hc
    simp only [unitContradiction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  have hsp : PC.RefutableInSpace (unitContradiction.toPCRPolys (ZMod 2)) 11 :=
    unitContradiction_refutableInSpace.pcr_refutableInSpace
  exact ⟨hsp.refutableInWidth hk, hsp.pcr_refutableInDegree hk⟩

/-- Quantitative extended pigeonhole lower bound: `EPHP^{101}_{100}` requires distinct-monomial PCR
space at least `9` over `ZMod 2`, `ZMod 3`, `ℚ`, and `ℤ`. -/
example {s : ℕ} (h : PC.RefutableInSpace ((CNF.pigeonholeExt 101 100).toPCRPolys (ZMod 2)) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h
  nlinarith

example {s : ℕ} (h : PC.RefutableInSpace ((CNF.pigeonholeExt 101 100).toPCRPolys (ZMod 3)) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h
  nlinarith

example {s : ℕ} (h : PC.RefutableInSpace ((CNF.pigeonholeExt 101 100).toPCRPolys ℚ) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h
  nlinarith

example {s : ℕ} (h : PC.RefutableInTotalSpace ((CNF.pigeonholeExt 101 100).toPCRPolys ℤ) s) :
    9 ≤ s := by
  have hsq := CNF.le_sq_of_pcr_refutableInSpace_pigeonholeExt h.refutableInSpace
  nlinarith

/-- Concrete instantiation of the Tseitin expander family at `n = 4392000`: produces an
unsatisfiable `120`-CNF requiring PCR monomial space at least `7` over both `ZMod 2` and `ℚ`. -/
example : ∃ (m : ℕ) (φ : CNF (Fin m)),
    (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys (ZMod 2)) s → 7 ≤ s) ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys ℚ) s → 7 ≤ s) := by
  obtain ⟨m, -, φ, -, hw, hunsat, hsp⟩ := CNF.exists_forall_pcr_refutableInSpace_le 4392000 le_rfl
  refine ⟨m, φ, hw, hunsat, fun s hs => ?_, fun s hs => ?_⟩
  · have hle := hsp (ZMod 2) s hs
    nlinarith
  · have hle := hsp ℚ s hs
    nlinarith

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth
