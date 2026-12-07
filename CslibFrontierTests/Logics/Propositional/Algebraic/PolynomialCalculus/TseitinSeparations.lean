/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

set_option linter.privateModule false

/-!
# Client tests for Tseitin polynomial calculus separations

Concrete non-vacuity and separation witnesses over `ZMod 2`, `ZMod 3`, and `ℚ`:

* Small odd-charged `K₂` Tseitin formula witnessing
  `CNF.pc_refutableInSize_tseitinFormula_of_charP_two` over `ZMod 2` (size at most `80`).
* Quantitative exponential `PC`, `PCR`, and `NS` characteristic separations instantiated at
  `n = 8784000` over `ZMod 2` vs. `ℚ` and `ZMod 3`.
* Concrete cubic-bound instantiations (`m ^ 3`) of the non-simulation theorems for `PC`, `PCR`, and
  `NS` between `ZMod 2` and `ℚ` / `ZMod 3`.
* Simultaneous `O(n²)` `PCR` size and `7 ≤ s` distinct-monomial space over `ZMod 2` (and `ℚ`) at
  `n = 4392000`.
-/

namespace CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic

/-- Concrete odd-charged `K₂` multigraph (2 vertices, 1 edge) witnessing a small `PC` refutation
without Boolean axioms over `ZMod 2`. -/
example :
    PC.RefutableInSize
      ((CNF.tseitinFormula (fun _ : Fin 1 => s((0 : Fin 2), (1 : Fin 2)))
        (fun v : Fin 2 => decide (v = 0))).toBoolPolys (ZMod 2)) 80 := by
  have hdeg : ∀ v : Fin 2,
      (Multigraph.incidence (fun _ : Fin 1 => s((0 : Fin 2), (1 : Fin 2))) v).card ≤ 1 := by
    intro v
    fin_cases v <;> decide
  have hodd : parityOn Finset.univ (fun v : Fin 2 => decide (v = 0)) = true := by decide
  simpa using CNF.pc_refutableInSize_tseitinFormula_of_charP_two (R := ZMod 2) hdeg hodd

/-- Concrete quantitative `PC(ZMod 2)` vs. `PC(ℚ)` exponential separation at `n = 8784000`. -/
example : ∃ m ≤ 120 * 8784000, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2))
      ((2 ^ 240 * 8784000) ^ 2 + 121 * (2 ^ 240 * 8784000)) ∧
    ∀ s, PC.RefutableInSize (φ.toBoolPolys ℚ ++ boolAxioms (Fin m) ℚ) s →
      Real.exp ((8784000 : ℝ) / (480 * 72000 ^ 2)) ≤ s := by
  obtain ⟨m, hm, φ, -, -, hunsat, h2, hne2⟩ :=
    CNF.exists_tseitin_pc_charTwo_vs_ne_two_exp_separation.{0, 0} 8784000 le_rfl
  exact ⟨m, hm, φ, hunsat, h2 (ZMod 2), hne2 ℚ two_ne_zero⟩

/-- Concrete quantitative `PCR(ZMod 2)` vs. `PCR(ZMod 3)` exponential separation at
`n = 8784000`. -/
example : ∃ m ≤ 120 * 8784000, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toPCRPolys (ZMod 2))
      ((361 * 2 ^ 240 * 8784000) ^ 2 + 121 * (361 * 2 ^ 240 * 8784000)) ∧
    ∀ s, PC.RefutableInSize (φ.toPCRPolys (ZMod 3)) s →
      Real.exp ((8784000 : ℝ) / (960 * 72000 ^ 2)) ≤ s := by
  obtain ⟨m, hm, φ, -, -, hunsat, h2, hne2⟩ :=
    CNF.exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation.{0, 0} 8784000 le_rfl
  exact ⟨m, hm, φ, hunsat, h2 (ZMod 2), hne2 (ZMod 3) (by decide)⟩

/-- Concrete quantitative `NS(ZMod 2)` vs. `NS(ℚ)` exponential separation at `n = 8784000`. -/
example : ∃ m ≤ 120 * 8784000, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    NS.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2))
      (2 ^ 240 * 8784000) ∧
    ∀ s, NS.RefutableInSize (φ.toBoolPolys ℚ ++ boolAxioms (Fin m) ℚ) s →
      Real.exp ((8784000 : ℝ) / (480 * 72000 ^ 2)) ≤ 121 * (s : ℝ) ^ 2 + s := by
  obtain ⟨m, hm, φ, -, -, hunsat, h2, hne2⟩ :=
    CNF.exists_tseitin_ns_charTwo_vs_ne_two_exp_separation.{0, 0} 8784000 le_rfl
  exact ⟨m, hm, φ, hunsat, h2 (ZMod 2), hne2 ℚ two_ne_zero⟩

/-- No cubic function simulates `PC(ZMod 2)` in `PC(ZMod 3)`. -/
example :
    ¬ ∀ (m s : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.length ≤ 120) →
      PC.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2)) s →
        PC.RefutableInSize (φ.toBoolPolys (ZMod 3) ++ boolAxioms (Fin m) (ZMod 3)) (s ^ 3) :=
  fun h => CNF.not_exists_polynomiallyBounded_pc_ne_two_of_charTwo (ZMod 2) (ZMod 3) (by decide)
    ⟨fun s => s ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- No cubic function simulates `PCR(ZMod 2)` in `PCR(ℚ)`. -/
example :
    ¬ ∀ (m s : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.width ≤ 120) →
      PC.RefutableInSize (φ.toPCRPolys (ZMod 2)) s →
        PC.RefutableInSize (φ.toPCRPolys ℚ) (s ^ 3) :=
  fun h => CNF.not_exists_polynomiallyBounded_pcr_ne_two_of_charTwo (ZMod 2) ℚ two_ne_zero
    ⟨fun s => s ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- No cubic function simulates `NS(ZMod 2)` in `NS(ZMod 3)`. -/
example :
    ¬ ∀ (m s : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.length ≤ 120) →
      NS.RefutableInSize (φ.toBoolPolys (ZMod 2) ++ boolAxioms (Fin m) (ZMod 2)) s →
        NS.RefutableInSize (φ.toBoolPolys (ZMod 3) ++ boolAxioms (Fin m) (ZMod 3)) (s ^ 3) :=
  fun h => CNF.not_exists_polynomiallyBounded_ns_ne_two_of_charTwo (ZMod 2) (ZMod 3) (by decide)
    ⟨fun s => s ^ 3, ⟨3, Filter.Eventually.of_forall fun _ => le_rfl⟩, h⟩

/-- Simultaneous small `PCR(ZMod 2)` size and large (`≥ 7`) `PCR` monomial space over both `ZMod 2`
and `ℚ` at `n = 4392000`. -/
example : ∃ (m : ℕ) (φ : CNF (Fin m)), (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
    PC.RefutableInSize (φ.toPCRPolys (ZMod 2))
      ((361 * 2 ^ 240 * 4392000) ^ 2 + 121 * (361 * 2 ^ 240 * 4392000)) ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys (ZMod 2)) s → 7 ≤ s) ∧
    (∀ s, PC.RefutableInSpace (φ.toPCRPolys ℚ) s → 7 ≤ s) := by
  obtain ⟨m, -, φ, -, hcw, hunsat, hsz, hsp⟩ :=
    CNF.exists_tseitin_pcr_charTwo_small_size_large_space.{0, 0} 4392000 le_rfl
  refine ⟨m, φ, hcw, hunsat, hsz (ZMod 2), fun s hs => ?_, fun s hs => ?_⟩
  · have := hsp (ZMod 2) s hs
    nlinarith
  · have := hsp ℚ s hs
    nlinarith

end CslibFrontierTests.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinSeparations
