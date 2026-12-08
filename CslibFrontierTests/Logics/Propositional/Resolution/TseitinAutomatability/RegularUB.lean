/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for treewidth-parameterized regular Resolution upper bounds on Tseitin formulas

Concrete multigraph witnesses exercising
`Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_treewidth` and
`Cslib.Logic.PL.Tseitin.refutableInWidth_of_treewidth`, including a non-simple multigraph
with parallel edges and a self-loop.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB

open Finset Cslib Cslib.Logic.PL Cslib.Multigraph

/-- On the single-edge graph `K₂`, the odd-charge Tseitin formula admits the treewidth-parameterized
regular Resolution size and width upper bounds. -/
example :
    let ends : Unit → Sym2 (Fin 2) := fun _ => s(0, 1)
    let χ : Fin 2 → Bool := ![true, false]
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card (Fin 2) * 2 ^ (((toSimpleGraph ends).treewidth + 1) * 1)) ∧
    (CNF.tseitinFormula ends χ).RefutableInWidth (((toSimpleGraph ends).treewidth + 1) * 1) := by
  intro ends χ
  have hodd : parityOn Finset.univ χ = true := by decide
  have hdeg : ∀ v : Fin 2, (incidence ends v).card ≤ 1 := fun v => by fin_cases v <;> decide
  exact ⟨Tseitin.regularRefutableInSize_of_treewidth hodd hdeg,
    Tseitin.refutableInWidth_of_treewidth hodd hdeg⟩

/-- Non-simple multigraph boundary witness: on `Fin 3` with parallel edges `s(0, 1)`, a bridge
`s(1, 2)`, and a self-loop `s(0, 0)`, `incidence` counts parallel edges (`deg ≤ 3`) and excludes
the self-loop, while `toSimpleGraph` collapses parallel edges to a path. -/
example :
    let ends : Fin 4 → Sym2 (Fin 3) := ![s(0, 1), s(0, 1), s(1, 2), s(0, 0)]
    let χ : Fin 3 → Bool := ![true, false, false]
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card (Fin 3) * 2 ^ (((toSimpleGraph ends).treewidth + 1) * 3)) ∧
    (CNF.tseitinFormula ends χ).RefutableInWidth (((toSimpleGraph ends).treewidth + 1) * 3) := by
  intro ends χ
  have hodd : parityOn Finset.univ χ = true := by decide
  have hdeg : ∀ v : Fin 3, (incidence ends v).card ≤ 3 := fun v => by fin_cases v <;> decide
  exact ⟨Tseitin.regularRefutableInSize_of_treewidth hodd hdeg,
    Tseitin.refutableInWidth_of_treewidth hodd hdeg⟩

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB
