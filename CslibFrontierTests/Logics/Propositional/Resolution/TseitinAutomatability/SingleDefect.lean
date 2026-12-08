/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for single-defect Tseitin assignments and residual-charge cosets

Concrete multigraph witnesses exercising `Cslib.Logic.PL.Tseitin.singleDefectSet`,
`Cslib.Logic.PL.Tseitin.card_singleDefectSet_eq`, `Cslib.Logic.PL.Tseitin.singleDefectExt`,
`Cslib.Logic.PL.Tseitin.card_singleDefectExt_eq_of_nonempty`,
`Cslib.Logic.PL.Tseitin.card_singleDefectExt_le`, `Cslib.Logic.PL.Tseitin.residualCharge`, and
`Cslib.Logic.PL.Tseitin.singleDefectExt_nonempty_of_residualCharge`, including both nonempty cosets
on a multigraph with parallel edges and a self-loop and an empty coset where the inequality is
strict.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect

open Cslib.Logic.PL.Tseitin Cslib.Multigraph

/-- On `Fin 2` with parallel edges `s(0, 1)`, self-loop `s(0, 0)`, and odd charge `![true, false]`,
`singleDefectSet` at vertex `0` has exact size `#(cycleSpace ends ∅) = 4`, fixing edge `0` to
`false` yields a nonempty coset of size `#(cycleSpace ends {0}) = 2`, while fixing all edges to
`false` gives an empty coset on `v₀ = 1` (strict inequality in `card_singleDefectExt_le`). -/
example :
    let ends : Fin 3 → Sym2 (Fin 2) := ![s(0, 1), s(0, 1), s(0, 0)]
    let χ : Fin 2 → Bool := ![true, false]
    (singleDefectSet ends χ 0).card = (cycleSpace ends ∅).card ∧
    (singleDefectExt ends χ 0 {0} (fun _ => false)).Nonempty ∧
    (singleDefectExt ends χ 0 {0} (fun _ => false)).card = (cycleSpace ends {0}).card ∧
    (singleDefectExt ends χ 1 Finset.univ (fun _ => false)).card <
      (cycleSpace ends Finset.univ).card := by
  intro ends χ
  have hconn : (toSimpleGraph ends).Connected :=
    (connected_toSimpleGraph_iff ends).2 ⟨⟨0⟩, by
      intro S hne hneU; revert S hne hneU; decide⟩
  have hodd : Cslib.parityOn Finset.univ χ = true := by decide
  have hcomp0 : compOf ends {0} 0 = Finset.univ := by
    ext v
    simp only [mem_compOf, Finset.mem_univ, iff_true]
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨by decide, 1, by decide, rfl⟩
  have hne : (singleDefectExt ends χ 0 {0} (fun _ => false)).Nonempty :=
    singleDefectExt_nonempty_of_residualCharge
      (by rw [hcomp0]; decide)
      (fun U hU hneU => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU
        have hv : v ∈ compOf ends {0} 0 := hcomp0 ▸ Finset.mem_univ v
        exact absurd (compOf_eq_of_mem hv) hneU)
  refine ⟨card_singleDefectSet_eq hconn hodd 0, hne, card_singleDefectExt_eq_of_nonempty hne, ?_⟩
  have hle := card_singleDefectExt_le ends χ 1 Finset.univ (fun _ => false)
  have hempty : (singleDefectExt ends χ 1 Finset.univ (fun _ => false)).card = 0 := by decide
  have hpos : 0 < (cycleSpace ends Finset.univ).card := card_cycleSpace_pos ends Finset.univ
  omega

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect
