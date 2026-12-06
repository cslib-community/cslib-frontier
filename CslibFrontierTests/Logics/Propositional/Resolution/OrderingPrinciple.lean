/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Logics.Propositional.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth

/-!
# Tests for the ordering principle (`GT_n`, `EGT_n`) resolution bounds

Concrete instantiations of Stålmarck's `O(n³)` DAG refutations, Bonet–Galesi's `Ω(n)` width and
clause-space lower bounds, and the exponential `O(n³)` DAG vs. `2 ^ Ω(n)` tree-like resolution
separation.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.OrderingPrinciple

open Cslib.Logic.PL CNF

/-! ### Concrete small-`n` witnesses -/

/-- `GT_0` and `EGT_0` are satisfiable; `GT_1`, `EGT_1`, `GT_3`, and `EGT_3` are unsatisfiable. -/
example : (ordering 0).Satisfiable ∧ (orderingExt 0).Satisfiable ∧
    ¬ (ordering 1).Satisfiable ∧ ¬ (orderingExt 1).Satisfiable ∧
    ¬ (ordering 3).Satisfiable ∧ ¬ (orderingExt 3).Satisfiable :=
  ⟨satisfiable_ordering_iff.2 rfl, satisfiable_orderingExt_iff.2 rfl,
    not_satisfiable_ordering (by decide), not_satisfiable_orderingExt (by decide),
    not_satisfiable_ordering (by decide), not_satisfiable_orderingExt (by decide)⟩

/-- Stålmarck's `O(n³)` DAG refutation of `GT_1` (`≤ 1` line), `GT_4` (`≤ 64` lines), and `EGT_4`
(`≤ 104` lines). -/
example : (ordering 1).RefutableInSize 1 ∧ (ordering 4).RefutableInSize 64 ∧
    (orderingExt 4).RefutableInSize 104 :=
  ⟨refutableInSize_ordering (n := 1) (by decide),
    refutableInSize_ordering (n := 4) (by decide),
    refutableInSize_orderingExt_exact (n := 4) (by decide)⟩

/-- Concrete Bonet–Galesi size–width witness at `n = 10`: `3`-CNF, `≤ 200` vars, DAG size `≤ 5000`,
width `≥ 5`. -/
example :
    (∀ c ∈ orderingExt 10, c.width ≤ 3) ∧
      (orderingExt 10).vars.toFinset.card ≤ 200 ∧
      (orderingExt 10).RefutableInSize 5000 ∧
      ∀ w, (orderingExt 10).RefutableInWidth w → 5 ≤ w :=
  bonet_galesi_size_width_optimality (n := 10) (by decide)

/-- Concrete DAG-vs-tree-like separation at `n = 20`: DAG size `≤ 40000`, clause space `≥ 10`,
and every tree-like refutation has at least `511` nodes (`512 ≤ d.size + 1`). -/
example :
    (∀ c ∈ orderingExt 20, c.width ≤ 3) ∧
      (orderingExt 20).RefutableInSize 40000 ∧
      (∀ s, (orderingExt 20).RefutableInSpace s → 10 ≤ s) ∧
      (∀ d : (orderingExt 20).Derivation [], 512 ≤ d.size + 1) ∧
      512 ≤ minTreeSize (orderingExt 20) + 1 :=
  dag_vs_treelike_resolution_separation (n := 20) (by decide)

end CslibFrontierTests.Logics.Propositional.Resolution.OrderingPrinciple
