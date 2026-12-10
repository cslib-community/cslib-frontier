/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Density
import Mathlib.Tactic.NormNum

/-!
# Tests for Rossman (2008) clique density and threshold potential

Concrete edge-set witnesses on `Fin 4` and `Fin 5` exercising `verts`, `cliqueEdges`,
`cliqueAlpha`, `potential`, `Small`, and the potential lower-bound theorems.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Density

open Cslib.BitString.Graph Cslib.Circuits.Boolean.RossmanClique

/-- An edge `(0, 1)` on `5` vertices. -/
@[expose] def e01 : Edge 5 := edge (by decide : (0 : Fin 5) ≠ 1)

/-- An edge `(1, 2)` on `5` vertices. -/
@[expose] def e12 : Edge 5 := edge (by decide : (1 : Fin 5) ≠ 2)

/-- An edge `(0, 1)` on `4` vertices. -/
@[expose] def f01 : Edge 4 := edge (by decide : (0 : Fin 4) ≠ 1)

theorem cliqueAlpha_five : cliqueAlpha 5 = 1 / 2 := by
  simp [cliqueAlpha]
  norm_num

theorem card_cliqueEdges_triangle :
    (cliqueEdges ({0, 1, 2} : Finset (Fin 5))).card = 3 := by
  rw [card_cliqueEdges]
  decide

theorem singleton_five_small :
    Cslib.Circuits.Boolean.RossmanClique.Small 5 ({e01} : Finset (Edge 5)) :=
  small_singleton_of_five_le (by decide) e01

theorem union_five_not_small :
    ¬ Cslib.Circuits.Boolean.RossmanClique.Small 5 ({e01, e12} : Finset (Edge 5)) := by
  have hcard : (verts ({e01, e12} : Finset (Edge 5))).card = 3 := by
    rw [show ({e01, e12} : Finset (Edge 5)) = {e01} ∪ {e12} from rfl, verts_union,
      verts_singleton, verts_singleton]
    decide
  rw [Cslib.Circuits.Boolean.RossmanClique.Small, hcard]
  decide

theorem union_five_potential_ge :
    ((5 : ℝ) + 1) / 4 ≤ potential 5 ({e01} ∪ {e12} : Finset (Edge 5)) :=
  potential_ge_of_small_union (by decide)
    (small_singleton_of_five_le (by decide) e01)
    (small_singleton_of_five_le (by decide) e12)
    union_five_not_small

theorem union_five_potential_sq_ge :
    ((5 : ℝ) ^ 2) / (4 * ((5 : ℝ) - 1)) ≤ potential 5 ({e01} ∪ {e12} : Finset (Edge 5)) :=
  potential_ge_sq_div_of_union (by decide)
    (small_singleton_of_five_le (by decide) e01).le
    (small_singleton_of_five_le (by decide) e12).le
    (not_lt.mp union_five_not_small)

theorem singleton_five_potential_ge_one :
    1 ≤ potential 5 ({e01} : Finset (Edge 5)) :=
  potential_ge_one_of_nonempty_small (by decide) (Finset.singleton_nonempty e01)
    singleton_five_small

theorem singleton_four_not_small_potential_ge :
    ((4 : ℝ) + 1) / 4 ≤ potential 4 ({f01} : Finset (Edge 4)) := by
  have hns : ¬ Cslib.Circuits.Boolean.RossmanClique.Small 4 ({f01} : Finset (Edge 4)) := by
    rw [Cslib.Circuits.Boolean.RossmanClique.Small, card_verts_singleton]
    decide
  exact potential_singleton_ge_of_not_small (by decide) f01 hns

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Density
