/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot

/-!
# Tests for `KtTournament.SurplusNot`

Witness and boundary checks for `eval1D`, `phi1DStar`, `tStar` and `mMax` (including `t₀ = 0` and
`k = 0, 1` boundaries), `Δ = 1` zero-edge-savings rigidity, the unconditional `(6, 5)` ceiling and
4-level strict separation `14 < 16 < 17 < 38`, and the maximum in-degree trade-off bound.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.SurplusNot

open Cslib.Circuits.Boolean.KtTournament

/-- Boundary values of `tStar`, `tStar_choose_two` at `k = 3`, and `mMax`. -/
example :
    tStar 0 = 0 ∧ tStar 1 = 1 ∧ tStar 2 = 3 ∧ tStar 3 = 4 ∧ tStar 4 = 8 ∧
      mMax 0 = 0 ∧ mMax 1 = 1 ∧ mMax 3 = 2 ∧ mMax 4 = 3 := by
  have ht2 : tStar 2 = 3 := tStar_choose_sub (k := 3) (r := 1) le_rfl le_rfl
  have ht3 : tStar 3 = 4 := tStar_choose_two 3
  have ht4 : tStar 4 = 8 := tStar_choose_sub (k := 4) (r := 2) (by decide) le_rfl
  refine ⟨tStar_zero, tStar_one, ht2, ht3, ht4, ?_, ?_, ?_, ?_⟩
  · exact mMax_eq_of_bounds (by rw [tStar_zero]) (by rw [zero_add, tStar_one]; decide)
  · exact mMax_eq_of_bounds (by rw [tStar_one]) (by rw [ht2]; decide)
  · exact mMax_eq_of_bounds (by rw [ht2]) (by rw [ht3]; decide)
  · exact mMax_eq_of_bounds (by rw [ht3]) (by rw [ht4]; decide)

/-- Boundary check: `exists_seq_eval1D_eq_pow` holds at `t₀ = 0` and at `(t₀ = 4, M = 2)`. -/
example :
    (∃ ds : List ℕ, ds.length = 0 ∧ ds.sum = 0 ∧ eval1D 1 ds = 1) ∧
    (∃ ds : List ℕ, ds.length = 4 + tStar 2 ∧ ds.sum = Nat.choose 4 2 - 2 ∧
      eval1D 1 ds = 16) :=
  ⟨exists_seq_eval1D_eq_pow (t₀ := 0) (M := 0) le_rfl,
    exists_seq_eval1D_eq_pow (t₀ := 4) (M := 2) (by decide)⟩

/-- Exact 4-level separation `14 < 16 < 17 < 38` at `(t, E) = (6, 5)` plus witness metadata. -/
example :
    witnessSixFive.notCount = 6 ∧
    witnessSixFive.directNotDAG.edgeCount = 5 ∧
    grayCodeDAG.edgeCount = 5 ∧
    (1 + witnessSixFive.trChain (canonicalChain 13).toMonoChain = 14) ∧
    grayCodeDAG.phiCap = 16 ∧
    phi1DStar 6 5 = 17 ∧
    phiDegStar 6 5 = 38 := by
  obtain ⟨h14, h16, h17, h38, _⟩ := four_level_separation_six_five
  exact ⟨witnessSixFive_notCount, witnessSixFive_edgeCount, grayCodeDAG_edgeCount,
    h14, h16, h17, h38⟩

/-- Joint-monotonicity violation witness on `grayCodeSeq`. -/
example :
    (∀ j : Fin 3, grayCodeSeq ⟨2, by decide⟩ j ≤ grayCodeSeq ⟨3, by decide⟩ j) ∧
    (∀ j : Fin 3, grayCodeSeq ⟨4, by decide⟩ j ≤ grayCodeSeq ⟨5, by decide⟩ j) :=
  grayCodeSeq_monotone_violation

/-- `Δ = 1` rigidity at `t₀ = 3`: every `4`-vertex DAG with `< 3` edges has `phiCap < 8`. -/
example (G : TopoDAG 4) (hE : G.edgeCount < 3) : G.phiCap < 8 :=
  phiCap_lt_pow_of_delta_one (t₀ := 3) le_rfl G hE

/-- Unconditional `(6, 5)` ceiling instantiated on `witnessSixFive` (attaining `14 ≤ 14`). -/
example : 1 + witnessSixFive.trChain (canonicalChain 13).toMonoChain ≤ 14 :=
  one_add_trChain_le_fourteen_of_six_five witnessSixFive witnessSixFive_notCount
    (le_of_eq witnessSixFive_edgeCount) _

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.SurplusNot
