/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CNF.Coding
import Mathlib.Tactic.NormNum

/-!
# Checked boundary witnesses for `CNF.critWidth` and weighted coding

* Positive witness: on `φ = [[(0, true), (1, false)], [(0, true)]]` at `x = (true, true)`, both
  clauses are critical for coordinate `0` (widths `2` and `1`), yielding `critWidth = 1`.
* Non-critical boundary witness: coordinate `1` has no critical clause at `x = (true, true)`,
  yielding `critWidth = ⊤` (not `0`), and `0 < critWidth` unconditionally.
* Filtered weight sum excludes non-critical coordinates (no `1 / 0 = 0` reliance) and yields `1`
  on `φ` and `1 / 2` on `[[(0, true), (1, false)]]`.
* Empty formula boundary: `critWidth [] x 0 = ⊤`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.CNF.Coding

open Finset Cslib Cslib.Logic.PL

private def allTrue : BitString 2 := fun _ => true

private def twoClausePhi : CNF (Fin 2) :=
  [[((0 : Fin 2), true), ((1 : Fin 2), false)], [((0 : Fin 2), true)]]

private def singleBinaryPhi : CNF (Fin 2) :=
  [[((0 : Fin 2), true), ((1 : Fin 2), false)]]

/-- On `twoClausePhi` at `(true, true)`, both clauses are critical for direction `0` (so `critWidth`
takes the minimum width `1`), direction `1` has no critical clause, and the filtered weight sum
equals `1`. -/
example : twoClausePhi.critWidth allTrue 0 = 1 ∧
    (∑ i ∈ univ.filter fun i => ∃ c ∈ twoClausePhi, CNF.Critical allTrue c i,
      1 / ((twoClausePhi.critWidth allTrue i).toNat : ℝ)) = 1 := by
  have h0 : twoClausePhi.critWidth allTrue 0 = 1 := by
    refine le_antisymm ?_ ?_
    · have hmem : [((0 : Fin 2), true)] ∈ twoClausePhi := by decide
      have hcrit : CNF.Critical allTrue [((0 : Fin 2), true)] 0 := by decide
      exact (CNF.critWidth_le_card hmem hcrit).trans_eq (by decide)
    · exact Order.one_le_iff_pos.2 (twoClausePhi.critWidth_pos allTrue 0)
  have hfilt : (univ.filter fun i : Fin 2 =>
      ∃ c ∈ twoClausePhi, CNF.Critical allTrue c i) = {0} := by
    decide
  refine ⟨h0, ?_⟩
  rw [hfilt, sum_singleton, h0]
  norm_num

/-- Direction `1` has no critical clause in `twoClausePhi` at `(true, true)`, so
`critWidth = ⊤` (never `0`) and `0 < critWidth`. -/
example : twoClausePhi.critWidth allTrue 1 = ⊤ ∧
    twoClausePhi.critWidth allTrue 1 ≠ 0 ∧
    0 < twoClausePhi.critWidth allTrue 1 := by
  have hnc : ¬ ∃ c ∈ twoClausePhi, CNF.Critical allTrue c 1 := by decide
  have htop : twoClausePhi.critWidth allTrue 1 = ⊤ := CNF.critWidth_eq_top_iff.2 hnc
  refine ⟨htop, ?_, twoClausePhi.critWidth_pos allTrue 1⟩
  rw [htop]
  exact WithTop.top_ne_zero

/-- On `singleBinaryPhi` at `(true, true)`, direction `0` has `critWidth = 2`, direction `1` has
`critWidth = ⊤`, and the filtered weight sum equals `1 / 2` without dividing by zero. -/
example : singleBinaryPhi.critWidth allTrue 0 = 2 ∧
    singleBinaryPhi.critWidth allTrue 1 = ⊤ ∧
    (∑ i ∈ univ.filter fun i => ∃ c ∈ singleBinaryPhi, CNF.Critical allTrue c i,
      1 / ((singleBinaryPhi.critWidth allTrue i).toNat : ℝ)) = 1 / 2 := by
  have h0 : singleBinaryPhi.critWidth allTrue 0 = 2 := by
    have hmem : [((0 : Fin 2), true), ((1 : Fin 2), false)] ∈ singleBinaryPhi := by decide
    have hcrit : CNF.Critical allTrue [((0 : Fin 2), true), ((1 : Fin 2), false)] 0 := by decide
    obtain ⟨c, hc, _, hcard⟩ := CNF.exists_critical_card_eq_critWidth ⟨_, hmem, hcrit⟩
    have hceq : c = [((0 : Fin 2), true), ((1 : Fin 2), false)] := by
      simpa [singleBinaryPhi] using hc
    rw [← hcard, hceq]
    decide
  have h1 : singleBinaryPhi.critWidth allTrue 1 = ⊤ :=
    CNF.critWidth_eq_top_iff.2 (by decide)
  have hfilt : (univ.filter fun i : Fin 2 =>
      ∃ c ∈ singleBinaryPhi, CNF.Critical allTrue c i) = {0} := by
    decide
  refine ⟨h0, h1, ?_⟩
  rw [hfilt, sum_singleton, h0]
  norm_num

/-- Empty CNF has `critWidth = ⊤` for every direction. -/
example : CNF.critWidth ([] : CNF (Fin 2)) allTrue 0 = ⊤ :=
  CNF.critWidth_eq_top_iff.2 (by simp)

end CslibFrontierTests.Logics.Propositional.CNF.Coding
