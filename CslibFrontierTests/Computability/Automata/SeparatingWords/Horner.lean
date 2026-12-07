/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Automata.SeparatingWords.Horner

/-!
# Tests for Universal-Start DFA Word Separation, Horner Automata, and Lower Bound

Concrete non-vacuous witnesses and model-boundary checks exercising `hornerDFA`,
`evalFrom_hornerDFA`, `hornerDist`, `forallSepDist`, `maxForallSepDist_eq_bool`, and
`hornerSepDist_isBigOmega`.
-/

open Asymptotics Cslib.Automata Filter

namespace CslibFrontierTests.Computability.Automata.SeparatingWords.Horner

-- Concrete universal-start separation witness: `hornerDFA 0 2` universally separates
-- `[false, true]` from `[true, false]`, pinning `hornerDist [false, true] [true, false] = 2`.
example :
    ForallSeparates (hornerDFA 0 2 (by decide)) [false, true] [true, false] ∧
      hornerDist [false, true] [true, false] = 2 := by
  have hex : ExistsSeparates (hornerDFA 0 2 (by decide)) [false, true] [true, false] :=
    ⟨0, by decide⟩
  have hfa : ForallSeparates (hornerDFA 0 2 (by decide)) [false, true] [true, false] :=
    (hornerDFA_forallSeparates_iff_existsSeparates 0 2 (by decide)
      (s := [false, true]) (t := [true, false]) rfl).mpr hex
  have hle : hornerDist [false, true] [true, false] ≤ 2 :=
    hornerDist_le_of_existsSeparates (by decide) (by decide) hex
  have hge : 2 ≤ hornerDist [false, true] [true, false] :=
    two_le_hornerDist (by decide)
  exact ⟨hfa, le_antisymm hle hge⟩

-- Concrete Horner evaluation check (`evalFrom_hornerDFA`): reading `[true, false, true]` (binary
-- value `5`) in `hornerDFA 2 5` from state `3` yields `(3 * 2^3 + 5) mod 5 = 4`.
example :
    ((hornerDFA 2 5 (by decide)).evalFrom ⟨3, by decide⟩ [true, false, true]).val = 4 := by
  decide

-- Model-boundary witness: on unequal-length words `[]` and `[false, false]`, `hornerDFA 0 2`
-- separates existentially (from state `1`) yet fails universal-start separation (state `0` maps to
-- `0` on both), witnessing why `s.length = t.length` is essential in
-- `hornerDFA_forallSeparates_iff_existsSeparates`.
example :
    ExistsSeparates (hornerDFA 0 2 (by decide)) [] [false, false] ∧
      ¬ ForallSeparates (hornerDFA 0 2 (by decide)) [] [false, false] :=
  ⟨⟨⟨1, by decide⟩, by decide⟩, fun h ↦ h ⟨0, by decide⟩ (by decide)⟩

-- Model-boundary witness for `[Nontrivial α]` in `maxForallSepDist_eq_bool`: a trivial alphabet
-- (`Unit`) has `maxForallSepDist Unit 1 = 0`, whereas `maxForallSepDist Bool 1 = 2`.
example :
    maxForallSepDist Unit 1 = 0 ∧ maxForallSepDist Bool 1 = 2 := by
  have hunit : maxForallSepDist Unit 1 = 0 :=
    Nat.eq_zero_of_le_zero (maxForallSepDist_le fun x y hx hy hne ↦ by
      exfalso
      apply hne
      refine List.ext_getElem (hx.trans hy.symm) fun i _ _ ↦ Subsingleton.elim _ _)
  have hbool_le : maxForallSepDist Bool 1 ≤ 2 :=
    (maxForallSepDist_le_hornerSepDist Bool 1).trans (hornerSepDist_le_two_mul 1)
  have hbool_ge : 2 ≤ maxForallSepDist Bool 1 :=
    (two_le_forallSepDist (x := [false]) (y := [true]) (by decide)).trans
      (forallSepDist_le_maxForallSepDist rfl)
  exact ⟨hunit, le_antisymm hbool_le hbool_ge⟩

-- End-to-end client check combining alphabet-size independence (`ℕ` vs. `Bool`), the linear
-- `2 * n` upper bound, and the asymptotic `Ω(√(n / log₂ n))` lower bound.
example (n : ℕ) :
    maxForallSepDist ℕ n = maxForallSepDist Bool n ∧
      maxForallSepDist ℕ n ≤ 2 * n ∧
      (fun k : ℕ ↦ Real.sqrt ((k : ℝ) / Real.logb 2 (k : ℝ))) =O[atTop]
        (fun k : ℕ ↦ (hornerSepDist k : ℝ)) :=
  ⟨maxForallSepDist_eq_bool ℕ n,
    (maxForallSepDist_le_hornerSepDist ℕ n).trans (hornerSepDist_le_two_mul n),
    hornerSepDist_isBigOmega⟩

end CslibFrontierTests.Computability.Automata.SeparatingWords.Horner
