/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Monotone.MajorityFormula
import Mathlib.Tactic.NormNum

/-!
# Client tests for `Circuit.Monotone.MajorityFormula`

Concrete checks for Valiant's 4-leaf monotone amplification gadget, small explicit monotone
majority formulas (`n = 1, 2, 3`), numerical verification of `(61 / 40) ^ 33 > 4 ^ 10`,
`Language.ofSlices majority ∈ MonotoneNC 1`, and `#guard_msgs #print axioms` guards.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Monotone.MajorityFormula

open Cslib Cslib.Circuits Cslib.Circuits.Monotone

/-- Concrete evaluation and size/depth checks for `valiantStep` on 4 input variables. -/
example :
    let G : Formula signature 4 := valiantStep (.input 0) (.input 1) (.input 2) (.input 3)
    G.leafSize = 4 ∧ G.size = 3 ∧ G.depth = 2 ∧
    G.eval interpretation ![true, false, false, true] = true ∧
    G.eval interpretation ![true, true, false, false] = false := by
  refine ⟨by simp, by simp, by simp, by decide, by decide⟩

/-- Explicit monotone majority formula on 3 bits (`(x₀ ∧ x₁) ∨ (x₂ ∧ (x₀ ∨ x₁))`) as a concrete
non-vacuity witness alongside Valiant's asymptotic theorem. -/
example :
    let F : Formula signature 3 :=
      Monotone.or (Monotone.and (.input 0) (.input 1))
        (Monotone.and (.input 2) (Monotone.or (.input 0) (.input 1)))
    F.Computes interpretation (majority 3) ∧ F.depth = 3 := by
  refine ⟨fun x => ?_, by simp [Monotone.and, Monotone.or, Fin.univ_succ]⟩
  have hx : x = ![x 0, x 1, x 2] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  cases a <;> cases b <;> cases c <;> decide

/-- Exact numerical check of the `n^{33/10}` amplification inequality `(61 / 40) ^ 33 > 4 ^ 10`
and `valiantPoly` values at `0`, `1/2`, and `1`. -/
example :
    (4 : ℝ) ^ 10 < (61 / 40 : ℝ) ^ 33 ∧
    valiantPoly 0 = 0 ∧ valiantPoly (1 / 2) = 9 / 16 ∧ valiantPoly 1 = 1 := by
  norm_num [valiantPoly]

/-- Direct instantiation of `majority_mem_MonotoneNC_one` and `eformulaDepth_majority_le`. -/
example :
    Language.ofSlices majority ∈ MonotoneNC 1 ∧
    ∃ C' : ℕ, ∀ n : ℕ, eformulaDepth (majority n) ≤ C' * (Nat.log 2 (n + 1) + 1) :=
  ⟨majority_mem_MonotoneNC_one, eformulaDepth_majority_le⟩

/-- info: 'Cslib.Circuits.Monotone.valiantPoly_eq_one_sub_sq_sq' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Monotone.valiantPoly_eq_one_sub_sq_sq

/-- info: 'Cslib.Circuits.Monotone.exists_monotoneFormula_majority' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Monotone.exists_monotoneFormula_majority

/-- info: 'Cslib.Circuits.Monotone.eformulaDepth_majority_le' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Monotone.eformulaDepth_majority_le

/-- info: 'Cslib.Circuits.Monotone.majority_mem_MonotoneNC_one' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Monotone.majority_mem_MonotoneNC_one

end CslibFrontierTests.Computability.Circuit.Monotone.MajorityFormula
