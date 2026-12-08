/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.DyadicSpine

/-!
# Tests for binary INW dyadic spine and BRRY backward martingale infrastructure

Exercises `IsBalancedBit`, `mkDyadicSpine`, `stateRun`, `padProgram`, `sliceProgram`,
`sum_sq_centeredInd_le`, `eval_sub_valAt_eq_sum`, and `sum_abs_deltaVal_le` on concrete inputs.
-/

public section

namespace CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.DyadicSpine

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.RegularWidth4INW Finset

theorem balanced_instances :
    IsBalancedBit (id : Bool → Bool) ∧ IsBalancedBit (Prod.fst : Bool × Bool → Bool) :=
  ⟨isBalancedBit_id, isBalancedBit_fst⟩

theorem dyadicSpine_concrete :
    let sp := mkDyadicSpine 4 11 12 (by decide) (by decide)
    sp.len = 3 ∧ sp.pref sp.len = 11 ∧ sp.pref 1 = 8 ∧ sp.pref 2 = 10 := by
  intro sp
  refine ⟨?_, sp.pref_end_eq_of_succ rfl, ?_, ?_⟩ <;> decide

theorem dyadicSpine_partial :
    let sp := mkDyadicSpine 4 10 14 (by decide) (by decide)
    sp.pref sp.len ≤ 10 ∧ ∀ j : Fin sp.len, 14 ≤ sp.pref (j.val + 1) + 2 ^ sp.exp j := by
  intro sp
  exact ⟨sp.pref_end_le, sp.mHi_le_sibling⟩

/-- Two-bit parity read-once branching program of width `2`. -/
@[expose] def parityProg : ReadOnceProgram 2 (Fin 2) Bool where
  start := 0
  step _ u b := if b then 1 - u else u
  accept u := decide (u = 1)

theorem parityProg_isRegular : parityProg.IsRegular := by
  intro t v
  fin_cases t <;> fin_cases v <;> decide

example (x : BitString 2) :
    stateRun parityProg 0 2 0 x = stateRun parityProg 1 2 (stateRun parityProg 0 1 0 x) x :=
  stateRun_trans parityProg (by decide) (by decide) 0 x

example : (padProgram (L := 4) parityProg 1).IsRegular ∧
    (sliceProgram parityProg 1 1 0 (fun _ => true)).IsRegular :=
  ⟨padProgram_isRegular parityProg_isRegular 1,
    sliceProgram_isRegular parityProg_isRegular 1 1 0 (fun _ => true)⟩

example :
    let A := univ.filter fun v : Fin 2 => parityProg.accept v = true
    ∑ t : Fin 2, ∑ v : Fin 2, |deltaVal parityProg t v| ≤ (#A : ℝ) * ((2 : ℝ) - #A) :=
  sum_abs_deltaVal_le parityProg_isRegular

example : ∑ u : Fin 4, centeredInd ({0, 1} : Finset (Fin 4)) u ^ 2 ≤ (4 : ℝ) / 4 :=
  sum_sq_centeredInd_le (by decide) {0, 1}

end CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.DyadicSpine
