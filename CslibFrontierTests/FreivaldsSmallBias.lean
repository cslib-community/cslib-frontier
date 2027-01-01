/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.WordRAM.FreivaldsSmallBias
meta import CslibFrontier.Algorithms.WordRAM.FreivaldsSmallBias

/-!
# Derandomized Word-RAM Freivalds verifier tests

External-client checks for `Cslib.Algorithms.WordRAM.FreivaldsSmallBias`: executable `#guard`
checks on parameters, input encoding, word bounds, and worst-case runtime bounds, together with
end-to-end `verifyProgram_spec` instantiations for `0 × 0`, `1 × 1`, and `2 × 2` matrices over
`ZMod 2`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.FreivaldsSmallBias

open Cslib Cslib.WordRAM Cslib.Algorithms.WordRAM.FreivaldsSmallBias
open scoped Matrix ENNReal

private def A2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 1]
private def B2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
private def C2_ok : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
private def C2_bad : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 1]
private def zero00 : Matrix (Fin 0) (Fin 0) (ZMod 2) := 0

/-! ## Parameter, encoding, and word-fit checks -/

#guard degree 0 = 1
#guard degree 1 = 2
#guard degree 2 = 3
#guard randomBits 0 = 2
#guard randomBits 1 = 4
#guard randomBits 2 = 6
#guard encode zero00 zero00 zero00 = [0]
#guard encode A2 B2 C2_ok = [2, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0]
#guard decide (Fits 8 (wordBound 0))
#guard decide (Fits 8 (wordBound 1))
#guard decide (Fits 8 (wordBound 2))
#guard decide (InputFits 8 (encode A2 B2 C2_ok))
#guard verifyTime 2 ≤ 2496 * 2 ^ 2 + 2084 * 2 + 490

/-! ## End-to-end `verifyProgram_spec` instantiations -/

/-- `0 × 0` boundary instance: halts within `verifyTime 0` with `2` random bits and probability `1`
acceptance. -/
theorem zero00_spec_check :
    let T := verifyTime 0
    RandHaltsWithin 8 verifyProgram (State.init (encode zero00 zero00 zero00)) T ∧
      RandCallsBounded 8 verifyProgram (State.init (encode zero00 zero00 zero00)) T 2 ∧
      RandBitsBounded 8 verifyProgram (State.init (encode zero00 zero00 zero00)) T 2 ∧
      (evalRand 8 verifyProgram T (State.init (encode zero00 zero00 zero00))).map
        RandCfg.accepts = PMF.pure true := by
  intro T
  have hw : Fits 8 (wordBound 0) := by decide
  obtain ⟨hhalt, hcalls, hbits, hcomp, _⟩ :=
    verifyProgram_spec zero00 zero00 zero00 hw (T := T) le_rfl
  exact ⟨hhalt, hcalls, hbits, hcomp (Subsingleton.elim _ _)⟩

/-- `1 × 1` incorrect instance `1 * 1 ≠ 0`: halts within `verifyTime 1` with `4` random bits and
accepts with probability at most `2 / 3`. -/
theorem one11_soundness_check :
    let one1 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    let zero1 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    let T := verifyTime 1
    RandHaltsWithin 8 verifyProgram (State.init (encode one1 one1 zero1)) T ∧
      RandCallsBounded 8 verifyProgram (State.init (encode one1 one1 zero1)) T 4 ∧
      RandBitsBounded 8 verifyProgram (State.init (encode one1 one1 zero1)) T 4 ∧
      ((evalRand 8 verifyProgram T (State.init (encode one1 one1 zero1))).map
        RandCfg.accepts) true ≤ 2 / 3 := by
  intro one1 zero1 T
  have hw : Fits 8 (wordBound 1) := by decide
  obtain ⟨hhalt, hcalls, hbits, _, hsound⟩ :=
    verifyProgram_spec one1 one1 zero1 hw (T := T) le_rfl
  exact ⟨hhalt, hcalls, hbits, hsound (by decide)⟩

/-- `2 × 2` completeness and `2 / 3` soundness at width `w = 8` within `verifyTime 2` instructions
and `6` random bit draws. -/
theorem two22_spec_checks :
    let T := verifyTime 2
    RandHaltsWithin 8 verifyProgram (State.init (encode A2 B2 C2_ok)) T ∧
      RandCallsBounded 8 verifyProgram (State.init (encode A2 B2 C2_ok)) T 6 ∧
      RandBitsBounded 8 verifyProgram (State.init (encode A2 B2 C2_ok)) T 6 ∧
      (evalRand 8 verifyProgram T (State.init (encode A2 B2 C2_ok))).map RandCfg.accepts =
        PMF.pure true ∧
      ((evalRand 8 verifyProgram T (State.init (encode A2 B2 C2_bad))).map RandCfg.accepts)
        true ≤ 2 / 3 := by
  intro T
  have hw : Fits 8 (wordBound 2) := by decide
  obtain ⟨hhalt, hcalls, hbits, hcomp, _⟩ :=
    verifyProgram_spec A2 B2 C2_ok hw (T := T) le_rfl
  obtain ⟨_, _, _, _, hsound⟩ :=
    verifyProgram_spec A2 B2 C2_bad hw (T := T) le_rfl
  exact ⟨hhalt, hcalls, hbits, hcomp (by decide), hsound (by decide)⟩

end CslibFrontierTests.FreivaldsSmallBias
