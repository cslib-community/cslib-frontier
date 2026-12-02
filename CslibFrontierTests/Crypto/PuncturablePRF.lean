/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PuncturablePRF
import CslibFrontier.Computability.Circuit.Complexity
import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Tests for GGM Puncturable Pseudorandom Functions

Non-vacuous concrete witnesses at width `κ = 3` and depth `n = 3` (`BitString 3 → BitString 6`)
exercising `CslibFrontier.Crypto.Primitives.PuncturablePRF`:

1. **Exhaustive depth-`3` punctured correctness:** at punctured point `x* = ![true, false, true]`
   across all `8` inputs `x : BitString 3`, `ggmEvalPunc` yields `none` at `x*` and exact
   `some (GGM.evalBits toyPRG seed x)` at every `x ≠ x*`.
2. **Security statements at the boundary:** at depth `0` the two hybrid sums of
   `ggmPPRF_privacy_le` are empty, so the challenge is perfectly hidden from every distinguisher;
   at depth `3` the hypotheses of `ggmPPRF_privacy_of_circuit_secure` are discharged for a concrete
   projection circuit of size `0`.
3. **Negative subtree corruption witness:** flipping a single co-path sibling seed at depth `1`
   breaks `ggmEvalPunc` agreement across the entire subtree `![true, true, false]` and
   `![true, true, true]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PuncturablePRF

open Cslib Cslib.Crypto Cslib.Crypto.PRG
open scoped NNReal

/-! ### 1. Depth-3 concrete PRG and exhaustive punctured correctness -/

private def toyPRG : PRG.Generator (BitString 3) (BitString 6) where
  toFun s i :=
    if h : i.val < 3 then xor (s ⟨i.val, by omega⟩) (decide (i.val = 0))
    else xor (s ⟨(i.val - 3 + 1) % 3, Nat.mod_lt _ (by omega)⟩) (s ⟨i.val - 3, by omega⟩)

private def testSeed : BitString 3 := ![true, false, true]
private def testPuncturedPoint : BitString 3 := ![true, false, true]

/-- Exhaustive depth-`3` correctness check over all `8` inputs `x : BitString 3`: `none` at
`x*`, and exact `some (GGM.evalBits toyPRG testSeed x)` at all `7` other inputs `x ≠ x*`. -/
theorem exhaustive_depth_three_correctness :
    let pk := ggmPuncture toyPRG testSeed testPuncturedPoint
    ggmEvalPunc toyPRG pk testPuncturedPoint = none ∧
      (∀ x : BitString 3,
        ggmEvalPunc toyPRG pk x = none ↔ x = testPuncturedPoint) ∧
      (∀ x : BitString 3, x ≠ testPuncturedPoint →
        ggmEvalPunc toyPRG pk x = some (GGM.evalBits toyPRG testSeed x)) ∧
      GGM.evalBits toyPRG testSeed ![false, false, false] ≠
        GGM.evalBits toyPRG testSeed testPuncturedPoint := by
  refine ⟨ggmEvalPunc_puncturedPoint toyPRG _, ?_, ?_, by decide⟩
  · intro x
    simpa only [puncturedPoint_ggmPuncture] using
      ggmEvalPunc_eq_none_iff toyPRG (ggmPuncture toyPRG testSeed testPuncturedPoint) x
  · intro x hx
    exact ggmEvalPunc_of_ne toyPRG testSeed hx

/-- Direct decidable verification of all `8` inputs `x : BitString 3` by kernel evaluation. -/
theorem exhaustive_depth_three_decide :
    let pk := ggmPuncture toyPRG testSeed testPuncturedPoint
    ∀ x : BitString 3,
      ggmEvalPunc toyPRG pk x =
        if x = testPuncturedPoint then none else some (GGM.evalBits toyPRG testSeed x) := by
  decide

/-! ### 2. Security statements at the boundary -/

/-- At depth `0` there is no co-path and the real challenge is the uniform seed itself, so no
distinguisher has any advantage, for every generator: both sums of `ggmPPRF_privacy_le` are
empty. -/
theorem depth_zero_perfectly_hidden (G : PRG.Generator (BitString 3) (BitString 6))
    (xStar : BitString 0) (dist : PuncturedKey 3 0 × BitString 3 → PMF Bool) :
    Game.advantage ((pprfRealDist G xStar).bind dist) ((pprfIdealDist G xStar).bind dist) = 0 :=
  le_antisymm ((ggmPPRF_privacy_le G xStar dist).trans_eq (by simp)) zero_le

private def headCircuit : BitString ((3 + 1) * 3) → Bool :=
  fun v => v 0

/-- `ggmPPRF_privacy_of_circuit_secure` applies at depth `3` to the projection circuit
`headCircuit`, of size `0`. `toyPRG` is linear and has no security better than `ε = 1`
(`secure_one`), so the resulting bound `6` says nothing about the advantage; the test checks that
the size hypothesis on the distinguisher and the size parameter of the assumption are met by a
concrete circuit. -/
theorem circuit_hypotheses_at_depth_three :
    Game.advantage
        ((pprfRealDist toyPRG testPuncturedPoint).bind
          fun p => PMF.pure (headCircuit (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist toyPRG testPuncturedPoint).bind
          fun p => PMF.pure (headCircuit (packPPRF p.fst.copath p.snd))) ≤
      (2 * (3 : ℝ≥0)) * (1 : ℝ≥0) := by
  refine ggmPPRF_privacy_of_circuit_secure (t := 0) toyPRG (toyPRG.secure_one _)
    testPuncturedPoint headCircuit ?_
  exact (Cslib.Circuits.complexity_single_proj (0 : Fin ((3 + 1) * 3))).le

/-! ### 3. Negative witness: corrupting one co-path sibling breaks its entire subtree -/

/-- Flipping bit `0` of co-path sibling `1` in `ggmPuncture toyPRG testSeed ![true, false, true]`
corrupts `ggmEvalPunc` on the entire depth-`2` subtree `![true, true, false]` and
`![true, true, true]`, while leaving other subtrees intact. -/
theorem corrupted_copath_breaks_subtree :
    let pk := ggmPuncture toyPRG testSeed testPuncturedPoint
    let corruptCopath : Fin 3 → BitString 3 := fun i =>
      if i = 1 then fun b => if b = 0 then !(pk.copath i b) else pk.copath i b
      else pk.copath i
    let pkCorrupt : PuncturedKey 3 3 := ⟨pk.puncturedPoint, corruptCopath⟩
    ggmEvalPunc toyPRG pkCorrupt ![true, true, false] ≠
        some (GGM.evalBits toyPRG testSeed ![true, true, false]) ∧
      ggmEvalPunc toyPRG pkCorrupt ![true, true, true] ≠
        some (GGM.evalBits toyPRG testSeed ![true, true, true]) ∧
      ggmEvalPunc toyPRG pkCorrupt ![false, false, true] =
        some (GGM.evalBits toyPRG testSeed ![false, false, true]) := by
  decide

end CslibFrontierTests.Crypto.PuncturablePRF
