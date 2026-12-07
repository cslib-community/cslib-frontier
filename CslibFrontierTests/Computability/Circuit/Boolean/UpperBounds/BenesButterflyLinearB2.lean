/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for `Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2`

Strict `module` client checks (ordinary `import`, zero `native_decide`) providing concrete
boundary and non-vacuity witnesses for:
- `k = 0` and `k = 1` (`N = 1, 2`) Beneš boundaries (0-gate identity and 4-gate, depth-≤-3
  programmable 2×2 swap);
- `k = 2` (`N = 4`) explicit Beneš routing of the 4-cycle permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`
  through `benesNetwork 2` and `universalBenesCircuit 2` (`benesSwitchCount 2 = 6`, size `24`,
  depth `≤ 9`);
- `k = 0` and `k = 3` (`N = 1, 8`) exact-depth `SparsePolyShiftFFT.hypercubeEvalB2` subset-zeta,
  subset-Möbius, and Yates transform witnesses.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.UpperBounds
open Cslib.Circuits.Boolean.SparsePolyShiftFFT (hypercubeEvalB2 hypercubePolyEval
  size_hypercubeEvalB2 eval_hypercubeEvalB2 eval_hypercubeEvalB2_involutive)
open Cslib.Algorithms.Lean

/-! ### `k = 0` and `k = 1` Beneš network boundaries -/

/-- `k = 0` boundary: `benesSwitchCount 0 = 0`, size `0`, depth `0`, and `universalBenesCircuit 0`
acts as the identity on 1-bit vectors. -/
example :
    benesSwitchCount 0 = 0 ∧
    (universalBenesCircuit 0).size = 0 ∧
    (universalBenesCircuit 0).depth = 0 ∧
    (universalBenesCircuit 0).eval fullInterpretation
      (Fin.append (![true] : Fin (2 ^ 0) → Bool) (benesRoute 0 (Equiv.refl (Fin (2 ^ 0))))) 0 =
      true := by
  refine ⟨rfl, size_universalBenesCircuit 0, Nat.le_zero.mp (depth_universalBenesCircuit_le 0), ?_⟩
  rw [eval_universalBenesCircuit_benesRoute]
  rfl

/-- `k = 1` programmable 2×2 switch: exact size `4`, depth `≤ 3`, routes both identity and swap
permutations on `Fin 2`. -/
example :
    benesSwitchCount 1 = 1 ∧
    (universalBenesCircuit 1).size = 4 ∧
    (universalBenesCircuit 1).depth ≤ 3 ∧
    (universalBenesCircuit 1).eval fullInterpretation
      (Fin.append ![true, false] (benesRoute 1 (Equiv.refl (Fin 2)))) = ![true, false] ∧
    (universalBenesCircuit 1).eval fullInterpretation
      (Fin.append ![true, false] (benesRoute 1 (Equiv.swap (0 : Fin 2) 1))) = ![false, true] := by
  refine ⟨rfl, ?_, depth_universalBenesCircuit_le 1, ?_, ?_⟩
  · rw [size_universalBenesCircuit]
    rfl
  · funext i
    rw [eval_universalBenesCircuit_benesRoute]
    fin_cases i <;> rfl
  · funext i
    rw [eval_universalBenesCircuit_benesRoute]
    fin_cases i <;> rfl

/-! ### Concrete `k = 2` (`N = 4`) universal Beneš 4-cycle witness -/

/-- Non-trivial 4-cycle permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` routed through `benesNetwork 2` and
`universalBenesCircuit 2`, exercising `benesSwitchCount_succ`, `size_universalBenesCircuit`,
`size_universalBenesCircuit_le`, `depth_universalBenesCircuit_le`, `benesNetwork_benesRoute`, and
`eval_universalBenesCircuit_benesRoute`. -/
example :
    let cycle4 : Equiv.Perm (Fin 4) :=
      { toFun := fun i => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
        invFun := fun i => ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
        left_inv := fun i => by fin_cases i <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    let sampleVec4 : Fin 4 → Bool := ![true, false, false, true]
    let expectedVec4 : Fin 4 → Bool := ![false, false, true, true]
    benesSwitchCount 2 = 6 ∧
    (universalBenesCircuit 2).size = 24 ∧
    (universalBenesCircuit 2).size ≤ 4 * 2 * 2 ^ 2 ∧
    (universalBenesCircuit 2).depth ≤ 9 ∧
    (∀ i : Fin 4, benesNetwork 2 (benesRoute 2 cycle4) i = cycle4 i) ∧
    (universalBenesCircuit 2).eval fullInterpretation
      (Fin.append sampleVec4 (benesRoute 2 cycle4)) = expectedVec4 := by
  intro cycle4 sampleVec4 expectedVec4
  refine ⟨by rw [benesSwitchCount_succ]; decide, by rw [size_universalBenesCircuit]; decide,
    size_universalBenesCircuit_le 2, depth_universalBenesCircuit_le 2,
    fun i => by rw [benesNetwork_benesRoute], ?_⟩
  funext i
  rw [eval_universalBenesCircuit_benesRoute]
  fin_cases i <;> rfl

/-! ### Concrete `k = 0` and `k = 3` (`N = 8`) exact-depth subset-zeta / Möbius / Yates witnesses -/

/-- `k = 0` and `k = 3` (`N = 8`, 12 gates, exact depth `3`) witnesses for
`depth_hypercubeEvalB2`, `eval_hypercubeEvalB2_eq_subsetZeta`,
`eval_hypercubeEvalB2_eq_subsetMobius`, and `eval_hypercubeEvalB2_eq_yates_zeta`. -/
example :
    let sampleVec8 : Fin (2 ^ 3) → Bool := ![true, false, true, true, false, true, false, false]
    let expectedMobius8 : Fin (2 ^ 3) → Bool :=
      ![true, true, false, true, true, false, false, false]
    (hypercubeEvalB2 0).depth = 0 ∧
    (hypercubeEvalB2 3).size = 12 ∧
    (hypercubeEvalB2 3).depth = 3 ∧
    (hypercubeEvalB2 3).eval fullInterpretation sampleVec8 = expectedMobius8 ∧
    (hypercubeEvalB2 3).eval fullInterpretation
      ((hypercubeEvalB2 3).eval fullInterpretation sampleVec8) = sampleVec8 ∧
    (∀ u : Fin (2 ^ 3),
      bitEquiv (subsetZeta
        (fun S : Finset (Fin 3) => bitEquiv.symm (sampleVec8 (Yates.maskIndex S)))
        (Yates.maskSet 3 u.val)) = expectedMobius8 u ∧
      bitEquiv (subsetMobius
        (fun S : Finset (Fin 3) => bitEquiv.symm (sampleVec8 (Yates.maskIndex S)))
        (Yates.maskSet 3 u.val)) = expectedMobius8 u ∧
      bitEquiv ((Yates.zeta (n := 3) (Vector.ofFn fun i : Fin (2 ^ 3) =>
        bitEquiv.symm (sampleVec8 i)))[u.val]'u.isLt) = expectedMobius8 u) := by
  intro sampleVec8 expectedMobius8
  have heval : (hypercubeEvalB2 3).eval fullInterpretation sampleVec8 = expectedMobius8 := by
    funext u
    rw [eval_hypercubeEvalB2]
    revert u
    decide
  refine ⟨depth_hypercubeEvalB2 0, by rw [size_hypercubeEvalB2]; decide, depth_hypercubeEvalB2 3,
    heval, by funext u; rw [eval_hypercubeEvalB2_involutive], fun u => ?_⟩
  have hu := congrFun heval u
  refine ⟨?_, ?_, ?_⟩
  · rw [← eval_hypercubeEvalB2_eq_subsetZeta, hu]
  · rw [← eval_hypercubeEvalB2_eq_subsetMobius, hu]
  · rw [← eval_hypercubeEvalB2_eq_yates_zeta, hu]

end CslibFrontierTests.Computability.Circuit.Boolean.UpperBounds.BenesButterflyLinearB2
