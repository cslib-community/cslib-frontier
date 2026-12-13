/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.ReferenceDesign
import Mathlib.Data.FinEnum

/-!
# Tests for the CTR_DRBG reference design

`Run.call` reads the key, input and output of one AES call off a toy run; a call of the first
request does not see the key of state `2`; and `Cslib.CtrDrbg.referenceDesign_closeTo` applies
to `BitVec 128`, the AES block, with traces that carry key signal at the boundary
`6 a^2 / σ^2 = 4` and a non-constant quantizer.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CtrDrbgReferenceDesign

open Cslib Cslib.CtrDrbg MeasureTheory

/-- The counter `V ↦ V + i + 1` on `Fin 8`. -/
private def counter8 : Counter (Fin 8) where
  next v i := v + Fin.castLE (by omega) i + 1
  injective := by decide

/-- Under the identity cipher from `V = 3`, call `1` of request `0` has input `V+2 = 5` and
outputs the first half of the next key, which is also `5`. -/
example : (run counter8 (fun _ x => x) 2 ⟨(0, 0), 3⟩).call counter8 0 1 = ⟨(0, 0), 5, 5⟩ :=
  rfl

/-- Call `0` of request `0` does not see the key of state `2`. -/
example : ¬Touches (T := 2) 0 0 2 := by decide

/-- The counter `V ↦ V + i + 1` on the AES block. -/
private def counter128 : Counter (BitVec 128) where
  next v i := v + BitVec.ofNat 128 (i.val + 1)
  injective v i i' h := by
    have h' := (BitVec.add_right_inj v).1 h
    clear h
    revert i i'
    decide

/-- The reference design applies to `BitVec 128` at the signal boundary `6 a^2 / σ^2 = 4`
(`a = 1`, `σ^2 = 3/2`): each trace's one sample has mean `1` or `0` by the low bit of the call's
input, and the attacker sees only the sign of the first sample. -/
example {α : Type}
    (A : View (2 ^ 40) (BitVec 128) Bool → BitVec 128 →
      ProbOracleComp (IdealCipher.Spec (BitVec 128 × BitVec 128) (BitVec 128)) α)
    (hA : ∀ v ch, (A v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo
      (nextOutput counter128 (2 ^ 40) (gaussLeak counter128 (d := 1)
        (fun _ _ x _ => if x.input.getLsbD 0 then 1 else 0) (3 / 2)
        fun r => decide (0 < r 0 0)) A true)
      (nextOutput counter128 (2 ^ 40) (gaussLeak counter128 (d := 1)
        (fun _ _ x _ => if x.input.getLsbD 0 then 1 else 0) (3 / 2)
        fun r => decide (0 < r 0 0)) A false)
      (ENNReal.ofReal (2⁻¹ ^ 44)) :=
  referenceDesign_closeTo (FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec 128))
    counter128 (σsq := 3 / 2) (a := 1) (by norm_num) (by norm_num)
    (fun _ _ _ _ => by simp only [Fin.sum_univ_one]; split_ifs <;> norm_num) (by norm_num)
    (measurable_to_bool <| by
      simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      exact measurableSet_lt measurable_const
        ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (0 : Fin (2 ^ 40 * 4)))))
    A hA

end CslibFrontierTests.CtrDrbgReferenceDesign
