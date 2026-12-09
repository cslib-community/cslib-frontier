/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.ReferenceDesign
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum

/-!
# Tests for the CTR_DRBG reference design

`Run.call` reads the key, input and output of one AES call off a toy run; a call of the first
request does not see the key of state `2`; and `Cslib.CtrDrbg.referenceDesign_closeTo` applies
to `BitVec 128`, the AES block.
-/

public section

namespace CslibFrontierTests.CtrDrbgReferenceDesign

open Cslib Cslib.CtrDrbg

/-- The counter `V ↦ V + i + 1` on `Fin 8`. -/
@[expose] def counter8 : Counter (Fin 8) where
  next v i := v + Fin.castLE (by omega) i + 1
  injective := by decide

/-- Under the identity cipher from `V = 3`, call `1` of request `0` has input `V+2 = 5` and
outputs the first half of the next key, which is also `5`. -/
example : (run counter8 (fun _ x => x) 2 ⟨(0, 0), 3⟩).call counter8 0 1 = ⟨(0, 0), 5, 5⟩ :=
  rfl

/-- Call `0` of request `0` does not see the key of state `2`. -/
example : ¬Touches (T := 2) 0 0 2 := by decide

/-- The AES block size. -/
theorem card_bitVec128 : Fintype.card (BitVec 128) = 2 ^ 128 :=
  (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)

/-- The reference design applies to `BitVec 128`; here with traces that carry no signal. -/
example (c : Counter (BitVec 128)) {α : Type}
    (A : View (2 ^ 40) (BitVec 128) Unit → BitVec 128 →
      ProbOracleComp (IdealCipher.Spec (BitVec 128 × BitVec 128) (BitVec 128)) α)
    (hA : ∀ v ch, (A v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo
      (nextOutput c (2 ^ 40) (gaussLeak c (d := 1) (fun _ _ _ _ => 0) 1 fun _ => ()) A true)
      (nextOutput c (2 ^ 40) (gaussLeak c (d := 1) (fun _ _ _ _ => 0) 1 fun _ => ()) A false)
      (ENNReal.ofReal (2⁻¹ ^ 44)) :=
  referenceDesign_closeTo card_bitVec128 c (σsq := 1) (a := 0) one_pos (by simp) (by simp)
    (by norm_num) measurable_const A hA

end CslibFrontierTests.CtrDrbgReferenceDesign
