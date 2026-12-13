/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Catalytic.BoxSperner
import CslibFrontier.Computability.Catalytic.InPlaceArithmeticCoding
import CslibFrontier.Computability.Catalytic.TransparentProgram
import Mathlib.Tactic.NormNum

/-!
# Tests for Catalytic Arithmetic Coding, Box Sperner, and Transparent Programs

Round-trip witness for `fullEncode_decode_correct`, concrete `decide` checks for Box Sperner,
and directed non-reachability witness for `reflAdjMat_zmod_pow_ne_zero_iff`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Catalytic.InPlaceArithmeticCoding

open Cslib.Catalytic

/-- Prefix semimeasure assigning mass `1` to all-`false` strings and `0` to all others. -/
private noncomputable def allZerosSemimeasure (u : List Bool) : ℝ :=
  if u.all (· == false) then 1 else 0

private theorem allZerosSemimeasure_isSemimeasure : IsSemimeasure allZerosSemimeasure := by
  refine ⟨fun u => ?_, ?_, fun u => ?_⟩
  · unfold allZerosSemimeasure
    split_ifs <;> norm_num
  · simp [allZerosSemimeasure]
  · unfold allZerosSemimeasure
    simp [List.all_append]

/-- Concrete 32-bit witness exercising all hypotheses and conclusions of
`fullEncode_decode_correct`. -/
example :
    let x := List.replicate 32 false
    let t' := fcrSplitIndex allZerosSemimeasure 3 x
    1 ≤ t' ∧ t' ≤ 32 ∧ HasFCR allZerosSemimeasure (x.take t') ∧
      (fullEncodePayload allZerosSemimeasure 3 x).length = 17 ∧
      (fullEncode allZerosSemimeasure 3 x).length = 32 ∧
      fullDecode allZerosSemimeasure (fullEncode allZerosSemimeasure 3 x) = x := by
  set x := List.replicate 32 false
  have hx_len : x.length = 32 := List.length_replicate
  have hpos : 0 < allZerosSemimeasure x := by
    simp [allZerosSemimeasure, x]
  have hlog32 : Real.logb 2 (x.length : ℝ) = 5 := by
    rw [hx_len]
    have h32 : ((32 : ℕ) : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hcomp : -Real.logb 2 (allZerosSemimeasure x) <
      (x.length : ℝ) - 2 * (3 : ℕ) * Real.logb 2 (x.length : ℝ) := by
    have hfx : allZerosSemimeasure x = 1 := by simp [allZerosSemimeasure, x]
    rw [hfx, Real.logb_one, neg_zero, hlog32, hx_len]
    norm_num
  have h := fullEncode_decode_correct allZerosSemimeasure_isSemimeasure
    (by omega : 3 ≤ 3) (by omega : 2 ≤ x.length) hpos hcomp
  have hfreed : freedBits 3 32 = 15 := by decide
  simpa only [hx_len, hfreed] using h

end CslibFrontierTests.Computability.Catalytic.InPlaceArithmeticCoding

namespace CslibFrontierTests.Computability.Catalytic.BoxSperner

open Cslib.Catalytic.BoxSperner

theorem boxMaxWeight_two_two : boxMaxWeight (fun _ : Fin 2 => (2 : ℕ)) = 2 := by
  decide

theorem middleLevelWidth_two_two : middleLevelWidth (fun _ : Fin 2 => (2 : ℕ)) = 2 := by
  decide

end CslibFrontierTests.Computability.Catalytic.BoxSperner

namespace CslibFrontierTests.Computability.Catalytic.TransparentProgram

open Cslib.Catalytic

/-- Directed path graph `0 → 1 → 2` on three vertices. -/
private def threeVertexAdj : Fin 3 → Fin 3 → Bool :=
  fun u v => (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)

theorem threeVertexAdj_reach :
    (reflAdjMat (R := ZMod (2 ^ reachBitWidth 3)) threeVertexAdj ^
        (2 ^ Nat.clog 2 3)) 0 2 ≠ 0 ∧
      (reflAdjMat (R := ZMod (2 ^ reachBitWidth 3)) threeVertexAdj ^
        (2 ^ Nat.clog 2 3)) 2 0 = 0 := by
  refine ⟨(reflAdjMat_zmod_pow_ne_zero_iff threeVertexAdj 0 2).mpr ?_, ?_⟩
  · exact Relation.ReflTransGen.trans
      (.single (by decide : threeVertexAdj 0 1 = true))
      (.single (by decide : threeVertexAdj 1 2 = true))
  · by_contra h
    have hr := (reflAdjMat_zmod_pow_ne_zero_iff threeVertexAdj 2 0).mp h
    have hcases : ∀ x : Fin 3,
        Relation.ReflTransGen (fun a b => threeVertexAdj a b = true) 2 x → x = 2 := by
      intro x hx
      induction hx with
      | refl => rfl
      | @tail b c _ hbc ih => subst ih; simp [threeVertexAdj] at hbc
    exact absurd (hcases 0 hr) (by decide)

example :
    decide (({ whichTarget := false, sign := false, phase := 0 } : MatPowFrame) =
      ⟨false, false, 0⟩) = true := rfl

example :
    decide (({ whichTarget := false, sign := false, phase := 0 } : MatPowFrame) =
      ⟨true, false, 0⟩) = false := rfl

end CslibFrontierTests.Computability.Catalytic.TransparentProgram
