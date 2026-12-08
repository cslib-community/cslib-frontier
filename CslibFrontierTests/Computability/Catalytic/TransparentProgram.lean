/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Catalytic.TransparentProgram

/-!
# Concrete tests for transparent catalytic register programs

Exercises `matPowProgram`, `matPowIterStep_spec`, `reflAdjMat_zmod_pow_ne_zero_iff`,
`ofBits_addMulBits`, `extractBit_zmod_add`, and `ofBooleanFormula` on concrete inputs and
catalytic initial states.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Catalytic.TransparentProgram

open Cslib.Catalytic Cslib.Circuits

theorem matPowProgram_two_spec (A : Matrix (Fin 2) (Fin 2) (ZMod 16))
    (S : Fin 5 → Matrix (Fin 2) (Fin 2) (ZMod 16)) :
    (TransparentProgram.matPowProgram (R := Matrix (Fin 2) (Fin 2) (ZMod 16)) 2).length ≤ 48 ∧
      TransparentProgram.exec (TransparentProgram.matPowProgram 2) (fun _ => A) S =
        Function.update S 0 (S 0 + A ^ 4) :=
  ⟨TransparentProgram.length_matPowProgram_le 2,
    TransparentProgram.computesTransparently_matPowProgram 2 (fun _ => A) S⟩

theorem matPowIterStep_one_spec (S : Fin 3 → ℤ) :
    (matPowIterStep (2 : ℤ) 1)^[matPowIterSteps 1] ([⟨false, true, ⟨0, by decide⟩⟩], S) =
      ([], Function.update S 0 (S 0 + 2 ^ 2 ^ 1)) := by
  rw [matPowIterStep_spec, signedOne_true, one_mul]

/-- Directed path graph `0 → 1 → 2` on three vertices. -/
def threeVertexAdj : Fin 3 → Fin 3 → Bool :=
  fun u v => (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)

theorem threeVertexAdj_reach :
    (reflAdjMat (R := ZMod (2 ^ reachBitWidth 3)) threeVertexAdj ^
        (2 ^ Nat.clog 2 3)) 0 2 ≠ 0 ∧
      (reflAdjMat (R := ZMod (2 ^ reachBitWidth 3)) threeVertexAdj ^
        (2 ^ Nat.clog 2 3)) 2 0 = 0 := by
  refine ⟨(reflAdjMat_zmod_pow_ne_zero_iff (by decide) threeVertexAdj 0 2).mpr ?_, ?_⟩
  · exact Relation.ReflTransGen.trans
      (.single (by decide : threeVertexAdj 0 1 = true))
      (.single (by decide : threeVertexAdj 1 2 = true))
  · by_contra h
    have hr := (reflAdjMat_zmod_pow_ne_zero_iff (by decide) threeVertexAdj 2 0).mp h
    have hcases : ∀ x : Fin 3,
        Relation.ReflTransGen (fun a b => threeVertexAdj a b = true) 2 x → x = 2 := by
      intro x hx
      induction hx with
      | refl => rfl
      | @tail b c _ hbc ih => subst ih; simp [threeVertexAdj] at hbc
    exact absurd (hcases 0 hr) (by decide)

theorem extractBit_four_spec (τ x : ZMod (2 ^ 4)) (i : Fin 4) :
    extractBit τ.val (τ + x).val i.val = x.val.testBit i.val :=
  extractBit_zmod_add τ x i

theorem ofBits_addMulBits_four_spec (a b dst : Fin 4 → Bool) :
    ofBits (addMulBits 4 true a b dst) = ofBits dst + ofBits a * ofBits b := by
  rw [ofBits_addMulBits, signedOne_true, one_mul]

/-- Sample 2-variable Boolean formula `x₀ ∨ ¬x₁`. -/
def xorOrFormula : Formula Boolean.signature 2 :=
  Formula.gate Boolean.Op.or ![Formula.input 0, Formula.gate Boolean.Op.not ![Formula.input 1]]

theorem ofBooleanFormula_xorOr_spec (inp : Fin 2 → ZMod 2)
    (S : Fin (2 * xorOrFormula.depth + 1) → ZMod 2) :
    (ofBooleanFormula xorOrFormula).length ≤ 4 * 4 ^ xorOrFormula.depth ∧
      TransparentProgram.exec (ofBooleanFormula xorOrFormula) inp S 0 =
        S 0 + boolToZMod2
          (xorOrFormula.eval Boolean.interpretation (fun j => zmod2ToBool (inp j))) := by
  refine ⟨length_ofBooleanFormula_le xorOrFormula, ?_⟩
  have h := computesTransparently_ofBooleanFormula xorOrFormula inp S
  simpa only [Function.update_self] using congrFun h 0

end CslibFrontierTests.Computability.Catalytic.TransparentProgram
