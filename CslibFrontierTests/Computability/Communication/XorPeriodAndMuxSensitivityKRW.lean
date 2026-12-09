/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW

/-!
# Tests for `XorPeriodAndMuxSensitivityKRW`

Strict-`module` ordinary-`import` client tests verifying concrete non-vacuous instantiations of
every public theorem in `CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.XorPeriodAndMuxSensitivityKRW

open Finset Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication

/-- Concrete instantiation of `two_pow_two_pow_pred_le_card_xorComposeFn` on `d = 2, m = 2` and
`parity 4` (`2 ^ (2 ^ 2 - 1) = 8`). -/
example :
    8 ≤ #(univ.image fun g : BitString 2 → BitString 2 =>
      xorComposeFn (d := 2) (m := 2) (parity 4) g) := by
  have hf : ∃ x y : BitString 4, parity 4 x ≠ parity 4 y :=
    ⟨fun _ => false, fun i => decide (i = 0), by decide⟩
  simpa using two_pow_two_pow_pred_le_card_xorComposeFn (d := 2) (m := 2) (f := parity 4) hf

/-- Concrete sharpness witness at `m = 1` (`= 2`) and `m = 2` (`= 8`) for
`card_xorComposeFn_two_block_xor_firstBit`. -/
example :
    #(univ.image fun g : BitString 1 → BitString 1 =>
      xorComposeFn (d := 2) (m := 1)
        (fun w => BitString.block w (0 : Fin 2) ⟨0, by decide⟩ ^^
          BitString.block w (1 : Fin 2) ⟨0, by decide⟩) g) = 2 ∧
    #(univ.image fun g : BitString 2 → BitString 2 =>
      xorComposeFn (d := 2) (m := 2)
        (fun w => BitString.block w (0 : Fin 2) ⟨0, by decide⟩ ^^
          BitString.block w (1 : Fin 2) ⟨0, by decide⟩) g) = 8 :=
  ⟨card_xorComposeFn_two_block_xor_firstBit (m := 1) (by decide),
   card_xorComposeFn_two_block_xor_firstBit (m := 2) (by decide)⟩

/-- Concrete instantiation of `card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose` on
`f = parity 3`, `w = 0`, and `g = parity 3` (sensitivity `3`, `formulaSize (parity 3) = 10`,
giving `30 ≤ minLeafCount`), plus a non-surjective constant `g` boundary check. -/
example :
    (30 : ℕ∞) ≤ Protocol.minLeafCount (KWMuxCompose (parity 3) 3) Set.univ Set.univ ∧
    ((#{i : Fin 3 | parity 3 (Function.update (fun _ => false) i (!false)) ≠
        parity 3 (fun _ => false)} * formulaSize (fun _ : BitString 3 => false) : ℕ) : ℕ∞) ≤
      Protocol.minLeafCount (KWMuxCompose (parity 3) 3) Set.univ Set.univ := by
  have hsens : #{i : Fin 3 | parity 3 (Function.update (fun _ => false) i true) ≠
      parity 3 (fun _ => false)} = 3 := by
    decide
  have hbd := card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose
    (parity 3) (fun _ => false) (parity 3)
  simp only [Bool.not_false, hsens, formulaSize_parity_three] at hbd
  exact ⟨by simpa using hbd,
    card_sensitive_mul_formulaSize_le_minLeafCount_kwMuxCompose
      (parity 3) (fun _ => false) (fun _ : BitString 3 => false)⟩

/-- Concrete strict leaf-size submultiplicativity witness combining `formulaSize_parity_three`
and `formulaSize_parity_nine_le`:
`formulaSize (parity 9) ≤ 88 < 100 = formulaSize (parity 3) ^ 2`. -/
example :
    formulaSize (parity 3) = 10 ∧
      formulaSize (parity 9) ≤ 88 ∧
      formulaSize (parity 9) < formulaSize (parity 3) ^ 2 := by
  have h3 := formulaSize_parity_three
  have h9 := formulaSize_parity_nine_le
  exact ⟨h3, h9, by rw [h3]; omega⟩

/-- Concrete instantiations of `two_pow_pred_le_minLeafCount_urXorFuncCompose` (`n = 4` and the
degenerate edge `n = 0`, where `Fin 0 ⊕ Fin 0` is empty so `minLeafCount = ⊤`) and
`ecomplexity_urXorFuncCompose_id_le` (`n = 4`). -/
example :
    (8 : ℕ∞) ≤ Protocol.minLeafCount (urXorFuncCompose 4 id) Set.univ Set.univ ∧
    (1 : ℕ∞) ≤ Protocol.minLeafCount (urXorFuncCompose 0 id) Set.univ Set.univ ∧
    Protocol.ecomplexity (urXorFuncCompose 4 id) Set.univ Set.univ ≤ (7 : ℕ∞) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using two_pow_pred_le_minLeafCount_urXorFuncCompose (n := 4) id
  · simpa using two_pow_pred_le_minLeafCount_urXorFuncCompose (n := 0) id
  · have h := ecomplexity_urXorFuncCompose_id_le (n := 4) (by decide)
    have h7 : 4 + Nat.clog 2 4 + 1 = 7 := by decide
    simpa only [h7, Nat.cast_ofNat] using h

end CslibFrontierTests.Computability.Communication.XorPeriodAndMuxSensitivityKRW
