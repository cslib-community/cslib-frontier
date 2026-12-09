/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.LucasSmolenskyMartingale
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity tests for `LucasSmolenskyMartingale`

Concrete finite witnesses instantiating `lucasModPrPoly_totalDegree_le`, `lucasModPrPoly_eval`
(bridged to canonical `Cslib.Circuits.Boolean.modGate`), `smolenskyPot_martingale_step`, and the
sharp `(1 / p) ^ ℓ * |A₀|` bound in `smolensky_multi_round_shrinkage`, plus axiom checks.
-/

open scoped BigOperators

namespace CslibFrontierTests.Computability.Circuit.Boolean.LucasSmolenskyMartingale

open Cslib Cslib.BitString Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LucasSmolenskyMartingale

/-- Concrete Lucas `MOD_4` (`ZMod 2`) and `MOD_9` (`ZMod 3`) evaluations bridged to `modGate`,
plus a concrete `ZMod 3` Smolensky martingale step. -/
example :
    (lucasModPrPoly 2 2 4).totalDegree ≤ 3 ∧
    MvPolynomial.eval (fun v => bitVal (ZMod 2) ((![true, true, true, true] : BitString 4) v))
      (lucasModPrPoly 2 2 4) = (1 : ZMod 2) ∧
    MvPolynomial.eval (fun v => bitVal (ZMod 2) ((![true, true, false, false] : BitString 4) v))
      (lucasModPrPoly 2 2 4) = (0 : ZMod 2) ∧
    (lucasModPrPoly 3 2 3).totalDegree ≤ 8 ∧
    MvPolynomial.eval (fun v => bitVal (ZMod 3) ((![false, false, false] : BitString 3) v))
      (lucasModPrPoly 3 2 3) = (1 : ZMod 3) ∧
    MvPolynomial.eval (fun v => bitVal (ZMod 3) ((![true, true, true] : BitString 3) v))
      (lucasModPrPoly 3 2 3) = (0 : ZMod 3) ∧
    ((1 : ℚ) / 3) *
      ∑ a : ZMod 3, smolenskyPot 3 (fun x : Fin 2 => if x = 0 then ![1, 2] else ![2, 1])
        (Finset.univ : Finset (Fin 2)) 1 (Function.update ![0, 0] 0 a) =
      smolenskyPot 3 (fun x : Fin 2 => if x = 0 then ![1, 2] else ![2, 1])
        (Finset.univ : Finset (Fin 2)) 0 ![0, 0] := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨lucasModPrPoly_totalDegree_le 2 4, ?_, ?_,
    lucasModPrPoly_totalDegree_le 2 3, ?_, ?_, ?_⟩
  · rw [lucasModPrPoly_eval,
      (by decide : modGate (2 ^ 2) 4 ![true, true, true, true] = false)]; rfl
  · rw [lucasModPrPoly_eval,
      (by decide : modGate (2 ^ 2) 4 ![true, true, false, false] = true)]; rfl
  · rw [lucasModPrPoly_eval,
      (by decide : modGate (3 ^ 2) 3 ![false, false, false] = false)]; rfl
  · rw [lucasModPrPoly_eval,
      (by decide : modGate (3 ^ 2) 3 ![true, true, true] = true)]; rfl
  · have hsm := smolenskyPot_martingale_step 3
      (fun x : Fin 2 => if x = 0 then ![1, 2] else ![2, 1])
      (Finset.univ : Finset (Fin 2)) (0 : Fin 2) ![0, 0]
    have hc3 : ((1 : ℚ) / ((3 : ℕ) : ℚ)) = (1 : ℚ) / 3 := by norm_num
    change ((1 : ℚ) / ((3 : ℕ) : ℚ)) * _ = _ at hsm
    rw [hc3] at hsm
    exact hsm

/-- Non-vacuous multi-point witness for the sharp `(1 / 3) ^ 2` Smolensky shrinkage over `ZMod 3`
(with 4 distinct active inputs in `Fin 4`, so `((1 / 3)^2) * 4 < 1` forces zero false zeros). -/
example :
    ∃ forms : Fin 2 → Fin 2 → ZMod 3,
      smolenskyOrApprox forms (fun _ => 0) = 0 ∧
      ((Finset.univ : Finset (Fin 4)).filter
        (fun x => smolenskyOrApprox forms
          (fun i : Fin 2 => if i = 0 then (x.val + 1 : ZMod 3) else (1 : ZMod 3)) ≠ 1)).card =
        0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let u : Fin 4 → Fin 2 → ZMod 3 :=
    fun x i => if i = 0 then (x.val + 1 : ZMod 3) else (1 : ZMod 3)
  obtain ⟨forms, h0, hle⟩ := smolensky_multi_round_shrinkage 3 u (Finset.univ : Finset (Fin 4))
    (fun _ _ => ⟨1, by simp [u]⟩) 2
  refine ⟨forms, h0, ?_⟩
  have hcard4 : ((Finset.univ : Finset (Fin 4)).card : ℚ) = 4 := by simp
  rw [hcard4] at hle
  have hlt1 : (((Finset.univ : Finset (Fin 4)).filter
      (fun x => smolenskyOrApprox forms (u x) ≠ 1)).card : ℚ) < 1 := by
    have : ((1 : ℚ) / (3 : ℚ)) ^ 2 * 4 < 1 := by norm_num
    exact lt_of_le_of_lt hle this
  have hnat : ((Finset.univ : Finset (Fin 4)).filter
      (fun x => smolenskyOrApprox forms (u x) ≠ 1)).card < 1 := by
    exact_mod_cast hlt1
  change ((Finset.univ : Finset (Fin 4)).filter
      (fun x => smolenskyOrApprox forms (u x) ≠ 1)).card = 0
  omega

/-- info: 'Cslib.Circuits.Boolean.LucasSmolenskyMartingale.lucasModPrPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.LucasSmolenskyMartingale.lucasModPrPoly_eval

/-- info: 'Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolensky_multi_round_shrinkage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Circuits.Boolean.LucasSmolenskyMartingale.smolensky_multi_round_shrinkage

end CslibFrontierTests.Computability.Circuit.Boolean.LucasSmolenskyMartingale
