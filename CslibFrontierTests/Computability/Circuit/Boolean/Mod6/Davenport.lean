/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.Mod6.Davenport
import Mathlib.Data.Fin.VecNotation

/-!
# Client tests for `CslibFrontier.Computability.Circuit.Boolean.Mod6.Davenport`

Direct computational witnesses (`decide`) exercising `evalAnd6SubsetMod2Mod6`, `shiftedSubsetMod6`,
`WeightedModGate.eval`, Davenport zero-sum witnesses in `ZMod 6`, shifted `modGate` evaluation for
`k < m`, and the period-6 obstruction for symmetric `MOD_2 ∘ MOD_6` circuits.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Mod6.Davenport

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Mod6

/-- Direct computational evaluation of the `29`-gate `MOD_2 ∘ MOD_6` circuit on all-`true`,
5-`true`/1-`false`, and all-`false` inputs (without rewriting via
`eval_and6SubsetMod2Mod6_eq_and`). -/
example : evalAnd6SubsetMod2Mod6 (fun _ => true) = true := by decide

example : evalAnd6SubsetMod2Mod6 ![true, true, true, true, true, false] = false := by decide

example : evalAnd6SubsetMod2Mod6 (fun _ => false) = false := by decide

/-- Direct evaluation of `shiftedSubsetMod6` on full-mask inputs with shift `2`: weight `6 + 2 = 8`
is nonzero mod `6`, while weight `4 + 2 = 6` vanishes mod `6`. -/
example : shiftedSubsetMod6 (fun _ => true) 2 (fun _ => true) = true := by decide

example : shiftedSubsetMod6 (fun _ => true) 2 ![true, true, true, true, false, false] = false := by
  decide

/-- Direct evaluation of `WeightedModGate.eval` vs canonical `modGate 6 6` on weight-2 (`true`)
and weight-6 (`false`) inputs. -/
example :
    (WeightedModGate.mk (fun _ : Fin 6 => (1 : ZMod 6))
      (Finset.univ.filter fun r : ZMod 6 => r ≠ 0)).eval ![true, false, true, false, false, false] =
      true ∧
    modGate 6 6 ![true, false, true, false, false, false] = true := by
  decide

example :
    (WeightedModGate.mk (fun _ : Fin 6 => (1 : ZMod 6))
      (Finset.univ.filter fun r : ZMod 6 => r ≠ 0)).eval (fun _ => true) = false ∧
    modGate 6 6 (fun _ => true) = false := by
  decide

/-- Concrete Davenport zero-sum subset witness in `ZMod 6` (`1 + 5 = 0` at indices `{0, 3}`) and
sharpness witness that the 5-element all-ones tuple has no nonempty zero-sum subset mod `6`. -/
example :
    let w : Fin 6 → ZMod 6 := ![1, 2, 4, 5, 1, 2]
    ({0, 3} : Finset (Fin 6)).Nonempty ∧ ∑ i ∈ ({0, 3} : Finset (Fin 6)), w i = 0 := by
  decide

example : ∀ S : Finset (Fin 5), S.Nonempty → ∑ _i ∈ S, (1 : ZMod 6) ≠ 0 := by decide

/-- Direct computational check of the shifted `modGate` `AND_k` witness at `k = 5 < 6` (both
accepting and rejecting inputs) and the empty-input boundary `k = 0 < 1`. -/
example :
    (!modGate 6 (5 + (6 - 5)) (Fin.append (fun _ : Fin 5 => true) (fun _ => true))) = true ∧
    (!modGate 6 (5 + (6 - 5))
      (Fin.append ![true, true, true, true, false] (fun _ => true))) = false ∧
    (!modGate 1 (0 + (1 - 0)) (Fin.append (fun _ : Fin 0 => true) (fun _ => true))) = true := by
  decide

/-- Concrete period-6 evaluation witness: the symmetric `MOD_2 ∘ MOD_6` circuit with shifts
`[0, 1, 2]` evaluates to `false` on both `0^6` and `1^6`, hence disagrees with `AND_6` on `1^6`. -/
example :
    let eval (x : BitString 6) : Bool :=
      ([0, 1, 2] : List ℕ).foldl
        (fun acc c => acc ^^ decide ((BitString.weight x + c) % 6 ≠ 0)) false
    eval (fun _ => false) = false ∧ eval (fun _ => true) = false := by
  decide

end CslibFrontierTests.Computability.Circuit.Boolean.Mod6.Davenport
