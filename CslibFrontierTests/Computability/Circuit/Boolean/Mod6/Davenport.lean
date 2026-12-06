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

Concrete witnesses exercising the Davenport-constant bounds (`D(ℤ / m ℤ) = m`), the canonical
`modGate` bridge, single-gate impossibility for `AND_m` vs positive `k < m` contrast, the
period-`m` obstruction for symmetric `MOD_2 ∘ MOD_m` circuits, and the `29`-gate `MOD_2 ∘ MOD_6`
circuit for `AND_6`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Mod6.Davenport

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Mod6

/-- Exact `29`-gate count and positive/negative input witnesses for `evalAnd6SubsetMod2Mod6`. -/
example : and6SubsetGates.length = 29 := length_and6SubsetGates

example : evalAnd6SubsetMod2Mod6 (fun _ => true) = true := by
  rw [eval_and6SubsetMod2Mod6_eq_and]
  decide

example : evalAnd6SubsetMod2Mod6 ![true, true, true, true, true, false] = false := by
  rw [eval_and6SubsetMod2Mod6_eq_and]
  decide

/-- Bridge to canonical `modGate` on a concrete 6-bit input. -/
example :
    (WeightedModGate.mk (fun _ : Fin 6 => (1 : ZMod 6))
      (Finset.univ.filter fun r : ZMod 6 => r ≠ 0)).eval ![true, false, true, false, false, false] =
      modGate 6 6 ![true, false, true, false, false, false] :=
  weightedModGate_unit_eq_modGate _

/-- Davenport upper bound (`m = 6`) and sharp lower bound (`m - 1 = 5`). -/
example (w : Fin 6 → ZMod 6) : ∃ S : Finset (Fin 6), S.Nonempty ∧ ∑ i ∈ S, w i = 0 :=
  davenport_exists_zero_sum_subseq w

example : ∑ _i ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ZMod 6) ≠ 0 :=
  davenport_ones_no_zero_sum {0, 1, 2} (by decide)

/-- Single weighted `MOD_6` gate impossibility for `AND_6` (and `m = 1` boundary). -/
example (g : WeightedModGate 6 6) :
    ∃ x : BitString 6, g.eval x ≠ decide (∀ i : Fin 6, x i = true) :=
  no_single_weightedModGate_computes_and g

example (g : WeightedModGate 1 1) :
    ∃ x : BitString 1, g.eval x ≠ decide (∀ i : Fin 1, x i = true) :=
  no_single_weightedModGate_computes_and g

/-- Positive contrast for `k = 5 < 6` and empty-input boundary `k = 0 < 1`. -/
example (x : BitString 5) :
    (!modGate 6 (5 + (6 - 5)) (Fin.append x (fun _ => true))) =
      decide (∀ i : Fin 5, x i = true) :=
  single_shifted_modGate_computes_and (by decide) x

example (x : BitString 0) :
    (!modGate 1 (0 + (1 - 0)) (Fin.append x (fun _ => true))) =
      decide (∀ i : Fin 0, x i = true) :=
  single_shifted_modGate_computes_and (by decide) x

/-- Period-6 obstruction for symmetric `MOD_2 ∘ MOD_6` circuits. -/
example :
    let eval (x : BitString 6) : Bool :=
      ([0, 1, 2] : List ℕ).foldl
        (fun acc c => acc ^^ decide ((BitString.weight x + c) % 6 ≠ 0)) false
    eval (fun _ => false) = eval (fun _ => true) ∧
    ∃ x : BitString 6, eval x ≠ decide (∀ i : Fin 6, x i = true) :=
  symmetric_mod2_mod_period (m := 6) [0, 1, 2]

/-- Arithmetic characterization of `shiftedSubsetMod6`. -/
example (x : BitString 6) :
    shiftedSubsetMod6 (fun _ => true) 2 x =
      decide (((Finset.univ.filter fun i : Fin 6 => true = true ∧ x i = true).card + 2) % 6 ≠ 0) :=
  shiftedSubsetMod6_eq (fun _ => true) 2 x

end CslibFrontierTests.Computability.Circuit.Boolean.Mod6.Davenport
