/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.Basic
import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.Simulations
import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.LowerBound

/-!
# Tests for Monotone Switching Networks (`mL ⊊ mNL`)

Concrete finite witnesses for monotone switching networks (series-parallel evaluation, directed
vs. reversed `s-t` path separation, and Potechin's finite lower bound).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Monotone.SwitchingNetwork

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Monotone

private def sampleSeriesParallel : MonotoneSwitchingNetwork 3 :=
  (MonotoneSwitchingNetwork.input 3 0).series
    ((MonotoneSwitchingNetwork.input 3 1).parallel (MonotoneSwitchingNetwork.input 3 2))

example : (MonotoneSwitchingNetwork.const 2 true).evalUndir ![false, false] = true ∧
    (MonotoneSwitchingNetwork.const 2 false).evalUndir ![true, true] = false ∧
    (MonotoneSwitchingNetwork.input 2 1).toDir.evalDir ![false, true] = true ∧
    sampleSeriesParallel.evalUndir ![true, false, true] = true ∧
    sampleSeriesParallel.evalUndir ![false, true, true] = false := by
  decide

private def path012 : BitString (3 * 3) := fun e => decide (e.val = 1 ∨ e.val = 5)
private def rev210 : BitString (3 * 3) := fun e => decide (e.val = 7 ∨ e.val = 3)

private theorem dirDist_path012_two : dirDistStConnectivity 3 2 path012 = true := by
  rw [dirDistStConnectivity_eq_true (by omega)]
  refine ⟨⟨1, by omega⟩, ⟨⟨0, by omega⟩, rfl, Or.inr ?_⟩, Or.inr ?_⟩ <;>
    · simp only [dirAdj, path012, decide_eq_true_eq]; decide

-- Distance-1 fails while distance-2 and directed switching network succeed on `0→1→2`,
-- whereas the reversed path `2→1→0` is rejected.
example : dirDistStConnectivity 3 1 path012 = false ∧
    (dirStConnSwitchingNetwork 3).evalDir path012 = true ∧
    dirStConnBitsLang.slice (3 * 3) path012 = true ∧
    (dirStConnSwitchingNetwork 3).evalDir rev210 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, dirDistStConnectivity_eq_true (by omega)]
    rintro ⟨w, hw0, hw2⟩
    change ⟨0, by omega⟩ = w at hw0; subst hw0
    rcases hw2 with h02 | hadj
    · exact absurd (congrArg Fin.val h02) (by decide)
    · simp only [dirAdj, path012, decide_eq_true_eq] at hadj; revert hadj; decide
  · rw [computes_dirStConnSwitchingNetwork]
    exact dirDistStConnectivity_imp_dirStConnectivity (k := 2) dirDist_path012_two
  · rw [slice_dirStConnBitsLang_sq (m := 3)]
    exact dirDistStConnectivity_imp_dirStConnectivity (k := 2) dirDist_path012_two
  · rw [computes_dirStConnSwitchingNetwork, Bool.eq_false_iff, ne_eq,
      dirStConnectivity_eq_true (by omega)]
    intro hreach
    rcases hreach.cases_head with h02 | ⟨w, hw, _⟩
    · exact absurd (congrArg Fin.val h02) (by decide)
    · simp only [dirAdj, rev210, decide_eq_true_eq] at hw; revert hw; fin_cases w <;> decide

example (N' : MonotoneSwitchingNetwork ((2 + 6 * 2 ^ 20) * (2 + 6 * 2 ^ 20)))
    (hN' : N'.UndirComputes (dirDistStConnectivity (2 + 6 * 2 ^ 20) 7)) : 23 ≤ N'.size := by
  have h := pow_le_size_undir_dirDistStConnectivity (r := 1) (m := 2 ^ 20)
    (N := 2 + 6 * 2 ^ 20) (k := 7) (by decide) (by decide) hN'
  have hnorm : 2 ^ 9 * 2 ^ 31 ≤ N'.size ^ 2 * 2 ^ 31 := by
    rw [show (2 ^ 20) ^ (1 + 1) = 2 ^ 9 * 2 ^ 31 by decide,
      show 2 ^ (3 * (1 + 2) ^ 2 + 4) = 2 ^ 31 by decide] at h
    exact h
  have hsq : 2 ^ 9 ≤ N'.size ^ 2 := Nat.le_of_mul_le_mul_right hnorm (by decide)
  by_contra hlt
  have hpow : N'.size ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

-- The empty input slice still represents the zero-vertex connectivity predicate.
example : dirStConnBitsLang.slice (0 * 0) = dirStConnectivity 0 :=
  slice_dirStConnBitsLang_sq (m := 0)

-- Empty layers impose no extra size constraint in the finite lower bound.
example (N' : MonotoneSwitchingNetwork (2 * 2))
    (hN' : N'.UndirComputes (dirDistStConnectivity 2 3)) :
    0 ^ (0 + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (0 + 2) ^ 2 + 4) :=
  pow_le_size_undir_dirDistStConnectivity (r := 0) (m := 0) (N := 2) (k := 3)
    (by decide) (by decide) hN'

example :
    (MonotoneSwitchingNetwork.ofFormula (.input (0 : Fin 1))).evalDir (fun _ => true) = true ∧
    (MonotoneSwitchingNetwork.ofFormula
      (.gate .and ![.input (0 : Fin 2), .input 1])).evalDir ![true, true] = true ∧
    (MonotoneSwitchingNetwork.ofFormula
      (.gate .and ![.input (0 : Fin 2), .input 1])).evalDir ![true, false] = false ∧
    (MonotoneSwitchingNetwork.ofFormula
      (.gate .or ![.input (0 : Fin 2), .input 1])).evalUndir ![false, true] = true ∧
    (MonotoneSwitchingNetwork.ofFormula
      (.gate .or ![.input (0 : Fin 2), .input 1])).evalUndir ![false, false] = false := by
  decide

end CslibFrontierTests.Computability.Circuit.Monotone.SwitchingNetwork
