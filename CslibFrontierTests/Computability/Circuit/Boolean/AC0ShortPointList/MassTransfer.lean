/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer
import Mathlib.Tactic.NormNum

/-!
# Tests for `AC0ShortPointList.MassTransfer`

Concrete instances exercising `cnfInd` and `abs_sum_mul_le_cnfMass_mul`.
-/

public section

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.MassTransfer

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AC0ShortPointList Cslib.Logic.PL

example (x : BitString 2) : cnfInd ([] : CNF (Fin 2)) x = 1 := by
  simp [cnfInd]

example : cnfInd ([[((0 : Fin 2), true)]] : CNF (Fin 2)) (fun _ => false) = 0 := by
  simp [cnfInd, CNF.eval, Clause.eval, Literal.eval]

example : cnfInd ([[((0 : Fin 2), true)]] : CNF (Fin 2)) (fun _ => true) = 1 := by
  simp [cnfInd, CNF.eval, Clause.eval, Literal.eval]

example (f : BitString 1 → ℝ) :
    |∑ x : BitString 1, (1 : ℝ) * f x| ≤ cnfMass 1 f * 2 :=
  abs_sum_mul_le_cnfMass_mul (by omega) (fun _ => 1) f fun H _ => by
    have hnn : 0 ≤ ∑ x : BitString 1, (1 : ℝ) * cnfInd H x :=
      Finset.sum_nonneg fun x _ => by simp only [one_mul, cnfInd]; split_ifs <;> norm_num
    rw [abs_of_nonneg hnn]
    calc ∑ x : BitString 1, (1 : ℝ) * cnfInd H x
        ≤ ∑ _x : BitString 1, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          simp only [one_mul, cnfInd]; split_ifs <;> norm_num
      _ = 2 := by simp

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.MassTransfer
