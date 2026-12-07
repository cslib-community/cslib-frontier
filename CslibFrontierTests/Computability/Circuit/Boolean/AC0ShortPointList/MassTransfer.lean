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

Concrete instances exercising `cnfInd`, `cnfMass`, `abs_sum_mul_le_cnfMass_mul`,
`chukhin_vartheta_le_one`, `expect_cnfMass_restrict_le_one_of_le`, and
`exists_cnf_of_wire_depth_le`.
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

example : cnfMass 1 (fun _ : BitString 2 => (0 : ℝ)) = 0 :=
  cnfMass_zero

example : cnfMass 1 (cnfInd ([[((0 : Fin 2), true)]] : CNF (Fin 2))) ≤ 1 :=
  cnfMass_widthCNF_le_one fun c hc => by
    simp only [List.mem_singleton] at hc
    subst hc
    simp

example :
    (1 / 128 : ℝ) < 1 ∧
      ∑ j ∈ Finset.Ioc 1 2, ((2 : ℕ).choose j : ℝ) *
        (2 * (1 / 128 : ℝ) / (1 - (1 / 128 : ℝ))) ^ j ≤ 1 :=
  chukhin_vartheta_le_one (b := 1) (k := 2) (by omega) (by omega) (by norm_num) (by norm_num)

example :
    ∑ ρ : PartialAssignment (Fin 2),
        rpWeight (1 / 128 : ℝ) ρ *
          cnfMass 1 (cnfInd (CNF.restrictBy
            ([[((0 : Fin 2), true), ((1 : Fin 2), false)]] : CNF (Fin 2)) ρ)) ≤ 1 :=
  expect_cnfMass_restrict_le_one_of_le (b := 1) (k := 2) (by omega) (by omega)
    (by norm_num) (by norm_num) _ fun c hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      simp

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

example (p : Program Unbounded.signature 2 0) :
    ∃ (H : CNF (Fin 2)) (pol : Bool), (∀ c ∈ H, c.length ≤ 2) ∧
      ∀ y : BitString 2,
        p.trace Unbounded.interpretation (PartialAssignment.empty.fill y) (Wire.input 0) =
          (H.eval y != pol) :=
  exists_cnf_of_wire_depth_le (j := 0) (by omega) (fun k => k.elim0) (Wire.input 0) (by simp)

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.MassTransfer
