/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Mechanism.PaymentRepair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Payment repair: boundary cases and a sharp three-type example

Empty type spaces impose no constraints, including for negative radii. Length-zero paths
check endpoint intervals, and repeated self-loops detect infeasible positive edge weights.
The three-type example has initial maximal deviation gain one and optimal payment-change
radius one. Its two-edge path gives the lower certificate, while payments `(-1, 0, 1)` attain it.
The nine-type product has radius two even for arbitrary joint payments. A concrete allocation
rule on the corresponding three valuation vectors exercises the existing mechanism interface.
-/

namespace CslibFrontierTests.GameTheory.PaymentRepair

open Cslib.BoundedPotential

/-- Empty type spaces admit a vacuous repair even when the radius is negative. -/
example (w : Empty → Empty → ℝ) (p : Empty → ℝ) (δ : ℝ) :
    ∃ q : Empty → ℝ, (∀ a, |q a - p a| ≤ δ) ∧
      ∀ a b, w a b ≤ q b - q a := by
  apply exists_repair_iff_pathBound.mpr
  intro n v
  exact (v 0).elim

/-- The zero-length path rejects an inconsistent payment interval. -/
example : ¬ PathBound (fun _ _ : Unit => (0 : ℝ)) (fun _ => 1) (fun _ => 0) := by
  intro h
  have hz := h 0 (fun _ => ())
  norm_num [pathWeight] at hz

/-- A positive self-edge violates feasibility even inside a generous bounded interval. -/
example : ¬ PathBound (fun _ _ : Unit => (1 : ℝ)) (fun _ => 0) (fun _ => 10) := by
  intro h
  have hloop := h 11 (fun _ => ())
  norm_num [pathWeight] at hloop

private def threeGain (a b : Fin 3) : ℝ :=
  if a < b then 1 else if b < a then -2 else 0

private def threePayment : Fin 3 → ℝ := ![-1, 0, 1]

private theorem threeGain_self (a : Fin 3) : threeGain a a = 0 := by
  simp [threeGain]

private theorem threeGain_le_one (a b : Fin 3) : threeGain a b ≤ 1 := by
  unfold threeGain
  split_ifs <;> norm_num

/-- The baseline zero payments have maximal deviation gain exactly one. -/
example : (∀ a b, threeGain a b ≤ 1) ∧ threeGain 0 1 = 1 := by
  exact ⟨threeGain_le_one, by norm_num [threeGain]⟩

private theorem threePayment_feasible :
    ∀ a b, threeGain a b ≤ threePayment b - threePayment a := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [threeGain, threePayment]

private theorem threePayment_within_one : ∀ a, |threePayment a - 0| ≤ (1 : ℝ) := by
  intro a
  fin_cases a <;> norm_num [threePayment]

private theorem one_le_radius {q : Fin 3 → ℝ} {δ : ℝ}
    (hb : ∀ a, |q a - 0| ≤ δ) (he : ∀ a b, threeGain a b ≤ q b - q a) :
    1 ≤ δ := by
  have hpath := (exists_repair_iff_pathBound.mp ⟨q, hb, he⟩) 2 ![0, 1, 2]
  norm_num [pathWeight, Fin.sum_univ_two, threeGain] at hpath
  linarith

/-- No feasible payment change of radius strictly below one exists: the path `0 → 1 → 2`
has accumulated gain two and unchanged baseline endpoint payments. -/
example (δ : ℝ) (hδ : δ < 1) :
    ¬ ∃ q : Fin 3 → ℝ, (∀ a, |q a - 0| ≤ δ) ∧
      ∀ a b, threeGain a b ≤ q b - q a := by
  rintro ⟨q, hb, he⟩
  exact (not_le.mpr hδ) (one_le_radius hb he)

private theorem threePathBound :
    PathBound threeGain (fun _ => 0) (fun _ => 0 + 2 * (1 : ℝ)) :=
  exists_repair_iff_pathBound.mp
    ⟨threePayment, threePayment_within_one, threePayment_feasible⟩

/-- The radius-one witness and the two-edge lower certificate meet exactly. -/
private theorem threeRadius : repairRadius threeGain (fun _ => 0) = 1 := by
  exact le_antisymm (repairRadius_le threePayment_within_one threePayment_feasible)
    (one_le_radius threePathBound.repair_spec.1 threePathBound.repair_spec.2)

/-- The additive product has nine types and exact optimal radius two. -/
private theorem productRadius :
    repairRadius (fun x y : Fin 3 × Fin 3 => threeGain x.1 y.1 + threeGain x.2 y.2)
      (fun _ => 0) = 2 := by
  have h := repairRadius_prod threePathBound threePathBound threeGain_self threeGain_self
  simpa only [zero_add, threeRadius, one_add_one_eq_two] using h

/-- Joint payments may depend on both coordinates arbitrarily; this cannot reduce the radius
below the sum of the component radii. -/
example (δ : ℝ) (hδ : δ < 2) :
    ¬ ∃ q : Fin 3 × Fin 3 → ℝ, (∀ x, |q x - 0| ≤ δ) ∧
      ∀ x y, threeGain x.1 y.1 + threeGain x.2 y.2 ≤ q y - q x := by
  rintro ⟨q, hb, he⟩
  have hlower := repairRadius_le hb he
  rw [productRadius] at hlower
  exact (not_le.mpr hδ) hlower

/-- The zero-diagonal hypothesis matters: charging weight `-1` for holding a singleton
coordinate fixed cancels the positive gains and admits a zero-radius joint repair. -/
example : repairRadius threeGain (fun _ => 0) = 1 ∧
    ∃ q : Unit × Fin 3 → ℝ, (∀ x, |q x - 0| ≤ (0 : ℝ)) ∧
      ∀ x y, -1 + threeGain x.2 y.2 ≤ q y - q x := by
  refine ⟨threeRadius, fun _ => 0, fun _ => by norm_num, ?_⟩
  intro x y
  linarith [threeGain_le_one x.2 y.2]

private noncomputable def threeRule (b : Unit → Fin 3 → ℝ) : Fin 3 :=
  if b () 0 = 0 then 0 else if b () 1 = 0 then 1 else 2

private theorem threeRule_update (b : Unit → Fin 3 → ℝ) (a : Fin 3) :
    threeRule (Function.update b () (threeGain a)) = a := by
  fin_cases a <;> norm_num [threeRule, threeGain, Function.update_self]

/-- The bounded-path criterion constructs a globally defined DSIC payment rule on the existing
`Mechanism` model. The allocation recovers the three distinct valuation vectors, and every
on-domain payment lies in `[-1, 1]`. -/
example : ∃ p : (Unit → Fin 3 → ℝ) → Unit → ℝ,
    (⟨threeRule, p⟩ : Cslib.GameTheory.Mechanism Unit (Fin 3)).IsDSICOn
      (fun _ => Set.range threeGain) ∧
    ∀ i b, (∀ j, b j ∈ Set.range threeGain) → -1 ≤ p b i ∧ p b i ≤ 1 := by
  suffices h : ∃ p : (Unit → Fin 3 → ℝ) → Unit → ℝ,
      (⟨threeRule, p⟩ : Cslib.GameTheory.Mechanism Unit (Fin 3)).IsApproxDSICOn
        (fun _ => Set.range threeGain) 0 ∧
      ∀ i b, (∀ j, b j ∈ Set.range threeGain) → -1 ≤ p b i ∧ p b i ≤ 1 by
    obtain ⟨p, hp, hb⟩ := h
    exact ⟨p, Cslib.GameTheory.Mechanism.isApproxDSICOn_zero_iff.mp hp, hb⟩
  apply Cslib.GameTheory.Mechanism.exists_bounded_payment_iff.mpr
  intro i b _
  cases i
  apply exists_potential_iff_pathBound.mp
  refine ⟨fun v => threePayment (threeRule (Function.update b () v)), ?_, ?_⟩
  · rintro ⟨_, a, rfl⟩
    simpa only [threeRule_update, sub_zero] using abs_le.mp (threePayment_within_one a)
  · rintro ⟨_, a, rfl⟩ ⟨_, c, rfl⟩
    simpa only [Cslib.GameTheory.Mechanism.incentiveWeight, threeRule_update,
      threeGain_self, sub_zero] using threePayment_feasible a c

end CslibFrontierTests.GameTheory.PaymentRepair
