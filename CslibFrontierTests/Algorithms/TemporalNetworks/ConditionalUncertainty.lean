/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
meta import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Regression tests for `CSTNU.isControllable`

Executable `#guard` checks and theorem-level regressions covering:

* well-formed controllable and uncontrollable networks (`some true` and `some false`), scaled
  rational horizons (`CSTNU.isControllable_iff_scale`), and agreement with
  `CSTNU.isControllableDirect` (`CSTNU.isControllableDirect_eq`);
* the 5-vertex, 2-link `overlapZ` counterexample with non-empty `[0, 1]` intervals (`0 = lower`),
  which is dynamically controllable over `ℤ` at horizon `3` yet rejected as `none` by
  `CSTNU.isControllable` because `CSTNU.toConditional` requires `0 < lower`;
* the `invertedLinkCSTNU` counterexample (`upper < lower`), which has an empty situation set and is
  vacuously dynamically controllable for every horizon `h : ℤ` yet rejected as `none`;
* each remaining `CSTNU.WellFormed` failure mode (duplicate `obs`, duplicate `tgt`, and
  `obs p = tgt k`);
* tightness of the `0 < g` positivity hypothesis in `CSTNU.isControllable_eq_some_iff_scale` and
  `CSTNU.isControllable_iff_scale` (`g = 0` collapses an uncontrollable well-formed network into a
  controllable zero-duration network).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Algorithms.TemporalNetworks.ConditionalUncertainty

open Cslib.Algorithms.TemporalNetworks

/-- Well-formed 2-vertex, 0-proposition, 1-link network with link duration `[1, 2]` and deadline
`t(1) ≤ t(0) + 2` (`isControllable = some true`). -/
def deadlineControllable : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con x y _ := if x = 0 ∧ y = 1 then ((2 : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- Well-formed 2-vertex, 0-proposition, 1-link network with link duration `[1, 2]` and impossible
deadline `t(1) ≤ t(0) + 1` (`isControllable = some false`). -/
def deadlineUncontrollable : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con x y _ := if x = 0 ∧ y = 1 then ((1 : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- Well-formed 3-vertex, 1-proposition, 1-link network with proposition `0` observed at `0` and
branching constraint on vertex `2`. -/
def condControllable : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l :=
    if x = 1 ∧ y = 2 ∧ l 0 = some true then (0 : WithTop ℤ)
    else if x = 0 ∧ y = 2 ∧ l 0 = some false then (0 : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- 5-vertex, 0-proposition, 2-link network over `ℤ` with non-empty `[0, 1]` duration intervals
(`0 = lower < upper`, injective `obs`, injective `tgt`, `obs_ne_tgt`) that is dynamically
controllable at horizon `3` yet violates `0 < lower`. -/
def overlapZ : CSTNU (Fin 5) (Fin 0) (Fin 2) ℤ where
  zero := 4
  obs := Fin.elim0
  con x y _ :=
    if x = 2 ∧ y = 0 then (-1 : ℤ)
    else if x = 3 ∧ y = 2 then (1 : ℤ)
    else ⊤
  act := ![1, 0]
  tgt := ![2, 3]
  lower := ![0, 0]
  upper := ![1, 1]

/-- 2-vertex, 0-proposition, 1-link network with inverted bounds `lower = 3 > 1 = upper`. -/
def invertedLinkCSTNU : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con _ _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![3]
  upper := ![1]

/-- Ill-formed network where two distinct propositions share observation vertex `1`. -/
def dupObsCSTNU : CSTNU (Fin 2) (Fin 2) (Fin 0) ℤ where
  zero := 0
  obs := ![1, 1]
  con _ _ _ := ⊤
  act := Fin.elim0
  tgt := Fin.elim0
  lower := Fin.elim0
  upper := Fin.elim0

/-- Ill-formed network where two distinct contingent links share target vertex `1`. -/
def dupTgtCSTNU : CSTNU (Fin 2) (Fin 0) (Fin 2) ℤ where
  zero := 0
  obs := Fin.elim0
  con _ _ _ := ⊤
  act := ![0, 0]
  tgt := ![1, 1]
  lower := ![1, 1]
  upper := ![2, 2]

/-- Ill-formed network where proposition `0` is observed at contingent target vertex `1`. -/
def obsEqTgtCSTNU : CSTNU (Fin 2) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![1]
  con _ _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

#guard deadlineControllable.isControllable == some true
#guard deadlineControllable.isControllableDirect == true
#guard deadlineUncontrollable.isControllable == some false
#guard deadlineUncontrollable.isControllableDirect == false
#guard condControllable.isControllable == some true

#guard overlapZ.isControllable == none
#guard invertedLinkCSTNU.isControllable == none
#guard dupObsCSTNU.isControllable == none
#guard dupTgtCSTNU.isControllable == none
#guard obsEqTgtCSTNU.isControllable == none

private theorem deadlineControllable_wellFormed : deadlineControllable.WellFormed :=
  ⟨⟨fun _ => by simp [deadlineControllable], fun _ => by simp [deadlineControllable],
    fun _ _ _ => Subsingleton.elim _ _⟩, fun p => p.elim0, fun p => p.elim0⟩

private theorem deadlineUncontrollable_wellFormed : deadlineUncontrollable.WellFormed :=
  ⟨⟨fun _ => by simp [deadlineUncontrollable], fun _ => by simp [deadlineUncontrollable],
    fun _ _ _ => Subsingleton.elim _ _⟩, fun p => p.elim0, fun p => p.elim0⟩

/-- `deadlineControllable` is accepted with `some true`, agrees with `isControllableDirect`, and
remains dynamically controllable over `ℚ` when scaled by `1 / 2`. -/
theorem deadlineControllable_spec :
    deadlineControllable.WellFormed ∧
    deadlineControllable.isControllable = some true ∧
    deadlineControllable.isControllable = some deadlineControllable.isControllableDirect ∧
    ∃ h : ℚ, (deadlineControllable.scale (1 / 2 : ℚ)).IsDynamicallyControllable h := by
  have hw := deadlineControllable_wellFormed
  have hctrl : deadlineControllable.IsDynamicallyControllable 2 := by
    refine ⟨fun ω => ⟨fun _ => ![0, ω 0], fun _ => Fin.elim0⟩,
      ⟨fun ω hω => ⟨fun _ => rfl, fun _ x => ?_, fun _ x => ?_, fun _ x y _ _ => ?_⟩,
        fun _ _ _ k => by fin_cases k; simp [deadlineControllable]⟩,
      ⟨fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0, fun _ _ _ _ _ _ x hx _ _ => ?_⟩⟩
    · fin_cases x
      · exact le_rfl
      · simpa [deadlineControllable] using (zero_lt_one.trans_le (hω 0).1).le
    · fin_cases x
      · simp
      · simpa [deadlineControllable] using (hω 0).2
    · fin_cases x <;> fin_cases y
      · simp [deadlineControllable]
      · simpa [deadlineControllable] using WithTop.coe_le_coe.mpr (hω 0).2
      · simp [deadlineControllable]
      · simp [deadlineControllable]
    · fin_cases x
      · exact ⟨rfl, by simp [CSTN.pos]⟩
      · exact (hx ⟨0, rfl⟩).elim
  have his : deadlineControllable.isControllable = some true :=
    CSTNU.isControllable_iff.mpr ⟨hw, 2, hctrl⟩
  exact ⟨hw, his, CSTNU.isControllableDirect_eq hw,
    ((CSTNU.isControllable_iff_scale (by norm_num : (0 : ℚ) < 1 / 2)).mp his).2⟩

/-- `deadlineUncontrollable` is well-formed and has no dynamic strategy, so `isControllable`
returns `some false`. -/
theorem deadlineUncontrollable_spec :
    deadlineUncontrollable.WellFormed ∧
    deadlineUncontrollable.isControllable = some false ∧
    deadlineUncontrollable.isControllable = some deadlineUncontrollable.isControllableDirect := by
  have hw := deadlineUncontrollable_wellFormed
  have hnot : ¬ ∃ h, deadlineUncontrollable.IsDynamicallyControllable h := by
    rintro ⟨h, σ, hv, _⟩
    have hω : (fun _ : Fin 1 => (2 : ℤ)) ∈ {ω | deadlineUncontrollable.links.IsSituation ω} :=
      fun k => by fin_cases k; decide
    have hf : (σ fun _ => 2).time Fin.elim0 1 = (σ fun _ => 2).time Fin.elim0 0 + 2 := by
      simpa [deadlineUncontrollable] using hv.follows _ hω Fin.elim0 0
    have hm : (σ fun _ => 2).time Fin.elim0 1 ≤ (σ fun _ => 2).time Fin.elim0 0 + 1 :=
      WithTop.coe_le_coe.mp (by
        simpa [deadlineUncontrollable] using
          (hv.viable _ hω).meets Fin.elim0 0 1 (fun _ => none) fun p => p.elim0)
    omega
  exact ⟨hw,
    CSTNU.isControllable_eq_some_iff.mpr ⟨hw, by simpa using hnot⟩,
    CSTNU.isControllableDirect_eq hw⟩

/-- Boundary witness showing `0 < g` in `CSTNU.isControllable_eq_some_iff_scale` and
`CSTNU.isControllable_iff_scale` cannot be weakened to `0 ≤ g`: scaling `deadlineUncontrollable`
by `g = 0` collapses all bounds and durations to `0`, making the scaled network controllable at
horizon `0` even though `deadlineUncontrollable.isControllable = some false`. -/
theorem scale_zero_controllable_despite_some_false :
    deadlineUncontrollable.isControllable = some false ∧
    (deadlineUncontrollable.scale (0 : ℤ)).IsDynamicallyControllable 0 := by
  refine ⟨deadlineUncontrollable_spec.2.1, fun _ => ⟨fun _ _ => 0, fun _ => Fin.elim0⟩,
    ⟨fun _ _ => ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ x y _ _ => ?_⟩,
      fun ω hω _ k => ?_⟩,
    ⟨fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0,
      fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, by simp [CSTN.pos]⟩⟩⟩
  · fin_cases x <;> fin_cases y <;> simp [CSTNU.scale, CSTN.scale, deadlineUncontrollable]
  · have hk := hω k
    fin_cases k
    dsimp [CSTNU.links, STNU.IsSituation, CSTNU.scale, deadlineUncontrollable] at hk ⊢
    omega

private theorem overlapZ_viable :
    let start (ω : Fin 2 → ℤ) : ℤ := if ω 0 = 0 ∧ ω 1 = 0 then 0 else 1
    let σ (ω : Fin 2 → ℤ) : CSTN.Strategy (Fin 5) (Fin 0) ℤ :=
      ⟨fun _ => ![start ω, 1 + ω 1, 1 + ω 1 + ω 0, start ω + ω 1, 0], fun _ => Fin.elim0⟩
    overlapZ.IsViableOn 3 {ω | overlapZ.links.IsSituation ω} σ := by
  intro start σ
  have hω01 : ∀ ω ∈ {ω | overlapZ.links.IsSituation ω},
      (ω 0 = 0 ∨ ω 0 = 1) ∧ (ω 1 = 0 ∨ ω 1 = 1) := fun ω hω => by
    have h0 := hω 0
    have h1 := hω 1
    dsimp [CSTNU.links, STNU.IsSituation, overlapZ] at h0 h1
    omega
  refine ⟨fun ω hω => ?_, fun ω _ _ k => by fin_cases k <;> simp [σ, overlapZ]⟩
  obtain ⟨h0, h1⟩ := hω01 ω hω
  refine ⟨fun _ => rfl, fun _ x => ?_, fun _ x => ?_, fun _ x y _ _ => ?_⟩
  · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases x <;>
      simp [σ, start, h0, h1]
  · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases x <;>
      simp [σ, start, h0, h1]
  · by_cases h20 : x = 2 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h20
      simp only [overlapZ, and_self, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (by
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [σ, start, h0, h1])
    · by_cases h32 : x = 3 ∧ y = 2
      · obtain ⟨rfl, rfl⟩ := h32
        simp only [overlapZ, show ¬((3 : Fin 5) = 2 ∧ (2 : Fin 5) = 0) by decide,
          ↓reduceIte, and_self]
        exact WithTop.coe_le_coe.mpr (by
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [σ, start, h0, h1])
      · simp [overlapZ, h20, h32]

/-- `overlapZ` (`0 = lower < upper`) has a non-empty situation set and is dynamically controllable
over `ℤ` within horizon `3`, yet is rejected with `isControllable = none` because `0 < lower`
fails. -/
theorem overlapZ_controllable_yet_rejected_none :
    ((![0, 0] : Fin 2 → ℤ) ∈ {ω | overlapZ.links.IsSituation ω}) ∧
    overlapZ.IsDynamicallyControllable 3 ∧
    ¬ overlapZ.WellFormed ∧
    overlapZ.isControllable = none := by
  have hnotwf : ¬ overlapZ.WellFormed := fun h => by
    have := h.lower_pos 0
    simp [overlapZ] at this
  refine ⟨fun k => by fin_cases k <;> decide, ?_, hnotwf,
    CSTNU.isControllable_eq_none_iff.mpr hnotwf⟩
  let start (ω : Fin 2 → ℤ) : ℤ := if ω 0 = 0 ∧ ω 1 = 0 then 0 else 1
  let σ (ω : Fin 2 → ℤ) : CSTN.Strategy (Fin 5) (Fin 0) ℤ :=
    ⟨fun _ => ![start ω, 1 + ω 1, 1 + ω 1 + ω 0, start ω + ω 1, 0], fun _ => Fin.elim0⟩
  refine ⟨σ, overlapZ_viable, ⟨fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0, ?_⟩⟩
  intro s₁ s₂ ω₁ _ ω₂ _ x hx _ hlink
  refine ⟨?_, by simp [CSTN.pos]⟩
  have hmem (k : Fin 2) (d : ℤ) := Set.ext_iff.mp hlink (k, d)
  simp only [STNU.history, Set.mem_ofPred_eq, STNU.Reaction.seen_instantaneous,
    overlapZ] at hmem
  fin_cases x
  · by_cases hc1 : ω₁ 0 = 0 ∧ ω₁ 1 = 0 <;> by_cases hc2 : ω₂ 0 = 0 ∧ ω₂ 1 = 0
    · simp [σ, start, hc1, hc2]
    · have h0 := (hmem 1 0).mp (by simp [σ, start, hc1])
      have h21 : ω₂ 1 = 0 := by simpa [σ] using h0.2
      have h20 : ω₂ 0 ≠ 0 := fun h => hc2 ⟨h, h21⟩
      have hle : (1 : ℤ) ≤ 0 := by simpa [σ, start, hc1, h20, h21] using h0.1
      omega
    · have h10 : ω₁ 0 = 0 := by
        simpa [σ] using ((hmem 0 0).mpr (by simp [σ, start, hc1, hc2])).2
      have h11 : ω₁ 1 = 0 := by
        simpa [σ] using ((hmem 1 0).mpr (by simp [σ, start, hc1, hc2])).2
      exact (hc1 ⟨h10, h11⟩).elim
    · simp [σ, start, hc1, hc2]
  · have hle1 : (σ ω₁).time s₁ 3 ≤ (σ ω₁).time s₁ 1 := by
      dsimp [σ, start]; split_ifs <;> omega
    have h21 : ω₂ 1 = ω₁ 1 := by simpa [σ] using ((hmem 1 (ω₁ 1)).mp ⟨hle1, by simp [σ]⟩).2
    simp [σ, h21]
  · exact (hx ⟨0, rfl⟩).elim
  · exact (hx ⟨1, rfl⟩).elim
  · rfl

/-- `invertedLinkCSTNU` (`upper < lower`) is vacuously dynamically controllable for every horizon
`h : ℤ`, yet is rejected with `isControllable = none` rather than misclassified as `some false`. -/
theorem invertedLink_vacuously_controllable_yet_rejected_none :
    (∀ h : ℤ, invertedLinkCSTNU.IsDynamicallyControllable h) ∧
    ¬ invertedLinkCSTNU.WellFormed ∧
    invertedLinkCSTNU.isControllable = none := by
  have hempty : ∀ ω : Fin 1 → ℤ, ¬ invertedLinkCSTNU.links.IsSituation ω := fun ω hω => by
    have h0 := hω 0
    dsimp [CSTNU.links, invertedLinkCSTNU] at h0
    omega
  have hnotwf : ¬ invertedLinkCSTNU.WellFormed := fun h => by
    have := h.lower_le_upper 0
    simp [invertedLinkCSTNU] at this
  refine ⟨fun h => ⟨fun _ => ⟨fun _ _ => 0, fun _ => Fin.elim0⟩,
    ⟨fun ω hω => (hempty ω hω).elim, fun ω hω => (hempty ω hω).elim⟩,
    ⟨fun ω hω => (hempty ω hω).elim, fun ω hω => (hempty ω hω).elim,
      fun _ _ ω hω => (hempty ω hω).elim⟩⟩,
    hnotwf, CSTNU.isControllable_eq_none_iff.mpr hnotwf⟩

/-- Remaining ill-formedness modes (duplicate `obs`, duplicate `tgt`, and `obs p = tgt k`) all
evaluate to `isControllable = none`. -/
theorem remaining_illFormed_modes_rejected_none :
    dupObsCSTNU.isControllable = none ∧
    dupTgtCSTNU.isControllable = none ∧
    obsEqTgtCSTNU.isControllable = none := by
  refine ⟨CSTNU.isControllable_eq_none_iff.mpr fun h => ?_,
    CSTNU.isControllable_eq_none_iff.mpr fun h => ?_,
    CSTNU.isControllable_eq_none_iff.mpr fun h => ?_⟩
  · exact absurd (@h.obs_injective 0 1 rfl) (by decide)
  · exact absurd (@h.tgt_injective 0 1 rfl) (by decide)
  · exact h.obs_ne_tgt 0 0 rfl

end CslibFrontierTests.Algorithms.TemporalNetworks.ConditionalUncertainty
