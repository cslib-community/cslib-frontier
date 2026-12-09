/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.AdaptiveDummyAdversaryConcrete
import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAdaptiveDummyAdversary

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ## Concrete `1`-party adversaries over `staticVsAdaptReal` / `staticVsAdaptIdeal` -/

private abbrev NetQ1 : Type := AdaptiveNetQ 1 Unit Unit

private abbrev NetR1 : Type := AdaptiveNetR Unit Unit Bool

private abbrev dummy1 : AdaptiveAdversary 1 Unit Unit Unit Unit Bool NetQ1 NetR1 :=
  adaptiveDummyAdversary (fun _ => ∅) Unit Unit

private abbrev dummy1Corrupt0 : AdaptiveAdversary 1 Unit Unit Unit Unit Bool NetQ1 NetR1 :=
  adaptiveDummyAdversary (fun _ => {0}) Unit Unit

/-- A simulator answering every query locally, without any call. -/
private def nullSim : AdaptiveAdversary 1 Unit Unit Unit Unit Bool NetQ1 NetR1 where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .party _ _, s => pure (.party none, s)
      | .corrupt _, s => pure (.corrupt none, s)
      | .net _, s => pure (.net (), s) }

/-- A pre-corrupting zero-call simulator whose initial state already marks party `0` corrupt. -/
private def preCorruptNullSim : AdaptiveAdversary 1 Unit Unit Unit Unit Bool NetQ1 NetR1 :=
  { nullSim with initial := fun _ => {0} }

private theorem nullSim_isBounded (κ : ℕ) : (nullSim.machine κ).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure () 0, fun q _ => ?_⟩
  cases q <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem preCorruptNullSim_isBounded (κ : ℕ) :
    (preCorruptNullSim.machine κ).IsBounded 0 :=
  nullSim_isBounded κ

private instance : Nonempty NetQ1 := ⟨.corrupt 0⟩

private theorem dummy1_isBounded (κ : ℕ) : (dummy1.machine κ).IsBounded 1 :=
  (adaptiveDummyAdversary_isBounded_iff _ κ 1).mpr le_rfl

/-! ## Exact budgets -/

/-- The dummy adversary has exact budget `1`; stacking it on itself costs exactly
`adaptiveCompSimBound 1 1 = 2 < 3 = ucCompSimBound 1 1` calls, and absorbing it into the `3`-call
corruption probe costs `adaptiveAbsorbBound 3 1 = 4 < 11 = ucAbsorbBound 3 1` calls. -/
private theorem budgets_dummy1 (κ : ℕ) (z : List Bool) :
    ¬ (dummy1.machine κ).IsBounded 0 ∧
      ((compAdaptiveSim dummy1 dummy1).machine κ).IsBounded 2 ∧
      adaptiveCompSimBound 1 1 = 2 ∧ ucCompSimBound 1 1 = 3 ∧
      adaptiveCompSimBound 1 1 < ucCompSimBound 1 1 ∧
      OracleComp.IsQueryBounded
        (absorbAdaptiveAdversary dummy1 (corruptProbeEnv 0 Unit Unit Bool) κ z) 4 ∧
      adaptiveAbsorbBound 3 1 = 4 ∧ ucAbsorbBound 3 1 = 11 ∧
      adaptiveAbsorbBound 3 1 < ucAbsorbBound 3 1 :=
  ⟨fun h => absurd ((adaptiveDummyAdversary_isBounded_iff _ κ 0).mp h) (by decide),
    compAdaptiveSim_isBounded (dummy1_isBounded κ) (dummy1_isBounded κ),
    rfl, rfl, (adaptiveCompSimBound_lt_ucCompSimBound_iff 1 1).mpr (by decide),
    absorbAdaptiveAdversary_isQueryBounded (dummy1_isBounded κ)
      (corruptProbeEnv_isQueryBounded _ κ z),
    rfl, rfl, adaptiveAbsorbBound_lt_ucAbsorbBound 3 1⟩

/-- With a zero-call simulator, `adaptiveCompSimBound 0 1 = 1 = ucCompSimBound 0 1` coincide,
while `adaptiveAbsorbBound 0 0 = 0 < 1 = ucAbsorbBound 0 0` remains strict. -/
private theorem budgets_nullSim (κ : ℕ) :
    ((compAdaptiveSim nullSim dummy1).machine κ).IsBounded 1 ∧
      adaptiveCompSimBound 0 1 = 1 ∧ ucCompSimBound 0 1 = 1 ∧
      ¬ adaptiveCompSimBound 0 1 < ucCompSimBound 0 1 ∧
      adaptiveCompSimBound 0 1 ≤ ucCompSimBound 0 1 ∧
      adaptiveAbsorbBound 0 0 = 0 ∧ ucAbsorbBound 0 0 = 1 ∧
      adaptiveAbsorbBound 0 0 < ucAbsorbBound 0 0 :=
  ⟨compAdaptiveSim_isBounded (nullSim_isBounded κ) (dummy1_isBounded κ),
    rfl, rfl,
    fun h => absurd ((adaptiveCompSimBound_lt_ucCompSimBound_iff 0 1).mp h) (by decide),
    adaptiveCompSimBound_le_ucCompSimBound 0 1,
    rfl, rfl, adaptiveAbsorbBound_lt_ucAbsorbBound 0 0⟩

/-- The exact budgets are attained: a `1`-call simulator below a `2`-call adversary needs
`adaptiveCompSimBound 1 2 = 3` calls, and a `2`-call adversary absorbed into a `3`-call environment
needs `adaptiveAbsorbBound 3 2 = 8` calls. -/
private theorem budgets_attained :
    (∃ (S_D : AdaptiveAdversary 1 Unit Unit Unit Unit Unit (AdaptiveNetQ 1 Unit Unit)
        (AdaptiveNetR Unit Unit Unit)) (A : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Unit),
      (∀ κ, (S_D.machine κ).IsBounded 1) ∧ (∀ κ, (A.machine κ).IsBounded 2) ∧
        ∀ κ, ¬ ((compAdaptiveSim S_D A).machine κ).IsBounded 2) ∧
    ∃ (A : AdaptiveAdversary 1 Unit Unit Unit Unit Unit Unit Unit)
      (Z : AdaptiveEnvironment 1 Unit Unit Unit Unit),
      (∀ κ, (A.machine κ).IsBounded 2) ∧ (∀ κ z, OracleComp.IsQueryBounded (Z κ z) 3) ∧
        ∀ κ z, ¬ OracleComp.IsQueryBounded (absorbAdaptiveAdversary A Z κ z) 7 := by
  obtain ⟨S_D, A, hS, hA, h⟩ := compAdaptiveSim_isBounded_sharp 1 2
  obtain ⟨A', Z, hA', hZ, h'⟩ := absorbAdaptiveAdversary_isQueryBounded_sharp 3 2
  exact ⟨⟨S_D, A, hS, hA, fun κ hb => absurd ((h κ 2).mp hb) (by decide)⟩,
    ⟨A', Z, hA', hZ, fun κ z hb => absurd ((h' κ z 7).mp hb) (by decide)⟩⟩

/-! ## The corruption probe and the minimal dummy-simulation budget -/

/-- The corruption probe accepts with probability `1` against `dummy1` in `.adaptive` mode, and
rejects with probability `1` in `.static` mode, when `0 ∈ C₀ κ`, and against both zero-call
simulators (including pre-corrupting `preCorruptNullSim`). -/
private theorem eval_corruptProbe_dummy1 (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive staticVsAdaptReal dummy1 (corruptProbeEnv 0 Unit Unit Bool) κ z).eval =
        PMF.pure true ∧
      (adaptiveExec .static staticVsAdaptReal dummy1
        (corruptProbeEnv 0 Unit Unit Bool) κ z).eval = PMF.pure false ∧
      (adaptiveExec .adaptive staticVsAdaptReal dummy1Corrupt0
        (corruptProbeEnv 0 Unit Unit Bool) κ z).eval = PMF.pure false ∧
      (adaptiveExec .adaptive staticVsAdaptIdeal nullSim
        (corruptProbeEnv 0 Unit Unit Bool) κ z).eval = PMF.pure false ∧
      (adaptiveExec .adaptive staticVsAdaptIdeal preCorruptNullSim
        (corruptProbeEnv 0 Unit Unit Bool) κ z).eval = PMF.pure false :=
  ⟨eval_adaptiveExec_dummy_corruptProbe .adaptive staticVsAdaptReal _ 0 κ z,
    eval_adaptiveExec_dummy_corruptProbe .static staticVsAdaptReal _ 0 κ z,
    eval_adaptiveExec_dummy_corruptProbe .adaptive staticVsAdaptReal _ 0 κ z,
    eval_adaptiveExec_corruptProbe_of_isBounded_zero .adaptive staticVsAdaptIdeal nullSim 0
      (nullSim_isBounded κ) z,
    eval_adaptiveExec_corruptProbe_of_isBounded_zero .adaptive staticVsAdaptIdeal preCorruptNullSim
      0 (preCorruptNullSim_isBounded κ) z⟩

/-- Exact advantages `1` (`.adaptive` with `0 ∉ C₀ κ`, even against pre-corrupting zero-call
simulators) and `0` (in `.static` mode or when `0 ∈ C₀ κ`) of the corruption probe. -/
private theorem advantage_corruptProbe (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .adaptive staticVsAdaptReal staticVsAdaptIdeal dummy1 nullSim
        (corruptProbeEnv 0 Unit Unit Bool) κ z = 1 ∧
      adaptiveAdvantage .adaptive staticVsAdaptReal staticVsAdaptIdeal dummy1 preCorruptNullSim
        (corruptProbeEnv 0 Unit Unit Bool) κ z = 1 ∧
      adaptiveAdvantage .static staticVsAdaptReal staticVsAdaptIdeal dummy1 nullSim
        (corruptProbeEnv 0 Unit Unit Bool) κ z = 0 ∧
      adaptiveAdvantage .adaptive staticVsAdaptReal staticVsAdaptIdeal dummy1Corrupt0 nullSim
        (corruptProbeEnv 0 Unit Unit Bool) κ z = 0 := by
  simp [adaptiveAdvantage_corruptProbe_of_isBounded_zero _ _ _ _ nullSim 0 (nullSim_isBounded κ),
    adaptiveAdvantage_corruptProbe_of_isBounded_zero _ _ _ _ preCorruptNullSim 0
      (preCorruptNullSim_isBounded κ)]

/-- No zero-call simulator achieves error `1 / 2` against the dummy adversary in `.adaptive`
mode, even for the identical protocol or a pre-corrupting zero-call simulator. -/
private theorem minimal_budget_dummy1 (κ : ℕ) :
    ¬ Game.IndistinguishableWithin (adaptiveWorld .adaptive staticVsAdaptReal dummy1)
        (adaptiveWorld .adaptive staticVsAdaptReal nullSim) AdaptiveEnvWithin
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin (adaptiveWorld .adaptive staticVsAdaptReal dummy1)
        (adaptiveWorld .adaptive staticVsAdaptIdeal preCorruptNullSim) AdaptiveEnvWithin
        (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_indistinguishableWithin_adaptiveDummy_of_isBounded_zero (Finset.notMem_empty 0)
      (nullSim_isBounded κ) (by norm_num),
    not_indistinguishableWithin_adaptiveDummy_of_isBounded_zero (Finset.notMem_empty 0)
      (preCorruptNullSim_isBounded κ) (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveDummyAdversary
