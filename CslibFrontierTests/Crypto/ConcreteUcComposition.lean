/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC Composition and Sharpness Tests

Checked finite instantiations exercising every public declaration of
`CslibFrontier/Crypto/Protocols/UC/CompositionConcrete.lean`:
- Pointwise `(κ, C)` budgets (`hybridSim_isBounded`, `absorbHybrid_isQueryBounded`,
  `compose_isBounded`) and `{Resource}`-polymorphic transfer closures (`absorbAdversaryGameTest`,
  `absorbHybridGameTest`, `composeDummyGame`, `compSim_indistinguishableWithin_of_transfer`,
  `compose_dummy_indistinguishableWithin_of_transfer`,
  `compose_indistinguishableWithin_of_transfer`, `compose_indistinguishableWithin`);
- Concrete transitivity, two-level nested hybrid replacement, modular composition, and
  bidirectional `Emulates*` bridges (`uc_emulatesDummyWithin_trans_game`,
  `uc_emulatesWithin_trans_game`, `compose_nested_dummy_indistinguishableWithin`,
  `compose_nested_indistinguishableWithin`, `compose_trans_dummy_indistinguishableWithin`,
  `compose_trans_indistinguishableWithin`, `compose_emulatesDummyWithin_of_game`,
  `compose_emulatesWithin_of_game`, `compose_emulates_of_game`,
  `emulatesDummyWithin_compose_to_game`, `emulatesWithin_compose_to_game`,
  `emulates_compose_to_game`);
- Exact concrete sharpness separations via `Game.IndistinguishableWithin.not_of_lt`:
  multiplicative error amplification (`k = 2, L = 1, c = 1 / 2`: `1 / 4 < 3 / 4`) and absorbed
  call-budget amplification (`k = 2`, `thresholdProto` vs `falseCountProto`: `0` vs `= 1`).
All declarations are `private` with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcComposition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

private abbrev NQ₁ := RoutedNetQ 1 Unit Unit
private abbrev NR₁ := RoutedNetR Bool Unit
private abbrev NQ₂ := RoutedNetQ 1 Unit (Unit ⊕ NQ₁)
private abbrev NR₂ := RoutedNetR Bool (Unit ⊕ NR₁)
private abbrev NQ₃ := RoutedNetQ 1 Unit (Unit ⊕ NQ₂)
private abbrev NR₃ := RoutedNetR Bool (Unit ⊕ NR₂)

private theorem thresholdProto_isBounded (k κ : ℕ) (C : Finset (Fin 1)) :
    (thresholdProto k κ C).IsBounded 1 := by
  dsimp only [thresholdProto]
  refine ⟨(OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le 1), fun q _ => ?_⟩
  rcases q with p | u <;> exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

private theorem bernStep_emulatesDummyWithin :
    EmulatesDummyWithin (bernStepProto 3) falseStepProto (Polynomial.C 1)
      (fun pZ κ => ((pZ.eval κ : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 3)) :=
  ⟨dummyAdversary 1 NQ₁ NR₁,
    fun κ C => by rw [Polynomial.eval_C]; exact Machine.isBounded_id _,
    fun C Z pZ hZ κ z => bernStepProto_dummy_indistinguishableWithin 3 κ (pZ.eval κ) ⟨C, Z, z⟩
      (hZ κ z)⟩

/-- Pointwise `(κ, C)` call-budget lemmas and `compose_indistinguishableWithin` on concrete
`orRepeatHybrid 2` + `thresholdProto 10` and `bernStepProto 3`. -/
private theorem concrete_budgets_and_compose_test (κ : ℕ) :
    (orRepeatHybrid 2 κ ∅).IsBounded 2 ∧
      ((hybridSim (In := Unit) (Out := Bool) (NetQ := Unit) (NetR := Unit)
        (dummyAdversary 1 NQ₁ NR₁)) κ ∅).IsBounded 2 ∧
      OracleComp.IsQueryBounded
        (absorbHybrid ∅ (orRepeatHybrid 2) (askOnceEnv (AdvQ := NQ₂) (AdvR := NR₂)) κ [])
        (ucAbsorbBound 1 2) ∧
      (UC.compose (orRepeatHybrid 2) (thresholdProto 10) κ ∅).IsBounded
        ((2 + 1) * (1 + 1) + 1) ∧
      ((compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁))
        (dummyAdversary 1 NQ₂ NR₂)) κ ∅).IsBounded (ucCompSimBound (1 + 1) 1) ∧
      Game.advantage
        (ucGame (UC.compose (orRepeatHybrid 2) (bernStepProto 3)) (dummyAdversary 1 NQ₂ NR₂)
          ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto)
          (compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂))
          ⟨∅, askOnceEnv, []⟩ κ) ≤
        (ucAbsorbBound (ucAbsorbBound 1 1) 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 3) := by
  have hS : ∀ κ' C, (dummyAdversary 1 NQ₁ NR₁ κ' C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hA : ∀ κ' C, (dummyAdversary 1 NQ₂ NR₂ κ' C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hComp := compose_indistinguishableWithin (orRepeatHybrid_isBounded 2) hS
    (bernStepProto_dummy_indistinguishableWithin 3) (dummyAdversary 1 NQ₂ NR₂) hA
  refine ⟨orRepeatHybrid_isBounded 2 κ ∅, hybridSim_isBounded (hS κ ∅),
    absorbHybrid_isQueryBounded (orRepeatHybrid_isBounded 2 κ ∅) (askOnceEnv_withinCalls κ),
    compose_isBounded (orRepeatHybrid_isBounded 2 κ ∅) (thresholdProto_isBounded 10 κ ∅),
    hComp.1 κ ∅, ?_⟩
  exact hComp.2 κ 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls κ)

/-- Arbitrary non-`ℕ` `{Resource}` (`Bool × ℕ`) transfer closures for `compSim`,
dummy-adversary `compose`, and general-adversary `compose`, exercising `absorbAdversaryTest` and
`absorbHybridTest`. -/
private theorem concrete_arbitrary_resource_transfer_test :
    let WithinOut : ℕ → Bool × ℕ → UCTest 1 Unit Bool NQ₂ NR₂ → Prop :=
      fun κ r test => ucWithinCalls κ r.2 test
    let mapRes : ℕ → Bool × ℕ → ℕ :=
      fun _ r => if r.1 then ucAbsorbBound (ucAbsorbBound r.2 1) 2 else 12 * r.2 + 20
    Game.IndistinguishableWithin
      (ucGame (bernStepProto 3) (dummyAdversary 1 NQ₁ NR₁))
      (ucGame falseStepProto (compSim (dummyAdversary 1 NQ₁ NR₁) (dummyAdversary 1 NQ₁ NR₁)))
      (fun κ (r : Bool × ℕ) test => ucWithinCalls κ r.2 test)
      (fun _ r => ((if r.1 then ucAbsorbBound r.2 1 else r.2 + 1 : ℕ) : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3)) ∧
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose (orRepeatHybrid 2) (bernStepProto 3)))
      (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto)
        (hybridSim (dummyAdversary 1 NQ₁ NR₁)))
      WithinOut (fun _ r => ((if r.1 then ucAbsorbBound r.2 2 else 4 * r.2 + 3 : ℕ) : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3)) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose (orRepeatHybrid 2) (thresholdProto 20)) (dummyAdversary 1 NQ₂ NR₂))
      (ucGame (UC.compose (orRepeatHybrid 2) falseCountProto)
        (compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂)))
      WithinOut (fun _ r => if mapRes 0 r < 20 then 0 else 1) := by
  intro WithinOut mapRes
  have hS : ∀ κ C, (dummyAdversary 1 NQ₁ NR₁ κ C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hA : ∀ κ C, (dummyAdversary 1 NQ₂ NR₂ κ C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  refine ⟨?_, ?_, ?_⟩
  · exact compSim_indistinguishableWithin_of_transfer (dummyAdversary 1 NQ₁ NR₁)
      (WithinOut := fun κ (r : Bool × ℕ) test => ucWithinCalls κ r.2 test)
      (WithinSub := ucWithinCalls)
      (mapRes := fun _ r => if r.1 then ucAbsorbBound r.2 1 else r.2 + 1)
      (fun κ r test hW => by
        dsimp only [absorbAdversaryGameTest]
        have hAbs : ucWithinCalls κ (ucAbsorbBound r.2 1)
            ⟨test.corrupted, absorbAdversary test.corrupted (dummyAdversary 1 NQ₁ NR₁) test.env,
              test.aux⟩ := by
          simpa only [ucWithinCalls, absorbAdversary_dummy] using
            hW.mono (by dsimp only [ucAbsorbBound]; omega)
        split_ifs
        · exact hAbs
        · simpa only [ucWithinCalls, absorbAdversary_dummy] using hW.mono (by omega))
      (bernStepProto_dummy_indistinguishableWithin 3)
  · exact compose_dummy_indistinguishableWithin_of_transfer
      (WithinOut := WithinOut) (WithinSub := ucWithinCalls)
      (mapRes := fun _ r => if r.1 then ucAbsorbBound r.2 2 else 4 * r.2 + 3)
      (fun κ r test hW => by
        have hHyb : ucWithinCalls κ (ucAbsorbBound r.2 2)
            (absorbHybridGameTest (orRepeatHybrid 2) test) :=
          absorbHybrid_isQueryBounded (orRepeatHybrid_isBounded 2 κ test.corrupted) hW
        split_ifs
        · exact hHyb
        · exact hHyb.mono (by dsimp only [ucAbsorbBound]; omega))
      (bernStepProto_dummy_indistinguishableWithin 3)
  · exact (compose_indistinguishableWithin_of_transfer (qD := fun _ _ => 1)
      (qA := fun _ _ => 1) (ρ := orRepeatHybrid 2) hS
      (thresholdProto_dummy_indistinguishableWithin 20) (dummyAdversary 1 NQ₂ NR₂) hA
      (WithinOut := WithinOut) (WithinSub := ucWithinCalls) (mapRes := mapRes)
      (fun κ r test hW => by
        have h1 : ucWithinCalls κ (ucAbsorbBound r.2 1)
            (absorbAdversaryGameTest (dummyAdversary 1 NQ₂ NR₂) test) := by
          simpa only [ucWithinCalls, absorbAdversaryGameTest, absorbAdversary_dummy] using
            hW.mono (by dsimp only [ucAbsorbBound]; omega)
        have h2 : ucWithinCalls κ (ucAbsorbBound (ucAbsorbBound r.2 1) 2)
            (absorbHybridGameTest (orRepeatHybrid 2)
              (absorbAdversaryGameTest (dummyAdversary 1 NQ₂ NR₂) test)) :=
          absorbHybrid_isQueryBounded (orRepeatHybrid_isBounded 2 κ test.corrupted) h1
        dsimp only [mapRes]
        split_ifs
        · exact h2
        · exact h2.mono (by dsimp only [ucAbsorbBound]; omega))).2

/-- Concrete vertical transitivity, two-level nested hybrid chaining, and modular composition. -/
private theorem concrete_transitivity_and_nested_test :
    Game.IndistinguishableWithin
      (ucDummyGame (bernStepProto 3))
      (ucGame falseStepProto (compSim (dummyAdversary 1 NQ₁ NR₁) (dummyAdversary 1 NQ₁ NR₁)))
      ucWithinCalls (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 3) + 0) ∧
    Game.IndistinguishableWithin
      (ucGame (bernStepProto 3) (dummyAdversary 1 NQ₁ NR₁))
      (ucGame falseStepProto (compSim (dummyAdversary 1 NQ₁ NR₁)
        (compSim (dummyAdversary 1 NQ₁ NR₁) (dummyAdversary 1 NQ₁ NR₁))))
      ucWithinCalls (fun _ qZ => (ucAbsorbBound qZ 1 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 3) + 0) ∧
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose (orRepeatHybrid 2)
        (UC.compose (orRepeatHybrid 2) (bernStepProto 3))))
      (ucGame (UC.compose (orRepeatHybrid 2) (UC.compose (orRepeatHybrid 2) falseStepProto))
        (hybridSim (hybridSim (dummyAdversary 1 NQ₁ NR₁))))
      ucWithinCalls (fun _ qZ => (ucAbsorbBound (ucAbsorbBound qZ 2) 2 : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3)) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose (orRepeatHybrid 2) (UC.compose (orRepeatHybrid 2) (bernStepProto 3)))
        (dummyAdversary 1 NQ₃ NR₃))
      (ucGame (UC.compose (orRepeatHybrid 2) (UC.compose (orRepeatHybrid 2) falseStepProto))
        (compSim (hybridSim (hybridSim (dummyAdversary 1 NQ₁ NR₁))) (dummyAdversary 1 NQ₃ NR₃)))
      ucWithinCalls (fun _ qZ => (ucAbsorbBound (ucAbsorbBound (ucAbsorbBound qZ 1) 2) 2 : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3)) ∧
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose (orRepeatHybrid 2) (bernStepProto 3)))
      (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto)
        (compSim (dummyAdversary 1 NQ₂ NR₂) (hybridSim (dummyAdversary 1 NQ₁ NR₁))))
      ucWithinCalls (fun _ qZ => (ucAbsorbBound qZ 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 3) + 0) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose (orRepeatHybrid 2) (bernStepProto 3)) (dummyAdversary 1 NQ₂ NR₂))
      (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto)
        (compSim (dummyAdversary 1 NQ₂ NR₂)
          (compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂))))
      ucWithinCalls (fun _ qZ => (ucAbsorbBound (ucAbsorbBound qZ 1) 2 : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3) + 0) := by
  have hB1 : ∀ κ C, (dummyAdversary 1 NQ₁ NR₁ κ C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hB2 : ∀ κ C, (dummyAdversary 1 NQ₂ NR₂ κ C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hB3 : ∀ κ C, (dummyAdversary 1 NQ₃ NR₃ κ C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hSelfSub : Game.IndistinguishableWithin (ucDummyGame falseStepProto)
      (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls (fun _ _ => 0) :=
    fun κ qZ test _ => by rw [ucDummyGame, Game.advantage_self]
  have hSelfTop : Game.IndistinguishableWithin
      (composeDummyGame (orRepeatHybrid 2) falseStepProto)
      (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) (dummyAdversary 1 NQ₂ NR₂))
      ucWithinCalls (fun _ _ => 0) :=
    fun κ qZ test _ => by rw [composeDummyGame, ucDummyGame, Game.advantage_self]
  exact ⟨
    (uc_emulatesDummyWithin_trans_game hB1 (bernStepProto_dummy_indistinguishableWithin 3) hB1
      hSelfSub).2,
    (uc_emulatesWithin_trans_game hB1 (bernStepProto_dummy_indistinguishableWithin 3) hB1
      hSelfSub (dummyAdversary 1 NQ₁ NR₁) hB1).2,
    (compose_nested_dummy_indistinguishableWithin (orRepeatHybrid_isBounded 2)
      (orRepeatHybrid_isBounded 2) hB1 (bernStepProto_dummy_indistinguishableWithin 3)).2,
    (compose_nested_indistinguishableWithin (orRepeatHybrid_isBounded 2)
      (orRepeatHybrid_isBounded 2) hB1 (bernStepProto_dummy_indistinguishableWithin 3)
      (dummyAdversary 1 NQ₃ NR₃) hB3).2,
    (compose_trans_dummy_indistinguishableWithin (orRepeatHybrid_isBounded 2) hB1
      (bernStepProto_dummy_indistinguishableWithin 3) hB2 hSelfTop).2,
    (compose_trans_indistinguishableWithin (orRepeatHybrid_isBounded 2) hB1
      (bernStepProto_dummy_indistinguishableWithin 3) hB2 hSelfTop
      (dummyAdversary 1 NQ₂ NR₂) hB2).2⟩

/-- Bidirectional concrete-to-`Emulates*` and `Emulates*`-to-concrete composition bridges. -/
private theorem concrete_emulates_bridges_test :
    EmulatesDummyWithin (UC.compose (orRepeatHybrid 2) (bernStepProto 3))
      (UC.compose (orRepeatHybrid 2) falseStepProto) (Polynomial.C 1 + 1)
      (fun pZ κ => (((absorbPoly pZ (Polynomial.C 2)).eval κ : ℕ) : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3)) ∧
    EmulatesWithin (UC.compose (orRepeatHybrid 2) (bernStepProto 3))
      (UC.compose (orRepeatHybrid 2) falseStepProto) (compSimPoly (Polynomial.C 1 + 1))
      (fun pA pZ κ => (((absorbPoly (absorbPoly pZ pA) (Polynomial.C 2)).eval κ : ℕ) : ℝ≥0) *
        ((1 : ℝ≥0) / 2 ^ 3)) ∧
    Emulates (UC.compose (orRepeatHybrid 2) falseStepProto)
      (UC.compose (orRepeatHybrid 2) falseStepProto) ∧
    (∃ S_D, (∀ κ C, (S_D κ C).IsBounded ((Polynomial.C 1 + 1).eval κ)) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (UC.compose (orRepeatHybrid 2) (bernStepProto 3)))
        (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) S_D) ucWithinCalls
        (fun κ qZ => (((absorbPoly (Polynomial.C qZ) (Polynomial.C 2)).eval κ : ℕ) : ℝ≥0) *
          ((1 : ℝ≥0) / 2 ^ 3))) ∧
    (∃ S, (∀ κ C, (S κ C).IsBounded
        ((compSimPoly ((compSimPoly (Polynomial.C 1)).comp (Polynomial.X + 1) + 1)).eval (κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucGame (UC.compose (orRepeatHybrid 2) (bernStepProto 3)) (dummyAdversary 1 NQ₂ NR₂))
        (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) S) ucWithinCalls
        (fun κ qZ => (((absorbPoly (absorbPoly (absorbPoly (Polynomial.C qZ) (Polynomial.C 1))
          (Polynomial.C 2)) 1).eval κ : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 3))) ∧
    (∃ S pS, S.PolyBounded pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ε : ℕ → ℕ → ℝ≥0,
        Negligible (fun κ => ε κ (pZ.eval κ)) ∧
          Game.IndistinguishableWithin
            (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) (dummyAdversary 1 NQ₂ NR₂))
            (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) S) ucWithinCalls ε) := by
  have hρ : (orRepeatHybrid 2).PolyBounded (Polynomial.C 2) := fun κ C => by
    rw [Polynomial.eval_C]; exact orRepeatHybrid_isBounded 2 κ C
  have hS : (dummyAdversary 1 NQ₁ NR₁).PolyBounded (Polynomial.C 1) := fun κ C => by
    rw [Polynomial.eval_C]; exact Machine.isBounded_id _
  have hSelf : Game.IndistinguishableWithin (ucDummyGame falseStepProto)
      (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls (fun _ _ => 0) :=
    fun κ qZ test _ => by rw [ucDummyGame, Game.advantage_self]
  have hA : ∀ κ C, (dummyAdversary 1 NQ₂ NR₂ κ C).IsBounded 1 :=
    fun _ _ => Machine.isBounded_id _
  have hAPoly : (dummyAdversary 1 NQ₂ NR₂).PolyBounded (Polynomial.C 1) := fun κ C => by
    rw [Polynomial.eval_C]; exact hA κ C
  exact ⟨
    compose_emulatesDummyWithin_of_game hρ hS (bernStepProto_dummy_indistinguishableWithin 3),
    compose_emulatesWithin_of_game hρ hS (bernStepProto_dummy_indistinguishableWithin 3),
    compose_emulates_of_game hρ hS hSelf (fun _ => negligible_zero),
    emulatesDummyWithin_compose_to_game hρ bernStep_emulatesDummyWithin,
    emulatesWithin_compose_to_game hρ bernStep_emulatesDummyWithin.emulatesWithin
      (dummyAdversary 1 NQ₂ NR₂) (fun _ => 1) hA,
    emulates_compose_to_game hρ (Emulates.refl falseStepProto) (dummyAdversary 1 NQ₂ NR₂)
      hAPoly⟩

/-- Concrete sharpness separations at `k = 2`:
1. `bernStepProto 1` (`1`-call error `1 / 2`) amplifies to exact advantage
   `1 - (1 - 1 / 2 ^ 1) ^ 2 = 3 / 4 > 1 / 4` against any simulator under `askOnceEnv`;
2. existential factor separation `not_compose_factor_lt 2` for `c = 3 / 2 < 2`;
3. `thresholdProto 2` vs `falseCountProto` (`0` dummy error for `qZ < 2`) jumps to exact
   advantage `= 1` under `orRepeatHybrid 2`, refuting `qSub qZ _ := qZ` via
   `not_compose_threshold_drop_budget`. -/
private theorem concrete_sharpness_separations_test
    (S : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂) :
    Game.IndistinguishableWithin (ucDummyGame (bernStepProto 1))
        (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
        (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 1)) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (UC.compose (orRepeatHybrid 2) (bernStepProto 1)))
        (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) S)
        ucWithinCalls (fun _ qZ => (qZ : ℝ≥0) * ((1 / 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 1))) ∧
      (∃ L, Game.IndistinguishableWithin (ucDummyGame (bernStepProto L))
          (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
          (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
        ∀ S', ∀ ε_bad : ℕ → ℕ → ℝ≥0, ε_bad 0 1 ≤ (3 / 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L) →
          ¬ Game.IndistinguishableWithin
              (ucDummyGame (UC.compose (orRepeatHybrid 2) (bernStepProto L)))
              (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) S') ucWithinCalls ε_bad) ∧
      (Game.IndistinguishableWithin (ucDummyGame (thresholdProto 2))
          (ucGame falseCountProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
          (fun _ qZ => if qZ < 2 then 0 else 1) ∧
        Game.advantage
          (ucDummyGame (UC.compose (orRepeatHybrid 2) (thresholdProto 2)) ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (UC.compose (orRepeatHybrid 2) falseCountProto) S ⟨∅, askOnceEnv, []⟩ 0) = 1 ∧
        ¬ Game.IndistinguishableWithin
            (ucDummyGame (UC.compose (orRepeatHybrid 2) (thresholdProto 2)))
            (ucGame (UC.compose (orRepeatHybrid 2) falseCountProto) S)
            ucWithinCalls (fun _ qZ => if qZ < 2 then 0 else 1)) := by
  have h1 := bernStepProto_dummy_indistinguishableWithin 1
  have hbreak1 : ¬ Game.IndistinguishableWithin
      (ucDummyGame (UC.compose (orRepeatHybrid 2) (bernStepProto 1)))
      (ucGame (UC.compose (orRepeatHybrid 2) falseStepProto) S)
      ucWithinCalls (fun _ qZ => (qZ : ℝ≥0) * ((1 / 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 1))) := by
    refine Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩
      (askOnceEnv_withinCalls 0) ?_
    rw [advantage_compose_bernStep_eq 2 1 S 0]
    have hdiv : (1 : ℝ≥0) / 2 ^ 1 = 1 / 2 := by norm_num
    have hpow : ((1 / 2 : ℝ≥0) ^ 2) = 1 / 4 := by norm_num
    have hsub1 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num
    have hsub2 : (1 : ℝ≥0) - (1 / 2 : ℝ≥0) ^ 2 = 3 / 4 := by
      apply NNReal.coe_injective
      rw [hpow, NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
      norm_num
    rw [hdiv, hsub1, hsub2]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hfac := not_compose_factor_lt 2 (by norm_num : (3 / 2 : ℝ≥0) < 2)
  have hdrop := not_compose_threshold_drop_budget (by decide : 2 ≤ 2)
    (qSub := fun qZ _ => qZ) (by decide : 1 < 2)
  refine ⟨h1, hbreak1, hfac, thresholdProto_dummy_indistinguishableWithin 2,
    advantage_compose_threshold_eq_one (by decide : 1 ≤ 2) S 0, ?_⟩
  simpa only [show ∀ qZ : ℕ, (if qZ < 2 then (0 : ℝ≥0) else 1) =
    (if qZ < 2 then 0 else 1) from fun _ => rfl] using hdrop.2 S

end CslibFrontierTests.Crypto.ConcreteUcComposition
