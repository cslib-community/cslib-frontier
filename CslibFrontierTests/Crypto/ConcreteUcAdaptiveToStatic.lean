/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete

/-!
# Concrete tests for adaptive-to-static UC transfers and separation sharpness

Standalone test witnesses (zero exported declarations) exercising every public definition and
theorem in `CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete`:

* Pointwise `.clampStatic` budget preservation (`isBounded_clampStatic`), `ucAdaptiveGame` /
  `ucAdaptiveDummyGame` equivalence (`ucAdaptiveGame_static_eq_adaptive_clampStatic`), and
  `.status`-test helpers (`clampStatusPostTest`, `clampStatusCheckTest`).
* Concrete adaptive-to-static transfers (`static_indistinguishableWithin_of_adaptive_within`,
  `static_indistinguishableWithin_of_adaptive`, `static_of_adaptive_dummy_indistinguishableWithin`,
  `static_composeAdaptive_indistinguishableWithin`) on a stateful XOR protocol and a corrupting
  adversary whose `.corrupt 0` query is stripped by `.clampStatic`, plus non-vacuity checks.
* Static-vs-adaptive separation bounds and query/call-budget sharpness (`sepStaticDummySim`,
  `sepAdapt_static_dummy_indistinguishableWithin`, `sepAdapt_static_indistinguishableWithin`,
  `AdaptiveEnvWithinExternal`, `sepAdaptTest`, `sepAdapt_adaptive_advantage_eq_half`,
  `sepAdapt_adaptive_exec_oneQuery_eq`, `sepAdapt_adaptive_oneQuery_indistinguishableWithin`,
  `sepAdaptActivateCorruptTest`, `sepAdaptImmediateCorruptTest`,
  `sepAdapt_twoCall_advantage_sum_eq_one`, and `Game.IndistinguishableWithin.not_of_lt` refutations
  at `≤ 3` total calls, `≤ 2` external queries, and `≤ 2` total calls).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAdaptiveToStatic

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### Stateful XOR protocol, hybrid wrapper, and corrupting adversary witnesses -/

private def flipSubProto : AdaptiveProtocol 1 Bool Bool Unit Unit Bool where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl (_, x) => fun s => pure (some (xor s x), xor s x)
      | .inr _ => fun s => pure ((), s) }
  view _ _ s := s
  onCorrupt _ _ s := s
  memory := .erasing

private def zeroSubProto : AdaptiveProtocol 1 Bool Bool Unit Unit Bool where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl _ => fun s => pure (some false, s)
      | .inr _ => fun s => pure ((), s) }
  view _ _ s := s
  onCorrupt _ _ s := s
  memory := .erasing

private theorem flipSubProto_viewStable : flipSubProto.ViewStableOnCorrupt := fun h => by
  cases h

private def flipHybrid : AdaptiveHybridProtocol 1 Bool Bool Unit Unit Bool Bool Bool where
  machine _ := {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let out ← ProbOracleComp.query (spec := partySpec 1 Bool Bool) (i, x)
          pure (out, s)
      | .inr _ => fun s => pure ((), s) }
  view _ _ _ := false
  onCorrupt _ _ s := s
  memory := .erasing

private theorem flipHybrid_viewStable : flipHybrid.ViewStableOnCorrupt := fun h => by
  cases h

private theorem flipHybrid_isBounded (κ : ℕ) : (flipHybrid.machine κ).IsBounded 1 := by
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by omega), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  · exact .pure _ 1

private def corruptingAdv (C₀ : ℕ → Finset (Fin 1)) :
    AdaptiveAdversary 1 Bool Bool Unit Unit Bool Unit Bool where
  initial := C₀
  machine _ := {
    State := Unit
    init := pure ()
    handle _ s := do
      let rep ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 1 Bool Unit) (AdaptiveNetR Bool Unit Bool)) (.corrupt 0)
      pure (match rep with | .corrupt (some r) => r.current | _ => false, s) }

private theorem corruptingAdv_isBounded (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ) :
    ((corruptingAdv C₀).machine κ).IsBounded 1 :=
  ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by omega),
    fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private def corruptingHybridAdv (C₀ : ℕ → Finset (Fin 1)) :
    AdaptiveAdversary 1 Bool Bool (Unit ⊕ RoutedNetQ 1 Bool Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Bool Bool) Unit Bool where
  initial := C₀
  machine _ := {
    State := Unit
    init := pure ()
    handle _ s := do
      let rep ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 1 Bool (Unit ⊕ RoutedNetQ 1 Bool Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Bool Bool)))
        (.corrupt 0)
      pure (match rep with | .corrupt (some r) => r.current.sub.current | _ => false, s) }

private theorem corruptingHybridAdv_isBounded (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ) :
    ((corruptingHybridAdv C₀).machine κ).IsBounded 1 :=
  ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by omega),
    fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private def unitCorruptingAdv (C₀ : ℕ → Finset (Fin 1)) :
    AdaptiveAdversary 1 Unit Unit Unit Unit Bool Unit Bool where
  initial := C₀
  machine _ := {
    State := Unit
    init := pure ()
    handle _ s := do
      let rep ← ProbOracleComp.query
        (spec := netSpec (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) (.corrupt 0)
      pure (match rep with | .corrupt (some r) => r.current | _ => false, s) }

private theorem unitCorruptingAdv_isBounded (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ) :
    ((unitCorruptingAdv C₀).machine κ).IsBounded 1 :=
  ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by omega),
    fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private def flipDummyTest (z : List Bool) :
    AdaptiveTest 1 Bool Bool (AdaptiveNetQ 1 Bool Unit) (AdaptiveNetR Bool Unit Bool) where
  env _ _ := do
    let out : Option Bool ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Bool Bool (AdaptiveNetQ 1 Bool Unit)
        (AdaptiveNetR Bool Unit Bool)) (.inl (.party 0 true))
    let st : Finset (Fin 1) ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Bool Bool (AdaptiveNetQ 1 Bool Unit)
        (AdaptiveNetR Bool Unit Bool)) (.inl .status)
    pure (out == some true && (0 : Fin 1) ∉ st)
  aux := z

private def flipAndStatusTest (z : List Bool) : AdaptiveTest 1 Bool Bool Unit Bool where
  env _ _ := do
    let out : Option Bool ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Bool Bool Unit Bool) (.inl (.party 0 true))
    let st : Finset (Fin 1) ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Bool Bool Unit Bool) (.inl .status)
    pure (out == some true && (0 : Fin 1) ∉ st)
  aux := z

private theorem flipAndStatusTest_within (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithin κ 2 (flipAndStatusTest z) :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private def advCheckTest (z : List Bool) : AdaptiveTest 1 Bool Bool Unit Bool where
  env _ _ := ProbOracleComp.query
    (spec := adaptiveExecSpec 1 Bool Bool Unit Bool) (.inr ())
  aux := z

/-! ### Non-vacuity and concrete adaptive-to-static transfer tests -/

example :
    Game.advantage
        (ucAdaptiveDummyGame .static flipSubProto (fun _ => ∅) (flipDummyTest []) 0)
        (ucAdaptiveDummyGame .static zeroSubProto (fun _ => ∅) (flipDummyTest []) 0) = 1 := by
  have h1 : (ucAdaptiveDummyGame .static flipSubProto (fun _ => ∅) (flipDummyTest []) 0) =
      PMF.pure true := by
    rw [ucAdaptiveDummyGame, ucAdaptiveGame, adaptiveExec_dummyAdversary]
    simp only [Machine.run, Machine.link, flipDummyTest]
    have hi : (adaptiveRouter .static flipSubProto 0 ∅).init =
        pure { inner := false, corrupted := ∅, trace := fun _ => [false] } := by
      simp [adaptiveRouter, flipSubProto, AdaptiveProtocol.applyInitialCorruptions]
    erw [hi, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [adaptiveRouter, flipSubProto, StateT.run, AdaptiveProtocol.recordSnapshot,
      Finset.notMem_empty, ↓reduceIte, Bool.false_xor]
    erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [StateT.run]
    erw [pure_bind, Machine.runFrom_pure, map_pure]
    simp [Machine.closeProgram]
  have h2 : (ucAdaptiveDummyGame .static zeroSubProto (fun _ => ∅) (flipDummyTest []) 0) =
      PMF.pure false := by
    rw [ucAdaptiveDummyGame, ucAdaptiveGame, adaptiveExec_dummyAdversary]
    simp only [Machine.run, Machine.link, flipDummyTest]
    have hi : (adaptiveRouter .static zeroSubProto 0 ∅).init =
        pure { inner := false, corrupted := ∅, trace := fun _ => [false] } := by
      simp [adaptiveRouter, zeroSubProto, AdaptiveProtocol.applyInitialCorruptions]
    erw [hi, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [adaptiveRouter, zeroSubProto, StateT.run, AdaptiveProtocol.recordSnapshot,
      Finset.notMem_empty, ↓reduceIte]
    erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [StateT.run]
    erw [pure_bind, Machine.runFrom_pure, map_pure]
    simp [Machine.closeProgram]
  rw [h1, h2]
  simp [Game.advantage, Game.succProbability]

example (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    ((corruptingAdv C₀).clampStatic.machine κ).IsBounded (κ + 1) ∧
      ucAdaptiveGame .static flipSubProto (corruptingAdv C₀) (advCheckTest z) κ =
        ucAdaptiveGame .adaptive flipSubProto (corruptingAdv C₀).clampStatic (advCheckTest z) κ ∧
      AdaptiveEnvWithin κ 3 (clampStatusPostTest (C₀ κ) (flipAndStatusTest z) κ true) ∧
      AdaptiveEnvWithin κ 1
        (clampStatusCheckTest (In := Bool) (Out := Bool) (AdvQ := Unit) (AdvR := Bool)
          (C₀ κ) z) := by
  refine ⟨(isBounded_clampStatic (corruptingAdv_isBounded C₀ κ)).mono (by omega), ?_, ?_, ?_⟩
  · exact congrFun (congrFun (ucAdaptiveGame_static_eq_adaptive_clampStatic
      flipSubProto (corruptingAdv C₀)) (advCheckTest z)) κ
  · exact adaptiveEnvWithin_clampStatusPostTest (C₀ κ) (flipAndStatusTest_within κ z) true
  · exact adaptiveEnvWithin_clampStatusCheckTest (C₀ κ) z κ 0

example (C₀ : ℕ → Finset (Fin 1)) :
    (∀ κ, (flipSubProto.machine κ).IsBounded (κ + 1)) ∧
      (∃ S : AdaptiveAdversary 1 Bool Bool Unit Unit Bool Unit Bool,
        S.NoNewCorrupt ∧ (∀ κ, (S.machine κ).IsBounded (κ + 2)) ∧
          Game.IndistinguishableWithin
            (ucAdaptiveGame .static flipSubProto (corruptingAdv C₀))
            (ucAdaptiveGame .static flipSubProto S)
            (fun κ r => AdaptiveEnvWithin κ r) (fun _ _ => 0)) ∧
      (∃ S : AdaptiveAdversary 1 Bool Bool Unit Unit Bool Unit Bool,
        S.NoNewCorrupt ∧ (∀ κ, (S.machine κ).IsBounded (κ + 1)) ∧
          Game.IndistinguishableWithin
            (ucAdaptiveGame .static flipSubProto (corruptingAdv C₀))
            (ucAdaptiveGame .static flipSubProto S)
            AdaptiveEnvWithin (fun _ _ => 0)) := by
  have hP : ∀ κ, (flipSubProto.machine κ).IsBounded (κ + 1) := fun κ =>
    ⟨OracleComp.IsCostBounded.mono (.pure _ 0) (Nat.zero_le (κ + 1)), fun q _ => by
      rcases q with ⟨_, _⟩ | _ <;>
        exact OracleComp.IsCostBounded.mono (.pure _ 0) (Nat.zero_le (κ + 1))⟩
  have hWithin : ∃ S, S.NoNewCorrupt ∧ (∀ κ, (S.machine κ).IsBounded (κ + 2)) ∧
      Game.IndistinguishableWithin
        (ucAdaptiveGame .static flipSubProto (corruptingAdv C₀))
        (ucAdaptiveGame .static flipSubProto S)
        (fun κ r => AdaptiveEnvWithin κ r) (fun _ _ => 0) :=
    static_indistinguishableWithin_of_adaptive_within (Within := AdaptiveEnvWithin)
      (fun _ r => r + 1) (qA := fun κ => κ + 1) (qS := fun κ => κ + 2)
      (fun C κ q test target hW => adaptiveEnvWithin_clampStatusPostTest C hW target)
      (fun C κ q test _ => adaptiveEnvWithin_clampStatusCheckTest C test.aux κ q)
      (fun B _ hB => ⟨B, fun κ => (hB κ).mono (by omega), Game.IndistinguishableWithin.refl _ _⟩)
      (corruptingAdv C₀) (fun κ => (corruptingAdv_isBounded C₀ κ).mono (by omega))
  have hStd := static_indistinguishableWithin_of_adaptive (P := flipSubProto) (Q := flipSubProto)
    (qA := fun κ => κ + 1) (qS := fun κ => κ + 1) (ε := fun _ _ => 0)
    (fun B _ hB => ⟨B, hB, Game.IndistinguishableWithin.refl _ _⟩)
    (corruptingAdv C₀) (fun κ => (corruptingAdv_isBounded C₀ κ).mono (by omega))
  exact ⟨hP, hWithin, hStd⟩

example (C₀ : ℕ → Finset (Fin 1)) :
    let S_dum := (compAdaptiveSim
      (adaptiveDummyAdversary (In := Bool) (Out := Bool) (View := Bool) C₀ Unit Unit)
      (corruptingAdv C₀).clampStatic).clampStatic
    let S_comp := (compAdaptiveSim
      (adaptiveHybridSim .adaptive C₀
        (adaptiveDummyAdversary (In := Bool) (Out := Bool) (View := Bool) C₀ Unit Unit))
      (corruptingHybridAdv C₀).clampStatic).clampStatic
    S_dum.NoNewCorrupt ∧
      (∀ κ, (S_dum.machine κ).IsBounded (ucCompSimBound 1 (κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucAdaptiveGame .static flipSubProto (corruptingAdv C₀))
        (ucAdaptiveGame .static flipSubProto S_dum)
        AdaptiveEnvWithin (fun _ _ => 0) ∧
      S_comp.NoNewCorrupt ∧
      (∀ κ, (S_comp.machine κ).IsBounded (ucCompSimBound 2 1)) ∧
      Game.IndistinguishableWithin
        (ucAdaptiveGame .static (composeAdaptive flipHybrid flipSubProto) (corruptingHybridAdv C₀))
        (ucAdaptiveGame .static (composeAdaptive flipHybrid flipSubProto) S_comp)
        AdaptiveEnvWithin (fun _ _ => 0) := by
  let S_D : AdaptiveAdversary 1 Bool Bool Unit Unit Bool
      (AdaptiveNetQ 1 Bool Unit) (AdaptiveNetR Bool Unit Bool) :=
    adaptiveDummyAdversary C₀ Unit Unit
  have hDummy : Game.IndistinguishableWithin
      (ucAdaptiveDummyGame .adaptive flipSubProto C₀)
      (ucAdaptiveGame .adaptive flipSubProto S_D)
      AdaptiveEnvWithin (fun _ _ => 0) := Game.IndistinguishableWithin.refl _ _
  have hSD : ∀ κ, (S_D.machine κ).IsBounded 1 := fun _ =>
    ⟨OracleComp.IsCostBounded.mono (.pure _ 0) (Nat.zero_le 1),
      fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have h1 := static_of_adaptive_dummy_indistinguishableWithin (corruptingAdv C₀)
    (qD := fun _ => 1) (qA := fun κ => κ + 1)
    hSD (fun κ => (corruptingAdv_isBounded C₀ κ).mono (by omega)) hDummy
  have h2 := static_composeAdaptive_indistinguishableWithin (corruptingHybridAdv C₀)
    flipHybrid_viewStable flipSubProto_viewStable flipSubProto_viewStable
    flipHybrid_isBounded hSD (corruptingHybridAdv_isBounded C₀) hDummy
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-! ### Static-vs-adaptive separation, external-query threshold, and `2`-call sharpness -/

private def sampleLoop : ℕ → Bool →
    ProbOracleComp (adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
      (AdaptiveNetR Unit Unit Bool)) Bool
  | 0, acc => pure acc
  | m + 1, acc => do
      let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
      sampleLoop m (xor acc (decide (c = 0)))

private theorem sampleLoop_zeroQuery (m : ℕ) (b : Bool) :
    ProbOracleComp.IsQueryBounded (sampleLoop m b) 0 := by
  induction m generalizing b with
  | zero => exact .pure _ 0
  | succ m ih =>
      exact (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 1)).bind fun c =>
        ih (xor b (decide (c = 0)))

private def privateCoinOneQueryTest (m : ℕ) (z : List Bool) :
    AdaptiveTest 1 Unit Unit (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool) where
  env _ _ := do
    let acc ← sampleLoop m false
    let rep ← ProbOracleComp.query
      (spec := adaptiveExecSpec 1 Unit Unit (AdaptiveNetQ 1 Unit Unit)
        (AdaptiveNetR Unit Unit Bool)) (.inr (.corrupt 0))
    pure (xor acc (match rep with | .corrupt (some r) => r.current | _ => false))
  aux := z

private theorem privateCoinOneQueryTest_external (m κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithinExternal κ 1 (privateCoinOneQueryTest m z) :=
  (sampleLoop_zeroQuery m false).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

example (C₀ : ℕ → Finset (Fin 1)) (κ : ℕ) :
    ((sepStaticDummySim C₀).machine κ).IsBounded 0 ∧
      Game.IndistinguishableWithin
        (ucAdaptiveDummyGame .static staticVsAdaptReal C₀)
        (ucAdaptiveGame .static staticVsAdaptIdeal (sepStaticDummySim C₀))
        (fun _ (b : Bool) _ => b = true) (fun _ _ => 0) ∧
      ((unitCorruptingAdv (fun _ => ∅)).machine κ).IsBounded 1 ∧
      Game.IndistinguishableWithin
        (ucAdaptiveGame .static staticVsAdaptReal (unitCorruptingAdv (fun _ => ∅)))
        (ucAdaptiveGame .static staticVsAdaptIdeal
          (compAdaptiveSim (sepStaticDummySim (fun _ => ∅)) (unitCorruptingAdv (fun _ => ∅))))
        AdaptiveEnvWithin (fun _ _ => 0) :=
  ⟨isBounded_sepStaticDummySim C₀ κ,
    sepAdapt_static_dummy_indistinguishableWithin _ C₀,
    unitCorruptingAdv_isBounded (fun _ => ∅) κ,
    sepAdapt_static_indistinguishableWithin AdaptiveEnvWithin (unitCorruptingAdv (fun _ => ∅))⟩

example (C₀ : ℕ → Finset (Fin 1)) (m κ : ℕ) (z : List Bool)
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) :
    (adaptiveExec .adaptive staticVsAdaptReal (adaptiveDummyAdversary C₀ Unit Unit)
      (privateCoinOneQueryTest m z).env κ z).eval =
      (adaptiveExec .adaptive staticVsAdaptIdeal (adaptiveDummyAdversary C₀ Unit Unit)
        (privateCoinOneQueryTest m z).env κ z).eval ∧
      Game.advantage
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal C₀ (privateCoinOneQueryTest m z) κ)
        (ucAdaptiveDummyGame .adaptive staticVsAdaptIdeal C₀ (privateCoinOneQueryTest m z) κ) =
        0 ∧
      Game.advantage
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal C₀ (sepAdaptImmediateCorruptTest z) κ)
        (ucAdaptiveDummyGame .adaptive staticVsAdaptIdeal C₀ (sepAdaptImmediateCorruptTest z) κ) =
        0 ∧
      AdaptiveEnvWithinExternal κ 1 (sepAdaptImmediateCorruptTest z) ∧
      ¬ Game.IndistinguishableWithin
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅))
        (ucAdaptiveGame .adaptive staticVsAdaptIdeal S)
        AdaptiveEnvWithin (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅))
        (ucAdaptiveGame .adaptive staticVsAdaptIdeal S)
        AdaptiveEnvWithinExternal (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have h1Ext : AdaptiveEnvWithinExternal κ 1 (sepAdaptImmediateCorruptTest z) :=
    adaptiveEnvWithin_to_external (adaptiveEnvWithin_sepAdaptImmediateCorruptTest κ z)
  have hAdv1 : Game.advantage
      (ucAdaptiveDummyGame .adaptive staticVsAdaptReal C₀ (privateCoinOneQueryTest m z) κ)
      (ucAdaptiveDummyGame .adaptive staticVsAdaptIdeal C₀ (privateCoinOneQueryTest m z) κ) =
      0 :=
    nonpos_iff_eq_zero.mp (sepAdapt_adaptive_oneQuery_indistinguishableWithin C₀ κ 1
      (privateCoinOneQueryTest m z) ⟨le_rfl, privateCoinOneQueryTest_external m κ z⟩)
  have hAdv2 : Game.advantage
      (ucAdaptiveDummyGame .adaptive staticVsAdaptReal C₀ (sepAdaptImmediateCorruptTest z) κ)
      (ucAdaptiveDummyGame .adaptive staticVsAdaptIdeal C₀ (sepAdaptImmediateCorruptTest z) κ) =
      0 :=
    nonpos_iff_eq_zero.mp (sepAdapt_adaptive_oneQuery_indistinguishableWithin C₀ κ 1
      (sepAdaptImmediateCorruptTest z) ⟨le_rfl, h1Ext⟩)
  refine ⟨sepAdapt_adaptive_exec_oneQuery_eq C₀ (Z := (privateCoinOneQueryTest m z).env)
      (privateCoinOneQueryTest_external m κ z),
    hAdv1, hAdv2, h1Ext, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt κ 3 (sepAdaptTest z)
      (adaptiveEnvWithin_sepAdaptTest κ z) ?_
    rw [sepAdapt_adaptive_advantage_eq_half S κ z]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt κ 2 (sepAdaptTest z)
      (adaptiveEnvWithinExternal_sepAdaptTest κ z) ?_
    rw [sepAdapt_adaptive_advantage_eq_half S κ z]
    norm_num

example (κ : ℕ) (z : List Bool)
    (S : AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (AdaptiveNetQ 1 Unit Unit) (AdaptiveNetR Unit Unit Bool)) :
    ¬ Game.IndistinguishableWithin
      (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅))
      (ucAdaptiveGame .adaptive staticVsAdaptIdeal S)
      AdaptiveEnvWithin (fun _ q => if q ≤ 2 then (1 / 3 : ℝ≥0) else 1) := by
  have hSum := sepAdapt_twoCall_advantage_sum_eq_one S κ z
  by_cases h0 : (1 / 3 : ℝ≥0) < Game.advantage
      (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅)
        (sepAdaptActivateCorruptTest z) κ)
      (ucAdaptiveGame .adaptive staticVsAdaptIdeal S (sepAdaptActivateCorruptTest z) κ)
  · exact Game.IndistinguishableWithin.not_of_lt κ 2 (sepAdaptActivateCorruptTest z)
      (adaptiveEnvWithin_sepAdaptActivateCorruptTest κ z) (by simpa using h0)
  · have h1 : (1 / 3 : ℝ≥0) < Game.advantage
        (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅)
          (sepAdaptImmediateCorruptTest z) κ)
        (ucAdaptiveGame .adaptive staticVsAdaptIdeal S (sepAdaptImmediateCorruptTest z) κ) := by
      have h0le : ((Game.advantage
          (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅)
            (sepAdaptActivateCorruptTest z) κ)
          (ucAdaptiveGame .adaptive staticVsAdaptIdeal S (sepAdaptActivateCorruptTest z) κ) :
          ℝ≥0) : ℝ) ≤ (1 / 3 : ℝ) := by exact_mod_cast le_of_not_gt h0
      have hSumR := congrArg NNReal.toReal hSum
      have h1gt : (1 / 3 : ℝ) < ((Game.advantage
          (ucAdaptiveDummyGame .adaptive staticVsAdaptReal (fun _ => ∅)
            (sepAdaptImmediateCorruptTest z) κ)
          (ucAdaptiveGame .adaptive staticVsAdaptIdeal S
            (sepAdaptImmediateCorruptTest z) κ) : ℝ≥0) : ℝ) := by
        change ((Game.advantage _ _ : ℝ≥0) : ℝ) + ((Game.advantage _ _ : ℝ≥0) : ℝ) = 1 at hSumR
        linarith
      exact_mod_cast h1gt
    exact Game.IndistinguishableWithin.not_of_lt κ 2 (sepAdaptImmediateCorruptTest z)
      ((adaptiveEnvWithin_sepAdaptImmediateCorruptTest κ z).mono (by omega))
      (by simpa using h1)

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveToStatic
