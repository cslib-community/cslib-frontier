/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete tests for `CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticConcrete`

Exercises concrete per-activation call budgets (`clampStatic`, `ofStatic`,
`unliftStaticNetProgram`, `toStaticUnit`), exact static/adaptive execution and `Game` bridges,
universe-polymorphic (`{Resource := ULift.{1} ℕ}`) `.static` and `.adaptive` transfers on a
non-reflexive `< 1` statistical protocol pair (`ε = 1 / 4`), multi-corruption `ucWithinCalls`
instantiation (`{0}` and `{0, 1}` with a single `toStaticUnit` simulator), and the sharp `= 1`
`Unit`-view `.erasing` adaptive-vs-static separation
(`exists_unitErasing_static_eq_adaptive_advantage_one`) with direct
`Game.IndistinguishableWithin.not_of_lt` refutations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAdaptiveToStatic

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### Fixture 1: Concrete `2`-party `.erasing` `Unit`-view statistical pair (`ε = 1 / 4 < 1`) -/

private def noisyBitReal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Bool
    init := (· == (0 : Fin 4)) <$> ProbComp.unifFin 3
    handle
      | .inl (_, _), b => pure (some b, b)
      | .inr _, b => pure ((), b) }
  view _ _ _ := ()
  onCorrupt _ _ b := b
  memory := .erasing

private def noisyBitIdeal : AdaptiveProtocol 2 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Bool
    init := pure false
    handle
      | .inl (_, _), b => pure (some b, b)
      | .inr _, b => pure ((), b) }
  view _ _ _ := ()
  onCorrupt _ _ b := b
  memory := .erasing

private theorem applyInitialCorruptions_const_onCorrupt
    (P : AdaptiveProtocol 2 Unit Bool Unit Unit Unit)
    (hcor : ∀ κ i s, P.onCorrupt κ i s = s)
    (κ : ℕ) (C : Finset (Fin 2)) (s : (P.machine κ).State) :
    P.applyInitialCorruptions κ C s = s := by
  simp only [AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hcor, ite_self]

private theorem noisyBitReal_adaptiveEmulates_quarter :
    AdaptiveEmulatesWithin .adaptive noisyBitReal noisyBitIdeal Polynomial.X
      (fun _ _ _ => (1 / 4 : ℝ≥0)) := by
  intro AdvQ AdvR A pA hA
  refine ⟨A, pA, hA, fun κ => by simp only [Polynomial.eval_X]; omega, fun Z _ _ κ z => ?_⟩
  let runAt (b : Bool) : PMF Bool :=
    Machine.closeEval (ProbOracleComp.sample (A.machine κ).init >>= fun sA =>
      Prod.fst <$> (adaptiveExecMachine .adaptive noisyBitReal A κ).runFrom (Z κ z)
        (sA, { inner := b, corrupted := A.initial κ, trace := fun _ => [()] }))
  have hreal : (adaptiveExec .adaptive noisyBitReal A Z κ z).eval =
      ((PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4))).bind runAt := by
    change Machine.closeEval (ProbOracleComp.sample
      (adaptiveExecMachine .adaptive noisyBitReal A κ).init >>= fun s =>
        Prod.fst <$> (adaptiveExecMachine .adaptive noisyBitReal A κ).runFrom (Z κ z) s) = _
    erw [sample_adaptiveExecMachine_init]
    rw [Machine.closeEval_bind]
    have hinit : Machine.closeEval (ProbOracleComp.sample (noisyBitReal.machine κ).init) =
        (PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4)) := by
      change (noisyBitReal.machine κ).init.eval = _
      dsimp only [noisyBitReal]
      rw [ProbComp.eval_map, ProbComp.eval_unifFin]
    rw [hinit]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    simp only [applyInitialCorruptions_const_onCorrupt noisyBitReal (fun _ _ _ => rfl), runAt]
    rfl
  have hideal : (adaptiveExec .adaptive noisyBitIdeal A Z κ z).eval = runAt false := by
    change Machine.closeEval (ProbOracleComp.sample
      (adaptiveExecMachine .adaptive noisyBitIdeal A κ).init >>= fun s =>
        Prod.fst <$> (adaptiveExecMachine .adaptive noisyBitIdeal A κ).runFrom (Z κ z) s) = _
    erw [sample_adaptiveExecMachine_init, show (noisyBitIdeal.machine κ).init = pure false from rfl,
      ProbOracleComp.sample_pure, pure_bind,
      applyInitialCorruptions_const_onCorrupt noisyBitIdeal (fun _ _ _ => rfl)]
    rfl
  rw [adaptiveAdvantage, hreal, hideal, ← NNReal.coe_le_coe, Game.coe_advantage,
    Game.succProbability, Game.succProbability]
  have hprob :
      ((((PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4))).bind runAt) true).toReal =
        (1 / 4 : ℝ) * (runAt true true).toReal + (3 / 4 : ℝ) * (runAt false true).toReal := by
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      Fin.sum_univ_four]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, Function.comp_apply]
    change (4 : ℝ)⁻¹ * (runAt true true).toReal + (4 : ℝ)⁻¹ * (runAt false true).toReal +
        (4 : ℝ)⁻¹ * (runAt false true).toReal + (4 : ℝ)⁻¹ * (runAt false true).toReal = _
    ring
  change |((((PMF.uniformOfFintype (Fin 4)).map (· == (0 : Fin 4))).bind runAt) true).toReal -
      ((runAt false) true).toReal| ≤ _
  rw [hprob]
  have hbd (b : Bool) : 0 ≤ (runAt b true).toReal ∧ (runAt b true).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
  have ⟨ht0, ht1⟩ := hbd true
  have ⟨hf0, hf1⟩ := hbd false
  have hle : |(1 / 4 : ℝ) * (runAt true true).toReal +
      (3 / 4 : ℝ) * (runAt false true).toReal - (runAt false true).toReal| ≤ 1 / 4 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa using hle

/-! ### Fixture 2: Non-trivial `3`-call adaptive & `2`-call static probe adversaries -/

private def adaptiveProbeProg :
    ProbOracleComp (netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
      (Unit × Unit) := do
  let _ ← ProbOracleComp.query
    (spec := netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (AdaptiveNetQ.corrupt (NetQ := Unit) (1 : Fin 2))
  let _ ← ProbOracleComp.query
    (spec := netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (AdaptiveNetQ.party (0 : Fin 2) ())
  let _ ← ProbOracleComp.query
    (spec := netSpec (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (AdaptiveNetQ.net ())
  pure ((), ())

private def adaptiveProbeAdv (C : ℕ → Finset (Fin 2)) :
    AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit where
  initial := C
  machine _ := {
    State := Unit
    init := pure ()
    handle _ _ := adaptiveProbeProg }

private def staticProbeProg :
    ProbOracleComp (netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (Unit × Unit) := do
  let _ ← ProbOracleComp.query
    (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (.inl ((0 : Fin 2), ()))
  let _ ← ProbOracleComp.query
    (spec := netSpec (RoutedNetQ 2 Unit Unit) (RoutedNetR Bool Unit)) (.inr ())
  pure ((), ())

private def staticProbeAdv : ExecAdversary 2 Unit Bool Unit Unit Unit Unit :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ _ := staticProbeProg }

private theorem adaptiveProbeProg_isQueryBounded :
    OracleComp.IsQueryBounded adaptiveProbeProg 3 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 2) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private theorem staticProbeProg_isQueryBounded :
    OracleComp.IsQueryBounded staticProbeProg 2 :=
  (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

private def staticCheckEnv : Environment 2 Unit Bool Unit Unit :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Unit) (.inr ())
    let out : Option Bool ←
      ProbOracleComp.query (spec := execSpec 2 Unit Bool Unit Unit) (.inl ((1 : Fin 2), ()))
    pure (out == some true)

/-! ### Test 1: Concrete per-activation call budgets and non-trivial bridge evaluation -/

example (κ : ℕ) :
    ((adaptiveProbeAdv (fun _ => {0})).clampStatic.machine κ).IsBounded 3 ∧
      ((AdaptiveAdversary.ofStatic (View := Unit) staticProbeAdv (fun _ => {0})).machine
        κ).IsBounded 2 ∧
      OracleComp.IsQueryBounded (unliftStaticNetProgram ({0} : Finset (Fin 2)) adaptiveProbeProg)
        3 ∧
      ((adaptiveProbeAdv (fun _ => {0})).toStaticUnit κ {0}).IsBounded 3 := by
  have hA : ((adaptiveProbeAdv (fun _ => {0})).machine κ).IsBounded 3 :=
    ⟨OracleComp.IsCostBounded.pure _ 3, fun _ _ => adaptiveProbeProg_isQueryBounded⟩
  have hSt : (staticProbeAdv κ {0}).IsBounded 2 :=
    ⟨OracleComp.IsCostBounded.pure _ 2, fun _ _ => staticProbeProg_isQueryBounded⟩
  exact ⟨AdaptiveAdversary.isBounded_clampStatic hA,
    AdaptiveAdversary.isBounded_ofStatic hSt,
    unliftStaticNetProgram_isQueryBounded {0} adaptiveProbeProg_isQueryBounded,
    AdaptiveAdversary.isBounded_toStaticUnit hA⟩

example (κ : ℕ) (z : List Bool) :
    let test : UCTest 2 Unit Bool Unit Unit := ⟨{0}, staticCheckEnv, z⟩
    ucGame noisyBitReal.toStatic staticProbeAdv test κ =
        adaptiveWorld .adaptive noisyBitReal
          (AdaptiveAdversary.ofStatic staticProbeAdv (fun _ => {0})) test.toAdaptive κ ∧
      ucGame noisyBitIdeal.toStatic (adaptiveProbeAdv (fun _ => {0})).toStaticUnit test κ =
        PMF.pure false := by
  refine ⟨ucGame_toStatic_eq_adaptiveWorld_ofStatic .adaptive noisyBitReal staticProbeAdv
    (fun _ => {0}) ⟨{0}, staticCheckEnv, z⟩ κ rfl, ?_⟩
  change (exec noisyBitIdeal.toStatic (adaptiveProbeAdv (fun _ => {0})).toStaticUnit
    ((adaptiveProbeAdv (fun _ => {0})).initial κ) staticCheckEnv κ z).eval = PMF.pure false
  rw [exec_toStatic_eq_adaptiveExec_static_toStaticUnit noisyBitIdeal rfl
    (adaptiveProbeAdv (fun _ => {0})) staticCheckEnv κ z]
  change Machine.closeEval
    (ProbOracleComp.sample
      (adaptiveExecMachine .static noisyBitIdeal (adaptiveProbeAdv (fun _ => {0})) κ).init >>=
      fun s => Prod.fst <$> (adaptiveExecMachine .static noisyBitIdeal
        (adaptiveProbeAdv (fun _ => {0})) κ).runFrom
        (staticCheckEnv.toAdaptive κ z) s) = PMF.pure false
  erw [sample_adaptiveExecMachine_init, show (noisyBitIdeal.machine κ).init = pure false from rfl,
    ProbOracleComp.sample_pure, pure_bind,
    show ((adaptiveProbeAdv (fun _ => {0})).machine κ).init = pure () from rfl,
    ProbOracleComp.sample_pure, pure_bind]
  have hZ : staticCheckEnv.toAdaptive κ z =
      ProbOracleComp.query (spec := adaptiveExecSpec 2 Unit Bool Unit Unit) (.inr ()) >>=
        fun _ =>
          ProbOracleComp.query (spec := adaptiveExecSpec 2 Unit Bool Unit Unit)
            (.inl (.party (1 : Fin 2) ())) >>= fun (out : Option Bool) =>
            pure (out == some true) := by
    simp only [Environment.toAdaptive, staticCheckEnv, liftPartyQuery, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      OracleComp.sumHandler]
    rfl
  rw [hZ]
  erw [applyInitialCorruptions_const_onCorrupt noisyBitIdeal (fun _ _ _ => rfl)]
  dsimp only
  have hadv : Machine.liftRightProgram (adaptivePartySpec 2 Unit Bool) adaptiveProbeProg =
      ProbOracleComp.query (spec := adaptiveProtocolSpec 2 Unit Bool Unit Unit Unit)
          (.inr (.corrupt 1)) >>= fun _ =>
        ProbOracleComp.query (spec := adaptiveProtocolSpec 2 Unit Bool Unit Unit Unit)
            (.inr (.party 0 ())) >>= fun _ =>
          ProbOracleComp.query (spec := adaptiveProtocolSpec 2 Unit Bool Unit Unit Unit)
              (.inr (.net ())) >>= fun _ => pure ((), ()) := by
    simp only [Machine.liftRightProgram, adaptiveProbeProg, ProbOracleComp.query,
      OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure]
  have hrun_adv (tr : Fin 2 → List Unit) :
      ∃ tr', (adaptiveExecMachine .static noisyBitIdeal (adaptiveProbeAdv (fun _ => {0})) κ).handle
        (.inr ()) ((), { inner := false, corrupted := {0}, trace := tr }) =
        pure ((), ((), { inner := false, corrupted := {0}, trace := tr' })) := by
    change ∃ tr', Equiv.prodAssoc _ _ _ <$>
        (adaptiveRouter .static noisyBitIdeal κ {0}).runFrom
          (Machine.liftRightProgram (adaptivePartySpec 2 Unit Bool) adaptiveProbeProg)
          { inner := false, corrupted := {0}, trace := tr } =
      pure ((), ((), { inner := false, corrupted := {0}, trace := tr' }))
    erw [hadv, Machine.runFrom_bind, Machine.runFrom_query, pure_bind]
    simp only [adaptiveRouter, AdaptiveProtocol.corruptionReport, StateT.run]
    erw [Machine.runFrom_bind, Machine.runFrom_query, pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query, pure_bind]
    erw [Machine.runFrom_pure, map_pure]
    exact ⟨_, rfl⟩
  have hC : (adaptiveProbeAdv (fun _ => {0})).initial κ = {0} := rfl
  rw [hC]
  obtain ⟨tr', hadv_step⟩ := hrun_adv (fun i => [noisyBitIdeal.view κ i false])
  erw [Machine.runFrom_bind, Machine.runFrom_query, StateT.run, hadv_step, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, adaptiveExecMachine_handle_inl_party]
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  simp only [h1, ↓reduceIte, noisyBitIdeal, StateT.run, pure_bind, Machine.runFrom_pure]
  erw [pure_bind, map_pure, Machine.closeEval_pure]
  rfl

/-! ### Test 2: Universe-polymorphic (`{Resource := ULift.{1} ℕ}`) `< 1` statistical transfers -/

example :
    ∃ S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit,
      S.NoNewCorrupt ∧
      (∀ κ, (S.machine κ).IsBounded (κ + (2 ^ κ + 3))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld .static noisyBitReal (adaptiveProbeAdv (fun _ => {0})))
        (adaptiveWorld .static noisyBitIdeal S)
        (fun κ (r : ULift.{1} ℕ) test => AdaptiveEnvWithin κ r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hA : ∀ κ, ((adaptiveProbeAdv (fun _ => {0})).machine κ).IsBounded (2 ^ κ + 3) := fun κ =>
    ⟨OracleComp.IsCostBounded.pure _ (2 ^ κ + 3),
      fun _ _ => adaptiveProbeProg_isQueryBounded.mono (Nat.le_add_left 3 (2 ^ κ))⟩
  obtain ⟨S, hno, hS, hInd⟩ := adaptiveEmulatesWithin_to_static_game
    noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive
    (adaptiveProbeAdv (fun _ => {0})) (fun κ => 2 ^ κ + 3) hA
    (Resource := ULift.{1} ℕ) (Within := fun κ r test => AdaptiveEnvWithin κ r.down test)
    (fun _ r => r.down) (fun _ _ _ h => h)
  exact ⟨S, hno, fun κ => by simpa only [Polynomial.eval_X] using hS κ, hInd⟩

example :
    (∃ S_ad : AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit,
      (∀ κ, (S_ad.machine κ).IsBounded (κ + (2 ^ κ + 2))) ∧
      Game.IndistinguishableWithin
        (ucGame noisyBitReal.toStatic staticProbeAdv)
        (fun test κ => adaptiveWorld .adaptive noisyBitIdeal S_ad test.toAdaptive κ)
        (fun κ (r : ULift.{1} ℕ) test => test.corrupted = {0} ∧ ucWithinCalls κ r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0))) ∧
    (∃ S_st : AdaptiveAdversary 2 Unit Bool Unit Unit Unit Unit Unit,
      (∀ κ, (S_st.machine κ).IsBounded (κ + (2 ^ κ + 2))) ∧
      Game.IndistinguishableWithin
        (ucGame noisyBitReal.toStatic staticProbeAdv)
        (fun test κ => adaptiveWorld .static noisyBitIdeal S_st test.toAdaptive κ)
        (fun κ (r : ULift.{1} ℕ) test => test.corrupted = {0} ∧ ucWithinCalls κ r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0))) := by
  have hA : ∀ κ, (staticProbeAdv κ {0}).IsBounded (2 ^ κ + 2) := fun κ =>
    ⟨OracleComp.IsCostBounded.pure _ (2 ^ κ + 2),
      fun _ _ => staticProbeProg_isQueryBounded.mono (Nat.le_add_left 2 (2 ^ κ))⟩
  obtain ⟨S_ad, hSad, hInd_ad⟩ := adaptiveEmulatesWithin_to_staticUC_game
    noisyBitReal_adaptiveEmulates_quarter staticProbeAdv (fun _ => {0}) (fun κ => 2 ^ κ + 2) hA
    (Resource := ULift.{1} ℕ)
    (Within := fun κ r test => test.corrupted = {0} ∧ ucWithinCalls κ r.down test)
    (fun _ r => r.down) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)
  obtain ⟨S_st, hSst, hInd_st⟩ := adaptiveEmulatesWithin_to_staticUC_game
    noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive staticProbeAdv (fun _ => {0})
    (fun κ => 2 ^ κ + 2) hA (Resource := ULift.{1} ℕ)
    (Within := fun κ r test => test.corrupted = {0} ∧ ucWithinCalls κ r.down test)
    (fun _ r => r.down) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)
  exact ⟨⟨S_ad, fun κ => by simpa only [Polynomial.eval_X] using hSad κ, hInd_ad⟩,
    ⟨S_st, fun κ => by simpa only [Polynomial.eval_X] using hSst κ, hInd_st⟩⟩

example (κ : ℕ) (z : List Bool) :
    ∃ S_st : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
      (∀ κ' C', (S_st κ' C').IsBounded (κ' + (2 ^ κ' + 2))) ∧
      Game.IndistinguishableWithin
        (ucGame noisyBitReal.toStatic staticProbeAdv)
        (ucGame noisyBitIdeal.toStatic S_st)
        (fun κ' (r : ULift.{1} ℕ) test => ucWithinCalls κ' r.down test)
        (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      Game.advantage
        (ucGame noisyBitReal.toStatic staticProbeAdv ⟨{0}, staticCheckEnv, z⟩ κ)
        (ucGame noisyBitIdeal.toStatic S_st ⟨{0}, staticCheckEnv, z⟩ κ) ≤ 1 / 4 ∧
      Game.advantage
        (ucGame noisyBitReal.toStatic staticProbeAdv ⟨{0, 1}, staticCheckEnv, z⟩ κ)
        (ucGame noisyBitIdeal.toStatic S_st ⟨{0, 1}, staticCheckEnv, z⟩ κ) ≤ 1 / 4 := by
  have hA : ∀ κ' C', (staticProbeAdv κ' C').IsBounded (2 ^ κ' + 2) := fun κ' _ =>
    ⟨OracleComp.IsCostBounded.pure _ (2 ^ κ' + 2),
      fun _ _ => staticProbeProg_isQueryBounded.mono (Nat.le_add_left 2 (2 ^ κ'))⟩
  have hZ : ucWithinCalls (n := 2) (In := Unit) (Out := Bool) (AdvQ := Unit) (AdvR := Unit)
      κ 2 ⟨{0}, staticCheckEnv, z⟩ :=
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0
  obtain ⟨S_st, hS, hInd⟩ := adaptiveEmulatesWithin_to_ucGame_of_unitErasing
    (Q := noisyBitIdeal) rfl noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive
    staticProbeAdv (fun κ' => 2 ^ κ' + 2) hA
    (Resource := ULift.{1} ℕ)
    (Within := fun κ' r test => ucWithinCalls κ' r.down test) (fun _ r => r.down) (fun _ _ _ h => h)
  exact ⟨S_st, fun κ' C' => by simpa only [Polynomial.eval_X] using hS κ' C', hInd,
    hInd κ (ULift.up 2) ⟨{0}, staticCheckEnv, z⟩ hZ,
    hInd κ (ULift.up 2) ⟨{0, 1}, staticCheckEnv, z⟩ hZ⟩

private theorem staticProbeAdv_polyBounded :
    staticProbeAdv.PolyBounded (Polynomial.C 2) := by
  intro κ _
  rw [Polynomial.eval_C]
  exact ⟨OracleComp.IsCostBounded.pure _ 2, fun _ _ => staticProbeProg_isQueryBounded⟩

private theorem staticCheckEnv_polyBounded :
    staticCheckEnv.PolyBounded (Polynomial.C 2) := by
  intro κ _
  rw [Polynomial.eval_C]
  exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun _ =>
    (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      OracleComp.IsCostBounded.pure (cost := fun _ => 1) _ 0

example (κ : ℕ) (z : List Bool) :
    ∃ S_st : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
      advantage noisyBitReal.toStatic noisyBitIdeal.toStatic staticProbeAdv S_st {0}
        staticCheckEnv κ z ≤ 1 / 4 ∧
      advantage noisyBitReal.toStatic noisyBitIdeal.toStatic staticProbeAdv S_st {0, 1}
        staticCheckEnv κ z ≤ 1 / 4 := by
  have hem : EmulatesWithin noisyBitReal.toStatic noisyBitIdeal.toStatic Polynomial.X
      (fun _ _ _ => (1 / 4 : ℝ≥0)) :=
    adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing
      (Q := noisyBitIdeal) rfl noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive
  obtain ⟨S_st, _, _, _, hadv⟩ := hem Unit Unit staticProbeAdv (Polynomial.C 2)
    staticProbeAdv_polyBounded
  exact ⟨S_st, hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded κ z,
    hadv {0, 1} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded κ z⟩

private example (z : List Bool) :
    ∃ S_st : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
      advantage noisyBitReal.toStatic noisyBitIdeal.toStatic staticProbeAdv S_st {0}
        staticCheckEnv 0 z ≤ 2 ∧
      advantage noisyBitReal.toStatic noisyBitIdeal.toStatic staticProbeAdv S_st {0}
        staticCheckEnv 1 z ≤ 1 / 4 := by
  have hlarge : AdaptiveEmulatesWithin .static noisyBitReal noisyBitIdeal Polynomial.X
      (fun _ _ κ' => if κ' = 0 then (2 : ℝ≥0) else (1 / 4 : ℝ≥0)) :=
    noisyBitReal_adaptiveEmulates_quarter.static_of_adaptive.mono
      (fun _ _ κ' => by split_ifs <;> [exact (by rw [← NNReal.coe_le_coe]; norm_num); exact le_rfl])
  have hem := adaptiveEmulatesWithin_to_static_emulatesWithin_of_unitErasing
    (Q := noisyBitIdeal) rfl hlarge
  obtain ⟨S_st, _, _, _, hadv⟩ := hem Unit Unit staticProbeAdv (Polynomial.C 2)
    staticProbeAdv_polyBounded
  exact ⟨S_st,
    by simpa using hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded 0 z,
    by simpa using hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded 1 z⟩

/-! ### Test 3: Sharp `= 1` adaptive-vs-static separation & direct `not_of_lt` refutations -/

example (S : AdaptiveAdversary 2 Unit Bool Unit Unit Unit
    (AdaptiveNetQ 2 Unit Unit) (AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) :
    ∃ P Q : AdaptiveProtocol 2 Unit Bool Unit Unit Unit,
      AdaptiveEmulatesWithin .static P Q Polynomial.X (fun _ _ _ => 0) ∧
      (∃ S_st : ExecAdversary 2 Unit Bool Unit Unit Unit Unit,
        advantage P.toStatic Q.toStatic staticProbeAdv S_st {0} staticCheckEnv κ z = 0) ∧
      ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive P (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (adaptiveWorld .adaptive Q S)
        (fun κ (r : ULift.{1} ℕ) test => AdaptiveEnvWithin κ r.down test)
        (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      (∀ g : Polynomial ℕ,
        ¬ AdaptiveEmulatesWithin .adaptive P Q g (fun _ _ _ => (3 / 4 : ℝ≥0))) := by
  obtain ⟨P, Q, Z, _, _, hAdSt, hSt, hWithin, hAdv⟩ :=
    exists_unitErasing_static_eq_adaptive_advantage_one
  obtain ⟨S_st, _, _, _, hadv⟩ := hSt Unit Unit staticProbeAdv (Polynomial.C 2)
    staticProbeAdv_polyBounded
  refine ⟨P, Q, hAdSt,
    ⟨S_st, nonpos_iff_eq_zero.mp
      (hadv {0} staticCheckEnv (Polynomial.C 2) staticCheckEnv_polyBounded κ z)⟩,
    ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt κ (ULift.up 3) ⟨Z, z⟩ (hWithin κ z) ?_
    rw [hAdv S κ z]
    norm_num
  · intro g hem
    obtain ⟨S', _, _, _, hadv'⟩ := hem _ _
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) 1
      (adaptiveDummyAdversary_polyBounded (fun _ => ∅) Unit Unit)
    have hZ3 : Z.PolyBounded (Polynomial.C 3) := fun κ' z' => by
      rw [Polynomial.eval_C]
      exact hWithin κ' z'
    have hle := hadv' Z (Polynomial.C 3) hZ3 κ z
    have h1 := hAdv S' κ z
    rw [adaptiveWorld, adaptiveWorld] at h1
    rw [adaptiveAdvantage, h1] at hle
    exact absurd hle (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveToStatic
