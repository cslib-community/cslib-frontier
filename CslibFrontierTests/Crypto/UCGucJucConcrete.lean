/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
public import CslibFrontier.Crypto.Protocols.UC.JointStateConcrete
public import CslibFrontierTests.Crypto.UCGlobalSetup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.Negligible

/-!
# Concrete-security tests for Global-Setup UC and Joint-State UC

Checked witnesses exercising `CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete` and
`CslibFrontier.Crypto.Protocols.UC.JointStateConcrete`:
- Concrete GUC query-budget arithmetic (`gAbsorbBound`, `gCompSimBound`, `gComposeBound`),
  reflexivity, monotonicity, transitivity, dummy-adversary completeness, and `Within` /
  asymptotic compatibility bridges (`GEmulatesDummyWithin.toConcrete`, `GEmulatesWithin.toConcrete`,
  `GEmulatesConcrete.toWithin`, `GEmulatesConcrete.gEmulates`).
- Concrete shared-setup composition (`GEmulatesDummyConcrete.compose`, `GEmulatesConcrete.compose`)
  and concrete `1 / 2` global-vs-local non-programmability separation
  (`not_gRealizesConcrete_coinSetup_quarter`, `localCoinProto_concrete_zero_error`), plus
  non-vacuity separation between `coinReaderProto` and `indepCoinFunc` under `xorWithCoin`.
- Concrete JUC `0`-error relabelling steps (`m = 4`, `m = 100`), **tight factor-`1` concrete
  multi-session JUC composition** at `m = 100, κ = 3` (`1 / 16 < 1` vs vacuous `100 / 16 > 1`),
  compatibility bridges (`compose_toJoint_to_emulatesWithin`, `compose_toJoint_to_emulates`), and
  negative non-vacuity (`1 / 2 > 1 / 4`).
-/

public section

namespace CslibFrontierTests.Crypto.UCGucJucConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC CslibFrontierTests.Crypto.UCGlobalSetup
open scoped NNReal ENNReal

/-! ### Part 1: Concrete Global-Setup UC (GUC / EUC) tests -/

/-- Exact concrete GUC resource-transformer arithmetic (`gAbsorbBound`, `gCompSimBound`,
`gComposeBound`). -/
theorem gBounds_concrete_arithmetic :
    gAbsorbBound 10 3 = 54 ∧ gCompSimBound 4 3 = 23 ∧ gComposeBound 2 1 = 11 :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete dummy-adversary self-emulation, budget monotonicity, and concrete `GEmulatesConcrete`
completeness/refl/trans on `coinReaderProto`. -/
theorem coinReaderProto_gEmulatesConcrete_basics :
    GEmulatesDummyConcrete coinSetup coinReaderProto coinReaderProto (fun _ => 3)
      (fun _ _ => 1 / 16) ∧
      GEmulatesConcrete coinSetup coinReaderProto coinReaderProto
        (fun _ qA => gCompSimBound 1 qA) (fun _ _ _ => 0) ∧
      GEmulatesDummyConcrete coinSetup coinReaderProto coinReaderProto
        (fun _ => gCompSimBound 1 1) (fun _ _ => 0) := by
  have hReflD : GEmulatesDummyConcrete coinSetup coinReaderProto coinReaderProto
      (fun _ => 1) (fun _ _ => 0) :=
    GEmulatesDummyConcrete.refl coinSetup coinReaderProto
  have hMono : GEmulatesDummyConcrete coinSetup coinReaderProto coinReaderProto
      (fun _ => 3) (fun _ _ => 1 / 16) :=
    hReflD.mono (fun _ => (by decide : 1 ≤ 3)) (fun _ _ => by norm_num)
  have hComp := hReflD.gEmulatesConcrete
  have hTrans := (GEmulatesConcrete.refl coinSetup coinReaderProto).trans hComp
  exact ⟨hMono, hComp, hTrans.gEmulatesDummyConcrete.mono (fun _ => le_rfl) (fun _ _ => by simp)⟩

/-- Concrete shared-setup composition for `xorWithCoin` over `coinReaderProto` plus round-trip
bridges back to `GEmulatesWithin` and `GEmulates`. -/
theorem xorWithCoin_gEmulatesConcrete_compose :
    GEmulatesDummyConcrete coinSetup (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto) (fun _ => 2) (fun _ _ => 0) ∧
      GEmulatesConcrete coinSetup (gCompose xorWithCoin coinReaderProto)
        (gCompose xorWithCoin coinReaderProto)
        (fun _ qA => gCompSimBound 2 qA) (fun _ _ _ => 0) ∧
      GEmulatesWithin coinSetup (gCompose xorWithCoin coinReaderProto)
        (gCompose xorWithCoin coinReaderProto) (Polynomial.X * 4 + 3) (fun _ _ _ => 0) ∧
      GEmulates coinSetup (gCompose xorWithCoin coinReaderProto)
        (gCompose xorWithCoin coinReaderProto) := by
  have hρ : ∀ κ C, (xorWithCoin κ C).IsBounded 2 := fun κ C => by
    simpa only [Polynomial.eval_ofNat] using xorWithCoin_polyBounded κ C
  have hReflD := GEmulatesDummyConcrete.refl coinSetup coinReaderProto
  have hCD := hReflD.compose hρ
  have hCE : GEmulatesConcrete coinSetup (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto)
      (fun _ qA => gCompSimBound 2 qA) (fun _ _ _ => 0) :=
    (GEmulatesConcrete.refl coinSetup coinReaderProto).compose hρ
  have hCE' := hCE.mono
    (g' := fun κ qA => (Polynomial.X * 4 + 3 : Polynomial ℕ).eval (κ + qA))
    (fun κ qA => by
      simp only [gCompSimBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega)
    (fun _ _ _ => le_rfl)
  have hWithin : GEmulatesWithin coinSetup (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto) (Polynomial.X * 4 + 3) (fun _ _ _ => 0) :=
    hCE'.toWithin
  have hAsym : GEmulates coinSetup (gCompose xorWithCoin coinReaderProto)
      (gCompose xorWithCoin coinReaderProto) :=
    hCE.gEmulates (fun pA => ⟨pA * 4 + 3, fun κ => by simp [gCompSimBound]⟩)
      (fun _ _ => by intro c; simp)
  exact ⟨hCD, hCE, hWithin, hAsym⟩

/-- Compatibility check: `GEmulatesDummyWithin.toConcrete` and `GEmulatesWithin.toConcrete`
convert polynomial GUC emulation witnesses into concrete ones. -/
theorem within_toConcrete_roundtrip :
    GEmulatesDummyConcrete coinSetup coinReaderProto coinReaderProto
      (fun κ => (1 : Polynomial ℕ).eval κ) (fun _ _ => 0) ∧
      GEmulatesConcrete coinSetup coinReaderProto coinReaderProto
        (fun κ qA => (Polynomial.X : Polynomial ℕ).eval (κ + qA)) (fun _ _ _ => 0) := by
  have hDW : GEmulatesDummyWithin coinSetup coinReaderProto coinReaderProto 1 (fun _ _ => 0) :=
    ⟨gDummyAdversary 1 _ _ _, fun κ C => gDummyAdversary_polyBounded 1 _ _ _ κ C,
      fun _ _ _ _ _ _ => by simp [gAdvantage]⟩
  exact ⟨GEmulatesDummyWithin.toConcrete hDW,
    GEmulatesWithin.toConcrete (GEmulatesWithin.refl coinSetup coinReaderProto)⟩

/-- Concrete `1 / 2` global-setup non-programmability refutation at `κ = 0`, `qA = 1`, `qZ = 2`:
`coinReaderProto` cannot concretely GUC-realize `indepCoinFunc` with error `< 1 / 2`. -/
theorem not_gRealizesConcrete_coinSetup_quarter (simOverhead : ℕ → ℕ → ℕ) :
    ¬ GRealizesConcrete coinSetup coinReaderProto indepCoinFunc simOverhead
      (fun _ _ _ => (1 : ℝ≥0) / 4) :=
  not_gRealizesConcrete_coinSetup simOverhead (fun _ _ _ => 1 / 4) 0 (by norm_num)

/-- Concrete positive local-setup contrast: `localCoinProto` is concretely indistinguishable from
`indepCoinFunc.toProtocol` with error `0` against the dummy adversary (`qA = 1`). -/
theorem localCoinProto_concrete_zero_error :
    ∃ S : ExecAdversary 1 Unit Bool Unit Unit (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit),
      (∀ κ C, (S κ C).IsBounded (κ + 1)) ∧
      Game.IndistinguishableWithin
        (fun (t : Finset (Fin 1) × Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit)
            (RoutedNetR Bool Unit) × List Bool) κ =>
          (exec localCoinProto (dummyAdversary 1 _ _) t.1 t.2.1 κ t.2.2).eval)
        (fun (t : Finset (Fin 1) × Environment 1 Unit Bool (RoutedNetQ 1 Unit Unit)
            (RoutedNetR Bool Unit) × List Bool) κ =>
          (exec indepCoinFunc.toProtocol S t.1 t.2.1 κ t.2.2).eval)
        (fun κ qZ t => OracleComp.IsQueryBounded (t.2.1 κ t.2.2) qZ)
        (fun _ _ => 0) :=
  localCoinProto_concrete_indistinguishableWithin (dummyAdversary 1 _ _) (fun _ => 1)
    fun κ C => by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 1 _ _ κ C

/-- Non-vacuity witness for `gCompose` and `gWithinQueries`: composing `xorWithCoin` with
`coinReaderProto` differs from composing `xorWithCoin` with `indepCoinFunc.toGlobalProtocol` by
exact advantage `1 / 2 > 1 / 4` at `qZ = 1` for every simulator `S`. -/
theorem not_gCompose_xorWithCoin_indepCoin_quarter
    (S : GlobalExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit)
      (Unit ⊕ RoutedNetR Bool Unit) (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) (netSpec Unit Bool)) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame coinSetup (gCompose xorWithCoin coinReaderProto))
      (gGame coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S)
      gWithinQueries (fun _ _ => (1 : ℝ≥0) / 4) := by
  intro hInd
  let test : GlobalTest 1 Unit Bool (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) (netSpec Unit Bool) :=
    ⟨∅, askPartyG, []⟩
  have hqZ : gWithinQueries 0 1 test := by
    have h := @askPartyG_polyBounded (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) 0 []
    simpa only [gWithinQueries, Polynomial.eval_one, test] using h
  have hle := hInd 0 1 test hqZ
  have hR : (gDummyGame coinSetup (gCompose xorWithCoin coinReaderProto) test 0) true = 1 := by
    dsimp only [gDummyGame, gGame, test]
    rw [eval_gExec_xorWithCoin_coinReader]
    simp
  have hI : (gGame coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S test 0) true =
      (1 / 2 : ℝ≥0∞) := by
    simpa [gGame, test] using eval_gExec_xorWithCoin_indepCoin S 0 [] true
  have hadv : Game.advantage (gDummyGame coinSetup (gCompose xorWithCoin coinReaderProto) test 0)
      (gGame coinSetup (gCompose xorWithCoin indepCoinFunc.toGlobalProtocol) S test 0) = 1 / 2 := by
    simp only [Game.advantage, Game.succProbability, hR, hI, ENNReal.toNNReal_one,
      ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]
    rw [← NNReal.coe_inj]
    rw [coe_nndist, NNReal.dist_eq]
    norm_num
  rw [hadv] at hle
  have hleR : (1 / 2 : ℝ) ≤ 1 / 4 := by exact_mod_cast hle
  norm_num at hleR

/-! ### Part 2: Concrete Joint-State UC (JUC) tests -/

/-- Exact concrete JUC resource-transformer arithmetic (`ucAbsorbBound`, `ucCompSimBound`). -/
theorem ucBounds_concrete_arithmetic :
    ucAbsorbBound 10 3 = 54 ∧ ucCompSimBound 4 3 = 19 :=
  ⟨rfl, rfl⟩

/-- Per-session relay state for the test joint-state relay functionality. -/
structure TagRelayState : Type where
  /-- Last latched Boolean output (`some true` once triggered). -/
  last : Option Bool := none
  deriving DecidableEq

/-- Transition function of `tagRelayFunc`: `b = true` latches `some true`; `b = false` reads. -/
@[expose] def tagRelayStep (b : Bool) (s : TagRelayState) : Option Bool × TagRelayState :=
  if b then (some true, { last := some true }) else (s.last, s)

/-- Ideal relay functionality (`n = 2` parties) used in concrete JUC tests. -/
@[expose] def tagRelayFunc : IdealFunctionality 2 Bool Bool Unit Unit where
  State := TagRelayState
  init := fun _ _ => pure { last := none }
  onInput := fun _ b s => pure (tagRelayStep b s)
  onBackdoor := fun () s => pure ((), s)

/-- Shared state of `tagFaultyJointProto`: one global fault coin and lazy per-session state. -/
structure TagFaultyState (m : ℕ) : Type where
  /-- Global fault bit (`true` with probability `1 / 2 ^ (κ + 1)`). -/
  bad : Bool
  /-- Per-session relay state table across `Fin m`. -/
  sessions : Fin m → Option TagRelayState

/-- Joint-state protocol implementing `m` sessions of `tagRelayFunc` with single joint error
`1 / 2 ^ (κ + 1)`. -/
@[expose] def tagFaultyJointProto (m : ℕ) :
    Protocol 2 (SubSessionInput (Fin m) Bool) Bool (SubSessionBackdoor (Fin m) Unit) Unit :=
  fun κ _ =>
    { State := TagFaultyState m
      init := do
        let r ← ProbComp.unifFin (2 ^ (κ + 1) - 1)
        pure { bad := decide (r.val = 0), sessions := fun _ => none }
      handle
        | .inl (_, req) => fun s =>
            let cur := (s.sessions req.ssid).getD { last := none }
            let step := if s.bad then (some false, cur) else tagRelayStep req.input cur
            pure (step.1, { s with sessions := Function.update s.sessions req.ssid (some step.2) })
        | .inr req => fun s =>
            let cur := (s.sessions req.ssid).getD { last := none }
            pure ((), { s with sessions := Function.update s.sessions req.ssid (some cur) }) }

/-- Multi-session outer hybrid querying sub-sessions `0` and `m - 1` and taking their AND. -/
@[expose] def tagOrOuter (m : ℕ) (hm : 1 < m) :
    MultiHybridProtocol m 2 Bool Bool Unit Unit Bool Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl (p, b) => fun s => do
          let x₀ ← ProbOracleComp.query ⟨⟨0, by omega⟩, p, b⟩
          let x₁ ← ProbOracleComp.query ⟨⟨m - 1, by omega⟩, p, b⟩
          pure (some (x₀.getD false && x₁.getD false), s)
      | .inr () => fun s => pure ((), s) }

private theorem tagOrOuter_polyBounded (m : ℕ) (hm : 1 < m) :
    (tagOrOuter m hm).PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨(OracleComp.IsCostBounded.pure _ 0).mono (by simp), fun q _ => ?_⟩
  cases q with
  | inl pb =>
    exact ((OracleComp.IsCostBounded.query (Sum.inr (⟨⟨0, by omega⟩, pb.1, pb.2⟩ :
        SubSessionCall m 2 Bool))).bind fun _ =>
      (OracleComp.IsCostBounded.query (Sum.inr (⟨⟨m - 1, by omega⟩, pb.1, pb.2⟩ :
        SubSessionCall m 2 Bool))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  | inr _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem tagOrOuter_isBounded (m : ℕ) (hm : 1 < m) :
    ∀ κ C, ((tagOrOuter m hm) κ C).IsBounded 2 := fun κ C => by
  simpa only [Polynomial.eval_ofNat] using tagOrOuter_polyBounded m hm κ C

private theorem runFrom_tagFaultyJointProto_false (m : ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 (SubSessionInput (Fin m) Bool) Bool
      (RoutedNetQ 2 (SubSessionInput (Fin m) Bool) (SubSessionBackdoor (Fin m) Unit))
      (RoutedNetR Bool Unit)) Bool)
    (t : Fin m → Option TagRelayState) :
    Prod.fst <$> (corruptRouter C (tagFaultyJointProto m κ C)).runFrom prog
        { bad := false, sessions := t } =
      Prod.fst <$> (corruptRouter C (tagRelayFunc.multiSessionProtocol (Fin m) κ C)).runFrom
        prog t := by
  let f : (tagRelayFunc.multiSessionProtocol (Fin m) κ C).State →
      (tagFaultyJointProto m κ C).State := fun s => { bad := false, sessions := s }
  have hHandle : ∀ q (s : Fin m → Option TagRelayState),
      ((tagFaultyJointProto m κ C).handle q).run (f s) =
        Prod.map _root_.id f <$>
          ((tagRelayFunc.multiSessionProtocol (Fin m) κ C).handle q).run s := by
    rintro (⟨i, req⟩ | req) s
    · dsimp only [tagFaultyJointProto, IdealFunctionality.multiSessionProtocol, lazySessionStep,
        tagRelayFunc, StateT.run, f]
      cases s req.ssid <;> cases req.input <;>
        simp only [Option.getD_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.sample_pure, pure_bind, map_pure, Prod.map_apply, id_eq]
    · dsimp only [tagFaultyJointProto, IdealFunctionality.multiSessionProtocol, lazySessionStep,
        tagRelayFunc, StateT.run, f]
      cases s req.ssid <;>
        simp only [Option.getD_none, Option.getD_some, ProbOracleComp.sample_pure, pure_bind,
          map_pure, Prod.map_apply, id_eq]
  rw [Machine.runFrom_map_state
    (corruptRouter C (tagFaultyJointProto m κ C))
    (corruptRouter C (tagRelayFunc.multiSessionProtocol (Fin m) κ C))
    f
    (handle_corruptRouter_map_state C (tagFaultyJointProto m κ C)
      (tagRelayFunc.multiSessionProtocol (Fin m) κ C) f hHandle)
    prog t,
    Functor.map_map]
  rfl

/-- For every `m : ℕ`, `tagFaultyJointProto m` concretely realizes
`tagRelayFunc.multiSessionProtocol (Fin m)` with single joint error `1 / 2 ^ (κ + 1)`
(independent of `m` and independent of `qZ`). -/
private theorem tagFaultyJointProto_concrete_realizes (m : ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (tagFaultyJointProto m))
      (ucGame (tagRelayFunc.multiSessionProtocol (Fin m)) (dummyAdversary 2 _ _))
      ucWithinQueries (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 1)) := by
  intro κ qZ test hZ
  dsimp only [ucDummyGame, ucGame]
  change advantage (tagFaultyJointProto m) (tagRelayFunc.multiSessionProtocol (Fin m))
    (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) test.corrupted test.env κ test.aux ≤ _
  simp only [advantage, exec_dummyAdversary, Machine.run, Machine.link, corruptRouter,
    tagFaultyJointProto, IdealFunctionality.multiSessionProtocol, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, pure_bind, bind_assoc, Machine.closeProgram_map,
    Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_unifFin]
  refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ _ fun r hr => ?_).trans_eq ?_
  · have hne : r.val ≠ 0 := by simpa using Fin.val_ne_of_ne hr
    simp only [hne, decide_false, ← ProbComp.eval_map, ← Machine.closeProgram_map]
    exact congrArg (fun p => (Machine.closeProgram p).eval)
      (runFrom_tagFaultyJointProto_false m test.corrupted κ _ _)
  · simp [Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_pow (κ + 1) 2 (by decide)), one_div]

/-- Concrete `0`-error JUC relabelling step checks at `m = 4` and `m = 100` using
`toJoint_multiSession_indistinguishableWithin`, `multiSession_toJoint_indistinguishableWithin`,
and `toJoint_multiSessionProtocol_indistinguishableWithin`. -/
theorem tagOrOuter_relabelling_zero_error :
    (Game.IndistinguishableWithin
      (ucGame (compose (tagOrOuter 4 (by omega)).toJoint
        (tagRelayFunc.multiSession (Fin 4)).toProtocol) (dummyAdversary 2 _ _))
      (ucGame (composeMulti (tagOrOuter 4 (by omega)) tagRelayFunc.toProtocol)
        (jointDemux (dummyAdversary 2 _ _)))
      ucWithinQueries (fun _ _ => 0)) ∧
      (Game.IndistinguishableWithin
        (ucGame (composeMulti (tagOrOuter 100 (by omega)) tagRelayFunc.toProtocol)
          (dummyAdversary 2 _ _))
        (ucGame (compose (tagOrOuter 100 (by omega)).toJoint
          (tagRelayFunc.multiSession (Fin 100)).toProtocol) (jointMux (dummyAdversary 2 _ _)))
        ucWithinQueries (fun _ _ => 0)) ∧
      (Game.IndistinguishableWithin
        (ucGame (compose (tagOrOuter 100 (by omega)).toJoint
          (tagRelayFunc.multiSessionProtocol (Fin 100))) (dummyAdversary 2 _ _))
        (ucGame (composeMulti (tagOrOuter 100 (by omega)) tagRelayFunc.toProtocol)
          (jointDemux (dummyAdversary 2 _ _)))
        ucWithinQueries (fun _ _ => 0)) := by
  have h1 := toJoint_multiSession_indistinguishableWithin (tagOrOuter 4 (by omega)) tagRelayFunc
    (dummyAdversary 2 _ _) 1 fun κ C => by
      simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C
  have h2 := multiSession_toJoint_indistinguishableWithin (tagOrOuter 100 (by omega)) tagRelayFunc
    (dummyAdversary 2 _ _) 1 fun κ C => by
      simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C
  have h3 := toJoint_multiSessionProtocol_indistinguishableWithin (tagOrOuter 100 (by omega))
    tagRelayFunc (dummyAdversary 2 _ _) 1 fun κ C => by
      simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C
  exact ⟨h1.2, h2.2, h3.2⟩

/-- **Tight factor-`1` multi-session concrete JUC composition witness (`m = 100`, `κ = 3`):**
substituting `tagFaultyJointProto 100` into `(tagOrOuter 100 _).toJoint` yields simulator budget
`ucCompSimBound 2 1 = 5` and **tight error `1 / 16 < 1`** at `κ = 3`, `qZ = 10`, avoiding the
vacuous hybrid union bound `100 * (1 / 16) > 1`. -/
theorem tagOrOuter_juc_tight_factor_one_100 :
    ∃ S_out : ExecAdversary 2 Bool Bool
        (MultiNetQ 100 Unit (RoutedNetQ 2 Bool Unit)) (Unit ⊕ RoutedNetR Bool Unit)
        (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 100) Bool)
          (SubSessionBackdoor (Fin 100) Unit)))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
      (∀ κ C, (S_out κ C).IsBounded 5) ∧
      Game.IndistinguishableWithin
        (ucGame (compose (tagOrOuter 100 (by omega)).toJoint (tagFaultyJointProto 100))
          (dummyAdversary 2 _ _))
        (ucGame (composeMulti (tagOrOuter 100 (by omega)) tagRelayFunc.toProtocol) S_out)
        ucWithinQueries (fun κ _ => (1 : ℝ≥0) / 2 ^ (κ + 1)) ∧
      ((1 : ℝ≥0) / 2 ^ (3 + 1) < 1 ∧ (1 : ℝ≥0) < 100 * ((1 : ℝ≥0) / 2 ^ (3 + 1))) := by
  have hDumSub : ∀ κ C,
      ((dummyAdversary 2 (RoutedNetQ 2 (SubSessionInput (Fin 100) Bool)
          (SubSessionBackdoor (Fin 100) Unit)) (RoutedNetR Bool Unit)) κ C).IsBounded 1 :=
    fun κ C => by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C
  have hDumOut : ∀ κ C,
      ((dummyAdversary 2 (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 100) Bool)
          (SubSessionBackdoor (Fin 100) Unit)))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) κ C).IsBounded 1 :=
    fun κ C => by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C
  have hRes := compose_toJoint_indistinguishableWithin
    (ρ := tagOrOuter 100 (by omega)) (F := tagRelayFunc) (ρHat := tagFaultyJointProto 100)
    (S_D := dummyAdversary 2 _ _) (tagOrOuter_isBounded 100 (by omega)) hDumSub
    (tagFaultyJointProto_concrete_realizes 100) (dummyAdversary 2 _ _) hDumOut
  refine ⟨_, fun κ C => ?_, hRes.2, by norm_num, by norm_num⟩
  simpa only [ucCompSimBound] using hRes.1 κ C

/-- Compatibility check: lifting the concrete JUC bound on `tagFaultyJointProto 4` back to
`EmulatesWithin` and asymptotic `Emulates`. -/
theorem tagOrOuter_juc_to_within_and_emulates :
    EmulatesWithin
      (compose (tagOrOuter 4 (by omega)).toJoint (tagFaultyJointProto 4))
      (composeMulti (tagOrOuter 4 (by omega)) tagRelayFunc.toProtocol)
      (compSimPoly 2) (fun _ _ κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) ∧
      Emulates
        (compose (tagOrOuter 4 (by omega)).toJoint (tagFaultyJointProto 4))
        (composeMulti (tagOrOuter 4 (by omega)) tagRelayFunc.toProtocol) := by
  have hW := compose_toJoint_to_emulatesWithin (ρ := tagOrOuter 4 (by omega)) (F := tagRelayFunc)
    (ρHat := tagFaultyJointProto 4) (S_D := dummyAdversary 2 _ _) (pρ := 2) (pD := 1)
    (tagOrOuter_polyBounded 4 (by omega)) (dummyAdversary_polyBounded 2 _ _)
    (tagFaultyJointProto_concrete_realizes 4)
  have hNeg : ∀ pZ : Polynomial ℕ, Negligible (fun κ => (1 : ℝ≥0) / 2 ^ (κ + 1)) :=
    fun _ => by negligible
  have hE := compose_toJoint_to_emulates (ρ := tagOrOuter 4 (by omega)) (F := tagRelayFunc)
    (ρHat := tagFaultyJointProto 4) (S_D := dummyAdversary 2 _ _) (pρ := 2) (pD := 1)
    (tagOrOuter_polyBounded 4 (by omega)) (dummyAdversary_polyBounded 2 _ _)
    (tagFaultyJointProto_concrete_realizes 4) hNeg
  exact ⟨by simpa only [one_add_one_eq_two] using hW, hE⟩

private def zTagJoint (m : ℕ) : Environment 2 Bool Bool
    (RoutedNetQ 2 Bool
      (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin m) Bool) (SubSessionBackdoor (Fin m) Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := fun _ _ => do
  let res ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), true))
  pure (!(res.getD false))

/-- Non-vacuity JUC witness at `m = 4`, `κ = 0`, `qZ = 1`: `compose (tagOrOuter 4).toJoint
(tagFaultyJointProto 4)` differs from `composeMulti (tagOrOuter 4) tagRelayFunc.toProtocol` by
exact advantage `1 / 2 > 1 / 4`. -/
theorem not_tagFaultyJointCompose_quarter :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (compose (tagOrOuter 4 (by omega)).toJoint (tagFaultyJointProto 4)))
      (ucGame (composeMulti (tagOrOuter 4 (by omega)) tagRelayFunc.toProtocol)
        (jointDemux (dummyAdversary 2 _ _)))
      ucWithinQueries (fun _ _ => (1 : ℝ≥0) / 4) := by
  intro hInd
  have hLink : (routeCorrupt (∅ : Finset (Fin 2))
      (hybridWrap (NQ := RoutedNetQ 2 (SubSessionInput (Fin 4) Bool)
        (SubSessionBackdoor (Fin 4) Unit)) (NR := RoutedNetR Bool Unit)
        ((tagOrOuter 4 (by omega)).toJoint 0 ∅))).link
        (ProbOracleComp.query (Sum.inl ((0 : Fin 2), true)) >>= fun res =>
          pure (!(res.getD false))) =
      (ProbOracleComp.query (spec := protocolSpec 2 (SubSessionInput (Fin 4) Bool) Bool
          (RoutedNetQ 2 (SubSessionInput (Fin 4) Bool) (SubSessionBackdoor (Fin 4) Unit))
          (RoutedNetR Bool Unit)) (Sum.inl ((0 : Fin 2), ⟨(0 : Fin 4), true⟩)) >>= fun x₀ =>
        ProbOracleComp.query (Sum.inl ((0 : Fin 2), ⟨(3 : Fin 4), true⟩)) >>= fun x₁ =>
          pure (!(x₀.getD false && x₁.getD false))) := by
    rw [Machine.link]
    erw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      routeCorrupt_handle_inl]
  have hReal : (exec (compose (tagOrOuter 4 (by omega)).toJoint (tagFaultyJointProto 4))
      (dummyAdversary 2 _ _) ∅ (zTagJoint 4) 0 []).eval true = (2 : ENNReal)⁻¹ := by
    rw [exec_dummyAdversary]
    simp only [zTagJoint, compose, corruptRouter_comp, Machine.run_comp]
    rw [hLink]
    simp only [Machine.run, Machine.link, corruptRouter, tagFaultyJointProto,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, pure_bind, bind_assoc,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_map, Machine.closeProgram_pure, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.pure_map]
    simp [tagRelayStep, PMF.bind_apply, Probability.PMF.uniformOfFintype_apply, tsum_fintype,
      Fin.sum_univ_two]
  have hIdeal : (exec (composeMulti (tagOrOuter 4 (by omega)) tagRelayFunc.toProtocol)
      (jointDemux (dummyAdversary 2 _ _)) ∅ (zTagJoint 4) 0 []).eval true = 0 := by
    rw [← exec_compose_toJoint_multiSessionProtocol, exec_dummyAdversary]
    simp only [zTagJoint, compose, corruptRouter_comp, Machine.run_comp]
    rw [hLink]
    simp only [Machine.run, Machine.link, corruptRouter, IdealFunctionality.multiSessionProtocol,
      lazySessionStep, tagRelayFunc, tagRelayStep, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Finset.notMem_empty, ↓reduceIte,
      ProbOracleComp.sample_pure, pure_bind, id_eq,
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Machine.closeProgram_map, Machine.closeProgram_pure, ProbComp.eval_map, ProbComp.eval_pure,
      Option.getD_some, Bool.and_self, Bool.not_true, PMF.pure_map, PMF.pure_apply,
      Bool.true_eq_false]
  let test : UCTest 2 Bool Bool
      (RoutedNetQ 2 Bool (Unit ⊕ RoutedNetQ 2 (SubSessionInput (Fin 4) Bool)
        (SubSessionBackdoor (Fin 4) Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := ⟨∅, zTagJoint 4, []⟩
  have hZ : ucWithinQueries 0 1 test := by
    dsimp only [ucWithinQueries, zTagJoint, test]
    exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl ((0 : Fin 2), true)))).bind
      fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  have hle := hInd 0 1 test hZ
  have hadv : Game.advantage
      (ucDummyGame (compose (tagOrOuter 4 (by omega)).toJoint (tagFaultyJointProto 4)) test 0)
      (ucGame (composeMulti (tagOrOuter 4 (by omega)) tagRelayFunc.toProtocol)
        (jointDemux (dummyAdversary 2 _ _)) test 0) = 1 / 2 := by
    simp only [ucDummyGame, ucGame, Game.advantage, Game.succProbability, hReal, hIdeal,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_zero, test]
    norm_num
  rw [hadv] at hle
  have hleR : (1 / 2 : ℝ) ≤ 1 / 4 := by exact_mod_cast hle
  norm_num at hleR

end CslibFrontierTests.Crypto.UCGucJucConcrete
