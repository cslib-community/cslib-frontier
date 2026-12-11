/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for `CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete`

Standalone private test module verifying all `19` public declarations of
`AdaptiveStorageConcrete.lean` through `NoCorruptAdversary` witnesses and counterexamples,
zero-call `.erasing` ↔ `withWriteOnce .nonErasing` transfers, an explicit overwriting-protocol
break against `writeOnceReplayPrefixEnv` via `Game.SuccWithin.not_of_lt`, and the `otpSepTest`
`≥ 1 / 2` simulator impossibility refutation via `Game.IndistinguishableWithin.not_of_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcAdaptiveStorage

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open scoped NNReal

/-! ### 1. `NoCorruptAdversary` witnesses and counterexamples -/

private def pingNoCorruptAdv :
    AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (Fin 2 × Bool) (Option Bool) where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => do
      let r ← ProbOracleComp.query (AdaptiveNetQ.party q.1 q.2)
      pure (match r with | .party out => out | _ => none, ()) }

private def corrupt0Adv :
    AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      Unit (Option (CorruptionReport (WriteOnceView Bool Bool Unit))) where
  initial _ := ∅
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun _ _ => do
      let r ← ProbOracleComp.query (AdaptiveNetQ.corrupt (0 : Fin 2))
      pure (match r with | .corrupt rep => rep | _ => none, ()) }

private theorem pingNoCorruptAdv_noCorrupt : NoCorruptAdversary pingNoCorruptAdv := by
  intro κ q s
  dsimp only [pingNoCorruptAdv, StateT.run, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun _ => ?_⟩
  simpa using OracleComp.IsCostBounded.pure _ 0

private theorem corrupt0Adv_not_noCorrupt : ¬ NoCorruptAdversary corrupt0Adv := by
  intro h
  have hq := h 0 () ()
  dsimp only [corrupt0Adv, StateT.run, ProbOracleComp.query] at hq
  obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
  simp at hle

/-! ### 2. Monotonic tape prefixes and mutable-log refutation -/

private def replayActivateTest :
    AdaptiveTest 2 Bool Bool (AdaptiveNetQ 2 Bool Unit)
      (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit)) where
  env := fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (AdaptivePartyQ.party (1 : Fin 2) false))
    return false
  aux := []

private theorem replayActivateTest_within : AdaptiveEnvWithin 0 1 replayActivateTest :=
  (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private def brokenMutableRec (x : Bool) : PartyActivationRecord Bool Bool Unit :=
  { input := x, output := none, coins := [], postView := () }

private def brokenMutableProto :
    AdaptiveProtocol 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit) where
  machine _ := {
    State := List (PartyActivationRecord Bool Bool Unit)
    init := pure []
    handle
      | .inl (i, x) => fun s =>
          pure (none, if i.val = 1 then (if s.isEmpty then [brokenMutableRec x] else []) else s)
      | .inr () => fun s => pure ((), s) }
  view _ _ s := { current := (), tape := some s }
  onCorrupt _ _ s := s
  memory := .nonErasing

private theorem brokenMutableProto_replayPrefix_succ_eq_one :
    Game.succProbability (adaptiveWorld .adaptive brokenMutableProto
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
      ⟨writeOnceReplayPrefixEnv 0 (fun k z => replayActivateTest.env k z *> pure ()),
        replayActivateTest.aux⟩
      0) = 1 := by
  dsimp only [adaptiveWorld, writeOnceReplayPrefixEnv, replayActivateTest]
  rw [adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  let R := adaptiveRouter .adaptive brokenMutableProto 0 ∅
  let st₀ : R.State := ⟨[], ∅, fun _ => [⟨(), some []⟩]⟩
  let st₁ : R.State :=
    ⟨[brokenMutableRec false], ∅, fun _ => [⟨(), some []⟩, ⟨(), some [brokenMutableRec false]⟩]⟩
  let st₂ : R.State := ⟨st₁.inner, insert 0 st₁.corrupted, st₁.trace⟩
  let st₃ : R.State := ⟨[], st₂.corrupted, fun j => st₂.trace j ++ [⟨(), some []⟩]⟩
  have hinit : R.init.eval = PMF.pure st₀ := by
    simp [R, st₀, adaptiveRouter, brokenMutableProto, AdaptiveProtocol.applyInitialCorruptions,
      List.finRange, ProbComp.eval_pure]
  have hact1 : Machine.closeEval (R.handle (Sum.inl (AdaptivePartyQ.party 1 false)) |>.run st₀) =
      PMF.pure (none, st₁) := by
    simp [R, st₀, st₁, adaptiveRouter, brokenMutableProto, AdaptiveProtocol.recordSnapshot,
      StateT.run, Machine.closeEval_pure]
    rfl
  have hcor1 : Machine.closeEval (R.handle (Sum.inr (AdaptiveNetQ.corrupt 0)) |>.run st₁) =
      PMF.pure
        (AdaptiveNetR.corrupt (some (brokenMutableProto.corruptionReport 0 0 st₂)), st₂) := by
    simp [R, st₁, st₂, adaptiveRouter, brokenMutableProto, StateT.run, Machine.closeEval_pure]
  have hact2 : Machine.closeEval (R.handle (Sum.inl (AdaptivePartyQ.party 1 false)) |>.run st₂) =
      PMF.pure (none, st₃) := by
    simp [R, st₁, st₂, st₃, adaptiveRouter, brokenMutableProto, AdaptiveProtocol.recordSnapshot,
      StateT.run, Machine.closeEval_pure]
    rfl
  have hcor2 : Machine.closeEval (R.handle (Sum.inr (AdaptiveNetQ.corrupt 0)) |>.run st₃) =
      PMF.pure
        (AdaptiveNetR.corrupt (some (brokenMutableProto.corruptionReport 0 0 st₃)), st₃) := by
    simp [R, st₁, st₂, st₃, adaptiveRouter, brokenMutableProto, StateT.run, Machine.closeEval_pure]
  have hphase1 : Machine.closeEval
      (R.runFrom (replayActivateTest.env 0 [] *> pure ()) st₀) = PMF.pure ((), st₁) := by
    change Machine.closeEval (R.runFrom (replayActivateTest.env 0 [] >>= fun _ => pure ()) st₀) = _
    uc_norm [replayActivateTest, hact1]
  have hphase2 : Machine.closeEval
      (R.runFrom (replayActivateTest.env 0 [] *> pure ()) st₂) = PMF.pure ((), st₃) := by
    change Machine.closeEval (R.runFrom (replayActivateTest.env 0 [] >>= fun _ => pure ()) st₂) = _
    uc_norm [replayActivateTest, hact2]
  rw [hinit]
  erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind,
    hphase1, PMF.pure_bind, Machine.closeEval_runFrom_query_bind, PMF.map_bind,
    hcor1, PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind,
    hphase2, PMF.pure_bind, Machine.closeEval_runFrom_query_bind, PMF.map_bind,
    hcor2, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [st₁, st₂, st₃, AdaptiveProtocol.corruptionReport, brokenMutableProto, Game.succProbability]

private def initOtpRouterState :
    AdaptiveRouterState (WriteOnceState ((otpReal.machine 0).State) Bool Bool Unit 2)
      (WriteOnceView Bool Bool Unit) 2 :=
  { inner := { inner := (false, none), tapes := fun _ => [] }
    corrupted := ∅
    trace := fun _ => [⟨(), some []⟩] }

private theorem concrete_tapePrefix_witness
    {x : Bool × Unit × AdaptiveRouterState
        (WriteOnceState ((otpReal.machine 0).State) Bool Bool Unit 2)
        (WriteOnceView Bool Bool Unit) 2}
    (hx : x ∈ (Machine.closeEval
      ((adaptiveExecMachine .adaptive (otpReal.withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) 0).runFrom
        (otpSepTest.env 0 otpSepTest.aux) ((), initOtpRouterState))).support) :
    let ⟨_, _, rs'⟩ := x
    ([] : List (PartyActivationRecord Bool Bool Unit)) <+: rs'.inner.tapes 1 ∧
      (∅ : Finset (Fin 2)) ⊆ rs'.corrupted := by
  have hm := adaptiveExecMachine_mem_support_withWriteOnce_tapePrefix .adaptive otpReal
    .nonErasing (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) 0
    (otpSepTest.env 0 otpSepTest.aux) () initOtpRouterState hx
  exact ⟨hm.1 1, hm.2⟩

private theorem concrete_replayPrefix_and_tapePrefix :
    Game.advantage
        (writeOnceReplayPrefixGame .adaptive otpReal .nonErasing
          (fun _ => ∅) 0 replayActivateTest 0)
        (adaptiveWorld .adaptive brokenMutableProto
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
          ⟨writeOnceReplayPrefixEnv 0 (fun k z => replayActivateTest.env k z *> pure ()),
            replayActivateTest.aux⟩
          0) = 1 ∧
    ¬ Game.SuccWithin
        (fun test κ => adaptiveWorld .adaptive brokenMutableProto
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
          ⟨writeOnceReplayPrefixEnv 0 (fun k z => test.env k z *> pure ()), test.aux⟩ κ)
        AdaptiveEnvWithin (fun _ _ => 1 / 2) := by
  refine ⟨?_, Game.SuccWithin.not_of_lt 0 1 replayActivateTest replayActivateTest_within ?_⟩
  · have h0 : writeOnceReplayPrefixGame .adaptive otpReal .nonErasing
        (fun _ => ∅) 0 replayActivateTest 0 = PMF.pure false :=
      Game.succProbability_eq_zero_iff.mp <|
        le_antisymm
          (writeOnce_replayPrefix_succWithin AdaptiveEnvWithin .adaptive otpReal .nonErasing
            (fun _ => ∅) 0 0 1 replayActivateTest replayActivateTest_within)
          zero_le
    have h1 : adaptiveWorld .adaptive brokenMutableProto
        (adaptiveDummyAdversary (fun _ => ∅) Unit Unit)
        ⟨writeOnceReplayPrefixEnv 0 (fun k z => replayActivateTest.env k z *> pure ()),
          replayActivateTest.aux⟩
        0 = PMF.pure true :=
      Game.succProbability_eq_one_iff.mp brokenMutableProto_replayPrefix_succ_eq_one
    rw [h0, h1]
    exact Game.advantage_pure_of_ne Bool.false_ne_true
  · rw [brokenMutableProto_replayPrefix_succ_eq_one]
    norm_num

/-! ### 3. Concrete `.erasing` ↔ `withWriteOnce .nonErasing` transfers (`ConcreteTransfers`) -/

private theorem noCorrupt_of_isBounded_zero
    {A : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (Fin 2 × Bool) (Option Bool)} (hA : ∀ κ, (A.machine κ).IsBounded 0) :
    NoCorruptAdversary A := fun κ q s => by
  generalize hp : ((A.machine κ).handle q).run s = p
  have h0 := (hA κ).2 q s
  rw [hp] at h0
  cases h0 with
  | pure a _ => exact OracleComp.QueriesSatisfy.pure a

/-- Zero-call adversaries never corrupt, so every such adversary against
`otpReal.withWriteOnce .nonErasing` is `0`-error simulated against `otpIdeal`,
`otpIdeal.withWriteOnce .erasing`, and via `indistinguishableWithin_withWriteOnce_erasing_iff` for
`.withWriteOnce .erasing`. -/
private theorem otp_zeroCall_writeOnce_transfers
    (A : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (Fin 2 × Bool) (Option Bool)) (hA : ∀ κ, (A.machine κ).IsBounded 0) :
    Game.IndistinguishableWithin (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing) A)
        (adaptiveWorld .adaptive otpIdeal (mapNetRAdversary liftWriteOnceErasingNetR A))
        AdaptiveEnvWithin (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing) A)
        (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .erasing) A)
        AdaptiveEnvWithin (fun _ _ => 0) ∧
      ∃ S : AdaptiveAdversary 2 Bool Bool Unit Unit Unit (Fin 2 × Bool) (Option Bool),
        (∀ κ, (S.machine κ).IsBounded 0) ∧
          Game.IndistinguishableWithin (adaptiveWorld .adaptive (otpReal.withWriteOnce .erasing) A)
            (adaptiveWorld .adaptive otpIdeal S) AdaptiveEnvWithin (fun _ _ => 0) := by
  have h₁ : Game.IndistinguishableWithin
      (adaptiveWorld .adaptive (otpReal.withWriteOnce .erasing) A)
      (adaptiveWorld .adaptive otpIdeal (mapNetRAdversary liftWriteOnceErasingNetR A))
      AdaptiveEnvWithin (fun _ _ => 0) := fun κ _ test _ => by
    change Game.advantage (adaptiveExec .adaptive (otpReal.withWriteOnce .erasing) A test.env κ
      test.aux).eval (adaptiveExec .adaptive otpIdeal (mapNetRAdversary liftWriteOnceErasingNetR A)
        test.env κ test.aux).eval ≤ 0
    rw [adaptiveExec_withWriteOnce_erasing_eq .adaptive otpReal rfl,
      adaptiveExec_otpReal_eq_otpIdeal]
    simp only [Game.advantage_self, le_refl]
  have h₂ : Game.IndistinguishableWithin
      (adaptiveWorld .adaptive (otpReal.withWriteOnce .erasing) A)
      (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .erasing) A)
      AdaptiveEnvWithin (fun _ _ => 0) :=
    otpReal_withWriteOnce_erasing_indistinguishableWithin AdaptiveEnvWithin .adaptive A
  have hRHS : ∀ A' : AdaptiveAdversary 2 Bool Bool Unit Unit Unit (Fin 2 × Bool) (Option Bool),
      (∀ κ, (A'.machine κ).IsBounded 0) →
      ∃ S : AdaptiveAdversary 2 Bool Bool Unit Unit Unit (Fin 2 × Bool) (Option Bool),
        (∀ κ, (S.machine κ).IsBounded 0) ∧
        Game.IndistinguishableWithin (adaptiveWorld .adaptive otpReal A')
          (adaptiveWorld .adaptive otpIdeal S) AdaptiveEnvWithin (fun _ _ => 0) :=
    fun A' hA' => ⟨A', hA', otpReal_erasing_indistinguishableWithin AdaptiveEnvWithin .adaptive A'⟩
  have hno : NoCorruptAdversary A := noCorrupt_of_isBounded_zero hA
  refine ⟨?_, ?_, (indistinguishableWithin_withWriteOnce_erasing_iff AdaptiveEnvWithin .adaptive
    otpReal rfl otpIdeal (fun _ => 0) (fun _ => 0) (fun _ _ => 0)).mpr hRHS A hA⟩
  · rw [adaptiveWorld_withWriteOnce_eq_of_noCorrupt .adaptive otpReal A hno]
    exact h₁
  · rw [adaptiveWorld_withWriteOnce_eq_of_noCorrupt .adaptive otpReal A hno]
    exact h₂

/-! ### 4. Concrete `otpExtractCoin` checks and `otpSepTest` refutation -/

private def emptyCoinsReport (t : Option (List (PartyActivationRecord Bool Bool Unit))) :
    CorruptionReport (WriteOnceView Bool Bool Unit) :=
  { current := { current := (), tape := t }, history := none }

private def sampleCoinRecord : PartyActivationRecord Bool Bool Unit :=
  { input := false, output := some true, coins := [⟨1, 0⟩], postView := () }

private theorem concrete_otpExtractCoin :
    otpExtractCoin (emptyCoinsReport (some [sampleCoinRecord])) = some true ∧
    otpExtractCoin (emptyCoinsReport none) = none :=
  ⟨rfl, rfl⟩

private theorem concrete_otpSep_exact_refutation
    (S : AdaptiveAdversary 2 Bool Bool Unit Unit (WriteOnceView Bool Bool Unit)
      (AdaptiveNetQ 2 Bool Unit) (AdaptiveNetR Bool Unit (WriteOnceView Bool Bool Unit))) :
    ¬ AdaptiveEnvWithin 0 3 ⟨otpSepEnv, []⟩ ∧
    Game.failProbability
        (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) otpSepTest 0) = 0 ∧
    1 / 2 ≤ Game.failProbability
        (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .nonErasing) S otpSepTest 0) ∧
    ¬ Game.IndistinguishableWithin
        (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing)
          (adaptiveDummyAdversary (fun _ => ∅) Unit Unit))
        (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .nonErasing) S)
        AdaptiveEnvWithin (fun _ _ => 1 / 3) := by
  have hsumReal := Game.succProbability_add_failProbability
    (adaptiveWorld .adaptive (otpReal.withWriteOnce .nonErasing)
      (adaptiveDummyAdversary (fun _ => ∅) Unit Unit) otpSepTest 0)
  have hsumIdeal := Game.succProbability_add_failProbability
    (adaptiveWorld .adaptive (otpIdeal.withWriteOnce .nonErasing) S otpSepTest 0)
  refine ⟨?_, ?_, ?_,
    Game.IndistinguishableWithin.not_of_lt 0 4 otpSepTest (otpSepTest_within (le_refl 4))
      (lt_of_lt_of_le (by norm_num) (advantage_otpSep_ge_half 0 S))⟩
  · intro h
    dsimp only [AdaptiveEnvWithin, otpSepEnv, ProbOracleComp.query] at h
    obtain ⟨_, h1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    obtain ⟨_, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h1 none)
    obtain ⟨_, h3⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h2 none)
    obtain ⟨h4, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (h3 (.corrupt none))
    simp at h4
  · rw [succProbability_otpSep_real_eq_one 0] at hsumReal
    simpa using hsumReal
  · have hle : (Game.succProbability (adaptiveWorld .adaptive
        (otpIdeal.withWriteOnce .nonErasing) S otpSepTest 0) : ℝ) ≤ 1 / 2 := by
      simpa using NNReal.coe_le_coe.mpr (succProbability_otpSep_ideal_le_half 0 S)
    have hsumR := congrArg ((↑) : ℝ≥0 → ℝ) hsumIdeal
    simp only [NNReal.coe_add, NNReal.coe_one] at hsumR
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith

end CslibFrontierTests.Crypto.ConcreteUcAdaptiveStorage
