/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.Equiv
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.RealSep
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.Separation

/-!
# Unconditional `0`-Error `.erasing` Emulation and `withWriteOnce` in `UC.TypedPush.Adaptive`

This module re-exports the write-once monotonicity/budget, `ComponentSim` equivalence, and
`.nonErasing` `otpSepEnv` separation submodules and proves the positive `.erasing` `0`-error
results for `UC.otpReal` and `UC.otpIdeal` in `adaptiveTypedPushSystem`:

* `eval_{run,exec}_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`: unconditional `0`-error equality
  for `UC.otpReal` and `UC.otpIdeal` once `fuel ≥ ucPullBridgeFuel bZ tA` (zero timeout mass
  follows from `eval_run_adaptiveTypedPushSystem`).
* `eval_{run,exec}_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq` and
  `advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero`: unconditional `0`-error
  equality and `0` advantage for `UC.otpReal.withWriteOnce .erasing` and
  `UC.otpIdeal.withWriteOnce .erasing`.
* `otpReal_withWriteOnce_erasing_pushEmulatesWithin`: concrete `0`-error native `PushEmulatesWithin`
  emulation across all modes and initial corruption schedules.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
wrapper-only, fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`) and pull-bridge model. Per-party write-once tapes are supplied by
`UC.AdaptiveProtocol.withWriteOnce` rather than enforced on unwrapped protocols; shared `init`
draws are not attributed to per-party tapes, and under `.nonErasing` the outer `UC.adaptiveRouter`
still populates `CorruptionReport.history` after every global inner activation.
`otpReal_withWriteOnce_erasing_pushEmulatesWithin` covers native push adversaries and environments;
the `adaptiveTypedPushSystem` theorems apply to embedded pull-model wrappers (`adaptiveAdvComp`,
`adaptiveEnvComp`) rather than Canetti's PPT ITM UC model of [Canetti2020] §7.1.1.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`,
  `eval_exec_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`,
  `eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq`,
  `eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq`,
  `advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero`,
  `otpReal_withWriteOnce_erasing_pushEmulatesWithin`: unconditional `0`-error equality and concrete
  `0`-error native push emulation for `.erasing` mode.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

variable {AdvQ AdvR : Type}

/-- **Unconditional `Option Bool` equality for `otpReal` and `otpIdeal`:** once `fuel` meets
`ucPullBridgeFuel bZ tA`, both systems share the exact same `Option Bool` output distribution across
all modes, adversaries, and environments (zero timeout mass follows from
`eval_run_adaptiveTypedPushSystem`). -/
theorem eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode UC.otpReal A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode UC.otpIdeal A Z κ) z fuel).eval := by
  rw [eval_run_adaptiveTypedPushSystem mode UC.otpReal A Z κ z hZ hA hfuel,
    eval_run_adaptiveTypedPushSystem mode UC.otpIdeal A Z κ z hZ hA hfuel,
    UC.adaptiveExec_otpReal_eq_otpIdeal mode A Z κ z]

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`. -/
theorem eval_exec_adaptiveTypedPushSystem_otpReal_eq_otpIdeal (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (adaptiveTypedPushSystem mode UC.otpReal A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode UC.otpIdeal A Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal mode A Z κ z hZ hA hfuel]

/-- **Unconditional `.erasing` `Option Bool` equality with write-once wrapping:** once `fuel` meets
`ucPullBridgeFuel bZ tA`, `otpReal.withWriteOnce .erasing` and `otpIdeal.withWriteOnce .erasing`
induce identical `Option Bool` output laws in `adaptiveTypedPushSystem` (zero timeout mass follows
from `eval_run_adaptiveTypedPushSystem_withWriteOnce_none_eq_zero`). -/
theorem eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (adaptiveTypedPushSystem mode (UC.otpReal.withWriteOnce .erasing) A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode (UC.otpIdeal.withWriteOnce .erasing) A Z κ) z
        fuel).eval := by
  rw [eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode UC.otpReal A Z κ z fuel,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode UC.otpIdeal A Z κ z fuel]
  have hA' : ∀ q s, ProbOracleComp.IsQueryBounded
      (((UC.mapNetRAdversary UC.liftWriteOnceErasingNetR A).machine κ).handle q |>.run s) tA :=
    fun q s => OracleComp.IsCostBounded.interpret (fun
      | .inl _ => OracleComp.IsCostBounded.query _
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
      (hA q s)
  exact eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal mode _ Z κ z hZ hA' hfuel

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq`. -/
theorem eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (adaptiveTypedPushSystem mode (UC.otpReal.withWriteOnce .erasing) A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode (UC.otpIdeal.withWriteOnce .erasing) A Z κ) z
        fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq mode A Z κ z hZ hA hfuel]

/-- **Unconditional `0`-advantage in `.erasing` mode** for `otpReal.withWriteOnce .erasing` vs.
`otpIdeal.withWriteOnce .erasing` in `adaptiveTypedPushSystem` at any `fuel ≥ ucPullBridgeFuel`. -/
theorem advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero
    (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A.machine κ).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    Game.advantage
      (exec (adaptiveTypedPushSystem mode (UC.otpReal.withWriteOnce .erasing) A Z κ) z fuel).eval
      (exec (adaptiveTypedPushSystem mode (UC.otpIdeal.withWriteOnce .erasing) A Z κ) z fuel).eval
      = 0 := by
  rw [eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq mode A Z κ z hZ hA hfuel,
    Game.advantage_self]

/-- **Concrete `0`-error native push emulation** for `otpReal.withWriteOnce .erasing` against
`otpIdeal.withWriteOnce .erasing`, across all modes and initial corruption schedules. -/
theorem otpReal_withWriteOnce_erasing_pushEmulatesWithin (mode : UC.CorruptionMode)
    (C₀ : ℕ → Finset (Fin 2)) :
    PushEmulatesWithin (adaptivePushProtocol mode (UC.otpReal.withWriteOnce .erasing) C₀)
      (adaptivePushProtocol mode (UC.otpIdeal.withWriteOnce .erasing) C₀)
      (Polynomial.X + pushPullAdvPoly Polynomial.X) (fun _ _ _ => 0) := by
  simpa only [Polynomial.X_comp] using pushEmulatesWithin_of_adaptiveEmulatesWithin
    (UC.otpReal_withWriteOnce_erasing_adaptiveEmulatesWithin mode) C₀

/-! ### Closed non-vacuity checks -/

private example :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .erasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) []
        (ucPullBridgeFuel 4 1)).eval none = 0 ∧
      Game.advantage
        (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .erasing)
          (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) []
          (ucPullBridgeFuel 4 1)).eval
        (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .erasing)
          (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) []
          (ucPullBridgeFuel 4 1)).eval = 0 :=
  ⟨eval_run_adaptiveTypedPushSystem_withWriteOnce_none_eq_zero .adaptive UC.otpReal .erasing
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0 []
      ((UC.otpSepEnv_isQueryBounded le_rfl).of_le fun q => by cases q <;> simp)
      (fun _ _ => (UC.adaptiveDummyAdversary_polyBounded (fun _ => ∅) Unit Unit 0).2 _ _
        |>.of_le fun q => by cases q <;> simp)
      (by simp [ucPullBridgeFuel]),
   advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero .adaptive
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0 []
      ((UC.otpSepEnv_isQueryBounded le_rfl).of_le fun q => by cases q <;> simp)
      (fun _ _ => (UC.adaptiveDummyAdversary_polyBounded (fun _ => ∅) Unit Unit 0).2 _ _
        |>.of_le fun q => by cases q <;> simp)
      (by simp [ucPullBridgeFuel])⟩

private example :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 10).eval none = 1 ∧
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval none = 0 ∧
    1 / 2 ≤ Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval :=
  ⟨by simp [eval_run_adaptiveTypedPushSystem_otpSep_real],
   by simp [eval_run_adaptiveTypedPushSystem_otpSep_real],
   advantage_adaptiveTypedPushSystem_otpSep_ge_half 0 []
     (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) le_rfl 11⟩

end Cslib.Crypto.Protocols.UC.TypedPush
