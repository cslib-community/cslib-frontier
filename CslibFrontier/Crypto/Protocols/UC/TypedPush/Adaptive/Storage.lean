/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorageConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.NativeBridge
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.Equiv
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Storage.Separation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation

/-!
# Unconditional `0`-Error `.erasing` Emulation and `withWriteOnce` in `UC.TypedPush.Adaptive`

This module re-exports the write-once monotonicity/budget, `ComponentSim` equivalence, and
`.nonErasing` `otpSepEnv` separation submodules and proves the unconditional all-fuel `.erasing`
`0`-error results and native push impossibility for `UC.otpReal` and `UC.otpIdeal`:

* `eval_{run,exec}_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`: unconditional all-fuel `0`-error
  equality for `UC.otpReal` and `UC.otpIdeal` (via one-node Markov-kernel intertwining on
  `execSystem` using `UC.otpRouterKernel` and `UC.otpRouter_handle_kernel`).
* `eval_{run,exec}_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq` and
  `advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero`: unconditional all-fuel
  `0`-error equality and `0` advantage for `UC.otpReal.withWriteOnce .erasing` and
  `UC.otpIdeal.withWriteOnce .erasing`, derived via
  `eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq`.
* `otpReal_withWriteOnce_erasing_pushEmulatesWithin`,
  `not_pushEmulatesWithin_otpReal_withWriteOnce`, `not_pushEmulates_otpReal_withWriteOnce`:
  concrete `0`-error native `PushEmulatesWithin` emulation in `.erasing` mode contrasted with
  concrete and asymptotic native `¬ PushEmulatesWithin` / `¬ PushEmulates` in `.nonErasing` mode.

## Model and scope

All definitions and theorems are original library infrastructure (no cited theorem) in the
wrapper-only, fixed-`n`-party, snapshot adaptive-corruption, single-token push runtime
(`adaptiveTypedPushSystem`) and pull-bridge model. Per-party write-once tapes are supplied by
`UC.AdaptiveProtocol.withWriteOnce` rather than enforced on unwrapped protocols; shared `init`
draws are not attributed to per-party tapes, and under `.nonErasing` the outer `UC.adaptiveRouter`
still populates `CorruptionReport.history` after every global inner activation.
`otpReal_withWriteOnce_erasing_pushEmulatesWithin`, `not_pushEmulatesWithin_otpReal_withWriteOnce`,
and `not_pushEmulates_otpReal_withWriteOnce` cover native push adversaries and environments; the
`adaptiveTypedPushSystem` theorems apply to embedded pull-model wrappers (`adaptiveAdvComp`,
`adaptiveEnvComp`) rather than Canetti's PPT ITM UC model of [Canetti2020] §7.1.1.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`,
  `eval_exec_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`,
  `eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq`,
  `eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq`,
  `advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero`,
  `otpReal_withWriteOnce_erasing_pushEmulatesWithin`: unconditional all-fuel `0`-error equality and
  concrete `0`-error native push emulation for `.erasing` mode.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_pushEmulatesWithin_otpReal_withWriteOnce`,
  `not_pushEmulates_otpReal_withWriteOnce`: native push impossibility for `.nonErasing` mode.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {AdvQ AdvR : Type}

private theorem eval_run_execSystem_of_protoKernel {PIn POut AIn AOut NIn NOut : Type}
    {P₁ P₂ : PushComponent (pushProtoSig PIn POut NIn NOut)}
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut))
    (K : P₂.State → PMF P₁.State)
    (hInit : P₁.init.eval = P₂.init.eval.bind K)
    (hStep : ∀ inp s₂, (K s₂).bind (fun s₁ => (P₁.handle inp s₁).eval) =
      (P₂.handle inp s₂).eval.bind fun y => (K y.2).map fun s₁ => (y.1, s₁))
    (aux : List Bool) (fuel : ℕ) :
    (run (execSystem P₁ A Z) aux fuel).eval = (run (execSystem P₂ A Z) aux fuel).eval := by
  let S₁ := execSystem P₁ A Z
  let S₂ := execSystem P₂ A Z
  let mk (e : Z.State) (a : A.State) {P : PushComponent (pushProtoSig PIn POut NIn NOut)}
      (p : P.State) : SystemState (execSystem P A Z) :=
    ⟨e, fun i => PushRole.casesOn i a p⟩
  have hupdA {P : PushComponent (pushProtoSig PIn POut NIn NOut)} (e : Z.State) (a a' : A.State)
      (p : P.State) : (mk e a (P := P) p).updateNode .adv a' = mk e a' p :=
    congrArg (SystemState.mk (S := execSystem P A Z) e) (funext fun | .adv | .proto => rfl)
  have hupdP {P : PushComponent (pushProtoSig PIn POut NIn NOut)} (e : Z.State) (a : A.State)
      (p p' : P.State) : (mk e a (P := P) p).updateNode .proto p' = mk e a p' :=
    congrArg (SystemState.mk (S := execSystem P A Z) e) (funext fun | .adv | .proto => rfl)
  have hFrom : ∀ f ts e a (p₂ : P₂.State),
      (K p₂).bind (fun p₁ => ((fun x => x.1.output) <$> runFrom S₁ f ts (mk e a p₁)).eval) =
        ((fun x => x.1.output) <$> runFrom S₂ f ts (mk e a p₂)).eval := fun f => by
    induction f with
    | zero => exact fun _ _ _ _ => by simp [runFrom_zero]
    | succ f ih =>
      intro ts e a p₂
      cases ho : ts.output with
      | some b =>
        simp only [runFrom_of_output_isSome _ _ (Option.isSome_of_eq_some ho),
          map_pure, ProbComp.eval_pure, PMF.bind_const]
      | none =>
        cases ht : ts.token with
        | env d =>
          simp only [runFrom_succ_env _ f ho ht, map_bind, ProbComp.eval_bind]
          exact (PMF.bind_comm (K p₂) (Z.handle d e).eval _).trans
            (congrArg _ (funext fun ⟨_, e'⟩ => ih _ e' a p₂))
        | node r inp =>
          by_cases hh : r ∈ ts.halted
          · simpa only [runFrom_succ_node_of_mem_halted _ f ho ht hh] using ih _ e a p₂
          · let ev {P : PushComponent (pushProtoSig PIn POut NIn NOut)} (t st) :=
              ((fun x => x.1.output) <$> runFrom (execSystem P A Z) f t st).eval
            simp only [runFrom_succ_node _ f ho ht hh, map_bind, ProbComp.eval_bind]
            cases r with
            | adv =>
              have hr {P : PushComponent _} (p : P.State) (y : _ × A.State) :=
                congrArg (ev (ts.stepNode (execSystem P A Z).wiring .adv y.1)) (hupdA e a y.2 p)
              refine (congrArg (K p₂).bind (funext fun p₁ =>
                congrArg (A.handle inp a).eval.bind (funext (hr p₁)))).trans ?_
              exact (PMF.bind_comm (K p₂) (A.handle inp a).eval _).trans
                (congrArg _ (funext fun ⟨_, a'⟩ => (ih _ e a' p₂).trans (hr p₂ _).symm))
            | proto =>
              have hr {P : PushComponent _} (p : P.State) (y : _ × P.State) :=
                congrArg (ev (ts.stepNode (execSystem P A Z).wiring .proto y.1)) (hupdP e a p y.2)
              refine (congrArg (K p₂).bind (funext fun p₁ =>
                congrArg (P₁.handle inp p₁).eval.bind (funext (hr p₁)))).trans ?_
              refine (PMF.bind_bind (K p₂) (fun p₁ => (P₁.handle inp p₁).eval) _).symm.trans ?_
              rw [hStep inp p₂, PMF.bind_bind]
              exact congrArg _ (funext fun ⟨out, p₂'⟩ => (PMF.bind_map ..).trans
                ((ih (ts.stepNode S₂.wiring .proto out) e a p₂').trans
                  (hr p₂ (out, p₂')).symm))
  simp only [eval_run, eval_initSystem_execSystem, hInit, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  exact congrArg _ (funext fun e => congrArg _ (funext fun a => congrArg _ (funext fun p₂ => by
    simpa only [ProbComp.eval_map, mk, S₁, S₂] using
      hFrom fuel (SchedulerState.initial aux) e a p₂)))

private theorem adaptiveProtoComp_otp_handle_kernel (mode : UC.CorruptionMode) (κ : ℕ)
    (C₀ : Finset (Fin 2)) (inp : PortInput (adaptiveProtoSig 2 Bool Bool Unit Unit Unit))
    (rs₂ : UC.AdaptiveRouterState ((UC.otpIdeal.machine κ).State) Unit 2) :
    (UC.otpRouterKernel κ rs₂).bind (fun rs₁ =>
        ((adaptiveProtoComp mode UC.otpReal κ C₀).handle inp rs₁).eval) =
      ((adaptiveProtoComp mode UC.otpIdeal κ C₀).handle inp rs₂).eval.bind fun y =>
        (UC.otpRouterKernel κ y.2).map fun rs₁ => (y.1, rs₁) := by
  rcases inp with ⟨_ | _, q⟩
  · have h := congrArg (PMF.map fun y =>
      ((PushOutcome.emit (sig := adaptiveProtoSig 2 Bool Bool Unit Unit Unit)
        PushProtoOut.partyReply (AdaptivePartyR.ofSpec q y.1)), y.2))
      (UC.otpRouter_handle_kernel mode κ C₀ (.inl q) rs₂)
    simp only [adaptiveProtoComp, adaptiveClosedProtoComp, bind_pure_comp, ProbComp.eval_map,
      PMF.bind_map, ← PMF.map_bind]
    exact h.trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))
  · have h := congrArg (PMF.map fun y =>
      ((PushOutcome.emit (sig := adaptiveProtoSig 2 Bool Bool Unit Unit Unit)
        PushProtoOut.netReply y.1), y.2))
      (UC.otpRouter_handle_kernel mode κ C₀ (.inr q) rs₂)
    simp only [adaptiveProtoComp, adaptiveClosedProtoComp, bind_pure_comp, ProbComp.eval_map,
      PMF.bind_map, ← PMF.map_bind]
    exact h.trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))

/-- **Unconditional all-fuel `Option Bool` equality for `otpReal` and `otpIdeal`:** across all
modes, adversaries, environments, and scheduler fuels `fuel : ℕ` (with no query-bound or fuel
premises), both systems share the exact same `Option Bool` output distribution (including timeout
mass). -/
theorem eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode UC.otpReal A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode UC.otpIdeal A Z κ) z fuel).eval :=
  eval_run_execSystem_of_protoKernel (adaptiveAdvComp A κ) (adaptiveEnvComp Z κ)
    (UC.otpRouterKernel κ) (UC.otpRouter_init_kernel mode κ (A.initial κ))
    (adaptiveProtoComp_otp_handle_kernel mode κ (A.initial κ)) z fuel

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal`. -/
theorem eval_exec_adaptiveTypedPushSystem_otpReal_eq_otpIdeal (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode UC.otpReal A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode UC.otpIdeal A Z κ) z fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal mode A Z κ z fuel]

/-- **Unconditional all-fuel `.erasing` `Option Bool` equality with write-once wrapping:** across
all modes, adversaries, environments, and scheduler fuels `fuel : ℕ`, `otpReal.withWriteOnce
.erasing` and `otpIdeal.withWriteOnce .erasing` induce identical `Option Bool` output laws in
`adaptiveTypedPushSystem` (including timeout mass). -/
theorem eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem mode (UC.otpReal.withWriteOnce .erasing) A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem mode (UC.otpIdeal.withWriteOnce .erasing) A Z κ) z
        fuel).eval := by
  rw [eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode UC.otpReal A Z κ z fuel,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode UC.otpIdeal A Z κ z fuel,
    eval_run_adaptiveTypedPushSystem_otpReal_eq_otpIdeal mode _ Z κ z fuel]

/-- Boolean form of `eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq`. -/
theorem eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (exec (adaptiveTypedPushSystem mode (UC.otpReal.withWriteOnce .erasing) A Z κ) z fuel).eval =
      (exec (adaptiveTypedPushSystem mode (UC.otpIdeal.withWriteOnce .erasing) A Z κ) z
        fuel).eval := by
  rw [eval_exec, eval_exec,
    eval_run_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq mode A Z κ z fuel]

/-- **Unconditional all-fuel `0`-advantage in `.erasing` mode** for `otpReal.withWriteOnce
.erasing` vs. `otpIdeal.withWriteOnce .erasing` in `adaptiveTypedPushSystem`. -/
theorem advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero
    (mode : UC.CorruptionMode)
    (A : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit) AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Bool Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    Game.advantage
      (exec (adaptiveTypedPushSystem mode (UC.otpReal.withWriteOnce .erasing) A Z κ) z fuel).eval
      (exec (adaptiveTypedPushSystem mode (UC.otpIdeal.withWriteOnce .erasing) A Z κ) z fuel).eval
      = 0 := by
  rw [eval_exec_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq mode A Z κ z fuel,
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

private theorem otpSepEnv_polyBounded : UC.otpSepEnv.PolyBounded (Polynomial.C 4) := fun _ _ => by
  rw [Polynomial.eval_C]
  exact UC.otpSepEnv_isQueryBounded (le_refl 4)

private theorem pushAdvantage_otpSep_ge_half
    {S : PushAdversary
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit))
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit))}
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) (κ : ℕ) :
    1 / 2 ≤ pushAdvantage
      (adaptivePushProtocol .adaptive (UC.otpReal.withWriteOnce .nonErasing) fun _ => ∅)
      (adaptivePushProtocol .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) fun _ => ∅)
      (pushDummyAdversary _ _) S
      (pullToPushEnv UC.otpSepEnv (.party none) fun _ => 4) κ []
      (pushExecFuel 4 (pS.eval κ)) := by
  have htr := adaptiveAdvantage_pushToPullAdv .adaptive (UC.otpReal.withWriteOnce .nonErasing)
    (UC.otpIdeal.withWriteOnce .nonErasing) (fun _ => ∅) hS otpSepEnv_polyBounded (.party none)
    κ [] (fuel := pushExecFuel 4 (pS.eval κ)) (by rw [Polynomial.eval_C])
  exact (UC.advantage_otpSep_ge_half κ [] _).trans_eq (by simpa only [Polynomial.eval_C] using htr)

/-- **Concrete native push impossibility for `.nonErasing`:** `otpReal.withWriteOnce .nonErasing`
cannot push-emulate `otpIdeal.withWriteOnce .nonErasing` within any error bound `< 1 / 2` at
budget `(0, Polynomial.C 4)` and security parameter `κ`, contrasting directly with
`otpReal_withWriteOnce_erasing_pushEmulatesWithin`. -/
theorem not_pushEmulatesWithin_otpReal_withWriteOnce (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hbound : ε 0 (Polynomial.C 4) κ < 1 / 2) :
    ¬ PushEmulatesWithin (adaptivePushProtocol .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        fun _ => ∅)
      (adaptivePushProtocol .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) fun _ => ∅)
      g ε := by
  intro h
  obtain ⟨S, pS, hS, _, hadv⟩ := h _ _ (pushDummyAdversary _ _) 0
    (pushDummyAdversary_polyBounded _ _)
  have hZ := pullToPushEnv_polyBounded otpSepEnv_polyBounded (.party none)
  simp only [Polynomial.eval_C] at hZ
  have hle := hadv _ (Polynomial.C 4) hZ κ [] (pushExecFuel 4 (pS.eval κ))
    (by simp only [Polynomial.eval_C, Polynomial.eval_zero, Nat.zero_max, le_rfl])
  exact not_lt_of_ge (pushAdvantage_otpSep_ge_half hS κ) (lt_of_le_of_lt hle hbound)

/-- **Asymptotic native push impossibility for `.nonErasing`:** `otpReal.withWriteOnce .nonErasing`
does not push-emulate `otpIdeal.withWriteOnce .nonErasing`. -/
theorem not_pushEmulates_otpReal_withWriteOnce :
    ¬ PushEmulates (adaptivePushProtocol .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        fun _ => ∅)
      (adaptivePushProtocol .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) fun _ => ∅) := by
  intro h
  obtain ⟨S, pS, hS, hadv⟩ := h _ _ (pushDummyAdversary _ _) 0 (pushDummyAdversary_polyBounded _ _)
  obtain ⟨ν, hν, hb⟩ := hadv (Polynomial.C 4)
  have hZ := pullToPushEnv_polyBounded otpSepEnv_polyBounded (.party none)
  simp only [Polynomial.eval_C] at hZ
  refine Cslib.Crypto.not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (negligible_of_le hν fun κ => ?_)
  exact (pushAdvantage_otpSep_ge_half hS κ).trans
    (hb _ hZ κ [] (pushExecFuel 4 (pS.eval κ))
      (by simp only [Polynomial.eval_C, Polynomial.eval_zero, Nat.zero_max, le_rfl]))

/-! ### Closed non-vacuity checks -/

private example :
    Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .erasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .erasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval = 0 :=
  advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero .adaptive
    (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0 [] 11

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
