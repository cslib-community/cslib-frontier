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
import CslibFrontier.Crypto.Game.PRHL
import CslibFrontier.Tactic.SuppCases

/-!
# Unconditional `0`-Error vs. `≥ 1 / 2` Coin-Exposure Separation in `UC.TypedPush.Adaptive`

This module lifts the concrete coin-exposure separation from
`CslibFrontier/Crypto/Protocols/UC/AdaptiveStorageConcrete.lean` into `adaptiveTypedPushSystem`
(building on `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/Storage/Budgets.lean`):

1. **Positive side (`.erasing`):** `otpReal.withWriteOnce .erasing` and
   `otpIdeal.withWriteOnce .erasing` produce identical `Option Bool` (zero timeout mass) and `Bool`
   output distributions and `0` advantage at every `fuel ≥ ucPullBridgeFuel bZ tA`, and yield
   concrete `0`-error native `PushEmulatesWithin` emulation across all modes and initial corruption
   schedules.
2. **Negative side (`.nonErasing`):** `otpSepEnv` achieves an exact `11`-step real fuel threshold
   (timeout probability `1` for `fuel < 11`, output `some true` with probability `1` for
   `11 ≤ fuel`) and distinguishing advantage at least `1 / 2` against *every* simulator `S`
   (no query or polynomial bound) and *every* ideal scheduler fuel `f₂ : ℕ`.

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
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_otpSep_real`,
  `eval_run_adaptiveTypedPushSystem_otpSep_real_none_eq_ite`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one`,
  `succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero`,
  `succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half`,
  `advantage_adaptiveTypedPushSystem_otpSep_ge_half`: exact `11`-step real fuel threshold and
  unconditional `≥ 1 / 2` coin-exposure separation under `.nonErasing` against every simulator and
  every ideal fuel budget.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020:
  Section 7.1.1 (non-erasing vs. erasing parties, comparison context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Game.PRHL
open scoped NNReal ENNReal

variable {AdvQ AdvR : Type}

/-! ### 1. Positive side: unconditional `0`-error equality and emulation for `.erasing` mode -/

section PositiveSide

/-- **Unconditional `Option Bool` equality for `otpReal` and `otpIdeal`:** once `fuel` meets
`ucPullBridgeFuel bZ tA`, both systems share the exact same `Option Bool` output distribution (with
zero timeout mass) across all modes, adversaries, and environments. -/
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
induce identical `Option Bool` output laws (with zero timeout mass) in `adaptiveTypedPushSystem`. -/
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
  rw [eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode UC.otpReal rfl A Z κ z fuel,
    eval_run_adaptiveTypedPushSystem_withWriteOnce_erasing_eq mode UC.otpIdeal rfl A Z κ z fuel]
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

end PositiveSide

/-! ### 2. Negative side: exact `11`-step real fuel and unconditional `≥ 1 / 2` separation -/

section NegativeSide

private abbrev OtpWOView := UC.WriteOnceView Bool Bool Unit
private abbrev OtpNetQ := UC.AdaptiveNetQ 2 Bool Unit
private abbrev OtpNetR := UC.AdaptiveNetR Bool Unit OtpWOView
private abbrev OtpRS (S : Type) :=
  UC.AdaptiveRouterState (UC.WriteOnceState S Bool Bool Unit 2) OtpWOView 2

private abbrev OtpIdealSys (κ : ℕ)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) :=
  adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ

private abbrev OtpRealSys (κ : ℕ) :=
  adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
    (UC.adaptiveDummyAdversary (n := 2) (In := Bool) (Out := Bool) (View := OtpWOView)
      (fun _ => ∅) Unit Unit) UC.otpSepEnv κ

private abbrev OtpIdealSched :=
  SchedulerState (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)
    (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)

private abbrev OtpIdealHideRel (a₁ a₂ : OtpRS (Bool × Bool)) : Prop :=
  a₁.corrupted = a₂.corrupted ∧ a₁.inner.inner = a₂.inner.inner ∧
    a₁.inner.tapes 1 = a₂.inner.tapes 1 ∧ a₁.trace 1 = a₂.trace 1

private def otpSepMatch (r₁ : OtpNetR) (cor : Finset (Fin 2)) (c : Bool) : Bool :=
  match r₁ with
  | .corrupt (some rep₁) =>
      decide ((0 : Fin 2) ∉ cor) &&
        (UC.firstLoggedCoin rep₁.current.tape == some (if c then 0 else 1))
  | _ => false

private def otpRec1 (k : Fin 2) : UC.PartyActivationRecord Bool Bool Unit :=
  { input := false, output := some true, coins := [⟨1, k⟩], postView := () }

private def otpRec0 (k : Fin 2) : UC.PartyActivationRecord Bool Bool Unit :=
  { input := false, output := some (decide (k.val = 0)), coins := [], postView := () }

private def otpRealRS0 : OtpRS (Bool × Option Bool) :=
  ⟨⟨(false, none), fun _ => []⟩, ∅, fun _ => [⟨(), some []⟩]⟩

private def otpRealRS1 (k : Fin 2) : OtpRS (Bool × Option Bool) :=
  ⟨⟨(false, some (decide (k.val = 0))), fun j => if j = 1 then [otpRec1 k] else []⟩, ∅,
    fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then [otpRec1 k] else [])⟩]⟩

private def otpRealRS2 (k : Fin 2) : OtpRS (Bool × Option Bool) :=
  ⟨⟨(true, none), fun j => if j = 0 then [otpRec0 k] else [otpRec1 k]⟩, ∅,
    fun j => [⟨(), some []⟩, ⟨(), some (if j = 1 then [otpRec1 k] else [])⟩,
      ⟨(), some (if j = 0 then [otpRec0 k] else [otpRec1 k])⟩]⟩

private def otpSepCont0 : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.party 1 false), fun _ =>
    ProbOracleComp.query (.inl (.party 0 false)) >>= fun (out₀ : Option Bool) =>
    ProbOracleComp.query (.inr (.corrupt 1)) >>= fun (r₁ : OtpNetR) =>
    ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont1 : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.party 0 false), fun (out₀ : Option Bool) =>
    ProbOracleComp.query (.inr (.corrupt 1)) >>= fun (r₁ : OtpNetR) =>
    ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont2 (out₀ : Option Bool) : AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inr (.corrupt 1), fun (r₁ : OtpNetR) =>
    ProbOracleComp.query (.inl (.status (In := Bool))) >>= fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private def otpSepCont3 (out₀ : Option Bool) (r₁ : OtpNetR) :
    AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR :=
  ⟨.inl (.status (In := Bool)), fun (cor : Finset (Fin 2)) =>
    pure (out₀.elim false (otpSepMatch r₁ cor))⟩

private abbrev otpSepPostEnv (c : Bool) (ts : OtpIdealSched)
    (e : Option (AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR)) : Prop :=
  (∀ z', ts.token ≠ .env (.start z')) ∧
    (e = some (otpSepCont2 (some c)) ∨ ∃ r₁, e = some (otpSepCont3 (some c) r₁))

private theorem stepNode_ne_start (ts : OtpIdealSched) (j : PushRole)
    (o : PushOutcome (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR j))
    (z' : List Bool) :
    (ts.stepNode (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) j o).token ≠
      .env (.start z') := by
  cases o with
  | emit p _ => cases j <;> cases p <;> simp [typed_push_simps, pushWiring, ActiveToken.ofDest]
  | _ => simp [typed_push_simps]

private theorem stepEnv_ne_start (ts : OtpIdealSched)
    (hns : ∀ z', ts.token ≠ .env (.start z'))
    (o : EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR)) (z' : List Bool) :
    (ts.stepEnv (adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR) o).token ≠
      .env (.start z') := by
  cases o with
  | emit p _ => cases p <;> simp [typed_push_simps, pushWiring, ActiveToken.ofDest]
  | decide _ => simpa [typed_push_simps] using hns z'

private theorem adaptiveEnvComp_otpSepStart (κ : ℕ) (z : List Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.start z) none =
      pure ((.emit .partyQuery (.party 1 false), some otpSepCont0) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont0 (κ : ℕ) (o : Option Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .party o⟩) (some otpSepCont0) =
      pure ((.emit .partyQuery (.party 0 false), some otpSepCont1) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont1 (κ : ℕ) (o : Option Bool) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .party o⟩) (some otpSepCont1) =
      pure ((.emit .advQuery (.corrupt 1), some (otpSepCont2 o)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont2 (κ : ℕ) (o : Option Bool) (r₁ : OtpNetR) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.advReply, r₁⟩) (some (otpSepCont2 o)) =
      pure ((.emit .partyQuery .status, some (otpSepCont3 o r₁)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem adaptiveEnvComp_otpSepCont3 (κ : ℕ) (o : Option Bool) (r₁ : OtpNetR)
    (cor : Finset (Fin 2)) :
    (adaptiveEnvComp UC.otpSepEnv κ).handle (.deliver ⟨.partyReply, .status cor⟩)
      (some (otpSepCont3 o r₁)) =
      pure ((.decide (o.elim false (otpSepMatch r₁ cor)), none) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State) := rfl

private theorem otpSep_real_step_pure {κ : ℕ} (f k : ℕ) (ts : OtpIdealSched)
    (st : SystemState (OtpRealSys κ)) (y : OtpIdealSched × SystemState (OtpRealSys κ))
    (hstep : step (OtpRealSys κ) ts st = pure y)
    (hcont : ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f y.1 y.2).eval =
      if f < k then PMF.pure none else PMF.pure (some true)) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) (f + 1) ts st).eval =
      if f + 1 < k + 1 then PMF.pure none else PMF.pure (some true) := by
  rw [runFrom_succ, hstep, pure_bind]
  simpa only [Nat.add_lt_add_iff_right] using hcont

private theorem otpSep_real_runFrom_zero {κ : ℕ} (ts : OtpIdealSched)
    (st : SystemState (OtpRealSys κ)) (ho : ts.output = none) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) 0 ts st).eval = PMF.pure none := by
  simp [runFrom_zero, ho]

private theorem otpSep_real_tail_status {κ : ℕ} (k : Fin 2) (f : ℕ)
    (ts3 : OtpIdealSched) (st3 : SystemState (OtpRealSys κ))
    (rep1 : UC.CorruptionReport OtpWOView)
    (hrep : rep1 = ⟨⟨(), some (if (1 : Fin 2) = 0 then [otpRec0 k] else [otpRec1 k])⟩,
      some ((otpRealRS2 k).trace 1)⟩)
    (ho : ts3.output = none) (hh : ts3.halted = ∅)
    (ht : ts3.token = .env (.deliver ⟨.advReply, .corrupt (some rep1)⟩))
    (he : st3.env = some (otpSepCont2 (some (decide (k.val = 0)))))
    (hp : st3.node .proto = ⟨(otpRealRS2 k).inner, {1}, (otpRealRS2 k).trace⟩) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f ts3 st3).eval =
      if f < 3 then PMF.pure none else PMF.pure (some true) := by
  let W := adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR
  let rs3 : OtpRS (Bool × Option Bool) := ⟨(otpRealRS2 k).inner, {1}, (otpRealRS2 k).trace⟩
  let ts4 := ts3.stepEnv W (.emit .partyQuery .status)
  let st4 : SystemState (OtpRealSys κ) :=
    ⟨some (otpSepCont3 (some (decide (k.val = 0))) (.corrupt (some rep1))), st3.node⟩
  let ts5 := ts4.stepNode W .proto (.emit .partyReply (.status {1}))
  cases f with
  | zero => exact otpSep_real_runFrom_zero ts3 st3 ho
  | succ f =>
    refine otpSep_real_step_pure f 2 ts3 st3 (ts4, st4) (by
      rw [step_env _ ho ht, he]
      dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem]
      rw [adaptiveEnvComp_otpSepCont2]; simp only [pure_bind, ts4, st4, W]; rfl) ?_
    cases f with
    | zero => exact otpSep_real_runFrom_zero ts4 st4 (by simp [ts4, typed_push_simps, ho])
    | succ f =>
      refine otpSep_real_step_pure f 1 ts4 st4 (ts5, st4) (by
        rw [step_node_of_not_mem_halted _ (by simp [ts4, typed_push_simps, ho])
          rfl (by simp [ts4, typed_push_simps, hh]), show st4.node .proto = rs3 from hp]
        simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run, Machine.closeProgram_pure,
          rs3, ts5, st4, SystemState.updateNode, W, AdaptivePartyR.ofSpec, bind_pure_comp, map_pure]
        refine congrArg pure (Prod.ext rfl (congrArg (SystemState.mk _) (funext fun j => ?_)))
        cases j
        · simp [Function.update, (by decide : PushRole.adv ≠ PushRole.proto)]
        · simp [Function.update, hp]; rfl) ?_
      cases f with
      | zero => exact otpSep_real_runFrom_zero ts5 st4 (by simp [ts5, ts4, typed_push_simps, ho])
      | succ f =>
        rw [runFrom_succ, step_env _ (by simp [ts5, ts4, typed_push_simps, ho]) rfl,
          show st4.env = some (otpSepCont3 (some (decide (k.val = 0)))
            (.corrupt (some rep1))) from rfl]
        dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem]
        rw [adaptiveEnvComp_otpSepCont3]; simp only [pure_bind]
        rw [runFrom_of_output_isSome _ f (by simp [typed_push_simps])]
        subst hrep; fin_cases k <;> simp [otpSepMatch, UC.firstLoggedCoin, otpRec1]

private theorem otpSep_real_tail_corrupt {κ : ℕ} (k : Fin 2) (f : ℕ) (ts : OtpIdealSched)
    (st : SystemState (OtpRealSys κ)) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨.advQuery, .corrupt 1⟩)
    (he : st.env = some (otpSepCont2 (some (decide (k.val = 0)))))
    (ha : st.node .adv = .idle ()) (hp : st.node .proto = otpRealRS2 k) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) f ts st).eval =
      if f < 6 then PMF.pure none else PMF.pure (some true) := by
  let W := adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR
  let cont : OtpNetR → ProbOracleComp (netSpec OtpNetQ OtpNetR) (OtpNetR × Unit) :=
    fun u => pure (u, ())
  let ts1 := ts.stepNode W .adv (.emit .netQuery (.corrupt 1))
  let st1 := st.updateNode .adv (.waiting cont)
  let rep1 : UC.CorruptionReport OtpWOView :=
    ⟨⟨(), some (if (1 : Fin 2) = 0 then [otpRec0 k] else [otpRec1 k])⟩,
      some ((otpRealRS2 k).trace 1)⟩
  let rs3 : OtpRS (Bool × Option Bool) := ⟨(otpRealRS2 k).inner, {1}, (otpRealRS2 k).trace⟩
  let ts2 := ts1.stepNode W .proto (.emit .netReply (.corrupt (some rep1)))
  let st2 := st1.updateNode .proto rs3
  let ts3 := ts2.stepNode W .adv (.emit .advReply (.corrupt (some rep1)))
  let st3 := st2.updateNode .adv (.idle ())
  cases f with
  | zero => exact otpSep_real_runFrom_zero ts st ho
  | succ f =>
    refine otpSep_real_step_pure f 5 ts st (ts1, st1) (by
      rw [step_node_of_not_mem_halted _ ho ht (by simp [hh]), ha]
      dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveAdvComp,
        UC.adaptiveDummyAdversary, Machine.id, ts1, st1, W, cont]
      rw [show UC.advance ((StateT.lift (ProbOracleComp.query
        (UC.AdaptiveNetQ.corrupt 1))).run ()) =
        pure (.wait (.corrupt 1) fun u => pure (u, ())) from rfl]
      simp [adaptiveAdvAction]) ?_
    cases f with
    | zero => exact otpSep_real_runFrom_zero ts1 st1 (by simp [ts1, typed_push_simps, ho])
    | succ f =>
      refine otpSep_real_step_pure f 4 ts1 st1 (ts2, st2) (by
        rw [step_node_of_not_mem_halted _ (by simp [ts1, typed_push_simps, ho])
          rfl (by simp [ts1, typed_push_simps, hh]), show st1.node .proto = otpRealRS2 k from hp]
        simp [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
          UC.otpReal, UC.AdaptiveProtocol.corruptionReport, StateT.run,
          Machine.closeProgram_pure, otpRealRS2, ts2, st2, rs3, rep1, W]) ?_
      cases f with
      | zero => exact otpSep_real_runFrom_zero ts2 st2 (by simp [ts2, ts1, typed_push_simps, ho])
      | succ f =>
        refine otpSep_real_step_pure f 3 ts2 st2 (ts3, st3) (by
          rw [step_node_of_not_mem_halted _ (by simp [ts2, ts1, typed_push_simps, ho])
            rfl (by simp [ts2, ts1, typed_push_simps, hh]),
            show st2.node .adv = .waiting cont by
              dsimp only [st2, st1, SystemState.updateNode]; rfl]
          dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveAdvComp, cont,
            UC.adaptiveDummyAdversary, Machine.id, OtpNetQ, OtpNetR, OtpWOView, ts3, st3, W]
          simp only [UC.advance_pure, adaptiveAdvAction, map_pure, pure_bind]) ?_
        exact otpSep_real_tail_status k f ts3 st3 rep1 rfl
          (by simp [ts3, ts2, ts1, typed_push_simps, ho])
          (by simp [ts3, ts2, ts1, typed_push_simps, hh]) rfl he
          (by dsimp only [st3, st2, SystemState.updateNode]; rfl)

private theorem otpSep_real_step2 {κ : ℕ} (k : Fin 2) (fuel : ℕ)
    (ts2 : OtpIdealSched) (st2 : SystemState (OtpRealSys κ))
    (ho : ts2.output = none) (hh : ts2.halted = ∅)
    (ht : ts2.token = .env (.deliver ⟨.partyReply, .party (some true)⟩))
    (he : st2.env = some otpSepCont0) (ha : st2.node .adv = .idle ())
    (hp : st2.node .proto = otpRealRS1 k) :
    ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) fuel ts2 st2).eval =
      if fuel < 9 then PMF.pure none else PMF.pure (some true) := by
  cases fuel with
  | zero => exact otpSep_real_runFrom_zero ts2 st2 ho
  | succ fuel =>
    refine otpSep_real_step_pure fuel 8 ts2 st2 _ (by
      rw [step_env _ ho ht, he]
      dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem]
      rw [adaptiveEnvComp_otpSepCont0]
      simp only [pure_bind]; rfl) ?_
    cases fuel with
    | zero => exact otpSep_real_runFrom_zero _ _ (by simp [typed_push_simps, ho])
    | succ fuel =>
      have h2 : ((OtpRealSys κ).comp .proto).handle ⟨.partyQuery, .party 0 false⟩
          (st2.node .proto) = pure
          (PushOutcome.emit PushProtoOut.partyReply
            (AdaptivePartyR.party (some (decide (k.val = 0)))), otpRealRS2 k) := by
        rw [hp]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h2s : (UC.AdaptiveProtocol.withWriteOnce UC.otpReal .nonErasing).recordSnapshot κ
              { inner := (true, none),
                tapes := fun j => if j = 0 then (otpRealRS1 k).inner.tapes 0 ++ [otpRec0 k]
                  else (otpRealRS1 k).inner.tapes j }
              (otpRealRS1 k).corrupted (otpRealRS1 k).trace = otpRealRS2 k := by
          simp only [UC.AdaptiveProtocol.recordSnapshot, UC.AdaptiveProtocol.withWriteOnce,
            UC.otpReal, otpRealRS1, otpRealRS2, h01, ↓reduceIte, List.nil_append]
          have ht (j : Fin 2) :
              (if j = 0 then [otpRec0 k] else if j = 1 then [otpRec1 k] else []) =
                (if j = 0 then [otpRec0 k] else [otpRec1 k]) := by
            fin_cases j <;> simp
          simp only [ht, List.cons_append, List.nil_append]
        simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
          UC.otpReal, UC.recordCoins, StateT.run, otpRealRS1, h01,
          Finset.notMem_empty, ↓reduceIte, Bool.false_xor,
          UC.recordCoinsFrom_pure, Machine.closeProgram_pure, pure_bind,
          AdaptivePartyR.ofSpec, Fin.isValue, Fin.val_eq_zero_iff]
        exact congrArg (fun x => pure
          ((PushOutcome.emit PushProtoOut.partyReply
            (AdaptivePartyR.party (some (decide (k.val = 0)))) :
            PushOutcome (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView
              OtpNetQ OtpNetR PushRole.proto)), x)) h2s
      refine otpSep_real_step_pure fuel 7 _ _ _ (by
        rw [step_node_of_not_mem_halted _ (by simp [typed_push_simps, ho])
          (show _ = ActiveToken.node PushRole.proto
            ⟨PushProtoIn.partyQuery, UC.AdaptivePartyQ.party 0 false⟩ from rfl)
          (by simp [typed_push_simps, hh]), h2]
        simp only; rfl) ?_
      cases fuel with
      | zero => exact otpSep_real_runFrom_zero _ _ (by simp [typed_push_simps, ho])
      | succ fuel =>
        refine otpSep_real_step_pure fuel 6 _ _ _ (by
          rw [step_env _ (by simp [typed_push_simps, ho])
            (show _ = ActiveToken.env (.deliver ⟨PushEnvIn.partyReply,
              AdaptivePartyR.party (some (decide (k.val = 0)))⟩) from rfl)]
          dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, SystemState.updateNode]
          rw [adaptiveEnvComp_otpSepCont1]
          simp only [pure_bind]; rfl) ?_
        exact otpSep_real_tail_corrupt k fuel _ _ (by simp [typed_push_simps, ho])
          (by simp [typed_push_simps, hh]) rfl rfl
          (by simp [Function.update, ha]; rfl) (by simp [Function.update]; rfl)

private theorem otpReal_init_eval (κ : ℕ) :
    (initSystem (OtpRealSys κ)).eval =
      PMF.pure (SystemState.mk none (fun
        | PushRole.adv => AdaptiveAdvState.idle ()
        | PushRole.proto => otpRealRS0) : SystemState (OtpRealSys κ)) := by
  rw [eval_init_adaptiveTypedPushSystem]
  refine (PMF.pure_bind _ _).trans ?_
  have hproto : (UC.adaptiveRouter .adaptive (UC.otpReal.withWriteOnce .nonErasing) κ
        (∅ : Finset (Fin 2))).init.eval = PMF.pure otpRealRS0 := by
    simp [UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
      UC.otpReal, UC.AdaptiveProtocol.applyInitialCorruptions, List.finRange, otpRealRS0]
  rw [show ((UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit).initial κ : Finset (Fin 2)) = ∅
    from rfl, hproto]
  exact (PMF.pure_map (fun sP : OtpRS (Bool × Option Bool) =>
      ({ env := none, node := fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit) sP } :
        SystemState (OtpRealSys κ))) otpRealRS0).trans
    (congrArg PMF.pure (by congr 1; funext i; cases i <;> rfl))

private theorem otpReal_handle_party1_eval (κ : ℕ) :
    ((OtpRealSys κ).comp .proto).handle
      ⟨PushProtoIn.partyQuery, UC.AdaptivePartyQ.party 1 false⟩ otpRealRS0 =
    ProbComp.unifFin 1 >>= fun k =>
      pure (PushOutcome.emit PushProtoOut.partyReply (AdaptivePartyR.party (some true)),
        (otpRealRS1 k : ((OtpRealSys κ).comp PushRole.proto).State)) := by
  simp only [OtpRealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
    adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
    UC.otpReal, UC.recordCoins, UC.AdaptiveProtocol.recordSnapshot, StateT.run,
    otpRealRS0, otpRealRS1, otpRec1, Finset.notMem_empty, ↓reduceIte, map_eq_pure_bind,
    UC.recordCoinsFrom_bind, UC.recordCoinsFrom_sample_unifFin, UC.recordCoinsFrom_pure,
    Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind,
    AdaptivePartyR.ofSpec]
  rfl

/-- **Exact `11`-step real execution law for `otpSepEnv`:** running `otpReal.withWriteOnce
.nonErasing` with the empty-initial-corruption adaptive dummy adversary against `otpSepEnv` times
out deterministically for every `fuel < 11` and outputs `some true` deterministically for every
`11 ≤ fuel`. -/
theorem eval_run_adaptiveTypedPushSystem_otpSep_real (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval =
      if fuel < 11 then PMF.pure none else PMF.pure (some true) := by
  let s0 : SystemState (OtpRealSys κ) :=
    { env := none, node := fun | .adv => .idle () | .proto => otpRealRS0 }
  change (run (OtpRealSys κ) z fuel).eval = _
  rw [eval_run, otpReal_init_eval κ, PMF.pure_bind, ← ProbComp.eval_map]
  cases fuel with
  | zero =>
    simpa using otpSep_real_runFrom_zero (SchedulerState.initial z) s0 rfl
  | succ fuel =>
    let ts1 := (SchedulerState.initial z).stepEnv (OtpRealSys κ).wiring
      (.emit .partyQuery (.party 1 false))
    let st1 : SystemState (OtpRealSys κ) := { env := some otpSepCont0, node := s0.node }
    refine otpSep_real_step_pure fuel 10 _ _ (ts1, st1) (by
      rw [step_env _ rfl rfl, show s0.env = none from rfl]
      dsimp only [OtpRealSys, adaptiveTypedPushSystem, execSystem]
      rw [adaptiveEnvComp_otpSepStart]; simp only [pure_bind, ts1, st1]; rfl) ?_
    cases fuel with
    | zero =>
      simpa using otpSep_real_runFrom_zero ts1 st1
        (by simp [ts1, SchedulerState.initial, typed_push_simps])
    | succ fuel =>
      let cont (p : PushOutcome (adaptiveNodeSig 2 Bool Bool Unit Unit OtpWOView
          OtpNetQ OtpNetR PushRole.proto) × OtpRS (Bool × Option Bool)) :=
        ((fun x => x.1.output) <$> runFrom (OtpRealSys κ) fuel
          (ts1.stepNode (OtpRealSys κ).wiring PushRole.proto p.1)
          (st1.updateNode PushRole.proto p.2)).eval
      have h1e : ((ProbComp.unifFin 1 >>= fun k =>
            pure (PushOutcome.emit PushProtoOut.partyReply
              (AdaptivePartyR.party (some true)), otpRealRS1 k)).eval.bind cont) =
          (ProbComp.unifFin 1).eval.bind fun k =>
            cont (PushOutcome.emit PushProtoOut.partyReply
              (AdaptivePartyR.party (some true)), otpRealRS1 k) := by
        rw [ProbComp.eval_bind, PMF.bind_bind]; simp only [ProbComp.eval_pure, PMF.pure_bind]
      rw [runFrom_succ, step_node_of_not_mem_halted _
        (by simp [ts1, SchedulerState.initial, typed_push_simps]) rfl
        (by simp [ts1, SchedulerState.initial, typed_push_simps]),
        show st1.node .proto = otpRealRS0 from rfl, bind_assoc, map_bind, ProbComp.eval_bind]
      simp only [pure_bind]
      refine (congrArg (fun p : ProbComp _ => p.eval.bind cont)
        (otpReal_handle_party1_eval κ)).trans (h1e.trans ?_)
      simp only [show (fuel + 1 < 10) ↔ (fuel < 9) by omega]
      refine (congrArg (ProbComp.unifFin 1).eval.bind (funext fun k => ?_)).trans
        (PMF.bind_const _ _)
      exact otpSep_real_step2 k fuel _ _
        (by simp [ts1, SchedulerState.initial, typed_push_simps])
        (by simp [ts1, SchedulerState.initial, typed_push_simps])
        rfl rfl (by simp [st1, SystemState.updateNode, Function.update, s0]; rfl)
        (by simp [st1, SystemState.updateNode, Function.update]; rfl)

/-- Exact timeout mass for `otpSepEnv` against `otpReal.withWriteOnce .nonErasing`: `1` below
`11` steps and `0` from `11` steps onward. -/
theorem eval_run_adaptiveTypedPushSystem_otpSep_real_none_eq_ite
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval none =
      if fuel < 11 then 1 else 0 := by
  rw [eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel]
  split_ifs <;> simp

/-- For `11 ≤ fuel`, `otpSepEnv` accepts `otpReal.withWriteOnce .nonErasing` with probability
`1`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : 11 ≤ fuel) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval = 1 := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel,
    ite_eq_right (not_lt_of_ge hf), PMF.pure_map]
  simp [Game.succProbability]

/-- For `fuel < 11`, `otpSepEnv` times out and `exec` returns `false` with probability `1`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_real_lt_eq_zero
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : fuel < 11) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z fuel).eval = 0 := by
  rw [eval_exec, eval_run_adaptiveTypedPushSystem_otpSep_real κ z fuel, ite_eq_left hf,
    PMF.pure_map]
  simp [Game.succProbability]

/-! #### Unbounded ideal-side upper bound (all simulators `S`, all fuels `f₂ : ℕ`) -/

private theorem pmf_pure_eq_of_ne_zero {α : Type} {a b : α}
    (h : (PMF.pure a) b ≠ 0) : b = a :=
  (PMF.mem_support_pure_iff a b).mp h

private theorem proto_handle_status_reply {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (inp : PortInput (adaptiveProtoSig 2 Bool Bool Unit Unit OtpWOView))
    (s : OtpRS (Bool × Bool)) {cor : Finset (Fin 2)} {s' : OtpRS (Bool × Bool)}
    (hs : (((OtpIdealSys κ S).comp .proto).handle inp s).eval
      (PushOutcome.emit PushProtoOut.partyReply (AdaptivePartyR.status cor), s') ≠ 0) :
    cor = s.corrupted := by
  rcases inp with ⟨_ | _, pq⟩
  · cases pq with
    | party i x =>
      dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
      by_cases hi : i ∈ s.corrupted
      · simp only [hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure] at hs
        have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero hs)
        simp [AdaptivePartyR.ofSpec] at h
      · simp only [hi, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] at hs
        have hmem := (PMF.mem_support_bind_iff _ _ _).mp hs
        obtain ⟨_, _, h2⟩ := hmem
        have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero h2)
        simp [AdaptivePartyR.ofSpec] at h
    | status =>
      simp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run, Machine.closeProgram_pure,
        pure_bind, ProbComp.eval_pure] at hs
      have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero hs)
      simpa [AdaptivePartyR.ofSpec] using h
  · rcases pq with ⟨i, x⟩ | i | nq
    · dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
      by_cases hi : i ∈ s.corrupted
      · simp only [hi, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] at hs
        obtain ⟨_, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
        have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero h2); simp at h
      · simp only [hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure] at hs
        have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero hs); simp at h
    · dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
      by_cases hi : i ∈ s.corrupted <;>
        simp only [hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
          ProbComp.eval_pure] at hs <;>
        (have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero hs); simp at h)
    · simp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run, Machine.closeProgram_bind,
        Machine.closeProgram_pure, bind_assoc, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_pure] at hs
      obtain ⟨_, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero h2); simp at h

private theorem status_reply_mem_of_step {κ : ℕ} {P : Finset (Fin 2) → Prop}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    {ts ts' : OtpIdealSched} {st st' : SystemState (OtpIdealSys κ S)}
    (ho : ts.output = none)
    (hstat : ∀ cor, ts.token = .env (.deliver ⟨.partyReply, .status cor⟩) → P cor)
    (hcur : P (st.node .proto).corrupted)
    (hmem : (ts', st') ∈ (step (OtpIdealSys κ S) ts st).eval.support)
    {cor : Finset (Fin 2)} (htok : ts'.token = .env (.deliver ⟨.partyReply, .status cor⟩)) :
    P cor := by
  cases ht : ts.token with
  | env _ =>
    supp_cases hmem [step, ho, ht] with ⟨⟨o, _⟩, _, rfl, _⟩
    cases o with
    | decide _ => exact hstat cor (by simpa [typed_push_simps] using htok)
    | emit p _ =>
      cases p <;> simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem,
        typed_push_simps, pushWiring, ActiveToken.ofDest] at htok
  | node j inp =>
    by_cases hh : j ∈ ts.halted
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte]
      simp at htok
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte] with ⟨⟨o, _⟩, hs, rfl, _⟩
      cases o with
      | yield | halt => simp [typed_push_simps] at htok
      | emit p m =>
        cases j with
        | adv =>
          cases p <;> simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem,
            typed_push_simps, pushWiring, ActiveToken.ofDest] at htok
        | proto =>
          cases p with
          | netReply =>
            simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem,
              typed_push_simps, pushWiring, ActiveToken.ofDest] at htok
          | partyReply =>
            have hm : m = .status cor := by
              simpa [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveWiring,
                typed_push_simps, pushWiring, ActiveToken.ofDest] using htok
            subst hm
            exact (proto_handle_status_reply inp (st.node .proto)
              ((PMF.mem_support_iff _ _).mp hs)) ▸ hcur

private theorem otpSep_postEnv_step_ok {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    {ts ts' : OtpIdealSched} {st st' : SystemState (OtpIdealSys κ S)}
    (hE : otpSepPostEnv c ts st.env) (ho : ts.output = none)
    (hmem : (ts', st') ∈ (step (OtpIdealSys κ S) ts st).eval.support) :
    ts'.output = some false ∨ (ts'.output = none ∧ otpSepPostEnv c ts' st'.env) ∨
      (∃ r₁ cor, ts'.output = some (otpSepMatch r₁ cor c) ∧
        st.env = some (otpSepCont3 (some c) r₁) ∧
        ts.token = .env (.deliver ⟨.partyReply, .status cor⟩)) := by
  cases ht : ts.token with
  | node j _ =>
    by_cases hh : j ∈ ts.halted
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte]
      exact Or.inr (Or.inl ⟨rfl, fun _ hz => by simp [typed_push_simps] at hz, hE.2⟩)
    · supp_cases hmem [step, ho, ht, hh, ↓reduceIte] with ⟨⟨o, _⟩, _, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨by cases o <;> simp [typed_push_simps, ho], stepNode_ne_start ts j o,
        hE.2⟩)
  | env d =>
    supp_cases hmem [step, ho, ht] with ⟨⟨o, e'⟩, hs, rfl, rfl⟩
    rcases hE.2 with he | ⟨r₁, he⟩ <;> rw [he] at hs
    · rcases d with z' | ⟨_ | _, m⟩ | _
      · exact False.elim (hE.1 z' ht)
      · supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveEnvComp,
          otpSepCont2]
        exact Or.inl (by simp [typed_push_simps])
      · have hne := (PMF.mem_support_iff _ _).mp hs
        have hstep : ((adaptiveEnvComp UC.otpSepEnv κ).handle
            (.deliver ⟨.advReply, m⟩) (some (otpSepCont2 (some c)))).eval =
            PMF.pure (EnvOutcome.emit PushEnvOut.partyQuery UC.AdaptivePartyQ.status,
              some (otpSepCont3 (some c) m)) :=
          (congrArg ProbComp.eval (adaptiveEnvComp_otpSepCont2 κ (some c) m)).trans
            (ProbComp.eval_pure _)
        dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem] at hne
        rw [hstep] at hne
        rcases Prod.mk.inj (pmf_pure_eq_of_ne_zero hne).symm with ⟨ho', he'⟩
        refine Or.inr (Or.inl ⟨by rw [← ho']; simp [typed_push_simps, ho],
          stepEnv_ne_start ts hE.1 _, Or.inr ⟨m, he'.symm⟩⟩)
      · supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveEnvComp,
          otpSepCont2]
        exact Or.inl (by simp [typed_push_simps])
    · rcases d with z' | ⟨_ | _, m⟩ | _
      · exact False.elim (hE.1 z' ht)
      · cases m with
        | party _ =>
          supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveEnvComp,
            otpSepCont3]
          exact Or.inl (by simp [typed_push_simps])
        | status cor =>
          supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveEnvComp,
            otpSepCont3, adaptiveEnvAction, UC.advance_pure]
          exact Or.inr (Or.inr ⟨r₁, cor, by simp [typed_push_simps], he, rfl⟩)
      · supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveEnvComp,
          otpSepCont3]
        exact Or.inl (by simp [typed_push_simps])
      · supp_cases hs [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveEnvComp,
          otpSepCont3]
        exact Or.inl (by simp [typed_push_simps])

private theorem otpSep_ideal_trap_zero {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st : SystemState (OtpIdealSys κ S))
    (h0 : (0 : Fin 2) ∈ (st.node .proto).corrupted)
    (ho : ts.output ≠ some true) (hE : otpSepPostEnv c ts st.env)
    (hstat : ∀ cor, ts.token = .env (.deliver ⟨.partyReply, .status cor⟩) → (0 : Fin 2) ∈ cor) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) = 0 := by
  induction f generalizing ts st with
  | zero => simp [runFrom_zero, ho.symm]
  | succ f ih =>
    cases hto : ts.output with
    | some b =>
      have hb : b = false := by cases b <;> simp_all
      rw [runFrom_of_output_isSome _ (f + 1) (by simp [hto])]
      simp [hto, hb]
    | none =>
      rw [runFrom_succ, map_bind, ProbComp.eval_bind, PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun ⟨ts', st'⟩ => ?_
      by_cases hmem : (ts', st') ∈ (step (OtpIdealSys κ S) ts st).eval.support
      · have hrun1 : (step (OtpIdealSys κ S) ts st).eval (ts', st') ≠ 0 :=
          (PMF.mem_support_iff _ _).mp hmem
        have hrun1' : (ts', st') ∈
            (runFrom (execSystem (adaptiveProtoComp .adaptive
                (UC.otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ))
              (adaptiveAdvComp S κ) (adaptiveEnvComp UC.otpSepEnv κ)) 1 ts st).eval.support := by
          change (runFrom (OtpIdealSys κ S) 1 ts st).eval (ts', st') ≠ 0
          simp only [runFrom_succ, runFrom_zero, ProbComp.eval_bind, ProbComp.eval_pure]
          exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨(ts', st'), hrun1, by simp⟩
        have hsub := (support_runFrom_adaptiveProtoComp_mono .adaptive
          (UC.otpIdeal.withWriteOnce .nonErasing) κ (S.initial κ) (adaptiveAdvComp S κ)
          (adaptiveEnvComp UC.otpSepEnv κ) 1 hrun1').1
        have hstat' : ∀ cor, ts'.token = .env (.deliver ⟨.partyReply, .status cor⟩) →
            (0 : Fin 2) ∈ cor := fun cor htok =>
          status_reply_mem_of_step (P := fun d => (0 : Fin 2) ∈ d) hto hstat h0 hmem htok
        rcases otpSep_postEnv_step_ok hE hto hmem with hfalse | ⟨hne, hE'⟩ | ⟨r₁, cor, hres, _, htk⟩
        · rw [runFrom_of_output_isSome _ f (by simp [hfalse])]; simp [hfalse]
        · rw [ih ts' st' (hsub h0) (by simp [hne]) hE' hstat', mul_zero]
        · rw [runFrom_of_output_isSome _ f (by simp [hres])]
          have hc0 := hstat cor htk
          have hm : otpSepMatch r₁ cor c = false := by
            cases r₁ with
            | party _ | net _ => rfl
            | corrupt rep => cases rep <;> simp [otpSepMatch, hc0]
          simp [hres, hm]
      · rw [PMF.mem_support_iff, not_not] at hmem
        simp [hmem]

private theorem coupled_otpIdeal_hideZero_party {κ : ℕ} (i : Fin 2) (x : Bool)
    {s₁ s₂ : OtpRS (Bool × Bool)} (hR : OtpIdealHideRel s₁ s₂) :
    Coupled (Machine.closeProgram
        ((((UC.otpIdeal.withWriteOnce .nonErasing).machine κ).handle (.inl (i, x))).run
          s₁.inner)).eval
      (Machine.closeProgram
        ((((UC.otpIdeal.withWriteOnce .nonErasing).machine κ).handle (.inl (i, x))).run
          s₂.inner)).eval
      fun y₁ y₂ => y₁.1 = y₂.1 ∧
        OtpIdealHideRel
          ((UC.otpIdeal.withWriteOnce .nonErasing).recordSnapshot κ y₁.2 s₁.corrupted s₁.trace)
          ((UC.otpIdeal.withWriteOnce .nonErasing).recordSnapshot
            κ y₂.2 s₂.corrupted s₂.trace) := by
  rcases hR with ⟨hcor, hinn, ht1, htr1⟩
  simp only [UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal, UC.recordCoins, StateT.run,
    UC.AdaptiveProtocol.recordSnapshot]
  rcases hs2 : s₂.inner.inner with ⟨_ | _, _ | _⟩ <;> fin_cases i <;>
    simp only [hinn, hs2, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      UC.recordCoinsFrom_bind, UC.recordCoinsFrom_sample_unifFin, UC.recordCoinsFrom_pure,
      bind_map_left, Machine.closeProgram_bind, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  case false.true.«0» =>
    exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, hcor, rfl, by simp [ht1], by simp [htr1, ht1]⟩
  all_goals exact rhl_pure ⟨rfl, hcor, rfl, by simp [ht1], by simp [htr1, ht1]⟩

private theorem coupled_otpIdeal_hideZero_proto {κ : ℕ}
    (C₀ : Finset (Fin 2)) (inp : PortInput (adaptiveProtoSig 2 Bool Bool Unit Unit OtpWOView))
    (s₁ s₂ : OtpRS (Bool × Bool)) (hR : OtpIdealHideRel s₁ s₂)
    (hne0 : inp ≠ ⟨.netQuery, .corrupt 0⟩) :
    Coupled
      ((adaptiveProtoComp .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) κ C₀).handle inp
        s₁).eval
      ((adaptiveProtoComp .adaptive (UC.otpIdeal.withWriteOnce .nonErasing) κ C₀).handle inp
        s₂).eval
      fun y₁ y₂ => y₁.1 = y₂.1 ∧ OtpIdealHideRel y₁.2 y₂.2 := by
  have hcor := hR.1
  rcases inp with ⟨_ | _, pq⟩
  · rcases pq with ⟨i, x⟩ | _
    · dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run]
      by_cases hi : i ∈ s₁.corrupted
      · simp only [hi, hcor ▸ hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
          ProbComp.eval_pure]
        exact rhl_pure ⟨rfl, hR⟩
      · simp only [hi, hcor ▸ hi, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
        exact rhl_bind (coupled_otpIdeal_hideZero_party i x hR) fun _ _ ⟨ho, hr⟩ =>
          rhl_pure ⟨by rw [ho], hr⟩
    · simp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
        Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure, hcor]
      exact rhl_pure ⟨rfl, hR⟩
  · rcases pq with ⟨i, x⟩ | i | _
    · dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run]
      by_cases hi : i ∈ s₁.corrupted
      · simp only [hi, hcor ▸ hi, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
          bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
        exact rhl_bind (coupled_otpIdeal_hideZero_party i x hR) fun _ _ ⟨ho, hr⟩ =>
          rhl_pure ⟨by rw [ho], hr⟩
      · simp only [hi, hcor ▸ hi, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
          ProbComp.eval_pure]
        exact rhl_pure ⟨rfl, hR⟩
    · fin_cases i
      · exact False.elim (hne0 rfl)
      · rcases hR with ⟨hc, hinn, ht1, htr1⟩
        dsimp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
          UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal, UC.AdaptiveProtocol.corruptionReport]
        simp only [Fin.mk_one]
        by_cases h1 : (1 : Fin 2) ∈ s₁.corrupted
        · simp only [h1, hc ▸ h1, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
            ProbComp.eval_pure]
          exact rhl_pure ⟨by simp [ht1, htr1], hc, hinn, ht1, htr1⟩
        · simp only [h1, hc ▸ h1, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
            ProbComp.eval_pure]
          exact rhl_pure ⟨by simp [ht1, htr1], congrArg (insert 1) hc, hinn, ht1, htr1⟩
    · rcases hR with ⟨hc, hinn, ht1, htr1⟩
      simp only [adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run,
        UC.AdaptiveProtocol.withWriteOnce, UC.otpIdeal, UC.AdaptiveProtocol.recordSnapshot,
        Machine.closeProgram_pure, pure_bind, ProbComp.eval_pure]
      exact rhl_pure ⟨rfl, hc, hinn, ht1, by simp [htr1, ht1]⟩

private theorem otpSep_ideal_corrupt0_zero {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st₁ : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (ht : ts.token = .node .proto ⟨.netQuery, .corrupt 0⟩)
    (hh : .proto ∉ ts.halted) (hE : otpSepPostEnv c ts st₁.env) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f + 1) ts st₁).eval (some true) = 0 := by
  rw [runFrom_succ, map_bind, ProbComp.eval_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun ⟨ts', st'⟩ => ?_
  by_cases hm : (ts', st') ∈ (step (OtpIdealSys κ S) ts st₁).eval.support
  · supp_cases hm [step, ho, ht, hh, ↓reduceIte] with ⟨⟨o, p'⟩, hs, rfl, rfl⟩
    have h0' : (0 : Fin 2) ∈ p'.corrupted := by
      dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
      by_cases h0 : (0 : Fin 2) ∈ (st₁.node .proto).corrupted
      · rw [ite_eq_left h0] at hs
        supp_cases hs [Machine.closeProgram_pure]
        exact h0
      · rw [ite_eq_right h0] at hs
        supp_cases hs [Machine.closeProgram_pure]
        exact Finset.mem_insert_self 0 _
    have hE' : otpSepPostEnv c (ts.stepNode (OtpIdealSys κ S).wiring .proto o) st₁.env :=
      ⟨stepNode_ne_start ts .proto o, hE.2⟩
    have hst' : ∀ cor,
        (ts.stepNode (OtpIdealSys κ S).wiring .proto o).token =
          .env (.deliver ⟨.partyReply, .status cor⟩) → (0 : Fin 2) ∈ cor := by
      intro cor htk
      cases o with
      | emit p m =>
        cases p with
        | netReply =>
          simp [OtpIdealSys, adaptiveTypedPushSystem, execSystem, typed_push_simps,
            pushWiring, ActiveToken.ofDest] at htk
        | partyReply =>
          dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
            adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hs
          by_cases h0 : (0 : Fin 2) ∈ (st₁.node .proto).corrupted <;>
            simp only [h0, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
              ProbComp.eval_pure] at hs <;>
            (have h := congrArg Prod.fst (pmf_pure_eq_of_ne_zero ((PMF.mem_support_iff _ _).mp hs));
              simp at h)
      | _ => simp [typed_push_simps] at htk
    have h0'' : (0 : Fin 2) ∈
        ((st₁.updateNode .proto p').node .proto).corrupted := by simpa using h0'
    have ho'' : (ts.stepNode (OtpIdealSys κ S).wiring .proto o).output ≠ some true := by
      cases o <;> simp [typed_push_simps, ho]
    dsimp only []
    rw [otpSep_ideal_trap_zero f _ _ h0'' ho'' hE' hst', mul_zero]
  · rw [PMF.mem_support_iff, not_not] at hm
    simp [hm]

private theorem otpSep_hideZero_step_le {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st₁ st₂ : SystemState (OtpIdealSys κ S))
    (hto : ts.output = none) (hE : otpSepPostEnv c ts st₁.env)
    (hstep : Coupled (step (OtpIdealSys κ S) ts st₁).eval (step (OtpIdealSys κ S) ts st₂).eval
      fun x₁ x₂ => x₁.1 = x₂.1 ∧ x₁.2.env = x₂.2.env ∧ x₁.2.node .adv = x₂.2.node .adv ∧
        OtpIdealHideRel (x₁.2.node .proto) (x₂.2.node .proto))
    (ih : ∀ ts' s₁' s₂', s₁'.env = s₂'.env → s₁'.node .adv = s₂'.node .adv →
      OtpIdealHideRel (s₁'.node .proto) (s₂'.node .proto) → otpSepPostEnv c ts' s₁'.env →
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts' s₁').eval (some true) ≤
        ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts' s₂').eval (some true)) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f + 1) ts st₁).eval (some true) ≤
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f + 1) ts st₂).eval (some true) := by
  obtain ⟨ω, ⟨hL, hR⟩, hsupp⟩ := hstep
  rw [runFrom_succ, runFrom_succ, map_bind, map_bind, ProbComp.eval_bind, ProbComp.eval_bind,
    ← hL, ← hR, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun ⟨⟨ts₁, s₁'⟩, ⟨ts₂, s₂'⟩⟩ => ?_
  by_cases hmem : ((ts₁, s₁'), (ts₂, s₂')) ∈ ω.support
  · obtain ⟨hts, he', ha', hp'⟩ := hsupp _ hmem
    have hm1 : (ts₁, s₁') ∈ (step (OtpIdealSys κ S) ts st₁).eval.support := by
      rw [← hL, PMF.mem_support_map_iff]; exact ⟨_, hmem, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [Function.comp_apply] at *
    rw [← hts]
    rcases otpSep_postEnv_step_ok hE hto hm1 with hfl | ⟨_, hE'⟩ | ⟨_, _, hres, _, _⟩
    · rw [runFrom_of_output_isSome _ f (by simp [hfl]),
        runFrom_of_output_isSome _ f (by simp [hfl])]
      exact le_rfl
    · exact ih ts₁ s₁' s₂' he' ha' hp' hE'
    · rw [runFrom_of_output_isSome _ f (by simp [hres]),
        runFrom_of_output_isSome _ f (by simp [hres])]
      exact le_rfl
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

private theorem otpSep_ideal_hideZero_le {κ : ℕ} {c : Bool}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st₁ st₂ : SystemState (OtpIdealSys κ S))
    (he : st₁.env = st₂.env) (ha : st₁.node .adv = st₂.node .adv)
    (hp : OtpIdealHideRel (st₁.node .proto) (st₂.node .proto))
    (hE : otpSepPostEnv c ts st₁.env) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st₁).eval (some true) ≤
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st₂).eval (some true) := by
  induction f generalizing ts st₁ st₂ with
  | zero => simp [runFrom_zero]
  | succ f ih =>
    cases hto : ts.output with
    | some _ =>
      rw [runFrom_of_output_isSome _ (f + 1) (by simp [hto]),
        runFrom_of_output_isSome _ (f + 1) (by simp [hto])]
      simp [hto]
    | none =>
      cases ht : ts.token with
      | env _ =>
        refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
        rw [step_env _ hto ht, step_env _ hto ht, he, ProbComp.eval_bind, ProbComp.eval_bind]
        exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, rfl, ha, hp⟩
      | node j inp =>
        by_cases hh : j ∈ ts.halted
        · refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
          rw [step_node_of_mem_halted _ hto ht hh, step_node_of_mem_halted _ hto ht hh]
          exact rhl_pure ⟨rfl, he, ha, hp⟩
        · cases j with
          | adv =>
            refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
            rw [step_node_of_not_mem_halted _ hto ht hh,
              step_node_of_not_mem_halted _ hto ht hh, ha, ProbComp.eval_bind, ProbComp.eval_bind]
            exact rhl_bind_same _ fun _ _ => rhl_pure ⟨rfl, he, rfl, hp⟩
          | proto =>
            by_cases hcor0 : inp = ⟨.netQuery, .corrupt 0⟩
            · subst hcor0
              exact (otpSep_ideal_corrupt0_zero f ts st₁ hto ht hh hE).le.trans zero_le
            · refine otpSep_hideZero_step_le f ts st₁ st₂ hto hE ?_ ih
              rw [step_node_of_not_mem_halted _ hto ht hh,
                step_node_of_not_mem_halted _ hto ht hh, ProbComp.eval_bind, ProbComp.eval_bind]
              exact rhl_bind (coupled_otpIdeal_hideZero_proto (S.initial κ) inp _ _ hp hcor0)
                fun _ _ ⟨ho', hp'⟩ => rhl_pure ⟨by rw [ho'], he, by simp [ha], by simpa using hp'⟩

private theorem add_prob_le_one_of_coupled {α β : Type} {μ : PMF α} {ν : PMF β}
    {p : α → Prop} {q : β → Prop}
    (h : Coupled μ ν fun a b => ¬ (p a ∧ q b)) :
    μ.toOuterMeasure {a | p a} + ν.toOuterMeasure {b | q b} ≤ 1 := by
  classical
  obtain ⟨ω, ⟨rfl, rfl⟩, hsupp⟩ := h
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  calc ∑' x, (Set.indicator {x | p x.1} ω x + Set.indicator {x | q x.2} ω x)
      ≤ ∑' x, ω x := tsum_le_tsum fun x => by
        by_cases hx : x ∈ ω.support
        · have hn := hsupp x hx
          by_cases hp : p x.1 <;> by_cases hq : q x.2 <;> simp_all
        · rw [PMF.mem_support_iff, not_not] at hx
          simp [hx]
    _ = 1 := ω.tsum_coe

private theorem otpSep_match_disjoint (r₁ : OtpNetR) (cor : Finset (Fin 2)) :
    ¬ (otpSepMatch r₁ cor true = true ∧ otpSepMatch r₁ cor false = true) := by
  rintro ⟨h1, h2⟩
  cases r₁ with
  | party _ | net _ => simp [otpSepMatch] at h1
  | corrupt rep =>
    cases rep with
    | none => simp [otpSepMatch] at h1
    | some rep₁ =>
      simp only [otpSepMatch, Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at h1 h2
      cases Option.some_injective _ (h1.2.symm.trans h2.2)

private theorem otpSep_env_cont2_pair (κ : ℕ)
    (d : EnvDelivery (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR))
    (hns : ∀ z', d ≠ .start z') :
    (∃ m, ∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont2 o)) =
      pure ((.emit .partyQuery .status, some (otpSepCont3 o m)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State)) ∨
    (∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont2 o)) =
      pure ((.decide false, some (otpSepCont2 o)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State)) := by
  rcases d with z' | ⟨_ | _, m⟩ | _
  · exact (hns z' rfl).elim
  · exact Or.inr fun _ => by cases m <;> rfl
  · exact Or.inl ⟨m, fun o => adaptiveEnvComp_otpSepCont2 κ o m⟩
  · exact Or.inr fun _ => rfl

private theorem otpSep_env_cont3_pair (κ : ℕ) (r₁ : OtpNetR)
    (d : EnvDelivery (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR))
    (hns : ∀ z', d ≠ .start z') :
    (∃ cor, ∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont3 o r₁)) =
      pure ((.decide (o.elim false (otpSepMatch r₁ cor)), none) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State)) ∨
    (∀ o, (adaptiveEnvComp UC.otpSepEnv κ).handle d (some (otpSepCont3 o r₁)) =
      pure ((.decide false, some (otpSepCont3 o r₁)) :
        EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR) ×
          (adaptiveEnvComp UC.otpSepEnv κ).State)) := by
  rcases d with z' | ⟨_ | _, m⟩ | _
  · exact (hns z' rfl).elim
  · cases m with
    | party _ => exact Or.inr fun _ => rfl
    | status cor =>
      refine Or.inl ⟨cor, fun o => ?_⟩
      simp only [adaptiveEnvComp, otpSepCont3, adaptiveEnvAction, UC.advance_pure, map_pure]
  · exact Or.inr fun _ => rfl
  · exact Or.inr fun _ => rfl

private theorem otpSep_ideal_coupled_disjoint {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts₁ ts₂ : OtpIdealSched) (st₁ st₂ : SystemState (OtpIdealSys κ S))
    (hinv : ts₁.output = none ∧ ts₂.output = none ∧ ts₁.token = ts₂.token ∧
      ts₁.halted = ts₂.halted ∧ (∀ z', ts₁.token ≠ .env (.start z')) ∧ st₁.node = st₂.node ∧
      ((st₁.env = some (otpSepCont2 (some true)) ∧ st₂.env = some (otpSepCont2 (some false))) ∨
       (∃ r₁, st₁.env = some (otpSepCont3 (some true) r₁) ∧
              st₂.env = some (otpSepCont3 (some false) r₁)))) :
    Coupled ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts₁ st₁).eval
      ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts₂ st₂).eval
      fun o₁ o₂ => ¬ (o₁ = some true ∧ o₂ = some true) := by
  induction f generalizing ts₁ ts₂ st₁ st₂ with
  | zero =>
    simp only [runFrom_zero, map_pure, ProbComp.eval_pure]
    exact rhl_pure (by simp [hinv.1])
  | succ f ih =>
    obtain ⟨ho1, ho2, htk, hhl, hns, hnd, henv⟩ := hinv
    cases ht : ts₁.token with
    | node j inp =>
      have ht2 : ts₂.token = .node j inp := htk.symm.trans ht
      rw [runFrom_succ, runFrom_succ, map_bind, map_bind, ProbComp.eval_bind, ProbComp.eval_bind]
      by_cases hh : j ∈ ts₁.halted
      · rw [step_node_of_mem_halted _ ho1 ht hh, step_node_of_mem_halted _ ho2 ht2 (hhl ▸ hh)]
        simp only [ProbComp.eval_pure, PMF.pure_bind, ho1, ho2]
        exact ih { ts₁ with token := .env .resume, output := none }
          { ts₂ with token := .env .resume, output := none } st₁ st₂
          ⟨rfl, rfl, rfl, hhl, (fun _ hz => nomatch hz), hnd, henv⟩
      · rw [step_node_of_not_mem_halted _ ho1 ht hh,
          step_node_of_not_mem_halted _ ho2 ht2 (hhl ▸ hh)]
        simp only [congrFun hnd j, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure,
          PMF.pure_bind]
        exact rhl_bind_same _ fun ⟨o, _⟩ _ => ih _ _ _ _
          ⟨by cases o <;> simp [typed_push_simps, ho1], by cases o <;> simp [typed_push_simps, ho2],
            by cases o <;> simp [typed_push_simps],
            by cases o <;> simp [typed_push_simps, hhl],
            stepNode_ne_start ts₁ j o, funext fun j' => by
              by_cases hj : j' = j
              · subst hj; simp [SystemState.updateNode]
              · simp [SystemState.updateNode, hj, congrFun hnd j'], henv⟩
    | env d =>
      have ht2 : ts₂.token = .env d := htk.symm.trans ht
      rw [runFrom_succ, runFrom_succ, step_env _ ho1 ht, step_env _ ho2 ht2]
      have hfalse (t₁ t₂ : OtpIdealSched) (u₁ u₂ : SystemState (OtpIdealSys κ S))
          (h1 : t₁.output = some false) (h2 : t₂.output = some false) :
          Coupled ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f t₁ u₁).eval
            ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f t₂ u₂).eval
            fun o₁ o₂ => ¬ (o₁ = some true ∧ o₂ = some true) := by
        rw [runFrom_of_output_isSome _ f (by simp [h1]),
          runFrom_of_output_isSome _ f (by simp [h2])]
        simp only [map_pure, ProbComp.eval_pure, h1, h2]
        exact rhl_pure (by simp)
      have hnsd : ∀ z', d ≠ .start z' := fun z' hz =>
        hns z' (ht.trans (congrArg ActiveToken.env hz))
      rcases henv with ⟨he₁, he₂⟩ | ⟨r₁, he₁, he₂⟩ <;> rw [he₁, he₂]
      · dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem]
        rcases otpSep_env_cont2_pair κ d hnsd with ⟨m, hE⟩ | hE
        · rw [hE (some true), hE (some false)]; simp only [pure_bind]
          exact ih _ _ _ _ ⟨by simp [typed_push_simps, ho1], by simp [typed_push_simps, ho2],
            by simp [typed_push_simps], by simp [typed_push_simps, hhl],
            stepEnv_ne_start ts₁ hns _, hnd, Or.inr ⟨m, rfl, rfl⟩⟩
        · rw [hE (some true), hE (some false)]; simp only [pure_bind]
          exact hfalse _ _ _ _ (by simp [typed_push_simps]) (by simp [typed_push_simps])
      · dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem]
        rcases otpSep_env_cont3_pair κ r₁ d hnsd with ⟨cor, hE⟩ | hE
        · rw [hE (some true), hE (some false)]; simp only [pure_bind]
          rw [runFrom_of_output_isSome _ f (by simp [typed_push_simps]),
            runFrom_of_output_isSome _ f (by simp [typed_push_simps])]
          simp only [map_pure, ProbComp.eval_pure, typed_push_simps]
          exact rhl_pure (by simpa using otpSep_match_disjoint r₁ cor)
        · rw [hE (some true), hE (some false)]; simp only [pure_bind]
          exact hfalse _ _ _ _ (by simp [typed_push_simps]) (by simp [typed_push_simps])

private theorem otpSep_ideal_none_env_zero {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (hns : ∀ z', ts.token ≠ .env (.start z'))
    (he : st.env = some (otpSepCont2 none) ∨ ∃ r₁, st.env = some (otpSepCont3 none r₁)) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) = 0 := by
  induction f generalizing ts st with
  | zero => simp [runFrom_zero, ho]
  | succ f ih =>
    rw [runFrom_succ, map_bind, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun ⟨ts₂, st₂⟩ => ?_
    by_cases hm : (ts₂, st₂) ∈ (step (OtpIdealSys κ S) ts st).eval.support
    · cases htk : ts.token with
      | node j _ =>
        by_cases hhj : j ∈ ts.halted
        · supp_cases hm [step, ho, htk, hhj, ↓reduceIte]
          dsimp only []
          rw [ih _ _ rfl (fun _ hz => by simp at hz) he, mul_zero]
        · supp_cases hm [step, ho, htk, hhj, ↓reduceIte] with ⟨⟨o, _⟩, _, rfl, rfl⟩
          dsimp only []
          have hw : (OtpIdealSys κ S).wiring =
              adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR := rfl
          rw [ih _ _ (by cases o <;> simp [typed_push_simps, ho])
            (by rw [hw]; exact stepNode_ne_start ts j o)
            (by simpa [SystemState.updateNode] using he), mul_zero]
      | env d =>
        supp_cases hm [step, ho, htk] with ⟨⟨o, _⟩, hs, rfl, rfl⟩
        have hdone (o' : EnvOutcome (adaptiveEnvSig 2 Bool Bool OtpNetQ OtpNetR))
            (e' : (OtpIdealSys κ S).env.State)
            (h : (SchedulerState.stepEnv (OtpIdealSys κ S).wiring ts o').output = some false) :
            (step (OtpIdealSys κ S) ts st).eval
                (ts.stepEnv (OtpIdealSys κ S).wiring o', ⟨e', st.node⟩) *
              ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f
                (ts.stepEnv (OtpIdealSys κ S).wiring o') ⟨e', st.node⟩).eval (some true) = 0 := by
          rw [runFrom_of_output_isSome _ f (by simp [h])]; simp [h]
        have hnsd : ∀ z', d ≠ .start z' := fun z' hz =>
          hns z' (htk.trans (congrArg ActiveToken.env hz))
        rcases he with h2 | ⟨r₁, h3⟩
        · rw [h2] at hs
          have hne := (PMF.mem_support_iff _ _).mp hs
          dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem] at hne
          rcases otpSep_env_cont2_pair κ d hnsd with ⟨m, hS⟩ | hS
          · rw [(congrArg ProbComp.eval (hS none)).trans (ProbComp.eval_pure _)] at hne
            rcases Prod.mk.inj (pmf_pure_eq_of_ne_zero hne).symm with ⟨ho', he'⟩
            dsimp only []; rw [← ho', ← he']
            exact mul_eq_zero_of_right _ (ih _ _ (by simp [typed_push_simps, ho])
              (stepEnv_ne_start ts hns _) (Or.inr ⟨m, rfl⟩))
          · rw [(congrArg ProbComp.eval (hS none)).trans (ProbComp.eval_pure _)] at hne
            rcases Prod.mk.inj (pmf_pure_eq_of_ne_zero hne).symm with ⟨ho', he'⟩
            dsimp only []; rw [← ho', ← he']
            exact hdone _ _ (by simp [typed_push_simps])
        · rw [h3] at hs
          have hne := (PMF.mem_support_iff _ _).mp hs
          dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem] at hne
          rcases otpSep_env_cont3_pair κ r₁ d hnsd with ⟨_, hS⟩ | hS <;>
            (rw [(congrArg ProbComp.eval (hS none)).trans (ProbComp.eval_pure _)] at hne
             rcases Prod.mk.inj (pmf_pure_eq_of_ne_zero hne).symm with ⟨ho', he'⟩
             dsimp only []; rw [← ho', ← he']
             exact hdone _ _ (by simp [typed_push_simps]))
    · rw [PMF.mem_support_iff, not_not] at hm
      simp [hm]

private theorem otpSep_ideal_after_party0_none {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (ht : ts.token = .env (.deliver ⟨.partyReply, .party none⟩))
    (he : st.env = some otpSepCont1) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  have hns : ∀ z', ts.token ≠ .env (.start z') := by simp [ht]
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f =>
    rw [runFrom_succ, step_env _ ho ht, he]
    dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem]
    rw [adaptiveEnvComp_otpSepCont1]
    simp only [pure_bind]
    have hz := otpSep_ideal_none_env_zero f
      (ts.stepEnv (OtpIdealSys κ S).wiring (.emit .advQuery (.corrupt 1)))
      ⟨some (otpSepCont2 none), st.node⟩ (by simp [typed_push_simps, ho])
      (stepEnv_ne_start ts hns _) (Or.inl rfl)
    exact hz.le.trans zero_le

private theorem otpSep_ideal_after_party0_coin {κ : ℕ}
    {S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR}
    (f : ℕ) (ts : OtpIdealSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (he : st.env = some otpSepCont1) :
    let Pwo := UC.otpIdeal.withWriteOnce .nonErasing
    let rs := st.node .proto
    let W := adaptiveWiring 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR
    ((fun x => x.1.output) <$> (ProbComp.unifFin 1 >>= fun k =>
      runFrom (OtpIdealSys κ S) f
        (ts.stepNode W .proto (.emit .partyReply (.party (some (decide (k.val = 0))))))
        (st.updateNode .proto (Pwo.recordSnapshot κ
          ⟨(true, false), fun j => if j = 0 then rs.inner.tapes 0 ++
            [{ input := false, output := some (decide (k.val = 0)), coins := [⟨1, k⟩],
               postView := () }] else rs.inner.tapes j⟩
          rs.corrupted rs.trace)))).eval (some true) ≤ (2 : ℝ≥0∞)⁻¹ := by
  intro Pwo rs W
  rw [map_bind, ProbComp.eval_bind, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin]
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f' =>
    let ts' (c : Bool) := (ts.stepNode W .proto (.emit .partyReply (.party (some c)))).stepEnv
      W (.emit .advQuery (.corrupt 1))
    let st2 (c : Bool) := { (st.updateNode .proto (Pwo.recordSnapshot κ
      ⟨(true, false), rs.inner.tapes⟩ rs.corrupted rs.trace)) with
      env := some (otpSepCont2 (some c)) }
    have hstep (k : Fin 2) :
        ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (f' + 1)
          (ts.stepNode W .proto (.emit .partyReply (.party (some (decide (k.val = 0))))))
          (st.updateNode .proto (Pwo.recordSnapshot κ
            ⟨(true, false), fun j => if j = 0 then rs.inner.tapes 0 ++
              [{ input := false, output := some (decide (k.val = 0)), coins := [⟨1, k⟩],
                 postView := () }] else rs.inner.tapes j⟩
            rs.corrupted rs.trace))).eval (some true) ≤
        ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' (ts' (decide (k.val = 0)))
          (st2 (decide (k.val = 0)))).eval (some true) := by
      have htok : (ts.stepNode W .proto
          (.emit .partyReply (.party (some (decide (k.val = 0)))))).token =
          ActiveToken.env (.deliver ⟨PushEnvIn.partyReply,
            AdaptivePartyR.party (some (decide (k.val = 0)))⟩) := rfl
      rw [runFrom_succ, step_env _ (by simp [typed_push_simps, ho]) htok]
      dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, SystemState.updateNode]
      rw [he, adaptiveEnvComp_otpSepCont1]
      simp only [pure_bind]
      exact otpSep_ideal_hideZero_le f' _ _ _ rfl
        (by simp [st2, SystemState.updateNode, Function.update])
        ⟨rfl, rfl,
          by simp [st2, SystemState.updateNode, Function.update,
            UC.AdaptiveProtocol.recordSnapshot, Pwo, UC.AdaptiveProtocol.withWriteOnce],
          by simp [st2, SystemState.updateNode, Function.update,
            UC.AdaptiveProtocol.recordSnapshot, Pwo, UC.AdaptiveProtocol.withWriteOnce]⟩
        ⟨stepEnv_ne_start _ (stepNode_ne_start ts .proto _) _, Or.inl rfl⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (hstep 0) zero_le)
      (mul_le_mul_of_nonneg_left (hstep 1) zero_le)).trans ?_
    rw [← mul_add]
    have hdisj := add_prob_le_one_of_coupled (p := (· = some true)) (q := (· = some true))
      (otpSep_ideal_coupled_disjoint f' (ts' true) (ts' false) (st2 true) (st2 false)
        ⟨by simp [ts', typed_push_simps, ho], by simp [ts', typed_push_simps, ho],
          by simp [ts', typed_push_simps], by simp [ts', typed_push_simps],
          stepEnv_ne_start _ (stepNode_ne_start ts .proto _) _, rfl, Or.inl ⟨rfl, rfl⟩⟩)
    have hdisj' :
        ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' (ts' true) (st2 true)).eval
          (some true) +
        ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f' (ts' false) (st2 false)).eval
          (some true) ≤ 1 := by
      simpa only [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using hdisj
    simpa [ts', st2] using mul_le_mul_of_nonneg_left hdisj' (zero_le (a := (2 : ℝ≥0∞)⁻¹))

private theorem otpSep_ideal_after_party1 (κ : ℕ)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
    (f : ℕ) (ts : OtpIdealSched) (st : SystemState (OtpIdealSys κ S))
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .proto ⟨.partyQuery, .party 0 false⟩)
    (he : st.env = some otpSepCont1) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) f ts st).eval (some true) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f =>
    rw [runFrom_succ, step_node_of_not_mem_halted _ ho ht (by simp [hh])]
    by_cases h0 : (0 : Fin 2) ∈ (st.node .proto).corrupted
    · simp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
        adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run, h0, ↓reduceIte,
        Machine.closeProgram_pure, pure_bind, AdaptivePartyR.ofSpec]
      exact otpSep_ideal_after_party0_none f _ _ (by simp [typed_push_simps, ho])
        (by simp [typed_push_simps, pushWiring, ActiveToken.ofDest]) he
    · rcases hs : (st.node .proto).inner.inner with ⟨_ | _, _ | _⟩
      case false.true =>
        simp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
          UC.otpIdeal, UC.recordCoins, UC.AdaptiveProtocol.recordSnapshot, StateT.run, h0,
          ↓reduceIte, hs, Bool.not_false, Bool.and_self, UC.recordCoinsFrom_bind,
          UC.recordCoinsFrom_sample_unifFin, UC.recordCoinsFrom_pure, bind_map_left,
          Machine.closeProgram_bind, Machine.closeProgram_pure, bind_assoc, pure_bind,
          AdaptivePartyR.ofSpec]
        exact otpSep_ideal_after_party0_coin f ts st ho he
      all_goals
        simp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter, UC.AdaptiveProtocol.withWriteOnce,
          UC.otpIdeal, UC.recordCoins, StateT.run, h0, ↓reduceIte, hs, Bool.not_true,
          Bool.not_false, Bool.and_false, Bool.false_and, Machine.closeProgram_bind,
          Machine.closeProgram_pure, pure_bind, map_pure, AdaptivePartyR.ofSpec]
        exact otpSep_ideal_after_party0_none f _ _ (by simp [typed_push_simps, ho])
          (by simp [typed_push_simps, pushWiring, ActiveToken.ofDest]) he

private theorem pmf_bind_le_of_le {α β : Type} (p : PMF α) (f : α → PMF β) (b : β) (c : ℝ≥0∞)
    (h : ∀ x ∈ p.support, f x b ≤ c) : (p.bind f) b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' x, p x * f x b
      ≤ ∑' x, p x * c := tsum_le_tsum fun x => by
        by_cases hx : x ∈ p.support
        · exact mul_le_mul_of_nonneg_left (h x hx) zero_le
        · rw [PMF.mem_support_iff, not_not] at hx
          rw [hx, zero_mul, zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem eval_exec_true_eq_run_some_true {eSig : PortSig} {nSig : PushRole → PortSig}
    (S : TypedSystem eSig nSig) (z : List Bool) (fuel : ℕ) :
    (exec S z fuel).eval true = (run S z fuel).eval (some true) := by
  rw [eval_exec, PMF.map_apply, tsum_eq_single (some true)]
  · simp
  · intro o ho; cases o with | none => simp | some b => cases b <;> simp_all

private theorem otpSep_ideal_after_init_le_half (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit OtpWOView OtpNetQ OtpNetR)
    (fuel : ℕ) (node₀ : ∀ j, ((OtpIdealSys κ S).comp j).State) :
    ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) fuel (SchedulerState.initial z)
      ⟨(none : Option (AdaptiveEnvCont 2 Bool Bool OtpNetQ OtpNetR)), node₀⟩).eval (some true) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  cases fuel with
  | zero => simp [runFrom_zero, SchedulerState.initial]
  | succ fuel =>
    rw [runFrom_succ, step_env _ (show (SchedulerState.initial z).output = none from rfl)
      (show (SchedulerState.initial z).token = .env (.start z) from rfl)]
    dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem]
    rw [adaptiveEnvComp_otpSepStart]
    simp only [pure_bind]
    cases fuel with
    | zero => simp [runFrom_zero, SchedulerState.initial, typed_push_simps]
    | succ fuel =>
      have ht1 : ((SchedulerState.initial z).stepEnv (OtpIdealSys κ S).wiring
          (.emit .partyQuery (.party 1 false))).token =
          ActiveToken.node PushRole.proto ⟨PushProtoIn.partyQuery,
            UC.AdaptivePartyQ.party 1 false⟩ := rfl
      refine (show ((fun x => x.1.output) <$> runFrom (OtpIdealSys κ S) (fuel + 1)
        ((SchedulerState.initial z).stepEnv (OtpIdealSys κ S).wiring
          (.emit .partyQuery (.party 1 false)))
        ⟨some otpSepCont0, node₀⟩).eval (some true) ≤ _ from ?_)
      rw [runFrom_succ, step_node_of_not_mem_halted _
        (by simp [SchedulerState.initial, typed_push_simps]) ht1
        (by simp [SchedulerState.initial, typed_push_simps]),
        map_bind, ProbComp.eval_bind]
      refine pmf_bind_le_of_le _ _ _ _ fun ⟨ts₂, st₂⟩ hm => ?_
      supp_cases hm with ⟨⟨o, _⟩, hs, rfl, rfl⟩
      have ho2 : ((SchedulerState.initial z).stepEnv (OtpIdealSys κ S).wiring
            (.emit .partyQuery (.party 1 false)) |>.stepNode (OtpIdealSys κ S).wiring
            PushRole.proto o).output = none := by
        cases o <;> simp [SchedulerState.initial, typed_push_simps]
      have h_reply {o} {s'} (h : (o, s') ∈ (((OtpIdealSys κ S).comp .proto).handle
            ⟨PushProtoIn.partyQuery, UC.AdaptivePartyQ.party 1 false⟩
            (node₀ PushRole.proto)).eval.support) :
          ∃ o₁, o = PushOutcome.emit PushProtoOut.partyReply (AdaptivePartyR.party o₁) := by
        have hne := (PMF.mem_support_iff _ _).mp h
        dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
          adaptiveClosedProtoComp, UC.adaptiveRouter, StateT.run] at hne
        by_cases h1 : (1 : Fin 2) ∈ (node₀ PushRole.proto).corrupted
        · simp only [h1, ↓reduceIte, Machine.closeProgram_pure, pure_bind,
            ProbComp.eval_pure] at hne
          exact ⟨none, (by
            simpa [AdaptivePartyR.ofSpec] using
              congrArg Prod.fst (pmf_pure_eq_of_ne_zero hne))⟩
        · simp only [h1, ↓reduceIte, Machine.closeProgram_bind, Machine.closeProgram_pure,
            bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure] at hne
          obtain ⟨⟨_, _⟩, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hne
          exact ⟨_, (by
            simpa [AdaptivePartyR.ofSpec] using
              congrArg Prod.fst (pmf_pure_eq_of_ne_zero h2))⟩
      cases fuel with
      | zero => rw [runFrom_zero, map_pure, ProbComp.eval_pure, ho2]; simp
      | succ f' =>
        obtain ⟨o₁, rfl⟩ := h_reply hs
        rw [runFrom_succ, step_env _ ho2 (show _ = ActiveToken.env
          (.deliver ⟨PushEnvIn.partyReply, AdaptivePartyR.party o₁⟩) from rfl)]
        dsimp only [OtpIdealSys, adaptiveTypedPushSystem, execSystem, SystemState.updateNode]
        rw [adaptiveEnvComp_otpSepCont0]; simp only [pure_bind]
        exact otpSep_ideal_after_party1 κ S f' _ _
          (by simp [SchedulerState.initial, typed_push_simps])
          (by simp [SchedulerState.initial, typed_push_simps]) rfl rfl

/-- **Unconditional ideal-side upper bound for ALL simulators and ALL ideal fuels:** against
`otpIdeal.withWriteOnce .nonErasing`, every simulator `S` (even computationally unbounded, with no
query or polynomial bound) and every ideal scheduler fuel `fuel : ℕ` achieves success probability
at most `1 / 2` on `otpSepEnv`. -/
theorem succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half
    (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit)
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit))) (fuel : ℕ) :
    Game.succProbability (exec (adaptiveTypedPushSystem .adaptive
        (UC.otpIdeal.withWriteOnce .nonErasing) S UC.otpSepEnv κ) z fuel).eval ≤ 1 / 2 := by
  have hprob : (run (OtpIdealSys κ S) z fuel).eval (some true) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [eval_run]
    refine pmf_bind_le_of_le _ _ _ _ fun st₀ hinit => ?_
    rw [eval_init_adaptiveTypedPushSystem] at hinit
    supp_cases hinit with ⟨_, _, _, _, rfl⟩
    simpa only [ProbComp.eval_map] using otpSep_ideal_after_init_le_half κ z S fuel _
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ by norm_num]
  change (exec (OtpIdealSys κ S) z fuel).eval true ≤ _
  rw [eval_exec_true_eq_run_some_true]
  exact hprob

/-- **Unconditional `≥ 1 / 2` coin-exposure separation in `adaptiveTypedPushSystem`:** under
`withWriteOnce .nonErasing`, `otpSepEnv` achieves distinguishing advantage at least `1 / 2` at any
real fuel `f₁ ≥ 11` against *every* simulator `S` (unbounded) and *every* ideal fuel `f₂ : ℕ`. -/
theorem advantage_adaptiveTypedPushSystem_otpSep_ge_half (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Bool Bool Unit Unit (UC.WriteOnceView Bool Bool Unit)
      (UC.AdaptiveNetQ 2 Bool Unit)
      (UC.AdaptiveNetR Bool Unit (UC.WriteOnceView Bool Bool Unit)))
    {f₁ : ℕ} (hf₁ : 11 ≤ f₁) (f₂ : ℕ) :
    1 / 2 ≤ Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv κ) z f₁).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing)
        S UC.otpSepEnv κ) z f₂).eval := by
  have h1 := succProbability_adaptiveTypedPushSystem_otpSep_real_eq_one κ z hf₁
  have h2 := succProbability_adaptiveTypedPushSystem_otpSep_ideal_le_half κ z S f₂
  rw [← NNReal.coe_le_coe, Game.coe_advantage, h1, NNReal.coe_one]
  have h2R : (Game.succProbability (exec (OtpIdealSys κ S) z f₂).eval : ℝ) ≤ 1 / 2 := by
    simpa using NNReal.coe_le_coe.mpr h2
  rw [abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  linarith

/-! #### Closed non-vacuity checks -/

private example :
    Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .erasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) []
        (ucPullBridgeFuel 4 1)).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .erasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) []
        (ucPullBridgeFuel 4 1)).eval = 0 :=
  advantage_adaptiveTypedPushSystem_otp_withWriteOnce_erasing_eq_zero .adaptive
    (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0 []
    ((UC.otpSepEnv_isQueryBounded le_rfl).of_le fun q => by cases q <;> simp)
    (fun _ _ => (UC.adaptiveDummyAdversary_polyBounded (fun _ => ∅) Unit Unit 0).2 _ _
      |>.of_le fun q => by cases q <;> simp)
    (by simp [ucPullBridgeFuel])

private example :
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 10).eval none = 1 ∧
    (run (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval none = 0 ∧
    1 / 2 ≤ Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpReal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 11).eval
      (exec (adaptiveTypedPushSystem .adaptive (UC.otpIdeal.withWriteOnce .nonErasing)
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.otpSepEnv 0) [] 0).eval :=
  ⟨by simp [eval_run_adaptiveTypedPushSystem_otpSep_real_none_eq_ite],
   by simp [eval_run_adaptiveTypedPushSystem_otpSep_real_none_eq_ite],
   advantage_adaptiveTypedPushSystem_otpSep_ge_half 0 []
     (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) le_rfl 0⟩

end NegativeSide

end Cslib.Crypto.Protocols.UC.TypedPush
