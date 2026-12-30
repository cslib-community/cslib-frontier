/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFEMultiParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFEMultiParty.Witnesses
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Machine.CoinFixing

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of Multi-Party Polytime SFE

Lifts the three multi-party deterministic polytime SFE constructions of `PolyTimeSFEMultiParty`
(`maliciousGMWCircuitFamilyProtocolOfBC`, `maliciousGMWCircuitFamilyProtocolOfHCom2`, and
`maliciousGMWCircuitFamilyProtocolOfHCom2OT` realizing `fsfePolyTime` under `syncBarrier`) into
`ucTypedPushSystem` (`ucTypedPushGame`), using `TypedPushPolyTimeSFEMultiParty.Budgets` and
`TypedPushPolyTimeSFEMultiParty.Witnesses`. Because `PolyTimeSFEMultiParty` hides `hC` and explicit
`compSim D A` behind `Computational.EmulatesOn`, this module is not imported; we call
`exists_circuitFamily_eval_exec_eq_fsfePolyTime` directly and compose with
`witness_fsfeCircuitFamily_fsfePolyTime`.

## Model and scope

Original intermediate library infrastructure, not OT completeness, unrestricted
`Computational.Realizes`, or `Computational.BoundedEmulation`; no hardness assumptions.

* **Embedded pull-bridge only:** wraps pull components (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) in
  `ucTypedPushSystem`; native `PushComponent` / `EnvComponent`, adaptive corruptions, and ITM UC
  [Canetti2020] are outside scope.
* **Inherited stand-ins:** fixed `n`, single session, static `Cset`, synchronous `finalizeWire` and
  abort gated by nonempty `Cset`. `OfBC` uses explicit local `fMultiBCWord`, `fMultiHComWord`, and
  pairwise `fHComMulWord`; `OfHCom2` uses pairwise `fHCom2Word` and `fHComMulWord` with implicit
  broadcast; `OfHCom2OT` uses pairwise `fHCom2Word` and `fot Bool` with inline authenticated
  channels and implicit broadcast. None implements broadcast from point-to-point channels.
* **Budgets & exactness:** real fuel `ucPullBridgeFuel bZ tA`, ideal fuel
  `ucPullBridgeFuel bZ (tA * B Cset)` (`maliciousGMWOfBCSimExtBound` or
  `maliciousGMWPolyTimeSimExtBound`). Reachable-run sampling bounds cover `OfBC` only
  (`multiHComSimWord` is not `@[expose]`). Pointwise/`IndistinguishableWithin` lifts hold for all
  `n` (including `0`). `OfBC` and `OfHCom2` (via `multiHComErr`) are exact at `Cset = ∅ ∨ univ`;
  `OfHCom2OT` is coin-free (`max tA 1 * bZ`), call-independent (`authGMWOfHCom2OTBaseErr`) when
  downward closed, and exact **only at `n ≤ 1`** (for `n ≥ 2`, `mulExtCap` remains and the simulator
  is not wrapped in `fullCorruptionSim`).
* **Strict-PPT & `Profile.execCut`:** for `n ≥ 1`, inherits `SteadyAdversaryAdmissible`,
  uniform strict-PPT samplers, `HasPolyRequestCost` (all reply sequences) for `Profile.execCut`, and
  for `OfHCom2OT` a polynomial call bound on `absorbAdversary` unless `Cset` is downward closed.
  `Computational.ExecCap` is on the pull-model ideal run; steadiness-free `IsPPT encBool` transfers
  by output-law equality (`isPPT_typedPush_of_eq`), not a TM running the push scheduler.
* **Honest runs & fuel separations:** multi-query `repeatPushProbeEnv`, full-corruption, and two-hop
  `pushProbeEnv` separations live in `TypedPushPolyTimeSFEMultiParty.Witnesses`. At `n = 1`,
  `wIn = wOut = 1`, `Cset = ∅`, `F = Prod.snd` on the explicit `0`-gate identity circuit, real runs
  finish at exact `69` (`< 73`) and ideal runs from `133` (`OfBC`, `< 145`) or `101` (`< 109`);
  `pairCount 1 = 0`, so pairwise traffic, broadcast receive, and AND sacrifice are not exercised.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `PolyTimeSFEMultiPartyTypedPushProfiles`: transparent `abbrev` for the paired uncapped and
  `Profile.execCut` `UC.TypedPush` transfer statement (with real and ideal `IsPPT encBool` laws).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `isQueryBounded_run_maliciousGMWOfBC_typedPush`: `OfBC` real/ideal reachable-run sampling bounds.
* `ucTypedPush_maliciousGMWOfBC_fsfePolyTime_concrete_of_syncBarrier`,
  `ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_concrete_of_syncBarrier`,
  `ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_concrete_of_syncBarrier`: pointwise lifts.
* `ucTypedPush_maliciousGMWOfBC_fsfePolyTime_indist_of_syncBarrier`,
  `ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_indist_of_syncBarrier`,
  `ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_indist_of_syncBarrier`,
  `ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_indist_exact_of_syncBarrier`: game-level lifts.
* `isPPT_exec_ucTypedPush_maliciousGMWOfBC_fsfePolyTime_of_cost`,
  `isPPT_exec_ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_of_cost`,
  `isPPT_exec_ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_of_cost`: steadiness-free `IsPPT` laws.
* `exists_maliciousGMWOfBC_typedPush_fsfePolyTime_of_syncBarrier`,
  `exists_maliciousGMWOfHCom2_typedPush_fsfePolyTime_of_syncBarrier`,
  `exists_maliciousGMWOfHCom2OT_typedPush_fsfePolyTime_of_syncBarrier`: polytime `F` headlines.
* `eval_run_ucTypedPush_maliciousGMWOfBC_honest_threshold`,
  `eval_run_ucTypedPush_maliciousGMWOfHCom2_honest_threshold`,
  `eval_run_ucTypedPush_maliciousGMWOfHCom2OT_honest_threshold`: single-party honest-run thresholds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 4, and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Explicit-broadcast sampling budgets and shared transfer helpers -/

/-- Reachable-run sampling-call budgets for `OfBC` real and `fsfePolyTime` ideal runs. -/
theorem isQueryBounded_run_maliciousGMWOfBC_typedPush (n : ℕ) (wIn wOut : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {AdvQ AdvR : Type}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) AdvQ AdvR}
    {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    {κ tA tZ : ℕ} {z : List Bool} (hA : (A κ Cset).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel₁ fuel₂ : ℕ) :
    let tP := authGMWBCProtocolBudget n
    let tS := ucCompSimBound (maliciousGMWOfBCSimCallBound Cset) tA
    (TypedPush.run (ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C)
        A Cset Z κ) z fuel₁).IsQueryBounded (tA + tP + fuel₁ * max tZ (max tA tP)) ∧
      (TypedPush.run (ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBC n wIn wOut C) A) Cset Z κ)
        z fuel₂).IsQueryBounded (tS + fuel₂ * max tZ tS) := by
  have hF : ((fsfePolyTime n wIn wOut F).toProtocol κ Cset).IsBounded 0 :=
    isBounded_toProtocol _ κ Cset (.pure _ 0) (fun _ _ _ => .pure _ 0) (fun _ _ => .pure _ 0)
  have hS := hA.comp (isBounded_maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset)
  exact ⟨isQueryBounded_run_ucTypedPushSystem
      (isBounded_maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C κ Cset) hA hZ fuel₁, by
    simpa only [Nat.add_zero, Nat.max_zero] using
      isQueryBounded_run_ucTypedPushSystem hF hS hZ fuel₂⟩

private theorem card_mul_sub_le {n : ℕ} (Cset : Finset (Fin n)) :
    Cset.card * (n - Cset.card) ≤ n * (n - 1) := by
  have hc : Cset.card ≤ n := by simpa using Cset.card_le_univ
  rcases Nat.eq_zero_or_pos Cset.card with h0 | _
  · simp [h0]
  · exact Nat.mul_le_mul hc (by omega)

section Helpers

variable {n : ℕ} {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
  {N M Q R : Type} {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M}
  {D : Adversary n (RoutedNetQ n (SFEInput (List Bool)) N) (RoutedNetR (SFEOutput (List Bool)) M)
    (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)}
  {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R}
  {Cset : Finset (Fin n)} {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R}

private theorem advantage_ofHCom2OT_ext
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) Q R)
    {κ q : ℕ} {z : List Bool}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
        (fsfeCircuitFamily n wIn wOut C).toProtocol A
        (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ z ≤
      maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ q := by
  rw [advantage_compSim]
  obtain ⟨prog, hprog, hle⟩ := exists_isQueryBounded_env_advantage_le _ _ _ _ Cset _ hq
  exact hle.trans (advantage_maliciousGMWCircuitFamilyOfHCom2OT_dummy_le n wIn wOut C Cset
    (fun _ _ => prog) κ q z hprog)

private theorem liftConcrete {κ bZ tA tD fuel₁ fuel₂ : ℕ} {z : List Bool} {ε : ℝ≥0} {P : Prop}
    (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hD : (D κ Cset).IsExtQueryBounded tD) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hf₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hf₂ : ucPullBridgeFuel bZ (tA * tD) ≤ fuel₂)
    (hadv : advantage π (fsfeCircuitFamily n wIn wOut C).toProtocol A (compSim D A) Cset Z κ z ≤ ε)
    (hzero : P → ε = 0) :
    let real := ucTypedPushSystem π A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol (compSim D A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤ ε ∧
      (P → (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  have hS := hA.comp hD
  have hr := eval_exec_ucTypedPushSystem π A Cset Z κ z hZ hA hf₁
  have hi := (eval_exec_ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol (compSim D A)
    Cset Z κ z hZ hS hf₂).trans
    (eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ hC (compSim D A) Cset Z z).symm
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero π A Cset Z κ z hZ hA hf₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ (compSim D A) Cset Z κ z hZ hS hf₂,
    by rwa [hr, hi], fun hP => ?_⟩
  rw [hr, hi, ← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  exact hadv.trans_eq (hzero hP)

private theorem liftIndist {Resource : Type*} {B : Finset (Fin n) → ℕ}
    {Within : ℕ → Resource → UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hD : ∀ κ Cset, (D κ Cset).IsExtQueryBounded (B Cset))
    (hadv : ∀ κ r t, Within κ r t → advantage π (fsfeCircuitFamily n wIn wOut C).toProtocol A
      (compSim D A) t.corrupted t.env κ t.aux ≤ ε κ r)
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA, ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
      (A κ t.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧
      ucPullBridgeFuel bZ (tA * B t.corrupted) ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁)
      (ucTypedPushGame (fsfePolyTime n wIn wOut F).toProtocol (compSim D A) fuel₂) Within ε :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r t hw => by
      dsimp only [ucGame]
      rw [← eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ)]
      exact hadv κ r t hw)
    (fun κ r t hw => let ⟨bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r t hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r t hw => let ⟨bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r t hw
      ⟨bZ, _, hZ, hA.comp (hD κ t.corrupted), hf₂⟩)

private theorem liftExecPPT [NeZero n] {ctl : WordPort Q R}
    {realNet : WordPort (RoutedNetQ n (SFEInput (List Bool)) N)
      (RoutedNetR (SFEOutput (List Bool)) M)} {tD : ℕ} {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hcode : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hDppt : D.IsPPT (sfeFamilyIdealNetPort n) realNet)
    (hDq : ∀ κ, (D κ Cset).IsExtQueryBounded tD) (hreal : IsPPT encBool (UC.exec π A Cset Z))
    (hA : A.IsPPT realNet ctl) (hcostA : AdversaryRequestCostBounded realNet ctl A)
    (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) :
    (∀ {fuel₁ : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z)) ∧
    (∀ {fuel₂ : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * tD) ≤ fuel₂ κ z) →
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (fsfePolyTime n wIn wOut F).toProtocol (compSim D A) Cset Z κ) z (fuel₂ κ z)) :=
  ⟨isPPT_typedPush_of_eq hreal hZq hAq, isPPT_typedPush_of_eq
    ((isPPT_ideal_exec_fsfeCircuitFamily_compSim_of_cost n C
      (ComputableInPolyTime.unary_to_binary.comp hwIn) hcode hDppt hA hcostA Cset hZ hcostZ).congr
      fun κ z => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) (compSim D A) Cset Z z)
    hZq (fun κ => (hAq κ).comp (hDq κ))⟩

/-- Paired uncapped (`p₀`) and `Profile.execCut` (`p`) embedded `UC.TypedPush` transfer statement
(with real and ideal `IsPPT encBool` on `p`) from `π` to `fsfePolyTime` via `compSim D A`. -/
abbrev PolyTimeSFEMultiPartyTypedPushProfiles {n : ℕ} [NeZero n] {wIn wOut : ℕ → ℕ} {N M Q R : Type}
    (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M)
    (D : Adversary n (RoutedNetQ n (SFEInput (List Bool)) N) (RoutedNetR (SFEOutput (List Bool)) M)
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
    (F : ℕ × List Bool → List Bool) (ctl : WordPort Q R)
    (p₀ p : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R)
    (B : Finset (Fin n) → ℕ) : Prop :=
  let ideal := (fsfePolyTime n wIn wOut F).toProtocol
  let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
  let atFuel (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R)
      (Cset : Finset (Fin n)) (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
      (P : (ℕ → List Bool → ProbComp Bool) → (ℕ → List Bool → ProbComp Bool) → Prop) : Prop :=
    ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
      (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
      (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * B Cset) ≤ fuel₂ κ z) →
      P (fun κ z => TypedPush.exec (ucTypedPushSystem π A Cset Z κ) z (fuel₁ κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem ideal (compSim D A) Cset Z κ) z (fuel₂ κ z))
  (∀ A, p₀.Eligible ctl A → (maliciousGMWCircuitFamilyTarget n Q R).Eligible ctl (compSim D A) ∧
    ∀ Cset Z, p₀.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
      (maliciousGMWCircuitFamilyTarget n Q R).Tests (sfeFamilyPartyPort n) ctl
        (compSim D A) Cset Z ∧ atFuel A Cset Z Computational.Close) ∧
  (∀ A, p.Eligible ctl A → tgt.Eligible ctl (compSim D A) ∧
    ∀ Cset Z, p.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
      tgt.Tests (sfeFamilyPartyPort n) ctl (compSim D A) Cset Z ∧
      atFuel A Cset Z fun rE iE => Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE)

private theorem liftProfiles [NeZero n] {ctl : WordPort Q R}
    {p₀ p : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R}
    {B : Finset (Fin n) → ℕ}
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hF : (fsfePolyTime n wIn wOut F).IsPPT (sfeFamilyPartyPort n) (sfeBackPort n))
    (hDq : ∀ κ Cset, (D κ Cset).IsExtQueryBounded (B Cset))
    (hw₀ : ∀ A, p₀.Eligible ctl A → Computational.Witness (sfeFamilyPartyPort n) ctl p₀
      (maliciousGMWCircuitFamilyTarget n Q R) π
      (fsfeCircuitFamily n wIn wOut C).toProtocol A (compSim D A))
    (hw : ∀ A, p.Eligible ctl A → Computational.Witness (sfeFamilyPartyPort n) ctl p
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) π
      (fsfeCircuitFamily n wIn wOut C).toProtocol A (compSim D A))
    (hr : ∀ A, p.Eligible ctl A → ∀ Cset Z, p.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
      IsPPT encBool (UC.exec π A Cset Z)) :
    PolyTimeSFEMultiPartyTypedPushProfiles (wIn := wIn) (wOut := wOut) π D F ctl p₀ p B := by
  refine ⟨fun A hA => ⟨(hw₀ A hA).eligible, fun Cset Z hZ => ⟨(hw₀ A hA).carry Cset Z hZ,
      fun hZq hAq hf₁ hf₂ => typedPush_of_close_two_fuel (fun draw hdraw => by
        simpa only [Computational.sampled, eval_exec_fsfeCircuitFamily_eq_fsfePolyTime _ (hC _)]
          using (hw₀ A hA).close Cset Z hZ draw hdraw)
        hZq hAq (fun κ => (hAq κ).comp (hDq κ Cset)) hf₁ hf₂⟩⟩, fun A hA => ?_⟩
  have w := (hw A hA).trans (witness_fsfeCircuitFamily_fsfePolyTime hC (hw A hA).eligible.1)
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  have hSq κ := (hAq κ).comp (hDq κ Cset)
  exact ⟨typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq hSq hf₁ hf₂,
    isPPT_typedPush_of_eq (hr A hA Cset Z hZ) hZq hAq hf₁,
    isPPT_typedPush_of_eq (w.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol hZ) hZq hSq hf₂⟩

end Helpers

/-! ### Concrete pointwise and `Game.IndistinguishableWithin` transfers -/

section Pointwise

variable (n : ℕ) (wIn wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)) {AdvQ AdvR : Type}
  (Cset : Finset (Fin n)) (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
    AdvQ AdvR) (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
  (hC : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
include hC hZ

/-- **Concrete `UC.TypedPush` transfer (`OfBC`):** explicit `fMultiBCWord`, `fMultiHComWord`,
`fHComMulWord` (`syncBarrier`), all `n`, exact at `Cset = ∅ ∨ Cset = Finset.univ`. -/
theorem ucTypedPush_maliciousGMWOfBC_fsfePolyTime_concrete_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) AdvQ AdvR)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMWOfBCSimExtBound Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfBC n wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        (gmwCircuitFamilyCap n wIn wOut C κ : ℝ≥0) *
          ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
      (Cset = ∅ ∨ Cset = Finset.univ →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) :=
  liftConcrete hC (isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset) hZ hA
    hfuel₁ hfuel₂ (advantage_maliciousGMWCircuitFamilyOfBC_compSim_le n wIn wOut C A Cset Z κ z)
    fun h => by rcases h with rfl | rfl <;> simp

/-- **Concrete `UC.TypedPush` transfer (`OfHCom2`):** pairwise `fHCom2Word` and `fHComMulWord`,
implicit broadcast (`syncBarrier`), all `n`, `multiHComErr`, exact at `∅` or `univ`. -/
theorem ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_concrete_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMWPolyTimeSimExtBound Cset) ≤ fuel₂) :
    let cap := gmwCircuitFamilyCap n wIn wOut C
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        multiHComErr n (authGMWMultiCap n cap) Cset κ +
          (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
            (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
      (Cset = ∅ ∨ Cset = Finset.univ →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) :=
  liftConcrete hC (isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset) hZ hA
    hfuel₁ hfuel₂ (by
      rw [advantage_compSim, maliciousGMWCircuitFamilyProtocolOfHCom2,
        maliciousGMWCircuitFamilySimOfHCom2, advantage_maliciousGMWCircuitFamilyCompose_dummy_eq,
        advantage_compSim_dummy]
      set cap := gmwCircuitFamilyCap n wIn wOut C
      refine (advantage_triangle _ (authGMWWordProtocol n cap) _ _
        (authGMWWordSimOfHCom2 n cap) _ Cset _ κ z).trans ?_
      rw [advantage_compSim]
      exact add_le_add (advantage_authGMWWordOfHCom2_slot0_le n _ Cset _ κ z)
        (advantage_authGMWWord_dummy_le n _ Cset _ κ z))
    fun h => by rcases h with rfl | rfl <;> simp [multiHComErr]

/-- **Concrete `UC.TypedPush` transfer (`OfHCom2OT`):** pairwise `fHCom2Word` and `fot Bool`
(`syncBarrier`), all `n`: `max tA 1 * bZ`, downward-closed base error, exact at `n ≤ 1`. -/
theorem ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_concrete_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * maliciousGMWPolyTimeSimExtBound Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      A Cset Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ (max tA 1 * bZ) ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ) ∧
      (n ≤ 1 → (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  have hD := isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset
  obtain ⟨ht1, ht2, hadv, _⟩ := liftConcrete (P := False) hC hD hZ hA hfuel₁ hfuel₂
    (advantage_ofHCom2OT_ext A
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)) False.elim
  have hr := eval_exec_ucTypedPushSystem
    (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C) A Cset Z κ z hZ hA hfuel₁
  have hi := (eval_exec_ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
    (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ z hZ (hA.comp hD)
    hfuel₂).trans (eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ hC _ Cset Z z).symm
  refine ⟨ht1, ht2, hadv, fun hex => by
    rw [hr, hi]
    exact advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact n wIn wOut C A hex Z κ z,
    fun hn => ?_⟩
  have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
  have hEU : Cset = ∅ ∨ Cset = Finset.univ := Cset.eq_empty_or_nonempty.imp_right fun ⟨i, hi⟩ =>
    Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi
  rw [hr, hi, ← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change advantage (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
    (fsfeCircuitFamily n wIn wOut C).toProtocol A _ Cset Z κ z ≤ 0
  rw [advantage_compSim, maliciousGMWCircuitFamilyProtocolOfHCom2OT,
    maliciousGMWCircuitFamilySimOfHCom2OT, advantage_maliciousGMWCircuitFamilyCompose_dummy_eq,
    advantage_compSim_dummy]
  set cap := gmwCircuitFamilyCap n wIn wOut C
  refine (advantage_triangle _ (authGMWWordProtocolOfHCom2 n cap) _ _
    (authGMWWordTailSimOfHCom2OT n cap) _ Cset _ κ z).trans ?_
  refine (add_le_add (d := 0) (advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap
    (C := Cset) (fun i j hij _ => absurd hij (by omega)) _ κ z) ?_).trans_eq (by simp [hp])
  dsimp only [authGMWWordSimOfHCom2OT]
  refine (advantage_triangle _ (authGMWWordProtocol n cap) _ _
    (compSim (authGMWWordSimOfHCom2 n cap) (authGMWWordTailSimOfHCom2OT n cap)) _ Cset _ κ z).trans
    ?_
  rw [advantage_compSim, advantage_compSim]
  exact (add_le_add (advantage_authGMWWordOfHCom2_slot0_le n cap Cset _ κ z)
    (advantage_authGMWWord_dummy_le n cap Cset _ κ z)).trans_eq
    (by rcases hEU with rfl | rfl <;> simp [multiHComErr])

end Pointwise

section Indist

variable (n : ℕ) (wIn wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type} {Resource : Type*}
  {Within : ℕ → Resource → UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool))
    AdvQ AdvR → Prop} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
include hC

/-- `Game.IndistinguishableWithin` transfer for `OfBC` (`authGMWWordErr`). -/
theorem ucTypedPush_maliciousGMWOfBC_fsfePolyTime_indist_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) AdvQ AdvR)
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA, ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
      (A κ t.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧
      ucPullBridgeFuel bZ (tA * maliciousGMWOfBCSimExtBound t.corrupted) ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBC n wIn wOut C) A) fuel₂)
      Within (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C) κ) :=
  liftIndist hC (isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC n wIn wOut C)
    (fun κ _ t _ => (advantage_maliciousGMWCircuitFamilyOfBC_compSim_le n wIn wOut C A
      t.corrupted t.env κ t.aux).trans <| by
        dsimp only [authGMWWordErr]
        rel [card_mul_sub_le t.corrupted]) hsuff

/-- `Game.IndistinguishableWithin` transfer for `OfHCom2`. -/
theorem ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_indist_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR)
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA, ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
      (A κ t.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧
      ucPullBridgeFuel bZ (tA * maliciousGMWPolyTimeSimExtBound t.corrupted) ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) fuel₂)
      Within (fun κ _ => maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C κ) :=
  liftIndist hC (isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C)
    (fun κ _ t _ => (advantage_maliciousGMWCircuitFamilyOfHCom2_compSim_le n wIn wOut C A
      t.corrupted t.env κ t.aux).trans <| by
        dsimp only [maliciousGMWCircuitFamilyOfHCom2Err, authGMWWordErr]
        rel [card_mul_sub_le t.corrupted]) hsuff

/-- `Game.IndistinguishableWithin` transfer for `OfHCom2OT` (call-indexed error). -/
theorem ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_indist_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR)
    {q : ℕ → Resource → ℕ}
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA, ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
      (A κ t.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧
      ucPullBridgeFuel bZ (tA * maliciousGMWPolyTimeSimExtBound t.corrupted) ≤ fuel₂ κ t.aux ∧
      ((∀ i j : Fin n, i < j → j ∈ t.corrupted → i ∈ t.corrupted) ∨
        ProbOracleComp.IsQueryBounded (absorbAdversary t.corrupted A t.env κ t.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) fuel₂)
      Within (fun κ r => maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ (q κ r)) :=
  liftIndist hC (isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C)
    (fun κ r t hw => by
      obtain ⟨_, _, _, _, _, _, hq⟩ := hsuff κ r t hw
      exact hq.elim (fun hex => (advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact
        n wIn wOut C A hex t.env κ t.aux).trans (le_add_of_nonneg_right zero_le))
        (advantage_ofHCom2OT_ext A))
    (fun κ r t hw => let ⟨bZ, tA, hZ, hA, hf₁, hf₂, _⟩ := hsuff κ r t hw
      ⟨bZ, tA, hZ, hA, hf₁, hf₂⟩)

/-- Downward-closed `Game.IndistinguishableWithin` transfer for `OfHCom2OT`. -/
theorem ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_indist_exact_of_syncBarrier
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR)
    (hsuff : ∀ κ r t, Within κ r t →
      (∀ i j : Fin n, i < j → j ∈ t.corrupted → i ∈ t.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
        (A κ t.corrupted).IsExtQueryBounded tA ∧ ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧
        ucPullBridgeFuel bZ (tA * maliciousGMWPolyTimeSimExtBound t.corrupted) ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C) A fuel₁)
      (ucTypedPushGame (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) fuel₂)
      Within (fun κ _ => authGMWOfHCom2OTBaseErr n (gmwCircuitFamilyCap n wIn wOut C) κ) :=
  liftIndist hC (isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C)
    (fun κ r t hw => advantage_maliciousGMWCircuitFamilyOfHCom2OT_compSim_le_of_exact n wIn wOut C
      A (hsuff κ r t hw).1 t.env κ t.aux) (fun κ r t hw => (hsuff κ r t hw).2)

end Indist

/-! ### Steadiness-free `IsPPT` output-law transfers -/

section ExecPPT

variable (n : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ} (F : ℕ × List Bool → List Bool)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hcode : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR} (Cset : Finset (Fin n))
  {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
  (hZ : Z.IsPPT (sfeFamilyPartyPort n) ctl)
  (hcostZ : HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z)
  {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
  (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
include hwIn hcode hC hZ hcostZ hZq

/-- Steadiness-free real/ideal `IsPPT encBool` laws for `OfBC` (by output-law equality). -/
theorem isPPT_exec_ucTypedPush_maliciousGMWOfBC_fsfePolyTime_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealQ n) (Unit ⊕ AuthGMWBCRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfBCRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfBCRealNetPort n) ctl A)
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) :
    (∀ {fuel₁ : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C) A Cset Z κ) z (fuel₁ κ z)) ∧
    (∀ {fuel₂ : ℕ → List Bool → ℕ},
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMWOfBCSimExtBound Cset) ≤ fuel₂ κ z) →
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBC n wIn wOut C) A) Cset Z κ) z (fuel₂ κ z)) :=
  liftExecPPT hwIn hcode hC (maliciousGMWCircuitFamilySimOfBC_isPPT n C hwIn hcode)
    (fun κ => isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset)
    (isPPT_real_exec_maliciousGMWCircuitFamilyOfBC_of_cost n C hwIn hcode hA hcostA Cset hZ hcostZ)
    hA hcostA hZ hcostZ hZq hAq

/-- Steadiness-free real/ideal `IsPPT encBool` laws for `OfHCom2` (by output-law equality). -/
theorem isPPT_exec_ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2RealQ n) (Unit ⊕ AuthGMWOfHCom2RealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2RealNetPort n) ctl A)
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) :
    (∀ {fuel₁ : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C) A Cset Z κ) z (fuel₁ κ z)) ∧
    (∀ {fuel₂ : ℕ → List Bool → ℕ},
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMWPolyTimeSimExtBound Cset) ≤
        fuel₂ κ z) → IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) A) Cset Z κ) z (fuel₂ κ z)) :=
  liftExecPPT hwIn hcode hC (maliciousGMWCircuitFamilySimOfHCom2_isPPT n C hwIn hcode)
    (fun κ => isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset)
    (isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2 n C hwIn hcode ctl hA hcostA Cset hZ hcostZ)
    hA hcostA hZ hcostZ hZq hAq

/-- Steadiness-free real/ideal `IsPPT encBool` laws for `OfHCom2OT` (by output-law equality; no
`absorbAdversary` call cap). -/
theorem isPPT_exec_ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_of_cost
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfHCom2OTRealQ n) (Unit ⊕ AuthGMWOfHCom2OTRealR n) AdvQ AdvR}
    (hA : A.IsPPT (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n) ctl A)
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) :
    (∀ {fuel₁ : ℕ → List Bool → ℕ}, (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
      IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C) A Cset Z κ) z (fuel₁ κ z)) ∧
    (∀ {fuel₂ : ℕ → List Bool → ℕ},
      (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * maliciousGMWPolyTimeSimExtBound Cset) ≤
        fuel₂ κ z) → IsPPT encBool fun κ z => TypedPush.exec (ucTypedPushSystem
        (fsfePolyTime n wIn wOut F).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) A) Cset Z κ) z (fuel₂ κ z)) :=
  liftExecPPT hwIn hcode hC (maliciousGMWCircuitFamilySimOfHCom2OT_isPPT n C hwIn hcode)
    (fun κ => isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset)
    (isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT n C hwIn hcode hA hcostA Cset hZ hcostZ)
    hA hcostA hZ hcostZ hZq hAq

end ExecPPT

/-! ### Single-compilation `Profile.execCut` and uncapped headlines for arbitrary polytime `F` -/

section Headlines

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool} (n : ℕ) [NeZero n]
  (hwIn : ComputableInPolyTime wIn encUnary encUnary)
  (hwOut : ComputableInPolyTime wOut encUnary encUnary)
  (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
include hwIn hwOut hF

/-- **Polytime multi-party SFE in `UC.TypedPush` (`OfBC`):** compiles `F` once over `fMultiBCWord`,
`fMultiHComWord`, and `fHComMulWord` (`syncBarrier`), giving `hC`, `π.IsPPT`, negligible
`authGMWWordErr`, dummy `Profile.execCut`, and uncapped / `Profile.execCut` lifts with `IsPPT`. -/
theorem exists_maliciousGMWOfBC_typedPush_fsfePolyTime_of_syncBarrier :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfBC n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfBCRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWBCRealNetPort n)) ∧
      Negligible (authGMWWordErr n (gmwCircuitFamilyCap n wIn wOut C)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfBCExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        PolyTimeSFEMultiPartyTypedPushProfiles (wIn := wIn) (wOut := wOut) π D F ctl
          (maliciousGMWCircuitFamilyOfBCSource n ctl)
          (maliciousGMWCircuitFamilyOfBCExecCutSource n ctl) maliciousGMWOfBCSimExtBound := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfBC_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  exact ⟨C, hcode, hC, maliciousGMWCircuitFamilyProtocolOfBC_isPPT n C hwIn hcode,
    negligible_authGMWWordErr n (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode),
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl =>
    liftProfiles hC (fsfePolyTime_isPPT n (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF)
      (isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC n wIn wOut C)
      (fun _ => maliciousGMWCircuitFamilyOfBC_witness_of_syncBarrier n C hwIn hcode ctl)
      (fun _ => maliciousGMWCircuitFamilyOfBC_execCut_admissible_witness_of_syncBarrier
        n C hwIn hcode ctl)
      (fun _ ⟨hAp, hAs⟩ Cset _ ⟨hZp, hZc⟩ => isPPT_real_exec_maliciousGMWCircuitFamilyOfBC_of_cost
        n C hwIn hcode hAp hAs.requestCostBounded Cset hZp hZc)⟩

/-- **Polytime multi-party SFE in `UC.TypedPush` (`OfHCom2`):** compiles `F` once over `fHCom2Word`
and `fHComMulWord` with implicit broadcast (`syncBarrier`), giving `hC`, `π.IsPPT`,
negligible error, dummy `Profile.execCut`, and uncapped / `Profile.execCut` lifts with `IsPPT`. -/
theorem exists_maliciousGMWOfHCom2_typedPush_fsfePolyTime_of_syncBarrier :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfHCom2RealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfHCom2RealNetPort n)) ∧
      Negligible (maliciousGMWCircuitFamilyOfHCom2Err n wIn wOut C) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        PolyTimeSFEMultiPartyTypedPushProfiles (wIn := wIn) (wOut := wOut) π D F ctl
          (maliciousGMWCircuitFamilyOfHCom2Source n ctl)
          (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl)
          maliciousGMWPolyTimeSimExtBound := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  exact ⟨C, hcode, hC, maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n C hwIn hcode,
    negligible_maliciousGMWCircuitFamilyOfHCom2Err n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode),
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl =>
    liftProfiles hC (fsfePolyTime_isPPT n (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF)
      (isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C)
      (fun _ => maliciousGMWCircuitFamilyOfHCom2_witness_of_syncBarrier n C hwIn hcode ctl)
      (fun _ => maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier
        n C hwIn hcode ctl)
      (fun _ ⟨hAp, hAs⟩ Cset _ ⟨hZp, hZc⟩ => isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2
        n C hwIn hcode ctl hAp hAs.requestCostBounded Cset hZp hZc)⟩

/-- **Polytime multi-party SFE in `UC.TypedPush` (`OfHCom2OT`):** compiles `F` once over
`fHCom2Word` and `fot Bool` with inline channels and implicit broadcast (`syncBarrier`).
Requires a polynomial call bound on `absorbAdversary` unless `Cset` is downward closed. -/
theorem exists_maliciousGMWOfHCom2OT_typedPush_fsfePolyTime_of_syncBarrier :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfHCom2OTRealNetPort n)) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => maliciousGMWCircuitFamilyOfHCom2OTErr n wIn wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        PolyTimeSFEMultiPartyTypedPushProfiles (wIn := wIn) (wOut := wOut) π D F ctl
          (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl)
          (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl)
          maliciousGMWPolyTimeSimExtBound := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfHCom2OT_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  exact ⟨C, hcode, hC, maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n C hwIn hcode,
    fun _ => negligible_maliciousGMWCircuitFamilyOfHCom2OTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode),
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl =>
    liftProfiles hC (fsfePolyTime_isPPT n (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF)
      (isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C)
      (fun _ => maliciousGMWCircuitFamilyOfHCom2OT_witness_of_syncBarrier n C hwIn hcode ctl)
      (fun _ => maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier
        n C hwIn hcode ctl)
      (fun _ ⟨hAp, hAs⟩ Cset _ ⟨hZp, _, hZc⟩ => isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT
        n C hwIn hcode hAp hAs.requestCostBounded Cset hZp hZc)⟩

end Headlines

/-! ### Single-party honest-run thresholds -/

private theorem liftHonest {N M : Type}
    (π : Protocol 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) N M)
    (D : Adversary 1 (RoutedNetQ 1 (SFEInput (List Bool)) N) (RoutedNetR (SFEOutput (List Bool)) M)
      (GMWCircuitFamilyIdealQ 1) (GMWCircuitFamilyIdealR 1))
    (embed : AuthGMWNetQ 1 → RoutedNetQ 1 (SFEInput (List Bool)) N)
    (b : Bool) (κ tD : ℕ) (z : List Bool) (hD : (D κ ∅).IsExtQueryBounded tD)
    (hi : (UC.exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol D ∅
      (polyTimeSFEMultiPartyHonestEnv embed b) κ z).eval = PMF.pure true)
    (heq : ProbOracleComp.IsQueryBounded
        (polyTimeSFEMultiPartyHonestEnv (AdvR := RoutedNetR (SFEOutput (List Bool)) M)
          embed b κ z) 18 →
      (TypedPush.exec (ucTypedPushSystem π (dummyAdversary 1 _ _) ∅
        (polyTimeSFEMultiPartyHonestEnv embed b) κ) z (ucPullBridgeFuel 18 1)).eval =
      (TypedPush.exec (ucTypedPushSystem
        (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
        (compSim D (dummyAdversary 1 _ _)) ∅
        (polyTimeSFEMultiPartyHonestEnv embed b) κ) z (ucPullBridgeFuel 18 (1 * tD))).eval) :
    let Z := polyTimeSFEMultiPartyHonestEnv embed b
    let real := ucTypedPushSystem π (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      D ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 16 * (2 * (tD + 1)) + 5 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 16 * (2 * (tD + 1)) + 5 ≤ fuel₂ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₁ ≤ 68 then 1 else 0 := by
  intro Z real ideal
  have hZ18 : ProbOracleComp.IsQueryBounded (Z κ z) 18 :=
    (isQueryBounded_polyTimeSFEMultiPartyHonestEnv embed b κ z).of_le fun q => by cases q <;> simp
  have h1 : (dummyAdversary 1 (RoutedNetQ 1 (SFEInput (List Bool)) N)
      (RoutedNetR (SFEOutput (List Bool)) M) κ ∅).IsExtQueryBounded 1 :=
    Machine.isExtQueryBounded_id _
  have hr : (UC.exec π (dummyAdversary 1 _ _) ∅ Z κ z).eval = PMF.pure true :=
    (eval_exec_ucTypedPushSystem π _ ∅ Z κ z hZ18 h1
      (le_refl (ucPullBridgeFuel 18 1))).symm.trans <| (heq hZ18).trans <|
      (eval_exec_ucTypedPushSystem _ (compSim D (dummyAdversary 1 _ _)) ∅ Z κ z hZ18
        (h1.comp hD) (le_refl (ucPullBridgeFuel 18 (1 * tD)))).trans <| by
        rw [exec_compSim, absorbAdversary_dummy]
        exact hi
  have hlo (f) (hf : f ≤ 68) : (TypedPush.run real z f).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none π ∅ Z κ z (k := 68)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hf
  have hhi (f) (hf : 69 ≤ f) : (TypedPush.run real z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost π _ ∅ Z κ z
      (isCostBounded_polyTimeSFEMultiPartyHonestEnv embed b κ z 0 2 4) h1 hf, hr, PMF.pure_map]
  have hid (f) (hf : 16 * (2 * (tD + 1)) + 5 ≤ f) :
      (TypedPush.run ideal z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ D ∅ Z κ z
      (isCostBounded_polyTimeSFEMultiPartyHonestEnv embed b κ z 0 2 (2 * (tD + 1))) hD
      (by omega), hi, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun f₁ f₂ hf₂ => ?_⟩
  by_cases hf₁ : f₁ ≤ 68
  · simp [advantage_typedPushGame_of_eval_run_eq_pure (hlo f₁ hf₁) (hid f₂ hf₂), hf₁]
  · simp [advantage_typedPushGame_of_eval_run_eq_pure (hhi f₁ (by omega)) (hid f₂ hf₂), hf₁]

private theorem idCircuit1_eval (κ : ℕ) (x : Fin (1 * 1) → Bool) (j : Fin (1 * 1)) :
    (Circuit.wiring Boolean.signature id).eval Boolean.interpretation x j =
      (Prod.snd (κ, List.ofFn x)).getD j.val false := by
  simp [Circuit.eval_wiring, List.getD_eq_getElem?_getD, show j = 0 from Fin.ext (by omega)]

/-- **Single-party honest threshold (`OfBC`):** explicit `0`-gate 1-bit identity (`Cset = ∅`,
`F = Prod.snd`); real `68` vs. `69` (`< 73`), ideal `≥ 133` (`< 145`). -/
theorem eval_run_ucTypedPush_maliciousGMWOfBC_honest_threshold (b : Bool) (κ : ℕ) (z : List Bool) :
    let C : ℕ → Circuit Boolean.signature (1 * 1) (1 * 1) := fun _ => .wiring Boolean.signature id
    let Z := polyTimeSFEMultiPartyHonestEnv (fun q => maliciousGMWOfBCOuterQ (.step q)) b
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC 1 (fun _ => 1) (fun _ => 1)
      C) (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      (maliciousGMWCircuitFamilySimOfBC 1 (fun _ => 1) (fun _ => 1) C) ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 133 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 133 ≤ fuel₂ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₁ ≤ 68 then 1 else 0 :=
  have hB : maliciousGMWOfBCSimExtBound (∅ : Finset (Fin 1)) = 3 := by decide
  liftHonest _ _ _ b κ 3 z (hB ▸ isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC 1 _ _ _ κ ∅)
    (eval_exec_fsfePolyTime_maliciousGMWOfBC_honest_ideal b κ z) fun hZ => by
      obtain ⟨_, _, _, heq⟩ := ucTypedPush_maliciousGMWOfBC_fsfePolyTime_concrete_of_syncBarrier 1
        (fun _ => 1) (fun _ => 1) Prod.snd (fun _ => .wiring Boolean.signature id) ∅ _ κ z
        (idCircuit1_eval κ) hZ (dummyAdversary 1 _ _) (Machine.isExtQueryBounded_id _) le_rfl
        (by rw [hB])
      exact heq (.inl rfl)

/-- **Single-party honest threshold (`OfHCom2`):** explicit `0`-gate 1-bit identity (`Cset = ∅`,
`F = Prod.snd`); real `68` vs. `69` (`< 73`), ideal `≥ 101` (`< 109`). -/
theorem eval_run_ucTypedPush_maliciousGMWOfHCom2_honest_threshold (b : Bool) (κ : ℕ)
    (z : List Bool) :
    let C : ℕ → Circuit Boolean.signature (1 * 1) (1 * 1) := fun _ => .wiring Boolean.signature id
    let Z := polyTimeSFEMultiPartyHonestEnv maliciousGMWOfHCom2OuterQ b
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfHCom2 1 (fun _ => 1)
      (fun _ => 1) C) (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2 1 (fun _ => 1) (fun _ => 1) C) ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 101 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 101 ≤ fuel₂ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₁ ≤ 68 then 1 else 0 :=
  have hB : maliciousGMWPolyTimeSimExtBound (∅ : Finset (Fin 1)) = 2 := by decide
  liftHonest _ _ _ b κ 2 z (hB ▸ isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 1 _ _ _ κ ∅)
    (eval_exec_fsfePolyTime_maliciousGMWOfHCom2_honest_ideal b κ z) fun hZ => by
      obtain ⟨_, _, _, heq⟩ := ucTypedPush_maliciousGMWOfHCom2_fsfePolyTime_concrete_of_syncBarrier
        1 (fun _ => 1) (fun _ => 1) Prod.snd (fun _ => .wiring Boolean.signature id) ∅ _ κ z
        (idCircuit1_eval κ) hZ (dummyAdversary 1 _ _) (Machine.isExtQueryBounded_id _) le_rfl
        (by rw [hB])
      exact heq (.inl rfl)

/-- **Single-party honest threshold (`OfHCom2OT`):** explicit `0`-gate 1-bit identity (`Cset = ∅`,
`F = Prod.snd`); real `68` vs. `69` (`< 73`), ideal `≥ 101` (`< 109`). -/
theorem eval_run_ucTypedPush_maliciousGMWOfHCom2OT_honest_threshold (b : Bool) (κ : ℕ)
    (z : List Bool) :
    let C : ℕ → Circuit Boolean.signature (1 * 1) (1 * 1) := fun _ => .wiring Boolean.signature id
    let Z := polyTimeSFEMultiPartyHonestEnv maliciousGMWOfHCom2OTOuterQ b
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfHCom2OT 1 (fun _ => 1)
      (fun _ => 1) C) (dummyAdversary 1 _ _) ∅ Z κ
    let ideal := ucTypedPushSystem (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2OT 1 (fun _ => 1) (fun _ => 1) C) ∅ Z κ
    (∀ f, f ≤ 68 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, 69 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, 101 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 101 ≤ fuel₂ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₁ ≤ 68 then 1 else 0 :=
  have hB : maliciousGMWPolyTimeSimExtBound (∅ : Finset (Fin 1)) = 2 := by decide
  liftHonest _ _ _ b κ 2 z
    (hB ▸ isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT 1 _ _ _ κ ∅)
    (eval_exec_fsfePolyTime_maliciousGMWOfHCom2OT_honest_ideal b κ z) fun hZ => by
      obtain ⟨_, _, _, _, heq⟩ :=
        ucTypedPush_maliciousGMWOfHCom2OT_fsfePolyTime_concrete_of_syncBarrier 1 (fun _ => 1)
          (fun _ => 1) Prod.snd (fun _ => .wiring Boolean.signature id) ∅ _ κ z (idCircuit1_eval κ)
          hZ (dummyAdversary 1 _ _) (Machine.isExtQueryBounded_id _) le_rfl (by rw [hB])
      exact heq le_rfl

/-! ### Closed non-vacuity and boundary instances -/

section Demo3

variable {RQ RR : Type}
  (port : WordPort (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ RQ))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RR)))
  (π : Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (Unit ⊕ RQ) (Unit ⊕ RR))
  (D : Adversary 3 (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ RQ))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RR))
    (GMWCircuitFamilyIdealQ 3) (GMWCircuitFamilyIdealR 3))

private abbrev Demo3Ok (err : ℕ → ℝ≥0) : Prop :=
  let S := compSim D (dummyAdversary 3 _ _)
  let Z := pushProbeEnv (n := 3) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (AdvR := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RR)) (.inr (.inl ()))
  let ideal := (fsfePolyTime 3 id id Prod.snd).toProtocol
  let rE κ z := TypedPush.exec (ucTypedPushSystem π (dummyAdversary 3 _ _) {2} Z κ) z 5
  let iE κ z := TypedPush.exec (ucTypedPushSystem ideal S {2} Z κ) z 15
  (∃ κ, err κ < 1) ∧ (Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) port
    ideal).Tests (sfeFamilyPartyPort 3) port S {2} Z ∧
    Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE

private theorem demo3_of_profiles
    {p₀ p : Computational.Profile 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RQ) (Unit ⊕ RR) (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ RQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RR))}
    {B : Finset (Fin 3) → ℕ} {err : ℕ → ℝ≥0} (hB : B {2} = 6) (hn : Negligible err)
    (hprof : PolyTimeSFEMultiPartyTypedPushProfiles (wIn := id) (wOut := id)
      π D Prod.snd port p₀ p B)
    (helig : p.Eligible port (dummyAdversary 3 _ _))
    (hmk :
      let Z := pushProbeEnv (n := 3) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (AdvR := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RR)) (.inr (.inl ()))
      Z.IsPPT (sfeFamilyPartyPort 3) port → HasPolyRequestCost (sfeFamilyPartyPort 3) port Z →
        p.Tests (sfeFamilyPartyPort 3) port (dummyAdversary 3 _ _) {2} Z) :
    Demo3Ok port π D err := by
  let iface := WordInterface.exec (sfeFamilyPartyPort 3) port
  let q₀ : (Fin 3 × SFEInput (List Bool)) ⊕
    RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ RQ) := .inr (.inr (.inl ()))
  have hq0 := IsOraclePPTOn.iff_encoded.mpr (iface.isOraclePPTOn_lowerWith_query
    (query := fun _ : EnvParam => q₀) (limit := EnvParam.replyBound)
    (.const _) (.const _) (by fun_prop))
  have hp : (pushProbeEnv (n := 3) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (.inr (.inl ()))).IsPPT (sfeFamilyPartyPort 3) port :=
    (hq0.map (ComputableInPolyTime.const (encOut := encBool) true)).congr fun _ _ o s => by
      apply congrArg (fun p => ProbOracleComp.runWith o p s)
      simp only [pushProbeEnv, queryAdv, map_eq_bind_pure_comp, Function.comp_def,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, q₀, iface]
  have hc : HasPolyRequestCost (sfeFamilyPartyPort 3) port (pushProbeEnv (.inr (.inl ()))) :=
    ⟨fun _ => (iface.request q₀).length + 1, .const _, fun _ _ =>
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q₀))).mono
        (by simp [WordInterface.requestCost])⟩
  obtain ⟨_, hexec⟩ := hprof
  obtain ⟨_, htests⟩ := hexec _ helig
  obtain ⟨hT, hr⟩ := htests {2} _ (hmk hp hc)
  refine ⟨by
      simpa only [pow_zero, one_mul] using ((hn 0).eventually (gt_mem_nhds zero_lt_one)).exists,
    hT, hr (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _))
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide) fun _ _ => ?_⟩
  rw [hB]
  decide

end Demo3

/-- Non-vacuity of `OfBC` headline at `n = 3`, width `id`, `{2}`, `pushProbeEnv` (`5`, `15`). -/
private example : ∃ C, Demo3Ok (maliciousGMWCircuitFamilyOfBCRealNetPort 3)
    (maliciousGMWCircuitFamilyProtocolOfBC 3 id id C)
    (maliciousGMWCircuitFamilySimOfBC 3 id id C)
    (authGMWWordErr 3 (gmwCircuitFamilyCap 3 id id C)) := by
  obtain ⟨C, _, _, _, hn, _, hall⟩ :=
    exists_maliciousGMWOfBC_typedPush_fsfePolyTime_of_syncBarrier
      (wIn := id) (wOut := id) (F := Prod.snd) 3 .id' .id' (.snd _ _)
  exact ⟨C, demo3_of_profiles _ _ _ (by decide) hn (hall _)
    (maliciousGMWCircuitFamilyOfBCSource_eligible_dummy 3) And.intro⟩

/-- Non-vacuity of `OfHCom2` headline at `n = 3`, width `id`, `{2}`, `pushProbeEnv`. -/
private example : ∃ C, Demo3Ok (maliciousGMWCircuitFamilyOfHCom2RealNetPort 3)
    (maliciousGMWCircuitFamilyProtocolOfHCom2 3 id id C)
    (maliciousGMWCircuitFamilySimOfHCom2 3 id id C)
    (maliciousGMWCircuitFamilyOfHCom2Err 3 id id C) := by
  obtain ⟨C, _, _, _, hn, _, hall⟩ :=
    exists_maliciousGMWOfHCom2_typedPush_fsfePolyTime_of_syncBarrier
      (wIn := id) (wOut := id) (F := Prod.snd) 3 .id' .id' (.snd _ _)
  exact ⟨C, demo3_of_profiles _ _ _ (by decide) hn (hall _)
    (maliciousGMWCircuitFamilyOfHCom2Source_eligible_dummy 3) And.intro⟩

/-- Non-vacuity of `OfHCom2OT` headline at `n = 3`, width `id`, non-downward-closed `{2}`. -/
private example : ∃ C, Demo3Ok (maliciousGMWCircuitFamilyOfHCom2OTRealNetPort 3)
    (maliciousGMWCircuitFamilyProtocolOfHCom2OT 3 id id C)
    (maliciousGMWCircuitFamilySimOfHCom2OT 3 id id C)
    (fun κ => maliciousGMWCircuitFamilyOfHCom2OTErr 3 id id C κ 1) := by
  obtain ⟨C, _, _, _, hn, _, hall⟩ :=
    exists_maliciousGMWOfHCom2OT_typedPush_fsfePolyTime_of_syncBarrier
      (wIn := id) (wOut := id) (F := Prod.snd) 3 .id' .id' (.snd _ _)
  refine ⟨C, demo3_of_profiles _ _ _ (by decide) (hn _ (.const 1)) (hall _)
    (maliciousGMWCircuitFamilyOfHCom2OTSource_eligible_dummy 3) fun hp hc =>
      ⟨hp, .inr ⟨Polynomial.C 1, fun _ _ => ?_⟩, hc⟩⟩
  rw [absorbAdversary_dummy, Polynomial.eval_C]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- Two-party budgets, `repeatPushProbeEnv` (`bZ = 2`), and reversed equal-fuel separations. -/
private example (z : List Bool) :
    let w : ℕ → ℕ := fun _ => 1
    let C2 : ℕ → Circuit Boolean.signature (2 * 1) (2 * 1) := fun _ => .wiring Boolean.signature id
    let π := maliciousGMWCircuitFamilyProtocolOfBC 2 w w C2
    let F2 := (fsfePolyTime 2 w w Prod.snd).toProtocol
    let S := maliciousGMWCircuitFamilySimOfBC 2 w w C2
    let D := dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 2))
    let qA := maliciousGMWOfBCOuterQ (n := 2) (.step .abort)
    let adv Cset f := Game.advantage
      (typedPushGame (ucTypedPushSystem π D Cset (pushProbeEnv qA) 0) z f)
      (typedPushGame (ucTypedPushSystem F2 S Cset (pushProbeEnv qA) 0) z f)
    (maliciousGMWOfBCSimExtBound (∅ : Finset (Fin 2)),
      maliciousGMWOfBCSimExtBound ({1} : Finset (Fin 2)),
      maliciousGMWOfBCSimCallBound (Finset.univ : Finset (Fin 2))) = (2, 6, 1) ∧
      adv Finset.univ 4 = 1 ∧ adv {1} 6 = 1 ∧ adv {1} 7 = 0 ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame π D fun _ _ => 8)
        (ucTypedPushGame F2 S fun _ _ => 8) (fun _ (_ : Unit) _ => True)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro w C2 π F2 S D qA adv
  obtain ⟨_, _, hu⟩ := eval_run_ucTypedPush_polyTimeSFEMultiParty_univ_probe_threshold w w Prod.snd
    C2 (authGMWWordProtocolOfBC 2) (authGMWSimWordOfBC 2) qA 0 z
  obtain ⟨_, _, ha⟩ := eval_run_ucTypedPush_maliciousGMWOfBC_abort_threshold w w Prod.snd C2
    (Cset := {1}) (by decide) (by decide) 0 z
  dsimp only [adv, π, S, F2, D]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [maliciousGMWCircuitFamilyProtocolOfBC, maliciousGMWCircuitFamilySimOfBC,
      hu 4 4 (by decide), ite_eq_left (by decide)]
  · rw [ha 6 6 (by decide), ite_eq_left (by decide)]
  · rw [ha 7 7 (by decide), ite_eq_right (by decide)]
  · rw [maliciousGMWCircuitFamilyProtocolOfBC, maliciousGMWCircuitFamilySimOfBC]
    exact not_ucTypedPush_polyTimeSFEMultiParty_indist_of_fuel_lt w w Prod.snd C2
      (authGMWWordProtocolOfBC 2) (authGMWSimWordOfBC 2) (κ := 0) (bZ := 2) (r := ()) (Cset := ∅)
      (z := z) trivial (by decide) (by norm_num)

/-- Boundary witness at `n = 0` (`(5, 3)`) and `n = 1` (bounds `3` vs. `2`, honest run at `69`). -/
private example (b : Bool) (κ : ℕ) (z : List Bool) :
    let w0 : ℕ → ℕ := fun _ => 0
    let C0 : ℕ → Circuit Boolean.signature (0 * 0) (0 * 0) := fun _ => .wiring Boolean.signature id
    let C1 : ℕ → Circuit Boolean.signature (1 * 1) (1 * 1) := fun _ => .wiring Boolean.signature id
    let D0 := dummyAdversary 0 (RoutedNetQ 0 (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 0))
    let Z0 := pushProbeEnv (n := 0) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (AdvR := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 0)) (.inr (.inl ()))
    (TypedPush.exec (ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC 0 w0 w0 C0)
        D0 ∅ Z0 κ) z 5).eval =
      (TypedPush.exec (ucTypedPushSystem (fsfePolyTime 0 w0 w0 Prod.snd).toProtocol
        (compSim (maliciousGMWCircuitFamilySimOfBC 0 w0 w0 C0) D0) ∅ Z0 κ) z 3).eval ∧
    ¬ (maliciousGMWCircuitFamilySimOfBC 1 (fun _ => 1) (fun _ => 1) C1 κ ∅).IsExtQueryBounded 2 ∧
    ¬ (maliciousGMWCircuitFamilySimOfHCom2 1 (fun _ => 1) (fun _ => 1) C1 κ ∅).IsExtQueryBounded
        1 ∧
    69 < ucPullBridgeFuel 18 1 ∧ 101 < ucPullBridgeFuel 18 2 ∧ 133 < ucPullBridgeFuel 18 3 ∧
    (TypedPush.run (ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC 1 (fun _ => 1)
      (fun _ => 1) C1) (dummyAdversary 1 _ _) ∅
      (polyTimeSFEMultiPartyHonestEnv (fun q => maliciousGMWOfBCOuterQ (.step q)) b) κ) z 69).eval =
      PMF.pure (some true) := by
  intro w0 C0 C1 D0 Z0
  obtain ⟨_, _, _, heq⟩ := ucTypedPush_maliciousGMWOfBC_fsfePolyTime_concrete_of_syncBarrier 0 w0 w0
    Prod.snd C0 ∅ Z0 κ z (bZ := 1) (tA := 1) (fuel₁ := 5) (fuel₂ := 3) (fun _ j => Fin.elim0 j)
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    D0 (Machine.isExtQueryBounded_id _) (by decide) (by decide)
  obtain ⟨_, hhi, _⟩ := eval_run_ucTypedPush_maliciousGMWOfBC_honest_threshold b κ z
  exact ⟨heq (.inl rfl), not_isExtQueryBounded_maliciousGMWOfBCSim_one_two _ _ C1 κ,
    not_isExtQueryBounded_maliciousGMWOfHCom2Sim_one_one κ,
    by decide, by decide, by decide, hhi 69 le_rfl⟩

end Cslib.Crypto.Protocols.UC
