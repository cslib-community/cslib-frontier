/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.DistributedWriteOnceExecCut.Separations
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.DistributedWriteOnce.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Tactic.SuppCases

/-!
# `.erasing` vs. `.nonErasing` Separation in `UC.TypedPush` (Unbounded Simulators, Arbitrary Fuel)

Original library results (no cited theorem) lifting the sharp `.erasing` vs. `.nonErasing`
per-party write-once separation of `UC.DistWriteOnceSepInternal` and
`DistributedWriteOnceExecCut.Separations` into `adaptiveTypedPushSystem`
(`UC.TypedPush.Adaptive.PullBridge`):

* **Positive `.erasing` side:** `sepReal` and `sepIdeal` composed with the trivial 2-party `Unit`
  subroutine `UC.DistWriteOnceSepInternal.unitSub` achieve exact `0` advantage in
  `adaptiveTypedPushSystem` for every `CorruptionMode`, adversary `A`, environment `Z`, and
  sufficient fuels `ucPullBridgeFuel bZ tA ≤ fuel₁, fuel₂` (and achieve `execCut` emulation in
  `DistributedWriteOnceExecCut.Separations`). `sepRealWO` and `sepIdealWO` are their `.nonErasing`
  compositions with `unitSub`.
* **Negative `.nonErasing` side (unconditional against all unbounded simulators and all ideal
  fuels):** The 3-query strict-PPT, request-cost-bounded `sepEnv` has exact real fuel threshold
  `8 < 9` on `sepRealWO` with `adaptiveDummyAdversary (fun _ => ∅)` (`PMF.pure none` for
  `fuel₁ ≤ 8`, `PMF.pure (some true)` for `9 ≤ fuel₁`), while EVERY unbounded simulator `S` at
  EVERY ideal fuel `fuel₂ : ℕ` (with zero query-budget, PPT, or fuel-completion assumptions on `S`
  or `fuel₂`) achieves acceptance probability at most `1 / 2`. Thus `Game.advantage ≥ 1 / 2` holds
  unconditionally at every `9 ≤ fuel₁`, refuting `Game.IndistinguishableWithin ... WithinAuxLen ε`
  for `ε κ 0 < 1 / 2` and `Computational.Close` against all unbounded simulators and arbitrary
  ideal fuel schedules.

## Model and scope

Wrapper-only pull-bridge embedding (`adaptiveTypedPushSystem`) in this library's fixed-`n`-party,
single-session, snapshot adaptive-corruption, single-token push runtime (not arbitrary native
`PushComponent` adversaries/environments and not Canetti's ITM UC model ([Canetti2020])).

## Main results

* `eval_run_adaptiveTypedPushSystem_sepRealWO_threshold`: exact fuel threshold `8 < 9` for
  `sepRealWO` with `adaptiveDummyAdversary` and `sepEnv`.
* `succProbability_exec_adaptiveTypedPushSystem_sepIdealWO_le_half`: unconditional `≤ 1 / 2`
  acceptance bound on `sepIdealWO` against all unbounded simulators `S` and all ideal fuels
  `fuel₂ : ℕ`.
* `adaptiveTypedPush_distWriteOnce_erasing_vs_nonErasing_separation`: sharp `.erasing` (`0`
  advantage) vs. `.nonErasing` (`≥ 1 / 2` advantage against all unbounded simulators and all ideal
  fuels, refuting `Game.IndistinguishableWithin ... WithinAuxLen ε` for `ε κ 0 < 1 / 2` and `Close`)
  separation in `adaptiveTypedPushSystem`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Art. 28, 2020,
  Sections 2.3, 3.1.2, and 7.1.1: background model context only (no equivalence claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM UC.Computational
open UC.DistWriteOnceSepInternal
open scoped NNReal

section ErasingVsNonErasing

private abbrev SepAdv := UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR

private abbrev SepTS :=
  SchedulerState (adaptiveEnvSig 2 Unit Bool SepNetQ SepNetR)
    (adaptiveNodeSig 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR)

private abbrev sepWiring := adaptiveWiring 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR

private abbrev sepDummy : SepAdv := UC.adaptiveDummyAdversary (fun _ => ∅) SepQ SepR

private noncomputable abbrev sepRealSys (κ : ℕ) :=
  adaptiveTypedPushSystem .adaptive sepRealWO sepDummy sepEnv κ

private noncomputable abbrev sepIdealSys (κ : ℕ) (S : SepAdv) :=
  adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ

private abbrev sepStage3Score (o : Option Bool) (r₁ : SepNetR) : Bool :=
  match o, r₁ with
  | some c, .corrupt (some rep) =>
      UC.firstLoggedCoin rep.current.outer.current.tape == some (if c then 0 else 1)
  | _, _ => false

private abbrev sepCont₃ (r₁ : SepNetR) :
    Option Bool → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool SepNetQ SepNetR) Bool :=
  fun out₀ => pure (sepStage3Score out₀ r₁)

private abbrev sepCont₂ :
    SepNetR → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool SepNetQ SepNetR) Bool :=
  fun r₁ => ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool SepNetQ SepNetR)
    (.inl (.party 0 ())) >>= sepCont₃ r₁

private abbrev sepCont₁ :
    Option Bool → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool SepNetQ SepNetR) Bool :=
  fun _ => ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool SepNetQ SepNetR)
    (.inr (.corrupt 1)) >>= sepCont₂

private theorem sepEnv_advance_start (κ : ℕ) (z : List Bool) :
    (adaptiveEnvComp sepEnv κ).handle (.start z) none =
      pure (.emit .partyQuery (.party 1 ()), some ⟨.inl (.party 1 ()), sepCont₁⟩) := rfl

private theorem sepEnv_advance_stage1 (κ : ℕ) (o : Option Bool) :
    (adaptiveEnvComp sepEnv κ).handle (.deliver ⟨.partyReply, .party o⟩)
        (some ⟨.inl (.party 1 ()), sepCont₁⟩) =
      pure (.emit .advQuery (.corrupt 1), some ⟨.inr (.corrupt 1), sepCont₂⟩) := rfl

private theorem sepEnv_advance_stage2 (κ : ℕ) (r₁ : SepNetR) :
    (adaptiveEnvComp sepEnv κ).handle (.deliver ⟨.advReply, r₁⟩)
        (some ⟨.inr (.corrupt 1), sepCont₂⟩) =
      pure (.emit .partyQuery (.party 0 ()), some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩) := rfl

private theorem sepEnv_advance_stage3 (κ : ℕ) (r₁ : SepNetR) (out₀ : Option Bool) :
    (adaptiveEnvComp sepEnv κ).handle (.deliver ⟨.partyReply, .party out₀⟩)
        (some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩) =
      pure (.decide (sepStage3Score out₀ r₁), none) := rfl

private theorem systemState_eq_casesOn {envSig : PortSig}
    {nodeSig : PushRole → PortSig} {S : TypedSystem envSig nodeSig}
    {st : SystemState S} {env : S.env.State}
    {a : (S.comp .adv).State} {p : (S.comp .proto).State}
    (he : st.env = env) (ha : st.node .adv = a) (hp : st.node .proto = p) :
    st = SystemState.mk env fun i => PushRole.casesOn i a p := by
  cases st
  cases he
  congr 1
  funext i
  cases i <;> assumption

private theorem sepRealWO_stage2_tail (κ : ℕ) (z : List Bool) (f : ℕ)
    (o₁ : Option Bool) (s₁ : (UC.adaptiveRouter .adaptive sepRealWO κ ∅).State) :
    let ts₁ := ((SchedulerState.initial z).stepEnv sepWiring
      (.emit .partyQuery (.party 1 ()))).stepNode sepWiring .proto (.emit .partyReply (.party o₁))
    runFrom (sepRealSys κ) (f + 6) ts₁
        ⟨some ⟨.inl (.party 1 ()), sepCont₁⟩, fun i => PushRole.casesOn i (.idle ()) s₁⟩ =
      UC.Machine.closeProgram
        (((UC.adaptiveRouter .adaptive sepRealWO κ ∅).handle (.inr (.corrupt 1))).run s₁) >>=
      fun ⟨r₁, s₂⟩ =>
      UC.Machine.closeProgram
        (((UC.adaptiveRouter .adaptive sepRealWO κ ∅).handle (.inl (.party 0 ()))).run s₂) >>=
      fun ⟨o₀, s₃⟩ =>
        let ts₂ := (((ts₁.stepEnv sepWiring (.emit .advQuery (.corrupt 1))).stepNode
          sepWiring .adv (.emit .netQuery (.corrupt 1))).stepNode
          sepWiring .proto (.emit .netReply r₁)).stepNode sepWiring .adv (.emit .advReply r₁)
        let ts₃ := (ts₂.stepEnv sepWiring (.emit .partyQuery (.party 0 ()))).stepNode
          sepWiring .proto (.emit .partyReply (.party o₀))
        runFrom (sepRealSys κ) f ts₃
          ⟨some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩, fun i => PushRole.casesOn i (.idle ()) s₃⟩ := by
  intro ts₁
  let st₁ : SystemState (sepRealSys κ) :=
    ⟨some ⟨.inl (.party 1 ()), sepCont₁⟩, fun i => PushRole.casesOn i (.idle ()) s₁⟩
  rw [runFrom_succ_env_of_pure (sepRealSys κ) (f + 5) (ts := ts₁) (st := st₁) rfl rfl
      (sepEnv_advance_stage1 κ o₁),
    runFrom_succ_node_of_pure (sepRealSys κ) (f + 4) (i := .adv) rfl rfl
      (Finset.notMem_empty _) rfl,
    runFrom_succ_node (sepRealSys κ) (f + 3) (i := .proto) rfl rfl (Finset.notMem_empty _)]
  refine (bind_assoc _ _ _).trans (bind_congr fun ⟨r₁, s₂⟩ => (pure_bind _ _).trans ?_)
  rw [runFrom_succ_node_of_pure (sepRealSys κ) (f + 2) (i := .adv) rfl rfl
      (Finset.notMem_empty _) rfl]
  refine (congrArg (runFrom (sepRealSys κ) (f + 2) _)
    (systemState_eq_casesOn (S := sepRealSys κ) (env := some ⟨.inr (.corrupt 1), sepCont₂⟩)
      (a := AdaptiveAdvState.idle ()) (p := s₂) rfl rfl rfl)).trans ?_
  let st₂ : SystemState (sepRealSys κ) :=
    ⟨some ⟨.inr (.corrupt 1), sepCont₂⟩, fun i => PushRole.casesOn i (.idle ()) s₂⟩
  rw [runFrom_succ_env_of_pure (sepRealSys κ) (f + 1) (st := st₂) rfl rfl
      (sepEnv_advance_stage2 κ r₁),
    runFrom_succ_node (sepRealSys κ) f (i := .proto) rfl rfl (Finset.notMem_empty _)]
  refine (bind_assoc _ _ _).trans (bind_congr fun ⟨o₀, s₃⟩ => (pure_bind _ _).trans ?_)
  exact congrArg (runFrom (sepRealSys κ) f _)
    (systemState_eq_casesOn (S := sepRealSys κ) (env := some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩)
      (a := AdaptiveAdvState.idle ()) (p := s₃) rfl rfl rfl)

private theorem sepRealWO_prefix8 (κ : ℕ) (z : List Bool) (f : ℕ)
    (rs₀ : (UC.adaptiveRouter .adaptive sepRealWO κ ∅).State) :
    let p : ProbComp (SepTS × SystemState (sepRealSys κ)) :=
      UC.Machine.closeProgram
        (((UC.adaptiveRouter .adaptive sepRealWO κ ∅).handle (.inl (.party 1 ()))).run rs₀) >>=
      fun ⟨o₁, s₁⟩ =>
      UC.Machine.closeProgram
        (((UC.adaptiveRouter .adaptive sepRealWO κ ∅).handle (.inr (.corrupt 1))).run s₁) >>=
      fun ⟨r₁, s₂⟩ =>
      UC.Machine.closeProgram
        (((UC.adaptiveRouter .adaptive sepRealWO κ ∅).handle (.inl (.party 0 ()))).run s₂) >>=
      fun ⟨o₀, s₃⟩ =>
        let ts₁ := ((SchedulerState.initial z).stepEnv sepWiring
          (.emit .partyQuery (.party 1 ()))).stepNode sepWiring .proto
            (.emit .partyReply (.party o₁))
        let ts₂ := (((ts₁.stepEnv sepWiring (.emit .advQuery (.corrupt 1))).stepNode
          sepWiring .adv (.emit .netQuery (.corrupt 1))).stepNode
          sepWiring .proto (.emit .netReply r₁)).stepNode sepWiring .adv (.emit .advReply r₁)
        let ts₃ := (ts₂.stepEnv sepWiring (.emit .partyQuery (.party 0 ()))).stepNode
          sepWiring .proto (.emit .partyReply (.party o₀))
        pure (ts₃,
          ⟨some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩, fun i => PushRole.casesOn i (.idle ()) s₃⟩)
    (∀ x ∈ p.eval.support, x.1.output = none ∧
      ∃ out₀ r₁, x.1.token = .env (.deliver ⟨.partyReply, .party out₀⟩) ∧
        x.2.env = some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩) ∧
    runFrom (sepRealSys κ) (f + 8) (SchedulerState.initial z)
        ⟨none, fun i => PushRole.casesOn i (.idle ()) rs₀⟩ =
      p >>= fun x => runFrom (sepRealSys κ) f x.1 x.2 := by
  intro p
  refine ⟨fun x hx => ?_, ?_⟩
  · supp_cases hx [p] with ⟨⟨o₁, s₁⟩, _, ⟨r₁, s₂⟩, _, ⟨o₀, s₃⟩, _, rfl⟩
    exact ⟨rfl, o₀, r₁, rfl, rfl⟩
  · rw [runFrom_succ_env_of_pure (sepRealSys κ) (f + 7) (ts := SchedulerState.initial z) rfl rfl
        (sepEnv_advance_start κ z),
      runFrom_succ_node (sepRealSys κ) (f + 6) (i := .proto) rfl rfl (Finset.notMem_empty _)]
    dsimp only [p]
    refine (bind_assoc _ _ _).trans
      ((bind_congr fun ⟨o₁, s₁⟩ => (pure_bind _ _).trans ?_).trans (bind_assoc _ _ _).symm)
    refine (congrArg (runFrom (sepRealSys κ) (f + 6) _)
      (systemState_eq_casesOn (S := sepRealSys κ) (env := some ⟨.inl (.party 1 ()), sepCont₁⟩)
        (a := AdaptiveAdvState.idle ()) (p := s₁) rfl rfl rfl)).trans ?_
    refine (sepRealWO_stage2_tail κ z f o₁ s₁).trans ?_
    refine (bind_congr fun ⟨r₁, s₂⟩ =>
      (bind_congr fun ⟨o₀, s₃⟩ => (pure_bind _ _).symm).trans (bind_assoc _ _ _).symm).trans
        (bind_assoc _ _ _).symm

private theorem pmf_eq_pure_of_mem_support_eq {α : Type} {p : PMF α} {a : α}
    (h : ∀ x ∈ p.support, x = a) : p = PMF.pure a := by
  have hs : p.support = {a} :=
    Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨PMF.support_nonempty p, h⟩
  ext x
  by_cases hx : x = a
  · subst hx
    simp [(PMF.apply_eq_one_iff p x).mpr hs]
  · simp [(PMF.apply_eq_zero_iff p x).mpr (hs ▸ hx), hx]

attribute [local irreducible] UC.composeAdaptive UC.adaptiveExec UC.adaptiveRouter in
/-- Exact scheduler-fuel threshold `8 < 9` for `sepRealWO` with `adaptiveDummyAdversary` (`∅`)
and the 3-query `sepEnv`: times out with probability `1` at every `fuel ≤ 8`, and outputs
`some true` with probability `1` at every `9 ≤ fuel` (sharper than `ucPullBridgeFuel 3 1 = 13`). -/
theorem eval_run_adaptiveTypedPushSystem_sepRealWO_threshold (κ : ℕ) (z : List Bool) :
    let D : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR :=
      UC.adaptiveDummyAdversary (fun _ => ∅) SepQ SepR
    let sysR := adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ
    (∀ fuel ≤ 8, (run sysR z fuel).eval = PMF.pure none) ∧
    (∀ fuel, 9 ≤ fuel → (run sysR z fuel).eval = PMF.pure (some true)) := by
  intro D sysR
  have h13 : (run sysR z 13).eval = PMF.pure (some true) := by
    have hZ : ProbOracleComp.IsQueryBounded (sepEnv κ z) 3 :=
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    have hbridge := eval_run_adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ z hZ
      (UC.Machine.isExtQueryBounded_id _) (fuel := 13) (by decide)
    have htrue : (UC.adaptiveExec .adaptive sepRealWO D sepEnv κ z).eval = PMF.pure true := by
      have h1 : (UC.adaptiveExec .adaptive sepRealWO D sepEnv κ z).eval true = 1 := by
        simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
          ENNReal.coe_one] using congrArg (fun x : ℝ≥0 => (x : ENNReal)) (sep_real_succ_eq_one κ z)
      exact pmf_eq_pure_of_mem_support_eq fun _ hx =>
        Set.mem_singleton_iff.mp ((PMF.apply_eq_one_iff _ true).mp h1 ▸ hx)
    exact hbridge.trans ((congrArg (PMF.map some) htrue).trans (PMF.pure_map _ _))
  have h8 : (run sysR z 8).eval = PMF.pure none := by
    refine pmf_eq_pure_of_mem_support_eq fun o ho => ?_
    rw [eval_run, eval_init_adaptiveTypedPushSystem] at ho
    supp_cases ho with ⟨_, ⟨⟨⟩, _, rs₀, _, rfl⟩, a, ha, rfl⟩
    obtain ⟨_, hr⟩ := sepRealWO_prefix8 κ z 0 rs₀
    rw [show (8 : ℕ) = 0 + 8 from rfl, hr] at ha
    supp_cases ha with ⟨x, ⟨_, _, _, _, _, _, rfl⟩, ha⟩
    rw [runFrom_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
    subst ha
    rfl
  have hzero : ∀ {α : Type} (q : PMF α) (g : α → PMF (Option Bool)),
      (∀ x ∈ q.support, g x none = 0) → (q.bind g) none = 0 := fun q g hg => by
    rw [PMF.bind_apply]
    exact tsum_eq_zero_iff.mpr fun x => by
      by_cases hx : q x = 0
      · simp [hx]
      · simp [hg x ((PMF.mem_support_iff _ _).mpr hx)]
  have h9none : (run sysR z 9).eval none = 0 := by
    rw [eval_run]
    refine hzero _ _ fun st₀ hm => ?_
    rw [eval_init_adaptiveTypedPushSystem] at hm
    supp_cases hm with ⟨⟨⟩, _, rs₀, _, rfl⟩
    obtain ⟨hp, hr⟩ := sepRealWO_prefix8 κ z 1 rs₀
    rw [show (9 : ℕ) = 1 + 8 from rfl, hr, ProbComp.eval_bind, PMF.map_bind]
    refine hzero _ _ fun x hx => ?_
    obtain ⟨ho, out₀, r₁, ht, he⟩ := hp x hx
    rw [runFrom_succ_env_of_pure sysR 0 ho ht (he ▸ sepEnv_advance_stage3 κ r₁ out₀),
      runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    simp
  have h9 : (run sysR z 9).eval = PMF.pure (some true) :=
    (eval_run_eq_of_none_eq_zero sysR z h9none (by decide : 9 ≤ 13)).symm.trans h13
  exact ⟨fun fuel hf => PMF.ext_of_apply_some fun c => le_antisymm
      ((eval_run_some_mono sysR z hf c).trans (by simp [h8])) (by simp),
    fun fuel hf => (eval_run_eq_of_none_eq_zero sysR z (by simp [h9]) hf).trans h9⟩

private theorem pmf_map_bind_apply {α β γ : Type} (p : PMF α) (f : α → β) (g : β → PMF γ)
    (c : γ) : ((p.map f).bind g) c = ∑' a, p a * g (f a) c := by
  rw [PMF.bind_map, PMF.bind_apply]
  rfl

private theorem runFrom_sepIdealWO_stage3_cont (κ : ℕ) (S : SepAdv) (f' : ℕ) (r₁ : SepNetR)
    (ts : SepTS) (st : SystemState (sepIdealSys κ S))
    (ho : ts.output = none) (he : st.env = some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩)
    (o : Option Bool) (sP' : ((sepIdealSys κ S).comp .proto).State) :
    ((fun x => x.1.output) <$>
      runFrom (sepIdealSys κ S) f' (ts.stepNode sepWiring .proto (.emit .partyReply (.party o)))
        (st.updateNode .proto sP')).eval (some true) =
    if f' = 0 then 0 else if sepStage3Score o r₁ = true then 1 else 0 := by
  cases f' with
  | zero => simp [runFrom_zero, SchedulerState.stepNode, ho]
  | succ f'' =>
    rw [runFrom_succ_env_of_pure (sepIdealSys κ S) f''
        (by simpa [SchedulerState.stepNode] using ho) rfl (he ▸ sepEnv_advance_stage3 κ r₁ o),
      runFrom_of_output_isSome (sepIdealSys κ S) f'' (by simp), map_pure, ProbComp.eval_pure]
    simp only [PMF.pure_apply, SchedulerState.stepEnv, Option.some.injEq, Nat.succ_ne_zero,
      ↓reduceIte, eq_comm (a := true)]

private theorem handle_sepIdealWO_party0_true (κ : ℕ) (S : SepAdv)
    (rs : ((sepIdealSys κ S).comp .proto).State)
    (h0 : (0 : Fin 2) ∉ rs.corrupted) (hnet : rs.inner.outer.inner.inner.net = true) :
    ∃ g : Fin 2 → ((sepIdealSys κ S).comp .proto).State,
      (((sepIdealSys κ S).comp .proto).handle ⟨.partyQuery, .party 0 ()⟩ rs).eval =
        (ProbComp.unifFin 1).eval.map fun k =>
          (.emit .partyReply (.party (some (decide (k.val = 0)))), g k) :=
  ⟨_, by
    uc_norm [sepIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
      adaptiveClosedProtoComp, UC.adaptiveRouter, sepIdealWO, UC.composeAdaptive,
      UC.AdaptiveHybridProtocol.withWriteOnce,
      UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid, sepIdeal, AdaptivePartyR.ofSpec,
      UC.DistributedHybridProtocol.toMachine, UC.DistributedHybridProtocol.withInitRecord,
      StateT.run, h0, hnet, ite_false, Fin.val_zero, UC.liftOwnParty_bind, UC.liftOwnParty_sample,
      UC.liftOwnParty_pure, UC.recordOracleCoins, UC.recordOracleCoinsFrom_bind,
      UC.recordOracleCoinsFrom_sample_unifFin, UC.recordOracleCoinsFrom_pure,
      UC.AdaptiveProtocol.recordSnapshot, UC.AdaptiveHybridProtocol.recordSnapshot]
    rfl⟩

private theorem handle_sepIdealWO_party0_false (κ : ℕ) (S : SepAdv)
    (rs : ((sepIdealSys κ S).comp .proto).State)
    (h0 : (0 : Fin 2) ∉ rs.corrupted) (hnet : rs.inner.outer.inner.inner.net = false) :
    ∃ sP', ((sepIdealSys κ S).comp .proto).handle
        ⟨.partyQuery, .party 0 ()⟩ rs = pure (.emit .partyReply (.party none), sP') :=
  ⟨_, by
    uc_norm [sepIdealSys, adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
      adaptiveClosedProtoComp, UC.adaptiveRouter, sepIdealWO, UC.composeAdaptive,
      UC.DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
      UC.AdaptiveHybridProtocol.withWriteOnce, UC.DistributedHybridProtocol.toMachine,
      UC.DistributedHybridProtocol.withInitRecord, sepIdeal, AdaptivePartyR.ofSpec,
      StateT.run, h0, hnet, ite_false, Fin.val_zero, UC.liftOwnParty_pure,
      UC.recordOracleCoins, UC.recordOracleCoinsFrom_pure,
      UC.AdaptiveProtocol.recordSnapshot, UC.AdaptiveHybridProtocol.recordSnapshot]
    rfl⟩

private theorem runFrom_sepIdealWO_stage3_le_half (κ : ℕ) (S : SepAdv) (f : ℕ) (r₁ : SepNetR)
    (ts : SepTS) (st : SystemState (sepIdealSys κ S))
    (ho : ts.output = none) (hh : .proto ∉ ts.halted)
    (ht : ts.token = .node .proto ⟨.partyQuery, .party 0 ()⟩)
    (he : st.env = some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩) :
    ((fun x => x.1.output) <$> runFrom (sepIdealSys κ S) f ts st).eval (some true) ≤
      (2 : ENNReal)⁻¹ := by
  cases f with
  | zero => simp [runFrom_zero, ho]
  | succ f' =>
    rw [runFrom_succ_node (sepIdealSys κ S) f' ho ht hh, map_bind, ProbComp.eval_bind]
    have hcont := runFrom_sepIdealWO_stage3_cont κ S f' r₁ ts st ho he
    have hnone {sP'} (hH : ((sepIdealSys κ S).comp .proto).handle ⟨.partyQuery, .party 0 ()⟩
        (st.node .proto) = pure (.emit .partyReply (.party none), sP')) :
        ((((sepIdealSys κ S).comp .proto).handle ⟨.partyQuery, .party 0 ()⟩
          (st.node .proto)).eval.bind fun a =>
          ((fun x => x.1.output) <$> runFrom (sepIdealSys κ S) f'
            (ts.stepNode sepWiring .proto a.1) (st.updateNode .proto a.2)).eval) (some true) ≤
          (2 : ENNReal)⁻¹ := by
      rw [hH, ProbComp.eval_pure, PMF.pure_bind, hcont none sP']
      cases f' <;> simp
    by_cases h0 : (0 : Fin 2) ∈ (st.node .proto).corrupted
    · exact hnone (sP' := st.node .proto) (by uc_norm [sepIdealSys, adaptiveTypedPushSystem,
        execSystem, adaptiveProtoComp, adaptiveClosedProtoComp, UC.adaptiveRouter,
        AdaptivePartyR.ofSpec, StateT.run, h0])
    · cases hnet : (st.node .proto).inner.outer.inner.inner.net with
      | false =>
        exact hnone (handle_sepIdealWO_party0_false κ S (st.node .proto) h0 hnet).choose_spec
      | true =>
        obtain ⟨g, hH⟩ := handle_sepIdealWO_party0_true κ S (st.node .proto) h0 hnet
        rw [hH, show (sepIdealSys κ S).wiring = sepWiring from rfl,
          pmf_map_bind_apply, tsum_fintype, Fin.sum_univ_two]
        simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply,
          Fintype.card_fin, hcont]
        cases f' with
        | zero => simp
        | succ _ =>
          rcases r₁ with _ | (_ | rep) | _
          · simp [sepStage3Score]
          · simp [sepStage3Score]
          · rcases h : UC.firstLoggedCoin rep.current.outer.current.tape with _ | (_ | (_ | _)) <;>
              (simp only [sepStage3Score, h, Nat.reduceAdd, Nat.cast_ofNat, Nat.add_eq_zero_iff,
                one_ne_zero, and_false, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
                decide_true, beq_iff_eq, mul_ite, mul_one, mul_zero, Nat.mod_succ, decide_false,
                Bool.false_eq_true, ENNReal.le_inv_iff_mul_le]
               norm_num)
          · simp [sepStage3Score]

private def SepGood (κ : ℕ) (S : SepAdv) (ts : SepTS)
    (st : SystemState (sepIdealSys κ S)) : Prop :=
  ts.output = none ∧ .proto ∉ ts.halted ∧
    ((st.env = none ∨ st.env = some ⟨.inl (.party 1 ()), sepCont₁⟩ ∨
        st.env = some ⟨.inr (.corrupt 1), sepCont₂⟩) ∨
      ∃ r₁, st.env = some ⟨.inl (.party 0 ()), sepCont₃ r₁⟩ ∧
        ts.token = .node .proto ⟨.partyQuery, .party 0 ()⟩)

private theorem sepGood_env_step (κ : ℕ) (S : SepAdv)
    (d : EnvDelivery (adaptiveEnvSig 2 Unit Bool SepNetQ SepNetR))
    (ts : SepTS) (st : SystemState (sepIdealSys κ S))
    (ho : ts.output = none) (hh : .proto ∉ ts.halted)
    (hpre : st.env = none ∨ st.env = some ⟨.inl (.party 1 ()), sepCont₁⟩ ∨
      st.env = some ⟨.inr (.corrupt 1), sepCont₂⟩) :
    ∃ (o : EnvOutcome (adaptiveEnvSig 2 Unit Bool SepNetQ SepNetR)) (e' : _),
      (sepIdealSys κ S).env.handle d st.env = pure (o, e') ∧
      (o = .decide false ∨ SepGood κ S (ts.stepEnv sepWiring o) { st with env := e' }) := by
  rcases d with _ | ⟨p, m⟩ | _
  · exact ⟨_, _, rfl, Or.inr ⟨ho, hh, Or.inl (Or.inr (Or.inl rfl))⟩⟩
  · rcases hpre with h | h | h <;> rw [h]
    · rcases p with _ | _ <;> try exact ⟨_, _, rfl, Or.inl rfl⟩
      cases m <;> exact ⟨_, _, rfl, Or.inl rfl⟩
    · rcases p with _ | _ <;> try exact ⟨_, _, rfl, Or.inl rfl⟩
      cases m with
      | party _ => exact ⟨_, _, rfl, Or.inr ⟨ho, hh, Or.inl (Or.inr (Or.inr rfl))⟩⟩
      | status _ => exact ⟨_, _, rfl, Or.inl rfl⟩
    · rcases p with _ | _
      · cases m <;> exact ⟨_, _, rfl, Or.inl rfl⟩
      · exact ⟨_, _, rfl, Or.inr ⟨ho, hh, Or.inr ⟨m, rfl, rfl⟩⟩⟩
  · rcases hpre with h | h | h <;> rw [h] <;> exact ⟨_, _, rfl, Or.inl rfl⟩

private theorem tsum_pmf_le_half {α : Type} (p : PMF α) (f : α → ENNReal)
    (hf : ∀ x ∈ p.support, f x ≤ (2 : ENNReal)⁻¹) : (∑' x, p x * f x) ≤ (2 : ENNReal)⁻¹ := by
  calc (∑' x, p x * f x)
    _ ≤ ∑' x, p x * (2 : ENNReal)⁻¹ := tsum_le_tsum fun x => by
          by_cases h : p x = 0
          · simp [h]
          · exact mul_le_mul_of_nonneg_left (hf x ((PMF.mem_support_iff _ _).mpr h)) zero_le
    _ = (2 : ENNReal)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem adaptiveProtoComp_ne_halt {n : ℕ} {I O NQ NR V : Type}
    (mode : UC.CorruptionMode) (P : UC.AdaptiveProtocol n I O NQ NR V) (κ : ℕ) (C : Finset (Fin n))
    (inp : PortInput (adaptiveProtoSig n I O NQ NR V))
    (s s' : (adaptiveProtoComp mode P κ C).State)
    (h : (.halt, s') ∈ ((adaptiveProtoComp mode P κ C).handle inp s).eval.support) : False := by
  rcases inp with ⟨p, q⟩
  cases p <;> supp_cases h [adaptiveProtoComp, adaptiveClosedProtoComp]

private theorem runFrom_sepIdealWO_good_le_half (κ : ℕ) (S : SepAdv) (f : ℕ) :
    ∀ (ts : SepTS) (st : SystemState (sepIdealSys κ S)),
      SepGood κ S ts st →
      ((fun x => x.1.output) <$> runFrom (sepIdealSys κ S) f ts st).eval (some true) ≤
        (2 : ENNReal)⁻¹ := by
  induction f with
  | zero =>
    intro ts st h
    simp [runFrom_zero, h.1]
  | succ f ih =>
    intro ts st ⟨ho, hh, hst⟩
    rcases hst with hpre | ⟨r₁, h3, ht3⟩
    · cases ht : ts.token with
      | env d =>
        obtain ⟨o, e', hhand, hnext⟩ := sepGood_env_step κ S d ts st ho hh hpre
        rw [runFrom_succ_env_of_pure (sepIdealSys κ S) f ho ht hhand]
        rcases hnext with rfl | hg
        · rw [runFrom_of_output_isSome (sepIdealSys κ S) f (by simp), map_pure, ProbComp.eval_pure]
          simp
        · exact ih _ _ hg
      | node r inp =>
        by_cases hrh : r ∈ ts.halted
        · rw [runFrom_succ]
          simp only [step, ho, ht, hrh, ↓reduceIte, pure_bind]
          exact ih _ _ ⟨rfl, hh, Or.inl hpre⟩
        · rw [runFrom_succ_node (sepIdealSys κ S) f ho ht hrh, map_bind, ProbComp.eval_bind,
            PMF.bind_apply]
          refine tsum_pmf_le_half _ _ fun ⟨o, s'⟩ hm => ?_
          have hnoHalt : .proto ∉ (ts.stepNode sepWiring r o).halted := by
            cases r <;> cases o
            case proto.halt =>
              exact absurd hm (adaptiveProtoComp_ne_halt .adaptive sepIdealWO κ _ inp _ _)
            all_goals simp [hh]
          exact ih _ _ ⟨by cases o <;> exact ho, hnoHalt, Or.inl hpre⟩
    · exact runFrom_sepIdealWO_stage3_le_half κ S (f + 1) r₁ ts st ho hh ht3 h3

/-- **Unconditional ideal bound against all unbounded simulators and all ideal fuels:** for every
`(κ, z)`, every (possibly unbounded / non-terminating / arbitrary-`initial`) simulator `S`, and
every `fuel₂ : ℕ` (with zero `hS` or `hfuel₂` constraints), `sepEnv` accepts `sepIdealWO` in
`adaptiveTypedPushSystem` with probability at most `1 / 2`. -/
theorem succProbability_exec_adaptiveTypedPushSystem_sepIdealWO_le_half (κ : ℕ) (z : List Bool)
    (S : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR) (fuel₂ : ℕ) :
    Game.succProbability
        (exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ) z fuel₂).eval ≤ 1 / 2 := by
  let sys := adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    show ((1 / 2 : ℝ≥0) : ENNReal) = (2 : ENNReal)⁻¹ by norm_num,
    show (exec sys z fuel₂).eval true = (run sys z fuel₂).eval (some true) from
      eval_typedPushGame_true sys z fuel₂, eval_run, PMF.bind_apply]
  refine tsum_pmf_le_half _ _ fun st₀ hst₀ => ?_
  rw [eval_init_adaptiveTypedPushSystem] at hst₀
  supp_cases hst₀ with ⟨_, _, _, _, rfl⟩
  rw [← ProbComp.eval_map]
  exact runFrom_sepIdealWO_good_le_half κ S fuel₂ (SchedulerState.initial z)
    (SystemState.mk none _) ⟨rfl, Finset.notMem_empty _, Or.inl (Or.inl rfl)⟩

attribute [local irreducible] UC.composeAdaptive UC.adaptiveExec UC.adaptiveRouter in
/-- **Sharp `.erasing` vs. `.nonErasing` separation in `adaptiveTypedPushSystem`:**
- In `.erasing` mode, `sepReal` and `sepIdeal` (composed with `unitSub`) have exact `0` advantage in
  `adaptiveTypedPushSystem` for every `CorruptionMode`, adversary `A`, environment `Z`, and
  sufficient fuels `ucPullBridgeFuel bZ tA ≤ fuel₁, fuel₂`.
- In `.nonErasing` `.adaptive` mode, `sepEnv` achieves exact acceptance `1` on `sepRealWO` at every
  `9 ≤ fuel₁` (with probability-`1` timeout at every `fuel₁ ≤ 8`), while EVERY unbounded simulator
  `S` at EVERY ideal fuel `fuel₂ : ℕ` achieves acceptance `≤ 1 / 2` — giving unconditional
  `Game.advantage ≥ 1 / 2` and refuting both `Game.IndistinguishableWithin ... WithinAuxLen ε` for
  `ε κ 0 < 1 / 2` and `Computational.Close` against all unbounded simulators and arbitrary ideal
  fuel schedules. -/
theorem adaptiveTypedPush_distWriteOnce_erasing_vs_nonErasing_separation :
    let sepRE := UC.composeAdaptive (sepReal.toWriteOnceAdaptiveHybrid .erasing)
      (unitSub.toWriteOnceAdaptive .erasing)
    let sepIE := UC.composeAdaptive (sepIdeal.toWriteOnceAdaptiveHybrid .erasing)
      (unitSub.toWriteOnceAdaptive .erasing)
    let D := UC.adaptiveDummyAdversary (In := Unit) (Out := Bool) (View := SepView)
      (fun _ => ∅) SepQ SepR
    (∀ (mode : UC.CorruptionMode) {AQ AR : Type}
      (A : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView AQ AR)
      (Z : UC.AdaptiveEnvironment 2 Unit Bool AQ AR) (κ : ℕ) (z : List Bool)
      {bZ tA fuel₁ fuel₂ : ℕ},
      ProbOracleComp.IsQueryBounded (Z κ z) bZ → (A.machine κ).IsExtQueryBounded tA →
      ucPullBridgeFuel bZ tA ≤ fuel₁ → ucPullBridgeFuel bZ tA ≤ fuel₂ →
      Game.advantage
        (exec (adaptiveTypedPushSystem mode sepRE A Z κ) z fuel₁).eval
        (exec (adaptiveTypedPushSystem mode sepIE A Z κ) z fuel₂).eval = 0) ∧
    (∀ κ z fuel₁, fuel₁ ≤ 8 →
      (run (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ) z fuel₁).eval =
        PMF.pure none) ∧
    (∀ κ z fuel₁, 9 ≤ fuel₁ →
      Game.succProbability
        (exec (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ) z fuel₁).eval = 1) ∧
    (∀ κ z (S : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR) fuel₂,
      Game.succProbability
        (exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ) z fuel₂).eval ≤ 1 / 2) ∧
    (∀ κ z (S : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR) fuel₁ fuel₂,
      9 ≤ fuel₁ →
      (1 / 2 : ℝ≥0) ≤ Game.advantage
        (exec (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ) z fuel₁).eval
        (exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ) z fuel₂).eval) ∧
    (∀ (S : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR)
      (fuel₁ fuel₂ : ℕ → List Bool → ℕ) (ε : ℕ → ℕ → ℝ≥0) (κ : ℕ),
      (∀ z, 9 ≤ fuel₁ κ z) → ε κ 0 < 1 / 2 →
      ¬ Game.IndistinguishableWithin
        (sampled (fun κ' z => exec (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ') z
          (fuel₁ κ' z)))
        (sampled (fun κ' z => exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ') z
          (fuel₂ κ' z))) WithinAuxLen ε) ∧
    (∀ (S : UC.AdaptiveAdversary 2 Unit Bool SepQ SepR SepView SepNetQ SepNetR)
      (fuel₁ fuel₂ : ℕ → List Bool → ℕ), (∀ κ z, 9 ≤ fuel₁ κ z) →
      ¬ Close
        (fun κ z => exec (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ) z (fuel₁ κ z))
        (fun κ z => exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ) z
          (fuel₂ κ z))) := by
  intro sepRE sepIE D
  have hreal1 (κ z fuel₁) (hf : 9 ≤ fuel₁) :
      Game.succProbability
        (exec (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ) z fuel₁).eval = 1 := by
    rw [eval_exec, (eval_run_adaptiveTypedPushSystem_sepRealWO_threshold κ z).2 fuel₁ hf,
      PMF.pure_map]
    simp [Game.succProbability]
  have hadv (κ z S fuel₁ fuel₂) (hf : 9 ≤ fuel₁) :
      (1 / 2 : ℝ≥0) ≤ Game.advantage
        (exec (adaptiveTypedPushSystem .adaptive sepRealWO D sepEnv κ) z fuel₁).eval
        (exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ) z fuel₂).eval := by
    have h2 : (Game.succProbability
        (exec (adaptiveTypedPushSystem .adaptive sepIdealWO S sepEnv κ) z fuel₂).eval : ℝ) ≤
        1 / 2 := by
      simpa using NNReal.coe_le_coe.mpr
        (succProbability_exec_adaptiveTypedPushSystem_sepIdealWO_le_half κ z S fuel₂)
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hreal1 κ z fuel₁ hf, NNReal.coe_one,
      abs_of_nonneg (by linarith)]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  have h0 (k : ℕ) : WithinAuxLen k 0 (fun _ => pure []) := fun _ _ => by
    simp_all [ProbComp.eval_pure]
  have hsamp (f : ℕ → List Bool → ProbComp Bool) (k : ℕ) :
      sampled f (fun _ => pure []) k = (f k []).eval := by
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind]
  refine ⟨fun mode _ _ A Z κ z _ _ _ _ hZ hA hf₁ hf₂ => ?_,
    fun κ z fuel₁ hf => (eval_run_adaptiveTypedPushSystem_sepRealWO_threshold κ z).1 fuel₁ hf,
    hreal1, succProbability_exec_adaptiveTypedPushSystem_sepIdealWO_le_half, hadv,
    fun S fuel₁ fuel₂ ε κ hf hε hInd => ?_, fun S fuel₁ fuel₂ hf hcl => ?_⟩
  · rw [eval_exec_adaptiveTypedPushSystem mode sepRE A Z κ z hZ hA hf₁,
      eval_exec_adaptiveTypedPushSystem mode sepIE A Z κ z hZ hA hf₂,
      eval_erasing_eq mode A Z κ z, Game.advantage_self]
  · have ha := hInd κ 0 (fun _ => pure []) (h0 κ)
    rw [hsamp, hsamp] at ha
    exact (hadv κ [] S (fuel₁ κ []) (fuel₂ κ []) (hf [])).not_gt (ha.trans_lt hε)
  · have hneg := hcl (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn
    obtain ⟨k, hk⟩ := ((hneg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
    simp only [pow_zero, one_mul, hsamp] at hk
    exact (hadv k [] S (fuel₁ k []) (fuel₂ k []) (hf k [])).not_gt hk

end ErasingVsNonErasing

end Cslib.Crypto.Protocols.UC.TypedPush
