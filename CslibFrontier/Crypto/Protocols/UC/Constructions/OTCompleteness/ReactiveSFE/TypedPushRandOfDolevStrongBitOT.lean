/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfDolevStrongBitOT.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfDolevStrongBitOT.Sharpness
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# `UC.TypedPush` Lift of `reactiveRandProtocolOfDolevStrongBitOT`

Transfers the broadcast-free randomized multi-round reactive `n`-party SFE protocol
`reactiveRandProtocolOfDolevStrongBitOT` and its realization of `fReactiveRandSFE` over two separate
local `DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool`
(`ReactiveSFE.RandomizedOfDolevStrongBitOT`) into the statically typed three-role pull-to-push
bridge `ucTypedPushSystem` (`ucTypedPushGame`), using the external-query budgets of
`TypedPushRandOfDolevStrongBitOT.Budgets`. Pre-state budget sharpness and initial-state
fuel-timeout separations live in `TypedPushRandOfDolevStrongBitOT.Sharpness`.

## Model and scope

Original intermediate step, neither unrestricted
`Computational.Realizes` nor `Computational.BoundedEmulation`. Theorems suffixed
`_of_syncBarrier_of_card_le` inherit the retained synchronous barriers and corruption-threshold
restriction of `RandomizedOfDolevStrongBitOT`:

* **Pull-bridge embedding only:** wraps pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`) in `ucTypedPushSystem`. Native `PushComponent` adversaries, native `EnvComponent`
  environments, adaptive corruptions, and ITM UC [Canetti2020] are outside scope.
* **Inherited stand-ins and local hybrids:** fixed constant `n` and `t`, single session, static
  corruption `Cset` (closeness requires `Cset.card ≤ t ∨ Cset = Finset.univ`; `t = n - 1` covers all
  subsets for `n ≥ 1`), exact per-round uniform tapes `BitString.uniformBits (wRand κ)`, and zero
  computational hardness assumptions. No `fMultiBCWord` or shared broadcast transcript remains; two
  separate local (non-global, simulator-emulated) `DolevStrong.fMultiSyncSigWord` instances (`t + 1`
  rounds, 1-bit payload cap) and local bidirectional pairwise `fot Bool` (no OT reversal) remain,
  with inline authenticated point-to-point channels, adversary-supplied challenge bit lists, and
  monolithic synchronous `AuthGMWNetQ.finalizeWire`, `Finset.Nonempty`-gated `AuthGMWNetQ.abort`,
  and slot-`1` `MultiHComNetQ.abort` barriers.
* **Fuel budgets (sampling-call bounds omitted):** for `bZ` environment external queries and `tA`
  adversary external queries per activation, real fuel is `ucPullBridgeFuel bZ tA` and ideal fuel is
  `ucPullBridgeFuel bZ (tA * reactiveRandSimOfDolevStrongBitOTExtBound Cset)`. Total sampling-call
  `Machine.IsBounded` bounds are omitted because `multiHComSimWord` is not `@[expose]` and exports
  no public `IsBounded` lemma.
* **Pointwise, hybrid-hop, and strict-PPT layers:** pointwise, `Game.IndistinguishableWithin`, and
  hybrid-hop theorems hold for all `n, t : ℕ` (including `n = 0`), arbitrary adversaries, and
  arbitrary circuit families, with private coins uncharged. Profile transfers (`[NeZero n]`, unary
  `cfg.maxRounds`, `cfg.wState`, `cfg.wIn`, `wRand`, uniform circuit code; strict-PPT constants may
  be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`) inherit
  `SteadyAdversaryAdmissible`, `HasPolyRequestCost` (over all reply sequences), uniform
  strict-PPT auxiliary-input samplers, and pull-model `Computational.ExecCap`. The steadiness-free,
  threshold-free `IsPPT encBool` output laws (needing `hF` on the ideal side) transfer via equality
  of output distributions, not a Turing machine executing the push scheduler.
* **Honest-run scope:** `reactiveRandOfDolevStrongBitOTHonestEnv` drives a sequential 45-query,
  2-round stateful 1-bit delay-latch run (`n = 1`, any `t`, `maxRounds = 2`, `wState = 1`,
  `wIn = 1`, `wRand = 0`, `wOut = 1`, `Cset = ∅`) with exact real threshold `172` vs. `173` and
  ideal completion from `337` on. Because `pairCount 1 = 0` and `wRand = 0`, it does not exercise
  multi-party Dolev-Strong relay, pairwise bit-OT traffic, random-tape XORing, or AND-gate
  sacrifice.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:
* `reactiveRandOfDolevStrongBitOTHonestEnv`: sequential 45-query, two-round single-party honest
  environment for the stateful 1-bit delay latch.

## Main results

In `Cslib.Crypto.Protocols.UC`:
* `eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_compose`,
  `eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_of_univ`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_concrete_of_syncBarrier_of_card_le`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_syncBarrier_of_card_le`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_baseErr_of_syncBarrier_of_card_le`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_hybrid_hop_of_syncBarrier_of_card_le`: dual-slot
  expansion, full-corruption exactness, concrete statistical, `Game.IndistinguishableWithin`, and
  coin-sharing hybrid-hop transfers.
* `ucTypedPush_reactiveRandOfDolevStrongBitOT_callSource_of_syncBarrier_of_card_le`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_source_of_syncBarrier_of_card_le`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_dummy_of_syncBarrier_of_card_le`,
  `ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_of_syncBarrier_of_card_le`,
  `isPPT_real_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost`,
  `isPPT_ideal_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost`,
  `isPPT_ideal_exec_ucTypedPush_reactiveRandSimOfDolevStrongBitOT_of_cost`,
  `exists_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_syncBarrier_of_card_le`: call-indexed,
  uncapped, `Profile.execCut`, strict-PPT output-law, and single-compilation existential transfers.
* `isQueryBounded_reactiveRandOfDolevStrongBitOTHonestEnv`,
  `eval_exec_reactiveRandOfDolevStrongBitOT_honest`,
  `eval_run_ucTypedPush_reactiveRandOfDolevStrongBitOT_honest_threshold`: call budget, pull-model
  two-round stateful completeness, and exact real-side fuel threshold.

All results are original to this library; no cited source states them.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2, 4, and 6.1–6.3.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707).
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.DolevStrong
  Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM
open OracleComp (IsCostBounded)
open OracleSpec (empty)
open Function (update)
open Machine (closeEval eval_run_eq_bind_closeEval)
open ProbComp (eval_pure)
open Equiv (prodAssoc)
open scoped NNReal

/-! ### Concrete statistical, expansion, and modular hybrid-hop transfers -/

private theorem isExtQueryBounded_compSim_reactiveRandOfDSBitOT {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {AdvQ AdvR : Type}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
    {κ tA : ℕ} {Cset : Finset (Fin n)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) κ Cset).IsExtQueryBounded
      (tA * reactiveRandSimOfDolevStrongBitOTExtBound Cset) :=
  hA.comp (isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset)

section Pointwise

variable (n t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR)

/-- Exact dual-slot expansion in `ucTypedPushSystem` exposing both local
`DolevStrong.fMultiSyncSigWord` slots alongside `multiHComPairSubsOfBitOT` and
`hComMulWordProtocolOfBitOT` (over local `fot Bool`), for all `n, t : ℕ`. -/
theorem eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_compose
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    let expanded := compose (reactiveRandHybrid n wRand)
      (compose (reactiveSFEHybrid n detCfg C)
        (composeHetFamily (authGMWHybridWordOfBC n cap)
          (singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (compose (multiDSHybrid n t (authGMWBCCap n cap) multiBCBitMsgCap)
              (fMultiSyncSigWord n (t + 1) (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol)
            (singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
              (composeHetFamily (multiHComHybridWordOfBC n (authGMWMultiCap n cap))
                (singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
                  (compose (multiDSHybrid n t (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap)
                    (fMultiSyncSigWord n (t + 1) (multiHComBCCap n (authGMWMultiCap n cap))
                      multiHComBCMsgCap).toProtocol)
                  (multiHComPairSubsOfBitOT n (authGMWMultiCap n cap))))
              fun e => (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
                (pair0 e) (pair1 e) (pair0_ne_pair1 e)))))
    (TypedPush.exec (ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        A Cset Z κ) z fuel).eval =
      (TypedPush.exec (ucTypedPushSystem expanded A Cset Z κ) z fuel).eval := by
  intro detCfg cap expanded
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel,
    eval_exec_ucTypedPushSystem expanded A Cset Z κ z hZ hA hfuel]
  exact eval_exec_reactiveRandProtocolOfDolevStrongBitOT_eq_compose n t cfg wRand C A Cset Z κ z

/-- Exact `ucTypedPushSystem` simulation under full corruption (`Finset.univ`) for all `n, t : ℕ`
(without circuit-evaluation agreement), with ideal fuel `ucPullBridgeFuel bZ 0`. -/
theorem eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_of_univ
    (F : ℕ × List Bool → List Bool)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Finset.univ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ 0 ≤ fuel₂) :
    (TypedPush.exec (ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
        A Finset.univ Z κ) z fuel₁).eval =
      (TypedPush.exec (ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Finset.univ Z κ)
        z fuel₂).eval := by
  have hS : ((compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) κ
      Finset.univ).IsExtQueryBounded 0 := by
    simpa only [reactiveRandSimOfDolevStrongBitOTExtBound, ↓reduceIte, Nat.mul_zero] using
      isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C hA
  rw [eval_exec_ucTypedPushSystem _ A Finset.univ Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ _ Finset.univ Z κ z hZ hS hfuel₂]
  exact eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ n t cfg wRand C F A Z κ z

/-- **Concrete `UC.TypedPush` realization of `fReactiveRandSFE` over Dolev-Strong and bit OT**
(retained synchronous barriers): zero timeout probability on both sides, advantage at most
`reactiveRandOfDolevStrongBitOTErr … κ (max tA 1 * bZ)` (and `authGMWOfBitOTBaseErr` when `Cset` is
downward closed) under `Cset.card ≤ t ∨ Cset = Finset.univ`, threshold-free `pairCount n` bound at
`Cset = ∅`, and exact equality when `Cset = Finset.univ ∨ n ≤ 1`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_concrete_of_syncBarrier_of_card_le
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel₂) :
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      A Cset Z κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      (Cset.card ≤ t ∨ Cset = Finset.univ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (max tA 1 * bZ)) ∧
      (Cset.card ≤ t ∨ Cset = Finset.univ →
        (∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) ∧
      (Cset = ∅ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          (pairCount n : ℝ≥0) * ((mulExtCap (authGMWPairCap
            (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)) ∧
      (Cset = Finset.univ ∨ n ≤ 1 →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro real ideal
  have hS := isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C hA
  have hr := eval_exec_ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
    A Cset Z κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
    (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ z hZ hS hfuel₂
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂, ?_⟩
  simp only [real, ideal, hr, hi]
  exact ⟨fun hC => advantage_reactiveRandOfDolevStrongBitOT_compSim_le n t cfg wRand C κ _ hCeval A
      hC Z z (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ),
    fun hC hd => advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact n t cfg wRand C κ
      hCeval A hC hd Z z,
    fun hE => hE ▸ advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_empty n t cfg wRand C κ
      hCeval A Z z,
    fun h0 => h0.elim
      (fun hu => hu ▸ eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ n t cfg wRand C F A Z κ z)
      (fun hn => eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_le_one hn t cfg wRand C κ hCeval A
        Cset Z z)⟩

section Indist

variable {F : ℕ × List Bool → List Bool}
  (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
  {Resource : Type*}
  {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR → Prop}

include hCeval

/-- `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with call-indexed error
`reactiveRandOfDolevStrongBitOTErr` (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`). -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_syncBarrier_of_card_le
    {q : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * reactiveRandSimOfDolevStrongBitOTExtBound test.corrupted) ≤
          fuel₂ κ test.aux ∧
        ((∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∨
          ProbOracleComp.IsQueryBounded
            (absorbAdversary test.corrupted A test.env κ test.aux) (q κ r))) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A fuel₁)
      (ucTypedPushGame (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) fuel₂)
      Within (fun κ r => reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (q κ r)) := by
  refine ucTypedPushGame_indistinguishableWithin (fun κ r test hw => ?_)
    (fun κ r test hw => let ⟨_, bZ, tA, hZ, hA, hf₁, _, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => let ⟨_, bZ, _, hZ, hA, _, hf₂, _⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C hA, hf₂⟩)
  dsimp only [ucGame]
  obtain ⟨hC, _, _, _, _, _, _, hd | hq⟩ := hsuff κ r test hw
  · have hle : authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ ≤
        reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (q κ r) := by
      rw [reactiveRandOfDolevStrongBitOTErr, reactiveSFEOfDolevStrongBitOTErr, authGMWOfBCBitOTErr]
      exact le_self_add
    exact le_trans (advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact n t cfg wRand C κ
      (hCeval κ) A hC hd test.env test.aux) hle
  · exact advantage_reactiveRandOfDolevStrongBitOT_compSim_le n t cfg wRand C κ (q κ r)
      (hCeval κ) A hC test.env test.aux hq

/-- Downward-closed `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` with
call-independent error `authGMWOfBitOTBaseErr` (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`). -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_baseErr_of_syncBarrier_of_card_le
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ) ∧
      (∀ i j : Fin n, i < j → j ∈ test.corrupted → i ∈ test.corrupted) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * reactiveRandSimOfDolevStrongBitOTExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A fuel₁)
      (ucTypedPushGame (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) fuel₂)
      Within (fun κ _ =>
        authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => let ⟨hC, hd, _⟩ := hsuff κ r test hw
      advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact n t cfg wRand C κ (hCeval κ) A
        hC hd test.env test.aux)
    (fun κ r test hw => let ⟨_, _, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => let ⟨_, _, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C hA, hf₂⟩)

end Indist

/-- **Modular coin-sharing hybrid-hop transfer** (retained synchronous barriers): for
`Cset ≠ Finset.univ` and `Cset.card ≤ t`, factoring through `reactiveRandProtocol` keeps the same
ideal fuel threshold, incurs at most `reactiveSFEOfDolevStrongBitOTErr … κ (max tA 1 * bZ)` on the
first hop (private coins uncharged), and is exact on the second hop to `fReactiveRandSFE`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_hybrid_hop_of_syncBarrier_of_card_le
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) (ht : Cset.card ≤ t)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel₂) :
    let midSim := hybridSim
      (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C)
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      A Cset Z κ
    let mid := ucTypedPushSystem (reactiveRandProtocol n cfg wRand F) (compSim midSim A) Cset Z κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ
    Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec mid z fuel₂).eval ≤
        reactiveSFEOfDolevStrongBitOTErr n (reactiveRandDetCfg cfg wRand) C κ (max tA 1 * bZ) ∧
      (TypedPush.exec mid z fuel₂).eval = (TypedPush.exec ideal z fuel₂).eval := by
  intro midSim real mid ideal
  have hM := hA.comp (isExtQueryBounded_reactiveRandOfDolevStrongBitOT_midSim t cfg wRand C κ hC)
  have hS := isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C hA
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim midSim A) Cset Z κ z hZ hM hfuel₂,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ hS hfuel₂]
  refine ⟨?_, ?_⟩
  · have hρ : (reactiveRandHybrid n wRand κ Cset).IsExtQueryBounded 1 := by
      rintro (⟨i, ⟨r, v⟩ | ⟨r⟩⟩ | ⟨⟩) ⟨⟩
      · exact (ProbOracleComp.isCostBounded_sample_bind fun u =>
          ProbOracleComp.IsQueryBounded.query (i, ReactiveSFEInput.input r (v ++ u))).bind_pure
      · exact (ProbOracleComp.IsQueryBounded.query (i, ReactiveSFEInput.query r)).bind_pure
      · exact .pure _ 1
    change advantage (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
      (reactiveRandProtocol n cfg wRand F) A (compSim midSim A) Cset Z κ z ≤ _
    rw [advantage_compSim, reactiveRandProtocolOfDolevStrongBitOT, reactiveRandProtocol,
      advantage_compose, ← advantage_compSim_dummy]
    refine advantage_reactiveSFEOfDolevStrongBitOT_compSim_le n t (reactiveRandDetCfg cfg wRand) C
      κ _ hCeval (dummyAdversary n _ _) (.inl ht) _ z ?_
    rw [absorbAdversary_dummy]
    simpa only [max_self, Nat.one_mul] using isExtQueryBounded_absorbHybrid hρ
      (Z := absorbAdversary Cset A Z) (z := z)
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  · rw [exec_compSim, exec_compSim, reactiveRandSimOfDolevStrongBitOT,
      exec_fullCorruptionSim_of_ne _ _ _ hC, exec_compSim,
      ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F hC, ← exec_eq_exec_dummy]

end Pointwise

/-! ### Uniform strict-PPT, call-indexed, `Profile.execCut`, and existential transfers -/

section Efficient

variable (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)

include hR hwS hwI hwR hC

section Profiles

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
    (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
  {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}

include hCeval

/-- **Concrete call-indexed profile transfer** (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`) into `ucTypedPushSampled`, needing environment query
and fuel bounds only on `(draw κ).eval.support`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_callSource_of_syncBarrier_of_card_le
    (hA : (reactiveRandOfDolevStrongBitOTSource n t ctl).Eligible ctl A) :
    let S := compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A
    (reactiveSFECallTarget n ctl).adversary S ∧
      ∀ κ q Cset Z draw,
        (reactiveRandOfDolevStrongBitOTCallSource n t ctl).tester κ q A Cset Z draw →
        (reactiveSFECallTarget n ctl).tester κ q S Cset Z draw ∧
        ∀ {bZ : List Bool → ℕ} {tA : ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z)) →
          (A κ Cset).IsExtQueryBounded tA →
          (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z) →
          (∀ z ∈ (draw κ).eval.support,
            ucPullBridgeFuel (bZ z) (tA * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤
              fuel₂ κ z) →
          Game.advantage
            (ucTypedPushSampled (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C)
              A Cset Z fuel₁ draw κ)
            (ucTypedPushSampled (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z fuel₂ draw κ) ≤
            reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ q := by
  have w := reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval ctl hA
  refine ⟨w.eligible, fun κ q Cset Z draw hT =>
    ⟨w.carry κ q Cset Z draw hT, fun {bZ _ fuel₁ fuel₂} hZq hAq hfuel₁ hfuel₂ => ?_⟩⟩
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw hAq
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₁ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw
      (isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C hAq)
      (fun z hz => ⟨bZ z, hZq z hz, hfuel₂ z hz⟩)]
  exact w.bound κ q Cset Z draw hT

/-- **Asymptotic uncapped profile transfer** (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`) with a single simulator
`compSim (reactiveRandSimOfDolevStrongBitOT …) A` fixed before `Cset` and `Z`. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_source_of_syncBarrier_of_card_le
    (hA : (reactiveRandOfDolevStrongBitOTSource n t ctl).Eligible ctl A) :
    let S := compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A
    (Computational.Profile.all (reactiveSFEIdealNetPort n)).Eligible ctl S ∧
      ∀ Cset Z,
        (reactiveRandOfDolevStrongBitOTSource n t ctl).Tests (reactiveSFEPartyPort n) ctl A Cset Z →
        (Computational.Profile.all (reactiveSFEIdealNetPort n)).Tests
          (reactiveSFEPartyPort n) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z)
            (tA κ * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z κ) z (fuel₂ κ z)) := by
  have w := reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval ctl hA
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS (hwI.unary_add' hwR) hC).polynomiallyBounded
  refine ⟨w.eligible, fun Cset Z ⟨hZppt, hCset, hrest⟩ =>
    ⟨⟨hZppt, trivial⟩, fun hZq hAq hf₁ hf₂ => typedPush_of_close_two_fuel (fun draw _ =>
      hrest.elim
        (fun hd => negligible_of_le (negligible_reactiveRandOfDolevStrongBitOTErr n C hcap
          (.const 0)) fun κ => w.bound κ 0 Cset Z draw ⟨hCset, .inl hd⟩)
        fun ⟨pZ, hpZ⟩ => negligible_of_le (negligible_reactiveRandOfDolevStrongBitOTErr n C hcap
          (by fun_prop)) fun κ =>
            w.bound κ (pZ.eval κ) Cset Z draw ⟨hCset, .inr fun z _ => hpZ κ z⟩)
      hZq hAq (fun κ => isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C (hAq κ))
      hf₁ hf₂⟩⟩

/-- **Direct dummy-adversary `Profile.execCut` transfer** (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`) with `reactiveRandSimOfDolevStrongBitOT` directly. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_dummy_of_syncBarrier_of_card_le :
    let np := reactiveRandOfDolevStrongBitOTRealNetPort n
    let D := dummyAdversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n))
    let S := reactiveRandSimOfDolevStrongBitOT n t cfg wRand C
    (reactiveRandExecCutTarget n cfg wRand F np).Eligible np S ∧
      ∀ Cset Z,
        (reactiveRandOfDolevStrongBitOTExecCutSource n t np).Tests
          (reactiveSFEPartyPort n) np D Cset Z →
        (reactiveRandExecCutTarget n cfg wRand F np).Tests (reactiveSFEPartyPort n) np S Cset Z ∧
        ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z)
            (reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) D Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z κ) z (fuel₂ κ z)) :=
  let w := reactiveRandOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le n t C
    hR hwS hwI hwR hC hCeval
  ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hf₁ hf₂ =>
    typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset)
      hf₁ hf₂⟩⟩

/-- **Asymptotic `Profile.execCut` transfer** (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`) with a single simulator
`compSim (reactiveRandSimOfDolevStrongBitOT …) A` fixed before `Cset` and `Z`, preserving
pull-model `Computational.ExecCap` on the ideal execution. -/
theorem ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_of_syncBarrier_of_card_le
    (hA : (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Eligible ctl A) :
    let S := compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A
    (reactiveRandExecCutTarget n cfg wRand F ctl).Eligible ctl S ∧
      ∀ Cset Z,
        (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Tests
          (reactiveSFEPartyPort n) ctl A Cset Z →
        (reactiveRandExecCutTarget n cfg wRand F ctl).Tests
          (reactiveSFEPartyPort n) ctl S Cset Z ∧
        ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
          (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
          (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
          (∀ κ z, ucPullBridgeFuel (bZ κ z)
            (tA κ * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel₂ κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ) z (fuel₁ κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem
              (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z κ) z (fuel₂ κ z)) :=
  let w := reactiveRandOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le
    n t C hR hwS hwI hwR hC hCeval ctl hA
  ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ =>
    typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
      (fun κ => isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C (hAq κ)) hf₁ hf₂⟩⟩

end Profiles

section OutputPPT

variable {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n) AdvQ AdvR}
  (hA : A.IsPPT (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (reactiveRandOfDolevStrongBitOTRealNetPort n) ctl A)
  (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
  (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
  (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
  {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
  (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))

include hA hcostA hZ hcostZ hZq hAq

/-- Steadiness-free, threshold-free strict-PPT output law of the real `ucTypedPushSystem` run,
transferred via equality of output distributions (not a TM running the push scheduler). -/
theorem isPPT_real_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq (isPPT_real_exec_reactiveRandOfDolevStrongBitOT_of_cost n t C
    hR hwS hwI hwR hC hA hcostA Cset hZ hcostZ) hZq hAq hfuel

/-- Steadiness-free, threshold-free strict-PPT output law of the composed ideal `ucTypedPushSystem`
run, transferred via equality of output distributions (not a TM running the push scheduler). -/
theorem isPPT_ideal_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z)
      (tA κ * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A) Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq (isPPT_ideal_exec_reactiveRandOfDolevStrongBitOT_of_cost n t C
    hR hwS hwI hwR hC hF hA hcostA Cset hZ hcostZ) hZq
    (fun κ => isExtQueryBounded_compSim_reactiveRandOfDSBitOT t cfg wRand C (hAq κ)) hfuel

end OutputPPT

/-- Threshold-free strict-PPT output law of the ideal `ucTypedPushSystem` run with
`reactiveRandSimOfDolevStrongBitOT` directly, transferred via equality of output distributions. -/
theorem isPPT_ideal_exec_ucTypedPush_reactiveRandSimOfDolevStrongBitOT_of_cost
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n))}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTRealNetPort n))
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n)
      (reactiveRandOfDolevStrongBitOTRealNetPort n) Z)
    {bZ fuel : ℕ → List Bool → ℕ} (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z)
      (reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) Cset Z κ) z (fuel κ z)) :=
  let hD := reactiveRandOfDolevStrongBitOTExecCutSource_eligible_dummy n t
  isPPT_typedPush_of_eq ((isPPT_ideal_exec_reactiveRandOfDolevStrongBitOT_of_cost n t C
      hR hwS hwI hwR hC hF hD.1 hD.2.requestCostBounded Cset hZ hcostZ).congr fun _ _ => by
        rw [exec_compSim, absorbAdversary_dummy])
    hZq (fun κ => isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset) hfuel

end Efficient

/-- **Single-compilation existential `UC.TypedPush` transfer** for arbitrary polynomial-time
randomized reactive transitions `F` (retained synchronous barriers, threshold
`Cset.card ≤ t ∨ Cset = Finset.univ`; pull-bridge only, not ITM UC). -/
theorem exists_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_syncBarrier_of_card_le (n : ℕ)
    [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveRandOfDolevStrongBitOTErr n cfg wRand C κ (q κ)) ∧
      ∀ t : ℕ,
        (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C).IsPPT
          (reactiveSFEPartyPort n) (reactiveRandOfDolevStrongBitOTNetPort n) ∧
        ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
          (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
            (ReactiveRandOfDolevStrongBitOTNetQ n) (ReactiveRandOfDolevStrongBitOTNetR n)
            AdvQ AdvR),
          (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Eligible ctl A →
          let S := compSim (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C) A
          (reactiveRandExecCutTarget n cfg wRand F ctl).Eligible ctl S ∧
          ∀ Cset Z,
            (reactiveRandOfDolevStrongBitOTExecCutSource n t ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            (reactiveRandExecCutTarget n cfg wRand F ctl).Tests
              (reactiveSFEPartyPort n) ctl S Cset Z ∧
            ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
              (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
              (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
              (∀ κ z, ucPullBridgeFuel (bZ κ z)
                (tA κ * reactiveRandSimOfDolevStrongBitOTExtBound Cset) ≤ fuel₂ κ z) →
              let rE κ z := TypedPush.exec (ucTypedPushSystem
                (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) A Cset Z κ) z (fuel₁ κ z)
              let iE κ z := TypedPush.exec (ucTypedPushSystem
                (fReactiveRandSFE n cfg wRand F).toProtocol S Cset Z κ) z (fuel₂ κ z)
              Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  obtain ⟨C, hcode, hCeval, hneg, ht⟩ :=
    exists_reactiveRandSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le n
      hR hwS hwI hwR hwO hF
  refine ⟨C, hcode, hCeval, hneg, fun t => ⟨(ht t).1, fun ctl A hA => ?_⟩⟩
  obtain ⟨helig, hwit⟩ :=
    ucTypedPush_reactiveRandOfDolevStrongBitOT_execCut_of_syncBarrier_of_card_le
      n t C hR hwS hwI hwR hcode hCeval ctl hA
  refine ⟨helig, fun Cset Z hZ => ?_⟩
  obtain ⟨hcarry, hcl⟩ := hwit Cset Z hZ
  obtain ⟨hZppt, hcostZ, _⟩ := hZ
  exact ⟨hcarry, fun hZq hAq hf₁ hf₂ => ⟨hcl hZq hAq hf₁ hf₂,
    isPPT_real_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost n t C hR hwS hwI hwR hcode
      hA.1 hA.2.requestCostBounded Cset hZppt hcostZ hZq hAq hf₁,
    isPPT_ideal_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost n t C hR hwS hwI hwR hcode
      hA.1 hA.2.requestCostBounded Cset hZppt hcostZ hZq hAq hF hf₂⟩⟩

/-! ### Single-party two-round stateful honest completion and exact fuel threshold -/

/-- Sequential 45-query, two-round single-party honest environment (`4` party queries, `41` outer
network queries, `0` coins) for the stateful 1-bit delay latch (`n = 1`, `maxRounds = 2`,
`wState = 1`, `wIn = 1`, `wRand = 0`, `wOut = 1`, `F (κ, u) = [u.getD 1 false, u.getD 0 false]`):
submits `[b₀]` in round `0`, schedules round `0` (22 outer queries), polls round `0`, submits `[b₁]`
in round `1`, schedules round `1` (19 outer queries, chaining state wire `6` into `8` and zero
barrier `5` into `10`), and accepts iff the outputs are `some (.output [false])` and
`some (.output [b₀])`. -/
@[expose] def reactiveRandOfDolevStrongBitOTHonestEnv (b₀ b₁ : Bool) :
    Environment 1 ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ 1 ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR 1)) := fun _ _ =>
  let g w op : List (AuthGMWNetQ 1) := [.startWire 0 w (.gate op), .finalizeWire w (.gate op)]
  let sched (l : List (AuthGMWNetQ 1)) k := l.foldr
    (fun q acc => queryAdv (reactiveRandOfDolevStrongBitOTOuterQ (.step q)) >>= fun _ => acc) k
  let s0 := .initZero 0 :: g 0 (.const false) ++
    [.startWire 0 1 (.input 0), .finishInputShare 0 1, .finalizeWire 1 (.input 0)] ++
    g 2 (.const false) ++ g 3 (.xor 2 0) ++ g 4 (.xor 3 1) ++ g 5 (.xor 4 4) ++
    g 6 (.xor 1 5) ++ g 7 (.xor 0 5) ++
    [.startOpen 0 5 0, .finalizeOpen 5 0, .startOpen 0 7 0, .finalizeOpen 7 0]
  let s1 := g 8 (.xor 6 5) ++
    [.startWire 0 9 (.input 0), .finishInputShare 0 9, .finalizeWire 9 (.input 0)] ++
    g 10 (.xor 5 5) ++ g 11 (.xor 10 8) ++ g 12 (.xor 11 9) ++ g 13 (.xor 12 12) ++
    g 15 (.xor 8 13) ++
    [.startOpen 0 13 0, .finalizeOpen 13 0, .startOpen 0 15 0, .finalizeOpen 15 0]
  queryParty (0 : Fin 1) (.input 0 [b₀]) >>= fun _ => sched s0
    (queryParty (0 : Fin 1) (.query 0) >>= fun o₀ =>
      queryParty (0 : Fin 1) (.input 1 [b₁]) >>= fun _ => sched s1
        (queryParty (0 : Fin 1) (.query 1) >>= fun o₁ =>
          pure (match o₀, o₁ with
            | some (.output [false]), some (.output [x]) => x == b₀
            | _, _ => false)))

private abbrev HonestSpec1 := execSpec 1 ReactiveSFEInput (SFEOutput (List Bool))
  (RoutedNetQ 1 ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ 1))
  (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR 1))
private abbrev honestFold1 (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp HonestSpec1 Bool) :=
  l.foldr
    (fun q acc => queryAdv (reactiveRandOfDolevStrongBitOTOuterQ (.step q)) >>= fun _ => acc) k

private theorem isCostBounded_honestEnv (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) (cS cP cA : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁ κ z) (41 * cA + 4 * cP) := by
  let cost := Sum.elim (fun _ : ℕ => cS) (Sum.elim (fun _ : Fin 1 × ReactiveSFEInput => cP)
    (fun _ : RoutedNetQ 1 ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ 1) => cA))
  have hP (x) {k : _ → ProbOracleComp HonestSpec1 Bool} {m}
      (hk : ∀ o, OracleComp.IsCostBounded cost (k o) m) :=
    (OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (Sum.inl ((0 : Fin 1), x)))).bind hk
  have hF (l : List (AuthGMWNetQ 1)) (k) {m} (hk : OracleComp.IsCostBounded cost k m) :
      OracleComp.IsCostBounded cost (honestFold1 l k) (l.length * cA + m) := by
    induction l with
    | nil => simpa using hk
    | cons q l ih =>
      refine ((OracleComp.IsCostBounded.query (cost := cost)
        (Sum.inr (Sum.inr (reactiveRandOfDolevStrongBitOTOuterQ (.step q))))).bind
        fun _ => ih).mono ?_
      simp only [cost, Sum.elim_inr, List.length_cons, Nat.succ_mul]
      omega
  refine (hP _ fun _ => hF _ _ (hP _ fun _ => hP _ fun _ =>
    hF _ _ (hP _ fun _ => .pure _ 0))).mono ?_
  simp only [cost, Sum.elim_inr, Sum.elim_inl, List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- `reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁` makes at most `45` total calls (and draws no
private coins). -/
theorem isQueryBounded_reactiveRandOfDolevStrongBitOTHonestEnv (b₀ b₁ : Bool) (κ : ℕ)
    (z : List Bool) :
    OracleComp.IsQueryBounded (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁ κ z) 45 :=
  (isCostBounded_honestEnv b₀ b₁ κ z 1 1 1).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

private abbrev honestCfg1 : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
private abbrev honestFn1 : ℕ × List Bool → List Bool :=
  fun p => [p.2.getD 1 false, p.2.getD 0 false]
private abbrev honestC1 : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg honestCfg1 (fun _ => 0)) :=
  fun _ => (Circuit.wiring Boolean.signature ![1, 0] : Circuit _ 2 2)
private abbrev honestF1 := (fReactiveRandSFE 1 honestCfg1 (fun _ => 0) honestFn1).toProtocol

private def honestOkQ : AuthGMWNetQ 1 → Bool
  | .startWire _ _ (.gate (.and _ _)) | .finalizeWire _ (.gate (.and _ _)) => false
  | .initZero _ | .finishInputShare _ _ | .startOpen _ _ _ | .finalizeOpen _ _
  | .startWire _ _ _ | .finalizeWire _ _ => true | _ => false
private def hConst {α : Type} (a : α) : ProbOracleComp (AuthGMWBCSubSpec 1) α → Prop
  | .pure x => x = a | .liftBind (.inl _) _ => False | .liftBind (.inr _) k => ∀ r, hConst a (k r)
private def hDet {α : Type} : ProbOracleComp OracleSpec.empty (Bool × α) → Option Bool
  | .pure (b, _) => some b | .liftBind (.inl 0) k => hDet (k 0) | _ => none
private abbrev hDetM (t κ : ℕ) := corruptRouter (∅ : Finset (Fin 1)) (compose
  (reactiveSFEHybrid 1 _ honestC1) (authGMWWordProtocolOfDolevStrongBitOT 1 t (fun _ => 16)) κ ∅)
private abbrev hAbs (p : ProbOracleComp HonestSpec1 Bool) :=
  absorbHybrid ∅ (reactiveRandHybrid 1 fun _ => 0) (fun _ _ => p) 0 []
private def honestOkProg : ProbOracleComp HonestSpec1 Bool → Prop
  | .pure _ => True | .liftBind (.inr (.inl _)) k => ∀ o, honestOkProg (k o)
  | .liftBind (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.outer (.step q))))))))) k =>
    honestOkQ q = true ∧ ∀ r, honestOkProg (k r) | _ => False

open AuthGMWWordState AuthGMWBCKey AuthGMWBCWordState AuthGMWNetQ Finset PubState List Option in
private theorem honest_bc_const (q) (hq : honestOkQ q = true) (st : AuthGMWBCWordState 1) :
    ∃ st', ∀ κ, hConst (.ack, st') (authGMWBCNetHandle κ 16 ∅ (.step q) st) := by
  rcases q with i | ⟨i, w, o | (_ | _ | _ | _)⟩ | ⟨i, w⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | ⟨w, o | (_ | _ | _ | _)⟩ | ⟨i, w, r⟩ | _ | ⟨w, r⟩ | _ <;> cases hq
  all_goals dsimp only [authGMWBCNetHandle, bcKey, sender, valid, recordAt, record, actor?]
  all_goals simp only [localState, PubState.get, pure_bind, netHandleWord, netInitZero, ne_eq,
    netStartWire, netFinishInput, netFinalizeWire, partyCanFinalize, netStartOpen, netFinalizeOpen,
    wireOpAsAnd, wireOpAsInput, mpGMWGateOpen, authGMWForPeers, authGMWQueryPairAllPeers, map_nil,
    notMem_empty, not_false_eq_true, _root_.true_and, not_true_eq_false, ↓reduceIte, ↓reduceDIte,
    finRange_succ, finRange_zero, foldlM_cons, foldlM_nil, isSome_none, eq_iff_true_of_subsingleton]
  all_goals split_ifs <;> (try simp only [show ∀ x : AuthGMWNetR × HybridState 1,
      liftAuthGMWSubs (n := 1) (pure x) = pure x from fun _ => rfl, pure_bind]) <;>
    (try contradiction) <;> (try split_ifs) <;> (try dsimp only) <;>
    try first | exact ⟨_, fun _ => rfl⟩ | exact ⟨_, fun _ _ => rfl⟩ | exact ⟨_, fun _ _ _ => rfl⟩
  rcases (st.party i).wireCmdAt 16 w with _ | (_ | _) <;>
    first | exact ⟨_, fun _ => rfl⟩ | exact ⟨_, fun _ _ => rfl⟩

private theorem honest_det_const (p) (hp : honestOkProg p) h st :
    ∃ b, ∀ t κ s, hDet ((hDetM t κ).runFrom (hAbs p) (h, (st, s))) = some b := by
  let P t κ := corruptRouter ∅ (authGMWWordProtocolOfDolevStrongBitOT 1 t (fun _ => 16) κ ∅)
  let rec hrunC {NQ NR} {α β : Type} (R : Machine empty (hetSessionSpec 1 _ _ NQ NR)) (hR : ∀ j i x
      s, ∃ v, (R.handle ⟨j, .inl (i, x)⟩).run s = pure v) {a : α} (f : α → β) : ∀ q, hConst a q →
      ∀ s, ∃ s', R.runFrom (liftHetMultiParty (q >>= fun y => pure (f y))) s = pure (f a, s')
    | .pure _, hq, s => ⟨s, hq ▸ rfl⟩ | .liftBind (.inl _) _, hq, _ => hq.elim
    | .liftBind (.inr ⟨j, i, x⟩) c, hq, s => let ⟨⟨r, s₁⟩, hv⟩ := hR j i x s
      (hrunC R hR f (c r) (hq r) s₁).imp fun _ hs => (congrArg (· >>= _) hv).trans hs
  let rec hP {α} (q : ProbOracleComp (partySpec 1 (AuthGMWInput 1) AuthGMWOutput) α)
      (hq : q.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) 0) (st : AuthGMWBCWordState 1) :
      ∃ a u, ∀ t κ s, (P t κ).runFrom (liftParty q) (st, s) = pure (a, (u, s)) := match q, hq with
    | .pure a, _ => ⟨a, st, fun _ _ _ => rfl⟩ | .liftBind (.inl _) _, hq => nomatch hq
    | .liftBind (.inr (i, d)) c, hq => let r := (st.party i).stepInput 16 i d
      hP (c r.1) ((IsCostBounded.liftBind_iff.mp hq).2 _) { st with party := update st.party i r.2 }
  induction p generalizing h st with
  | pure b => exact ⟨b, fun _ _ _ => rfl⟩
  | liftBind u c ih =>
    rcases u with _ | (⟨i, x⟩ | q) <;> try exact hp.elim
    · let x' := match x with | .input r v => ReactiveSFEInput.input r (v ++ []) | q => q
      obtain ⟨⟨o, h'⟩, st', hs⟩ := hP ((reactiveSFEHybridHandle 1 _ honestC1 0 (.inl (i, x'))).run
        h) (by cases x' <;> dsimp only [reactiveSFEHybridHandle, StateT.run] <;> split_ifs <;> first
          | exact .pure _ 0 | exact ((IsCostBounded.mapM (n := 0) fun _ _ =>
            .query (Sum.inr _)).bind fun _ => .pure _ 0).mono (by simp)) st
      obtain ⟨b, hb⟩ := ih o (hp o) h' st'
      exact ⟨b, fun t κ s => by cases x <;> exact (congrArg (fun m => hDet ((prodAssoc _ _ _ <$> m)
        >>= fun y => (hDetM t κ).runFrom (hAbs (c y.1)) y.2)) (hs t κ s)).trans (hb t κ s)⟩
    · rcases q with _ | (_ | (_ | (_ | (_ | (⟨q | _⟩ | _))))) <;> try exact hp.elim
      obtain ⟨st', hnc⟩ := honest_bc_const q hp.1 st
      obtain ⟨b, hb⟩ := ih (.inr (.inr (.inr (.inr (.inr (.inl .ack)))))) (hp.2 _) h st'
      refine ⟨b, fun t κ s => ?_⟩
      obtain ⟨s', hs'⟩ := hrunC _ (fun | ⟨0, _⟩, _, _, _ | ⟨1, _⟩, _, _, _ => ⟨_, rfl⟩)
        (fun y => ((Sum.inl y.1 : AuthGMWOfDolevStrongBitOTCompNetR 1), y.2)) _ (hnc κ) s
      have h1 := congrArg (fun m : ProbOracleComp OracleSpec.empty
        (AuthGMWOfDolevStrongBitOTCompNetR 1 × (P t κ).State) => hDet (((prodAssoc _ _ (P t κ).State
        <$> ((m >>= fun p => pure (Sum.inr p.1, p.2)) >>= fun p => pure ((Sum.inr p.1, h), p.2)))
        >>= fun p => pure (Sum.inr p.1, p.2)) >>= fun y => (hDetM t κ).runFrom (hAbs
        (c (.inr (.inr y.1)))) y.2)) ((congrArg (prodAssoc _ _ _ <$> ·) hs').trans (map_pure _ _))
      exact h1.trans (hb t κ s')

/-- Pull-model two-round stateful single-party honest completeness of
`reactiveRandProtocolOfDolevStrongBitOT` on the 1-bit delay latch (`n = 1`, any `t`,
`maxRounds = 2`, `wState = 1`, `wIn = 1`, `wRand = 0`, `wOut = 1`, `Cset = ∅`): the real run
accepts (delivering `[false]` in round `0` and `[b₀]` in round `1`) with probability `1` for all
`κ` and `z`. -/
theorem eval_exec_reactiveRandOfDolevStrongBitOT_honest (t : ℕ) (b₀ b₁ : Bool) (κ : ℕ)
    (z : List Bool) : (UC.exec (reactiveRandProtocolOfDolevStrongBitOT 1 t ⟨fun _ => 2, fun _ => 1,
      fun _ => 1, fun _ => 1⟩ (fun _ => 0) fun _ => (Circuit.wiring Boolean.signature ![1, 0] :
      Circuit _ 2 2)) (dummyAdversary 1 _ _) ∅ (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁)
      κ z).eval = PMF.pure true := by
  let rec hokS : ∀ l k, l.all honestOkQ = true → honestOkProg k → honestOkProg (honestFold1 l k)
    | [], _, _, hk => hk | _ :: _, _, h, hk =>
      ⟨((Bool.and_eq_true _ _).mp h).1, fun _ => hokS _ _ ((Bool.and_eq_true _ _).mp h).2 hk⟩
  obtain ⟨b, hb⟩ := honest_det_const (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁ 0 []) (fun _ =>
    hokS _ _ (by decide) fun _ _ => hokS _ _ (by decide) fun _ => trivial) [] {}
  let rec hd {α} : ∀ m, hDet (α := α) m = some true → (closeEval m).map Prod.fst = .pure true
    | .pure (v, s), h => (PMF.pure_map Prod.fst (v, s)).trans (congrArg _ (Option.some.inj h))
    | .liftBind (.inl (_ + 1)) _, h => nomatch h | .liftBind (.inr q) _, _ => q.elim
    | .liftBind (.inl 0) k, h => ((congrArg (PMF.map Prod.fst) (Machine.closeEval_bind
        (.sample (.unifFin 0)) k)).trans (PMF.map_bind ..)).trans
        (PMF.bind_eq_pure_of_forall_mem_support fun j _ => Fin.eq_zero j ▸ hd (k 0) h)
  have hv := (show ∀ x y, hDet (.sample (hDetM 0 0).init >>= (hDetM 0 0).runFrom (hAbs
      (reactiveRandOfDolevStrongBitOTHonestEnv x y 0 []))) = some true by decide +kernel) b₀ b₁
  dsimp only [reactiveRandProtocolOfDolevStrongBitOT, reactiveSFEProtocolOfDolevStrongBitOT]
  rw [exec_compose_dummy, exec_dummyAdversary]
  obtain ⟨s, hs⟩ : ∃ s, (hDetM t κ).init.eval = PMF.pure ([], ({}, s)) := ⟨_, eval_pure _⟩
  refine (eval_run_eq_bind_closeEval (hDetM t κ) _).trans ((congrArg (PMF.bind · _) hs).trans ?_)
  exact (PMF.pure_bind _ _).trans (hd _ (Option.some.inj ((hb 0 0 _).symm.trans hv) ▸ hb t κ s))

/-- **Two-round stateful single-party honest completion and exact real-side fuel threshold:** on the
1-bit delay latch (`n = 1`, any `t`, `maxRounds = 2`, `wState = 1`, `wIn = 1`, `wRand = 0`,
`wOut = 1`, `Cset = ∅`), `reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁` times out on the real run
for `fuel ≤ 172`, outputs `some true` for `fuel ≥ 173` (below `ucPullBridgeFuel 45 1 = 181`), and
outputs `some true` on the ideal run for `fuel ≥ 337` (below `ucPullBridgeFuel 45 3 = 361`). -/
theorem eval_run_ucTypedPush_reactiveRandOfDolevStrongBitOT_honest_threshold
    (t : ℕ) (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let F : ℕ × List Bool → List Bool := fun p => [p.2.getD 1 false, p.2.getD 0 false]
    let C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg (fun _ => 0)) :=
      fun _ => (Circuit.wiring Boolean.signature ![1, 0] : Circuit _ 2 2)
    let real := ucTypedPushSystem (reactiveRandProtocolOfDolevStrongBitOT 1 t cfg (fun _ => 0) C)
      (dummyAdversary 1 _ _) ∅ (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁) κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE 1 cfg (fun _ => 0) F).toProtocol
      (reactiveRandSimOfDolevStrongBitOT 1 t cfg (fun _ => 0) C) ∅
      (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁) κ
    (∀ fuel, fuel ≤ 172 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 173 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 337 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 337 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ ≤ 172 then 1 else 0 := by
  intro cfg F C real ideal
  have hr := eval_exec_reactiveRandOfDolevStrongBitOT_honest t b₀ b₁ κ z
  have hCeval : ∀ x j, (honestC1 κ).eval Boolean.interpretation x j =
      (reactiveRandDetF 1 honestCfg1 (fun _ => 0) honestFn1 (κ, List.ofFn x)).getD j.val false :=
    fun x j => by fin_cases j <;> rfl
  have hi : (UC.exec honestF1 (reactiveRandSimOfDolevStrongBitOT 1 t honestCfg1 (fun _ => 0)
      honestC1) ∅ (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁) κ z).eval = PMF.pure true := by
    have heq := eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_le_one le_rfl t honestCfg1
      (fun _ => 0) honestC1 κ hCeval (dummyAdversary 1 _ _) ∅
      (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁) z
    rwa [exec_compSim, absorbAdversary_dummy, hr, eq_comm] at heq
  have hminF (l : List (AuthGMWNetQ 1)) {k : ProbOracleComp HonestSpec1 Bool} {m : ℕ}
      (hk : HasMinDummySteps k m) : HasMinDummySteps (honestFold1 l k) (4 * l.length + m) := by
    induction l with
    | nil => simpa using hk
    | cons _ l ih =>
      rw [List.length_cons, show 4 * (l.length + 1) + m = (4 * l.length + m) + 4 by omega]
      exact HasMinDummyStepsFor.query_adv fun _ => by
        simpa only [HasMinDummySteps, Nat.add_sub_cancel] using ih
  have hmin : HasMinDummySteps (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁ κ z) 172 :=
    HasMinDummyStepsFor.query_party fun _ => hminF _ (m := 82)
      (HasMinDummyStepsFor.query_party fun _ => HasMinDummyStepsFor.query_party fun _ =>
        hminF _ (m := 2) (HasMinDummyStepsFor.query_party fun _ =>
          HasMinDummyStepsFor.pure_zero _))
  have hlo (f) (hf : f ≤ 172) : (TypedPush.run real z f).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ _ κ z hmin hf
  have hhi (f) (hf : 173 ≤ f) : (TypedPush.run real z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 1 _ _) ∅ _ κ z
      (isCostBounded_honestEnv b₀ b₁ κ z 0 2 4) (Machine.isExtQueryBounded_id _) hf, hr,
      PMF.pure_map]
  have hid (f) (hf : 337 ≤ f) : (TypedPush.run ideal z f).eval = PMF.pure (some true) := by
    have hS : (reactiveRandSimOfDolevStrongBitOT 1 t cfg (fun _ => 0) C κ ∅).IsExtQueryBounded 3 :=
      (isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT 1 t cfg (fun _ => 0) C κ ∅).mono
        (by decide)
    rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ κ z
      (isCostBounded_honestEnv b₀ b₁ κ z 0 2 8) hS hf, hi, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · simpa only [typedPushGame, Option.getD_none, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
      using advantage_typedPushGame_of_eval_run_eq_pure (hlo f₁ hf₁) (hid f₂ hf₂)
  · simpa only [typedPushGame, ↓reduceIte] using
      advantage_typedPushGame_of_eval_run_eq_pure (hhi f₁ (by omega)) (hid f₂ hf₂)

/-! ### Closed inline non-vacuity and boundary witnesses -/

private abbrev DummyDS (n : ℕ) := dummyAdversary n
  (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n))
  (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n))

/-- 3-party, 2-round randomized stateful XOR-latch (`wRand = 1`, `t = 1`) with an interactive
`z`-reading `HasPolyRequestCost` environment (`bZ = 1`): `Profile.execCut` at `{1}` with fuels
`(5, 9)`, threshold-guard rejection/acceptance of `{0, 1}` at `t = 1` vs. `2`, and threshold-free
real/ideal `IsPPT` at `{0, 1}`. -/
private example :
    let cfg := honestCfg1
    let wR : ℕ → ℕ := fun _ => 1
    let F : ℕ × List Bool → List Bool := fun p => [xor (p.2.getD 0 false) (p.2.getD 4 false)]
    let pp := reactiveSFEPartyPort 3
    let np := reactiveRandOfDolevStrongBitOTRealNetPort 3
    let D := DummyDS 3
    let Z : Environment 3 _ _ _ _ := fun _ z => (fun o : Option _ => o.isSome || z.headD false)
      <$> ProbOracleComp.query (spec := execSpec 3 _ _ _ _) (.inl (0, .input 0 [true]))
    ∃ C, let S := compSim (reactiveRandSimOfDolevStrongBitOT 3 1 cfg wR C) D
      (reactiveRandExecCutTarget 3 cfg wR F np).Tests pp np S {1} Z ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem
          (reactiveRandProtocolOfDolevStrongBitOT 3 1 cfg wR C) D {1} Z κ) z 5)
        (fun κ z => TypedPush.exec (ucTypedPushSystem
          (fReactiveRandSFE 3 cfg wR F).toProtocol S {1} Z κ) z 9) ∧
      ¬ (reactiveRandOfDolevStrongBitOTExecCutSource 3 1 np).Tests pp np D {0, 1} Z ∧
      (reactiveRandOfDolevStrongBitOTExecCutSource 3 2 np).Tests pp np D {0, 1} Z ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (reactiveRandProtocolOfDolevStrongBitOT 3 1 cfg wR C) D {0, 1} Z κ) z 5) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fReactiveRandSFE 3 cfg wR F).toProtocol S {0, 1} Z κ) z 9) := by
  intro cfg wR F pp np D Z
  have _ := pp.replyDecoder.computableInPolyTime
  have hZ : Z.IsPPT pp np := ((IsOraclePPTOn.query_take (.inl () : Unit ⊕ Unit) (.const (pp.query
    (0, .input 0 [true]))) (by fun_prop : ComputableInPolyTime EnvParam.replyBound _ _)).map_with
    (f := fun e u => (pp.replyDecoder.decode u).isSome || e.aux.headD false) (by realize_ppt)
    ).of_eq fun _ => by simp [Z, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
      WordInterface.exec, WordInterface.sum, WordInterface.net, map_eq_bind_pure_comp]
  have hcost : HasPolyRequestCost pp np Z :=
    ⟨_, .const _, fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have hb := ComputableInPolyTime.snd encUnary encBits
  have hF : ComputableInPolyTime F (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bool_xor.comp ((hb.bitsGetDWithInput (.const 0) false).prod
      (hb.bitsGetDWithInput (.const 4) false))).of_enc_eq (encD := encBits) fun _ => rfl
  obtain ⟨C, hcode, _, _, ht⟩ :=
    exists_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_syncBarrier_of_card_le 3 (cfg := cfg)
      (wRand := wR) (.const 2) (.const 1) (.const 1) (.const 1) (.const 1) hF
  have hD := reactiveRandOfDolevStrongBitOTExecCutSource_eligible_dummy 3 1
  obtain ⟨_, hwit⟩ := (ht 1).2 np D hD
  obtain ⟨hT, hres⟩ := hwit {1} Z ⟨hZ, hcost, .inl (by decide)⟩
  obtain ⟨hcl, _, _⟩ := hres (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 9) hZq
    (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide) (fun _ _ => by decide)
  exact ⟨C, hT, hcl, fun ⟨_, _, h⟩ => h.elim (by decide) (by decide),
    ⟨hZ, hcost, card_le_pred_or_eq_univ {0, 1}⟩,
    isPPT_real_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost 3 1 C (.const 2) (.const 1)
      (.const 1) (.const 1) hcode hD.1 hD.2.requestCostBounded {0, 1} hZ hcost hZq
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide),
    isPPT_ideal_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_of_cost 3 1 C (.const 2) (.const 1)
      (.const 1) (.const 1) hcode hD.1 hD.2.requestCostBounded {0, 1} hZ hcost hZq
      (fun _ => Machine.isExtQueryBounded_id _) hF (fun _ _ => by decide)⟩

/-- Budget regimes (`n = 0..4`), pre-state sharpness at `n = 4, {0, 1, 2}` (`wOut = 0`), error
`< 1` at `n = 2`, and generic `4`-step refutation. -/
private example (z : List Bool) :
    let cfg0 : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let cfg1 : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1⟩
    let C4 : ReactiveSFECircuitFamily 4 (reactiveRandDetCfg cfg0 (fun _ => 0)) :=
      fun _ => Circuit.wiring Boolean.signature id
    let C2 : ReactiveSFECircuitFamily 2 (reactiveRandDetCfg cfg1 (fun _ => 1)) :=
      fun _ => (Circuit.wiring Boolean.signature ![0, 1] : Circuit _ 4 2)
    let π2 := reactiveRandProtocolOfDolevStrongBitOT 2 1 cfg1 (fun _ => 1) C2
    let F2 := (fReactiveRandSFE 2 cfg1 (fun _ => 1) Prod.snd).toProtocol
    let S2 := reactiveRandSimOfDolevStrongBitOT 2 1 cfg1 (fun _ => 1) C2
    let B {n} := @reactiveRandSimOfDolevStrongBitOTExtBound n
    B (∅ : Finset (Fin 0)) = 0 ∧ B (∅ : Finset (Fin 1)) = 3 ∧ B (∅ : Finset (Fin 2)) = 2 ∧
      B ({1} : Finset (Fin 2)) = 3 ∧ B ({0, 1} : Finset (Fin 3)) = 3 ∧
      B ({0, 1, 2} : Finset (Fin 4)) = 4 ∧
      ¬ (reactiveRandSimOfDolevStrongBitOT 4 2 cfg0 (fun _ => 0) C4 0 {0, 1, 2}).IsExtQueryBounded
          3 ∧
      (∃ κ, reactiveRandOfDolevStrongBitOTErr 2 cfg1 (fun _ => 1) C2 κ 1 < 1) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame π2 (dummyAdversary 2 _ _) fun _ _ => 4)
        (ucGame F2 S2) (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro cfg0 cfg1 C4 C2 π2 F2 S2 B
  have hcap := (computableInPolyTime_reactiveSFECap_unary 2
    (cfg := reactiveRandDetCfg cfg1 (fun _ => 1)) (C := C2)
    (.const 1) (.const 0) (.const 2) (.const (C2 0).code)).polynomiallyBounded
  have hneg := negligible_reactiveRandOfDolevStrongBitOTErr 2 C2 hcap (.const 1)
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    not_isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT_pred 2 cfg0 (fun _ => 0) C4
      (by decide) (by decide) (fun h => absurd h (by decide)),
    by simpa only [pow_zero, one_mul] using ((hneg 0).eventually (gt_mem_nhds zero_lt_one)).exists,
    not_ucTypedPushGame_indistinguishableWithin_four π2 F2 S2 (κ := 0) (r := ()) (C := {1})
      (q := .inr (.inl ())) (z := z) trivial (by norm_num)⟩

/-- Boundary witness: `n = 0` exactness at `(5, 3)`, reversed equal-fuel separations at `n = 1`
(`4` at `univ` vs. `6`/`7` at `∅`), `bZ = 2` `repeatPushProbeEnv` refutation at equal fuel `8`, and
honest completion at `173 < 181` (ideal `337 < 361`). -/
private example (t : ℕ) (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    let cfg0 : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let C0 : ReactiveSFECircuitFamily 0 (reactiveRandDetCfg cfg0 (fun _ => 0)) :=
      fun _ => Circuit.wiring Boolean.signature id
    let D0 := DummyDS 0
    let Z0 := pushProbeEnv (n := 0) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
      (AdvR := RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR 0))
      (.inr (.inl ()))
    let π1 := reactiveRandProtocolOfDolevStrongBitOT 1 t honestCfg1 (fun _ => 0) honestC1
    let S1 := reactiveRandSimOfDolevStrongBitOT 1 t honestCfg1 (fun _ => 0) honestC1
    let D1 := DummyDS 1
    let qS := reactiveRandOfDolevStrongBitOTOuterQ (n := 1) (.step (.startOpen 0 0 0))
    let adv Cset f := Game.advantage
      (TypedPush.exec (ucTypedPushSystem π1 D1 Cset (pushProbeEnv qS) κ) z f).eval
      (TypedPush.exec (ucTypedPushSystem honestF1 S1 Cset (pushProbeEnv qS) κ) z f).eval
    (TypedPush.exec (ucTypedPushSystem
        (reactiveRandProtocolOfDolevStrongBitOT 0 t cfg0 (fun _ => 0) C0) D0 Finset.univ Z0 κ)
        z 5).eval =
      (TypedPush.exec (ucTypedPushSystem (fReactiveRandSFE 0 cfg0 (fun _ => 0) Prod.snd).toProtocol
        (compSim (reactiveRandSimOfDolevStrongBitOT 0 t cfg0 (fun _ => 0) C0) D0)
        Finset.univ Z0 κ) z 3).eval ∧
      adv Finset.univ 4 = 1 ∧ adv ∅ 6 = 1 ∧ adv ∅ 7 = 0 ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame π1 D1 fun _ _ => 8)
        (ucTypedPushGame honestF1 S1 fun _ _ => 8) ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      173 < ucPullBridgeFuel 45 1 ∧ 337 < ucPullBridgeFuel 45 3 ∧
      (TypedPush.run (ucTypedPushSystem π1 D1 ∅
        (reactiveRandOfDolevStrongBitOTHonestEnv b₀ b₁) κ) z 173).eval = PMF.pure (some true) := by
  intro cfg0 C0 D0 Z0 π1 S1 D1 qS adv
  obtain ⟨_, _, hu⟩ := ucTypedPush_reactiveRandOfDolevStrongBitOT_univ_probe_threshold 1 t
    honestCfg1 (fun _ => 0) honestC1 honestFn1 qS κ z
  obtain ⟨_, _, hs⟩ := ucTypedPush_reactiveRandOfDolevStrongBitOT_one_startOpen_threshold t
    honestCfg1 (fun _ => 0) honestC1 honestFn1 (κ := κ) Nat.zero_lt_two z
  obtain ⟨_, hhi, _⟩ := eval_run_ucTypedPush_reactiveRandOfDolevStrongBitOT_honest_threshold t
    b₀ b₁ κ z
  dsimp only [adv, π1, S1, D1, D0, DummyDS, honestF1, qS] at hu hs hhi ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · exact eval_exec_ucTypedPush_reactiveRandOfDolevStrongBitOT_eq_of_univ 0 t cfg0 (fun _ => 0) C0
      _ Prod.snd Z0 κ z
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      (Machine.isExtQueryBounded_id _) le_rfl le_rfl
  · exact (hu 4 4 (by decide)).trans (ite_eq_left (by decide))
  · exact (hs 6 6 (by decide)).trans (ite_eq_left (by decide))
  · exact (hs 7 7 (by decide)).trans (ite_eq_right (by decide))
  · exact not_ucTypedPush_reactiveRandOfDolevStrongBitOT_indist_of_fuel_lt 1 t honestCfg1
      (fun _ => 0) honestC1 honestFn1 (κ := κ) (bZ := 2) (r := 2) (Cset := ∅) (z := z)
      (fuel₁ := fun _ _ => 8) (fuel₂ := fun _ _ => 8) (by norm_num)
      (.inl ⟨repeatPushProbeEnv_isQueryBounded _ 2 κ z, by decide, by decide⟩)
  · dsimp only [honestCfg1, honestC1]
    exact hhi 173 le_rfl

end Cslib.Crypto.Protocols.UC

end
