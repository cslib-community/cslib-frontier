/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.TypedPushRandOfEUFCMA.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.SimOne
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Statically Typed Push-Semantics (`UC.TypedPush`) Lift of `reactiveRandProtocolOfEUFCMA`

Transfers the randomized multi-round reactive `n`-party SFE protocol
`reactiveRandProtocolOfEUFCMA` and its realization of `fReactiveRandSFE` from EUF-CMA signatures,
two local `fMultiSyncNet` instances, and local bidirectional ideal bit OT `fot Bool`
(`ReactiveSFE.RandomizedOfEUFCMA`) into the statically typed three-role pull-to-push bridge
`ucTypedPushSystem` (`ucTypedPushGame`, `ucTypedPushSampled`), using the external-query budgets and
lower outer-query reduction of `ReactiveSFE.TypedPushRandOfEUFCMA.Budgets`. Pre-state budget
sharpness and initial-state fuel-timeout separations live in
`ReactiveSFE.TypedPushRandOfEUFCMA.Sharpness`.

## Model and scope

Every result is an original synchronous-barrier intermediate step (no external source endpoint is
claimed). Neither unrestricted
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
`Computational.ConcreteEmulates`, nor an OT-only or PKI-free protocol is proved.

* **Pull-bridge embedding, not native push or ITM UC:** every statement concerns
  `ucTypedPushSystem π A Cset Z κ`, wrapping pull-model components (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`). Native `PushComponent` adversaries, native `EnvComponent` environments, adaptive
  corruptions, and equivalence with the interactive Turing machine model of [Canetti2020] are
  outside scope.
* **Retained synchronous barriers and local hybrids:** fixed constant `n` and `t : ℕ` (not
  functions of `κ`), single session, static corruption `Cset : Finset (Fin n)`, and exact per-round
  fixed-length uniform tapes `BitString.uniformBits (wRand κ)` (non-dyadic distributions are not
  treated). Neither `fMultiBCWord`, nor shared broadcast transcripts, nor `fMultiSyncSigWord`, nor
  `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains. The only
  ideal subroutines are strictly local (non-global, simulator-emulated): two separate
  `fMultiSyncNet` instances (per-session round-`0` first-write-wins, rogue-key-capable PKI, `t + 1`
  rounds, independent honest `n`-party key tables, no joint-state merging, 1-bit payload caps) and
  local bidirectional `fot Bool` in nested dynamic-SID sessions per unordered pair (no OT reversal),
  with inline authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` and no `O(n²)` communication claim. Monolithic `AuthGMWNetQ.finalizeWire`,
  `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, and slot-`1` `Finset.Nonempty`-gated
  `MultiHComNetQ.abort` remain (recorded by `_of_syncBarrier`).
* **Hardness assumption:** `WordSignatureScheme.EUFCMA` (standard unrestricted-message EUF-CMA
  against uniform strict oracle-PPT forgers; [BonehShoup2023], Attack Game 13.1 and Definition 13.2,
  pp. 529–530; [GoldwasserMicaliRivest1988]) is assumed **only** in the asymptotic `Profile.execCut`
  and existential compilation theorems (marked `_of_eufCma`). All pointwise, exact-endpoint,
  `Game.IndistinguishableWithin`, hybrid-hop, closed `IsPPT`, fuel-threshold, and honest-run
  theorems hold for every `WordSignatureScheme` without `S.EUFCMA`.
* **Fuel budgets (sampling-call bounds omitted):** when `Z κ z` makes at most `bZ` external queries
  and each activation of `A κ Cset` makes at most `tA`, the real run completes by
  `ucPullBridgeFuel bZ tA` and the ideal run by
  `ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound Cset)` (`0` at `Cset = Finset.univ`,
  `3` at `n = 1, Cset = ∅`, `2` at `n ≥ 2, Cset = ∅`, and `max 3 (Cset.card + 1)` under partial
  corruption; see `TypedPushRandOfEUFCMA.Budgets` and `TypedPushRandOfEUFCMA.Sharpness` for
  subroutine-query collapse and pre-state sharpness). Total sampling-call `Machine.IsBounded` bounds
  are omitted because `multiHComSimWord` is not `@[expose]` and exports no public `IsBounded` lemma,
  and `WordSignatureScheme.keyGen` and `WordSignatureScheme.sign` carry no
  `OracleComp.IsQueryBounded` fields.
* **Pointwise, hybrid-hop, and strict-PPT layers:** pointwise bounds hold for all `n, t : ℕ`
  (including `n = 0`), arbitrary circuit families, and unbounded `A, Z`, with separate real and
  ideal fuels and no explicit finite-control runtime bounds attached to the two `multiSyncSigForger`
  forgers in `authGMWEufCmaErr`. At `Cset = ∅`, `eval_exec_multiDSWordProtocolOfEUFCMA_of_empty`
  eliminates `authGMWEufCmaErr` completely, leaving only the `pairCount n` committed-AND terms; at
  `Cset = Finset.univ` (without `hCeval` or `Cset.card ≤ t`) or `n ≤ 1`, simulation is exact. The
  `Profile.execCut` transfers (`[NeZero n]`, unary-to-unary `maxRounds`, `wState`, `wIn`, `wRand`,
  and polynomial-time circuit code; plus unary `wOut` and polynomial-time `F` for existential
  compilation) inherit `SteadyAdversaryAdmissible` (omitted in the direct dummy witness),
  `HasPolyRequestCost` (over all reply sequences), `Cset.card ≤ t ∨ Cset = Finset.univ`, and uniform
  strict-PPT auxiliary-input samplers; `Computational.ExecCap` is certified on the pull-model ideal
  execution. The support-only `ucTypedPushSampled` transfer relaxes query and fuel bounds to
  `(draw κ).eval.support`. The three steadiness-free, threshold-free, `S.EUFCMA`-free
  `IsPPT encBool` output laws transfer through equality of output distributions
  (`isPPT_typedPush_of_eq`), not a Turing machine running the push scheduler directly.
* **Honest-run and sharpness scope:** pre-state budget sharpness and the three initial-state
  fuel-timeout separations (`univ` `bZ`-query `2 * bZ + 1` vs. `4 * bZ + 1`, `n = 1, Cset = ∅`
  `startOpen` ideal `6` vs. `7` against real `5`, and corruption-gated `.abort`) live in
  `ReactiveSFE.TypedPushRandOfEUFCMA.Sharpness` (reusing `TypedPush.repeatPushProbeEnv`,
  `TypedPush.pushProbeEnv`, and `TypedPush.advantage_typedPushGame_of_eval_run_eq_pure`,
  complementing `uc-typedpush-pullbridge-fuel-sharpness`). Here `reactiveRandOfEUFCMALatchEnv`
  drives a 45-query (4 party, 41 outer network) 2-round stateful honest run of the 1-bit latch
  `(st, x) ↦ (x, st)` at `n = 1, Cset = ∅, wRand = 0, κ = 0` (all `S, t, b₀, b₁, z`), proving exact
  real threshold `172` vs. `173` (below `181`) and ideal completion from `337` on (below `361`);
  because `pairCount 1 = 0` and `wRand = 0`, it does not exercise pairwise bit-OT traffic, AND-gate
  sacrifice, multi-party Dolev–Strong relay, or nontrivial random-tape XORing.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandOfEUFCMALatchCfg`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfEUFCMALatchCircuit`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfEUFCMALatchEnv`: parameters, zero-gate 1-bit latch
  transition circuit, and 45-query single-party 2-round stateful honest environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_eq_of_univ`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_concrete_bound_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_exact_indist_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_empty_or_univ_indist_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_hybrid_hop_of_syncBarrier`:
  full-corruption exactness, concrete pointwise two-forger EUF-CMA and exact-endpoint bounds,
  unconditional `Game.IndistinguishableWithin` transfers, and modular coin-sharing hybrid hop.
* `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_execCut_of_syncBarrier_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_dummy_of_syncBarrier_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.ucTypedPush_reactiveRandOfEUFCMA_sampled_of_syncBarrier_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_dummy_of_cost`,
  `Cslib.Crypto.Protocols.UC.exists_ucTypedPush_reactiveRandSFEOfEUFCMA_of_syncBarrier_of_eufCma`:
  `Profile.execCut` (admissible, direct dummy, and support-only `ucTypedPushSampled`) transfers,
  steadiness-free `IsPPT encBool` output laws, and end-to-end existential compilation.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveRandOfEUFCMALatchEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_reactiveRandOfEUFCMA_latch_honest`,
  `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_reactiveRandOfEUFCMA_latch_threshold`: call
  budget, pull-model 2-round stateful completeness, and exact real-side fuel threshold.

All results are original to this library; no cited source states them.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Attack Game
  13.1 and Definition 13.2, pp. 529–530: `WordSignatureScheme.EUFCMA` definition.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  signature-based broadcast context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  sharing context.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete pointwise, `Game.IndistinguishableWithin`, and hybrid-hop transfers -/

section Pointwise

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {AdvQ AdvR : Type}

private theorem isExtQueryBounded_compSim_reactiveRandOfEUFCMA
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR}
    {κ tA : ℕ} {Cset : Finset (Fin n)} (hA : (A κ Cset).IsExtQueryBounded tA) :
    ((compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) κ Cset).IsExtQueryBounded
      (tA * reactiveRandSimOfEUFCMAExtBound Cset) :=
  hA.comp (isExtQueryBounded_reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset)

private theorem eval_exec_reactiveRandOfEUFCMA_ideal_eq_authGMW {F : ℕ × List Bool → List Bool}
    (κ : ℕ) (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR n))) (z : List Bool) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    (UC.exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (reactiveRandSimOfEUFCMA S n t cfg wRand C) Cset Z κ z).eval =
      (UC.exec (fAuthGMWWord n cap).toProtocol
        (compSim (authGMWWordSimOfBCBitOT n cap)
          (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap))) Cset
        (absorbHybrid Cset (reactiveSFEHybrid n detCfg C)
          (absorbHybrid Cset (reactiveRandHybrid n wRand) Z)) κ z).eval := by
  rw [reactiveRandSimOfEUFCMA, exec_fullCorruptionSim_of_ne _ _ _ hC, exec_compSim,
    ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F hC, reactiveRandProtocol,
    ← exec_eq_exec_dummy, eval_exec_compose_hybridSim, reactiveSFESimOfEUFCMA,
    ← eval_exec_reactiveSFE_compSim_eq n _ C κ hCeval, reactiveSFEProtocol,
    eval_exec_compose_hybridSim]

variable (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
  (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR)

private theorem advantage_reactiveRandOfEUFCMA_empty_le {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    let cap := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C
    advantage (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) * ((mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  intro cap
  by_cases huniv : (∅ : Finset (Fin n)) = Finset.univ
  · rw [huniv, advantage, eval_exec_reactiveRandOfEUFCMA_eq_of_univ, Game.advantage_self]
    exact zero_le
  · have hds (bcCap msgCap : ℕ → ℕ) (E) :
        advantage (DolevStrong.multiDSWordProtocolOfEUFCMA S n t bcCap msgCap)
          (fMultiBCWord n bcCap msgCap).toProtocol (dummyAdversary n _ _)
          (DolevStrong.multiDSWordSimOfEUFCMA S n t bcCap msgCap) ∅ E κ z ≤ 0 := by
      have he := DolevStrong.eval_exec_multiDSWordProtocolOfEUFCMA_of_empty S t bcCap msgCap
        (dummyAdversary n _ _) E κ z
      rw [exec_compSim, absorbAdversary_dummy] at he
      rw [advantage, he, Game.advantage_self]
    have hmh (c : ℕ → ℕ) (E) :
        advantage (multiHComWordProtocolOfEUFCMA S n t c) (multiHComWordProtocolOfBCBitOT n c)
          (dummyAdversary n _ _) (hetMultiHybridSim (multiHComWordSlotSimsOfEUFCMA S n t c))
          ∅ E κ z ≤ 0 := by
      refine (advantage_composeHetFamily_le_sum _ _ _ _ ∅ E κ z).trans ?_
      rw [Fin.sum_univ_succ]
      exact (add_le_add (hds _ _ _) (Finset.sum_le_sum fun _ _ =>
        (Game.advantage_self _).le)).trans_eq (by simp)
    have hbc (E) :
        advantage (authGMWWordProtocolOfEUFCMA S n t cap) (authGMWWordProtocolOfBCBitOT n cap)
          (dummyAdversary n _ _) (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap))
          ∅ E κ z ≤ 0 := by
      refine (advantage_composeHetFamily_le_sum _ _ _ _ ∅ E κ z).trans ?_
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      exact (add_le_add (hds _ _ _) (add_le_add (hmh _ _) (Finset.sum_le_sum fun _ _ =>
        (Game.advantage_self _).le))).trans_eq (by simp)
    let detCfg := reactiveRandDetCfg cfg wRand
    let E := absorbHybrid (∅ : Finset (Fin n)) (reactiveRandHybrid n wRand)
      (absorbAdversary ∅ A Z)
    let Z' := absorbHybrid (∅ : Finset (Fin n)) (reactiveSFEHybrid n detCfg C) E
    let B := hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) (authGMWWordSlotSimsOfEUFCMA S n t cap)
    have hred : advantage (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
          (fReactiveRandSFE n cfg wRand F).toProtocol A
          (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) ∅ Z κ z =
        advantage (authGMWWordProtocolOfEUFCMA S n t cap) (fAuthGMWWord n cap).toProtocol
          (dummyAdversary n _ _) (compSim (authGMWWordSimOfBCBitOT n cap) B) ∅ Z' κ z := by
      rw [advantage, advantage, exec_eq_exec_dummy, reactiveRandProtocolOfEUFCMA,
        exec_compose_dummy, reactiveSFEProtocolOfEUFCMA, exec_compose_dummy, exec_compSim,
        eval_exec_reactiveRandOfEUFCMA_ideal_eq_authGMW S t cfg wRand C κ hCeval huniv]
    exact hred.trans_le ((advantage_triangle _ (authGMWWordProtocolOfBCBitOT n cap) _ _ B _ ∅ Z' κ
      z).trans ((add_le_add (hbc Z')
        (advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ cap B (.inl rfl) Z' κ z))
          |>.trans_eq (zero_add _)))

private theorem eval_exec_reactiveRandOfEUFCMA_eq_of_le_one (hn : n ≤ 1)
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (UC.exec (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ z).eval =
      (UC.exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z).eval := by
  rcases Cset.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have hp : pairCount n = 0 := by rcases n with _ | _ | _ <;> first | decide | omega
    rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
    exact (advantage_reactiveRandOfEUFCMA_empty_le S t cfg wRand C A κ hCeval Z z).trans_eq
      (by simp [hp])
  · exact (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = i) ▸ hi) ▸
      eval_exec_reactiveRandOfEUFCMA_eq_of_univ S n t cfg wRand C F A Z κ z

/-- Exact `UC.TypedPush` simulation of `reactiveRandProtocolOfEUFCMA` under full corruption
(`Finset.univ`) for every `WordSignatureScheme` (no `S.EUFCMA`, `hCeval`, or `Cset.card ≤ t`), every
`n, t : ℕ` (including `n = 0`), and arbitrary `F, A, Z`: once `fuel₁ ≥ ucPullBridgeFuel bZ tA` and
`fuel₂ ≥ ucPullBridgeFuel bZ 0`, both runs have zero timeout probability and identical output
distributions. -/
theorem eval_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_eq_of_univ
    (F : ℕ × List Bool → List Bool)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Finset.univ).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ 0 ≤ fuel₂) :
    let real := ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
      A Finset.univ Z κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Finset.univ Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧ (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval := by
  have hS : ((compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) κ
      Finset.univ).IsExtQueryBounded 0 := by
    simpa [reactiveRandSimOfEUFCMAExtBound] using
      isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C hA
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Finset.univ Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Finset.univ Z κ z hZ hS hfuel₂, ?_⟩
  rw [eval_exec_ucTypedPushSystem _ A Finset.univ Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ _ Finset.univ Z κ z hZ hS hfuel₂]
  exact eval_exec_reactiveRandOfEUFCMA_eq_of_univ S n t cfg wRand C F A Z κ z

/-- Synchronous-barrier intermediate step (no `S.EUFCMA`; retains `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over local `fot Bool` and two separate local
`fMultiSyncNet` instances; not ITM UC [Canetti2020]): concrete `UC.TypedPush` transfer for every
`n, t : ℕ` (including `n = 0`), arbitrary `C`, unbounded `A, Z`, and
`Cset.card ≤ t ∨ Cset = Finset.univ`. At separate sufficient fuels `fuel₁` and `fuel₂`, both runs
have zero timeout probability, and their advantage satisfies the split and call-indexed two-forger
`authGMWEufCmaErr` bounds (private coins uncharged), drops its statistical term to
`authGMWOfBitOTBaseErr` when `Cset` is downward closed, drops `authGMWEufCmaErr` completely at
`Cset = ∅`, and vanishes with equal output distributions when `Cset = Finset.univ` or `n ≤ 1`. -/
theorem ucTypedPush_reactiveRandOfEUFCMA_concrete_bound_of_syncBarrier
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel₂) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    let B := hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)
    let Z' := absorbHybrid Cset (reactiveSFEHybrid n detCfg C)
      (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z))
    let real := ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ
    (TypedPush.run real z fuel₁).eval none = 0 ∧
      (TypedPush.run ideal z fuel₂).eval none = 0 ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        authGMWEufCmaErr S t cap Cset Z' κ z +
          advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
            B (compSim (authGMWWordSimOfBCBitOT n cap) B) Cset Z' κ z ∧
      Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
        authGMWEufCmaErr S t cap Cset Z' κ z +
          authGMWOfBCBitOTErr n cap κ
            (2 * ((reactiveSFEHybridBudget n detCfg C κ + 1) * (max tA 1 * bZ))) ∧
      ((∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset) →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          authGMWEufCmaErr S t cap Cset Z' κ z + authGMWOfBitOTBaseErr n cap κ) ∧
      (Cset = ∅ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval ≤
          (pairCount n : ℝ≥0) * ((mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)) ∧
      (Cset = Finset.univ ∨ n ≤ 1 →
        (TypedPush.exec real z fuel₁).eval = (TypedPush.exec ideal z fuel₂).eval) := by
  intro detCfg cap B Z' real ideal
  have hS := isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C hA
  have hr := eval_exec_ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
    A Cset Z κ z hZ hA hfuel₁
  have hi := eval_exec_ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
    (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z hZ hS hfuel₂
  have hadd := advantage_reactiveRandOfEUFCMA_compSim_le_eufCma_add S t cfg wRand C κ hCeval
    hCset A Z z
  refine ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ hS hfuel₂, ?_, ?_, fun hdn => ?_,
    fun hE => ?_, fun h0 => ?_⟩
  · rw [hr, hi]
    exact hadd
  · rw [hr, hi]
    exact advantage_reactiveRandOfEUFCMA_compSim_le_eufCma S t cfg wRand C κ hCeval hCset A Z z
      (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)
  · rw [hr, hi]
    exact hadd.trans (add_le_add_right
      (advantage_authGMWWordOfBCBitOT_compSim_le_of_exact cap B hdn Z' κ z) _)
  · subst hE
    rw [hr, hi]
    exact advantage_reactiveRandOfEUFCMA_empty_le S t cfg wRand C A κ hCeval Z z
  · rw [hr, hi]
    exact h0.elim
      (fun hu => hu ▸ eval_exec_reactiveRandOfEUFCMA_eq_of_univ S n t cfg wRand C F A Z κ z)
      (fun hn => eval_exec_reactiveRandOfEUFCMA_eq_of_le_one S t cfg wRand C A hn κ hCeval Cset Z z)

/-- Unconditional zero-error `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` on the
exact-simulation regime (`test.corrupted = Finset.univ ∨ n ≤ 1`), for every `S` (no `S.EUFCMA`),
requiring `hCeval` only when `test.corrupted ≠ Finset.univ` (synchronous-barrier step). -/
theorem ucTypedPush_reactiveRandOfEUFCMA_exact_indist_of_syncBarrier
    {F : ℕ × List Bool → List Bool} {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted = Finset.univ ∨
        (n ≤ 1 ∧ ∀ x j, (C κ).eval Boolean.interpretation x j =
          (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A fuel₁)
      (ucTypedPushGame (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) fuel₂)
      Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      have heq : ucGame (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A test κ =
          ucGame (fReactiveRandSFE n cfg wRand F).toProtocol
            (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) test κ := by
        rcases (hsuff κ r test hw).1 with hu | ⟨hn, hCev⟩
        · dsimp only [ucGame]
          rw [hu]
          exact eval_exec_reactiveRandOfEUFCMA_eq_of_univ S n t cfg wRand C F A test.env κ test.aux
        · exact eval_exec_reactiveRandOfEUFCMA_eq_of_le_one S t cfg wRand C A hn κ hCev
            test.corrupted test.env test.aux
      rw [heq, Game.advantage_self])
    (fun κ r test hw => let ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => let ⟨_, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C hA, hf₂⟩)

/-- Unconditional `Game.IndistinguishableWithin` transfer into `ucTypedPushGame` for all-honest and
all-corrupt tests (`test.corrupted = ∅ ∨ test.corrupted = Finset.univ`), for every `S` (no
`S.EUFCMA` and no `authGMWEufCmaErr` term), leaving only the `pairCount n` committed-AND soundness
terms (synchronous-barrier step). -/
theorem ucTypedPush_reactiveRandOfEUFCMA_empty_or_univ_indist_of_syncBarrier
    {F : ℕ × List Bool → List Bool} {Resource : Type*}
    {Within : ℕ → Resource → UCTest n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR → Prop}
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      (test.corrupted = Finset.univ ∨
        (test.corrupted = ∅ ∧ ∀ x j, (C κ).eval Boolean.interpretation x j =
          (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)) ∧
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ test.aux ∧
        ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound test.corrupted) ≤
          fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A fuel₁)
      (ucTypedPushGame (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) fuel₂)
      Within (fun κ _ => (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) κ :
          ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ r test hw => by
      rcases (hsuff κ r test hw).1 with hu | ⟨hE, hCev⟩
      · dsimp only [ucGame]
        rw [hu, eval_exec_reactiveRandOfEUFCMA_eq_of_univ, Game.advantage_self]
        exact zero_le
      · dsimp only [ucGame]
        rw [hE]
        exact advantage_reactiveRandOfEUFCMA_empty_le S t cfg wRand C A κ hCev test.env test.aux)
    (fun κ r test hw => let ⟨_, bZ, tA, hZ, hA, hf₁, _⟩ := hsuff κ r test hw
      ⟨bZ, tA, hZ, hA, hf₁⟩)
    (fun κ r test hw => let ⟨_, bZ, _, hZ, hA, _, hf₂⟩ := hsuff κ r test hw
      ⟨bZ, _, hZ, isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C hA, hf₂⟩)

/-- **Modular coin-sharing hybrid-hop transfer** (synchronous-barrier step, no `S.EUFCMA`):
whenever `Cset ≠ Finset.univ` and `Cset.card ≤ t`, factoring `reactiveRandProtocolOfEUFCMA` through
`reactiveRandProtocol` uses the same ideal fuel threshold
`ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound Cset)` for both the middle and ideal
runs. Because `reactiveRandHybrid` sends at most `1` external query per activation (private coins
uncharged), the first hop keeps the call count `max tA 1 * bZ` verbatim, and the second
(coin-sharing) hop to `fReactiveRandSFE` is exact. -/
theorem ucTypedPush_reactiveRandOfEUFCMA_hybrid_hop_of_syncBarrier
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) (ht : Cset.card ≤ t)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel₂) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    let midSim := hybridSim (reactiveSFESimOfEUFCMA S n t detCfg C)
    let real := ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ
    let mid := ucTypedPushSystem (reactiveRandProtocol n cfg wRand F) (compSim midSim A) Cset Z κ
    let ideal := ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ
    Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec mid z fuel₂).eval ≤
        authGMWEufCmaErr S t cap Cset
          (absorbHybrid Cset (reactiveSFEHybrid n detCfg C)
            (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z))) κ z +
          authGMWOfBCBitOTErr n cap κ
            (2 * ((reactiveSFEHybridBudget n detCfg C κ + 1) * (max tA 1 * bZ))) ∧
      (TypedPush.exec mid z fuel₂).eval = (TypedPush.exec ideal z fuel₂).eval := by
  intro detCfg cap midSim real mid ideal
  have hM : ((compSim midSim A) κ Cset).IsExtQueryBounded
      (tA * reactiveRandSimOfEUFCMAExtBound Cset) :=
    hA.comp (isExtQueryBounded_reactiveRandOfEUFCMA_midSim S t cfg wRand C κ hC)
  have hS := isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C hA
  rw [eval_exec_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ (compSim midSim A) Cset Z κ z hZ hM hfuel₂,
    eval_exec_ucTypedPushSystem _ _ Cset Z κ z hZ hS hfuel₂]
  have hmid : (UC.exec (reactiveRandProtocol n cfg wRand F) (compSim midSim A) Cset Z κ z).eval =
      (UC.exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z).eval := by
    rw [exec_compSim, exec_compSim, reactiveRandSimOfEUFCMA, exec_fullCorruptionSim_of_ne _ _ _ hC,
      exec_compSim, ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F hC, ← exec_eq_exec_dummy]
  refine ⟨?_, hmid⟩
  rw [hmid]
  exact advantage_reactiveRandOfEUFCMA_compSim_le_eufCma S t cfg wRand C κ hCeval (.inl ht) A Z z
    (Machine.isExtQueryBounded_link (Machine.isExtQueryBounded_liftRight _ hA) hZ)

end Pointwise

/-! ### Asymptotic `Profile.execCut` transfers, closed `IsPPT` laws, and compilation -/

section Efficient

variable {n : ℕ} [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR}

include hR hwS hwI hwR hC

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (retaining
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over local
bidirectional `fot Bool` and two separate local `fMultiSyncNet` instances; fixed `n ≥ 1` and `t`,
`Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible` adversaries, `HasPolyRequestCost`
environments; neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC
[Canetti2020]): lifts `reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma`
into `ucTypedPushSystem` with separate real and ideal fuel schedules, preserving
`reactiveRandExecCutTarget` eligibility and pull-model `Computational.ExecCap` test carry. -/
theorem ucTypedPush_reactiveRandOfEUFCMA_execCut_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} {t : ℕ}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (eufCma : S.EUFCMA) (hA : (reactiveRandOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    let Sim := compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A
    (reactiveRandExecCutTarget n cfg wRand F ctl).Eligible ctl Sim ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR),
        (reactiveRandOfEUFCMAThresholdSource n t ctl).Tests (reactiveSFEPartyPort n) ctl A Cset Z →
        (reactiveRandExecCutTarget n cfg wRand F ctl).Tests
            (reactiveSFEPartyPort n) ctl Sim Cset Z ∧
          ∀ {bZ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z)
              (tA κ * reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ)
                z (fuel₁ κ z))
              (fun κ z => TypedPush.exec
                (ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol Sim Cset Z κ)
                z (fuel₂ κ z)) := by
  have w := reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma n C hR hwS hwI
    hwR hC hCeval ctl eufCma hA
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hAq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq hAq
    (fun κ => isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C (hAq κ)) hf₁ hf₂

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (same model boundary as
`ucTypedPush_reactiveRandOfEUFCMA_execCut_of_syncBarrier_of_eufCma`, with no
`SteadyAdversaryAdmissible` premise; not ITM UC [Canetti2020]): direct `dummyAdversary` lift pairing
`dummyAdversary` with `reactiveRandSimOfEUFCMA S n t cfg wRand C` in `ucTypedPushSystem` at
separate real (`ucPullBridgeFuel (bZ κ z) 1`) and ideal
(`ucPullBridgeFuel (bZ κ z) (reactiveRandSimOfEUFCMAExtBound Cset)`) fuel schedules. -/
theorem ucTypedPush_reactiveRandOfEUFCMA_dummy_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (t : ℕ)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (eufCma : S.EUFCMA) :
    let port := reactiveRandOfEUFCMARealNetPort n
    let Sim := reactiveRandSimOfEUFCMA S n t cfg wRand C
    (reactiveRandExecCutTarget n cfg wRand F port).Eligible port Sim ∧
      ∀ (Cset : Finset (Fin n))
        (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
          (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n))
          (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR n))),
        (reactiveRandOfEUFCMAThresholdSource n t port).Tests (reactiveSFEPartyPort n) port
          (dummyAdversary n _ _) Cset Z →
        (reactiveRandExecCutTarget n cfg wRand F port).Tests
            (reactiveSFEPartyPort n) port Sim Cset Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => TypedPush.exec (ucTypedPushSystem
                (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) (dummyAdversary n _ _) Cset Z κ)
                z (fuel₁ κ z))
              (fun κ z => TypedPush.exec (ucTypedPushSystem
                (fReactiveRandSFE n cfg wRand F).toProtocol Sim Cset Z κ) z (fuel₂ κ z)) := by
  have w := reactiveRandOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma n t C hR hwS hwI
    hwR hC hCeval eufCma
  refine ⟨w.eligible, fun Cset Z hZ => ⟨w.carry Cset Z hZ, fun hZq hf₁ hf₂ => ?_⟩⟩
  exact typedPush_of_close_two_fuel (w.close Cset Z hZ) hZq
    (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => isExtQueryBounded_reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset) hf₁ hf₂

/-- Support-only `ucTypedPushSampled` `Profile.execCut` transfer under `S.EUFCMA` (same
synchronous-barrier model boundary as
`ucTypedPush_reactiveRandOfEUFCMA_execCut_of_syncBarrier_of_eufCma`; not ITM UC
[Canetti2020]): for a fixed uniform strict-PPT auxiliary-input sampler `draw`, requires environment
query and separate fuel bounds only on `(draw κ).eval.support`. -/
theorem ucTypedPush_reactiveRandOfEUFCMA_sampled_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} {t : ℕ}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (eufCma : S.EUFCMA) (hA : (reactiveRandOfEUFCMAThresholdSource n t ctl).Eligible ctl A)
    {Cset : Finset (Fin n)} {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (reactiveRandOfEUFCMAThresholdSource n t ctl).Tests (reactiveSFEPartyPort n) ctl A Cset Z)
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ, ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ, ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ, ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ κ z) (tA κ * reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel₂ κ z) :
    Negligible (fun κ => Game.advantage
      (ucTypedPushSampled (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z fuel₁ draw κ)
      (ucTypedPushSampled (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z fuel₂ draw κ)) := by
  have w := reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma n C hR hwS hwI
    hwR hC hCeval ctl eufCma hA
  refine negligible_of_le (w.close Cset Z hZ draw hdraw) fun κ => le_of_eq ?_
  rw [ucTypedPushSampled_eq_sampled _ A Cset Z fuel₁ draw (hAq κ)
      (fun z hz => ⟨bZ κ z, hZq κ z hz, hfuel₁ κ z hz⟩),
    ucTypedPushSampled_eq_sampled _ _ Cset Z fuel₂ draw
      (isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C (hAq κ))
      (fun z hz => ⟨bZ κ z, hZq κ z hz, hfuel₂ κ z hz⟩)]

/-- Steadiness-free, `S.EUFCMA`-free, threshold-free strict-PPT output law of the real
`ucTypedPushSystem` execution of `reactiveRandProtocolOfEUFCMA` at sufficient real-only fuel,
transferred from `isPPT_real_exec_reactiveRandOfEUFCMA_of_cost` through equality of output
distributions (not a Turing machine executing the push scheduler directly). -/
theorem isPPT_real_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost
    (S : WordSignatureScheme) (t : ℕ) (hA : A.IsPPT (reactiveRandOfEUFCMARealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfEUFCMARealNetPort n) ctl A)
    (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ)
      z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_reactiveRandOfEUFCMA_of_cost S n t C hR hwS hwI hwR hC hA hcostA Cset hZ
      hcostZ) hZq hAq hfuel

/-- Steadiness-free, `S.EUFCMA`-free, threshold-free strict-PPT output law of the ideal
`ucTypedPushSystem` execution of `fReactiveRandSFE` with
`compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A` at sufficient ideal-only fuel (no `hCeval`
or separate `wOut` premise), transferred from `isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost`
through equality of output distributions (not a Turing machine executing the push scheduler
directly). -/
theorem isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost
    (S : WordSignatureScheme) (t : ℕ) (hA : A.IsPPT (reactiveRandOfEUFCMARealNetPort n) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveRandOfEUFCMARealNetPort n) ctl A)
    (Cset : Finset (Fin n)) (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ Cset).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z,
      ucPullBridgeFuel (bZ κ z) (tA κ * reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ) z (fuel κ z)) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost S n t C hR hwS hwI hwR hC hA hcostA Cset hF hZ
      hcostZ) hZq
    (fun κ => isExtQueryBounded_compSim_reactiveRandOfEUFCMA S t cfg wRand C (hAq κ)) hfuel

/-- Direct `S.EUFCMA`-free, threshold-free strict-PPT output law of the ideal `ucTypedPushSystem`
execution of `fReactiveRandSFE` with `reactiveRandSimOfEUFCMA S n t cfg wRand C` (without
`compSim`, `hCeval`, or a separate `wOut` premise) at sufficient ideal-only fuel, transferred
through equality of output distributions. -/
theorem isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_dummy_of_cost
    (S : WordSignatureScheme) (t : ℕ) (Cset : Finset (Fin n))
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR n))}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) (reactiveRandOfEUFCMARealNetPort n))
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) (reactiveRandOfEUFCMARealNetPort n) Z)
    {bZ fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec
      (ucTypedPushSystem (fReactiveRandSFE n cfg wRand F).toProtocol
        (reactiveRandSimOfEUFCMA S n t cfg wRand C) Cset Z κ) z (fuel κ z)) := by
  obtain ⟨hD, hst⟩ := reactiveRandOfEUFCMAThresholdSource_eligible_dummy n t
  refine isPPT_typedPush_of_eq ((isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost S n t C hR hwS hwI
    hwR hC hD hst.requestCostBounded Cset hF hZ hcostZ).congr fun _ _ => by
      rw [exec_compSim, absorbAdversary_dummy]) hZq
    (fun κ => isExtQueryBounded_reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset) hfuel

end Efficient

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (same model
boundary as `exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma`, lifted to the
pull-embedded `ucTypedPushSystem`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): compiles
`reactiveRandDetF n cfg wRand F` once to a uniform transition-circuit family `C` (before `ctl`, `A`,
`Cset`, `Z`, fuel schedules, and auxiliary-input samplers) yielding `Protocol.IsPPT`,
`reactiveRandExecCutTarget` eligibility and pull-model `ExecCap` test carry, `Computational.Close`,
and both closed `IsPPT encBool` output laws on `ucTypedPushSystem` at any separate sufficient fuel
schedules. -/
theorem exists_ucTypedPush_reactiveRandSFEOfEUFCMA_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) (eufCma : S.EUFCMA) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      (reactiveRandProtocolOfEUFCMA S n t cfg wRand C).IsPPT
        (reactiveSFEPartyPort n) (reactiveRandOfEUFCMANetPort n) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) A,
        (reactiveRandOfEUFCMAThresholdSource n t ctl).Eligible ctl A →
        let Sim := compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A
        (reactiveRandExecCutTarget n cfg wRand F ctl).Eligible ctl Sim ∧
          ∀ Cset Z, (reactiveRandOfEUFCMAThresholdSource n t ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            (reactiveRandExecCutTarget n cfg wRand F ctl).Tests
                (reactiveSFEPartyPort n) ctl Sim Cset Z ∧
              ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
                (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
                (∀ κ, (A κ Cset).IsExtQueryBounded (tA κ)) →
                (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
                (∀ κ z, ucPullBridgeFuel (bZ κ z)
                  (tA κ * reactiveRandSimOfEUFCMAExtBound Cset) ≤ fuel₂ κ z) →
                let rE κ z := TypedPush.exec (ucTypedPushSystem
                  (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ) z (fuel₁ κ z)
                let iE κ z := TypedPush.exec (ucTypedPushSystem
                  (fReactiveRandSFE n cfg wRand F).toProtocol Sim Cset Z κ) z (fuel₂ κ z)
                Computational.Close rE iE ∧ IsPPT encBool rE ∧ IsPPT encBool iE := by
  obtain ⟨C, hcode, hCeval, hπ, _, _⟩ :=
    exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma n t hR hwS hwI hwR hwO hF
      eufCma
  refine ⟨C, hcode, hCeval, hπ, fun ctl A hA => ?_⟩
  obtain ⟨helig, htests⟩ :=
    ucTypedPush_reactiveRandOfEUFCMA_execCut_of_syncBarrier_of_eufCma C hR hwS hwI hwR
      hcode hCeval eufCma hA
  refine ⟨helig, fun Cset Z hZ => ?_⟩
  obtain ⟨hcarry, hcl⟩ := htests Cset Z hZ
  rcases hA with ⟨hAppt, hAst⟩
  rcases hZ with ⟨hZppt, hZcost, _⟩
  exact ⟨hcarry, fun hZq hAq hf₁ hf₂ => ⟨hcl hZq hAq hf₁ hf₂,
    isPPT_real_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost C hR hwS hwI hwR hcode S t hAppt
      hAst.requestCostBounded Cset hZppt hZcost hZq hAq hf₁,
    isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost C hR hwS hwI hwR hcode S t hAppt
      hAst.requestCostBounded Cset hF hZppt hZcost hZq hAq hf₂⟩⟩

/-! ### Single-party 2-round stateful latch honest completion and exact fuel threshold -/

/-- Parameters of the single-party 2-round 1-bit stateful latch witness (`maxRounds = 2`,
`wState = wIn = wOut = 1`). -/
@[expose] def reactiveRandOfEUFCMALatchCfg : ReactiveSFEParams :=
  ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- Zero-gate 1-bit latch transition circuit `(st, x) ↦ (x, st)` for
`reactiveRandOfEUFCMALatchCfg` with empty random tape `wRand = fun _ => 0`. -/
@[expose] def reactiveRandOfEUFCMALatchCircuit :
    ReactiveSFECircuitFamily 1 (reactiveRandDetCfg reactiveRandOfEUFCMALatchCfg (fun _ => 0)) :=
  fun _ => Circuit.wiring Boolean.signature fun i =>
    ⟨1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le 1 i.val) (Nat.lt_succ_self 1)⟩

private def latchSched0 : List (AuthGMWNetQ 1) :=
  let g w o : List (AuthGMWNetQ 1) := [.startWire 0 w (.gate o), .finalizeWire w (.gate o)]
  [.initZero 0] ++ g 0 (.const false) ++ [.startWire 0 1 (.input 0), .finishInputShare 0 1,
    .finalizeWire 1 (.input 0)] ++ g 2 (.const false) ++ g 3 (.xor 2 0) ++ g 4 (.xor 3 1) ++
    g 5 (.xor 4 4) ++ g 6 (.xor 1 5) ++ g 7 (.xor 0 5) ++
    [.startOpen 0 5 0, .finalizeOpen 5 0, .startOpen 0 7 0, .finalizeOpen 7 0]

private def latchSched1 : List (AuthGMWNetQ 1) :=
  let g w o : List (AuthGMWNetQ 1) := [.startWire 0 w (.gate o), .finalizeWire w (.gate o)]
  g 8 (.xor 6 5) ++ [.startWire 0 9 (.input 0), .finishInputShare 0 9,
    .finalizeWire 9 (.input 0)] ++ g 10 (.xor 5 5) ++ g 11 (.xor 10 8) ++ g 12 (.xor 11 9) ++
    g 13 (.xor 12 12) ++ g 15 (.xor 8 13) ++
    [.startOpen 0 13 0, .finalizeOpen 13 0, .startOpen 0 15 0, .finalizeOpen 15 0]

/-- Honest 45-query single-party environment (4 party queries, 41 outer network queries, 0 private
coins) driving two rounds of the 1-bit latch `(st, x) ↦ (x, st)` (`n = 1`, `wRand = 0`): submits
`[b₀]` in round `0`, schedules round `0` (22 outer queries), polls round `0`, submits `[b₁]` in
round `1`, schedules round `1` (19 outer queries, skipping unused next-state wire `14`), polls round
`1`, and accepts iff round `0` returned `some (.output [false])` and round `1` returned
`some (.output [b₀])`. -/
@[expose] def reactiveRandOfEUFCMALatchEnv (b₀ b₁ : Bool) :
    Environment 1 ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ 1 ReactiveSFEInput (ReactiveRandOfEUFCMANetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR 1)) := fun _ _ =>
  let g w o : List (AuthGMWNetQ 1) := [.startWire 0 w (.gate o), .finalizeWire w (.gate o)]
  let runL (l : List (AuthGMWNetQ 1)) k :=
    l.foldr (fun q acc => queryAdv (reactiveRandOfEUFCMAOuterQ (.step q)) >>= fun _ => acc) k
  queryParty (0 : Fin 1) (.input 0 [b₀]) >>= fun _ =>
    runL ([.initZero 0] ++ g 0 (.const false) ++ [.startWire 0 1 (.input 0), .finishInputShare 0 1,
      .finalizeWire 1 (.input 0)] ++ g 2 (.const false) ++ g 3 (.xor 2 0) ++ g 4 (.xor 3 1) ++
      g 5 (.xor 4 4) ++ g 6 (.xor 1 5) ++ g 7 (.xor 0 5) ++
      [.startOpen 0 5 0, .finalizeOpen 5 0, .startOpen 0 7 0, .finalizeOpen 7 0]) <|
    queryParty (0 : Fin 1) (.query 0) >>= fun o₀ =>
    queryParty (0 : Fin 1) (.input 1 [b₁]) >>= fun _ =>
    runL (g 8 (.xor 6 5) ++ [.startWire 0 9 (.input 0), .finishInputShare 0 9,
      .finalizeWire 9 (.input 0)] ++ g 10 (.xor 5 5) ++ g 11 (.xor 10 8) ++ g 12 (.xor 11 9) ++
      g 13 (.xor 12 12) ++ g 15 (.xor 8 13) ++
      [.startOpen 0 13 0, .finalizeOpen 13 0, .startOpen 0 15 0, .finalizeOpen 15 0]) <|
    queryParty (0 : Fin 1) (.query 1) >>= fun o₁ =>
    pure (match o₀, o₁ with
      | some (.output [false]), some (.output [y]) => y == b₀
      | _, _ => false)

private abbrev LatchSpec := execSpec 1 ReactiveSFEInput (SFEOutput (List Bool))
  (RoutedNetQ 1 ReactiveSFEInput (ReactiveRandOfEUFCMANetQ 1))
  (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR 1))

private abbrev latchFold (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp LatchSpec Bool) :
    ProbOracleComp LatchSpec Bool :=
  l.foldr (fun q acc => queryAdv (reactiveRandOfEUFCMAOuterQ (.step q)) >>= fun _ => acc) k

private theorem isCostBounded_latchEnv (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) (cS cP cA : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (reactiveRandOfEUFCMALatchEnv b₀ b₁ κ z) (4 * cP + 41 * cA) := by
  let cost := Sum.elim (fun _ : ℕ => cS) (Sum.elim (fun _ : Fin 1 × ReactiveSFEInput => cP)
    (fun _ : RoutedNetQ 1 ReactiveSFEInput (ReactiveRandOfEUFCMANetQ 1) => cA))
  have hP (x : ReactiveSFEInput) {k : _ → ProbOracleComp LatchSpec Bool} {m : ℕ}
      (hk : ∀ o, OracleComp.IsCostBounded cost (k o) m) :
      OracleComp.IsCostBounded cost (queryParty (0 : Fin 1) x >>= k) (cP + m) :=
    (OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (Sum.inl (0, x)))).bind hk
  have hL (l : List (AuthGMWNetQ 1)) {k : ProbOracleComp LatchSpec Bool} {m : ℕ}
      (hk : OracleComp.IsCostBounded cost k m) :
      OracleComp.IsCostBounded cost (latchFold l k) (l.length * cA + m) := by
    induction l with
    | nil => simpa using hk
    | cons q l ih =>
      refine ((OracleComp.IsCostBounded.query (cost := cost)
        (Sum.inr (Sum.inr (reactiveRandOfEUFCMAOuterQ (.step q))))).bind fun _ => ih).mono ?_
      simp only [cost, Sum.elim_inr, List.length_cons, Nat.succ_mul]
      omega
  refine (hP (.input 0 [b₀]) fun _ => hL latchSched0 (hP (.query 0) fun _ =>
    hP (.input 1 [b₁]) fun _ => hL latchSched1 (hP (.query 1) fun _ => .pure _ 0))).mono ?_
  change cP + (22 * cA + (cP + (cP + (19 * cA + (cP + 0))))) ≤ 4 * cP + 41 * cA
  omega

/-- `reactiveRandOfEUFCMALatchEnv b₀ b₁` makes at most `45` total calls (and draws no private
coins). -/
theorem isQueryBounded_reactiveRandOfEUFCMALatchEnv (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (reactiveRandOfEUFCMALatchEnv b₀ b₁ κ z) 45 :=
  (isCostBounded_latchEnv b₀ b₁ κ z 1 1 1).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

private def latchAllTrue : ProbComp Bool → Bool
  | .pure r => r
  | .liftBind n k => (List.finRange (n + 1)).all fun i => latchAllTrue (k i)

private def latchBCProto := compose (reactiveRandHybrid 1 (fun _ => 0))
  (compose (reactiveSFEHybrid 1 _ reactiveRandOfEUFCMALatchCircuit)
    (authGMWWordProtocolOfBC 1 (fun _ => 16)))

private def latchBCEnv (b₀ b₁ : Bool) : Environment 1 ReactiveSFEInput (SFEOutput (List Bool))
    (RoutedNetQ 1 ReactiveSFEInput (Unit ⊕ RoutedNetQ 1 ReactiveSFEInput (Unit ⊕ AuthGMWBCRealQ 1)))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWBCRealR 1))) := fun _ _ =>
  let rL (l : List (AuthGMWNetQ 1)) k := l.foldr
    (fun q a => queryAdv (.inr (.inr (.inr (.inr (.inr (.outer (.step q))))))) >>= fun _ => a) k
  queryParty (0 : Fin 1) (.input 0 [b₀]) >>= fun _ => rL latchSched0 <|
  queryParty (0 : Fin 1) (.query 0) >>= fun o₀ => queryParty (0 : Fin 1) (.input 1 [b₁]) >>=
    fun _ => rL latchSched1 <| queryParty (0 : Fin 1) (.query 1) >>= fun o₁ =>
  pure (match o₀, o₁ with | some (.output [false]), some (.output [y]) => y == b₀ | _, _ => false)

private theorem latchBC_ok (x y : Bool) :
    (UC.exec latchBCProto (dummyAdversary 1 _ _) ∅ (latchBCEnv x y) 0 []).eval = PMF.pure true := by
  let rec go : ∀ p : ProbComp Bool, latchAllTrue p = true → p.eval = PMF.pure true
    | .pure true, _ => ProbComp.eval_pure true
    | .pure false, h => Bool.noConfusion h
    | .liftBind n k, h => (ProbComp.eval_freeMBind (.liftBind n .pure) k).trans
        (Probability.PMF.bind_eq_pure_of_forall_mem_support fun i _ =>
          go (k i) (List.all_eq_true.mp h i (List.mem_finRange i)))
  exact go _ <| (show ∀ a b : Bool, latchAllTrue (UC.exec latchBCProto (dummyAdversary 1 _ _) ∅
    (latchBCEnv a b) 0 []) = true by decide +kernel) x y

/-- Pull-model single-party 2-round stateful honest completeness of `reactiveRandProtocolOfEUFCMA`
on the 1-bit latch `(st, x) ↦ (x, st)` at `κ = 0` (`n = 1`, `maxRounds = 2`,
`wState = wIn = wOut = 1`, `wRand = 0`, `Cset = ∅`): for every `WordSignatureScheme` `S` (no
`S.EUFCMA`), every `t`, `b₀`, `b₁`, and `z`, both the real run with `dummyAdversary` and the ideal
run with `reactiveRandSimOfEUFCMA` accept (receiving `some (.output [false])` in round `0` and
`some (.output [b₀])` in round `1`) with probability `1`. -/
theorem eval_exec_reactiveRandOfEUFCMA_latch_honest (S : WordSignatureScheme) (t : ℕ)
    (b₀ b₁ : Bool) (z : List Bool) :
    let F : ℕ × List Bool → List Bool := fun (_, u) => [u.getD 1 false, u.getD 0 false]
    (UC.exec (reactiveRandProtocolOfEUFCMA S 1 t reactiveRandOfEUFCMALatchCfg (fun _ => 0)
        reactiveRandOfEUFCMALatchCircuit) (dummyAdversary 1 _ _) ∅
        (reactiveRandOfEUFCMALatchEnv b₀ b₁) 0 z).eval = PMF.pure true ∧
      (UC.exec (fReactiveRandSFE 1 reactiveRandOfEUFCMALatchCfg (fun _ => 0) F).toProtocol
        (reactiveRandSimOfEUFCMA S 1 t reactiveRandOfEUFCMALatchCfg (fun _ => 0)
          reactiveRandOfEUFCMALatchCircuit) ∅
        (reactiveRandOfEUFCMALatchEnv b₀ b₁) 0 z).eval = PMF.pure true := by
  intro F
  have hCev : ∀ x j, (reactiveRandOfEUFCMALatchCircuit 0).eval Boolean.interpretation x j =
      (reactiveRandDetF 1 reactiveRandOfEUFCMALatchCfg (fun _ => 0) F (0, List.ofFn x)).getD j.val
        false := fun _ j => by fin_cases j <;> rfl
  suffices hi : (UC.exec (fReactiveRandSFE 1 reactiveRandOfEUFCMALatchCfg (fun _ => 0) F).toProtocol
      (reactiveRandSimOfEUFCMA S 1 t reactiveRandOfEUFCMALatchCfg (fun _ => 0)
        reactiveRandOfEUFCMALatchCircuit) ∅ (reactiveRandOfEUFCMALatchEnv b₀ b₁) 0 z).eval =
      PMF.pure true from ⟨(eval_exec_reactiveRandOfEUFCMA_eq_of_le_one S t _ _ _ _ le_rfl 0 hCev ∅ _
        z).trans (by rwa [exec_compSim, absorbAdversary_dummy]), hi⟩
  let cap := reactiveSFECap 1 _ reactiveRandOfEUFCMALatchCircuit
  let B := compSim (authGMWWordTailSimOfBCBitOT 1 cap) (hetMultiHybridSim (In := AuthGMWInput 1)
    (Out := AuthGMWOutput) (NetQ := AuthGMWBCNetQ 1) (NetR := AuthGMWNetR)
    (authGMWWordSlotSimsOfEUFCMA S 1 t cap))
  let H := hybridSim (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (NetQ := Unit)
    (NetR := Unit) (hybridSim (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) B)
  rw [eval_exec_reactiveRandOfEUFCMA_ideal_eq_authGMW S t _ _ _ 0 hCev (by decide),
    authGMWWordSimOfBCBitOT, exec_compSim, exec_compSim, ← eval_exec_authGMWWordProtocolOfBC_one_eq,
    ← exec_eq_exec_dummy, ← exec_compSim, ← eval_exec_compose_hybridSim,
    ← eval_exec_compose_hybridSim, exec_eq_exec_dummy, exec_dummyAdversary]
  let L := liftAdversary (n := 1) (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (H 0 ∅)
  have hsub {SI SO Q₁ R₁ Q₂ R₂ : Type} (M : Machine (netSpec (RoutedNetQ 1 SI Q₂)
      (RoutedNetR SO R₂)) (netSpec (RoutedNetQ 1 SI Q₁) (RoutedNetR SO R₁)))
      {a b} {g : RoutedNetR SO R₂ → RoutedNetR SO R₁} {sM : M.State}
      (h : (M.handle a).run sM = (fun r => (g r, sM)) <$> ProbOracleComp.query b) :
      ((hybridSimMachine (In := ReactiveSFEInput) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit) M).handle (.inr (.inr a))).run sM =
        (fun r => (.inr (.inr (g (subReply r))), sM)) <$> ProbOracleComp.query (.inr (.inr b)) :=
    (congrArg liftSubNet ((StateT.run_map (fun r => Sum.inr (Sum.inr r)) (M.handle a) sM).trans
      (by rw [h]))).trans (by simp [liftSubNet, ProbOracleComp.query, Functor.map_map])
  have hQ (s : L.State) {a b} {f : _ → _} {u : _ → ProbOracleComp LatchSpec Bool} {v : _ → _}
      (hq : (L.handle a).run s = (fun r => (f r, s)) <$> ProbOracleComp.query b)
      (hk : ∀ r, Prod.fst <$> L.runFrom (u (f r)) s = v r) :
      Prod.fst <$> L.runFrom (ProbOracleComp.query a >>= u) s = ProbOracleComp.query b >>= v := by
    rw [Machine.runFrom_bind, Machine.runFrom_query, hq, bind_map_left, map_bind]
    exact bind_congr hk
  have hlink : absorbAdversary ∅ H (reactiveRandOfEUFCMALatchEnv b₀ b₁) 0 z =
      ProbOracleComp.sample L.init >>= fun _ => latchBCEnv b₀ b₁ 0 [] :=
    bind_congr fun ⟨s₁, s₂⟩ => by
      let s : L.State := (s₁, s₂)
      have hP (x : ReactiveSFEInput) {u : _ → _} {v : _ → _}
          (hk : ∀ o, Prod.fst <$> L.runFrom (u o) s = v o) := hQ s (a := .inl (0, x))
        (b := .inl (0, x)) (f := id) ((StateT.run_lift _ s).trans (bind_pure_comp _ _)) hk
      have hL (l : List (AuthGMWNetQ 1)) {u v} (hk : Prod.fst <$> L.runFrom u s = v) :
          Prod.fst <$> L.runFrom (latchFold l u) s = l.foldr (fun q a =>
            queryAdv (.inr (.inr (.inr (.inr (.inr (.outer (.step q))))))) >>= fun _ => a) v := by
        induction l with
        | nil => exact hk
        | cons q _ ih => exact hQ s ((congrArg (Machine.liftRightProgram _) (hsub _ (hsub (B 0 ∅)
            (reactiveRandOfEUFCMA_lower_handle_outer S t cap 0 ∅ (.step q) s₁ s₂)))).trans
            ((Machine.liftRightProgram_map _ _ _).trans
              (congrArg _ (Machine.liftRightProgram_query _ _)))) fun _ => ih
      exact hP (.input 0 [b₀]) fun _ => hL latchSched0 (hP (.query 0) fun _ =>
        hP (.input 1 [b₁]) fun _ => hL latchSched1 (hP (.query 1) fun _ => rfl))
  change ((corruptRouter ∅ (latchBCProto 0 ∅)).run (absorbAdversary ∅ H _ 0 z)).eval = _
  rw [hlink, Machine.eval_run_eq_bind_closeEval]
  simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, Machine.closeEval_bind,
    PMF.bind_const]
  rw [← Machine.eval_run_eq_bind_closeEval, ← exec_dummyAdversary, latchBC_ok]

/-- **Single-party 2-round stateful honest completion and exact real-side fuel threshold:** for the
1-bit latch `(st, x) ↦ (x, st)` at `κ = 0` (`n = 1`, `maxRounds = 2`, `wState = wIn = wOut = 1`,
`wRand = 0`, `Cset = ∅`), for every `S` (no `S.EUFCMA`), `t`, `b₀`, `b₁`, and `z`,
`reactiveRandOfEUFCMALatchEnv b₀ b₁` times out with probability `1` on the real run at every
`fuel ≤ 172` and outputs `some true` at every `fuel ≥ 173` (below `ucPullBridgeFuel 45 1 = 181`).
The ideal run with `reactiveRandSimOfEUFCMA` outputs `some true` from fuel `337` on (below
`ucPullBridgeFuel 45 3 = 361`), so the `typedPushGame` advantage drops from `1` to `0` at exact
real fuel `173`. Because `pairCount 1 = 0` and `wRand = 0`, pairwise bit-OT traffic, AND-gate
sacrifice, multi-party Dolev–Strong relay, and nontrivial random-tape XORing are not exercised. -/
theorem eval_run_ucTypedPush_reactiveRandOfEUFCMA_latch_threshold
    (S : WordSignatureScheme) (t : ℕ) (b₀ b₁ : Bool) (z : List Bool) :
    let F : ℕ × List Bool → List Bool := fun (_, u) => [u.getD 1 false, u.getD 0 false]
    let real := ucTypedPushSystem (reactiveRandProtocolOfEUFCMA S 1 t reactiveRandOfEUFCMALatchCfg
      (fun _ => 0) reactiveRandOfEUFCMALatchCircuit) (dummyAdversary 1 _ _) ∅
      (reactiveRandOfEUFCMALatchEnv b₀ b₁) 0
    let ideal := ucTypedPushSystem (fReactiveRandSFE 1 reactiveRandOfEUFCMALatchCfg (fun _ => 0)
      F).toProtocol (reactiveRandSimOfEUFCMA S 1 t reactiveRandOfEUFCMALatchCfg (fun _ => 0)
      reactiveRandOfEUFCMALatchCircuit) ∅ (reactiveRandOfEUFCMALatchEnv b₀ b₁) 0
    (∀ fuel, fuel ≤ 172 → (TypedPush.run real z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 173 ≤ fuel → (TypedPush.run real z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel, 337 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 337 ≤ fuel₂ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₁ ≤ 172 then 1 else 0 := by
  intro F real ideal
  obtain ⟨hr, hi⟩ := eval_exec_reactiveRandOfEUFCMA_latch_honest S t b₀ b₁ z
  have hminL : ∀ (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp LatchSpec Bool) (m : ℕ),
      HasMinDummySteps k m → HasMinDummySteps (latchFold l k) (4 * l.length + m) := by
    intro l k m hk
    induction l with
    | nil => simpa using hk
    | cons _ l ih =>
      refine HasMinDummyStepsFor.query_adv fun _ => ?_
      rwa [List.length_cons, Nat.mul_succ,
        show 4 * l.length + 4 + m - 4 = 4 * l.length + m by omega]
  have hmin : HasMinDummySteps (reactiveRandOfEUFCMALatchEnv b₀ b₁ 0 z) 172 :=
    fun _ => hminL latchSched0 _ 82 (fun _ _ => hminL latchSched1 _ 2 (fun _ => rfl))
  have hlo (f) (hf : f ≤ 172) : (TypedPush.run real z f).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_dummy_eq_none _ ∅ _ 0 z hmin hf
  have hhi (f) (hf : 173 ≤ f) : (TypedPush.run real z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary 1 _ _) ∅ _ 0 z
      (isCostBounded_latchEnv b₀ b₁ 0 z 0 2 4) (Machine.isExtQueryBounded_id _) hf,
      hr, PMF.pure_map]
  have hid (f) (hf : 337 ≤ f) : (TypedPush.run ideal z f).eval = PMF.pure (some true) := by
    have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
    have hS : (reactiveRandSimOfEUFCMA S 1 t reactiveRandOfEUFCMALatchCfg (fun _ => 0)
        reactiveRandOfEUFCMALatchCircuit 0 ∅).IsExtQueryBounded 3 := by
      simpa only [reactiveRandSimOfEUFCMAExtBound, hne, ↓reduceIte] using
        isExtQueryBounded_reactiveRandSimOfEUFCMA S 1 t _ _ _ 0 ∅
    rw [eval_run_ucTypedPushSystem_of_cost _ _ ∅ _ 0 z
      (isCostBounded_latchEnv b₀ b₁ 0 z 0 2 8) hS hf, hi, PMF.pure_map]
  refine ⟨hlo, hhi, hid, fun f₁ f₂ hf₂ => ?_⟩
  split_ifs with hf₁
  · exact (advantage_typedPushGame_of_eval_run_eq_pure (hlo f₁ hf₁) (hid f₂ hf₂)).trans rfl
  · exact (advantage_typedPushGame_of_eval_run_eq_pure (hhi f₁ (by omega)) (hid f₂ hf₂)).trans rfl

/-! ### Closed non-vacuity and boundary instances -/

/-- Assumption-free closed non-vacuity at `(n, t) = (3, 1)` with `wRand = 1` on a trivial insecure
`WordSignatureScheme` (no `EUFCMA`): above-threshold `{0, 1}` real, ideal, and dummy-ideal
`IsPPT encBool` output laws on `ucTypedPushSystem` at fuel `1` (query-free `Z := fun _ _ => pure
true`), exact equality at `Finset.univ` at fuels `(5, 3)` on `pushProbeEnv (.inr (.inl ()))`, and
strictness of the weighted latch thresholds (`173 < 181`, `337 < 361`). -/
private example :
    let S₀ : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := .const true, verify_sign := fun _ _ _ _ _ _ _ => rfl }
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    let D := dummyAdversary 3 (RoutedNetQ 3 ReactiveSFEInput (ReactiveRandOfEUFCMANetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR 3))
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    173 < ucPullBridgeFuel 45 1 ∧ 337 < ucPullBridgeFuel 45 3 ∧
    ∃ C, let π := reactiveRandProtocolOfEUFCMA S₀ 3 1 cfg (fun _ => 1) C
      let Sim := reactiveRandSimOfEUFCMA S₀ 3 1 cfg (fun _ => 1) C
      let idF := (fReactiveRandSFE 3 cfg (fun _ => 1) F).toProtocol
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem π D {0, 1} Z κ) z 1) ∧
      IsPPT encBool (fun κ z =>
        TypedPush.exec (ucTypedPushSystem idF (compSim Sim D) {0, 1} Z κ) z 1) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem idF Sim {0, 1} Z κ) z 1) ∧
      (∀ κ z, (TypedPush.exec (ucTypedPushSystem π D Finset.univ
          (pushProbeEnv (.inr (.inl ()))) κ) z 5).eval =
        (TypedPush.exec (ucTypedPushSystem idF (compSim Sim D) Finset.univ
          (pushProbeEnv (.inr (.inl ()))) κ) z 3).eval) := by
  intro S₀ cfg F D Z
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hF : ComputableInPolyTime F (encProd encUnary encBits) encBits := by realize_ppt [F]
  obtain ⟨C, hC, _⟩ := exists_reactiveSFECircuitFamily 3 (cfg := reactiveRandDetCfg cfg _)
    h1 (h1.unary_add' h1) h1 (computable_reactiveRandDetF 3 (cfg := cfg) h1 h1 h1 hF)
  obtain ⟨hD, hst⟩ := reactiveRandOfEUFCMAThresholdSource_eligible_dummy 3 1
  have hZ : Z.IsPPT (reactiveSFEPartyPort 3) (reactiveRandOfEUFCMARealNetPort 3) :=
    (ComputableInPolyTime.const true).isOraclePPTOn
  have hcZ : HasPolyRequestCost (reactiveSFEPartyPort 3) (reactiveRandOfEUFCMARealNetPort 3) Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) 0 := fun _ _ => .pure true 0
  have hDq : ∀ κ, (D κ {0, 1}).IsExtQueryBounded 1 := fun _ => Machine.isExtQueryBounded_id _
  refine ⟨by decide, by decide, C,
    isPPT_real_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost C (.const 2) h1 h1 h1 hC S₀ 1 hD
      hst.requestCostBounded {0, 1} hZ hcZ hZq hDq (fun _ _ => le_rfl),
    isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_of_cost C (.const 2) h1 h1 h1 hC S₀ 1
      hD hst.requestCostBounded {0, 1} hF hZ hcZ hZq hDq (fun _ _ => le_rfl),
    isPPT_ideal_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_dummy_of_cost C (.const 2) h1 h1 h1 hC
      S₀ 1 {0, 1} hF hZ hcZ hZq (fun _ _ => le_rfl), fun κ z => ?_⟩
  obtain ⟨_, _, heq⟩ := eval_exec_ucTypedPushSystem_reactiveRandOfEUFCMA_eq_of_univ S₀ 1 cfg
    (fun _ => 1) C D F (pushProbeEnv (.inr (.inl ()))) κ z
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    (Machine.isExtQueryBounded_id _) le_rfl le_rfl
  exact heq

/-- Conditional growing-parameter non-vacuity at `(n, t) = (3, 1)` (`maxRounds κ = wRand κ = κ + 1`,
non-downward-closed `{1}` admitted, `{0, 1}` excluded at `t = 1` and admitted at `t = 2`). -/
private example (S : WordSignatureScheme) (euf : S.EUFCMA) :
    let cfg : ReactiveSFEParams := ⟨fun κ => κ + 1, fun _ => 1, id, id⟩
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    let port := reactiveRandOfEUFCMARealNetPort 3
    let D := dummyAdversary 3 (RoutedNetQ 3 ReactiveSFEInput (ReactiveRandOfEUFCMANetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR 3))
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    ∃ C, let Sim := compSim (reactiveRandSimOfEUFCMA S 3 1 cfg (fun κ => κ + 1) C) D
      (reactiveRandExecCutTarget 3 cfg (fun κ => κ + 1) F port).Tests
        (reactiveSFEPartyPort 3) port Sim {1} Z ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem
          (reactiveRandProtocolOfEUFCMA S 3 1 cfg (fun κ => κ + 1) C) D {1} Z κ) z 1)
        (fun κ z => TypedPush.exec (ucTypedPushSystem
          (fReactiveRandSFE 3 cfg (fun κ => κ + 1) F).toProtocol Sim {1} Z κ) z 1) ∧
      ¬ (reactiveRandOfEUFCMAThresholdSource 3 1 port).tester D {0, 1} Z ∧
      (reactiveRandOfEUFCMAThresholdSource 3 2 port).Tests (reactiveSFEPartyPort 3) port D {0, 1}
        Z := by
  intro cfg F port D Z
  obtain ⟨C, _, _, _, hall⟩ := exists_ucTypedPush_reactiveRandSFEOfEUFCMA_of_syncBarrier_of_eufCma
    3 1 (cfg := cfg) (wRand := fun κ => κ + 1) (F := F) (by realize_ppt [cfg]) (.const 1) .id'
    (by realize_ppt) .id' (by realize_ppt [F]) euf
  have hZ : Z.IsPPT (reactiveSFEPartyPort 3) port := (ComputableInPolyTime.const true).isOraclePPTOn
  have hcZ : HasPolyRequestCost (reactiveSFEPartyPort 3) port Z :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  obtain ⟨_, htests⟩ := hall port D (reactiveRandOfEUFCMAThresholdSource_eligible_dummy 3 1)
  obtain ⟨hT, hcl⟩ := htests {1} Z ⟨hZ, hcZ, .inl (by decide)⟩
  exact ⟨C, hT, (hcl (bZ := fun _ _ => 0) (tA := fun _ => 1) (fun _ _ => .pure true 0)
      (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)).1,
    fun ⟨_, h⟩ => absurd h (by decide), ⟨hZ, hcZ, .inl (by decide)⟩⟩

end Cslib.Crypto.Protocols.UC
