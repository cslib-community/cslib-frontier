/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Real
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC `fSyncNet` Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative MITM trade-offs for `fSyncNet` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet` into the statically typed three-role
single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.TypedPush.eval_run_honestEnv_real_typedPush`,
  `eval_run_forgeEnv_real_typedPush`, `eval_run_mitmEnv_real_typedPush`: exact completion laws in
  `ucTypedPushSystem` at sufficient `ucPullBridgeFuel`.
* Concrete `ucTypedPushGame` refutations for arbitrary unbounded simulators and arbitrary ideal
  fuel schedules (using `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`):
  `not_plainSyncNet_pkt_typedPush_indistinguishableWithin_of_lt`,
  `not_plainSyncNet_pki_typedPush_indistinguishableWithin_of_lt`,
  `not_plainSyncNet_subst_typedPush_indistinguishableWithin_of_lt`,
  `not_plainSyncNet_pki_equiv_typedPush_indistinguishableWithin_of_lt`.
* `not_plainSyncNet_pkt_typedPush_negligible`,
  `not_plainSyncNet_subst_typedPush_negligible`: asymptotic per-`(C, Z)` impossibilities against
  `fSyncNet n rounds W` in `ucTypedPushGame`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.SyncNet`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance
minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.SyncNetImpossibility
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {n rounds : ℕ} {W S Msg : Type} [DecidableEq W]

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

omit [DecidableEq W] in
/-- Exact completion law for `honestEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (sc kappa).queryBound 1 <= fuelR`. -/
public theorem eval_run_honestEnv_real_typedPush (P : PlainSyncNetProtocol n W S Msg)
    (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (honestEnv Msg sc) κ) z fuelR).eval =
      (P.acceptGame κ (sc κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_honestEnv Msg sc κ z) (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestEnv]

omit [DecidableEq W] in
/-- Exact real `C = empty` completion law for `forgeEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (sc kappa).queryBound 1 <= fuelR`. -/
public theorem eval_run_forgeEnv_real_typedPush (P : PlainSyncNetProtocol n W S Msg)
    (sc : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (forgeEnv P sc) κ) z fuelR).eval =
      (P.acceptGame κ (sc κ)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_forgeEnv P sc κ z) (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgeEnv]

omit [DecidableEq W] in
/-- Exact real `C = empty` completion law for `mitmEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel ((scA kappa).queryBound + (scB kappa).queryBound) 1 <= fuelR`. -/
public theorem eval_run_mitmEnv_real_typedPush (P : PlainSyncNetProtocol n W S Msg)
    {sender target : Fin n} (hne : sender ≠ target)
    (scA scB : ℕ → SyncNetScenario n W) (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR) :
    (run (ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅
        (mitmEnv P sender target scA scB) κ) z fuelR).eval =
      ((P.acceptGame κ (scA κ)).bind fun a =>
        (P.acceptGame κ (scB κ)).bind fun b => PMF.pure (a && b)).map some := by
  rw [eval_run_ucTypedPushSystem P.toProtocol (dummyAdversary n _ _) ∅ _ κ z
      (isExtQueryBounded_mitmEnv P sender target scA scB κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_mitmEnv P hne]

/-! ### 2. Concrete and asymptotic `ucTypedPushGame` refutations -/

/-- Concrete `ucTypedPushGame` packet-impersonation refutation for arbitrary unbounded simulators
`Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainSyncNet_pkt_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    {Within : ℕ → Resource → UCTest n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : sender ≠ (sc κ).target) (hpred : (sc κ).pred = hasDeliveredPkt pkt)
    (hW : Within κ r ⟨∅, forgeEnv P sc, z⟩)
    (hfR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (sc κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI
      ⟨∅, forgeEnv P sc, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fSyncNet n rounds W).toProtocol Sim ∅
      (forgeEnv P sc) κ z
      (eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false P sc sender pkt Sim κ z hne hpred) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      (isExtQueryBounded_forgeEnv P sc κ z) (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, eval_exec_real_forgeEnv] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` PKI-impersonation refutation for arbitrary unbounded simulators
`Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainSyncNet_pki_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pk : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    {Within : ℕ → Resource → UCTest n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : sender ≠ (sc κ).target) (hpred : (sc κ).pred = hasRegisteredKey sender pk)
    (hW : Within κ r ⟨∅, forgeEnv P sc, z⟩)
    (hfR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (sc κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI
      ⟨∅, forgeEnv P sc, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fSyncNet n rounds W).toProtocol Sim ∅
      (forgeEnv P sc) κ z
      (eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false P sc sender pk Sim κ z hne hpred) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      (isExtQueryBounded_forgeEnv P sc κ z) (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, eval_exec_real_forgeEnv] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` two-session MITM packet-substitution refutation for arbitrary
unbounded simulators `Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainSyncNet_subst_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pkt1 : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    {Within : ℕ → Resource → UCTest n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : sender ≠ target) (hpredB : (scB κ).pred = hasDeliveredPkt pkt1)
    (htB : (scB κ).target = target)
    (hnoA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hnoB : ∀ q ∈ (scB κ).inputs, q.1 = target →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hW : Within κ r ⟨∅, mitmEnv P sender target scA scB, z⟩)
    (hfR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI
      ⟨∅, mitmEnv P sender target scA scB, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fSyncNet n rounds W).toProtocol Sim ∅
      (mitmEnv P sender target scA scB) κ z
      (eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false P sender target scA scB pkt1 Sim κ z
        htB hpredB hnoA hnoB) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      (isExtQueryBounded_mitmEnv P sender target scA scB κ z) (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, succProbability_exec_real_mitmEnv P hne] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` two-session MITM PKI-equivocation refutation for arbitrary unbounded
simulators `Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainSyncNet_pki_equiv_typedPush_indistinguishableWithin_of_lt
    {Resource : Type*}
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pk0 pk1 : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    {Within : ℕ → Resource → UCTest n (SyncNetIn W) (SyncNetOut n W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : sender ≠ target) (hpk : pk1 ≠ pk0)
    (htB : (scB κ).target = target) (hpredB : (scB κ).pred = hasRegisteredKey sender pk1)
    (hkeyA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .registerKey pk => pk = pk0 | _ => True)
    (hW : Within κ r ⟨∅, mitmEnv P sender target scA scB, z⟩)
    (hfR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR)
        (ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI
      ⟨∅, mitmEnv P sender target scA scB, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fSyncNet n rounds W).toProtocol Sim ∅
      (mitmEnv P sender target scA scB) κ z
      (eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false P sender target scA scB pk0 pk1 Sim κ z
        hne hpk htB hpredB hkeyA) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      (isExtQueryBounded_mitmEnv P sender target scA scB κ z) (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, succProbability_exec_real_mitmEnv P hne] at hbd
  exact not_lt_of_ge hbd hlt

/-- Asymptotic per-`(C, Z)` statistical impossibility against `fSyncNet n rounds W` in
`ucTypedPushGame` via single-session packet impersonation (`forgeEnv`). -/
public theorem not_plainSyncNet_pkt_typedPush_negligible
    (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W) (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ κ, sender ≠ (sc κ).target)
    (hpred : ∀ κ, (sc κ).pred = hasDeliveredPkt pkt)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ [])
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (sc κ))
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg))) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n (SyncNetIn W) (SyncNetOut n W)
          (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
          (RoutedNetR (SyncNetOut n W) (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  intro hall
  obtain ⟨ν, hν, hbd⟩ := hall ∅ (forgeEnv P sc) (Polynomial.C n * pInit + pB * (pStep + 1))
    (fun κ z => (isQueryBounded_forgeEnv P sc κ z
      (hInit κ) (hIn κ) (hS κ) (hR κ)).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ)) _)
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, ⟨h1, hfuel⟩, h2⟩ := ((hacc.and hfR).and hsmall).exists
  have hle := hbd κ []
  have hid : ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI
      ⟨∅, forgeEnv P sc, []⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fSyncNet n rounds W).toProtocol Sim ∅
      (forgeEnv P sc) κ []
      (eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false P sc sender pkt Sim κ [] (hne κ) (hpred κ))
      (fuelI κ [])
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, []⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      (isExtQueryBounded_forgeEnv P sc κ []) (Machine.isExtQueryBounded_id _) hfuel,
    hid, Game.advantage_pure_false, ucGame, eval_exec_real_forgeEnv] at hle
  exact not_lt_of_ge (h1.trans hle) h2

/-- Asymptotic per-`(C, Z)` statistical impossibility against `fSyncNet n rounds W` in
`ucTypedPushGame` via two-session MITM packet substitution (`mitmEnv`). -/
public theorem not_plainSyncNet_subst_typedPush_negligible
    (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pkt1 : W) (pInit pStep pB : Polynomial ℕ)
    (hne : sender ≠ target)
    (hInit : ∀ κ i, (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hIn : ∀ κ i x s, (P.onInput κ i x s).IsQueryBounded (pStep.eval κ))
    (hS : ∀ κ src dst s, (P.send κ src dst s).IsQueryBounded (pStep.eval κ))
    (hR : ∀ κ dst src m s, (P.recv κ dst src m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (htB : ∀ κ, (scB κ).target = target)
    (hpredB : ∀ κ, (scB κ).pred = hasDeliveredPkt pkt1)
    (hnoA : ∀ κ q, q ∈ (scA κ).inputs → q.1 = sender →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hnoB : ∀ κ q, q ∈ (scB κ).inputs → q.1 = target →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ [])
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ))
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg))) :
    ¬ ∀ (C : Finset (Fin n))
        (Z : Environment n (SyncNetIn W) (SyncNetOut n W)
          (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
          (RoutedNetR (SyncNetOut n W) (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary n _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  intro hall
  obtain ⟨ν, hν, hbd⟩ := hall ∅ (mitmEnv P sender target scA scB)
    (2 * (Polynomial.C n * pInit) + pB * (pStep + 1))
    (fun κ z => (isQueryBounded_mitmEnv P sender target scA scB κ z
      (hInit κ) (hIn κ) (hS κ) (hR κ)).mono <| by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_C, Polynomial.eval_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ)) _)
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, ⟨h1, hfuel⟩, h2⟩ := ((hacc.and hfR).and hsmall).exists
  have hle := hbd κ []
  have hid : ucTypedPushGame (fSyncNet n rounds W).toProtocol Sim fuelI
      ⟨∅, mitmEnv P sender target scA scB, []⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fSyncNet n rounds W).toProtocol Sim ∅
      (mitmEnv P sender target scA scB) κ []
      (eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false P sender target scA scB pkt1 Sim κ []
        (htB κ) (hpredB κ) (hnoA κ) (hnoB κ)) (fuelI κ [])
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, []⟩) P.toProtocol (dummyAdversary n _ _) fuelR
      (isExtQueryBounded_mitmEnv P sender target scA scB κ []) (Machine.isExtQueryBounded_id _)
      hfuel,
    hid, Game.advantage_pure_false, ucGame, succProbability_exec_real_mitmEnv P hne] at hle
  exact not_lt_of_ge (h1.trans hle) h2

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

private structure WitnessState (n : ℕ) (W : Type) : Type where
  round : ℕ := 0
  pks : Fin n → Option (List Bool) := fun _ => none
  pkts : Finset W := ∅
  pendingKey : Option (List Bool) := none
  pendingPkts : Finset W := ∅

private def witnessForwardProtocol (n : ℕ) (W : Type) [DecidableEq W] :
    PlainSyncNetProtocol n W (WitnessState n W) (Option (List Bool) × Finset W) where
  init _ _ := pure {}
  onInput _ i x s :=
    match x with
    | .registerKey pk =>
      pure (some .ack, { s with pks := Function.update s.pks i (some pk), pendingKey := some pk })
    | .readInbox => pure (some (.inbox s.round true s.pks s.pkts), s)
    | .sendRound r ps =>
      pure (some .ack, { s with round := max s.round (r + 1), pendingPkts := ps })
  send _ _ _ s := pure (some (s.pendingKey, s.pendingPkts), s)
  recv _ _ src m d :=
    let pks' := match m.1 with | some pk => Function.update d.pks src (some pk) | none => d.pks
    pure { d with round := max d.round 1, pks := pks', pkts := d.pkts ∪ m.2 }

private noncomputable def witnessHalfProtocol (n : ℕ) (W : Type) [DecidableEq W] :
    PlainSyncNetProtocol n W (WitnessState n W) (Option (List Bool) × Finset W) where
  init _ _ := pure {}
  onInput _ i x s :=
    match x with
    | .registerKey pk =>
      pure (some .ack, { s with pks := Function.update s.pks i (some pk), pendingKey := some pk })
    | .readInbox => pure (some (.inbox s.round true s.pks s.pkts), s)
    | .sendRound r ps =>
      pure (some .ack, { s with round := max s.round (r + 1), pendingPkts := ps })
  send _ _ _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then some (s.pendingKey, s.pendingPkts) else none, s)
  recv _ _ src m d :=
    let pks' := match m.1 with | some pk => Function.update d.pks src (some pk) | none => d.pks
    pure { d with round := max d.round 1, pks := pks', pkts := d.pkts ∪ m.2 }

private theorem initMap_pure_eq {n : ℕ} {W S Msg : Type} (P : PlainSyncNetProtocol n W S Msg)
    (κ : ℕ) (s₀ : S) (hP : ∀ i, P.init κ i = pure s₀) (l : List (Fin n)) (st : Fin n → Option S)
    {α : Type} (k : (Fin n → Option S) → ProbComp α) :
    (initMap P κ l st >>= k).eval = (k (fun i => if i ∈ l then some s₀ else st i)).eval := by
  induction l generalizing st with
  | nil => simp [initMap]
  | cons j rest ih =>
    simp only [initMap, hP, pure_bind, ih]
    congr 2
    funext i
    by_cases h1 : i ∈ rest
    · simp [h1]
    · by_cases h2 : i = j
      · subst h2
        simp [h1]
      · simp [h1, h2]

private theorem witnessForwardProtocol_pkt_acceptGame {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pkt : W) :
    (witnessForwardProtocol n W).acceptGame κ
        { preSched := [], inputs := [(sender, .sendRound 0 {pkt})],
          postSched := [(sender, target)], target := target, pred := hasDeliveredPkt pkt } =
      PMF.pure true := by
  simp only [PlainSyncNetProtocol.acceptGame, runDirectSched, runDirectInputs, pure_bind]
  rw [initMap_pure_eq _ κ {} (fun _ => rfl)]
  simp [witnessForwardProtocol, hasDeliveredPkt, List.mem_finRange,
    Function.update_of_ne (Ne.symm hne)]

private theorem witnessHalfProtocol_pkt_acceptProb {n : ℕ} {W : Type} [DecidableEq W]
    {sender target : Fin n} (hne : sender ≠ target) (κ : ℕ) (pkt : W) :
    (witnessHalfProtocol n W).acceptProb κ
        { preSched := [], inputs := [(sender, .sendRound 0 {pkt})],
          postSched := [(sender, target)], target := target, pred := hasDeliveredPkt pkt } =
      (1 / 2 : ℝ≥0) := by
  rw [PlainSyncNetProtocol.acceptProb, PlainSyncNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [runDirectSched, runDirectInputs, pure_bind]
    rw [initMap_pure_eq _ κ {} (fun _ => rfl)]
    simp only [witnessHalfProtocol, List.mem_finRange, ↓reduceIte, Function.update_self,
      Function.update_of_ne (Ne.symm hne), pure_bind, bind_assoc, ProbComp.eval_bind,
      Finset.empty_union, max_eq_right (Nat.zero_le 1)]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp [hasDeliveredPkt, Function.update_of_ne (Ne.symm hne)]
  · simp only [Game.succProbability, ProbComp.eval_uniform,
      Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private def pktSc (pkt : Bool) : SyncNetScenario 2 Bool :=
  { preSched := [], inputs := [(0, .sendRound 0 {pkt})], postSched := [(0, 1)],
    target := 1, pred := hasDeliveredPkt pkt }

-- Honest-run completion at `fuelR = 17 = ucPullBridgeFuel 4 1`.
private example :
    (run (ucTypedPushSystem (witnessForwardProtocol 2 Bool).toProtocol
        (dummyAdversary 2 _ _) ∅
        (honestEnv (Option (List Bool) × Finset Bool) (fun _ => pktSc true)) 0)
      [] 17).eval = PMF.pure (some true) := by
  rw [eval_run_honestEnv_real_typedPush (witnessForwardProtocol 2 Bool)
      (fun _ => pktSc true) 0 [] (by decide)]
  dsimp only [pktSc]
  rw [witnessForwardProtocol_pkt_acceptGame (by decide : (0 : Fin 2) ≠ 1)]
  exact PMF.pure_map _ _

-- Closed concrete `ucTypedPushGame` refutation on fractional `witnessHalfProtocol` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, `fuelR = 17 = ucPullBridgeFuel 4 1`, arbitrary simulator `Sim` and `fuelI`).
private example :
    0 < (witnessHalfProtocol 2 Bool).acceptProb 0 (pktSc true) ∧
      (witnessHalfProtocol 2 Bool).acceptProb 0 (pktSc true) < 1 ∧
      ∀ (Sim : ExecAdversary 2 (SyncNetIn Bool) (SyncNetOut 2 Bool)
          (SyncNetBackQ 2 Bool) (SyncNetBackR Bool)
          (RoutedNetQ 2 (SyncNetIn Bool) (PlainSyncNetNetQ 2 (Option (List Bool) × Finset Bool)))
          (RoutedNetR (SyncNetOut 2 Bool) (Option (Option (List Bool) × Finset Bool))))
        (fuelI : ℕ → List Bool → ℕ),
      ¬ Game.IndistinguishableWithin
          (ucTypedPushGame (witnessHalfProtocol 2 Bool).toProtocol (dummyAdversary 2 _ _)
            (fun _ _ => 17))
          (ucTypedPushGame (fSyncNet 2 1 Bool).toProtocol Sim fuelI)
          (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by
      dsimp only [pktSc]
      rw [witnessHalfProtocol_pkt_acceptProb (by decide : (0 : Fin 2) ≠ 1)]
      norm_num,
   by
      dsimp only [pktSc]
      rw [witnessHalfProtocol_pkt_acceptProb (by decide : (0 : Fin 2) ≠ 1)]
      norm_num,
   fun Sim fuelI =>
     not_plainSyncNet_pkt_typedPush_indistinguishableWithin_of_lt (witnessHalfProtocol 2 Bool)
       (fun _ => pktSc true) 0 true Sim (κ := 0) (r := ()) (z := []) (by decide) rfl trivial
       (by decide)
       (by
         dsimp only [pktSc]
         rw [witnessHalfProtocol_pkt_acceptProb (by decide : (0 : Fin 2) ≠ 1)]
         norm_num)⟩

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility.TypedPush
