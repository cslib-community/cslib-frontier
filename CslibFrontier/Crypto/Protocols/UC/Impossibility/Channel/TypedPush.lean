/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Defs
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel.Real

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC Channel Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative MITM trade-offs for `fauth` and `fsmt` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.Channel` into the statically typed three-role
single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete`,
`CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete`).

## Main results

* `Cslib.Crypto.Protocols.UC.ChannelImpossibility.TypedPush.eval_run_honestEnv_real_typedPush`,
  `eval_run_forgeEnv_real_typedPush`: exact completion laws in `ucTypedPushSystem` at sufficient
  `ucPullBridgeFuel`.
* `eval_run_extractSmtEnv_fsmt_typedPush_eq`:
  exact ideal `uniform Bool` completion law for `extractSmtEnv` against `fsmt dom` at sufficient
  ideal fuel `ucPullBridgeFuel (|pre| + |post| + 1) tS`.
* Concrete `ucTypedPushGame` refutations for arbitrary unbounded simulators and arbitrary ideal
  fuel schedules (using `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false` and
  `eval_run_ucTypedPushSystem_some_le`):
  `not_plainChannel_fauth_typedPush_indistinguishableWithin_of_lt`,
  `not_plainChannel_fsmt_typedPush_indistinguishableWithin_of_lt`,
  `not_plainChannel_fauth_subst_typedPush_indistinguishableWithin_of_lt`,
  `not_plainChannel_fsmt_subst_typedPush_indistinguishableWithin_of_lt`,
  `not_plainChannel_fsmt_extract_typedPush_indistinguishableWithin_of_lt`.
* `not_plainChannel_fauth_typedPush_negligible`,
  `not_plainChannel_fsmt_typedPush_negligible`: asymptotic per-`(C, Z)` impossibilities in
  `ucTypedPushGame`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.Channel`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance
minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.ChannelImpossibility.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.ChannelImpossibility
open Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open scoped NNReal ENNReal

section Lift

variable {In S0 S1 Msg : Type}

/-! ### 1. Sufficient-fuel `run` equivalences in `ucTypedPushSystem` -/

/-- Exact completion law for `honestEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel (2 * (preSched kappa).length + 2 * (postSched kappa).length + 2) 1 <= fuelR`. -/
public theorem eval_run_honestEnv_real_typedPush
    (toOp : In → Option (List Bool)) (send : List Bool → In) (recv : In)
    (hsend : ∀ m, toOp (send m) = some m) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel (2 * (preSched κ).length + 2 * (postSched κ).length + 2) 1 ≤ fuelR) :
    (run (ucTypedPushSystem (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅
        (honestEnv send recv Msg preSched postSched msg) κ) z fuelR).eval =
      (P.acceptGame κ (preSched κ) (postSched κ) (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_honestEnv send recv Msg preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_honestEnv toOp send recv hsend hrecv]

/-- Exact real `C = empty` completion law for `forgeEnv` in `ucTypedPushSystem` at sufficient fuel
`ucPullBridgeFuel ((preSched kappa).length + (postSched kappa).length + 1) 1 <= fuelR`. -/
public theorem eval_run_forgeEnv_real_typedPush
    (toOp : In → Option (List Bool)) (recv : In) (hrecv : toOp recv = none)
    (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR) :
    (run (ucTypedPushSystem (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅
        (forgeEnv recv P preSched postSched msg) κ) z fuelR).eval =
      (P.acceptGame κ (preSched κ) (postSched κ) (msg κ)).map some := by
  rw [eval_run_ucTypedPushSystem (P.toProtocolOf toOp) (dummyAdversary 2 _ _) ∅ _ κ z
      (isExtQueryBounded_forgeEnv recv P preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_real_forgeEnv toOp recv hrecv]

/-- Exact ideal `C = empty` completion law for `extractSmtEnv` against `fsmt dom` with a
`tS`-external-query-bounded simulator `S` (required here because `run` distinguishes timeout `none`
from `some false`). -/
public theorem eval_run_extractSmtEnv_fsmt_typedPush_eq
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    (κ : ℕ) (z : List Bool) (h0 : dom κ (m0 κ) = true) (h1 : dom κ (m1 κ) = true)
    {tS fuelI : ℕ} (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfuelI : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) tS ≤ fuelI) :
    (run (ucTypedPushSystem (fsmt dom).toProtocol S ∅
        (extractSmtEnv P preSched postSched m0 m1) κ) z fuelI).eval =
      (ProbComp.uniform Bool).eval.map some := by
  rw [eval_run_ucTypedPushSystem (fsmt dom).toProtocol S ∅ _ κ z
      (isExtQueryBounded_extractSmtEnv P preSched postSched m0 m1 κ z) hS hfuelI,
    eval_exec_fsmt_extractSmtEnv_eq_uniform dom P preSched postSched m0 m1 S κ z h0 h1]

/-! ### 2. Concrete and asymptotic `ucTypedPushGame` refutations -/

/-- Concrete `ucTypedPushGame` impersonation refutation against `fauth dom` for arbitrary unbounded
simulators `S` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainChannel_fauth_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r ⟨∅, forgeEnv AuthInput.recv P preSched postSched msg, z⟩)
    (hfR : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toAuthProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fauth dom).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fauth dom).toProtocol S fuelI
      ⟨∅, forgeEnv AuthInput.recv P preSched postSched msg, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fauth dom).toProtocol S ∅
      (forgeEnv AuthInput.recv P preSched postSched msg) κ z
      (eval_exec_fauth_forgeEnv_eq_pure_false dom P preSched postSched msg S κ z) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toAuthProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgeEnv AuthInput.recv P preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, PlainChannelProtocol.toAuthProtocol,
    eval_exec_real_forgeEnv authInputToOp AuthInput.recv rfl] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` impersonation refutation against `fsmt dom` for arbitrary unbounded
simulators `S` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainChannel_fsmt_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r ⟨∅, forgeEnv SmtInput.recv P preSched postSched msg, z⟩)
    (hfR : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (preSched κ) (postSched κ) (msg κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toSmtProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fsmt dom).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fsmt dom).toProtocol S fuelI
      ⟨∅, forgeEnv SmtInput.recv P preSched postSched msg, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fsmt dom).toProtocol S ∅
      (forgeEnv SmtInput.recv P preSched postSched msg) κ z
      (eval_exec_fsmt_forgeEnv_eq_pure_false dom P preSched postSched msg S κ z) (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toSmtProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgeEnv SmtInput.recv P preSched postSched msg κ z)
      (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, PlainChannelProtocol.toSmtProtocol,
    eval_exec_real_forgeEnv smtInputToOp SmtInput.recv rfl] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` MITM message-substitution refutation against `fauth dom` for
arbitrary unbounded simulators `S` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainChannel_fauth_subst_typedPush_indistinguishableWithin_of_lt
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r
      ⟨∅, mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1 post1 m0 m1, z⟩)
    (hfR : ucPullBridgeFuel
      ((pre0 κ).length + (post0 κ).length + (pre1 κ).length + (post1 κ).length + 2) 1 ≤ fuelR κ z)
    (hne : m0 κ ≠ m1 κ)
    (hlt : ε κ r < P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
      P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toAuthProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fauth dom).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fauth dom).toProtocol S fuelI
      ⟨∅, mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1 post1 m0 m1, z⟩ κ =
      PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fauth dom).toProtocol S ∅ _ κ z
      (eval_exec_fauth_mitmSubstEnv_eq_pure_false dom P pre0 post0 pre1 post1 m0 m1 S κ z hne)
      (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toAuthProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_mitmSubstEnv AuthInput.send AuthInput.recv P pre0 post0 pre1 post1 m0 m1
        κ z)
      (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, PlainChannelProtocol.toAuthProtocol,
    eval_exec_real_mitmSubstEnv authInputToOp AuthInput.send AuthInput.recv
      (fun _ => rfl) rfl] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` MITM message-substitution refutation against `fsmt dom` for
arbitrary unbounded simulators `S` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainChannel_fsmt_subst_typedPush_indistinguishableWithin_of_lt
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (pre0 post0 pre1 post1 : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r ⟨∅, mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1 post1 m0 m1, z⟩)
    (hfR : ucPullBridgeFuel
      ((pre0 κ).length + (post0 κ).length + (pre1 κ).length + (post1 κ).length + 2) 1 ≤ fuelR κ z)
    (hne : m0 κ ≠ m1 κ)
    (hlt : ε κ r < P.acceptProb κ (pre0 κ) (post0 κ) (m0 κ) *
      P.acceptProb κ (pre1 κ) (post1 κ) (m1 κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toSmtProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fsmt dom).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd := hInd κ r _ hW
  have hid : ucTypedPushGame (fsmt dom).toProtocol S fuelI
      ⟨∅, mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1 post1 m0 m1, z⟩ κ =
      PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fsmt dom).toProtocol S ∅ _ κ z
      (eval_exec_fsmt_mitmSubstEnv_eq_pure_false dom P pre0 post0 pre1 post1 m0 m1 S κ z hne)
      (fuelI κ z)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toSmtProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_mitmSubstEnv SmtInput.send SmtInput.recv P pre0 post0 pre1 post1 m0 m1
        κ z)
      (Machine.isExtQueryBounded_id _) hfR,
    hid, Game.advantage_pure_false, ucGame, PlainChannelProtocol.toSmtProtocol,
    eval_exec_real_mitmSubstEnv smtInputToOp SmtInput.send SmtInput.recv
      (fun _ => rfl) rfl] at hbd
  exact not_lt_of_ge hbd hlt

/-- Concrete `ucTypedPushGame` MITM confidentiality-extraction refutation against `fsmt dom` for
arbitrary unbounded simulators `S` and arbitrary ideal fuel schedules `fuelI`: because timeout maps
to `false`, ideal `true`-probability is unconditionally at most `1/2` by
`eval_run_ucTypedPushSystem_some_le`. -/
public theorem not_plainChannel_fsmt_extract_typedPush_indistinguishableWithin_of_lt
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (m0 m1 : ℕ → List Bool)
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
    {Within : ℕ → Resource → UCTest 2 SmtInput (List Bool)
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hW : Within κ r ⟨∅, extractSmtEnv P preSched postSched m0 m1, z⟩)
    (hfR : ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ z)
    (hne : m0 κ ≠ m1 κ) (hd0 : dom κ (m0 κ) = true) (hd1 : dom κ (m1 κ) = true)
    (hgap : 1 + 2 * ε κ r <
      P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) +
        P.acceptProb κ (preSched κ) (postSched κ) (m1 κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toSmtProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fsmt dom).toProtocol S fuelI) Within ε := fun hInd => by
  have hbd : (Game.advantage
      (ucTypedPushGame P.toSmtProtocol (dummyAdversary 2 _ _) fuelR
        ⟨∅, extractSmtEnv P preSched postSched m0 m1, z⟩ κ)
      (ucTypedPushGame (fsmt dom).toProtocol S fuelI
        ⟨∅, extractSmtEnv P preSched postSched m0 m1, z⟩ κ) : ℝ) ≤ ε κ r := by
    exact_mod_cast hInd κ r _ hW
  have hid_le : (ucTypedPushGame (fsmt dom).toProtocol S fuelI
      ⟨∅, extractSmtEnv P preSched postSched m0 m1, z⟩ κ).succProbability ≤ (1 / 2 : ℝ≥0) := by
    rw [Game.succProbability, ucTypedPushGame, eval_typedPushGame_true]
    have hle := eval_run_ucTypedPushSystem_some_le (fsmt dom).toProtocol S ∅
      (extractSmtEnv P preSched postSched m0 m1) κ z (fuelI κ z) true
    rw [eval_exec_fsmt_extractSmtEnv_eq_uniform dom P preSched postSched m0 m1 S κ z hd0 hd1,
      ProbComp.eval_uniform, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat] at hle
    exact (ENNReal.toNNReal_mono (by norm_num) hle).trans_eq (by
      rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div])
  have hreal : (ucTypedPushGame P.toSmtProtocol (dummyAdversary 2 _ _) fuelR
      ⟨∅, extractSmtEnv P preSched postSched m0 m1, z⟩ κ).succProbability =
      (P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) +
        (1 - P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ))) / 2 := by
    rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z⟩) P.toSmtProtocol (dummyAdversary 2 _ _) fuelR
        (isExtQueryBounded_extractSmtEnv P preSched postSched m0 m1 κ z)
        (Machine.isExtQueryBounded_id _) hfR,
      ucGame, succProbability_exec_real_extractSmtEnv]
  have hdisj : (P.acceptProb κ (preSched κ) (postSched κ) (m1 κ) : ℝ) +
      (P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) : ℝ) ≤ 1 := by
    exact_mod_cast acceptProb_add_recvProb_le_one P κ (preSched κ) (postSched κ) hne.symm
  have hrec : P.recvProb κ (preSched κ) (postSched κ) (m1 κ) (m0 κ) ≤ 1 := by
    rw [PlainChannelProtocol.recvProb]
    exact (ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq
      ENNReal.toNNReal_one
  rw [Game.coe_advantage, hreal] at hbd
  have hidR : ((ucTypedPushGame (fsmt dom).toProtocol S fuelI
      ⟨∅, extractSmtEnv P preSched postSched m0 m1, z⟩ κ).succProbability : ℝ) ≤ 1 / 2 := by
    exact_mod_cast hid_le
  have hgapR : (1 : ℝ) + 2 * ε κ r <
      (P.acceptProb κ (preSched κ) (postSched κ) (m0 κ) : ℝ) +
        (P.acceptProb κ (preSched κ) (postSched κ) (m1 κ) : ℝ) := by exact_mod_cast hgap
  have hsub := (le_abs_self _).trans hbd
  rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hrec, NNReal.coe_one,
    NNReal.coe_ofNat] at hsub
  linarith

/-- Asymptotic per-`(C, Z)` statistical impossibility against `fauth dom` in `ucTypedPushGame`. -/
public theorem not_plainChannel_fauth_typedPush_negligible
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (hIn0 : ∀ κ s, (P.onInput0 κ (some (msg κ)) s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    (fuelR fuelI : ℕ → List Bool → ℕ) {z₀ : List Bool}
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ z₀)
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (preSched κ) (postSched κ) (msg κ))
    (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
      (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 AuthInput (List Bool)
          (RoutedNetQ 2 AuthInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toAuthProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fauth dom).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  intro hall
  obtain ⟨ν, hν, hbd⟩ := hall ∅ (forgeEnv AuthInput.recv P preSched postSched msg)
    (p0 + pB * (pStep + 1)) (fun κ z =>
      (isQueryBounded_forgeEnv AuthInput.recv P preSched postSched msg κ z
        (h0 κ) (hIn0 κ) (hS0 κ) (hR0 κ)).mono <| by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ)) _)
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, h1, h2, hfuel⟩ := (hacc.and (hsmall.and hfR)).exists
  have hle := hbd κ z₀
  have hid : ucTypedPushGame (fauth dom).toProtocol S fuelI
      ⟨∅, forgeEnv AuthInput.recv P preSched postSched msg, z₀⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fauth dom).toProtocol S ∅ _ κ z₀
      (eval_exec_fauth_forgeEnv_eq_pure_false dom P preSched postSched msg S κ z₀) (fuelI κ z₀)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z₀⟩) P.toAuthProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgeEnv AuthInput.recv P preSched postSched msg κ z₀)
      (Machine.isExtQueryBounded_id _) hfuel,
    hid, Game.advantage_pure_false, ucGame, PlainChannelProtocol.toAuthProtocol,
    eval_exec_real_forgeEnv authInputToOp AuthInput.recv rfl] at hle
  exact not_lt_of_ge (h1.trans hle) h2

/-- Asymptotic per-`(C, Z)` statistical impossibility against `fsmt dom` in `ucTypedPushGame`. -/
public theorem not_plainChannel_fsmt_typedPush_negligible
    (dom : ℕ → List Bool → Bool) (P : PlainChannelProtocol S0 S1 Msg)
    (preSched postSched : ℕ → List ChannelRelayDir) (msg : ℕ → List Bool)
    (p0 pStep pB : Polynomial ℕ)
    (h0 : ∀ κ, (P.init0 κ).IsQueryBounded (p0.eval κ))
    (hIn0 : ∀ κ s, (P.onInput0 κ (some (msg κ)) s).IsQueryBounded (pStep.eval κ))
    (hS0 : ∀ κ s, (P.send0 κ s).IsQueryBounded (pStep.eval κ))
    (hR0 : ∀ κ m s, (P.recv0 κ m s).IsQueryBounded (pStep.eval κ))
    (hpB : ∀ κ, (preSched κ).length + (postSched κ).length + 1 ≤ pB.eval κ)
    (fuelR fuelI : ℕ → List Bool → ℕ) {z₀ : List Bool}
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((preSched κ).length + (postSched κ).length + 1) 1 ≤ fuelR κ z₀)
    {c : ℝ≥0} (hc : 0 < c)
    (hacc : ∀ᶠ κ in Filter.atTop, c ≤ P.acceptProb κ (preSched κ) (postSched κ) (msg κ))
    (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
      (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg))) :
    ¬ ∀ (C : Finset (Fin 2))
        (Z : Environment 2 SmtInput (List Bool)
          (RoutedNetQ 2 SmtInput (PlainChannelNetQ Msg)) (RoutedNetR (List Bool) (Option Msg)))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toSmtProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fsmt dom).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ν κ := by
  intro hall
  obtain ⟨ν, hν, hbd⟩ := hall ∅ (forgeEnv SmtInput.recv P preSched postSched msg)
    (p0 + pB * (pStep + 1)) (fun κ z =>
      (isQueryBounded_forgeEnv SmtInput.recv P preSched postSched msg κ z
        (h0 κ) (hIn0 κ) (hS0 κ) (hR0 κ)).mono <| by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpB κ)) _)
  have hsmall : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν 0).eventually_lt_const hc
  obtain ⟨κ, h1, h2, hfuel⟩ := (hacc.and (hsmall.and hfR)).exists
  have hle := hbd κ z₀
  have hid : ucTypedPushGame (fsmt dom).toProtocol S fuelI
      ⟨∅, forgeEnv SmtInput.recv P preSched postSched msg, z₀⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fsmt dom).toProtocol S ∅ _ κ z₀
      (eval_exec_fsmt_forgeEnv_eq_pure_false dom P preSched postSched msg S κ z₀) (fuelI κ z₀)
  rw [ucTypedPushGame_eq_ucGame (test := ⟨∅, _, z₀⟩) P.toSmtProtocol (dummyAdversary 2 _ _) fuelR
      (isExtQueryBounded_forgeEnv SmtInput.recv P preSched postSched msg κ z₀)
      (Machine.isExtQueryBounded_id _) hfuel,
    hid, Game.advantage_pure_false, ucGame, PlainChannelProtocol.toSmtProtocol,
    eval_exec_real_forgeEnv smtInputToOp SmtInput.recv rfl] at hle
  exact not_lt_of_ge (h1.trans hle) h2

end Lift

/-! ### 3. Closed non-vacuous witnesses -/

private def plainForwardChannelProtocol :
    PlainChannelProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | some m => pure (none, some m)
    | none => pure (none, s)
  onInput1 _ x s :=
    match x with
    | none => pure (s, none)
    | some _ => pure (none, s)
  send0 _ s := pure (s, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

private noncomputable def halfChannelProtocol :
    PlainChannelProtocol (Option (List Bool)) (Option (List Bool)) (List Bool) where
  init0 _ := pure none
  init1 _ := pure none
  onInput0 _ x s :=
    match x with
    | some m => pure (none, some m)
    | none => pure (none, s)
  onInput1 _ x s :=
    match x with
    | none => pure (s, none)
    | some _ => pure (none, s)
  send0 _ s := do
    let b ← ProbComp.uniform Bool
    pure (if b then s else none, none)
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m _ := pure (some m)

private theorem plainForwardChannelProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    plainForwardChannelProtocol.acceptProb κ [] [.toRecv] m = 1 := by
  rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
    PlainChannelProtocol.acceptOutGame]
  have h : (ProbComp.eval do
      let s0 ← plainForwardChannelProtocol.init0 κ
      let s1 ← plainForwardChannelProtocol.init1 κ
      let (s0, s1) ← runDirectSched plainForwardChannelProtocol κ [] s0 s1
      let (_, s0) ← plainForwardChannelProtocol.onInput0 κ (some m) s0
      let (_, s1) ← runDirectSched plainForwardChannelProtocol κ [.toRecv] s0 s1
      let (out, _) ← plainForwardChannelProtocol.onInput1 κ none s1
      pure out) = PMF.pure (some m) := by
    simp [plainForwardChannelProtocol, runDirectSched, UC.runDirectSched]
  rw [h, PMF.pure_map]
  simp [Game.succProbability]

private theorem halfChannelProtocol_acceptProb (κ : ℕ) (m : List Bool) :
    halfChannelProtocol.acceptProb κ [] [.toRecv] m = (1 / 2 : ℝ≥0) := by
  rw [PlainChannelProtocol.acceptProb, PlainChannelProtocol.acceptGame,
    PlainChannelProtocol.acceptOutGame]
  have h : ((ProbComp.eval do
      let s0 ← halfChannelProtocol.init0 κ
      let s1 ← halfChannelProtocol.init1 κ
      let (s0, s1) ← runDirectSched halfChannelProtocol κ [] s0 s1
      let (_, s0) ← halfChannelProtocol.onInput0 κ (some m) s0
      let (_, s1) ← runDirectSched halfChannelProtocol κ [.toRecv] s0 s1
      let (out, _) ← halfChannelProtocol.onInput1 κ none s1
      pure out).map fun out => decide (out = some m)) = (ProbComp.uniform Bool).eval := by
    simp only [halfChannelProtocol, runDirectSched, UC.runDirectSched, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map]
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_pure _)
    cases b <;> simp
  rw [h]
  simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Honest-run completion for `fauth` at `fuelR = 17 = ucPullBridgeFuel 4 1`.
private example :
    (run (ucTypedPushSystem plainForwardChannelProtocol.toAuthProtocol
        (dummyAdversary 2 _ _) ∅
        (honestEnv AuthInput.send AuthInput.recv (List Bool)
          (fun _ => []) (fun _ => [.toRecv]) (fun _ => [])) 0)
      [] 17).eval = PMF.pure (some true) := by
  rw [PlainChannelProtocol.toAuthProtocol,
    eval_run_honestEnv_real_typedPush authInputToOp AuthInput.send AuthInput.recv
      (fun _ => rfl) rfl plainForwardChannelProtocol
      (fun _ => []) (fun _ => [.toRecv]) (fun _ => []) 0 [] (by decide)]
  rw [PlainChannelProtocol.acceptGame, PlainChannelProtocol.acceptOutGame]
  simp [plainForwardChannelProtocol, runDirectSched, UC.runDirectSched]

-- Closed concrete `ucTypedPushGame` refutations on `halfChannelProtocol` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2`, `fuelR = 9 = ucPullBridgeFuel 2 1`) and `plainForwardChannelProtocol`
-- (`extractSmtEnv`, `eps = 1/4`, `1 + 2*(1/4) = 3/2 < 2`).
private example :
    0 < halfChannelProtocol.acceptProb 0 [] [.toRecv] [] ∧
      halfChannelProtocol.acceptProb 0 [] [.toRecv] [] < 1 ∧
      (∀ (S : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool))
          (RoutedNetQ 2 AuthInput (PlainChannelNetQ (List Bool)))
          (RoutedNetR (List Bool) (Option (List Bool))))
        (fuelI : ℕ → List Bool → ℕ),
        ¬ Game.IndistinguishableWithin
            (ucTypedPushGame halfChannelProtocol.toAuthProtocol (dummyAdversary 2 _ _)
              (fun _ _ => 9))
            (ucTypedPushGame (fauth fun κ w => w.length == κ).toProtocol S fuelI)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      (∀ (S : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus
          (RoutedNetQ 2 SmtInput (PlainChannelNetQ (List Bool)))
          (RoutedNetR (List Bool) (Option (List Bool))))
        (fuelI : ℕ → List Bool → ℕ),
        ¬ Game.IndistinguishableWithin
            (ucTypedPushGame plainForwardChannelProtocol.toSmtProtocol (dummyAdversary 2 _ _)
              (fun _ _ => 9))
            (ucTypedPushGame (fsmt fun κ w => w.length == κ).toProtocol S fuelI)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))) :=
  ⟨by
     rw [halfChannelProtocol_acceptProb]
     norm_num,
   by
     rw [halfChannelProtocol_acceptProb]
     norm_num,
   fun S fuelI =>
     not_plainChannel_fauth_typedPush_indistinguishableWithin_of_lt _ halfChannelProtocol
       (fun _ => []) (fun _ => [.toRecv]) (fun κ => List.replicate κ false) S
       (κ := 0) (r := ()) (z := []) trivial (by decide)
       (by
         rw [halfChannelProtocol_acceptProb]
         norm_num),
   fun S fuelI =>
     not_plainChannel_fsmt_extract_typedPush_indistinguishableWithin_of_lt _
       plainForwardChannelProtocol (fun _ => []) (fun _ => [.toRecv])
       (fun _ => [false]) (fun _ => [true]) S
       (κ := 1) (r := ()) (z := []) trivial (by decide)
       (by decide) (by decide) (by decide)
       (by rw [plainForwardChannelProtocol_acceptProb, plainForwardChannelProtocol_acceptProb]
           norm_num)⟩

end Cslib.Crypto.Protocols.UC.ChannelImpossibility.TypedPush
