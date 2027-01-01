/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.Defs
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.TypedPush
import CslibFrontier.Tactic.UpdateSimp

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC `fauthDuplex` Impossibility

This module lifts the plain-model unauthenticated-network UC impossibility and concrete
quantitative trade-offs for `fauthDuplex dom` from
`CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel` into the statically typed
three-role single-token push runtime `ucTypedPushSystem` / `ucTypedPushGame`, specializing
`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/TypedPush.lean` (which also
provides the polymorphic real completion laws `eval_run_honestEnv_real_typedPush`,
`eval_run_forgeEnv_real_typedPush`, and `eval_run_mitmEnv_real_typedPush`).

## Main results

* Unconditional concrete refutations in `ucTypedPushGame` for arbitrary unbounded simulators and
  arbitrary ideal fuel schedules (via `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`):
  `Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush`:
  `not_plainDuplex_forge_typedPush_indistinguishableWithin_of_lt`,
  `not_plainDuplex_tamper_typedPush_indistinguishableWithin_of_lt`.
* Unconditional sharp asymptotic per-`(C, Z)` impossibilities with non-negligible completeness
  and eventual bounds for arbitrary unbounded simulators and arbitrary ideal fuel schedules:
  `not_plainDuplex_forge_typedPush_negligible`,
  `not_plainDuplex_tamper_typedPush_negligible`.

## Scope and model boundary

Original formalization (no cited quantitative theorem) in the embedded pull-to-push wrapper
`ucTypedPushSystem` (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not arbitrary native `PushComponent`
or `EnvComponent` participants and not polynomial-time ITM UC [Canetti2020]. Inherits the
unauthenticated-network, no-setup, static-corruption `C = empty`, call-bounded statistical model of
`Impossibility.DuplexChannel`. The `ucPullBridgeFuel` bounds are sufficient rather than per-instance
minimal.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Crypto.Protocols.UC.DuplexChannel Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal ENNReal

section Lift

variable {S Msg : Type}

/-! ### 1. Concrete and sharp asymptotic `ucTypedPushGame` refutations -/

/-- Unconditional concrete `ucTypedPushGame` forgery refutation for arbitrary unbounded simulators
`Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainDuplex_forge_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol S Msg) (sc : ℕ → DuplexScenario)
    (sender : Fin 2) (Sim : DuplexAdv Msg)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (PlainDuplexNetQ Msg))
      (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : sender ≠ (sc κ).target) (hpred : (sc κ).pred none = false)
    (hW : Within κ r ⟨∅, forgeEnv P sc, z⟩)
    (hfR : ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (sc κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fauthDuplex dom).toProtocol Sim fuelI) Within ε :=
  MultiPartyPlain.TypedPush.not_forgeEnv_typedPush_indistinguishableWithin_of_lt
    (fauthDuplex dom) P sc Sim
    (eval_exec_fauthDuplex_forgeEnv_eq_pure_false dom P sc sender Sim κ z hne hpred) hW hfR hlt

/-- Unconditional concrete `ucTypedPushGame` two-session MITM message-substitution refutation for
arbitrary unbounded simulators `Sim` and arbitrary ideal fuel schedules `fuelI`. -/
public theorem not_plainDuplex_tamper_typedPush_indistinguishableWithin_of_lt {Resource : Type*}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : ℕ → DuplexScenario) (w₀ : List Bool) (Sim : DuplexAdv Msg)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (PlainDuplexNetQ Msg))
      (RoutedNetR (List Bool) (Option Msg)) → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    {κ : ℕ} {r : Resource} {z : List Bool}
    (hne : owner ≠ target) (htB : (scB κ).target = target)
    (hpredB0 : (scB κ).pred none = false) (hpredB1 : (scB κ).pred (some w₀) = false)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → DuplexCommittedTo w₀ q.2)
    (hPollA : (scA κ).target = owner → DuplexCommittedTo w₀ (scA κ).poll)
    (hW : Within κ r ⟨∅, mitmEnv P owner target scA scB, z⟩)
    (hfR : ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ z)
    (hlt : ε κ r < P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
        (ucTypedPushGame (fauthDuplex dom).toProtocol Sim fuelI) Within ε :=
  MultiPartyPlain.TypedPush.not_mitmEnv_typedPush_indistinguishableWithin_of_lt
    (fauthDuplex dom) P hne scA scB Sim
    (eval_exec_fauthDuplex_mitmEnv_eq_pure_false dom P owner target scA scB w₀ Sim κ z
      hne htB hpredB0 hpredB1 hA hPollA) hW hfR hlt

/-- Unconditional sharp asymptotic per-`(C, Z)` statistical impossibility against `fauthDuplex dom`
in `ucTypedPushGame` via single-session forgery (`forgeEnv`), for arbitrary unbounded `Sim` and
arbitrary `fuelI`. -/
public theorem not_plainDuplex_forge_typedPush_negligible (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol S Msg) (sc : ℕ → DuplexScenario) (sender : ℕ → Fin 2)
    (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ᶠ κ in Filter.atTop,
      ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStep : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ (sc κ).target (sc κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ᶠ κ in Filter.atTop, sender κ ≠ (sc κ).target)
    (hpred : ∀ᶠ κ in Filter.atTop, (sc κ).pred none = false)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop, ucPullBridgeFuel (sc κ).queryBound 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (sc κ)) (Sim : DuplexAdv Msg) :
    ¬ ∀ (C : Finset (Fin 2)) (Z : DuplexEnv Msg) (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fauthDuplex dom).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  MultiPartyPlain.TypedPush.not_forgeEnv_typedPush_negligible
    (fauthDuplex dom) P sc pInit pStep pB hInit hStep hpB fuelR fuelI hfR hacc Sim
    (by
      filter_upwards [hne, hpred] with κ h1 h2
      exact eval_exec_fauthDuplex_forgeEnv_eq_pure_false dom P sc (sender κ) Sim κ [] h1 h2)

/-- Unconditional sharp asymptotic per-`(C, Z)` statistical impossibility against `fauthDuplex dom`
in `ucTypedPushGame` via two-session MITM message substitution (`mitmEnv`), for arbitrary
unbounded `Sim` and arbitrary `fuelI`. -/
public theorem not_plainDuplex_tamper_typedPush_negligible (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : ℕ → DuplexScenario) (w₀ : ℕ → List Bool)
    (pInit pStep pB : Polynomial ℕ) (hne : owner ≠ target)
    (hInitA : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hInitB : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStepA : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ owner (scA κ) (pStep.eval κ))
    (hStepB : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ target (scB κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (htB : ∀ᶠ κ in Filter.atTop, (scB κ).target = target)
    (hpredB0 : ∀ᶠ κ in Filter.atTop, (scB κ).pred none = false)
    (hpredB1 : ∀ᶠ κ in Filter.atTop, (scB κ).pred (some (w₀ κ)) = false)
    (hA : ∀ᶠ κ in Filter.atTop,
      ∀ q ∈ (scA κ).inputs, q.1 = owner → DuplexCommittedTo (w₀ κ) q.2)
    (hPollA : ∀ᶠ κ in Filter.atTop,
      (scA κ).target = owner → DuplexCommittedTo (w₀ κ) (scA κ).poll)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfR : ∀ᶠ κ in Filter.atTop,
      ucPullBridgeFuel ((scA κ).queryBound + (scB κ).queryBound) 1 ≤ fuelR κ [])
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ))
    (Sim : DuplexAdv Msg) :
    ¬ ∀ (C : Finset (Fin 2)) (Z : DuplexEnv Msg) (pZ : Polynomial ℕ), Z.PolyBounded pZ →
        ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ κ z, Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fauthDuplex dom).toProtocol Sim fuelI ⟨C, Z, z⟩ κ) ≤ ν κ :=
  MultiPartyPlain.TypedPush.not_mitmEnv_typedPush_negligible
    (fauthDuplex dom) P hne scA scB pInit pStep pB hInitA hInitB hStepA hStepB hpB
    fuelR fuelI hfR hacc Sim
    (by
      filter_upwards [htB, hpredB0, hpredB1, hA, hPollA] with κ h1 h2 h3 h4 h5
      exact eval_exec_fauthDuplex_mitmEnv_eq_pure_false dom P owner target scA scB (w₀ κ)
        Sim κ [] hne h1 h2 h3 h4 h5)

end Lift

/-! ### 2. Closed non-vacuous fractional witness -/

private noncomputable def coinDuplexProtocol :
    PlainDuplexProtocol (Option (List Bool) × Option (List Bool)) (List Bool) where
  init _ _ := pure (none, none)
  onInput _ _ x s :=
    match x with
    | .send w => pure (none, (some w, s.2))
    | .recv => pure (s.2, s)
  send _ _ _ s := do
    let c ← ProbComp.uniform Bool
    pure (if c then s.1 else none, (none, s.2))
  recv _ _ _ m d := pure (d.1, d.2.orElse (fun _ => some m))

private def coinDuplexSc (dir : Fin 2) (w : List Bool) : DuplexScenario :=
  { preSched := []
    inputs := [(dir, .send w)]
    postSched := [(dir, 1 - dir)]
    target := 1 - dir
    poll := .recv
    pred := hasDeliveredWord w }

private theorem coinDuplexProtocol_acceptProb (dir : Fin 2) (w : List Bool) :
    coinDuplexProtocol.acceptProb 0 (coinDuplexSc dir w) = (1 / 2 : ℝ≥0) := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [coinDuplexSc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs,
      pure_bind]
    rw [initMap_pure_eq _ 0 (none, none) (fun _ => rfl)]
    fin_cases dir
    · simp only [coinDuplexProtocol, List.mem_finRange, ↓reduceIte,
        Function.update_self, pure_bind, bind_assoc]
      update_simp
      simp only [ProbComp.eval_bind]
      refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans (PMF.bind_pure _)
      cases c <;> simp [hasDeliveredWord]
    · simp only [coinDuplexProtocol, List.mem_finRange, ↓reduceIte,
        Function.update_self, pure_bind, bind_assoc]
      update_simp
      simp only [ProbComp.eval_bind]
      refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans (PMF.bind_pure _)
      cases c <;> simp [hasDeliveredWord]
  · simp only [Game.succProbability, ProbComp.eval_uniform,
      Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Closed concrete `ucTypedPushGame` refutation on fractional `coinDuplexProtocol` (`0 < 1/2 < 1`,
-- `eps = 1/4 < 1/2` via `forgeEnv`, `eps = 1/8 < 1/4` via `mitmEnv` tamper, arbitrary `Sim` and
-- `fuelI`).
private example (dom : ℕ → List Bool → Bool) :
    0 < coinDuplexProtocol.acceptProb 0 (coinDuplexSc 1 [true]) ∧
      coinDuplexProtocol.acceptProb 0 (coinDuplexSc 1 [true]) < 1 ∧
      (∀ (Sim : DuplexAdv (List Bool)) (fuelI : ℕ → List Bool → ℕ),
        ¬ Game.IndistinguishableWithin
            (ucTypedPushGame coinDuplexProtocol.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 17))
            (ucTypedPushGame (fauthDuplex dom).toProtocol Sim fuelI)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      (∀ (Sim : DuplexAdv (List Bool)) (fuelI : ℕ → List Bool → ℕ),
        ¬ Game.IndistinguishableWithin
            (ucTypedPushGame coinDuplexProtocol.toProtocol (dummyAdversary 2 _ _) (fun _ _ => 33))
            (ucTypedPushGame (fauthDuplex dom).toProtocol Sim fuelI)
            (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0))) := by
  have hhalf : ∀ dir w, coinDuplexProtocol.acceptProb 0 (coinDuplexSc dir w) = (1 / 2 : ℝ≥0) :=
    coinDuplexProtocol_acceptProb
  refine ⟨by norm_num [hhalf], by norm_num [hhalf], fun Sim fuelI =>
    not_plainDuplex_forge_typedPush_indistinguishableWithin_of_lt dom coinDuplexProtocol
      (fun _ => coinDuplexSc 1 [true]) 1 Sim (κ := 0) (r := ()) (z := []) (by decide) rfl
      trivial (by decide) (by norm_num [hhalf]),
    fun Sim fuelI =>
    not_plainDuplex_tamper_typedPush_indistinguishableWithin_of_lt dom coinDuplexProtocol 1 0
      (fun _ => coinDuplexSc 1 [false]) (fun _ => coinDuplexSc 1 [true]) [false] Sim
      (κ := 0) (r := ()) (z := []) (by decide) rfl rfl (by decide)
      (fun q hq _ => by
        simp only [coinDuplexSc, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl
        rfl)
      (fun h => absurd h (by decide)) trivial (by decide) (by norm_num [hhalf])⟩

end Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush
