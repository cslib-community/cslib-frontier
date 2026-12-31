/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete

/-!
# Typed-Push (`UC.TypedPush`) Lift of Plain-Model UC Coin-Tossing Impossibility

Lifts the Canetti-Fischlin plain-model coin-tossing impossibility trade-off of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/CoinTossing.lean` into the statically typed
three-role pull-to-push embedding `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`).

Because both `corruptParty1Env` and `corruptParty0Env` issue at most `5` external oracle queries
(`isExtQueryBounded_corruptParty1Env`, `isExtQueryBounded_corruptParty0Env`), exact pull-to-push
output equality (`eval_exec_ucTypedPushSystem`) holds once the real scheduler fuel meets
`ucPullBridgeFuel 5 1 = 21` and each ideal simulator's scheduler fuel meets
`ucPullBridgeFuel 5 t = 10 * t + 11` for its per-activation external-query bound `t`.

## Scope and model boundaries

- Every theorem applies strictly to the embedded pull-model wrappers (`ucEnvComp`, `ucAdvComp`,
  `ucProtoComp`) inside `ucTypedPushSystem`, not to arbitrary native `PushComponent` adversaries
  or arbitrary native `EnvComponent` environments.
- Simulators are fixed before the environment (parameterized only by `(kappa, C)`), and
  `PlainCoinTossScheme` covers bilateral three-message plain-model protocols over `Execution.lean`
  with call-bounded (not PPT ITM) resource budgets.
- No equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.two_mul_agreeProb_le_one_add_typedPush_advantage`:
  quantitative Canetti-Fischlin trade-off directly on `ucTypedPushSystem` executions at explicit
  pull-bridge fuel budgets.
* `Cslib.Crypto.Protocols.UC.TypedPush.agreeProb_le_of_typedPush_indistinguishableWithin`:
  concrete `Game.IndistinguishableWithin` lower bound on `ucTypedPushGame` under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_ucTypedPushGame_indistinguishableWithin_fcoin`:
  concrete refutation of single-simulator `ucTypedPushGame` realization of `fcoin`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_emulatesDummy_fcoin`: unconditional
  asymptotic impossibility directly over the `ucTypedPushSystem` dummy-emulation quantifier.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: background
  on straight-line equivocation impossibility in the plain model.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution and
  single-token activation (background only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

section TypedPushImpossibility

variable {M1 M2 M3 St0 St1 : Type} [DecidableEq M1] [DecidableEq M2] [DecidableEq M3]

/-- **Typed-Push Quantitative Canetti-Fischlin Trade-Off:** once real fuel meets
`ucPullBridgeFuel 5 1` (`= 21`) and ideal fuels meet `ucPullBridgeFuel 5 t1` and
`ucPullBridgeFuel 5 t0` for the per-activation external-query bounds `t1, t0` of `S_1 kappa {1}`
and `S_0 kappa {0}`, `2 * scheme.agreeProb kappa` is bounded by `1` plus twice the `C = {1}`
typed-push advantage and the two `C = {0}` typed-push advantages. -/
theorem two_mul_agreeProb_le_one_add_typedPush_advantage
    (scheme : PlainCoinTossScheme M1 M2 M3 St0 St1)
    (S₁ S₀ : PlainCoinTossSim M1 M2 M3) (κ : ℕ) (z : List Bool)
    {t₁ t₀ fuelR fuelI₁ fuelI₀ : ℕ}
    (hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) t₁)
    (hS₀ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle q).run s) t₀)
    (hfuelR : ucPullBridgeFuel 5 1 ≤ fuelR)
    (hfuelI₁ : ucPullBridgeFuel 5 t₁ ≤ fuelI₁)
    (hfuelI₀ : ucPullBridgeFuel 5 t₀ ≤ fuelI₀) :
    2 * scheme.agreeProb κ ≤
      1 +
      2 * Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
          (corruptParty1Env scheme) κ) z fuelR).eval
        (exec (ucTypedPushSystem fcoin.toProtocol S₁ {1}
          (corruptParty1Env scheme) κ) z fuelI₁).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptParty0Env S₁ false) κ) z fuelR).eval
        (exec (ucTypedPushSystem fcoin.toProtocol S₀ {0}
          (corruptParty0Env S₁ false) κ) z fuelI₀).eval +
      Game.advantage
        (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
          (corruptParty0Env S₁ true) κ) z fuelR).eval
        (exec (ucTypedPushSystem fcoin.toProtocol S₀ {0}
          (corruptParty0Env S₁ true) κ) z fuelI₀).eval := by
  rw [eval_exec_ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {1}
      (corruptParty1Env scheme) κ z (isExtQueryBounded_corruptParty1Env scheme κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem fcoin.toProtocol S₁ {1}
      (corruptParty1Env scheme) κ z (isExtQueryBounded_corruptParty1Env scheme κ z) hS₁ hfuelI₁,
    eval_exec_ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptParty0Env S₁ false) κ z (isExtQueryBounded_corruptParty0Env S₁ false κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem fcoin.toProtocol S₀ {0}
      (corruptParty0Env S₁ false) κ z (isExtQueryBounded_corruptParty0Env S₁ false κ z) hS₀ hfuelI₀,
    eval_exec_ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) {0}
      (corruptParty0Env S₁ true) κ z (isExtQueryBounded_corruptParty0Env S₁ true κ z)
      (Machine.isExtQueryBounded_id _) hfuelR,
    eval_exec_ucTypedPushSystem fcoin.toProtocol S₀ {0}
      (corruptParty0Env S₁ true) κ z (isExtQueryBounded_corruptParty0Env S₁ true κ z) hS₀ hfuelI₀]
  exact two_mul_agreeProb_le_one_add_advantage scheme S₁ S₀ κ z

/-- **Concrete `UC.TypedPush` `Game.IndistinguishableWithin` Trade-Off:** under `ucWithinCalls`,
concrete typed-push indistinguishability at `C = {1}` (simulator `S_1` with total-call budget
`t1`, error `eps_1`) and `C = {0}` (simulator `S_0` with external-query budget `t0`, error
`eps_0`) with fuels meeting `ucPullBridgeFuel 5 1`, `ucPullBridgeFuel 5 t1`, and
`ucPullBridgeFuel 5 t0` forces
`scheme.agreeProb kappa <= 1 / 2 + eps_1 kappa (p2 + pF + 5) + eps_0 kappa (4 * t1 + 5)`. -/
theorem agreeProb_le_of_typedPush_indistinguishableWithin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {S₁ S₀ : PlainCoinTossSim M1 M2 M3} {κ p2 pF t₁ t₀ : ℕ} (z : List Bool)
    {fuelR fuelI₁ fuelI₀ : ℕ → List Bool → ℕ} {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h2 : ∀ m1, (scheme.round2 κ m1).IsQueryBounded p2)
    (hF : ∀ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded pF)
    (hS₁ : (S₁ κ {1}).IsBounded t₁)
    (hS₀ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₀ κ {0}).handle q).run s) t₀)
    (hfuelR : ucPullBridgeFuel 5 1 ≤ fuelR κ z)
    (hfuelI₁ : ucPullBridgeFuel 5 t₁ ≤ fuelI₁ κ z)
    (hfuelI₀ : ucPullBridgeFuel 5 t₀ ≤ fuelI₀ κ z)
    (h1 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame fcoin.toProtocol S₁ fuelI₁) ucWithinCalls ε₁)
    (h0 : Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame fcoin.toProtocol S₀ fuelI₀) ucWithinCalls ε₀) :
    scheme.agreeProb κ ≤ 1 / 2 + ε₁ κ (p2 + pF + 5) + ε₀ κ (4 * t₁ + 5) := by
  have htr := two_mul_agreeProb_le_one_add_typedPush_advantage scheme S₁ S₀ κ z
    hS₁.isExtQueryBounded hS₀ hfuelR hfuelI₁ hfuelI₀
  have hr1 := h1 κ (p2 + pF + 5) ⟨{1}, corruptParty1Env scheme, z⟩
    (isQueryBounded_corruptParty1Env h2 hF z)
  have hcF := h0 κ (4 * t₁ + 5) ⟨{0}, corruptParty0Env S₁ false, z⟩
    (isQueryBounded_corruptParty0Env hS₁ false z)
  have hcT := h0 κ (4 * t₁ + 5) ⟨{0}, corruptParty0Env S₁ true, z⟩
    (isQueryBounded_corruptParty0Env hS₁ true z)
  simp only [ucTypedPushGame, typedPushGame] at hr1 hcF hcT
  exact half_add_of_two_mul_le htr hr1 hcF hcT

/-- **Concrete Single-Simulator `UC.TypedPush` Refutation:** if `S` has per-activation call budget
`tS` on `{0}` and `{1}`, fuels satisfy `ucPullBridgeFuel 5 1 <= fuelR kappa z` and
`ucPullBridgeFuel 5 tS <= fuelI kappa z`, and
`1 / 2 + eps kappa (p2 + pF + 5) + eps kappa (4 * tS + 5) < scheme.agreeProb kappa`, then
`ucTypedPushGame scheme.toProtocol dummy fuelR` is not `(ucWithinCalls, eps)`-indistinguishable
from `ucTypedPushGame fcoin.toProtocol S fuelI`. -/
theorem not_ucTypedPushGame_indistinguishableWithin_fcoin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    (S : PlainCoinTossSim M1 M2 M3) {κ p2 pF tS : ℕ} (z : List Bool)
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (h2 : ∀ m1, (scheme.round2 κ m1).IsQueryBounded p2)
    (hF : ∀ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded pF)
    (hS₁ : (S κ {1}).IsBounded tS) (hS₀ : (S κ {0}).IsBounded tS)
    (hfuelR : ucPullBridgeFuel 5 1 ≤ fuelR κ z)
    (hfuelI : ucPullBridgeFuel 5 tS ≤ fuelI κ z)
    (hgap : 1 / 2 + ε κ (p2 + pF + 5) + ε κ (4 * tS + 5) < scheme.agreeProb κ) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame scheme.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame fcoin.toProtocol S fuelI) ucWithinCalls ε := fun h =>
  not_lt_of_ge
    (agreeProb_le_of_typedPush_indistinguishableWithin z h2 hF hS₁
      hS₀.isExtQueryBounded hfuelR hfuelI hfuelI h h)
    hgap

/-- **Asymptotic `UC.TypedPush` Plain-Model Impossibility:** no plain-model three-message
coin-tossing scheme with polynomial-call-bounded party-1 computation admits a
polynomial-call-bounded simulator `S` making embedded `ucTypedPushSystem` executions against
`dummyAdversary` negligibly close at pull-bridge fuel
`ucPullBridgeFuel (pZ.eval kappa) (max 1 (pS.eval kappa))` (with no completeness hypothesis). -/
theorem not_typedPush_emulatesDummy_fcoin
    {scheme : PlainCoinTossScheme M1 M2 M3 St0 St1}
    {p2 pF : Polynomial ℕ}
    (h2 : ∀ κ m1, (scheme.round2 κ m1).IsQueryBounded (p2.eval κ))
    (hF : ∀ κ st1 m3, (scheme.finish1 κ st1 m3).IsQueryBounded (pF.eval κ)) :
    ¬ ∃ (S : PlainCoinTossSim M1 M2 M3) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput
              (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ M1 M2 M3))
              (RoutedNetR CoinTossOutput (PlainCoinTossNetR M1 M2 M3))),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
              Game.advantage
                (exec (ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) C Z κ)
                  z fuel).eval
                (exec (ucTypedPushSystem fcoin.toProtocol S C Z κ) z fuel).eval ≤ ν κ := by
  rintro ⟨S, pS, hS_poly, hsim⟩
  obtain ⟨εE, hεE_neg, hεE⟩ := hsim 10
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (p2 + pF + 5)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (4 * pS + 5)
  have ht : Filter.Tendsto (fun κ => εE κ + (ε₁ κ + ε₀ κ)) Filter.atTop (nhds 0) := by
    simpa only [Pi.add_apply, pow_zero, one_mul] using (hεE_neg.add (hε₁_neg.add hε₀_neg)) 0
  obtain ⟨κ, hκ_lt⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)).exists
  let fuelE := ucPullBridgeFuel ((10 : Polynomial ℕ).eval κ) (max 1 (pS.eval κ))
  let fuel₁ := ucPullBridgeFuel ((p2 + pF + 5).eval κ) (max 1 (pS.eval κ))
  let fuel₀ := ucPullBridgeFuel ((4 * pS + 5).eval κ) (max 1 (pS.eval κ))
  let fuel := max fuelE (max fuel₁ fuel₀)
  have h5₁ : 5 ≤ (p2 + pF + 5).eval κ := by
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]; omega
  have hfR : ucPullBridgeFuel 5 1 ≤ fuel :=
    ((ucPullBridgeFuel_mono h5₁ (le_max_left 1 _)).trans (le_max_left fuel₁ fuel₀)).trans
      (le_max_right fuelE _)
  have hfI : ucPullBridgeFuel 5 (pS.eval κ) ≤ fuel :=
    ((ucPullBridgeFuel_mono h5₁ (le_max_right 1 _)).trans (le_max_left fuel₁ fuel₀)).trans
      (le_max_right fuelE _)
  have hfE₁ : ucPullBridgeFuel 10 1 ≤ fuel := by
    refine (ucPullBridgeFuel_mono ?_ (le_max_left 1 _)).trans (le_max_left fuelE _)
    simp only [Polynomial.eval_ofNat]; exact le_rfl
  have hfEI : ucPullBridgeFuel 10 (pS.eval κ) ≤ fuel := by
    refine (ucPullBridgeFuel_mono ?_ (le_max_right 1 _)).trans (le_max_left fuelE _)
    simp only [Polynomial.eval_ofNat]; exact le_rfl
  have htr := two_mul_agreeProb_le_one_add_typedPush_advantage scheme S S κ []
    (hS_poly κ {1}).isExtQueryBounded (hS_poly κ {0}).isExtQueryBounded hfR hfI hfI
  have hZE : (honestDisagreeEnv (M1 := M1) (M2 := M2) (M3 := M3)).PolyBounded 10 := fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_honestDisagreeEnv κ' z'
  have hZ1 : (corruptParty1Env scheme).PolyBounded (p2 + pF + 5) := fun κ' z' => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      isQueryBounded_corruptParty1Env (h2 κ') (hF κ') z'
  have hZ0 (b : Bool) : (corruptParty0Env S b).PolyBounded (4 * pS + 5) := fun κ' z' => by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
      isQueryBounded_corruptParty0Env (hS_poly κ' {1}) b z'
  have hrE := hεE ∅ _ hZE κ [] (le_max_left fuelE (max fuel₁ fuel₀))
  rw [eval_exec_ucTypedPushSystem scheme.toProtocol (dummyAdversary 2 _ _) ∅
      honestDisagreeEnv κ [] (isExtQueryBounded_honestDisagreeEnv κ [])
      (Machine.isExtQueryBounded_id _) hfE₁,
    eval_exec_ucTypedPushSystem fcoin.toProtocol S ∅ honestDisagreeEnv κ []
      (isExtQueryBounded_honestDisagreeEnv κ []) (hS_poly κ ∅).isExtQueryBounded hfEI] at hrE
  have hdisagree : 1 - scheme.agreeProb κ ≤ εE κ :=
    (advantage_honestDisagreeEnv scheme S κ []).symm.trans_le hrE
  have hr1 := hε₁ {1} _ hZ1 κ []
    ((le_max_left fuel₁ fuel₀).trans (le_max_right fuelE (max fuel₁ fuel₀)))
  have hcF := hε₀ {0} _ (hZ0 false) κ []
    ((le_max_right fuel₁ fuel₀).trans (le_max_right fuelE (max fuel₁ fuel₀)))
  have hcT := hε₀ {0} _ (hZ0 true) κ []
    ((le_max_right fuel₁ fuel₀).trans (le_max_right fuelE (max fuel₁ fuel₀)))
  have hagree : scheme.agreeProb κ ≤ 1 / 2 + (ε₁ κ + ε₀ κ) := by
    simpa only [add_assoc] using half_add_of_two_mul_le htr hr1 hcF hcT
  have h1 : (1 : ℝ≥0) ≤ 1 / 2 + (εE κ + (ε₁ κ + ε₀ κ)) := by
    calc (1 : ℝ≥0) ≤ scheme.agreeProb κ + εE κ := tsub_le_iff_left.mp hdisagree
      _ ≤ (1 / 2 + (ε₁ κ + ε₀ κ)) + εE κ := add_le_add hagree le_rfl
      _ = 1 / 2 + (εE κ + (ε₁ κ + ε₀ κ)) := by ring
  have hhalf : (1 / 2 : ℝ≥0) ≤ εE κ + (ε₁ κ + ε₀ κ) := le_of_add_le_add_left
    (a := (1 / 2 : ℝ≥0)) (by simpa only [show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by ring] using h1)
  exact not_lt_of_ge hhalf hκ_lt

end TypedPushImpossibility

/-! ### Closed non-vacuous witnesses -/

private example (S : PlainCoinTossSim Bool Unit Unit)
    (hS₁ : (S 0 {1}).IsBounded 0) (hS₀ : (S 0 {0}).IsBounded 0) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame senderChoiceCoinScheme.toProtocol (dummyAdversary 2 _ _)
        (fun _ _ => 21))
      (ucTypedPushGame fcoin.toProtocol S (fun _ _ => 11)) ucWithinCalls (fun _ _ => 1 / 8) := by
  refine not_ucTypedPushGame_indistinguishableWithin_fcoin S (p2 := 0) (pF := 0) (tS := 0) []
    (fun _ => OracleComp.IsCostBounded.pure _ _)
    (fun _ _ => OracleComp.IsCostBounded.pure _ _)
    hS₁ hS₀ (by decide) (by decide) ?_
  rw [senderChoiceCoinScheme_agreeProb]
  norm_num

private example :
    ¬ ∃ (S : PlainCoinTossSim Bool Unit Unit) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput
              (RoutedNetQ 2 CoinTossInput (PlainCoinTossNetQ Bool Unit Unit))
              (RoutedNetR CoinTossOutput (PlainCoinTossNetR Bool Unit Unit))),
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
              ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
              Game.advantage
                (exec (ucTypedPushSystem senderChoiceCoinScheme.toProtocol
                  (dummyAdversary 2 _ _) C Z κ) z fuel).eval
                (exec (ucTypedPushSystem fcoin.toProtocol S C Z κ) z fuel).eval ≤ ν κ :=
  not_typedPush_emulatesDummy_fcoin (p2 := 0) (pF := 0)
    (fun _ _ => OracleComp.IsCostBounded.pure _ _)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ _)

end Cslib.Crypto.Protocols.UC.TypedPush
