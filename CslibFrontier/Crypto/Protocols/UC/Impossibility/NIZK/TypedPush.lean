/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.NIZK
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# `UC.TypedPush` Lift of the Plain-Model UC NIZK Impossibility Trade-Off

This module lifts the plain-model one-message UC NIZK quantitative trade-off, concrete
`Game.IndistinguishableWithin` lower bound, and asymptotic computational impossibility corollary
from `CslibFrontier/Crypto/Protocols/UC/Impossibility/NIZK.lean` into the statically typed
three-role single-token push runtime `UC.TypedPush.ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` and `Concrete.lean`).

## Pull-bridge fuel and external-query budgets

Because `TypedPush.eval_exec_ucTypedPushSystem` charges `0` scheduler steps for private coin
samples and `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1`:

1. **Corrupted verifier (`C = {1}`, `corruptVerifierEnv`):** external-query budget `bZ = 2`
   (`isExtQueryBounded_corruptVerifierEnv`), so
   - the real execution with `dummyAdversary` (`tA = 1`) agrees exactly at
     `fuel_1R >= ucPullBridgeFuel 2 1 = 9`;
   - the ideal execution with simulator `S_1` having per-activation external-query bound `tS_1`
     agrees exactly at `fuel_1I >= ucPullBridgeFuel 2 tS_1 = 4 * tS_1 + 5`.
2. **Corrupted prover (`C = {0}`, `corruptProverEnv`):** external-query budget `bZ = 3`
   (`isExtQueryBounded_corruptProverEnv`), so
   - the real execution with `dummyAdversary` (`tA = 1`) agrees exactly at
     `fuel_0R >= ucPullBridgeFuel 3 1 = 13`;
   - the ideal execution with **any** simulator `S_0` (even unbounded queries and unbounded
     computation) outputs `PMF.pure false` at **every** `fuel_0I : Nat` by
     `TypedPush.eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`, since timeouts map to
     `false`.

## Scope limits

- All theorems quantify strictly over the embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`,
  `ucEnvComp`) inside `TypedPush.ucTypedPushSystem`; arbitrary native `PushComponent` adversaries
  and arbitrary native `EnvComponent` environments are out of scope.
- `PlainNIZKScheme` remains a single-message, single-slot plain-model protocol with no CRS or
  random oracle, and the simulator is fixed before the environment (receiving only the static
  corruption set `C`).
- `not_close_fnizk_typedPush_of_hardDecision` inherits the `hhard` decision-gap assumption on
  `simAcceptGame` from `NIZK.lean`; no equivalence with cumulative-import ITM UC is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptVerifierEnv_typedPush`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fnizk_corruptVerifierEnv_typedPush`,
  `Cslib.Crypto.Protocols.UC.eval_exec_real_corruptProverEnv_typedPush`,
  `Cslib.Crypto.Protocols.UC.eval_exec_fnizk_corruptProverEnv_typedPush_eq_pure_false`:
  exact output-distribution laws inside `TypedPush.ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.acceptProbOn_le_add_advantages_typedPush`: concrete quantitative
  trade-off in `TypedPush.ucTypedPushSystem` with unrestricted `fuel_0I` and `S_0`.
* `Cslib.Crypto.Protocols.UC.acceptProbOn_le_of_ucTypedPushGame_indistinguishableWithin`:
  concrete `Game.IndistinguishableWithin` lower bound over `TypedPush.ucTypedPushGame`.
* `Cslib.Crypto.Protocols.UC.not_close_fnizk_typedPush_of_hardDecision`: asymptotic impossibility
  of simultaneous `Computational.Close` inside `TypedPush.ucTypedPushSystem` under `hhard` and
  non-negligible completeness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: single-token activation and static
  corruption UC execution background.
* Original `UC.TypedPush` lift over `CslibFrontier/Crypto/Protocols/UC/Impossibility/NIZK.lean`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

private theorem isExtQueryBounded_dummyAdversary_two {NetQ NetR : Type}
    (κ : ℕ) (C : Finset (Fin 2)) (q : NetQ) (s : (dummyAdversary 2 NetQ NetR κ C).State) :
    ProbOracleComp.IsQueryBounded (((dummyAdversary 2 NetQ NetR κ C).handle q).run s) 1 := by
  have h1 := (dummyAdversary_polyBounded 2 NetQ NetR κ C).2 q s
  rw [Polynomial.eval_one] at h1
  exact h1.of_le fun q' => by cases q' <;> simp

/-! ### Exact `UC.TypedPush` execution laws -/

/-- Exact real-world `C = {1}` execution law for `corruptVerifierEnv` in
`TypedPush.ucTypedPushSystem` once `fuel >= ucPullBridgeFuel 2 1 = 9`. -/
theorem eval_exec_real_corruptVerifierEnv_typedPush (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hD : IsValidYesDist R stmtBound witBound D_yes κ)
    (hfuel : TypedPush.ucPullBridgeFuel 2 1 ≤ fuel) :
    (TypedPush.exec
      (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
        (dummyAdversary 2 _ _) {1}
        (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) z fuel).eval =
      (scheme.acceptGameOn stmtBound proofBound D_yes κ).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem _ _ _ _ κ z
    (isExtQueryBounded_corruptVerifierEnv stmtBound proofBound scheme D_yes κ z)
    (isExtQueryBounded_dummyAdversary_two κ {1}) hfuel]
  exact eval_exec_real_corruptVerifierEnv scheme R stmtBound witBound proofBound D_yes κ z hD

/-- Exact ideal-world `C = {1}` execution law for `corruptVerifierEnv` in
`TypedPush.ucTypedPushSystem` once `fuel >= ucPullBridgeFuel 2 tS` for an external-query bound
`tS` on `S_1 kappa {1}`. -/
theorem eval_exec_fnizk_corruptVerifierEnv_typedPush (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ : PlainNIZKSim) (D_yes : ℕ → ProbComp (List Bool × List Bool))
    (κ : ℕ) (z : List Bool) {tS fuel : ℕ}
    (hD : IsValidYesDist R stmtBound witBound D_yes κ)
    (hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) tS)
    (hfuel : TypedPush.ucPullBridgeFuel 2 tS ≤ fuel) :
    (TypedPush.exec
      (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
        S₁ {1} (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) z fuel).eval =
      (simAcceptGame R stmtBound witBound proofBound scheme S₁
        (fun k => Prod.fst <$> D_yes k) κ).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem _ _ _ _ κ z
    (isExtQueryBounded_corruptVerifierEnv stmtBound proofBound scheme D_yes κ z) hS₁ hfuel]
  exact exec_fnizk_corruptVerifierEnv_eq scheme R stmtBound witBound proofBound S₁ D_yes κ z hD

/-- Exact real-world `C = {0}` execution law for `corruptProverEnv` in
`TypedPush.ucTypedPushSystem` once `fuel >= ucPullBridgeFuel 3 1 = 13`. -/
theorem eval_exec_real_corruptProverEnv_typedPush (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ : PlainNIZKSim) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : TypedPush.ucPullBridgeFuel 3 1 ≤ fuel) :
    (TypedPush.exec
      (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
        (dummyAdversary 2 _ _) {0}
        (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) z fuel).eval =
      (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem _ _ _ _ κ z
    (isExtQueryBounded_corruptProverEnv R stmtBound witBound proofBound S₁ D_no κ z)
    (isExtQueryBounded_dummyAdversary_two κ {0}) hfuel]
  exact exec_real_corruptProverEnv_eq scheme R stmtBound witBound proofBound S₁ D_no κ z

/-- **Unconditional ideal soundness in `UC.TypedPush`:** for **every** simulator `S_0` (no query
bound) and **every** scheduler budget `fuel : Nat` (including under-fueled timeouts), running
`corruptProverEnv` against `fnizk` with `C = {0}` inside `TypedPush.ucTypedPushSystem` outputs
`false` with probability `1`. -/
theorem eval_exec_fnizk_corruptProverEnv_typedPush_eq_pure_false
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) (hD : IsFalseNoDist R witBound D_no κ) (fuel : ℕ) :
    (TypedPush.exec
      (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
        S₀ {0} (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) z fuel).eval =
      PMF.pure false :=
  TypedPush.eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ _ _ _ κ z
    (eval_exec_fnizk_corruptProverEnv_eq_pure_false R stmtBound witBound proofBound S₁ S₀ D_no
      κ z hD) fuel

/-! ### Quantitative trade-off, `ucTypedPushGame` bound, and asymptotic impossibility -/

/-- **Concrete quantitative trade-off in `UC.TypedPush`:** for embedded pull-model components in
`TypedPush.ucTypedPushSystem` with `fuel_1R >= 9`, `fuel_1I >= ucPullBridgeFuel 2 tS_1`,
`fuel_0R >= 13`, and **arbitrary** `fuel_0I : Nat` and `S_0`, honest completeness is bounded by
the sum of the `C = {1}` push advantage, the `simAcceptGame` decision gap, and the `C = {0}` push
advantage. -/
theorem acceptProbOn_le_add_advantages_typedPush (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z₁ z₀ : List Bool) {tS₁ fuel₁R fuel₁I fuel₀R : ℕ} (fuel₀I : ℕ)
    (hYes : IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : IsFalseNoDist R witBound D_no κ)
    (hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) tS₁)
    (hf₁R : TypedPush.ucPullBridgeFuel 2 1 ≤ fuel₁R)
    (hf₁I : TypedPush.ucPullBridgeFuel 2 tS₁ ≤ fuel₁I)
    (hf₀R : TypedPush.ucPullBridgeFuel 3 1 ≤ fuel₀R) :
    scheme.acceptProbOn stmtBound proofBound D_yes κ ≤
      Game.advantage
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
            (dummyAdversary 2 _ _) {1}
            (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) z₁ fuel₁R).eval
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
            S₁ {1} (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) z₁ fuel₁I).eval +
      Game.advantage
        (simAcceptGame R stmtBound witBound proofBound scheme S₁
          (fun k => Prod.fst <$> D_yes k) κ).eval
        (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval +
      Game.advantage
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
            (dummyAdversary 2 _ _) {0}
            (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) z₀ fuel₀R).eval
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
            S₀ {0} (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) z₀
            fuel₀I).eval := by
  rw [eval_exec_real_corruptVerifierEnv_typedPush scheme R stmtBound witBound proofBound D_yes
      κ z₁ hYes hf₁R,
    eval_exec_fnizk_corruptVerifierEnv_typedPush scheme R stmtBound witBound proofBound S₁ D_yes
      κ z₁ hYes hS₁ hf₁I,
    eval_exec_real_corruptProverEnv_typedPush scheme R stmtBound witBound proofBound S₁ D_no
      κ z₀ hf₀R,
    eval_exec_fnizk_corruptProverEnv_typedPush_eq_pure_false R stmtBound witBound proofBound S₁ S₀
      D_no κ z₀ hNo fuel₀I]
  have h := acceptProbOn_le_add_advantages scheme R stmtBound witBound proofBound S₁ S₀
    D_yes D_no κ z₁ z₀ hYes hNo
  rw [advantage, advantage,
    eval_exec_real_corruptVerifierEnv scheme R stmtBound witBound proofBound D_yes κ z₁ hYes,
    exec_fnizk_corruptVerifierEnv_eq scheme R stmtBound witBound proofBound S₁ D_yes κ z₁ hYes,
    exec_real_corruptProverEnv_eq scheme R stmtBound witBound proofBound S₁ D_no κ z₀,
    eval_exec_fnizk_corruptProverEnv_eq_pure_false R stmtBound witBound proofBound S₁ S₀ D_no
      κ z₀ hNo] at h
  exact h

/-- Concrete `Game.IndistinguishableWithin` lower bound over `TypedPush.ucTypedPushGame`
(embedded pull-model wrappers only), using call budgets `pDY + pV + 2`, `2 * tS + pV`, and
`pDN + 2 * tS + 3`, with `fuel_1R >= 9`, `fuel_1I >= ucPullBridgeFuel 2 tS`, `fuel_0R >= 13`, and
unrestricted `fuel_0I`. -/
theorem acceptProbOn_le_of_ucTypedPushGame_indistinguishableWithin (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    {κ pDY pDN pV tS : ℕ} (z : List Bool)
    (fuel₁R fuel₁I fuel₀R fuel₀I : ℕ → List Bool → ℕ)
    (hYes : IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : IsFalseNoDist R witBound D_no κ)
    (hDY : (D_yes κ).IsQueryBounded pDY)
    (hDN : (D_no κ).IsQueryBounded pDN)
    (hV : ∀ stmt pf, (scheme.verify κ stmt pf).IsQueryBounded pV)
    (hS : (S₁ κ {1}).IsBounded tS)
    (hf₁R : TypedPush.ucPullBridgeFuel 2 1 ≤ fuel₁R κ z)
    (hf₁I : TypedPush.ucPullBridgeFuel 2 tS ≤ fuel₁I κ z)
    (hf₀R : TypedPush.ucPullBridgeFuel 3 1 ≤ fuel₀R κ z)
    {ε₁ ε_lang ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (TypedPush.ucTypedPushGame (scheme.toProtocol R stmtBound witBound proofBound)
        (dummyAdversary 2 _ _) fuel₁R)
      (TypedPush.ucTypedPushGame (fnizk 1 R stmtBound witBound proofBound).toProtocol S₁ fuel₁I)
      (fun k q test => test.corrupted = {1} ∧ test.aux = z ∧
        OracleComp.IsQueryBounded (test.env k z) q) ε₁)
    (hlang : Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbComp Bool) k =>
        ((Prod.fst <$> D_yes k) >>= fun stmt => D k stmt).eval)
      (fun D k => (D_no k >>= fun stmt => D k stmt).eval)
      (fun k q D => ∀ stmt, (D k stmt).IsQueryBounded q) ε_lang)
    (h0 : Game.IndistinguishableWithin
      (TypedPush.ucTypedPushGame (scheme.toProtocol R stmtBound witBound proofBound)
        (dummyAdversary 2 _ _) fuel₀R)
      (TypedPush.ucTypedPushGame (fnizk 1 R stmtBound witBound proofBound).toProtocol S₀ fuel₀I)
      (fun k q test => test.corrupted = {0} ∧ test.aux = z ∧
        OracleComp.IsQueryBounded (test.env k z) q) ε₀) :
    scheme.acceptProbOn stmtBound proofBound D_yes κ ≤
      ε₁ κ (pDY + pV + 2) + ε_lang κ (2 * tS + pV) + ε₀ κ (pDN + 2 * tS + 3) := by
  have hSext : ∀ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) tS :=
    fun q s => (hS.2 q s).of_le fun q' => by cases q' <;> simp
  have htr := acceptProbOn_le_add_advantages_typedPush scheme R stmtBound witBound proofBound S₁ S₀
    D_yes D_no κ z z (fuel₀I κ z) hYes hNo hSext hf₁R hf₁I hf₀R
  have hb1 := h1 κ (pDY + pV + 2)
    ⟨{1}, corruptVerifierEnv stmtBound proofBound scheme D_yes, z⟩
    ⟨rfl, rfl, isQueryBounded_corruptVerifierEnv (stmtBound := stmtBound) (proofBound := proofBound)
      hDY hV z⟩
  have hbl := hlang κ (2 * tS + pV)
    (simAcceptDist R stmtBound witBound proofBound scheme S₁)
    (fun stmt => isQueryBounded_simAcceptDist hS stmt (hV stmt))
  have hb0 := h0 κ (pDN + 2 * tS + 3)
    ⟨{0}, corruptProverEnv R stmtBound witBound proofBound S₁ D_no, z⟩
    ⟨rfl, rfl, isQueryBounded_corruptProverEnv (R := R) (stmtBound := stmtBound)
      (witBound := witBound) (proofBound := proofBound) hDN hS z⟩
  exact htr.trans (add_le_add (add_le_add hb1 hbl) hb0)

/-- **Asymptotic `UC.TypedPush` impossibility under `hhard`:** inside
`TypedPush.ucTypedPushSystem` (embedded pull-model wrappers only), for any simulators `S_1` (with
external-query schedule `tS_1`) and `S_0` (unrestricted) and sufficiently fueled schedules
`fuel_1R >= 9`, `fuel_1I >= ucPullBridgeFuel 2 (tS_1 kappa)`, `fuel_0R >= 13`, and arbitrary
`fuel_0I`, the real and ideal pushed executions cannot both satisfy `Computational.Close` on
`corruptVerifierEnv` (`C = {1}`) and `corruptProverEnv` (`C = {0}`) whenever `simAcceptGame` has
negligible decision advantage (`hhard`) and completeness is eventually at least `c > 0`. -/
theorem not_close_fnizk_typedPush_of_hardDecision (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    (tS₁ : ℕ → ℕ) (fuel₁R fuel₁I fuel₀R fuel₀I : ℕ → List Bool → ℕ)
    (hYes : ∀ κ, IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : ∀ κ, IsFalseNoDist R witBound D_no κ)
    (hS₁ : ∀ κ q s, ProbOracleComp.IsQueryBounded (((S₁ κ {1}).handle q).run s) (tS₁ κ))
    (hf₁R : ∀ κ, TypedPush.ucPullBridgeFuel 2 1 ≤ fuel₁R κ [])
    (hf₁I : ∀ κ, TypedPush.ucPullBridgeFuel 2 (tS₁ κ) ≤ fuel₁I κ [])
    (hf₀R : ∀ κ, TypedPush.ucPullBridgeFuel 3 1 ≤ fuel₀R κ [])
    (hhard : Negligible fun κ => Game.advantage
      (simAcceptGame R stmtBound witBound proofBound scheme S₁
        (fun k => Prod.fst <$> D_yes k) κ).eval
      (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ scheme.acceptProbOn stmtBound proofBound D_yes κ) :
    ¬ (Computational.Close
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
            (dummyAdversary 2 _ _) {1}
            (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) z (fuel₁R κ z))
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
            S₁ {1} (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) z (fuel₁I κ z)) ∧
      Computational.Close
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
            (dummyAdversary 2 _ _) {0}
            (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) z (fuel₀R κ z))
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
            S₀ {0} (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) z
          (fuel₀I κ z))) := by
  rintro ⟨h1c, h0c⟩
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : Probability.IsPPTOn Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
      draw := (Turing.MultiTapeTM.ComputableInPolyTime.const []).isPPTOn
  have h1 : Negligible fun κ => Game.advantage
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
          (dummyAdversary 2 _ _) {1}
          (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) [] (fuel₁R κ [])).eval
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
          S₁ {1} (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ) []
          (fuel₁I κ [])).eval := by
    simpa only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind] using
      h1c draw hdraw
  have h0 : Negligible fun κ => Game.advantage
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (scheme.toProtocol R stmtBound witBound proofBound)
          (dummyAdversary 2 _ _) {0}
          (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) [] (fuel₀R κ [])).eval
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (fnizk 1 R stmtBound witBound proofBound).toProtocol
          S₀ {0} (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ) []
        (fuel₀I κ [])).eval := by
    simpa only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind] using
      h0c draw hdraw
  have hsum := (h1.add hhard).add h0
  obtain ⟨κ, hcomp, hlt⟩ := (hcomplete.and ((hsum 0).eventually_lt_const hc)).exists
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge (hcomp.trans (acceptProbOn_le_add_advantages_typedPush scheme R stmtBound
    witBound proofBound S₁ S₀ D_yes D_no κ [] [] (fuel₀I κ []) (hYes κ) (hNo κ) (hS₁ κ)
    (hf₁R κ) (hf₁I κ) (hf₀R κ))) hlt

/-! ### Closed non-vacuous `UC.TypedPush` witnesses -/

private def tpWitnessRel (_ : ℕ) (stmt wit : List Bool) : Bool :=
  decide (stmt = [true] ∧ wit = [])

private def tpWitnessDYes (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([true], [])

private def tpWitnessDNo (_ : ℕ) : ProbComp (List Bool) := pure [false]

private theorem isValidYesDist_tpWitness (κ : ℕ) :
    IsValidYesDist tpWitnessRel (fun _ => 1) (fun _ => 0) tpWitnessDYes κ := by
  intro p hp
  simp only [tpWitnessDYes, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  subst hp
  simp [tpWitnessRel]

private theorem isFalseNoDist_tpWitness (κ : ℕ) :
    IsFalseNoDist tpWitnessRel (fun _ => 0) tpWitnessDNo κ := by
  intro stmt hs w _
  simp only [tpWitnessDNo, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
  subst hs
  simp [tpWitnessRel]

/-- Closed non-vacuous witness of `acceptProbOn_le_add_advantages_typedPush` at exact pull-bridge
thresholds `fuel_1R = 9`, `fuel_1I = 5`, `fuel_0R = 13`, and under-fueled `fuel_0I = 0`,
achieving exact equality `1 = 0 + 1 + 0`. -/
example (S₀ : PlainNIZKSim) (κ : ℕ) :
    (unboundedDecideScheme tpWitnessRel (fun _ => 0)).acceptProbOn
        (fun _ => 1) (fun _ => 0) tpWitnessDYes κ = 1 ∧
      Game.advantage
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem
            ((unboundedDecideScheme tpWitnessRel (fun _ => 0)).toProtocol
              tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
            (dummyAdversary 2 _ _) {1}
            (corruptVerifierEnv (fun _ => 1) (fun _ => 0)
              (unboundedDecideScheme tpWitnessRel (fun _ => 0)) tpWitnessDYes) κ) [] 9).eval
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem
            (fnizk 1 tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
            constProofSim {1}
            (corruptVerifierEnv (fun _ => 1) (fun _ => 0)
              (unboundedDecideScheme tpWitnessRel (fun _ => 0)) tpWitnessDYes) κ) [] 5).eval = 0 ∧
      Game.advantage
        (simAcceptGame tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (unboundedDecideScheme tpWitnessRel (fun _ => 0)) constProofSim
          (fun k => Prod.fst <$> tpWitnessDYes k) κ).eval
        (simAcceptGame tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (unboundedDecideScheme tpWitnessRel (fun _ => 0)) constProofSim
          tpWitnessDNo κ).eval = 1 ∧
      Game.advantage
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem
            ((unboundedDecideScheme tpWitnessRel (fun _ => 0)).toProtocol
              tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
            (dummyAdversary 2 _ _) {0}
            (corruptProverEnv tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
              constProofSim tpWitnessDNo) κ) [] 13).eval
        (TypedPush.exec
          (TypedPush.ucTypedPushSystem
            (fnizk 1 tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
            S₀ {0}
            (corruptProverEnv tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
              constProofSim tpWitnessDNo) κ) [] 0).eval = 0 := by
  have hsep := unboundedDecideScheme_separates_lang tpWitnessRel (fun _ => 1) (fun _ => 0)
    (fun _ => 0) S₀ tpWitnessDYes tpWitnessDNo κ [] []
    (isValidYesDist_tpWitness κ) (isFalseNoDist_tpWitness κ)
  have hS₁ : ∀ q s, ProbOracleComp.IsQueryBounded (((constProofSim κ {1}).handle q).run s) 0 :=
    fun q s => ((constProofSim_isBounded κ {1}).2 q s).of_le fun q' => by cases q' <;> simp
  refine ⟨hsep.1, ?_, hsep.2.2.1, ?_⟩
  · rw [eval_exec_real_corruptVerifierEnv_typedPush _ _ _ _ _ _ _ _ (isValidYesDist_tpWitness κ)
        (by decide : TypedPush.ucPullBridgeFuel 2 1 ≤ 9),
      eval_exec_fnizk_corruptVerifierEnv_typedPush _ _ _ _ _ _ _ _ _ (isValidYesDist_tpWitness κ)
        hS₁ (by decide : TypedPush.ucPullBridgeFuel 2 0 ≤ 5),
      ← eval_exec_real_corruptVerifierEnv _ _ _ _ _ _ _ [] (isValidYesDist_tpWitness κ),
      ← exec_fnizk_corruptVerifierEnv_eq _ _ _ _ _ _ _ _ [] (isValidYesDist_tpWitness κ)]
    exact hsep.2.1
  · rw [eval_exec_real_corruptProverEnv_typedPush _ _ _ _ _ _ _ _ _
        (by decide : TypedPush.ucPullBridgeFuel 3 1 ≤ 13),
      eval_exec_fnizk_corruptProverEnv_typedPush_eq_pure_false _ _ _ _ _ _ _ _ _
        (isFalseNoDist_tpWitness κ) 0,
      ← exec_real_corruptProverEnv_eq _ _ _ _ _ _ _ _ [],
      ← eval_exec_fnizk_corruptProverEnv_eq_pure_false _ _ _ _ _ _ _ _ []
        (isFalseNoDist_tpWitness κ)]
    exact hsep.2.2.2

/-- Closed non-vacuous witness instantiating
`acceptProbOn_le_of_ucTypedPushGame_indistinguishableWithin` at `fuel_1 = 9`, `fuel_0 = 13`, and
`fuel_0I = 0`. -/
example (S₀ : PlainNIZKSim) (κ : ℕ) :
    (unboundedDecideScheme tpWitnessRel (fun _ => 0)).acceptProbOn
        (fun _ => 1) (fun _ => 0) tpWitnessDYes κ ≤
      (1 : ℝ≥0) + 1 + 1 :=
  acceptProbOn_le_of_ucTypedPushGame_indistinguishableWithin
    (unboundedDecideScheme tpWitnessRel (fun _ => 0))
    tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
    constProofSim S₀
    tpWitnessDYes tpWitnessDNo (κ := κ) (pDY := 0) (pDN := 0) (pV := 0) (tS := 0) []
    (fun _ _ => 9) (fun _ _ => 9) (fun _ _ => 13) (fun _ _ => 0)
    (isValidYesDist_tpWitness κ) (isFalseNoDist_tpWitness κ)
    (.pure _ 0) (.pure _ 0) (fun _ _ => .pure _ 0) (constProofSim_isBounded κ {1})
    (by decide) (by decide) (by decide)
    (ε₁ := fun _ _ => 1) (ε_lang := fun _ _ => 1) (ε₀ := fun _ _ => 1)
    (fun _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ _ _ => Game.advantage_le_one _ _)

private def tpAlwaysAcceptScheme : PlainNIZKScheme where
  prove _ _ _ := pure []
  verify _ _ _ := pure true

/-- Closed non-vacuous witness instantiating `not_close_fnizk_typedPush_of_hardDecision` with
`tpAlwaysAcceptScheme` and `constProofSim`. -/
private example (S₀ : PlainNIZKSim) :
    ¬ (Computational.Close
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem
            (tpAlwaysAcceptScheme.toProtocol tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
            (dummyAdversary 2 _ _) {1}
            (corruptVerifierEnv (fun _ => 1) (fun _ => 0) tpAlwaysAcceptScheme tpWitnessDYes) κ)
          z 9)
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem
            (fnizk 1 tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
            constProofSim {1}
            (corruptVerifierEnv (fun _ => 1) (fun _ => 0) tpAlwaysAcceptScheme tpWitnessDYes) κ)
          z 5) ∧
      Computational.Close
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem
            (tpAlwaysAcceptScheme.toProtocol tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
            (dummyAdversary 2 _ _) {0}
            (corruptProverEnv tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
              constProofSim tpWitnessDNo) κ) z 13)
        (fun κ z => TypedPush.exec
          (TypedPush.ucTypedPushSystem
            (fnizk 1 tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
            S₀ {0}
            (corruptProverEnv tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
              constProofSim tpWitnessDNo) κ) z 0)) := by
  have hsp (κ : ℕ) (s : List Bool) :
      simProve tpWitnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0) constProofSim κ s =
        pure (some []) := by uc_norm [simProve, constProofSim, liftNet]
  exact not_close_fnizk_typedPush_of_hardDecision tpAlwaysAcceptScheme tpWitnessRel
    (fun _ => 1) (fun _ => 0) (fun _ => 0) constProofSim S₀ tpWitnessDYes tpWitnessDNo
    (fun _ => 0) (fun _ _ => 9) (fun _ _ => 5) (fun _ _ => 13) (fun _ _ => 0)
    isValidYesDist_tpWitness isFalseNoDist_tpWitness
    (fun κ q s => ((constProofSim_isBounded κ {1}).2 q s).of_le fun q' => by cases q' <;> simp)
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
    (by simp [simAcceptGame, simAcceptDist, hsp, tpAlwaysAcceptScheme, tpWitnessDYes, tpWitnessDNo,
      negligible_zero]) one_pos
    (Filter.Eventually.of_forall fun _ => by
      simp [PlainNIZKScheme.acceptProbOn, PlainNIZKScheme.acceptGameOn, tpAlwaysAcceptScheme,
        tpWitnessDYes, Game.succProbability])

end Cslib.Crypto.Protocols.UC
