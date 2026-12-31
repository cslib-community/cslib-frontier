/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.HomomorphicCommitment
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.Negligible

/-!
# Typed-Push (`UC.TypedPush`) Impossibility for Plain-Model `fHCom 0 cap`

Lifts the plain-model quantitative trade-off and impossibility theorems of
`CslibFrontier.Crypto.Protocols.UC.Impossibility.HomomorphicCommitment` into the statically typed
three-role pull-bridge embedding `ucTypedPushSystem` (`UC.TypedPush.PullBridge`).

Model boundaries:
- Quantifies strictly over embedded pull-model components (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`),
  not arbitrary native `TypedPush` adversaries or environments.
- Simulator fuel bounds use `Machine.IsExtQueryBounded` (external queries only, ignoring private
  coin draws). Because timeouts in `ucTypedPushSystem` map to `false`, the ideal-world `C = {0}`
  binding inequality holds unconditionally for every simulator `S0` and every `fuel1, fuel2 : Nat`,
  with no simulator external-query bound or fuel lower bound required.
- Both `corruptReceiverEnv` and `corruptCommitterEnv` make at most `4` external queries regardless
  of verification or simulator private sampling cost, so real-side `dummyAdversary` executions
  (`Machine.isExtQueryBounded_id`) stabilize at fuel `ucPullBridgeFuel 4 1 = 17`, while
  ideal-side `ucTypedPushSystem` runs need no external-query bound or fuel lower bound on `S1`
  or `S0` (using the one-sided bound `eval_run_ucTypedPushSystem_some_le`).
- Asymptotic impossibility uses the per-`(C, Z)` quantifier order (each environment `Z` gets its
  own negligible error function `eps`).

## Main results

* `Cslib.Crypto.Protocols.UC.HComImpossibility.succProbability_typedPush_fHCom_corruptCommitter`:
  unconditional ideal-world `C = {0}` binding inequality in `ucTypedPushSystem` for all fuels and
  all simulators `S0` (no `IsExtQueryBounded` or fuel hypothesis on `S0`).
* `Cslib.Crypto.Protocols.UC.HComImpossibility.acceptProb_add_le_typedPush_advantage`: concrete
  single-`(kappa, id)` quantitative trade-off in `ucTypedPushSystem` requiring only real fuel
  `ucPullBridgeFuel 4 1 <= fuelR` and unconstrained ideal fuels `fuel1, fuel0 : Nat` for
  arbitrary `S1, S0`.
* `Cslib.Crypto.Protocols.UC.HComImpossibility.not_typedPush_emulates_fHCom_of_envExtBounded`:
  per-`(C, Z)` asymptotic `ucTypedPushSystem` impossibility against constant-external-query
  environments `Z` for completely unbounded simulators `S` and arbitrary per-`(C, Z)` fuel
  thresholds `fuel0 : Nat -> Nat` (no simulator query bound or `verifyLin` private-sampling bound).
* `Cslib.Crypto.Protocols.UC.HComImpossibility.not_typedPush_emulates_fHCom`: per-`(C, Z)`
  asymptotic `ucTypedPushSystem` impossibility for `PolyBounded` environments and simulators.
-/

namespace Cslib.Crypto.Protocols.UC.HComImpossibility

open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal

private theorem succProbability_typedPush_le_ucExec {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (fuel : ℕ) :
    Game.succProbability (TypedPush.exec (ucTypedPushSystem π A C Z κ) z fuel).eval ≤
      Game.succProbability (UC.exec π A C Z κ z).eval := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, Game.coe_succProbability]
  have h1 : (TypedPush.exec (ucTypedPushSystem π A C Z κ) z fuel).eval true =
      (run (ucTypedPushSystem π A C Z κ) z fuel).eval (some true) := by
    rw [eval_exec, PMF.map_apply]
    refine (tsum_eq_single (some true) fun a ha => ?_).trans (by simp)
    rcases a with _ | (_ | _)
    · simp
    · simp
    · exact absurd rfl ha
  rw [h1]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (eval_run_ucTypedPushSystem_some_le π A C Z κ z fuel true)

/-- Unconditional ideal-world `C = {0}` binding inequality in `ucTypedPushSystem`: for every
simulator `S0`, every `S1`, every `(kappa, id, z1, z2)`, and every pair of fuels `fuel1 fuel2 : Nat`
(no simulator external-query bound or fuel hypothesis needed, since timeouts map to `false`), the
ideal success probabilities on `false` and `true` sum to at most `1`. -/
public theorem succProbability_typedPush_fHCom_corruptCommitter {CommitMsg OpenMsg : Type}
    (S₁ S₀ : HComSim CommitMsg OpenMsg) (cap : ℕ → ℕ) (κ id : ℕ)
    (z₁ z₂ : List Bool) (fuel₁ fuel₂ : ℕ) :
    Game.succProbability (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₀ {0}
      (corruptCommitterEnv S₁ cap false id) κ) z₁ fuel₁).eval +
    Game.succProbability (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₀ {0}
      (corruptCommitterEnv S₁ cap true id) κ) z₂ fuel₂).eval ≤ 1 :=
  (add_le_add
    (succProbability_typedPush_le_ucExec _ _ _ _ _ _ _)
    (succProbability_typedPush_le_ucExec _ _ _ _ _ _ _)).trans
    (succProbability_exec_fHCom_corruptCommitterEnv S₁ S₀ cap κ id z₁ z₂)

private theorem eval_exec_typedPush_real_corruptReceiver {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (cap : ℕ → ℕ)
    (κ id : ℕ) (b : Bool) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel 4 1 ≤ fuelR) :
    (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1}
      (corruptReceiverEnv scheme id b) κ) z fuelR).eval =
    (UC.exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1}
      (corruptReceiverEnv scheme id b) κ z).eval :=
  eval_exec_ucTypedPushSystem _ _ {1} _ κ z
    (isExtQueryBounded_corruptReceiverEnv scheme κ id b z)
    (Machine.isExtQueryBounded_id _) hfuelR

private theorem eval_exec_typedPush_real_corruptCommitter {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) (κ id : ℕ) (b : Bool) (z : List Bool) {fuelR : ℕ}
    (hfuelR : ucPullBridgeFuel 4 1 ≤ fuelR) :
    (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
      (corruptCommitterEnv S₁ cap b id) κ) z fuelR).eval =
    (UC.exec (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
      (corruptCommitterEnv S₁ cap b id) κ z).eval :=
  eval_exec_ucTypedPushSystem _ _ {0} _ κ z
    (isExtQueryBounded_corruptCommitterEnv S₁ cap κ id b z)
    (Machine.isExtQueryBounded_id _) hfuelR

/-- **Concrete `ucTypedPushSystem` Trade-Off for `fHCom 0 cap`:** given `id < cap kappa`, real fuel
`ucPullBridgeFuel 4 1 <= fuelR`, and arbitrary simulators `S1, S0` and ideal fuels
`fuel1, fuel0 : Nat` (no external-query bound or fuel lower bound needed on either simulator), the
single-slot honest acceptance probabilities sum to at most `1` plus the four `ucTypedPushSystem`
distinguishing advantages. -/
public theorem acceptProb_add_le_typedPush_advantage {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainHComScheme CommitMsg Decom OpenMsg) (S₁ S₀ : HComSim CommitMsg OpenMsg)
    (cap : ℕ → ℕ) {κ id fuelR fuel₁ fuel₀ : ℕ} (hid : id < cap κ) (z : List Bool)
    (hfuelR : ucPullBridgeFuel 4 1 ≤ fuelR) :
    scheme.acceptProb κ id false + scheme.acceptProb κ id true ≤
      1 +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1}
          (corruptReceiverEnv scheme id false) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₁ {1}
          (corruptReceiverEnv scheme id false) κ) z fuel₁).eval +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1}
          (corruptReceiverEnv scheme id true) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₁ {1}
          (corruptReceiverEnv scheme id true) κ) z fuel₁).eval +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
          (corruptCommitterEnv S₁ cap false id) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₀ {0}
          (corruptCommitterEnv S₁ cap false id) κ) z fuel₀).eval +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
          (corruptCommitterEnv S₁ cap true id) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₀ {0}
          (corruptCommitterEnv S₁ cap true id) κ) z fuel₀).eval := by
  have hbit (b : Bool) : scheme.acceptProb κ id b ≤
      Game.succProbability (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₀ {0}
        (corruptCommitterEnv S₁ cap b id) κ) z fuel₀).eval +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {1}
          (corruptReceiverEnv scheme id b) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₁ {1}
          (corruptReceiverEnv scheme id b) κ) z fuel₁).eval +
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) {0}
          (corruptCommitterEnv S₁ cap b id) κ) z fuelR).eval
        (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₀ {0}
          (corruptCommitterEnv S₁ cap b id) κ) z fuel₀).eval := by
    simp only [PlainHComScheme.acceptProb, ← eval_exec_real_corruptReceiverEnv scheme cap hid b z,
      ← eval_exec_typedPush_real_corruptReceiver scheme cap κ id b z hfuelR]
    refine (Game.succProbability_le_add_of_advantage_le
      (g₁ := (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S₁ {1}
        (corruptReceiverEnv scheme id b) κ) z fuel₁).eval) le_rfl).trans ?_
    rw [add_right_comm]
    refine add_le_add ?_ le_rfl
    refine (succProbability_typedPush_le_ucExec _ _ _ _ _ _ _).trans ?_
    rw [← exec_real_corruptCommitterEnv_eq_exec_fHCom scheme S₁ cap hid b z z,
      ← eval_exec_typedPush_real_corruptCommitter scheme S₁ cap κ id b z hfuelR]
    exact Game.succProbability_le_add_of_advantage_le le_rfl
  have hfalse := hbit false
  have htrue := hbit true
  have hideal := succProbability_typedPush_fHCom_corruptCommitter S₁ S₀ cap κ id z z fuel₀ fuel₀
  rw [← NNReal.coe_le_coe] at hfalse htrue hideal ⊢
  push_cast at hfalse htrue hideal ⊢
  linarith

/-- **Asymptotic `ucTypedPushSystem` Impossibility (Environment External-Query Bounds Only):** uses
the per-`(C, Z)` quantifier order against constant-external-query environments `Z`, with no
`verifyLin` bound, no external-query or private-sampling bound on `S`, and arbitrary per-`(C, Z)`
fuel thresholds `fuel0 : Nat -> Nat`. -/
public theorem not_typedPush_emulates_fHCom_of_envExtBounded {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {cap : ℕ → ℕ} {id : ℕ}
    (hcap : ∀ᶠ κ in Filter.atTop, id < cap κ) {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb κ id false + scheme.acceptProb κ id true) :
    ¬ ∃ (S : HComSim CommitMsg OpenMsg),
      ∀ (C : Finset (Fin 2)) (bZ : ℕ)
        (Z : Environment 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
          (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg))),
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) bZ) →
        ∃ (fuel₀ : ℕ → ℕ) (ε : ℕ → ℝ≥0), Negligible ε ∧
          ∀ (κ : ℕ) (z : List Bool) (fuel : ℕ),
            fuel₀ κ ≤ fuel →
            Game.advantage
              (TypedPush.exec
                (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) C Z κ)
                z fuel).eval
              (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S C Z κ) z fuel).eval ≤
              ε κ := by
  rintro ⟨S, hsim⟩
  obtain ⟨fuel₁F, ε₁F, hε₁F_neg, hε₁F⟩ := hsim {1} 4 (corruptReceiverEnv scheme id false)
    (fun κ z => isExtQueryBounded_corruptReceiverEnv scheme κ id false z)
  obtain ⟨fuel₁T, ε₁T, hε₁T_neg, hε₁T⟩ := hsim {1} 4 (corruptReceiverEnv scheme id true)
    (fun κ z => isExtQueryBounded_corruptReceiverEnv scheme κ id true z)
  obtain ⟨fuel₀F, ε₀F, hε₀F_neg, hε₀F⟩ := hsim {0} 4 (corruptCommitterEnv S cap false id)
    (fun κ z => isExtQueryBounded_corruptCommitterEnv S cap κ id false z)
  obtain ⟨fuel₀T, ε₀T, hε₀T_neg, hε₀T⟩ := hsim {0} 4 (corruptCommitterEnv S cap true id)
    (fun κ z => isExtQueryBounded_corruptCommitterEnv S cap κ id true z)
  have hsum_neg : Negligible (fun κ => ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ) := by
    negligible
  have ht : Filter.Tendsto (fun κ => ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ) Filter.atTop (nhds 0) := by
    simpa using hsum_neg 0
  obtain ⟨κ, ⟨hκ_cap, hκ_complete⟩, hκ_lt⟩ :=
    ((hcap.and hcomplete).and (ht.eventually_lt_const hc)).exists
  let fuel :=
    max (ucPullBridgeFuel 4 1) (max (max (fuel₁F κ) (fuel₁T κ)) (max (fuel₀F κ) (fuel₀T κ)))
  have hfR : ucPullBridgeFuel 4 1 ≤ fuel := le_max_left _ _
  have hmax : max (max (fuel₁F κ) (fuel₁T κ)) (max (fuel₀F κ) (fuel₀T κ)) ≤ fuel := le_max_right _ _
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  have htr := acceptProb_add_le_typedPush_advantage scheme S S cap hκ_cap [] hfR
    (fuel₁ := fuel) (fuel₀ := fuel)
  have hrF := hε₁F κ [] fuel (((le_max_left _ _).trans (le_max_left _ _)).trans hmax)
  have hrT := hε₁T κ [] fuel (((le_max_right _ _).trans (le_max_left _ _)).trans hmax)
  have hcF := hε₀F κ [] fuel (((le_max_left _ _).trans (le_max_right _ _)).trans hmax)
  have hcT := hε₀T κ [] fuel (((le_max_right _ _).trans (le_max_right _ _)).trans hmax)
  calc
    1 + c ≤ scheme.acceptProb κ id false + scheme.acceptProb κ id true := hκ_complete
    _ ≤ 1 + ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ :=
      htr.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT)
    _ = 1 + (ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ) := by ring

/-- **Asymptotic `ucTypedPushSystem` Impossibility (`PolyBounded` Environments and Simulators):**
per-`(C, Z)` quantifier order against `fHCom 0 cap` for any `PlainHComScheme` with polynomial
verification budget at slot `id` (eventually `id < cap kappa`) and acceptance probabilities
eventually summing to at least `1 + c` (`c > 0`). -/
public theorem not_typedPush_emulates_fHCom {CommitMsg Decom OpenMsg : Type}
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    {scheme : PlainHComScheme CommitMsg Decom OpenMsg} {cap : ℕ → ℕ} {id : ℕ}
    (hcap : ∀ᶠ κ in Filter.atTop, id < cap κ) {pV : Polynomial ℕ}
    (hV : ∀ κ c o, (scheme.verifyLin κ [id] [c] o).IsQueryBounded (pV.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ scheme.acceptProb κ id false + scheme.acceptProb κ id true) :
    ¬ ∃ (S : HComSim CommitMsg OpenMsg) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
      ∀ (C : Finset (Fin 2)) (pZ : Polynomial ℕ)
        (Z : Environment 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput (PlainHComNetQ CommitMsg OpenMsg))
          (RoutedNetR HComOutput (PlainHComNetR CommitMsg OpenMsg))),
        Z.PolyBounded pZ →
        ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ (κ : ℕ) (z : List Bool) (fuel : ℕ),
            ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
            Game.advantage
              (TypedPush.exec
                (ucTypedPushSystem (scheme.toProtocol cap) (dummyAdversary 2 _ _) C Z κ)
                z fuel).eval
              (TypedPush.exec (ucTypedPushSystem (fHCom 0 cap).toProtocol S C Z κ) z fuel).eval ≤
              ε κ := by
  rintro ⟨S, pS, hS_poly, hsim⟩
  obtain ⟨ε₁F, hε₁F_neg, hε₁F⟩ := hsim {1} (pV + 4) (corruptReceiverEnv scheme id false)
    (corruptReceiverEnv_polyBounded hV false)
  obtain ⟨ε₁T, hε₁T_neg, hε₁T⟩ := hsim {1} (pV + 4) (corruptReceiverEnv scheme id true)
    (corruptReceiverEnv_polyBounded hV true)
  obtain ⟨ε₀F, hε₀F_neg, hε₀F⟩ := hsim {0} (3 * pS + 4) (corruptCommitterEnv S cap false id)
    (corruptCommitterEnv_polyBounded (fun κ => hS_poly κ {1}) false)
  obtain ⟨ε₀T, hε₀T_neg, hε₀T⟩ := hsim {0} (3 * pS + 4) (corruptCommitterEnv S cap true id)
    (corruptCommitterEnv_polyBounded (fun κ => hS_poly κ {1}) true)
  have hsum_neg : Negligible (fun κ => ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ) := by
    negligible
  have ht : Filter.Tendsto (fun κ => ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ) Filter.atTop (nhds 0) := by
    simpa using hsum_neg 0
  obtain ⟨κ, ⟨hκ_cap, hκ_complete⟩, hκ_lt⟩ :=
    ((hcap.and hcomplete).and (ht.eventually_lt_const hc)).exists
  let fuel := ucPullBridgeFuel (max ((pV + 4).eval κ) ((3 * pS + 4).eval κ)) (max 1 (pS.eval κ))
  have hle1 : (pV + 4).eval κ ≤ max ((pV + 4).eval κ) ((3 * pS + 4).eval κ) := le_max_left _ _
  have hle0 : (3 * pS + 4).eval κ ≤ max ((pV + 4).eval κ) ((3 * pS + 4).eval κ) := le_max_right _ _
  have h4_le1 : 4 ≤ (pV + 4).eval κ := by
    simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
    omega
  have hfR : ucPullBridgeFuel 4 1 ≤ fuel :=
    ucPullBridgeFuel_mono (h4_le1.trans hle1) (le_max_left _ _)
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt 1)
  have htr := acceptProb_add_le_typedPush_advantage scheme S S cap hκ_cap [] hfR
    (fuel₁ := fuel) (fuel₀ := fuel)
  have hrF := hε₁F κ [] fuel (ucPullBridgeFuel_mono hle1 le_rfl)
  have hrT := hε₁T κ [] fuel (ucPullBridgeFuel_mono hle1 le_rfl)
  have hcF := hε₀F κ [] fuel (ucPullBridgeFuel_mono hle0 le_rfl)
  have hcT := hε₀T κ [] fuel (ucPullBridgeFuel_mono hle0 le_rfl)
  calc
    1 + c ≤ scheme.acceptProb κ id false + scheme.acceptProb κ id true := hκ_complete
    _ ≤ 1 + ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ :=
      htr.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hrF) hrT) hcF) hcT)
    _ = 1 + (ε₁F κ + ε₁T κ + ε₀F κ + ε₀T κ) := by ring

/-! ### Closed non-vacuity witness -/

private def demoHCom : PlainHComScheme Bool PUnit Bool where
  commit _ _ b := pure (b, .unit)
  openLin _ _ cds := pure (cds.foldl (fun acc cd => acc ^^ cd.1) false)
  verifyLin _ _ cs o := pure (let x := cs.foldl (fun acc c => acc ^^ c) false;
    if o = x then some x else none)

private example :
    ¬ ∃ (S : HComSim Bool Bool),
      ∀ (C : Finset (Fin 2)) (bZ : ℕ)
        (Z : Environment 2 HComInput HComOutput
          (RoutedNetQ 2 HComInput (PlainHComNetQ Bool Bool))
          (RoutedNetR HComOutput (PlainHComNetR Bool Bool))),
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) bZ) →
        ∃ (fuel₀ : ℕ → ℕ) (ε : ℕ → ℝ≥0), Negligible ε ∧
          ∀ (κ : ℕ) (z : List Bool) (fuel : ℕ),
            fuel₀ κ ≤ fuel →
            Game.advantage
              (TypedPush.exec (ucTypedPushSystem (demoHCom.toProtocol (fun _ => 2))
                (dummyAdversary 2 _ _) C Z κ) z fuel).eval
              (TypedPush.exec (ucTypedPushSystem (fHCom 0 (fun _ => 2)).toProtocol S C Z κ)
                z fuel).eval ≤
              ε κ :=
  not_typedPush_emulates_fHCom_of_envExtBounded (id := 0)
    (Filter.Eventually.of_forall fun _ => by decide) (c := 1) zero_lt_one
    (Filter.Eventually.of_forall fun κ => by
      have hb (b : Bool) : demoHCom.acceptProb κ 0 b = 1 := by
        simp only [PlainHComScheme.acceptProb, PlainHComScheme.acceptGame, demoHCom]
        cases b <;> simp [Game.succProbability_pure_true]
      rw [hb false, hb true])

end Cslib.Crypto.Protocols.UC.HComImpossibility
