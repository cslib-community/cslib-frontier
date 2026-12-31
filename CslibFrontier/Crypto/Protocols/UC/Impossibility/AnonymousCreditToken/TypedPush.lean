/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Typed-Push (`UC.TypedPush`) Lift of the Plain-Network UC Impossibility for `fact`

This module lifts the spend-linking lower bound, the completeness-vs-unlinkability trade-off, and
the asymptotic impossibility of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousCreditToken.lean` into the statically
typed three-role pull-to-push runtime `ucTypedPushSystem` / `ucTypedPushGame`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`).

## Model and scope

* **Embedded pull components only:** all statements quantify over `ucTypedPushSystem`
  (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`), not arbitrary native `PushComponent` adversaries or
  `EnvComponent` environments, and not computational ITM UC [Canetti2020].
* **External-query budgets:** the spend-linking environment makes at most `bPre + 5` external
  queries when the issuance prefix makes at most `bPre` (private coins are free), simulators are
  bounded by `Machine.IsExtQueryBounded`, and the fuels `ucPullBridgeFuel (bPre + 5) 1` (real,
  dummy adversary) and `ucPullBridgeFuel (bPre + 5) tS` (ideal) are sufficient, not minimal.
* **Real swapped-spender side:** the real swapped-spender run equals `PMF.pure false` at every
  fuel (`eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false`), with no fuel hypothesis.

## Main results

* `Cslib.Crypto.Protocols.UC.ACT.emitProb_le_typedPush_advantage_add`: spend-linking lower bound
  in `ucTypedPushGame`.
* `Cslib.Crypto.Protocols.UC.ACT.deliverProb_sum_le_one_add_typedPush_advantage`: quantitative
  trade-off in `ucTypedPushGame`.
* `Cslib.Crypto.Protocols.UC.ACT.not_typedPush_indistinguishableWithin_fact_of_lt`: concrete
  `ucTypedPushGame` refutation.
* `Cslib.Crypto.Protocols.UC.ACT.not_typedPush_realizes_fact`: asymptotic embedded `UC.TypedPush`
  impossibility with per-`(C, Z)` negligible error.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit tokens and spend unlinkability.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ACT

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal

variable {n : ℕ} {LState Msg : Type}

private theorem extQueryBounded_spendProbeEnv
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) (c₁ c₂ : Fin (n + 1))
    (ctx : List Bool) (d : ℕ) (right : Bool) {κ bPre : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.IsQueryBounded (pre κ z) bPre) :
    ProbOracleComp.IsQueryBounded (spendProbeEnv pre c₁ c₂ ctx d right κ z) (bPre + 5) :=
  isCostBounded_spendProbeEnv (fun _ => le_rfl) pre c₁ c₂ ctx d right hpre

/-- **Spend-linking lower bound in `ucTypedPushGame`:** for every `tS`-external-query-bounded
simulator `S` and sufficient fuels, the emission probability of client `c1`'s spend activation is
at most the sum of the two typed-push spend-linking advantages. -/
theorem emitProb_le_typedPush_advantage_add (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) {ctx : List Bool}
    {dmax d : ℕ} (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    (hd : d ≤ dmax) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {fuelR fuelI : ℕ → List Bool → ℕ} {κ bPre tS : ℕ} {z : List Bool}
    (hpreE : ProbOracleComp.IsQueryBounded (pre κ z) bPre) (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfR : ucPullBridgeFuel (bPre + 5) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (bPre + 5) tS ≤ fuelI κ z) :
    emitProb P pre c₁ c₂ ctx d κ z ≤
      Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ)
          (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩ κ) +
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ)
          (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
            ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ) := by
  have hRf := ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
    (test := ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩)
    (extQueryBounded_spendProbeEnv pre c₁ c₂ ctx d false hpreE) (Machine.isExtQueryBounded_id _)
    hfR
  have hIf := ucTypedPushGame_eq_ucGame (fact n mc cb).toProtocol S fuelI
    (test := ⟨∅, spendProbeEnv pre c₁ c₂ ctx d false, z⟩)
    (extQueryBounded_spendProbeEnv pre c₁ c₂ ctx d false hpreE) hS hfI
  have hIt := ucTypedPushGame_eq_ucGame (fact n mc cb).toProtocol S fuelI
    (test := ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩)
    (extQueryBounded_spendProbeEnv pre c₁ c₂ ctx d true hpreE) hS hfI
  have hRt : ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
      ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ =
        ucGame P.toProtocol (dummyAdversary (n + 1) _ _)
          ⟨∅, spendProbeEnv pre c₁ c₂ ctx d true, z⟩ κ :=
    (eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ _ _ _ κ z
      (eval_exec_real_spendProbeEnv_right P pre hne ctx d κ z) (fuelR κ z)).trans
      (eval_exec_real_spendProbeEnv_right P pre hne ctx d κ z).symm
  rw [hRf, hIf, hIt, hRt]
  exact emitProb_le_advantage_add P mc cb pre hpre hd hne S κ z

/-- **Quantitative trade-off in `ucTypedPushGame`:** for every `tS`-external-query-bounded
simulator and sufficient fuels, `sum_j deliverProb (d j) <= 1 + sum_j (adv_j + adv_j')` with
typed-push advantages. -/
theorem deliverProb_sum_le_one_add_typedPush_advantage (P : PlainACTProtocol n LState Msg)
    (mc cb : ℕ → ℕ) (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {fuelR fuelI : ℕ → List Bool → ℕ} {κ bPre tS : ℕ} {z : List Bool}
    (hpreE : ProbOracleComp.IsQueryBounded (pre κ z) bPre) (hS : (S κ ∅).IsExtQueryBounded tS)
    (hfR : ucPullBridgeFuel (bPre + 5) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (bPre + 5) tS ≤ fuelI κ z) :
    ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z ≤
      1 + ∑ j ∈ J,
        (Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ κ)
            (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ κ) +
          Game.advantage
            (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ κ)
            (ucTypedPushGame (fact n mc cb).toProtocol S fuelI
              ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ κ)) :=
  (deliverProb_sum_le_one_add_emitProb P pre post c₁ c₂ ctx hpost J d hd κ z).trans
    (add_le_add_right (Finset.sum_le_sum fun j hj =>
      emitProb_le_typedPush_advantage_add P mc cb pre hpre (hdm j hj) hne S hpreE hS hfR hfI) 1)

/-- **Concrete `ucTypedPushGame` refutation:** if `Within kappa r` admits all `2 * |J|`
spend-linking tests at `z` with sufficient fuels and
`1 + 2 * |J| * eps kappa r < sum_j deliverProb (d j)`, no `tS`-external-query-bounded simulator
achieves `(Within, eps)`-indistinguishability. -/
theorem not_typedPush_indistinguishableWithin_fact_of_lt {Resource : Type*}
    (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)) →
      Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0} {κ bPre tS : ℕ} {r : Resource}
    {z : List Bool} (hpreE : ProbOracleComp.IsQueryBounded (pre κ z) bPre)
    (hS : (S κ ∅).IsExtQueryBounded tS) (hfR : ucPullBridgeFuel (bPre + 5) 1 ≤ fuelR κ z)
    (hfI : ucPullBridgeFuel (bPre + 5) tS ≤ fuelI κ z)
    (hW : ∀ j ∈ J, ∀ b, Within κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) b, z⟩)
    (hlt : 1 + 2 * J.card * ε κ r < ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P.toProtocol (dummyAdversary (n + 1) _ _) fuelR)
        (ucTypedPushGame (fact n mc cb).toProtocol S fuelI) Within ε := fun hInd => by
  refine not_le_of_gt hlt ((deliverProb_sum_le_one_add_typedPush_advantage P mc cb pre post hpre
    hne hpost J d hd hdm S hpreE hS hfR hfI).trans ?_)
  have hsum := Finset.sum_le_sum fun j hj => add_le_add
    (hInd κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ (hW j hj false))
    (hInd κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ (hW j hj true))
  refine (add_le_add_right hsum 1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Per-environment typed-push errors bound the pull-model spend-linking advantages. -/
private theorem advantage_le_of_typedPush (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) {pPre pS : Polynomial ℕ}
    (hpreB : ∀ κ z, OracleComp.IsQueryBounded (pre κ z) (pPre.eval κ))
    (Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (hSim : ∀ κ C, (Sim κ C).IsExtQueryBounded (pS.eval κ)) (c₁ c₂ : Fin (n + 1))
    (ctx : List Bool) (d : ℕ) (b : Bool) {ν : ℕ → ℝ≥0}
    (hbd : ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
      ucPullBridgeFuel ((pPre + 5).eval κ) (max 1 (pS.eval κ)) ≤ fuel →
      Game.advantage
        (TypedPush.exec (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) ∅
          (spendProbeEnv pre c₁ c₂ ctx d b) κ) z fuel).eval
        (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol Sim ∅
          (spendProbeEnv pre c₁ c₂ ctx d b) κ) z fuel).eval ≤ ν κ) (κ : ℕ) (z : List Bool) :
    advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) Sim ∅
      (spendProbeEnv pre c₁ c₂ ctx d b) κ z ≤ ν κ := by
  have hZ : ProbOracleComp.IsQueryBounded (spendProbeEnv pre c₁ c₂ ctx d b κ z)
      ((pPre + 5).eval κ) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      extQueryBounded_spendProbeEnv pre c₁ c₂ ctx d b ((hpreB κ z).of_le fun q => by
        cases q <;> simp)
  have h := hbd κ z le_rfl
  rwa [eval_exec_ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) ∅ _ κ z hZ
      (Machine.isExtQueryBounded_id _) (ucPullBridgeFuel_mono le_rfl (le_max_left 1 _)),
    eval_exec_ucTypedPushSystem (fact n mc cb).toProtocol Sim ∅ _ κ z hZ (hSim κ ∅)
      (ucPullBridgeFuel_mono le_rfl (le_max_right 1 _))] at h

/-- **Asymptotic embedded `UC.TypedPush` impossibility:** no `PlainACTProtocol` admits a
polynomially external-query-bounded simulator for `fact` with per-`(C, Z)` negligible error in
`ucTypedPushSystem`, if for some polynomially call-bounded issuance prefix, follow-up schedules
avoiding `c1`, and pairwise distinct debits `d j <= dmax`, the issuer eventually reports `c1`'s
pending spend with total probability at least `1 + c` (`0 < c`). -/
theorem not_typedPush_realizes_fact (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ κ z, ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {pPre : Polynomial ℕ} (hpreB : ∀ κ z, OracleComp.IsQueryBounded (pre κ z) (pPre.eval κ))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ κ z, ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (z₀ : List Bool) {c : ℝ≥0} (hc : 0 < c)
    (hcompl : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z₀) :
    ¬ ∃ (Sim : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
          (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
          (RoutedNetR (ACTOutput n) (PlainACTNetR n))) (pS : Polynomial ℕ),
        (∀ κ C, (Sim κ C).IsExtQueryBounded (pS.eval κ)) ∧
          ∀ (C : Finset (Fin (n + 1)))
            (Z : Environment (n + 1) ACTInput (ACTOutput n)
              (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
              (RoutedNetR (ACTOutput n) (PlainACTNetR n))) (pZ : Polynomial ℕ),
            Z.PolyBounded pZ →
              ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
                ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
                  ucPullBridgeFuel (pZ.eval κ) (max 1 (pS.eval κ)) ≤ fuel →
                  Game.advantage
                    (TypedPush.exec (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _)
                      C Z κ) z fuel).eval
                    (TypedPush.exec (ucTypedPushSystem (fact n mc cb).toProtocol Sim C Z κ) z
                      fuel).eval ≤ ν κ := by
  rintro ⟨Sim, pS, hSim, hsim⟩
  have hZ (j : ι) (b : Bool) : (spendProbeEnv pre c₁ c₂ ctx (d j) b).PolyBounded (pPre + 5) :=
    fun κ z => by
      simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
        isCostBounded_spendProbeEnv (fun _ => le_rfl) pre c₁ c₂ ctx (d j) b (hpreB κ z)
  choose ν hν hbd using fun (j : ι) (b : Bool) => hsim ∅ _ _ (hZ j b)
  have hneg := Negligible.sum J fun j _ => (hν j false).add (hν j true)
  have hlim : Filter.Tendsto (fun κ => ∑ j ∈ J, (ν j false κ + ν j true κ)) Filter.atTop
      (nhds 0) := by
    simpa [Finset.sum_apply] using hneg 0
  obtain ⟨κ, hκ₁, hκ₂⟩ := (hcompl.and (hlim.eventually_lt_const hc)).exists
  refine absurd (hκ₁.trans ((deliverProb_sum_le_one_add_advantage P mc cb pre post hpre hne hpost
    J d hd hdm Sim κ z₀).trans ?_)) (not_le.mpr (by simpa [add_comm] using add_lt_add_left hκ₂ 1))
  exact add_le_add_right (Finset.sum_le_sum fun j _ => add_le_add
    (advantage_le_of_typedPush P mc cb pre hpreB Sim hSim c₁ c₂ ctx (d j) false (hbd j false) κ z₀)
    (advantage_le_of_typedPush P mc cb pre hpreB Sim hSim c₁ c₂ ctx (d j) true (hbd j true) κ z₀))
    1

/-! ### Closed non-vacuous witnesses -/

-- The honest relay emits on every spend; in `ucTypedPushGame` at fuels `21 = ucPullBridgeFuel 5 1`
-- (real) and `11 = ucPullBridgeFuel 5 0` (ideal), every query-free simulator suffers total
-- advantage at least `1` on the two spend-linking tests.
private example (S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
      (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2)))
    (hS : (S 0 ∅).IsExtQueryBounded 0) :
    1 ≤ Game.advantage
          (ucTypedPushGame (relayACT 2).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 21)
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 false, []⟩ 0)
          (ucTypedPushGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S (fun _ _ => 11)
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 false, []⟩ 0) +
        Game.advantage
          (ucTypedPushGame (relayACT 2).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 21)
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 true, []⟩ 0)
          (ucTypedPushGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S (fun _ _ => 11)
            ⟨∅, spendProbeEnv (relayPre 2) 1 2 [] 0 true, []⟩ 0) := by
  have h := emitProb_le_typedPush_advantage_add (relayACT 2) (fun _ => 4) (fun _ => 2)
    (relayPre 2) (relayPre_issueOnly 2 [] 0) le_rfl (c₁ := 1) (c₂ := 2) (by decide) S
    (fuelR := fun _ _ => 21) (fuelI := fun _ _ => 11) (κ := 0) (bPre := 0) (tS := 0) (z := [])
    (OracleComp.IsCostBounded.pure _ _) hS (by decide) (by decide)
  rwa [emitProb_relayACT] at h

-- Concrete `ucTypedPushGame` refutation on the honest relay with debits `0` and `1` against every
-- query-free simulator at error `1/5`.
private example (S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
      (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2)))
    (hS : (S 0 ∅).IsExtQueryBounded 0) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (relayACT 2).toProtocol (dummyAdversary 3 _ _) (fun _ _ => 21))
        (ucTypedPushGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S (fun _ _ => 11))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_typedPush_indistinguishableWithin_fact_of_lt (relayACT 2) _ _ (relayPre 2)
    (relayPost 2) (relayPre_issueOnly 2 [] 1) (c₁ := 1) (c₂ := 2) (by decide)
    (relayPost_avoids (by decide)) ({0, 1} : Finset ℕ) id (Set.injOn_id _)
    (fun j hj => by
      simp at hj ⊢
      omega) S (fuelR := fun _ _ => 21) (fuelI := fun _ _ => 11)
    (κ := 0) (bPre := 0) (tS := 0) (r := ()) (z := []) (OracleComp.IsCostBounded.pure _ _) hS
    (by decide) (by decide) (fun _ _ _ => trivial) ?_
  simp only [id, deliverProb_relayACT, Finset.sum_const,
    Finset.card_pair (by decide : (0 : ℕ) ≠ 1), nsmul_eq_mul]
  norm_num

end Cslib.Crypto.Protocols.UC.ACT
