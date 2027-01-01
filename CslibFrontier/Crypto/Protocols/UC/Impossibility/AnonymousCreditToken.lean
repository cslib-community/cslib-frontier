/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.Ideal
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.Real
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Game.Order

/-!
# Plain-Network UC Impossibility and Unlinkability Trade-Off for `fact`

This module proves an unconditional impossibility and a concrete quantitative trade-off for
UC-realizing the ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken.lean`) by any
`PlainACTProtocol`: a protocol whose parties communicate over private, authenticated,
adversarially scheduled point-to-point channels whose routing headers `(src, dst)` are visible to
the network adversary, without any anonymous-ingress hybrid (mix, anonymous channel, or trusted
relay functionality).

All definitions and results are original library formulations (no cited quantitative theorem and
no computational hardness assumption).

## The argument

Fix two distinct clients `c1 != c2`, an issuance prefix `pre` that never submits a spend and only
submits `issueReq ctx a` with `d <= a` (`IssueOnlyQuery ctx d`), and a debit `d`.

1. *Ideal unlinkability* (`eval_exec_fact_spendProbeEnv_swap`): against `fact` and every simulator
   `S`, the environment in which `c1` spends and the environment in which `c2` spends have
   identical output laws, since `fact` reveals only `(sid, ctx, debit)` of a spend.
2. *Real traffic analysis* (`eval_exec_real_spendProbeEnv_right`): in the real world, the
   environment in which `c2` spends never sees a new `c1`-sent header, so it outputs `false`,
   while the environment in which `c1` spends outputs `true` exactly with probability
   `emitProb` (the probability that `c1`'s spend activation emits a packet).
3. *Silence* (`deliverProb_sum_le_one_add_emitProb`): if `c1`'s spend activation emits nothing,
   no follow-up schedule avoiding `c1` can depend on the spend, so for pairwise distinct debits
   `d j` the issuer reports `c1`'s pending spend with total probability at most
   `1 + sum_j emitProb (d j)`.

Combining the three steps, `sum_j deliverProb (d j) <= 1 + sum_j (adv_j + adv_j')`, where
`adv_j, adv_j'` are the distinguishing advantages of the two spend-linking environments at debit
`d j`. A protocol completing spends (issuer sees `c1`'s spend for two distinct debits with total
probability `1 + c`, `c > 0`) therefore has UC error at least `c / (2 * |J|)`.

## Model boundary

* **Network.** Routing headers are visible; payloads are hidden; delivery is adversarial. Joint
  initialization (correlated setup) is allowed. Protocols relying on an anonymous channel or a mix
  hybrid, or on synchronized cover traffic from idle clients, are outside the model.
* **Single-activation spend submission.** Completeness (`deliverProb`) is measured for follow-up
  schedules that never activate the spending client `c1` again (`AvoidsQuery c1`); protocols in
  which the issuer can only learn of a spend after re-activating the client are not covered by the
  completeness hypothesis (the bound then holds vacuously).
* **Execution model.** Static corruption `C = empty`, fixed `n + 1` parties, pull-port
  call-bounded statistical UC; no equivalence with interactive Turing machine UC [Canetti2020] is
  claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.ACT.emitProb_le_advantage_add`: spend-linking lower bound against every
  simulator.
* `Cslib.Crypto.Protocols.UC.ACT.deliverProb_sum_le_one_add_advantage`: pointwise quantitative
  completeness-vs-unlinkability trade-off.
* `Cslib.Crypto.Protocols.UC.ACT.deliverProb_sum_le_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.ACT.not_indistinguishableWithin_fact_of_lt`: concrete
  `Game.IndistinguishableWithin` bound and refutation.
* `Cslib.Crypto.Protocols.UC.ACT.isCostBounded_spendProbeEnv`: call budget of the spend-linking
  environment.
* `Cslib.Crypto.Protocols.UC.ACT.not_realizes_fact`: asymptotic impossibility of `UC.Realizes`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit tokens and spend unlinkability.
-/

namespace Cslib.Crypto.Protocols.UC.ACT

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

variable {n : ℕ} {LState Msg : Type}

/-! ### Spend-linking lower bound and the quantitative trade-off -/

/-- **Spend-linking lower bound:** against every simulator `S`, the emission probability of client
`c1`'s spend activation is at most the sum of the distinguishing advantages of the two
spend-linking environments. -/
public theorem emitProb_le_advantage_add (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) {ctx : List Bool}
    {dmax d : ℕ} {κ : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    (hd : d ≤ dmax) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))) :
    emitProb P pre c₁ c₂ ctx d κ z ≤
      advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx d false) κ z +
        advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx d true) κ z := by
  have hR := eval_exec_real_spendProbeEnv_right P pre hne ctx d κ z
  have hI := eval_exec_fact_spendProbeEnv_swap (mc := mc) (cb := cb) pre hpre hd c₁ c₂ S
  unfold emitProb advantage
  rw [hI, hR, Game.advantage_pure_false_left]
  exact (Game.succProbability_le_add_of_advantage_le le_rfl).trans_eq (add_comm _ _)

/-- **Quantitative completeness-vs-unlinkability trade-off:** against every simulator `S`, for
pairwise distinct debits `d j <= dmax` (`j in J`) and follow-up schedules `post` avoiding `c1`,
`sum_j deliverProb (d j) <= 1 + sum_j (adv_j + adv_j')`. -/
public theorem deliverProb_sum_le_one_add_advantage (P : PlainACTProtocol n LState Msg)
    (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ} {κ : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))) :
    ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z ≤
      1 + ∑ j ∈ J,
        (advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
            (spendProbeEnv pre c₁ c₂ ctx (d j) false) κ z +
          advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
            (spendProbeEnv pre c₁ c₂ ctx (d j) true) κ z) :=
  (deliverProb_sum_le_one_add_emitProb P pre post c₁ c₂ ctx hpost J d hd).trans
    (add_le_add_right (Finset.sum_le_sum fun j hj =>
      emitProb_le_advantage_add P mc cb pre hpre (hdm j hj) hne S) 1)

/-- **Concrete `Game.IndistinguishableWithin` bound:** if `ucGame` of `P.toProtocol` (dummy
adversary) and of `fact` (simulator `S`) are `(Within, eps)`-indistinguishable and `Within kappa r`
admits all `2 * |J|` spend-linking tests at auxiliary input `z`, then
`sum_j deliverProb (d j) <= 1 + 2 * |J| * eps kappa r`. -/
public theorem deliverProb_sum_le_of_indistinguishableWithin {Resource : Type*}
    (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ} {κ : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hW : ∀ j ∈ J, ∀ b, Within κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) b, z⟩)
    (hInd : Game.IndistinguishableWithin (ucGame P.toProtocol (dummyAdversary (n + 1) _ _))
      (ucGame (fact n mc cb).toProtocol S) Within ε) :
    ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z ≤ 1 + 2 * J.card * ε κ r := by
  refine (deliverProb_sum_le_one_add_advantage P mc cb pre post hpre hne hpost J d hd hdm S).trans
    ?_
  have hsum : ∑ j ∈ J,
      (advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx (d j) false) κ z +
        advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx (d j) true) κ z) ≤ ∑ _j ∈ J, (ε κ r + ε κ r) :=
    Finset.sum_le_sum fun j hj => add_le_add
      (hInd κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) false, z⟩ (hW j hj false))
      (hInd κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) true, z⟩ (hW j hj true))
  refine (add_le_add_right hsum 1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Concrete refutation:** no simulator achieves `(Within, eps)`-indistinguishability between
`P.toProtocol` and `fact` when `1 + 2 * |J| * eps kappa r < sum_j deliverProb (d j)` on admitted
spend-linking tests. -/
public theorem not_indistinguishableWithin_fact_of_lt {Resource : Type*}
    (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    {ctx : List Bool} {dmax : ℕ} {κ : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    {Within : ℕ → Resource → UCTest (n + 1) ACTInput (ACTOutput n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)) →
      Prop}
    {ε : ℕ → Resource → ℝ≥0} {r : Resource}
    (hW : ∀ j ∈ J, ∀ b, Within κ r ⟨∅, spendProbeEnv pre c₁ c₂ ctx (d j) b, z⟩)
    (hlt : 1 + 2 * J.card * ε κ r < ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z) :
    ¬ Game.IndistinguishableWithin (ucGame P.toProtocol (dummyAdversary (n + 1) _ _))
      (ucGame (fact n mc cb).toProtocol S) Within ε := fun hInd =>
  not_le_of_gt hlt (deliverProb_sum_le_of_indistinguishableWithin P mc cb pre post hpre hne hpost
    J d hd hdm S hW hInd)

/-! ### Call budget and asymptotic impossibility -/

private theorem cost_query_bind {α : Type}
    {cost : ℕ ⊕ ((Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) → ℕ}
    (hcost : ∀ q, cost (.inr q) ≤ 1)
    (q : (Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n))
    {k : PlainACTEnvSpec n q → ProbOracleComp (PlainACTEnvSpec n) α} {m : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded cost (k r) m) :
    OracleComp.IsCostBounded cost (ProbOracleComp.query q >>= k) (m + 1) :=
  ((OracleComp.IsCostBounded.query (Sum.inr q)).bind hk).mono (by
    have := hcost q
    omega)

/-- **Call budget of the spend-linking environment:** under any cost charging at most `1` per
external query (for instance `OracleComp.IsQueryBounded` or `ProbOracleComp.IsQueryBounded`), if
the issuance prefix costs at most `b`, then `spendProbeEnv` costs at most `b + 5`. -/
public theorem isCostBounded_spendProbeEnv
    {cost : ℕ ⊕ ((Fin (n + 1) × ACTInput) ⊕ RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) → ℕ}
    (hcost : ∀ q, cost (.inr q) ≤ 1)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) (c₁ c₂ : Fin (n + 1))
    (ctx : List Bool) (d : ℕ) (right : Bool) {κ b : ℕ} {z : List Bool}
    (hpre : OracleComp.IsCostBounded cost (pre κ z) b) :
    OracleComp.IsCostBounded cost (spendProbeEnv pre c₁ c₂ ctx d right κ z) (b + 5) := by
  refine hpre.bind fun rs => ?_
  simp only [pollNotes, bind_assoc, pure_bind]
  refine cost_query_bind hcost _ fun o₁ => cost_query_bind hcost _ fun o₂ => ?_
  rcases issuedPair o₁ o₂ with _ | ⟨u₁, u₂⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · exact cost_query_bind hcost _ fun _ => cost_query_bind hcost _ fun _ =>
      cost_query_bind hcost _ fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Asymptotic plain-network UC impossibility (`UC.Realizes`):** no `PlainACTProtocol` realizes
`fact` if, for some polynomially call-bounded issuance prefix, follow-up schedules avoiding `c1`,
and pairwise distinct debits `d j <= dmax`, the issuer eventually reports `c1`'s pending spend with
total probability at least `1 + c` (`0 < c`). -/
public theorem not_realizes_fact (P : PlainACTProtocol n LState Msg) (mc cb : ℕ → ℕ)
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ))
    (post : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (Option (ACTOutput n)))
    (z₀ : List Bool) {ctx : List Bool} {dmax : ℕ}
    (hpre : ∀ᶠ κ in Filter.atTop,
      ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z₀))
    {pPre : Polynomial ℕ}
    (hpreB : ∀ᶠ κ in Filter.atTop, OracleComp.IsQueryBounded (pre κ z₀) (pPre.eval κ))
    {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (hpost : ∀ᶠ κ in Filter.atTop,
      ProbOracleComp.QueriesSatisfy (AvoidsQuery c₁) (post κ z₀)) {ι : Type*}
    (J : Finset ι) (d : ι → ℕ) (hd : Set.InjOn d J) (hdm : ∀ j ∈ J, d j ≤ dmax)
    {c : ℝ≥0} (hc : 0 < c)
    (hcompl : ∀ᶠ κ in Filter.atTop,
      1 + c ≤ ∑ j ∈ J, deliverProb P pre post c₁ c₂ ctx (d j) κ z₀) :
    ¬ Realizes P.toProtocol (fact n mc cb) := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hbd⟩ := hsim (pPre + 5)
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp hpreB
  let pre' : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ) :=
    fun κ _ => if κ₀ ≤ κ then pre κ z₀ else pure (0, 0)
  have hZ (j : ι) (b : Bool) : (spendProbeEnv pre' c₁ c₂ ctx (d j) b).PolyBounded (pPre + 5) :=
    fun κ z => by
      have hpre' : OracleComp.IsQueryBounded (pre' κ z) (pPre.eval κ) := by
        dsimp only [pre']
        split_ifs with hκ
        · exact hκ₀ κ hκ
        · exact (OracleComp.IsCostBounded.pure _ _).mono (Nat.zero_le _)
      simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
        isCostBounded_spendProbeEnv (fun _ => le_rfl) pre' c₁ c₂ ctx (d j) b hpre'
  have hlim : Filter.Tendsto (fun κ => (2 * J.card : ℝ≥0) * ν κ) Filter.atTop (nhds 0) := by
    simpa using (hν 0).const_mul (2 * J.card : ℝ≥0)
  obtain ⟨κ, ⟨hκ₁, hpreκ, hpostκ⟩, hκ₂, hκ₀'⟩ :=
    ((hcompl.and (hpre.and hpost)).and
      ((hlim.eventually_lt_const hc).and (Filter.eventually_ge_atTop κ₀))).exists
  refine absurd (hκ₁.trans ((deliverProb_sum_le_one_add_advantage P mc cb pre post hpreκ hne
    hpostκ J d hd hdm S).trans ?_))
    (not_le.mpr (by simpa [add_comm] using add_lt_add_left hκ₂ 1))
  have hadv (j : ι) (b : Bool) :
      advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx (d j) b) κ z₀ =
        advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre' c₁ c₂ ctx (d j) b) κ z₀ := by
    simp only [advantage, exec, spendProbeEnv, pre', hκ₀', ↓reduceIte]
  have hsum : ∑ j ∈ J,
      (advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx (d j) false) κ z₀ +
        advantage P.toProtocol (fact n mc cb).toProtocol (dummyAdversary (n + 1) _ _) S ∅
          (spendProbeEnv pre c₁ c₂ ctx (d j) true) κ z₀) ≤ ∑ _j ∈ J, (ν κ + ν κ) :=
    Finset.sum_le_sum fun j _ => by
      rw [hadv j false, hadv j true]
      exact add_le_add (hbd ∅ _ (hZ j false) κ z₀) (hbd ∅ _ (hZ j true) κ z₀)
  refine (add_le_add_right hsum 1).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Closed non-vacuous witnesses -/

-- Two interleaved spend sessions of the honest relay: both packets stay pending with their own
-- sender headers (no write-once slot), and delivering them in order updates the issuer each time.
private example (κ : ℕ) :
    let s₀ : PlainACTState 2 (Option (List Bool × ℕ)) (List Bool × ℕ) := ⟨fun _ => none, []⟩
    ((plainACTOnInput (relayACT 2) κ 1 (.spendReq 0 [] 3) s₀).eval.bind fun r₁ =>
      (plainACTOnInput (relayACT 2) κ 2 (.spendReq 0 [true] 5) r₁.2).eval.bind fun r₂ =>
        (plainACTOnNet (relayACT 2) κ (.deliver 0 0) r₂.2).eval.bind fun r₃ =>
          (plainACTOnNet (relayACT 2) κ (.deliver 0 0) r₃.2).eval.map fun r₄ =>
            (headersOf r₂.2.net, r₃.2.loc 0, r₄.2.loc 0, r₄.2.net.length)) =
      PMF.pure ([(1, 0), (2, 0)], some ([], 3), some ([true], 5), 0) := by
  simp [plainACTOnInput, plainACTOnNet, relayACT, applyInput, applyRecv, tagFrom, headersOf]

-- The honest relay emits on every spend, so every simulator for `fact` suffers total advantage at
-- least `1` on the two spend-linking environments (`emitProb = 1`).
private example (S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
      (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2))) :
    1 ≤ advantage (relayACT 2).toProtocol (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol
          (dummyAdversary 3 _ _) S ∅ (spendProbeEnv (relayPre 2) 1 2 [] 0 false) 0 [] +
        advantage (relayACT 2).toProtocol (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol
          (dummyAdversary 3 _ _) S ∅ (spendProbeEnv (relayPre 2) 1 2 [] 0 true) 0 [] := by
  have h := emitProb_le_advantage_add (relayACT 2) (fun _ => 4) (fun _ => 2) (relayPre 2)
    (relayPre_issueOnly 2 [] 0 0 []) le_rfl (c₁ := 1) (c₂ := 2) (by decide) S
  rwa [emitProb_relayACT] at h

-- Concrete refutation on the honest relay with two distinct debits (`0` and `1`): the issuer
-- reports each with probability `1`, so no simulator achieves error `1/5` (`1 + 4/5 < 2`).
private example (S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
      (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2))) :
    ¬ Game.IndistinguishableWithin (ucGame (relayACT 2).toProtocol (dummyAdversary 3 _ _))
      (ucGame (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine not_indistinguishableWithin_fact_of_lt (relayACT 2) _ _ (relayPre 2) (relayPost 2)
    (relayPre_issueOnly 2 [] 1 0 []) (c₁ := 1) (c₂ := 2) (by decide)
    (relayPost_avoids (by decide) 0 []) ({0, 1} : Finset ℕ) id (Set.injOn_id _) (fun j hj => by
      simp at hj ⊢
      omega) S
    (r := ()) (fun _ _ _ => trivial) ?_
  simp only [id, deliverProb_relayACT, Finset.sum_const, Finset.card_pair (by decide : (0 : ℕ) ≠ 1),
    nsmul_eq_mul]
  norm_num

end Cslib.Crypto.Protocols.UC.ACT
