/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete UC Security Bounds and Broken-Variant Separations for `fact`

This module is **original library infrastructure** (no cited theorem from a paper) equipping the
ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with concrete
UC security bounds in `Game.IndistinguishableWithin` and `Game.SuccWithin`, together with sharp
`succProbability = 1` separations against broken functionality variants:

1. **Passive invariant monitoring and conservation/range preservation:** `factMonitor` matches
   `fact` identically in closed UC execution (`eval_exec_factMonitor_eq_fact`,
   `factMonitor_indistinguishableWithin`) while recording any violation of credit conservation
   (`totalSpent ≤ totalGranted`, `totalSpent + totalOutstanding = totalGranted`), `(V4)` note range
   bounds (`< maxCredit κ`), unique note handles, or `deliverSpend` note consumption. Lifting
   `ACTState.Inv` through `execMachine` (`execMachine_fact_inv`) gives `0` violation probability
   (`factMonitor_safety_succWithin`).
2. **Concrete double-spend impossibility (`fact_doubleSpend_succWithin`):** no adversary or
   environment can finalize two accepted spends referencing the same `noteId` against `fact`
   (`Game.SuccWithin` with error `0` over arbitrary `{Resource}`, `Within`, `A`, `C`, `c`, `z`),
   whereas `factNoConsume` (skipping note consumption on `deliverSpend`) is broken with
   `succProbability = 1` by the query-bounded `actDoubleSpendAttack`
   (`succProbability_actDoubleSpendAttack_factNoConsume_eq_one`).
3. **Issuer-authorized credit origin (`fact_unauthSpend_succWithin`):** when issuer `0 ∉ C` never
   issues `.issueDecide _ true` (`ACTProgNoIssueAccept`), no honest client can finalize an accepted
   spend against `fact`, whereas `factNoIssuerAuth` (omitting the `i = 0` issuer check on
   `issueDecide`) is broken with `succProbability = 1` via corrupted-party approval
   (`succProbability_actUnauthSpendAttack_factNoIssuerAuth_eq_one`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACTMonitorState`,
  `Cslib.Crypto.Protocols.UC.actStateSafe`,
  `Cslib.Crypto.Protocols.UC.factMonitor`,
  `Cslib.Crypto.Protocols.UC.factMonitorGame`: passive invariant monitor and execution safety game.
* `Cslib.Crypto.Protocols.UC.ACTDoubleSpendAdv`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendGame`: adaptive concrete UC double-spend experiment.
* `Cslib.Crypto.Protocols.UC.factNoConsume`,
  `Cslib.Crypto.Protocols.UC.actForwardAdv`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendAttack`: unconsumed-note variant and explicit witness.
* `Cslib.Crypto.Protocols.UC.ACTProgNoIssueAccept`,
  `Cslib.Crypto.Protocols.UC.ACTUnauthSpendAdv`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendGame`: issuer-authorization experiment.
* `Cslib.Crypto.Protocols.UC.factNoIssuerAuth`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendAttack`: unguarded `issueDecide` variant and witness.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_factMonitor_eq_fact`,
  `Cslib.Crypto.Protocols.UC.factMonitor_indistinguishableWithin`: exact passive-monitor
  execution equivalence and `0` distinguishing advantage over arbitrary `{Resource}` and `Within`.
* `Cslib.Crypto.Protocols.UC.execMachine_fact_inv`,
  `Cslib.Crypto.Protocols.UC.factMonitorGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.factMonitor_safety_succWithin`: `ACTState.Inv` propagation and `0`
  monitor-violation probability over arbitrary `A`, `C`, `z`, `{Resource}`, and `Within`.
* `Cslib.Crypto.Protocols.UC.fact_doubleSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_doubleSpend_succWithin`: unconditional `0`-error double-spend
  prevention for `fact`.
* `Cslib.Crypto.Protocols.UC.actDoubleSpendAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_actDoubleSpendAttack_factNoConsume_eq_one`: tight
  query-bounded `succProbability = 1` break of `factNoConsume`.
* `Cslib.Crypto.Protocols.UC.fact_unauthSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_unauthSpend_succWithin`: `0`-error issuer-authorization
  soundness under honest issuer `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.actUnauthSpendAttack_noIssueAccept`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_actUnauthSpendAttack_factNoIssuerAuth_eq_one`: tight
  query-bounded `succProbability = 1` break of `factNoIssuerAuth`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

/-! ### Common abbreviations and shared `execMachine` helpers -/

/-- Protocol signature of the `(n + 1)`-party ideal anonymous credit token functionality. -/
abbrev ACTProtocol (n : ℕ) :=
  Protocol (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)

/-- Execution oracle interface seen by environments interacting with an `ACTProtocol n`. -/
abbrev actExecSpec (n : ℕ) (AdvQ AdvR : Type) :=
  execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR

/-- Stateless adversary forwarding routed network queries unchanged to the protocol network port. -/
@[expose] def actForwardAdv (n : ℕ) :
    ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun q => StateT.lift (queryNet q) }

private theorem execMachine_pureIdeal_preserves_of {n : ℕ} {In Out BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (hBackStep : ∀ q s, F.onBackdoor q s = pure (stepBack q s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (InvQ : (Fin n × In) ⊕ AdvQ → Prop) (Q : F.State → Prop)
    (hInHon : ∀ j x s, InvQ (.inl (j, x)) → Q s → Q (stepIn j x s).2)
    (hInCor : ∀ j x s, j ∈ C → Q s → Q (stepIn j x s).2)
    (hBack : ∀ q s, Q s → Q (stepBack q s).2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (hProg : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) InvQ) prog)
    {st₀ : (execMachine F.toProtocol A κ C).State} (hs : Q st₀.2)
    {x : α × (execMachine F.toProtocol A κ C).State}
    (hx : x ∈ (closeEval ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) :
    Q x.2.2 := by
  have hSamp : ∀ {β : Type} {v y : β},
      y ∈ (closeEval (ProbOracleComp.sample (pure v : ProbComp β))).support → y = v := by
    intro _ _ _ h
    erw [closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    exact h
  refine Machine.mem_support_closeEval_runFrom_invariant (execMachine F.toProtocol A κ C) InvQ
    (fun a b => Q a.2 → Q b.2) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) prog hProg st₀ hx ?_ hs
  rintro (⟨i, inp⟩ | aq) ⟨sA', sP'⟩ ⟨r', ⟨sA'', sP''⟩⟩ hi hy hns
  · by_cases hiC : i ∈ C
    · erw [execMachine_handle_inl_of_mem F.toProtocol A κ C hiC, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      cases (Prod.mk.inj (Prod.mk.inj hy).2).2
      exact hns
    · erw [execMachine_handle_inl_of_notMem F.toProtocol A κ C hiC,
        Machine.mem_support_closeEval_map] at hy
      rcases hy with ⟨rp, hrp, heq⟩
      dsimp only [IdealFunctionality.toProtocol, StateT.run] at hrp
      rw [hInStep i inp sP'] at hrp
      obtain rfl := hSamp hrp
      rw [← (Prod.mk.inj (Prod.mk.inj heq).2).2]
      exact hInHon i inp sP' hi hns
  · erw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨⟨⟨ra, sA1⟩, sP1⟩, hz, heq⟩
    rw [← (Prod.mk.inj (Prod.mk.inj heq).2).2]
    rw [closeEval_runFrom_liftNet] at hz
    refine ProbOracleComp.runWith_invariant
      (fun q t => closeEval (((corruptRouter C (F.toProtocol κ C)).handle (.inr q)).run t))
      Q (fun q₀ s₀ h0s r₀ s₁ hr₀ => ?_) (((A κ C).handle aq).run sA') sP' hns (ra, sA1) sP1 hz
    rcases q₀ with ⟨j, x₀⟩ | bq
    · by_cases hj : j ∈ C
      · erw [corruptRouter_handle_inr_inl_of_mem _ _ hj, StateT.run_map, closeEval_map,
          PMF.mem_support_map_iff] at hr₀
        rcases hr₀ with ⟨rp, hrp, heq'⟩
        dsimp only [IdealFunctionality.toProtocol, StateT.run] at hrp
        rw [hInStep j x₀ s₀] at hrp
        obtain rfl := hSamp hrp
        rw [← (Prod.mk.inj heq').2]
        exact hInCor j x₀ s₀ hj h0s
      · erw [corruptRouter_handle_inr_inl_of_notMem _ _ hj, StateT.run_pure,
          Machine.mem_support_closeEval_pure] at hr₀
        cases (Prod.mk.inj hr₀).2
        exact h0s
    · erw [corruptRouter_handle_inr_inr, StateT.run_map, closeEval_map,
        PMF.mem_support_map_iff] at hr₀
      rcases hr₀ with ⟨rp, hrp, heq'⟩
      dsimp only [IdealFunctionality.toProtocol, StateT.run] at hrp
      rw [hBackStep bq s₀] at hrp
      obtain rfl := hSamp hrp
      rw [← (Prod.mk.inj heq').2]
      exact hBack bq s₀ h0s

private theorem execMachine_pureIdeal_preserves {n : ℕ} {In Out BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (hBackStep : ∀ q s, F.onBackdoor q s = pure (stepBack q s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (Q : F.State → Prop)
    (hIn : ∀ j x s, Q s → Q (stepIn j x s).2)
    (hBack : ∀ q s, Q s → Q (stepBack q s).2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    {st₀ : (execMachine F.toProtocol A κ C).State} (hs : Q st₀.2)
    {x : α × (execMachine F.toProtocol A κ C).State}
    (hx : x ∈ (closeEval ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) :
    Q x.2.2 :=
  execMachine_pureIdeal_preserves_of F stepIn stepBack hInStep hBackStep A κ C
    (fun _ => True) Q (fun j x s _ hs => hIn j x s hs) (fun j x s _ hs => hIn j x s hs) hBack
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by rcases q <;> trivial) prog) hs hx

private theorem false_of_runFrom_pure_mem_support {n : ℕ}
    {In Out BackQ BackR AdvQ AdvR : Type}
    (π : Protocol n In Out BackQ BackR) (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : (execMachine π A κ C).State) {b : Bool} {st' : (execMachine π A κ C).State}
    (h : (b, st') ∈ (closeEval ((execMachine π A κ C).runFrom (pure false) st)).support) :
    b = false := by
  erw [Machine.runFrom_pure, closeEval_pure, PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

private theorem execMachine_fact_link_support {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (κ : ℕ)
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) {b : Bool}
    (hb : b ∈ ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).run prog).eval.support) :
    ∃ st₀ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State,
      (st₀.2.Inv maxCredit ∧ st₀.2.secParam = κ) ∧
        st₀.2 = ({ secParam := κ, corrupt := C } : ACTState n) ∧
        ∃ stFin, (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ
          C).runFrom prog st₀)).support := by
  change b ∈ (closeEval ((execMachine _ A κ C).link _)).support at hb
  erw [Machine.link, closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hmap⟩
  rw [closeEval_map, PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨⟨b', stFin⟩, hprog, rfl⟩
  erw [closeEval_sample] at hst₀
  have hP := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, fact] at hP
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
  exact ⟨st₀, ⟨hP ▸ ACTState.inv_init maxCredit κ C, hP ▸ rfl⟩, hP, stFin, hprog⟩

private theorem runFrom_queryParty_pure_ideal {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (hStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In)
    (st : (execMachine F.toProtocol A κ C).State) :
    (execMachine F.toProtocol A κ C).runFrom (queryParty i x) st =
      pure ((stepIn i x st.2).1, (st.1, (stepIn i x st.2).2)) := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ A κ C hi]
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  change ((fun p : Option Out × F.State => (p.1, st.1, p.2)) <$>
    ProbOracleComp.sample (F.onInput i x st.2)) = _
  rw [hStep i x st.2, ProbOracleComp.sample_pure, map_pure]

private theorem runFrom_queryParty_mem_ideal {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (π : Protocol n In Out BackQ BackR) (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∈ C) (x : In)
    (st : (execMachine π A κ C).State) :
    (execMachine π A κ C).runFrom (queryParty i x) st = pure (none, st) := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_mem π A κ C hi, StateT.run_pure]

private theorem runFrom_forwardAdv_queryAdv {n : ℕ}
    (F : IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n))
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (q : RoutedNetQ (n + 1) ACTInput ACTBackQ)
    {r : RoutedNetR (ACTOutput n) (ACTBackR n)} {sF sF' : F.State}
    (hq : ((corruptRouter C (F.toProtocol κ C)).handle (.inr q)).run sF = pure (r, sF')) :
    (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
        (queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) q) ((), sF) =
      pure (r, ((), sF')) := by
  erw [Machine.runFrom_query, execMachine_handle_inr]
  dsimp only [actForwardAdv, liftNet, queryNet]
  erw [StateT.run_lift, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  simp only [Machine.liftRightProgram_pure]
  erw [Machine.runFrom_bind, Machine.runFrom_query, hq, pure_bind, Machine.runFrom_pure, map_pure]
  rfl

private theorem runFrom_forwardAdv_inl_mem {n : ℕ}
    (F : IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n))
    (stepIn : Fin (n + 1) → ACTInput → F.State → Option (ACTOutput n) × F.State)
    (hStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (κ : ℕ) (C : Finset (Fin (n + 1))) {j : Fin (n + 1)} (hj : j ∈ C)
    (x : ACTInput) (sF : F.State) :
    (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
        (queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inl (j, x))) ((), sF) =
      pure (.inl (stepIn j x sF).1, ((), (stepIn j x sF).2)) := by
  refine runFrom_forwardAdv_queryAdv F κ C (.inl (j, x)) ?_
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hj]
  erw [StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  erw [hStep j x sF, ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem runFrom_forwardAdv_inr {n : ℕ}
    (F : IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n))
    (stepBack : ACTBackQ → F.State → ACTBackR n × F.State)
    (hStep : ∀ q s, F.onBackdoor q s = pure (stepBack q s))
    (κ : ℕ) (C : Finset (Fin (n + 1))) (bq : ACTBackQ) (sF : F.State) :
    (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
        (queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr bq)) ((), sF) =
      pure (.inr (stepBack bq sF).1, ((), (stepBack bq sF).2)) := by
  refine runFrom_forwardAdv_queryAdv F κ C (.inr bq) ?_
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  erw [hStep bq sF, ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem runFrom_bind_queryParty_ideal {n : ℕ} {In Out BackQ BackR AdvQ AdvR β : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (hStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In)
    (st : (execMachine F.toProtocol A κ C).State)
    (k : Option Out → ProbOracleComp (execSpec n In Out AdvQ AdvR) β) :
    (execMachine F.toProtocol A κ C).runFrom (queryParty i x >>= k) st =
      (execMachine F.toProtocol A κ C).runFrom
        (k (stepIn i x st.2).1) (st.1, (stepIn i x st.2).2) := by
  erw [Machine.runFrom_bind, runFrom_queryParty_pure_ideal F stepIn hStep A κ C hi x st, pure_bind]
  rfl

private theorem runFrom_bind_forwardAdv_inr {n : ℕ} {β : Type}
    (F : IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n))
    (stepBack : ACTBackQ → F.State → ACTBackR n × F.State)
    (hStep : ∀ q s, F.onBackdoor q s = pure (stepBack q s))
    (κ : ℕ) (C : Finset (Fin (n + 1))) (bq : ACTBackQ) (sF : F.State)
    (k : RoutedNetR (ACTOutput n) (ACTBackR n) →
      ProbOracleComp (actExecSpec n (RoutedNetQ (n + 1) ACTInput ACTBackQ)
        (RoutedNetR (ACTOutput n) (ACTBackR n))) β) :
    (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
        (queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr bq) >>= k)
        ((), sF) =
      (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
        (k (.inr (stepBack bq sF).1)) ((), (stepBack bq sF).2) := by
  erw [Machine.runFrom_bind, runFrom_forwardAdv_inr F stepBack hStep κ C bq sF, pure_bind]
  rfl

private theorem runFrom_spendRound {n : ℕ}
    (F : IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n))
    (stepIn : Fin (n + 1) → ACTInput → F.State → Option (ACTOutput n) × F.State)
    (stepBack : ACTBackQ → F.State → ACTBackR n × F.State)
    (hIn : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (hBack : ∀ q s, F.onBackdoor q s = pure (stepBack q s))
    (κ : ℕ) (C : Finset (Fin (n + 1))) {c : Fin (n + 1)} (hc : c ∉ C)
    (h0 : (0 : Fin (n + 1)) ∉ C) (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
    (refund? : Option ℕ) (sid : ℕ) (res? : Option ACTSpendResult) (s s1 s2 s3 : F.State)
    (ho : (stepIn c (.spendReq noteId ctx debit) s).1 = some (.spendId sid))
    (hs1 : (stepIn c (.spendReq noteId ctx debit) s).2 = s1)
    (hs2 : (stepIn 0 (.spendRefund sid refund?) s1).2 = s2)
    (hs3 : (stepBack (.deliverSpend sid) s2).2 = s3)
    (hp1 : (stepIn c (.pollSpend sid) s3).1 = some (.spendResult res?))
    (hp2 : (stepIn c (.pollSpend sid) s3).2 = s3)
    (k : Option (ACTOutput n) → ProbOracleComp (actExecSpec n
      (RoutedNetQ (n + 1) ACTInput ACTBackQ) (RoutedNetR (ACTOutput n) (ACTBackR n))) Bool) :
    (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
      (queryParty (n := n + 1) (Out := ACTOutput n) c (.spendReq noteId ctx debit) >>= fun out =>
        match out with
        | some (.spendId sid') =>
          queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid' refund?) >>= fun _ =>
          queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n)
            (.inr (.deliverSpend sid')) >>= fun _ =>
          queryParty (n := n + 1) (Out := ACTOutput n) c (.pollSpend sid') >>= k
        | _ => return false) ((), s) =
      (execMachine F.toProtocol (actForwardAdv n) κ C).runFrom
        (k (some (.spendResult res?))) ((), s3) := by
  erw [runFrom_bind_queryParty_ideal F stepIn hIn (actForwardAdv n) κ C hc _ ((), s)]
  rw [ho, hs1]
  dsimp only
  erw [runFrom_bind_queryParty_ideal F stepIn hIn (actForwardAdv n) κ C h0 _ ((), s1)]
  rw [hs2]
  erw [runFrom_bind_forwardAdv_inr F stepBack hBack κ C (.deliverSpend sid) s2]
  rw [hs3]
  erw [runFrom_bind_queryParty_ideal F stepIn hIn (actForwardAdv n) κ C hc _ ((), s3)]
  rw [hp1, hp2]

private theorem queriesSatisfy_probQuery {ι : Type} {spec : OracleSpec ι}
    {p : ι → Prop} {q : ι} (hq : p q) :
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) p)
      (ProbOracleComp.query (spec := spec) q) := by
  classical
  simpa [OracleComp.QueriesSatisfy, ProbOracleComp.query, hq] using
    OracleComp.IsCostBounded.query
      (cost := fun x => if Sum.elim (fun _ => True) p x then 0 else 1) (Sum.inr q)

private theorem succWithin_false_of_support {D : Type} {Resource : Type*}
    {game : D → ℕ → Game} {Within : ℕ → Resource → D → Prop}
    (hfalse : ∀ d κ b, b ∈ (game d κ).support → b = false) :
    Game.SuccWithin game Within (fun _ _ => 0) := by
  intro κ _ d _
  have hzero : (game d κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (hfalse d κ true hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

private theorem factOnInput_step_inv_zero {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (x : ACTInput) (s : ACTState n) :
    (factOnInput maxCredit ctxBound 0 x s).2.secParam = s.secParam ∧
    (factOnInput maxCredit ctxBound 0 x s).2.notes = s.notes ∧
    (∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
      s.issueReqs[r]? = some e → e.phase = .finalized nid? →
      (factOnInput maxCredit ctxBound 0 x s).2.issueReqs[r]? = some e) ∧
    (∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
      s.spendReqs[k]? = some e → e.phase = .finalized res? →
      (factOnInput maxCredit ctxBound 0 x s).2.spendReqs[k]? = some e) ∧
    (∀ (k nd : ℕ) (ct : List Bool) (db : ℕ) (c : Fin (n + 1)),
      s.spendReqs[k]? = some { phase := .pending nd ct db, client := c } →
      (factOnInput maxCredit ctxBound 0 x s).2.spendReqs[k]? =
        some { phase := .pending nd ct db, client := c } ∨
      ∃ rf?, (factOnInput maxCredit ctxBound 0 x s).2.spendReqs[k]? =
        some { phase := .decided rf? nd ct db, client := c }) ∧
    (∀ k : ℕ, (∀ (nd : ℕ) (ct : List Bool) (db : ℕ) (c : Fin (n + 1)),
        s.spendReqs[k]? ≠ some { phase := .pending nd ct db, client := c }) →
      (factOnInput maxCredit ctxBound 0 x s).2.spendReqs[k]? = s.spendReqs[k]?) ∧
    ((∀ reqId acc, x ≠ .issueDecide reqId acc) →
      (factOnInput maxCredit ctxBound 0 x s).2.issueReqs = s.issueReqs) := by
  have hSame : ∀ {s' : ACTState n}, s' = s →
      s'.secParam = s.secParam ∧ s'.notes = s.notes ∧
      (∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
        s.issueReqs[r]? = some e → e.phase = .finalized nid? → s'.issueReqs[r]? = some e) ∧
      (∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
        s.spendReqs[k]? = some e → e.phase = .finalized res? → s'.spendReqs[k]? = some e) ∧
      (∀ (k nd : ℕ) (ct : List Bool) (db : ℕ) (c : Fin (n + 1)),
        s.spendReqs[k]? = some { phase := .pending nd ct db, client := c } →
        s'.spendReqs[k]? = some { phase := .pending nd ct db, client := c } ∨
        ∃ rf?, s'.spendReqs[k]? = some { phase := .decided rf? nd ct db, client := c }) ∧
      (∀ k : ℕ, (∀ (nd : ℕ) (ct : List Bool) (db : ℕ) (c : Fin (n + 1)),
          s.spendReqs[k]? ≠ some { phase := .pending nd ct db, client := c }) →
        s'.spendReqs[k]? = s.spendReqs[k]?) ∧
      ((∀ reqId acc, x ≠ .issueDecide reqId acc) → s'.issueReqs = s.issueReqs) := by
    rintro _ rfl
    exact ⟨rfl, rfl, fun he _ => he, fun he _ => he, fun _ _ _ _ _ h => Or.inl h,
      fun _ _ => rfl, fun _ => rfl⟩
  cases x with
  | issueDecide reqId _ =>
    dsimp only [factOnInput]
    cases hri : s.issueReqs[reqId]? with
    | none => exact hSame rfl
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases pi with
      | decided _ _ _ | finalized _ => exact hSame rfl
      | pending _ _ =>
        refine ⟨rfl, rfl, fun {r e nid?} he hph => ?_, fun he _ => he,
          fun _ _ _ _ _ h => Or.inl h, fun _ _ => rfl, fun h0 => False.elim (h0 reqId _ rfl)⟩
        have hne : reqId ≠ r := by
          rintro rfl
          cases (congrArg ACTIssueEntry.phase (Option.some.inj (hri.symm.trans he))).trans hph
        simpa [List.getElem?_set_ne hne] using he
  | spendRefund sid rf? =>
    dsimp only [factOnInput]
    simp only [↓reduceIte]
    split_ifs
    · cases hrs : s.spendReqs[sid]? with
      | none => exact hSame rfl
      | some es =>
        rcases es with ⟨ps, cs⟩
        cases ps with
        | decided _ _ _ _ | finalized _ => exact hSame rfl
        | pending nd ct db =>
          refine ⟨rfl, rfl, fun he _ => he, fun {k e res?} he hph => ?_, fun k _ _ _ _ hk => ?_,
            fun k hnp => ?_, fun _ => rfl⟩
          · have hne : sid ≠ k := by
              rintro rfl
              cases (congrArg ACTSpendEntry.phase (Option.some.inj (hrs.symm.trans he))).trans hph
            simpa [List.getElem?_set_ne hne] using he
          · by_cases hEq : sid = k
            · subst k
              cases Option.some.inj (hrs.symm.trans hk)
              exact Or.inr ⟨rf?, by
                simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hrs).1]⟩
            · exact Or.inl (by simpa [List.getElem?_set_ne hEq] using hk)
          · exact List.getElem?_set_ne fun h : sid = k => hnp nd ct db cs (h ▸ hrs)
    · exact hSame rfl
  | _ => exact hSame rfl

private theorem factOnInput_step_inv_pos {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {j : Fin (n + 1)} (hj : j ≠ 0) (x : ACTInput) (s : ACTState n) :
    (factOnInput maxCredit ctxBound j x s).2.secParam = s.secParam ∧
    (factOnInput maxCredit ctxBound j x s).2.notes = s.notes ∧
    (∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
      s.issueReqs[r]? = some e → e.phase = .finalized nid? →
      (factOnInput maxCredit ctxBound j x s).2.issueReqs[r]? = some e) ∧
    (∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
      s.spendReqs[k]? = some e → e.phase = .finalized res? →
      (factOnInput maxCredit ctxBound j x s).2.spendReqs[k]? = some e) ∧
    (∀ k : ℕ, k < s.spendReqs.length →
      (factOnInput maxCredit ctxBound j x s).2.spendReqs[k]? = s.spendReqs[k]?) ∧
    ((∀ ct amt, x ≠ .issueReq ct amt) →
      (factOnInput maxCredit ctxBound j x s).2.issueReqs = s.issueReqs) := by
  have hSame : ∀ {s' : ACTState n}, s' = s →
      s'.secParam = s.secParam ∧ s'.notes = s.notes ∧
      (∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
        s.issueReqs[r]? = some e → e.phase = .finalized nid? → s'.issueReqs[r]? = some e) ∧
      (∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
        s.spendReqs[k]? = some e → e.phase = .finalized res? → s'.spendReqs[k]? = some e) ∧
      (∀ k : ℕ, k < s.spendReqs.length → s'.spendReqs[k]? = s.spendReqs[k]?) ∧
      ((∀ ct amt, x ≠ .issueReq ct amt) → s'.issueReqs = s.issueReqs) := by
    rintro _ rfl
    exact ⟨rfl, rfl, fun he _ => he, fun he _ => he, fun _ _ => rfl, fun _ => rfl⟩
  simp only [factOnInput, hj, ↓reduceIte]
  cases x with
  | issueReq _ _ =>
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl,
        fun he _ => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he],
        fun he _ => he, fun _ _ => rfl, fun hnz => False.elim (hnz _ _ rfl)⟩
    · exact hSame rfl
  | pollIssue reqId =>
    dsimp only
    cases s.issueReqs[reqId]? with
    | none => exact hSame rfl
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases pi with
      | pending _ _ | decided _ _ _ => exact hSame rfl
      | finalized _ =>
        dsimp only
        split_ifs <;> exact hSame rfl
  | spendReq _ _ _ =>
    dsimp only
    split_ifs
    · cases s.noteOf j _ _ with
      | none => exact hSame rfl
      | some _ =>
        dsimp only
        split_ifs
        · exact ⟨rfl, rfl, fun he _ => he,
            fun he _ => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he],
            fun _ hk => List.getElem?_append_left hk, fun _ => rfl⟩
        · exact hSame rfl
    · exact hSame rfl
  | pollSpend sid =>
    dsimp only
    cases s.spendReqs[sid]? with
    | none => exact hSame rfl
    | some es =>
      rcases es with ⟨ps, _⟩
      cases ps with
      | pending _ _ _ | decided _ _ _ _ => exact hSame rfl
      | finalized _ =>
        dsimp only
        split_ifs <;> exact hSame rfl
  | _ => exact hSame rfl

private theorem factOnBackdoor_step_inv {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) :
    (factOnBackdoor maxCredit q s).2.secParam = s.secParam ∧
    (∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
      s.issueReqs[r]? = some e → e.phase = .finalized nid? →
      (factOnBackdoor maxCredit q s).2.issueReqs[r]? = some e) ∧
    (∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
      s.spendReqs[k]? = some e → e.phase = .finalized res? →
      (factOnBackdoor maxCredit q s).2.spendReqs[k]? = some e) ∧
    (∀ sid₁ : ℕ, q ≠ .deliverSpend sid₁ →
      (factOnBackdoor maxCredit q s).2.spendReqs[sid₁]? = s.spendReqs[sid₁]?) := by
  have hSame : ∀ {s' : ACTState n} {q' : ACTBackQ}, s' = s →
      s'.secParam = s.secParam ∧
      (∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
        s.issueReqs[r]? = some e → e.phase = .finalized nid? → s'.issueReqs[r]? = some e) ∧
      (∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
        s.spendReqs[k]? = some e → e.phase = .finalized res? → s'.spendReqs[k]? = some e) ∧
      (∀ sid₁ : ℕ, q' ≠ .deliverSpend sid₁ → s'.spendReqs[sid₁]? = s.spendReqs[sid₁]?) := by
    rintro _ _ rfl
    exact ⟨rfl, fun he _ => he, fun he _ => he, fun _ _ => rfl⟩
  cases q with
  | poll => exact hSame rfl
  | deliverIssue reqId =>
    dsimp only [factOnBackdoor]
    cases hri : s.issueReqs[reqId]? with
    | none => exact hSame rfl
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases pi with
      | pending _ _ | finalized _ => exact hSame rfl
      | decided _ _ _ =>
        have hne : ∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
            s.issueReqs[r]? = some e → e.phase = .finalized nid? → reqId ≠ r := by
          rintro r e nid? he hph rfl
          cases (congrArg ACTIssueEntry.phase (Option.some.inj (hri.symm.trans he))).trans hph
        dsimp only [ACTState.settleIssue]
        split_ifs <;> exact ⟨rfl, fun he hph => by
          simpa [List.getElem?_set_ne (hne he hph)] using he, fun he _ => he, fun _ _ => rfl⟩
  | deliverSpend sid' =>
    dsimp only [factOnBackdoor]
    cases hrs : s.spendReqs[sid']? with
    | none => exact hSame rfl
    | some es =>
      rcases es with ⟨ps, _⟩
      cases ps with
      | pending _ _ _ | finalized _ => exact hSame rfl
      | decided rf _ _ _ =>
        have hne : ∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
            s.spendReqs[k]? = some e → e.phase = .finalized res? → sid' ≠ k := by
          rintro k e res? he hph rfl
          cases (congrArg ACTSpendEntry.phase (Option.some.inj (hrs.symm.trans he))).trans hph
        cases rf with
        | none => exact ⟨rfl, fun he _ => he, fun he hph => by
            simpa [ACTState.settleSpend, List.getElem?_set_ne (hne he hph)] using he,
            fun sid₁ hq => by
              simp [ACTState.settleSpend,
                List.getElem?_set_ne (fun h : sid' = sid₁ => hq (h ▸ rfl))]⟩
        | some _ =>
          dsimp only [ACTState.settleSpend]
          cases findACTNoteIdx _ _ _ _ with
          | none => exact ⟨rfl, fun he _ => he, fun he hph => by
              simpa [List.getElem?_set_ne (hne he hph)] using he, fun sid₁ hq => by
              simp [List.getElem?_set_ne (fun h : sid' = sid₁ => hq (h ▸ rfl))]⟩
          | some _ =>
            dsimp only
            split_ifs <;> exact ⟨rfl, fun he _ => he, fun he hph => by
              simpa [List.getElem?_set_ne (hne he hph)] using he, fun sid₁ hq => by
              simp [List.getElem?_set_ne (fun h : sid' = sid₁ => hq (h ▸ rfl))]⟩

private theorem factOnBackdoor_mem_notes_id_of {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) {id : ℕ}
    (hMem : id ∈ (factOnBackdoor maxCredit q s).2.notes.map ACTNote.id) :
    id ∈ s.notes.map ACTNote.id ∨
      (∃ reqId e ctx amt, q = .deliverIssue reqId ∧ id = 2 * reqId ∧
        s.issueReqs[reqId]? = some e ∧ e.phase = .decided true ctx amt) ∨
      (∃ sid' e rf noteId' ctx' debit' p, q = .deliverSpend sid' ∧ id = 2 * sid' + 1 ∧
        s.spendReqs[sid']? = some e ∧ e.phase = .decided rf noteId' ctx' debit' ∧
        findACTNoteIdx s.notes noteId' (actOwnerOf s.corrupt e.client) ctx' = some p) := by
  dsimp only [factOnBackdoor] at hMem
  cases q with
  | poll => exact Or.inl hMem
  | deliverIssue reqId =>
    cases hri : s.issueReqs[reqId]? with
    | none =>
      simp only [hri] at hMem
      exact Or.inl hMem
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases hpi : pi with
      | pending _ _ | finalized _ =>
        simp only [hri, hpi] at hMem
        exact Or.inl hMem
      | decided acc ctx amt =>
        simp only [hri, hpi, ACTState.settleIssue] at hMem
        split_ifs at hMem with hcond
        · rcases List.mem_cons.1 hMem with rfl | hOld
          · obtain ⟨rfl, _⟩ := Bool.and_eq_true_iff.1 hcond
            exact Or.inr (Or.inl ⟨reqId, _, ctx, amt, rfl, rfl, hri, hpi⟩)
          · exact Or.inl hOld
        · exact Or.inl hMem
  | deliverSpend sid' =>
    cases hrs : s.spendReqs[sid']? with
    | none =>
      simp only [hrs] at hMem
      exact Or.inl hMem
    | some es =>
      rcases es with ⟨phs, cli⟩
      cases hps : phs with
      | pending _ _ _ | finalized _ =>
        simp only [hrs, hps] at hMem
        exact Or.inl hMem
      | decided rf noteId' ctx' debit' =>
        simp only [hrs, hps, ACTState.settleSpend] at hMem
        cases rf with
        | none => exact Or.inl hMem
        | some r =>
          cases hfn : findACTNoteIdx s.notes noteId' (actOwnerOf s.corrupt cli) ctx' with
          | none =>
            simp only [hfn] at hMem
            exact Or.inl hMem
          | some p =>
            simp only [hfn] at hMem
            split_ifs at hMem
            · rcases List.mem_map.1 hMem with ⟨nt, hnt, rfl⟩
              rcases List.mem_or_eq_of_mem_set hnt with hOld | rfl
              · exact Or.inl (List.mem_map.2 ⟨nt, hOld, rfl⟩)
              · exact Or.inr (Or.inr ⟨sid', _, some r, noteId', ctx', debit', p, rfl, rfl,
                  hrs, hps, hfn⟩)
            · exact Or.inl hMem

private theorem noteOf_eq_some_mem_ids {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} {nt : ACTNote n}
    (h : s.noteOf c noteId ctx = some nt) : noteId ∈ s.notes.map ACTNote.id := by
  obtain ⟨p, hf, _⟩ := Option.map_eq_some_iff.1 h
  have hpred := List.find?_some hf
  have hmem := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hf)
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact List.mem_map.2 ⟨p.1, hmem, hpred.1.1⟩

private theorem not_mem_ids_noteOf_eq_none {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} (h : noteId ∉ s.notes.map ACTNote.id) :
    s.noteOf c noteId ctx = none := by
  dsimp only [ACTState.noteOf, findACTNoteIdx]
  cases hf : List.find? _ s.notes.zipIdx with
  | none => rfl
  | some p =>
    have hpred := List.find?_some hf
    have hmem := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hf)
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact False.elim (h (List.mem_map.2 ⟨p.1, hmem, hpred.1.1⟩))

/-! ### Passive invariant monitor for `fact` -/

/-- State of the passive invariant monitor `factMonitor` over `ACTState n`. -/
structure ACTMonitorState (n : ℕ) : Type where
  /-- Underlying `fact` state. -/
  act : ACTState n
  /-- Violation latch triggered if conservation, `(V4)` range bounds, handle uniqueness, or
  `deliverSpend` consumption fail on any step. -/
  violated : Bool := false

/-- Computable boolean invariant check corresponding to the conservation, `(V4)` range, and
handle-uniqueness fields of `ACTState.Inv`. -/
@[expose] def actStateSafe {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Bool :=
  decide (s.totalSpent + s.totalOutstanding = s.totalGranted) &&
    decide (s.totalSpent ≤ s.totalGranted) &&
    s.notes.all (fun note =>
      decide (note.credit < maxCredit s.secParam ∧ note.refund < maxCredit s.secParam)) &&
    decide (s.notes.map ACTNote.id).Nodup

/-- Computable post-step check ensuring `deliverSpend` consumes `noteId` when finalizing an
accepted spend. -/
@[expose] def deliverSpendConsumed {n : ℕ} (q : ACTBackQ) (s s' : ACTState n) : Bool :=
  match q with
  | .deliverSpend sid =>
    match s.spendReqs[sid]?, s'.spendReqs[sid]? with
    | some { phase := .decided (some _) noteId _ _, client := _ },
      some { phase := .finalized (some _), client := _ } =>
      decide (noteId ∉ s'.notes.map ACTNote.id)
    | _, _ => true
  | _ => true

/-- Party input step of `factMonitor`, running `factOnInput` identically while checking
`actStateSafe`. -/
@[expose] def factMonitorOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (st : ACTMonitorState n) :
    Option (ACTOutput n) × ACTMonitorState n :=
  let (out, act') := factOnInput maxCredit ctxBound i x st.act
  (out, { act := act', violated := st.violated || !actStateSafe maxCredit act' })

/-- Backdoor step of `factMonitor`, running `factOnBackdoor` identically while checking
`actStateSafe` and note consumption on `deliverSpend`. -/
@[expose] def factMonitorOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (st : ACTMonitorState n) : ACTBackR n × ACTMonitorState n :=
  let (resp, act') := factOnBackdoor maxCredit q st.act
  (resp, {
    act := act'
    violated := st.violated || !actStateSafe maxCredit act' ||
      !deliverSpendConsumed q st.act act' })

/-- Passive monitoring wrapper around `fact` recording any violation of conservation, `(V4)`
range bounds, handle uniqueness, or single-use `deliverSpend` consumption. -/
@[expose] def factMonitor (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTMonitorState n
  init := fun κ C => pure { act := ({ secParam := κ, corrupt := C } : ACTState n) }
  onInput := fun i x => StateT.mk fun st => pure (factMonitorOnInput maxCredit ctxBound i x st)
  onBackdoor := fun q => StateT.mk fun st => pure (factMonitorOnBackdoor maxCredit q st)

private theorem closeEval_corruptRouter_factMonitor_map {n : ℕ}
    (maxCredit ctxBound : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin (n + 1)))
    (q : RoutedNetQ (n + 1) ACTInput ACTBackQ) (st : ACTMonitorState n) :
    (closeEval (((corruptRouter C ((factMonitor n maxCredit ctxBound).toProtocol κ C)).handle
        (.inr q)).run st)).map (fun (r, st') => (r, st'.act)) =
      closeEval (((corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)).handle
        (.inr q)).run st.act) := by
  rcases q with ⟨j, x⟩ | bq
  · by_cases hj : j ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hj, corruptRouter_handle_inr_inl_of_mem _ _ hj]
      erw [StateT.run_map, StateT.run_map]
      dsimp only [factMonitor, fact, IdealFunctionality.toProtocol, factMonitorOnInput, StateT.run]
      erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, closeEval_map, closeEval_map,
        closeEval_pure, closeEval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hj,
        corruptRouter_handle_inr_inl_of_notMem _ _ hj]
      erw [StateT.run_pure, StateT.run_pure, closeEval_pure, closeEval_pure, PMF.pure_map]
  · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
    erw [StateT.run_map, StateT.run_map]
    dsimp only [factMonitor, fact, IdealFunctionality.toProtocol, factMonitorOnBackdoor, StateT.run]
    erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, closeEval_map, closeEval_map,
      closeEval_pure, closeEval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]

private theorem closeEval_execMachine_factMonitor_map {n : ℕ}
    (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (q : (Fin (n + 1) × ACTInput) ⊕ AdvQ)
    (st : (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).State) :
    (closeEval (((execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).handle q).run
        st)).map (fun (r, st') => (r, (st'.1, st'.2.act))) =
      closeEval (((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).handle q).run
        (st.1, st.2.act)) := by
  rcases q with ⟨i, x⟩ | aq
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem _ A κ C hi, execMachine_handle_inl_of_mem _ A κ C hi,
        StateT.run_pure, StateT.run_pure, closeEval_pure, closeEval_pure, PMF.pure_map]
    · erw [execMachine_handle_inl_of_notMem _ A κ C hi,
        execMachine_handle_inl_of_notMem _ A κ C hi]
      dsimp only [factMonitor, fact, IdealFunctionality.toProtocol, factMonitorOnInput, StateT.run]
      erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure, map_pure,
        closeEval_pure, closeEval_pure, PMF.pure_map]
  · erw [execMachine_handle_inr, execMachine_handle_inr, closeEval_map, closeEval_map,
      PMF.map_comp, closeEval_runFrom_liftNet, closeEval_runFrom_liftNet]
    have hstep := ProbOracleComp.runWith_map_state
      (fun q' t => closeEval (((corruptRouter C
        ((factMonitor n maxCredit ctxBound).toProtocol κ C)).handle (.inr q')).run t))
      (fun q' t => closeEval (((corruptRouter C
        ((fact n maxCredit ctxBound).toProtocol κ C)).handle (.inr q')).run t))
      ACTMonitorState.act (closeEval_corruptRouter_factMonitor_map maxCredit ctxBound κ C)
      (((A κ C).handle aq).run st.1) st.2
    rw [← hstep, PMF.map_comp]
    rfl

/-- Exact execution equivalence between the passive monitor `factMonitor` and `fact` for all
adversaries `A`, corruption sets `C`, environments `Z`, security parameters `κ`, and inputs `z`. -/
theorem eval_exec_factMonitor_eq_fact {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (factMonitor n maxCredit ctxBound).toProtocol A C Z κ z).eval =
      (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval := by
  dsimp only [exec]
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  have hinit1 : (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).init.eval =
      ((A κ C).init.eval).map fun sA =>
        ((sA, { act := ({ secParam := κ, corrupt := C } : ACTState n) }) :
          (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).State) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      factMonitor, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    rfl
  have hinit2 : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).init.eval =
      ((A κ C).init.eval).map fun sA =>
        ((sA, ({ secParam := κ, corrupt := C } : ACTState n)) :
          (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      fact, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    rfl
  erw [hinit1, hinit2, PMF.bind_map, PMF.bind_map]
  congr 1
  funext sA
  erw [Function.comp_apply, Function.comp_apply, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  have hrun := ProbOracleComp.runWith_map_state
    (fun q t => closeEval
      (((execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).handle q).run t))
    (fun q t => closeEval
      (((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).handle q).run t))
    (fun st => (st.1, st.2.act))
    (closeEval_execMachine_factMonitor_map maxCredit ctxBound A κ C)
    (Z κ z) (sA, { act := ({ secParam := κ, corrupt := C } : ACTState n) })
  erw [← hrun, PMF.map_comp]
  rfl

/-- Zero distinguishing advantage between `factMonitor` and `fact` over arbitrary `{Resource}`
and `Within` in `Game.IndistinguishableWithin`. -/
theorem factMonitor_indistinguishableWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (factMonitor n maxCredit ctxBound).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [eval_exec_factMonitor_eq_fact maxCredit ctxBound A C Z κ z, Game.advantage_self]

/-- Lifting `ACTState.Inv` and `secParam = κ` through arbitrary `execMachine` executions against
`fact`. -/
theorem execMachine_fact_inv {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    {st₀ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hs : st₀.2.Inv maxCredit ∧ st₀.2.secParam = κ)
    {a : α} {stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    stFin.2.Inv maxCredit ∧ stFin.2.secParam = κ := by
  refine execMachine_pureIdeal_preserves (fact n maxCredit ctxBound)
    (factOnInput maxCredit ctxBound) (factOnBackdoor maxCredit)
    (fun _ _ _ => rfl) (fun _ _ => rfl) A κ C (fun s => s.Inv maxCredit ∧ s.secParam = κ)
    (fun j y s ⟨hInv, hsec⟩ =>
      ⟨hInv.onInput j y, by
        by_cases hj : j = 0
        · subst hj
          exact (factOnInput_step_inv_zero maxCredit ctxBound y s).1.trans hsec
        · exact (factOnInput_step_inv_pos maxCredit ctxBound hj y s).1.trans hsec⟩)
    (fun q s ⟨hInv, hsec⟩ =>
      ⟨hInv.onBackdoor q, (factOnBackdoor_step_inv maxCredit q s).1.trans hsec⟩)
    prog hs hx

private theorem actStateSafe_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) : actStateSafe maxCredit s = true := by
  simp only [actStateSafe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h.conserves, h.spent_le_granted⟩, fun note hn => h.bounded note hn⟩, h.nodupIds⟩

private theorem deliverSpendConsumed_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (q : ACTBackQ) :
    deliverSpendConsumed q s (factOnBackdoor maxCredit q s).2 = true := by
  cases q with
  | poll | deliverIssue _ => rfl
  | deliverSpend sid =>
    dsimp only [deliverSpendConsumed, factOnBackdoor]
    cases hreq : s.spendReqs[sid]? with
    | none => simp
    | some e =>
      rcases e with ⟨ph, client⟩
      cases ph with
      | pending _ _ _ | finalized _ => simp
      | decided refund? noteId ctx debit =>
        cases refund? with
        | none => simp
        | some r =>
          dsimp only [ACTState.settleSpend]
          rcases Option.eq_none_or_eq_some
              (findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx) with
            hfn | ⟨⟨old, idx⟩, hfn⟩
          · have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hreq).1
            simp [hfn, List.getElem?_set_self hlt]
          · by_cases hcan : old.canSpend (maxCredit s.secParam) debit = true <;>
              by_cases hr : r < maxCredit s.secParam
            · have hcons := h.deliverSpend_consumes_note hreq hfn hcan hr
              have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hreq).1
              simp only [factOnBackdoor, hreq, ACTState.settleSpend, hfn, hcan, hr, decide_true,
                Bool.and_self, ↓reduceIte, List.getElem?_set_self hlt, decide_eq_true_eq] at hcons ⊢
              exact hcons.1
            · have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hreq).1
              simp [hfn, hr, List.getElem?_set_self hlt]
            · have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hreq).1
              simp [hfn, hcan, List.getElem?_set_self hlt]
            · have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hreq).1
              simp [hfn, hcan, hr, List.getElem?_set_self hlt]

/-- Concrete monitoring game running an arbitrary environment program against `factMonitor` and
returning whether any invariant violation occurred. -/
@[expose] noncomputable def factMonitorGame {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) : Game :=
  (closeEval (ProbOracleComp.sample
    (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).init >>= fun st₀ =>
    (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).runFrom
      (prog κ z) st₀)).map fun (_, _, st) => st.violated

private theorem factMonitor_preserves_safe {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    {st₀ : (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).State}
    (hs : st₀.2.act.Inv maxCredit ∧ st₀.2.violated = false)
    {x : α × (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).State}
    (hx : x ∈ (closeEval
      ((execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).runFrom
        prog st₀)).support) :
    x.2.2.act.Inv maxCredit ∧ x.2.2.violated = false := by
  refine execMachine_pureIdeal_preserves (factMonitor n maxCredit ctxBound)
    (factMonitorOnInput maxCredit ctxBound) (factMonitorOnBackdoor maxCredit)
    (fun _ _ _ => rfl) (fun _ _ => rfl) A κ C
    (fun st => st.act.Inv maxCredit ∧ st.violated = false)
    (fun j y st ⟨hInv, hv⟩ => ?_) (fun q st ⟨hInv, hv⟩ => ?_) prog hs hx
  · have hInv' : (factOnInput maxCredit ctxBound j y st.act).2.Inv maxCredit := hInv.onInput j y
    exact ⟨hInv', by simp [factMonitorOnInput, hv, actStateSafe_of_inv hInv']⟩
  · have hInv' : (factOnBackdoor maxCredit q st.act).2.Inv maxCredit := hInv.onBackdoor q
    exact ⟨hInv', by
      simp [factMonitorOnBackdoor, hv, actStateSafe_of_inv hInv',
        deliverSpendConsumed_of_inv hInv q]⟩

/-- Passive monitoring over `fact` never observes a violation, evaluating identically to
`PMF.pure false` for every adversary `A`, corruption set `C`, and program `prog`. -/
theorem factMonitorGame_eq_pure_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) :
    factMonitorGame maxCredit ctxBound A C z prog κ = PMF.pure false := by
  dsimp only [factMonitorGame]
  refine Probability.PMF.map_eq_pure_iff.mpr fun p hp => ?_
  rw [closeEval_bind, PMF.mem_support_bind_iff] at hp
  rcases hp with ⟨st₀, hst₀, hprog⟩
  rw [closeEval_sample] at hst₀
  have hP := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, factMonitor] at hP
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
  have hs₀ : st₀.2.act.Inv maxCredit ∧ st₀.2.violated = false := by
    rw [hP]
    exact ⟨ACTState.inv_init maxCredit κ C, rfl⟩
  exact (factMonitor_preserves_safe maxCredit ctxBound A κ C (prog κ z) hs₀ hprog).2

/-- Zero invariant-violation probability for `factMonitor` over arbitrary `{Resource}`, `Within`,
`A`, `C`, and `z`. -/
theorem factMonitor_safety_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) → Prop) :
    Game.SuccWithin (factMonitorGame maxCredit ctxBound A C z) Within (fun _ _ => 0) := by
  intro κ _ prog _
  rw [factMonitorGame_eq_pure_false]
  simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, le_refl]

/-! ### Concrete double-spend prevention and `factNoConsume` separation -/

/-- Adaptive two-stage UC double-spend adversary attempting to settle two accepted spends for the
same `noteId` via honest client `c`. -/
structure ACTDoubleSpendAdv (n : ℕ) (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with the protocol and output `(noteId, ctx₁, debit₁, ctx₂, debit₂)`. -/
  prep : ℕ → List Bool →
    ProbOracleComp (actExecSpec n AdvQ AdvR) (ℕ × List Bool × ℕ × List Bool × ℕ)
  /-- Phase 2: settle or manipulate the first spend request `sid₁`. -/
  settle₁ : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit
  /-- Phase 3: settle or manipulate the second spend request `sid₂`. -/
  settle₂ : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit

/-- UC double-spend experiment around client `c`: `c` issues two spend requests for the same
`noteId`, lets `adv` drive settlement of each, and succeeds iff both finalize with `some _`. -/
@[expose] def actDoubleSpendProgram {n : ℕ} {AdvQ AdvR : Type} (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (adv : ACTDoubleSpendAdv n AdvQ AdvR) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  let (noteId, ctx₁, debit₁, ctx₂, debit₂) ← adv.prep κ z
  let out₁ ← queryParty c (.spendReq noteId ctx₁ debit₁)
  match out₁ with
  | some (.spendId sid₁) =>
    adv.settle₁ κ z sid₁
    let res₁ ← queryParty c (.pollSpend sid₁)
    match res₁ with
    | some (.spendResult (some _)) =>
      let out₂ ← queryParty c (.spendReq noteId ctx₂ debit₂)
      match out₂ with
      | some (.spendId sid₂) =>
        adv.settle₂ κ z sid₂
        let res₂ ← queryParty c (.pollSpend sid₂)
        match res₂ with
        | some (.spendResult (some _)) => return true
        | _ => return false
      | _ => return false
    | _ => return false
  | _ => return false

/-- Evaluated UC double-spend game for an arbitrary ACT protocol `π`. -/
@[expose] noncomputable def actDoubleSpendGame {n : ℕ} {AdvQ AdvR : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actDoubleSpendProgram c κ z adv)).eval

private def DoubleSpendTrack {n : ℕ} (maxCredit : ℕ → ℕ) (noteId sid₁ : ℕ)
    (c : Fin (n + 1)) (ctx₁ : List Bool) (debit₁ : ℕ) (s : ACTState n) : Prop :=
  s.Inv maxCredit ∧
    (∀ r, noteId = 2 * r →
      ∃ e nid?, s.issueReqs[r]? = some e ∧ e.phase = .finalized nid?) ∧
    (∀ k, noteId = 2 * k + 1 →
      ∃ e res?, s.spendReqs[k]? = some e ∧ e.phase = .finalized res?) ∧
    ((s.spendReqs[sid₁]? =
        some { phase := .pending noteId ctx₁ debit₁, client := c } ∨
      (∃ refund?, s.spendReqs[sid₁]? =
        some { phase := .decided refund? noteId ctx₁ debit₁, client := c }) ∨
      s.spendReqs[sid₁]? = some { phase := .finalized none, client := c }) ∨
     (∃ res, s.spendReqs[sid₁]? =
        some { phase := .finalized (some res), client := c } ∧
        noteId ∉ s.notes.map ACTNote.id))

private theorem doubleSpendTrack_onInput {n : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} {ctx₁ : List Bool} {debit₁ : ℕ}
    (j : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c ctx₁ debit₁ s) :
    DoubleSpendTrack maxCredit noteId sid₁ c ctx₁ debit₁
      (factOnInput maxCredit ctxBound j x s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgFin, hSid⟩
  by_cases hj : j = 0
  · subst hj
    have hS := factOnInput_step_inv_zero maxCredit ctxBound x s
    refine ⟨hInv.onInput 0 x, fun r hr => (hIssFin r hr).elim fun e ⟨n?, he, hph⟩ =>
        ⟨e, n?, hS.2.2.1 he hph, hph⟩,
      fun k hk => (hChgFin k hk).elim fun e ⟨r?, he, hph⟩ => ⟨e, r?, hS.2.2.2.1 he hph, hph⟩, ?_⟩
    rw [hS.2.1]
    rcases hSid with (hP | ⟨rf, hD⟩ | hF) | ⟨res, hF, hNot⟩
    · exact (hS.2.2.2.2.1 sid₁ noteId ctx₁ debit₁ c hP).elim (fun h => Or.inl (Or.inl h))
        fun ⟨rf?, h⟩ => Or.inl (Or.inr (Or.inl ⟨rf?, h⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨rf, hS.2.2.2.2.2.1 sid₁
        (fun _ _ _ _ h => by cases Option.some.inj (hD.symm.trans h)) ▸ hD⟩))
    · exact Or.inl (Or.inr (Or.inr (hS.2.2.2.2.2.1 sid₁
        (fun _ _ _ _ h => by cases Option.some.inj (hF.symm.trans h)) ▸ hF)))
    · exact Or.inr ⟨res, hS.2.2.2.2.2.1 sid₁
        (fun _ _ _ _ h => by cases Option.some.inj (hF.symm.trans h)) ▸ hF, hNot⟩
  · have hS := factOnInput_step_inv_pos maxCredit ctxBound hj x s
    have hlt : sid₁ < s.spendReqs.length := by
      rcases hSid with (h | ⟨_, h⟩ | h) | ⟨_, h, _⟩ <;> exact (List.getElem?_eq_some_iff.1 h).1
    exact ⟨hInv.onInput j x, fun r hr => (hIssFin r hr).elim fun e ⟨n?, he, hph⟩ =>
        ⟨e, n?, hS.2.2.1 he hph, hph⟩,
      fun k hk => (hChgFin k hk).elim fun e ⟨r?, he, hph⟩ => ⟨e, r?, hS.2.2.2.1 he hph, hph⟩,
      hS.2.1 ▸ hS.2.2.2.2.1 sid₁ hlt ▸ hSid⟩

private theorem doubleSpendTrack_onBackdoor {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} {ctx₁ : List Bool} {debit₁ : ℕ}
    (q : ACTBackQ) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c ctx₁ debit₁ s) :
    DoubleSpendTrack maxCredit noteId sid₁ c ctx₁ debit₁ (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgFin, hSid⟩
  have hS := factOnBackdoor_step_inv maxCredit q s
  refine ⟨hInv.onBackdoor q, fun r hr => (hIssFin r hr).elim fun e ⟨n?, he, hph⟩ =>
      ⟨e, n?, hS.2.1 he hph, hph⟩,
    fun k hk => (hChgFin k hk).elim fun e ⟨r?, he, hph⟩ => ⟨e, r?, hS.2.2.1 he hph, hph⟩, ?_⟩
  rcases hSid with hL | ⟨res, hF, hNot⟩
  · by_cases hq : q = .deliverSpend sid₁
    · subst q
      rcases hL with hP | ⟨rf, hD⟩ | hF
      · exact Or.inl (Or.inl (by simp [factOnBackdoor, hP]))
      · have hlt : sid₁ < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hD).1
        cases rf with
        | none => exact Or.inl (Or.inr (Or.inr (by
            simp [factOnBackdoor, hD, ACTState.settleSpend, List.getElem?_set_self hlt])))
        | some r =>
          simp only [factOnBackdoor, hD, ACTState.settleSpend]
          cases hfind : findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt c) ctx₁ with
          | none => exact Or.inl (Or.inr (Or.inr (by simp [List.getElem?_set_self hlt])))
          | some p =>
            rcases p with ⟨old, _⟩
            by_cases hcan : old.canSpend (maxCredit s.secParam) debit₁ = true <;>
              by_cases hr : r < maxCredit s.secParam
            · have hcons := hInv.deliverSpend_consumes_note hD hfind hcan hr
              exact Or.inr ⟨{ noteId := 2 * sid₁ + 1, refund := r }, by simp [hcan, hr, hlt],
                by simpa [factOnBackdoor, hD, ACTState.settleSpend, hfind, hcan, hr] using hcons.1⟩
            all_goals exact Or.inl (Or.inr (Or.inr (by simp [hcan, hr, hlt])))
      · exact Or.inl (Or.inr (Or.inr (by simp [factOnBackdoor, hF])))
    · exact Or.inl (hS.2.2.2 sid₁ hq ▸ hL)
  · refine Or.inr ⟨res, hS.2.2.1 hF rfl, fun hMem => ?_⟩
    rcases factOnBackdoor_mem_notes_id_of maxCredit q s hMem with
      hOld | ⟨reqId, _, _, _, _, rfl, hri, hph⟩ | ⟨sid', _, _, _, _, _, _, _, rfl, hrs, hph, _⟩
    · exact hNot hOld
    · exact (hIssFin reqId rfl).elim fun e ⟨_, he, hfin⟩ => by
        cases hph.symm.trans ((congrArg ACTIssueEntry.phase
          (Option.some.inj (hri.symm.trans he))).trans hfin)
    · exact (hChgFin sid' rfl).elim fun e ⟨_, he, hfin⟩ => by
        cases hph.symm.trans ((congrArg ACTSpendEntry.phase
          (Option.some.inj (hrs.symm.trans he))).trans hfin)

private theorem spendReq_false_of_cont {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (c : Fin (n + 1))
    (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
    (k : Option (ACTOutput n) → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool)
    (st₁ stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State)
    {b : Bool}
    (hb : (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (queryParty c (.spendReq noteId ctx debit) >>= k) st₁)).support)
    (hkNone : ∀ st', (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k none) st')).support → b = false)
    (hkSome : c ∉ C → c ≠ 0 → ctx.length ≤ ctxBound st₁.2.secParam →
      ∀ nt, st₁.2.noteOf c noteId ctx = some nt →
      nt.canSpend (maxCredit st₁.2.secParam) debit = true →
      (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k (some (.spendId st₁.2.spendReqs.length)))
        (st₁.1, { st₁.2 with spendReqs := st₁.2.spendReqs ++
          [{ phase := .pending noteId ctx debit, client := c }] }))).support →
      b = false) : b = false := by
  erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨⟨out, st₂⟩, hsp, hafter⟩
  by_cases hc : c ∈ C
  · rw [runFrom_queryParty_mem_ideal _ A κ C hc, closeEval_pure, PMF.mem_support_pure_iff] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsp
    exact hkNone _ hafter
  · erw [runFrom_queryParty_pure_ideal (fact n maxCredit ctxBound) (factOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) A κ C hc (.spendReq noteId ctx debit) st₁,
      closeEval_pure, PMF.mem_support_pure_iff] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsp
    dsimp only [factOnInput] at hafter
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte] at hafter
      exact hkNone _ hafter
    · simp only [hc0, ↓reduceIte] at hafter
      split_ifs at hafter with hctx
      · cases hnote : st₁.2.noteOf c noteId ctx with
        | none =>
          simp only [hnote] at hafter
          exact hkNone _ hafter
        | some nt =>
          simp only [hnote] at hafter
          split_ifs at hafter with hcan
          · exact hkSome hc hc0 (of_decide_eq_true hctx) nt hnote hcan hafter
          · exact hkNone _ hafter
      · exact hkNone _ hafter

/-- Every supported outcome of `actDoubleSpendProgram` against `fact` is `false`. -/
theorem fact_doubleSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  rcases execMachine_fact_link_support maxCredit ctxBound A C κ (actDoubleSpendProgram c κ z adv)
    hb with ⟨st₀, hs₀, _, stFin, hprog⟩
  erw [actDoubleSpendProgram, Machine.runFrom_bind, closeEval_bind,
    PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨⟨noteId, ctx₁, debit₁, ctx₂, debit₂⟩, st₁⟩, hprep, hafter₁⟩
  have hInv₁ := execMachine_fact_inv maxCredit ctxBound A κ C (adv.prep κ z) hs₀ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c noteId ctx₁ debit₁ _ st₁ stFin hafter₁
    (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun hc hc0 hctx nt hnote hcan hcont₁ => ?_
  erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hcont₁
  rcases hcont₁ with ⟨⟨_, st₃⟩, hset₁, hpoll₁⟩
  have hTrack₃ : DoubleSpendTrack maxCredit noteId st₁.2.spendReqs.length c ctx₁ debit₁ st₃.2 := by
    refine execMachine_pureIdeal_preserves (fact n maxCredit ctxBound)
      (factOnInput maxCredit ctxBound) (factOnBackdoor maxCredit) (fun _ _ _ => rfl)
      (fun _ _ => rfl) A κ C (DoubleSpendTrack maxCredit noteId st₁.2.spendReqs.length c ctx₁
        debit₁) (doubleSpendTrack_onInput · · ·) (doubleSpendTrack_onBackdoor · ·)
      (adv.settle₁ κ z st₁.2.spendReqs.length) ?_ hset₁
    exact ⟨by simpa [factOnInput, hc0, hctx, hnote, hcan] using
        hInv₁.1.onInput (ctxBound := ctxBound) c (.spendReq noteId ctx₁ debit₁),
      fun r hr => hInv₁.1.issuedFinalized r (hr ▸ noteOf_eq_some_mem_ids hnote),
      fun k hk => (hInv₁.1.changeFinalized k (hk ▸ noteOf_eq_some_mem_ids hnote)).elim fun e
        ⟨r?, he, hph⟩ => ⟨e, r?, by rw [List.getElem?_append_left
          (List.getElem?_eq_some_iff.1 he).1, he], hph⟩, Or.inl (Or.inl (by simp))⟩
  erw [Machine.runFrom_bind, runFrom_queryParty_pure_ideal (fact n maxCredit ctxBound)
    (factOnInput maxCredit ctxBound) (fun _ _ _ => rfl) A κ C hc
    (.pollSpend st₁.2.spendReqs.length) st₃, pure_bind] at hpoll₁
  simp only [factOnInput, hc0, ↓reduceIte] at hpoll₁
  rcases hTrack₃ with ⟨_, _, _, (hL | ⟨_, hL⟩ | hL) | ⟨res, hFinSome, hDead⟩⟩
  · exact false_of_runFrom_pure_mem_support _ A κ C _ (by simpa only [hL] using hpoll₁)
  · exact false_of_runFrom_pure_mem_support _ A κ C _ (by simpa only [hL] using hpoll₁)
  · exact false_of_runFrom_pure_mem_support _ A κ C _
      (by simpa only [hL, beq_self_eq_true, ↓reduceIte] using hpoll₁)
  · simp only [hFinSome, beq_self_eq_true, ↓reduceIte] at hpoll₁
    exact spendReq_false_of_cont maxCredit ctxBound A κ C c noteId ctx₂ debit₂ _ st₃ stFin hpoll₁
      (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h) fun _ _ _ _ hnote₂ _ _ => by
        cases (not_mem_ids_noteOf_eq_none hDead).symm.trans hnote₂

/-- Unconditional zero double-spend error for `fact` in `Game.SuccWithin` over arbitrary
adversaries `A`, corruption sets `C`, clients `c`, auxiliary words `z`, and `{Resource}` /
`Within`. -/
theorem fact_doubleSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → ACTDoubleSpendAdv n AdvQ AdvR → Prop) :
    Game.SuccWithin (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z)
      Within (fun _ _ => 0) :=
  succWithin_false_of_support (fun adv κ _ hb =>
    fact_doubleSpend_support_false maxCredit ctxBound A C c z adv κ hb)

/-- Broken `settleSpend` variant omitting note consumption when settling an accepted spend. -/
@[expose] def factNoConsumeSettleSpend {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n)
    (sid : ℕ) (client : Fin (n + 1)) (refund? : Option ℕ) (noteId : ℕ) (ctx : List Bool)
    (debit : ℕ) : ACTState n :=
  match refund? with
  | none => ACTState.settleSpend maxCredit s sid client none noteId ctx debit
  | some r =>
    match findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx with
    | some (old, _) =>
      if (old.canSpend (maxCredit s.secParam) debit && decide (r < maxCredit s.secParam)) = true
      then
        let nid := 2 * sid + 1
        { s with
          totalGranted := s.totalGranted + r
          totalSpent := s.totalSpent + debit
          spendReqs := s.spendReqs.set sid
            { phase := .finalized (some { noteId := nid, refund := r }), client := client } }
      else ACTState.settleSpend maxCredit s sid client (some r) noteId ctx debit
    | none => ACTState.settleSpend maxCredit s sid client (some r) noteId ctx debit

/-- Backdoor handler for `factNoConsume`, matching `factOnBackdoor` except via
`factNoConsumeSettleSpend`. -/
@[expose] def factNoConsumeOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ) (q : ACTBackQ)
    (s : ACTState n) : ACTBackR n × ACTState n :=
  match q with
  | .deliverSpend sid =>
    match s.spendReqs[sid]? with
    | some { phase := .decided refund? noteId ctx debit, client } =>
      (.ack, factNoConsumeSettleSpend maxCredit s sid client refund? noteId ctx debit)
    | _ => (.ack, s)
  | _ => factOnBackdoor maxCredit q s

/-- Broken ACT functionality identical to `fact` except that `deliverSpend` leaves spent notes in
`notes` rather than consuming them. -/
@[expose] def factNoConsume (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTState n
  init := fun κ C => pure { secParam := κ, corrupt := C }
  onInput := fun i x => StateT.mk fun s => pure (factOnInput maxCredit ctxBound i x s)
  onBackdoor := fun q => StateT.mk fun s => pure (factNoConsumeOnBackdoor maxCredit q s)

/-- Explicit query-bounded UC double-spend witness against `factNoConsume` around honest client
`c` and honest issuer `0`. -/
@[expose] def actDoubleSpendAttack (n : ℕ) (c : Fin (n + 1)) :
    ACTDoubleSpendAdv n (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)) where
  prep := fun _ _ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) c (.issueReq [] 1)
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.issueDecide 0 true)
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverIssue 0))
    return (0, [], 1, [], 1)
  settle₁ := fun _ _ sid₁ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid₁ (some 0))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverSpend sid₁))
    return ()
  settle₂ := fun _ _ sid₂ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid₂ (some 0))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverSpend sid₂))
    return ()

/-- Exact query-budget certificates for `actDoubleSpendAttack` and `actDoubleSpendProgram`. -/
theorem actDoubleSpendAttack_isQueryBounded (n : ℕ) (c : Fin (n + 1)) (κ : ℕ) (z : List Bool)
    (sid₁ sid₂ : ℕ) :
    ((actDoubleSpendAttack n c).prep κ z).IsQueryBounded 3 ∧
      ((actDoubleSpendAttack n c).settle₁ κ z sid₁).IsQueryBounded 2 ∧
      ((actDoubleSpendAttack n c).settle₂ κ z sid₂).IsQueryBounded 2 ∧
      (actDoubleSpendProgram c κ z (actDoubleSpendAttack n c)).IsQueryBounded 11 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.bind (n := 3) (m := 8)
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      fun _ => OracleComp.IsCostBounded.bind (n := 1) (m := 7)
        (ProbOracleComp.IsQueryBounded.query _) fun out₁ => ?_
    cases out₁ with
    | none => exact OracleComp.IsCostBounded.pure _ 7
    | some o₁ =>
      cases o₁ with
      | spendId s₁ =>
        refine OracleComp.IsCostBounded.bind (n := 2) (m := 5)
          ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0) fun _ =>
          OracleComp.IsCostBounded.bind (n := 1) (m := 4)
            (ProbOracleComp.IsQueryBounded.query _) fun r₁ => ?_
        cases r₁ with
        | none => exact OracleComp.IsCostBounded.pure _ 4
        | some o' =>
          cases o' with
          | spendResult sr =>
            cases sr with
            | none => exact OracleComp.IsCostBounded.pure _ 4
            | some _ =>
              refine OracleComp.IsCostBounded.bind (n := 1) (m := 3)
                (ProbOracleComp.IsQueryBounded.query _) fun out₂ => ?_
              cases out₂ with
              | none => exact OracleComp.IsCostBounded.pure _ 3
              | some o₂ =>
                cases o₂ with
                | spendId s₂ =>
                  exact OracleComp.IsCostBounded.bind (n := 2) (m := 1)
                    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
                        OracleComp.IsCostBounded.pure _ 0) fun _ =>
                    OracleComp.IsCostBounded.bind (n := 1) (m := 0)
                      (ProbOracleComp.IsQueryBounded.query _) fun r₂ => by
                        cases r₂ with
                        | none => exact OracleComp.IsCostBounded.pure _ 0
                        | some o =>
                          cases o with
                          | spendResult sr => cases sr <;> exact OracleComp.IsCostBounded.pure _ 0
                          | _ => exact OracleComp.IsCostBounded.pure _ 0
                | _ => exact OracleComp.IsCostBounded.pure _ 3
          | _ => exact OracleComp.IsCostBounded.pure _ 4
      | _ => exact OracleComp.IsCostBounded.pure _ 7

/-- Sharp quantitative separation: `actDoubleSpendAttack` succeeds with exact probability `1`
against `factNoConsume` whenever `c ≠ 0`, `0 ∉ C`, `c ∉ C`, and `1 < maxCredit κ`. -/
theorem succProbability_actDoubleSpendAttack_factNoConsume_eq_one (n : ℕ)
    (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (κ : ℕ) (hc0 : c ≠ 0) (h0 : (0 : Fin (n + 1)) ∉ C) (hc : c ∉ C)
    (hmax : 1 < maxCredit κ) :
    Game.succProbability
      (actDoubleSpendGame (factNoConsume n maxCredit ctxBound).toProtocol
        (actForwardAdv n) C c z (actDoubleSpendAttack n c) κ) = 1 := by
  have hzeroLt : 0 < maxCredit κ := Nat.zero_lt_of_lt hmax
  let F := factNoConsume n maxCredit ctxBound
  let s0 : ACTState n := { secParam := κ, corrupt := C }
  let note0 : ACTNote n := { id := 0, owner := some c, credit := 1, refund := 0, ctx := [] }
  have hcan : ACTNote.canSpend (maxCredit κ) 1 note0 = true := by
    simp [note0, ACTNote.canSpend, ACTNote.balance, hmax, hzeroLt]
  let s1 := (factOnInput maxCredit ctxBound c (.issueReq [] 1) s0).2
  let s2 := (factOnInput maxCredit ctxBound 0 (.issueDecide 0 true) s1).2
  let s3 := (factNoConsumeOnBackdoor maxCredit (.deliverIssue 0) s2).2
  let s4 := (factOnInput maxCredit ctxBound c (.spendReq 0 [] 1) s3).2
  let s5 := (factOnInput maxCredit ctxBound 0 (.spendRefund 0 (some 0)) s4).2
  let s6 := (factNoConsumeOnBackdoor maxCredit (.deliverSpend 0) s5).2
  let s7 := (factOnInput maxCredit ctxBound c (.spendReq 0 [] 1) s6).2
  let s8 := (factOnInput maxCredit ctxBound 0 (.spendRefund 1 (some 0)) s7).2
  let s9 := (factNoConsumeOnBackdoor maxCredit (.deliverSpend 1) s8).2
  have hs3 : s3.notes = [note0] ∧ s3.corrupt = C ∧ s3.secParam = κ ∧ s3.spendReqs = [] := by
    simp [s3, s2, s1, s0, note0, factNoConsumeOnBackdoor, factOnBackdoor, factOnInput,
      hc0, hmax, ACTState.settleIssue, actOwnerOf, hc]
  have hs6 : s6.notes = [note0] ∧ s6.corrupt = C ∧ s6.secParam = κ ∧ s6.spendReqs =
      [{ phase := .finalized (some { noteId := 1, refund := 0 }), client := c }] := by
    simp [s6, s5, s4, factNoConsumeOnBackdoor, factNoConsumeSettleSpend, factOnInput,
      findACTNoteIdx, ACTState.noteOf, hs3, note0, hc0, hcan, hzeroLt, actOwnerOf, hc]
  have hs9 : s9.spendReqs[1]? =
      some { phase := .finalized (some { noteId := 3, refund := 0 }), client := c } := by
    simp [s9, s8, s7, factNoConsumeOnBackdoor, factNoConsumeSettleSpend, factOnInput,
      findACTNoteIdx, ACTState.noteOf, hs6, note0, hc0, hcan, hzeroLt, actOwnerOf, hc]
  have hev : actDoubleSpendGame F.toProtocol
      (actForwardAdv n) C c z (actDoubleSpendAttack n c) κ = PMF.pure true := by
    dsimp only [actDoubleSpendGame]
    have hinit : (ProbOracleComp.sample (execMachine F.toProtocol (actForwardAdv n) κ C).init :
        ProbOracleComp OracleSpec.empty _) = pure ((), s0) := by
      simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        F, factNoConsume, IdealFunctionality.toProtocol, actForwardAdv, s0]
    erw [Machine.run, Machine.link, hinit, pure_bind]
    simp only [actDoubleSpendProgram, actDoubleSpendAttack, bind_assoc, pure_bind]
    erw [runFrom_bind_queryParty_ideal F (factOnInput maxCredit ctxBound) (fun _ _ _ => rfl)
      (actForwardAdv n) κ C hc _ ((), s0),
      runFrom_bind_queryParty_ideal F (factOnInput maxCredit ctxBound) (fun _ _ _ => rfl)
      (actForwardAdv n) κ C h0 _ ((), s1),
      runFrom_bind_forwardAdv_inr F (factNoConsumeOnBackdoor maxCredit) (fun _ _ => rfl) κ C _ s2]
    erw [runFrom_spendRound F (factOnInput maxCredit ctxBound) (factNoConsumeOnBackdoor maxCredit)
      (fun _ _ _ => rfl) (fun _ _ => rfl) κ C hc h0 0 [] 1 (some 0) 0
      (some { noteId := 1, refund := 0 }) s3 s4 s5 s6 (by simp [factOnInput, hc0, ACTState.noteOf,
        findACTNoteIdx, hs3, note0, actOwnerOf, hc, hcan]) rfl rfl rfl
      (by simp [factOnInput, hc0, hs6])
      (by
        simp only [factOnInput, hc0, ↓reduceIte, hs6.2.2.2, List.getElem?_cons_zero,
          beq_self_eq_true]
        rfl),
      runFrom_spendRound F (factOnInput maxCredit ctxBound) (factNoConsumeOnBackdoor maxCredit)
      (fun _ _ _ => rfl) (fun _ _ => rfl) κ C hc h0 0 [] 1 (some 0) 1
      (some { noteId := 3, refund := 0 }) s6 s7 s8 s9 (by simp [factOnInput, hc0, ACTState.noteOf,
        findACTNoteIdx, hs6, note0, actOwnerOf, hc, hcan]) rfl rfl rfl
      (by simp [factOnInput, hc0, hs9])
      (by simp only [factOnInput, hc0, ↓reduceIte, hs9, beq_self_eq_true]
          rfl)]
    erw [Machine.runFrom_pure, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  rw [hev]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-! ### Issuer-authorized credit origin and `factNoIssuerAuth` separation -/

/-- Query predicate asserting a UC program never queries honest issuer `0` with
`.issueDecide _ true`. -/
@[expose] def ACTProgNoIssueAccept {n : ℕ} {AdvQ AdvR α : Type}
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q =>
    match q with
    | .inl (i, .issueDecide _ true) => i ≠ 0
    | _ => True) prog

/-- UC adversary attempting to obtain an accepted spend against honest issuer `0 ∉ C` without any
`.issueDecide _ true` call on party `0`. -/
structure ACTUnauthSpendAdv (n : ℕ) (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with the protocol and propose `(noteId, ctx, debit)`. -/
  prep : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) (ℕ × List Bool × ℕ)
  /-- Phase 2: drive settlement of spend request `sid`. -/
  settle : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit

/-- UC issuer-authorization spend game around honest client `c`. -/
@[expose] def actUnauthSpendProgram {n : ℕ} {AdvQ AdvR : Type} (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (adv : ACTUnauthSpendAdv n AdvQ AdvR) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  let (noteId, ctx, debit) ← adv.prep κ z
  let out ← queryParty c (.spendReq noteId ctx debit)
  match out with
  | some (.spendId sid) =>
    adv.settle κ z sid
    let res ← queryParty c (.pollSpend sid)
    match res with
    | some (.spendResult (some _)) => return true
    | _ => return false
  | _ => return false

/-- Evaluated UC issuer-authorization game for an arbitrary ACT protocol `π`. -/
@[expose] noncomputable def actUnauthSpendGame {n : ℕ} {AdvQ AdvR : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTUnauthSpendAdv n AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actUnauthSpendProgram c κ z adv)).eval

private def NoAcceptedIssue {n : ℕ} (s : ACTState n) : Prop :=
  s.notes = [] ∧
    ∀ e ∈ s.issueReqs, ∃ ctx amt,
      (e : ACTIssueEntry n).phase = .pending ctx amt ∨
      e.phase = .decided false ctx amt ∨
      e.phase = .finalized none

private theorem noAcceptedIssue_onInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hNo : ∀ reqId, i = 0 → x ≠ .issueDecide reqId true) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnInput maxCredit ctxBound i x s).2 := by
  rcases hs with ⟨hNotes, hReqs⟩
  by_cases hi : i = 0
  · subst hi
    have hStep := factOnInput_step_inv_zero maxCredit ctxBound x s
    refine ⟨hStep.2.1.trans hNotes, fun e he => ?_⟩
    cases x with
    | issueDecide reqId accept =>
      simp only [factOnInput, ↓reduceIte] at he
      cases hri : s.issueReqs[reqId]? with
      | none =>
        simp only [hri] at he
        exact hReqs e he
      | some ei =>
        rcases ei with ⟨pi, _⟩
        cases pi with
        | pending ctx amt =>
          have hacc : accept = false := Bool.eq_false_iff.mpr fun ha => hNo reqId rfl (by rw [ha])
          subst hacc
          simp only [hri] at he
          rcases List.mem_or_eq_of_mem_set he with hOld | hNew
          · exact hReqs e hOld
          · exact ⟨ctx, amt, Or.inr (Or.inl (congrArg ACTIssueEntry.phase hNew))⟩
        | decided _ _ _ | finalized _ =>
          simp only [hri] at he
          exact hReqs e he
    | _ =>
      rw [hStep.2.2.2.2.2.2 fun _ _ h => by cases h] at he
      exact hReqs e he
  · have hStep := factOnInput_step_inv_pos maxCredit ctxBound hi x s
    refine ⟨hStep.2.1.trans hNotes, fun e he => ?_⟩
    cases x with
    | issueReq ctx amt =>
      simp only [factOnInput, hi, ↓reduceIte] at he
      split_ifs at he
      · rcases List.mem_append.1 he with hOld | hNew
        · exact hReqs e hOld
        · simp only [List.mem_singleton] at hNew
          exact ⟨ctx, amt, Or.inl (congrArg ACTIssueEntry.phase hNew)⟩
      · exact hReqs e he
    | _ =>
      rw [hStep.2.2.2.2.2 fun _ _ h => by cases h] at he
      exact hReqs e he

private theorem noAcceptedIssue_onBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hNotes, hReqs⟩
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun nt hnt => ?_, ?_⟩
  · have hMem : nt.id ∈ (factOnBackdoor maxCredit q s).2.notes.map ACTNote.id :=
      List.mem_map.2 ⟨nt, hnt, rfl⟩
    rcases factOnBackdoor_mem_notes_id_of maxCredit q s hMem with
      hOld | ⟨reqId, e, _, _, rfl, _, hri, hph⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _, _, hfn⟩
    · simp [hNotes] at hOld
    · rcases hReqs e (List.mem_of_getElem? hri) with ⟨_, _, hP | hDF | hFN⟩
      · cases hP.symm.trans hph
      · cases hDF.symm.trans hph
      · cases hFN.symm.trans hph
    · simp [findACTNoteIdx, hNotes] at hfn
  · cases q with
    | deliverIssue reqId =>
      dsimp only [factOnBackdoor]
      cases hri : s.issueReqs[reqId]? with
      | none => exact hReqs
      | some ei =>
        rcases ei with ⟨pi, ci⟩
        cases hpi : pi with
        | pending _ _ | finalized _ => exact hReqs
        | decided accept ctx amt =>
          rcases hReqs ⟨pi, ci⟩ (List.mem_of_getElem? hri) with ⟨_, _, hP | hDF | hFN⟩
          · cases hP.symm.trans hpi
          · dsimp only at hDF
            rw [hDF] at hpi
            cases hpi
            intro e he
            simp only [ACTState.settleIssue, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at he
            rcases List.mem_or_eq_of_mem_set he with hOld | hNew
            · exact hReqs e hOld
            · exact ⟨ctx, amt, Or.inr (Or.inr (congrArg ACTIssueEntry.phase hNew))⟩
          · cases hFN.symm.trans hpi
    | poll => exact hReqs
    | deliverSpend sid =>
      dsimp only [factOnBackdoor]
      cases s.spendReqs[sid]? with
      | none => exact hReqs
      | some es =>
        rcases es with ⟨ps, _⟩
        cases ps with
        | pending _ _ _ | finalized _ => exact hReqs
        | decided rf _ _ _ =>
          cases rf with
          | none => exact hReqs
          | some _ =>
            simp only [ACTState.settleSpend, findACTNoteIdx, hNotes, List.zipIdx_nil,
              List.find?_nil]
            exact hReqs

/-- Every supported outcome of `actUnauthSpendProgram` against `fact` is `false` whenever
issuer `0 ∉ C` and `adv.prep κ z` satisfies `ACTProgNoIssueAccept`. -/
theorem fact_unauthSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTUnauthSpendAdv n AdvQ AdvR) (κ : ℕ)
    (h0 : (0 : Fin (n + 1)) ∉ C) (hNo : ACTProgNoIssueAccept (adv.prep κ z)) {b : Bool}
    (hb : b ∈ (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  let F := fact n maxCredit ctxBound
  rcases execMachine_fact_link_support maxCredit ctxBound A C κ (actUnauthSpendProgram c κ z adv)
    hb with ⟨st₀, _, hP, stFin, hprog⟩
  dsimp only [actUnauthSpendProgram] at hprog
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨⟨noteId, ctx, debit⟩, st₁⟩, hprep, hafter⟩
  dsimp only at hafter
  let InvQ : (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop := fun
    | .inl (i, .issueDecide _ true) => i ≠ 0
    | _ => True
  have hNo₁ : NoAcceptedIssue st₁.2 :=
    execMachine_pureIdeal_preserves_of F (factOnInput maxCredit ctxBound) (factOnBackdoor maxCredit)
      (fun _ _ _ => rfl) (fun _ _ => rfl) A κ C InvQ NoAcceptedIssue
      (fun i inp s hi => noAcceptedIssue_onInput maxCredit ctxBound i inp s fun _ hi0 hEq => by
        dsimp only [InvQ] at hi
        subst hi0
        subst hEq
        exact hi rfl)
      (fun j x s hj => noAcceptedIssue_onInput maxCredit ctxBound j x s
        (fun _ hj0 => False.elim (h0 (hj0 ▸ hj))))
      (fun q s => noAcceptedIssue_onBackdoor maxCredit q s)
      (adv.prep κ z) hNo ⟨by rw [hP], by simp [hP]⟩ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c noteId ctx debit _ st₁ stFin hafter
    (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h) fun _ _ _ _ hnote _ _ => ?_
  have hnone : st₁.2.noteOf c noteId ctx = none := not_mem_ids_noteOf_eq_none (by simp [hNo₁.1])
  cases hnone.symm.trans hnote

/-- Zero unauthorized-spend error for `fact` in `Game.SuccWithin` over arbitrary `{Resource}`
and `Within` guaranteeing `ACTProgNoIssueAccept (adv.prep κ z)` when `0 ∉ C`. -/
theorem fact_unauthSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → ACTUnauthSpendAdv n AdvQ AdvR → Prop)
    (h0 : (0 : Fin (n + 1)) ∉ C)
    (hWithin : ∀ κ r adv, Within κ r adv → ACTProgNoIssueAccept (adv.prep κ z)) :
    Game.SuccWithin (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol A C c z)
      Within (fun _ _ => 0) := by
  intro κ r adv hw
  have hzero : (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol
      A C c z adv κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (fact_unauthSpend_support_false maxCredit ctxBound A C c z adv κ h0
        (hWithin κ r adv hw) hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

/-- Broken `onInput` handler omitting the `i = 0` issuer authorization guard on `issueDecide`. -/
@[expose] def factNoIssuerAuthOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n) : Option (ACTOutput n) × ACTState n :=
  match x with
  | .issueDecide reqId accept =>
    match s.issueReqs[reqId]? with
    | some { phase := .pending ctx amt, client } =>
      (none, { s with
        issueReqs := s.issueReqs.set reqId { phase := .decided accept ctx amt, client := client } })
    | _ => (none, s)
  | _ => factOnInput maxCredit ctxBound i x s

/-- Broken ACT functionality identical to `fact` except that any party can call `issueDecide`. -/
@[expose] def factNoIssuerAuth (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTState n
  init := fun κ C => pure { secParam := κ, corrupt := C }
  onInput := fun i x => StateT.mk fun s => pure (factNoIssuerAuthOnInput maxCredit ctxBound i x s)
  onBackdoor := fun q => StateT.mk fun s => pure (factOnBackdoor maxCredit q s)

/-- Explicit query-bounded UC attack against `factNoIssuerAuth` using corrupted party `j ≠ 0` to
approve issuance without calling honest issuer `0` with `.issueDecide _ true`. -/
@[expose] def actUnauthSpendAttack (n : ℕ) (c j : Fin (n + 1)) :
    ACTUnauthSpendAdv n (RoutedNetQ (n + 1) ACTInput ACTBackQ)
      (RoutedNetR (ACTOutput n) (ACTBackR n)) where
  prep := fun _ _ => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) c (.issueReq [] 1)
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n)
      (.inl (j, .issueDecide 0 true))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverIssue 0))
    return (0, [], 1)
  settle := fun _ _ sid => do
    let _ ← queryParty (n := n + 1) (Out := ACTOutput n) 0 (.spendRefund sid (some 0))
    let _ ← queryAdv (n := n + 1) (In := ACTInput) (Out := ACTOutput n) (.inr (.deliverSpend sid))
    return ()

/-- `actUnauthSpendAttack` satisfies `ACTProgNoIssueAccept` unconditionally (making zero
`.issueDecide _ true` queries on party `0`). -/
theorem actUnauthSpendAttack_noIssueAccept (n : ℕ) (c j : Fin (n + 1))
    (κ : ℕ) (z : List Bool) (sid : ℕ) :
    ACTProgNoIssueAccept ((actUnauthSpendAttack n c j).prep κ z) ∧
      ACTProgNoIssueAccept ((actUnauthSpendAttack n c j).settle κ z sid) := by
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
      fun _ => OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
        fun _ => OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
          fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
      fun _ => OracleComp.IsCostBounded.bind (n := 0) (m := 0) (queriesSatisfy_probQuery trivial)
        fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact query-budget certificates for `actUnauthSpendAttack` and `actUnauthSpendProgram`. -/
theorem actUnauthSpendAttack_isQueryBounded (n : ℕ) (c j : Fin (n + 1)) (κ : ℕ) (z : List Bool)
    (sid : ℕ) :
    ((actUnauthSpendAttack n c j).prep κ z).IsQueryBounded 3 ∧
      ((actUnauthSpendAttack n c j).settle κ z sid).IsQueryBounded 2 ∧
      (actUnauthSpendProgram c κ z (actUnauthSpendAttack n c j)).IsQueryBounded 7 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine OracleComp.IsCostBounded.bind (n := 3) (m := 4)
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      fun _ => OracleComp.IsCostBounded.bind (n := 1) (m := 3)
        (ProbOracleComp.IsQueryBounded.query _) fun out => ?_
    cases out with
    | none => exact OracleComp.IsCostBounded.pure _ 3
    | some o =>
      cases o with
      | spendId s =>
        exact OracleComp.IsCostBounded.bind (n := 2) (m := 1)
          ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
          fun _ => OracleComp.IsCostBounded.bind (n := 1) (m := 0)
            (ProbOracleComp.IsQueryBounded.query _) fun r => by
              cases r with
              | none => exact OracleComp.IsCostBounded.pure _ 0
              | some o =>
                cases o with
                | spendResult sr => cases sr <;> exact OracleComp.IsCostBounded.pure _ 0
                | _ => exact OracleComp.IsCostBounded.pure _ 0
      | _ => exact OracleComp.IsCostBounded.pure _ 3

/-- Sharp quantitative separation: `actUnauthSpendAttack` succeeds with exact probability `1`
against `factNoIssuerAuth` whenever `c ≠ 0`, `0 ∉ C`, `c ∉ C`, `j ∈ C`, and `1 < maxCredit κ`. -/
theorem succProbability_actUnauthSpendAttack_factNoIssuerAuth_eq_one (n : ℕ)
    (maxCredit ctxBound : ℕ → ℕ) (C : Finset (Fin (n + 1))) (c j : Fin (n + 1)) (z : List Bool)
    (κ : ℕ) (hc0 : c ≠ 0) (h0 : (0 : Fin (n + 1)) ∉ C) (hc : c ∉ C) (hj : j ∈ C)
    (hmax : 1 < maxCredit κ) :
    Game.succProbability
      (actUnauthSpendGame (factNoIssuerAuth n maxCredit ctxBound).toProtocol
        (actForwardAdv n) C c z (actUnauthSpendAttack n c j) κ) = 1 := by
  have hzeroLt : 0 < maxCredit κ := Nat.zero_lt_of_lt hmax
  let F := factNoIssuerAuth n maxCredit ctxBound
  let s0 : ACTState n := { secParam := κ, corrupt := C }
  let note0 : ACTNote n := { id := 0, owner := some c, credit := 1, refund := 0, ctx := [] }
  have hcan : ACTNote.canSpend (maxCredit κ) 1 note0 = true := by
    simp [note0, ACTNote.canSpend, ACTNote.balance, hmax, hzeroLt]
  let s1 := (factNoIssuerAuthOnInput maxCredit ctxBound c (.issueReq [] 1) s0).2
  let s2 := (factNoIssuerAuthOnInput maxCredit ctxBound j (.issueDecide 0 true) s1).2
  let s3 := (factOnBackdoor maxCredit (.deliverIssue 0) s2).2
  let s4 := (factNoIssuerAuthOnInput maxCredit ctxBound c (.spendReq 0 [] 1) s3).2
  let s5 := (factNoIssuerAuthOnInput maxCredit ctxBound 0 (.spendRefund 0 (some 0)) s4).2
  let s6 := (factOnBackdoor maxCredit (.deliverSpend 0) s5).2
  have hs3 : s3.notes = [note0] ∧ s3.corrupt = C ∧ s3.secParam = κ ∧ s3.spendReqs = [] := by
    simp [s3, s2, s1, s0, note0, factNoIssuerAuthOnInput, factOnBackdoor, factOnInput,
      hc0, hmax, ACTState.settleIssue, actOwnerOf, hc]
  have hnote3 : s3.noteOf c 0 [] = some note0 := by
    simp [ACTState.noteOf, hs3.1, hs3.2.1, findACTNoteIdx, note0, actOwnerOf, hc]
  have hs6 : s6.spendReqs[0]? =
      some { phase := .finalized (some { noteId := 1, refund := 0 }), client := c } := by
    simp [s6, s5, s4, factNoIssuerAuthOnInput, factOnBackdoor, factOnInput, hc0,
      findACTNoteIdx, hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2, hnote3, ACTState.settleSpend, note0,
      hcan, hzeroLt, actOwnerOf, hc]
  have hev : actUnauthSpendGame F.toProtocol
      (actForwardAdv n) C c z (actUnauthSpendAttack n c j) κ = PMF.pure true := by
    dsimp only [actUnauthSpendGame]
    have hinit : (ProbOracleComp.sample (execMachine F.toProtocol (actForwardAdv n) κ C).init :
        ProbOracleComp OracleSpec.empty _) = pure ((), s0) := by
      simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        F, factNoIssuerAuth, IdealFunctionality.toProtocol, actForwardAdv, s0]
    erw [Machine.run, Machine.link, hinit, pure_bind]
    simp only [actUnauthSpendProgram, actUnauthSpendAttack, bind_assoc, pure_bind]
    erw [runFrom_bind_queryParty_ideal F (factNoIssuerAuthOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) (actForwardAdv n) κ C hc _ ((), s0)]
    erw [Machine.runFrom_bind, runFrom_forwardAdv_inl_mem F
      (factNoIssuerAuthOnInput maxCredit ctxBound) (fun _ _ _ => rfl) κ C hj
      (.issueDecide 0 true) s1, pure_bind]
    erw [runFrom_bind_forwardAdv_inr F (factOnBackdoor maxCredit) (fun _ _ => rfl)
      κ C (.deliverIssue 0) s2]
    erw [runFrom_spendRound F (factNoIssuerAuthOnInput maxCredit ctxBound)
      (factOnBackdoor maxCredit) (fun _ _ _ => rfl) (fun _ _ => rfl) κ C hc h0 0 [] 1 (some 0) 0
      (some { noteId := 1, refund := 0 }) s3 s4 s5 s6
      (by simp [factNoIssuerAuthOnInput, factOnInput, hc0, hnote3, hs3.2.2.1, hs3.2.2.2, hcan])
      rfl rfl rfl
      (by simp [factNoIssuerAuthOnInput, factOnInput, hc0, hs6])
      (by
        simp only [factNoIssuerAuthOnInput, factOnInput, hc0, ↓reduceIte, hs6, beq_self_eq_true]
        rfl)]
    dsimp only
    erw [Machine.runFrom_pure, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
  rw [hev]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.Protocols.UC
