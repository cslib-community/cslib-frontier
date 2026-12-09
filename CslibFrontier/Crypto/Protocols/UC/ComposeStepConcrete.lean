/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo

/-!
# Concrete call budgets, closeness transfers, and sharpness for UC compose steps

Concrete query/call budgets, `{Resource : Type*}`-general `Game.IndistinguishableWithin` and
step-level `CloseTo` transfers, and minimal-query sharpness separations built on top of
`CslibFrontier.Crypto.Protocols.UC.ComposeStep`, without modifying `ComposeStep.lean`,
`Composition.lean`, or `ConcreteCalls.lean`.

## Model and scope

All bounds operate in `cslib-frontier`'s statistical, unbounded-local-computation, call-bounded,
static-corruption, pull-only UC port model (#6043, #11047): `OracleComp.IsQueryBounded` /
`Machine.IsBounded` / `ucWithinCalls` count both external oracle queries and private coin draws,
whereas `ProbOracleComp.IsQueryBounded` counts external oracle queries only.

## Main definitions

* `Cslib.Crypto.Protocols.UC.zeroNetProto`,
  `Cslib.Crypto.Protocols.UC.thresholdNetProto`: concrete `1`-party protocols separated at exact
  network-call threshold `k`.
* `Cslib.Crypto.Protocols.UC.batchQueryDist`: explicit `qs.length`-query distinguisher built from
  `queryNetAll qs.tail` followed by one `queryNet`.
* `Cslib.Crypto.Protocols.UC.zeroIdealFunc`,
  `Cslib.Crypto.Protocols.UC.partyZeroBitFunc`: `2`-party ideal functionalities differing solely
  on party `0`'s input output, isolating honest vs. corrupted routing in `corruptRouter` and
  `idealNetOracle`.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_queryNetAll`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_liftNet`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_liftNet`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_routedStep_inl_of_notMem`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_routedStep`,
  `Cslib.Crypto.Protocols.UC.isBounded_toProtocol`: pointwise query/call budgets for
  `queryNetAll`, `liftNet`, `IdealFunctionality.routedStep`, and
  `IdealFunctionality.toProtocol`.
* `Cslib.Crypto.Protocols.UC.corruptRouter_party_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_party_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_net_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_net_indistinguishableWithin`: port-asymmetric routing
  transfers isolating honest party ports vs. corrupted adversary-routed ports.
* `Cslib.Crypto.Protocols.UC.closeTo_closeEval_corruptHybrid_sub`,
  `Cslib.Crypto.Protocols.UC.corruptHybrid_sub_exact_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.corruptHybrid_sub_indistinguishableWithin`: subroutine-closeness
  transfers through `corruptRouter C ((hybridWrap M).comp P)` with tight factor `max tM 1`.
* `Cslib.Crypto.Protocols.UC.closeTo_idealNetOracle`,
  `Cslib.Crypto.Protocols.UC.closeTo_closeEval_execMachine_ideal`,
  `Cslib.Crypto.Protocols.UC.execMachine_ideal_indistinguishableWithin`: ideal-functionality
  `idealNetOracle` and `execMachine F.toProtocol S` concrete transfers.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_run_liftNet_queryNetAll`: exact `qs.length` batching
  closeness transfer.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_zero_thresholdNet`,
  `Cslib.Crypto.Protocols.UC.advantage_batchQueryDist_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_idealNetOracle_corrupt_eq_one`,
  `Cslib.Crypto.Protocols.UC.advantage_party0_notMem_eq_one`: exact minimal-query and
  honest/corrupt routing separations (`0`-error below threshold vs. `Game.advantage = 1`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption routing and
  hybrid-model subroutine composition. All concrete query bounds, closeness transfers, and
  sharpness witnesses here are original library infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section Budgets

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR Q R α : Type}

/-- External-query budget of `queryNetAll qs`: exactly `qs.length` external queries (zero
private samples). -/
theorem isExtQueryBounded_queryNetAll (qs : List Q) :
    ProbOracleComp.IsQueryBounded (queryNetAll (R := R) qs) qs.length :=
  (isQueryBounded_queryNetAll (R := R) qs).of_le fun q => by cases q <;> simp

/-- Lifting a `netSpec` program along `liftNet` preserves its total `OracleComp.IsQueryBounded`
call budget with zero overhead. -/
theorem isQueryBounded_liftNet {prog : ProbOracleComp (netSpec Q R) α} {m : ℕ}
    (h : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded (liftNet (n := n) (In := In) (Out := Out) prog) m :=
  h.interpret fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr _ => OracleComp.IsCostBounded.query _

/-- Lifting a `netSpec` program along `liftNet` preserves its external-only
`ProbOracleComp.IsQueryBounded` query budget with zero overhead. -/
theorem isExtQueryBounded_liftNet {prog : ProbOracleComp (netSpec Q R) α} {m : ℕ}
    (h : ProbOracleComp.IsQueryBounded prog m) :
    ProbOracleComp.IsQueryBounded (liftNet (n := n) (In := In) (Out := Out) prog) m :=
  h.interpret fun
    | .inl _ => OracleComp.IsCostBounded.query _
    | .inr _ => OracleComp.IsCostBounded.query _

/-- On an adversary-routed honest party input (`i ∉ C`), `IdealFunctionality.routedStep` makes
zero coin draws. -/
theorem isQueryBounded_routedStep_inl_of_notMem {BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n))
    {i : Fin n} (hi : i ∉ C) (x : In) (s : G.State) :
    ((G.routedStep C (.inl (i, x))).run s).IsQueryBounded 0 := by
  simp only [IdealFunctionality.routedStep, routeNet_inl, hi, ↓reduceIte]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Total coin-draw budget for `IdealFunctionality.routedStep G C`: `t` whenever `G.onInput` and
`G.onBackdoor` make at most `t` draws per activation. -/
theorem isQueryBounded_routedStep {BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n)) {t : ℕ}
    (hIn : ∀ i x s, ((G.onInput i x).run s).IsQueryBounded t)
    (hBack : ∀ b s, ((G.onBackdoor b).run s).IsQueryBounded t)
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    ((G.routedStep C q).run s).IsQueryBounded t := by
  rcases q with ⟨i, x⟩ | b
  · by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routeNet_inl, hi, ↓reduceIte, StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hIn i x s)
    · exact (isQueryBounded_routedStep_inl_of_notMem G C hi x s).mono (Nat.zero_le t)
  · simp only [IdealFunctionality.routedStep, routeNet_inr, StateT.run_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hBack b s)

/-- Total call budget for `G.toProtocol κ C` when `G.init` and handlers are `t`-bounded. -/
theorem isBounded_toProtocol {BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n)) {t : ℕ}
    (hInit : (G.init κ C).IsQueryBounded t)
    (hIn : ∀ i x s, ((G.onInput i x).run s).IsQueryBounded t)
    (hBack : ∀ b s, ((G.onBackdoor b).run s).IsQueryBounded t) :
    (G.toProtocol κ C).IsBounded t := by
  refine ⟨hInit, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | b
  · change OracleComp.IsQueryBounded (ProbOracleComp.sample ((G.onInput i x).run s)) t
    rw [ProbOracleComp.sample_eq_liftLeft, OracleComp.liftLeft, OracleComp.substitute_eq_interpret]
    exact (hIn i x s).interpret fun q =>
      OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inl q)
  · change OracleComp.IsQueryBounded (ProbOracleComp.sample ((G.onBackdoor b).run s)) t
    rw [ProbOracleComp.sample_eq_liftLeft, OracleComp.liftLeft, OracleComp.substitute_eq_interpret]
    exact (hBack b s).interpret fun q =>
      OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inl q)

end Budgets

section Closeness

private theorem eq_of_closeTo_zero {α : Type*} {μ ν : PMF α} (h : CloseTo μ ν 0) : μ = ν :=
  PMF.ext fun a => le_antisymm
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using h {a})
    (by simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using h.symm {a})

private theorem queriesSatisfy_liftNet {n : ℕ} {In Out NetQ NetR α : Type}
    (prog : ProbOracleComp (netSpec NetQ NetR) α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) fun _ => True))
      (liftNet (n := n) (In := In) (Out := Out) prog) := by
  classical
  refine (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) prog).interpret ?_
  rintro (k | q) <;> exact (OracleComp.IsCostBounded.query _).mono (by simp)

private theorem closeEval_runWith_exact {Query : Type} {spec : Query → Type}
    {State₁ State₂ α : Type}
    (oracle₁ : (q : Query) → State₁ → PMF (spec q × State₁))
    (oracle₂ : (q : Query) → State₂ → PMF (spec q × State₂))
    (rep : State₁ → State₂)
    (hstep : ∀ q s₁, (oracle₁ q s₁).map (Prod.map _root_.id rep) = oracle₂ q (rep s₁))
    (prog : ProbOracleComp spec α) (s₁ : State₁) :
    (ProbOracleComp.runWith oracle₁ prog s₁).map (Prod.map _root_.id rep) =
      ProbOracleComp.runWith oracle₂ prog (rep s₁) := by
  induction prog using ProbOracleComp.induction generalizing s₁ with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | sample_bind m cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun i => ih i s₁)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query, PMF.map_bind, ← hstep q s₁,
      PMF.bind_map]
    exact congrArg _ (funext fun x => ih x.1 x.2)

private theorem closeTo_runWith_of_isQueryBounded {Query : Type} {spec : Query → Type}
    {State₁ State₂ α : Type}
    (oracle₁ : (q : Query) → State₁ → PMF (spec q × State₁))
    (oracle₂ : (q : Query) → State₂ → PMF (spec q × State₂))
    (rep : State₁ → State₂) {ε : ℝ≥0∞}
    (hstep : ∀ q s₁, CloseTo ((oracle₁ q s₁).map (Prod.map _root_.id rep))
      (oracle₂ q (rep s₁)) ε)
    (prog : ProbOracleComp spec α) {N : ℕ} (hN : ProbOracleComp.IsQueryBounded prog N)
    (s₁ : State₁) :
    CloseTo ((ProbOracleComp.runWith oracle₁ prog s₁).map (Prod.map _root_.id rep))
      (ProbOracleComp.runWith oracle₂ prog (rep s₁)) (N * ε) := by
  have h := OracleComp.closeTo_run_interpret_simulation (Sum.elim (fun _ => 0) fun _ => 1)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle₁)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle₂)
    (fun t => PMF.pure (rep t)) ε (fun q t => ?_) prog hN s₁
  · rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
    rw [PMF.pure_bind] at h
    simp only [PMF.pure_map] at h
    rw [← PMF.bind_pure_comp (Prod.map _root_.id rep)]
    have hfun : (fun x : α × State₁ => PMF.pure (Prod.map _root_.id rep x)) =
        fun x => PMF.pure (x.1, rep x.2) := by
      funext x; cases x; rfl
    simpa only [Function.comp_def, hfun] using h
  · rcases q with k | q
    · change CloseTo
        (((ProbComp.unifOracle k).map (·, t)).bind fun x => (PMF.pure (rep x.2)).map (x.1, ·))
        ((PMF.pure (rep t)).bind fun t' => (ProbComp.unifOracle k).map (·, t')) _
      rw [PMF.pure_bind]
      simp only [PMF.bind_map, PMF.pure_map, Function.comp_def]
      exact (CloseTo.refl _).mono zero_le
    · change CloseTo
        ((oracle₁ q t).bind fun x => (PMF.pure (rep x.2)).map (x.1, ·))
        ((PMF.pure (rep t)).bind fun t' => oracle₂ q t') (((1 : ℕ) : ℝ≥0∞) * ε)
      rw [PMF.pure_bind, Nat.cast_one, one_mul]
      simp only [PMF.pure_map]
      exact hstep q t

private theorem closeTo_eval_runFrom_satisfies_exact {ιE : Type} {E : ιE → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (rep : M₁.State → M₂.State) (P : ιE → Prop)
    (hstep : ∀ q, P q → ∀ s,
      (Machine.closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep) =
        Machine.closeEval ((M₂.handle q).run (rep s)))
    (prog : ProbOracleComp E α)
    (hP : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) P) prog) (s : M₁.State) :
    (Machine.closeEval (M₁.runFrom prog s)).map (Prod.map _root_.id rep) =
      Machine.closeEval (M₂.runFrom prog (rep s)) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hP ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hP
    rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      Machine.closeEval_bind, PMF.map_bind]
    rcases q with k | q
    · erw [Machine.runFrom_query_inl M₁, Machine.runFrom_query_inl M₂,
        Machine.closeEval_map, Machine.closeEval_map,
        Machine.closeEval_sample, ProbComp.eval_unifFin,
        PMF.bind_map, PMF.bind_map]
      exact congrArg _ (funext fun a => ih a (hq.2 a) s)
    · erw [Machine.runFrom_query, Machine.runFrom_query]
      have hfst : (Machine.closeEval ((M₁.handle q).run s)).bind
          (fun x => (Machine.closeEval (M₁.runFrom (cont x.1) x.2)).map
            (Prod.map _root_.id rep)) =
          (Machine.closeEval ((M₁.handle q).run s)).bind
            (fun x => Machine.closeEval (M₂.runFrom (cont x.1) (rep x.2))) :=
        congrArg _ (funext fun x => ih x.1 (hq.2 x.1) x.2)
      refine hfst.trans ?_
      rw [← hstep q hq.1 s, PMF.bind_map]
      rfl

private theorem closeTo_closeEval_runFrom_satisfies {ιE : Type} {E : ιE → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (rep : M₁.State → M₂.State) (P : ιE → Prop) {ε : ℝ≥0∞}
    (hstep : ∀ q, P q → ∀ s,
      CloseTo ((Machine.closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((M₂.handle q).run (rep s))) ε)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : ProbOracleComp.IsQueryBounded prog N)
    (hP : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) P) prog) (s : M₁.State) :
    CloseTo ((Machine.closeEval (M₁.runFrom prog s)).map (Prod.map _root_.id rep))
      (Machine.closeEval (M₂.runFrom prog (rep s))) (N * ε) := by
  induction hN generalizing s with
  | pure a n =>
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hP
    rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      Machine.closeEval_bind, PMF.map_bind]
    rcases q with k | q
    · erw [Machine.runFrom_query_inl M₁, Machine.runFrom_query_inl M₂,
        Machine.closeEval_map, Machine.closeEval_map,
        Machine.closeEval_sample, ProbComp.eval_unifFin,
        PMF.bind_map, PMF.bind_map]
      dsimp only [Function.comp_def, Sum.elim_inl, Nat.add_zero]
      exact CloseTo.bind_right _ fun a _ => ih a (hq.2 a) s
    · erw [Machine.runFrom_query, Machine.runFrom_query]
      have h₁ : CloseTo
          ((Machine.closeEval ((M₁.handle q).run s)).bind fun y =>
            (Machine.closeEval (M₁.runFrom (cont y.1) y.2)).map (Prod.map _root_.id rep))
          ((Machine.closeEval ((M₁.handle q).run s)).bind fun y =>
            Machine.closeEval (M₂.runFrom (cont y.1) (rep y.2)))
          ((n : ℝ≥0∞) * ε) :=
        CloseTo.bind_right _ fun y _ => ih y.1 (hq.2 y.1) y.2
      have h₂ := (hstep q hq.1 s).bind_left fun y => Machine.closeEval (M₂.runFrom (cont y.1) y.2)
      rw [PMF.bind_map] at h₂
      refine (h₁.trans h₂).mono (le_of_eq ?_)
      dsimp only [Sum.elim_inr]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem eval_run_eq_satisfies {ιE : Type} {E : ιE → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (rep : M₁.State → M₂.State) (P : ιE → Prop)
    (hinit : M₁.init.eval.map rep = M₂.init.eval)
    (hstep : ∀ q, P q → ∀ s,
      (Machine.closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep) =
        Machine.closeEval ((M₂.handle q).run (rep s)))
    (prog : ProbOracleComp E α)
    (hP : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) P) prog) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  erw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, ← hinit,
    PMF.bind_map]
  refine congrArg _ (funext fun s => ?_)
  erw [Function.comp_apply]
  have hrun := congrArg (PMF.map Prod.fst)
    (closeTo_eval_runFrom_satisfies_exact M₁ M₂ rep P hstep prog hP s)
  rw [PMF.map_comp] at hrun
  simpa [Function.comp_def] using hrun

private theorem closeTo_eval_run_satisfies {ιE : Type} {E : ιE → Type} {α : Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (rep : M₁.State → M₂.State) (P : ιE → Prop) {δ ε : ℝ≥0∞}
    (hinit : CloseTo (M₁.init.eval.map rep) M₂.init.eval δ)
    (hstep : ∀ q, P q → ∀ s,
      CloseTo ((Machine.closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((M₂.handle q).run (rep s))) ε)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : ProbOracleComp.IsQueryBounded prog N)
    (hP : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) P) prog) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval (δ + N * ε) := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, add_comm]
  exact (CloseTo.bind_right M₁.init.eval fun s _ => by
    simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
      (closeTo_closeEval_runFrom_satisfies M₁ M₂ rep P hstep hN hP s).map Prod.fst).trans <| by
    simpa only [PMF.bind_map, Function.comp_def] using
      hinit.bind_left fun s => (Machine.closeEval (M₂.runFrom prog s)).map Prod.fst

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR BackQ BackR AdvQ AdvR : Type}

private theorem closeTo_closeEval_corruptRouter_inr_inr (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inr q)).run (rep s))) ε)
    (q : NetQ) (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle (.inr (.inr q))).run s)).map
        (Prod.map _root_.id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle (.inr (.inr q))).run (rep s))) ε := by
  erw [closeEval_corruptRouter_inr_inr, closeEval_corruptRouter_inr_inr, PMF.map_comp]
  have h := (hNet q s).map fun p => (Sum.inr (α := Option Out) p.1, p.2)
  rwa [PMF.map_comp] at h

/-- **Port-asymmetric `corruptRouter` party/backdoor closeness:** requires activation closeness
ONLY on honest party queries (`i ∉ C`) and network queries (`inr q`), ignoring `P.handle (.inl
(i, x))` for `i ∈ C`. -/
theorem closeTo_closeEval_corruptRouter_party (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hInHonest : ∀ {i : Fin n}, i ∉ C → ∀ x s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inl (i, x))).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inl (i, x))).run (rep s))) ε)
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inr q)).run (rep s))) ε)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ)
    (hq : match q with | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True)
    (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle q).run s)).map (Prod.map _root_.id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle q).run (rep s))) ε := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi]
      erw [StateT.run_pure, StateT.run_pure, Machine.closeEval_pure, Machine.closeEval_pure,
        PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact hInHonest hi x s
  · erw [closeEval_corruptRouter_inr_inl_notMem C P₁ hq,
      closeEval_corruptRouter_inr_inl_notMem C P₂ hq, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  · exact closeTo_closeEval_corruptRouter_inr_inr C P₁ P₂ rep hNet q s

/-- **Exact (`0`-error) port-asymmetric `corruptRouter` party/backdoor transfer:** over arbitrary
`{Resource : Type*}` and any caller avoiding adversary-routed corrupted-party queries
(`.inr (.inl (i, _))` with `i ∈ C`), matching on `i ∉ C` and network queries gives exact `0`-error
indistinguishability with no query-budget assumption. -/
theorem corruptRouter_party_exact_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    (hinit : ∀ κ, (P₁ κ).init.eval.map (rep κ) = (P₂ κ).init.eval)
    (hInHonest : ∀ κ {i : Fin n}, i ∉ C → ∀ x s,
      (Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s)))
    (hNet : ∀ κ q s,
      (Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s)))
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool)
      → Prop}
    (hWithin : ∀ κ r D, Within κ r D →
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) fun
          | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True) (D κ)) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (D κ)).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (D κ)).eval) Within (fun _ _ => 0) := by
  intro κ r D hD
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hstep : ∀ q,
      (match q with | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True) →
      ∀ s, (Machine.closeEval (((corruptRouter C (P₁ κ)).handle q).run s)).map
          (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((corruptRouter C (P₂ κ)).handle q).run (rep κ s)) := by
    intro q hq s
    have hc := closeTo_closeEval_corruptRouter_party C (P₁ κ) (P₂ κ) (rep κ) (ε := 0)
      (fun hi x s' => by rw [hInHonest κ hi x s']; exact CloseTo.refl _)
      (fun q' s' => by rw [hNet κ q' s']; exact CloseTo.refl _) q hq s
    exact eq_of_closeTo_zero hc
  have heq := eval_run_eq_satisfies (corruptRouter C (P₁ κ)) (corruptRouter C (P₂ κ))
    (rep κ) _ (hinit κ) hstep (D κ) (hWithin κ r D hD)
  dsimp only
  rw [heq]
  exact CloseTo.refl _

/-- **Approximate port-asymmetric `corruptRouter` party/backdoor transfer:** over arbitrary
`{Resource : Type*}`, callers bounded by `q κ r` external queries avoiding `.inr (.inl (i, _))`
(`i ∈ C`) achieve `δ κ + q κ r * ε κ` closeness regardless of corrupted-party behavior. -/
theorem corruptRouter_party_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State) {δ ε : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (rep κ)) (P₂ κ).init.eval (δ κ))
    (hInHonest : ∀ κ {i : Fin n}, i ∉ C → ∀ x s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s))) (ε κ))
    (hNet : ∀ κ q s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s))) (ε κ))
    (q : ℕ → Resource → ℕ)
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool)
      → Prop}
    (hWithin : ∀ κ r D, Within κ r D →
      ProbOracleComp.IsQueryBounded (D κ) (q κ r) ∧
      OracleComp.QueriesSatisfy
        (Sum.elim (fun _ => True) fun
          | .inl _ => True | .inr (.inl (i, _)) => i ∉ C | .inr (.inr _) => True) (D κ)) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (D κ)).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (D κ)).eval)
      Within (fun κ r => δ κ + q κ r * ε κ) := fun κ r D hD => by
  obtain ⟨hQ, hSat⟩ := hWithin κ r D hD
  have h := closeTo_eval_run_satisfies (corruptRouter C (P₁ κ)) (corruptRouter C (P₂ κ)) (rep κ)
    _ (fun q' hq' s => closeTo_closeEval_corruptRouter_party C (P₁ κ) (P₂ κ) (rep κ)
      (hInHonest κ) (hNet κ) q' hq' s)
    hQ hSat
    (hinit := hinit κ)
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

/-- **Port-asymmetric `corruptRouter` routed-network closeness:** on `.inr q`, activation
closeness depends ONLY on corrupted-party inputs (`i ∈ C`) and backdoor queries. -/
theorem closeTo_closeEval_corruptRouter_net (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hInCorrupt : ∀ {i : Fin n}, i ∈ C → ∀ x s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inl (i, x))).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inl (i, x))).run (rep s))) ε)
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((P₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((P₂.handle (.inr q)).run (rep s))) ε)
    (q : RoutedNetQ n In NetQ) (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle (.inr q)).run s)).map
        (Prod.map _root_.id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle (.inr q)).run (rep s))) ε := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C P₁ hi, closeEval_corruptRouter_inr_inl_mem C P₂ hi,
        PMF.map_comp]
      have h := (hInCorrupt hi x s).map fun p => (Sum.inl (β := NetR) p.1, p.2)
      rwa [PMF.map_comp] at h
    · erw [closeEval_corruptRouter_inr_inl_notMem C P₁ hi,
        closeEval_corruptRouter_inr_inl_notMem C P₂ hi, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · exact closeTo_closeEval_corruptRouter_inr_inr C P₁ P₂ rep hNet q s

/-- **Exact (`0`-error) port-asymmetric `corruptRouter` network-port transfer:** over arbitrary
`{Resource : Type*}`, callers using `liftNet` (no direct party-port queries) cannot distinguish
`P₁` and `P₂` with any query budget whenever they agree on corrupted parties (`i ∈ C`) and
network queries. -/
theorem corruptRouter_net_exact_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    (hinit : ∀ κ, (P₁ κ).init.eval.map (rep κ) = (P₂ κ).init.eval)
    (hInCorrupt : ∀ κ {i : Fin n}, i ∈ C → ∀ x s,
      (Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s)))
    (hNet : ∀ κ q s,
      (Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s)))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (liftNet (D κ))).eval) Within (fun _ _ => 0) := by
  intro κ r D _
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hstep : ∀ q : (Fin n × In) ⊕ RoutedNetQ n In NetQ,
      Sum.elim (fun _ => False) (fun _ => True) q →
      ∀ s, (Machine.closeEval (((corruptRouter C (P₁ κ)).handle q).run s)).map
          (Prod.map _root_.id (rep κ)) =
        Machine.closeEval (((corruptRouter C (P₂ κ)).handle q).run (rep κ s)) := by
    intro q hq s
    rcases q with _ | q
    · exact hq.elim
    · have hc := closeTo_closeEval_corruptRouter_net C (P₁ κ) (P₂ κ) (rep κ) (ε := 0)
        (fun hi x s' => by rw [hInCorrupt κ hi x s']; exact CloseTo.refl _)
        (fun q' s' => by rw [hNet κ q' s']; exact CloseTo.refl _) q s
      exact eq_of_closeTo_zero hc
  have heq := eval_run_eq_satisfies (corruptRouter C (P₁ κ)) (corruptRouter C (P₂ κ))
    (rep κ) (Sum.elim (fun _ => False) fun _ => True) (hinit κ) hstep (liftNet (D κ))
    (queriesSatisfy_liftNet (D κ))
  dsimp only
  rw [heq]
  exact CloseTo.refl _

/-- **Approximate port-asymmetric `corruptRouter` network-port transfer:** over arbitrary
`{Resource : Type*}`, `liftNet`-restricted callers with `q κ r` external queries achieve
`δ κ + q κ r * ε κ` closeness depending ONLY on `i ∈ C` and network queries. -/
theorem corruptRouter_net_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n)) (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : ∀ κ, (P₁ κ).State → (P₂ κ).State) {δ ε : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (rep κ)) (P₂ κ).init.eval (δ κ))
    (hInCorrupt : ∀ κ {i : Fin n}, i ∈ C → ∀ x s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inl (i, x))).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inl (i, x))).run (rep κ s))) (ε κ))
    (hNet : ∀ κ q s,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle (.inr q)).run s)).map (Prod.map _root_.id (rep κ)))
        (Machine.closeEval (((P₂ κ).handle (.inr q)).run (rep κ s))) (ε κ))
    (q : ℕ → Resource → ℕ)
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) Bool) → Prop}
    (hWithin : ∀ κ r D, Within κ r D → ProbOracleComp.IsQueryBounded (D κ) (q κ r)) :
    Game.IndistinguishableWithin
      (fun D κ => ((corruptRouter C (P₁ κ)).run (liftNet (D κ))).eval)
      (fun D κ => ((corruptRouter C (P₂ κ)).run (liftNet (D κ))).eval)
      Within (fun κ r => δ κ + q κ r * ε κ) := fun κ r D hD => by
  have hQ : ProbOracleComp.IsQueryBounded (liftNet (n := n) (In := In) (Out := Out) (D κ))
      (q κ r) :=
    isExtQueryBounded_liftNet (hWithin κ r D hD)
  have h := closeTo_eval_run_satisfies (corruptRouter C (P₁ κ)) (corruptRouter C (P₂ κ)) (rep κ)
    (Sum.elim (fun _ => False) fun _ => True)
    (fun q' hq' s => match q', hq' with
      | .inr nq, _ => closeTo_closeEval_corruptRouter_net C (P₁ κ) (P₂ κ) (rep κ)
        (hInCorrupt κ) (hNet κ) nq s)
    hQ (queriesSatisfy_liftNet (D κ)) (hinit := hinit κ)
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

private theorem closeEval_corruptHybrid_inr_inl_mem (C : Finset (Fin n))
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    {i : Fin n} (hi : i ∈ C) (x : In) (sA : M.State) (sP : P.State) :
    Machine.closeEval
      (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P)).handle
        (.inr (.inl (i, x)))).run (sA, sP)) =
    PMF.map (fun ((reply, sA'), sP') =>
        ((Sum.inl reply : RoutedNetR Out (NetR ⊕ NR)), (sA', sP')))
      (ProbOracleComp.runWith (fun q t => Machine.closeEval ((P.handle (.inl q)).run t))
        ((M.handle (.inl (i, x))).run sA) sP) := by
  erw [closeEval_corruptRouter_inr_inl_mem C _ hi, Machine.closeEval_comp_handle,
    hybridWrap_handle_inl]
  dsimp only [hybridWrap]
  erw [closeEval_runFrom_liftParty, PMF.map_comp]
  rfl

private theorem corruptHybrid_sub_exact_step (C : Finset (Fin n))
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : P₁.State → P₂.State)
    (hP : ∀ q sP,
      (Machine.closeEval ((P₁.handle q).run sP)).map (Prod.map _root_.id repP) =
        Machine.closeEval ((P₂.handle q).run (repP sP)))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ NQ))
    (s : (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp P₁)).State) :
    (Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
        P₁)).handle q).run s)).map (Prod.map _root_.id (Prod.map _root_.id repP)) =
      Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
        P₂)).handle q).run (Prod.map _root_.id repP s)) := by
  rcases s with ⟨sA, sP⟩
  have hrunWith := fun qM => closeEval_runWith_exact
    (fun subq t => Machine.closeEval ((P₁.handle (.inl subq)).run t))
    (fun subq t => Machine.closeEval ((P₂.handle (.inl subq)).run t))
    repP (fun subq t => hP (.inl subq) t) ((M.handle qM).run sA) sP
  have hmap {α β : Type} (f : α → β)
      {μ₁ : PMF ((α × M.State) × P₁.State)} {μ₂ : PMF ((α × M.State) × P₂.State)}
      (h : μ₁.map (Prod.map _root_.id repP) = μ₂) :
      (μ₁.map fun x => (f x.1.1, (x.1.2, x.2))).map (Prod.map _root_.id (Prod.map _root_.id repP)) =
        μ₂.map fun x => (f x.1.1, (x.1.2, x.2)) := by
    rw [PMF.map_comp, ← h, PMF.map_comp]
    rfl
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨oq | sq⟩⟩
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem C _ hi, corruptRouter_handle_inl_of_mem C _ hi,
        StateT.run_pure, StateT.run_pure, Machine.closeEval_pure, Machine.closeEval_pure,
        PMF.pure_map]
      rfl
    · erw [closeEval_corruptHybrid_inl C hi x, closeEval_corruptHybrid_inl C hi x]
      exact hmap _root_.id (hrunWith (.inl (i, x)))
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptHybrid_inr_inl_mem C M P₁ hi x,
        closeEval_corruptHybrid_inr_inl_mem C M P₂ hi x]
      exact hmap (Sum.inl (β := NetR ⊕ NR)) (hrunWith (.inl (i, x)))
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi,
        closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.pure_map]
      rfl
  · erw [closeEval_corruptHybrid_inr_inr_inl C oq, closeEval_corruptHybrid_inr_inr_inl C oq]
    exact hmap (fun r => (Sum.inr (Sum.inl r) : RoutedNetR Out (NetR ⊕ NR))) (hrunWith (.inr oq))
  · erw [closeEval_corruptHybrid_inr_inr_inr C sq, closeEval_corruptHybrid_inr_inr_inr C sq,
      PMF.map_comp, ← hP (.inr sq) sP, PMF.map_comp]
    rfl

/-- **Subroutine closeness through `corruptHybrid` (`corruptRouter C ((hybridWrap M).comp P)`):**
if `M`'s activations make at most `tM` subroutine queries (`ProbOracleComp.IsQueryBounded`) and
subroutine machines `P₁, P₂` have `ε`-close activations along `repP`, then `corruptHybrid`
preserves activation closeness up to tight factor `max tM 1 * ε`. -/
theorem closeTo_closeEval_corruptHybrid_sub (C : Finset (Fin n))
    (M : Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : P₁.State → P₂.State) {tM : ℕ} {ε : ℝ≥0∞}
    (hM : ∀ q sA, ProbOracleComp.IsQueryBounded ((M.handle q).run sA) tM)
    (hP : ∀ q sP,
      CloseTo ((Machine.closeEval ((P₁.handle q).run sP)).map (Prod.map _root_.id repP))
        (Machine.closeEval ((P₂.handle q).run (repP sP))) ε)
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ NQ)) (s : M.State × P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
          P₁)).handle q).run s)).map (Prod.map _root_.id (Prod.map _root_.id repP)))
      (Machine.closeEval (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) M).comp
          P₂)).handle q).run (Prod.map _root_.id repP s)))
      (max tM 1 * ε) := by
  rcases s with ⟨sA, sP⟩
  have hrunWith := fun (qM : (Fin n × In) ⊕ NetQ) => closeTo_runWith_of_isQueryBounded
    (fun subq t => Machine.closeEval ((P₁.handle (.inl subq)).run t))
    (fun subq t => Machine.closeEval ((P₂.handle (.inl subq)).run t))
    repP (fun subq t => hP (.inl subq) t) ((M.handle qM).run sA) (hM qM sA) sP
  have hleM : (tM : ℝ≥0∞) * ε ≤ max tM 1 * ε := by
    gcongr; exact_mod_cast le_max_left tM 1
  have hle1 : ε ≤ max tM 1 * ε := by
    calc ε = (1 : ℕ) * ε := by simp
      _ ≤ (max tM 1 : ℕ) * ε := by gcongr; exact_mod_cast le_max_right tM 1
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨oq | sq⟩⟩
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inl_of_mem C _ hi, corruptRouter_handle_inl_of_mem C _ hi,
        StateT.run_pure, StateT.run_pure, Machine.closeEval_pure, Machine.closeEval_pure,
        PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · erw [closeEval_corruptHybrid_inl C hi x, closeEval_corruptHybrid_inl C hi x]
      dsimp only [hybridWrap]
      have h := (hrunWith (.inl (i, x))).map fun x => (x.1.1, (x.1.2, x.2))
      erw [PMF.map_comp] at h ⊢
      exact h.mono hleM
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptHybrid_inr_inl_mem C M P₁ hi x,
        closeEval_corruptHybrid_inr_inl_mem C M P₂ hi x]
      have h := (hrunWith (.inl (i, x))).map fun x =>
        ((Sum.inl x.1.1 : RoutedNetR Out (NetR ⊕ NR)), (x.1.2, x.2))
      erw [PMF.map_comp] at h ⊢
      exact h.mono hleM
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi,
        closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · erw [closeEval_corruptHybrid_inr_inr_inl C oq, closeEval_corruptHybrid_inr_inr_inl C oq]
    dsimp only [hybridWrap]
    have h := (hrunWith (.inr oq)).map fun x =>
      ((Sum.inr (Sum.inl x.1.1) : RoutedNetR Out (NetR ⊕ NR)), (x.1.2, x.2))
    erw [PMF.map_comp] at h ⊢
    exact h.mono hleM
  · erw [closeEval_corruptHybrid_inr_inr_inr C sq, closeEval_corruptHybrid_inr_inr_inr C sq]
    dsimp only [hybridWrap]
    have h := (hP (.inr sq) sP).map fun x =>
      ((Sum.inr (Sum.inr x.1) : RoutedNetR Out (NetR ⊕ NR)), (sA, x.2))
    erw [PMF.map_comp] at h ⊢
    exact h.mono hle1

/-- **Exact (`0`-error) `corruptHybrid` subroutine replacement (`{Resource : Type*}`-general):**
if `P₁` and `P₂` match exactly along state map `repP`, then
`corruptRouter C ((hybridWrap M).comp ·)` yields `0`-error indistinguishability over arbitrary
`{Resource : Type*}` and `Within`, with no call-budget assumptions on `M` or the caller. -/
theorem corruptHybrid_sub_exact_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n))
    (M : ℕ → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : ∀ κ, (P₁ κ).State → (P₂ κ).State)
    (hinit : ∀ κ, (P₁ κ).init.eval.map (repP κ) = (P₂ κ).init.eval)
    (hP : ∀ κ q sP,
      (Machine.closeEval (((P₁ κ).handle q).run sP)).map (Prod.map _root_.id (repP κ)) =
        Machine.closeEval (((P₂ κ).handle q).run (repP κ sP)))
    (Within : ℕ → Resource →
      (ℕ → ProbOracleComp
        (protocolSpec n In Out (RoutedNetQ n In (NetQ ⊕ NQ)) (RoutedNetR Out (NetR ⊕ NR))) Bool)
      → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).run
          (D κ)).eval)
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).run
          (D κ)).eval)
      Within (fun _ _ => 0) := fun κ _ D _ => by
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hinitEq :
      ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).init.eval).map
        (Prod.map _root_.id (repP κ)) =
      (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).init.eval := by
    simp only [corruptRouter, hybridWrap, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, ← hinit κ, PMF.bind_map, Function.comp_def]
  dsimp only
  rw [eval_run_eq_satisfies
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ)))
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ)))
    (Prod.map _root_.id (repP κ)) (fun _ => True) hinitEq
    (fun q _ => corruptHybrid_sub_exact_step C (M κ) (P₁ κ) (P₂ κ) (repP κ) (hP κ) q)
    (D κ) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)]
  exact CloseTo.refl _

/-- **Concrete `corruptHybrid` subroutine replacement transfer (`{Resource : Type*}`-general):**
replacing subroutine `P₁` by `P₂` inside `corruptRouter C ((hybridWrap M).comp ·)` yields concrete
`Game.IndistinguishableWithin` error `δ κ + q κ r * (max (tM κ) 1 * ε κ)`. -/
theorem corruptHybrid_sub_indistinguishableWithin {Resource : Type*}
    (C : Finset (Fin n))
    (M : ℕ → Machine (partySpec n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (P₁ P₂ : ℕ → Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR))
    (repP : ∀ κ, (P₁ κ).State → (P₂ κ).State) {tM : ℕ → ℕ} {δ ε : ℕ → ℝ≥0}
    (hM : ∀ κ q sA, ProbOracleComp.IsQueryBounded (((M κ).handle q).run sA) (tM κ))
    (hinit : ∀ κ, CloseTo ((P₁ κ).init.eval.map (repP κ)) (P₂ κ).init.eval (δ κ))
    (hP : ∀ κ q sP,
      CloseTo
        ((Machine.closeEval (((P₁ κ).handle q).run sP)).map (Prod.map _root_.id (repP κ)))
        (Machine.closeEval (((P₂ κ).handle q).run (repP κ sP))) (ε κ))
    (q : ℕ → Resource → ℕ)
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp
        (protocolSpec n In Out (RoutedNetQ n In (NetQ ⊕ NQ)) (RoutedNetR Out (NetR ⊕ NR))) Bool)
      → Prop}
    (hWithin : ∀ κ r D, Within κ r D → ProbOracleComp.IsQueryBounded (D κ) (q κ r)) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).run
          (D κ)).eval)
      (fun D κ =>
        ((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).run
          (D κ)).eval)
      Within (fun κ r => δ κ + q κ r * (max (tM κ) 1 * ε κ)) := fun κ r D hD => by
  have hinitComp : CloseTo
      (((corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ))).init.eval).map
        (Prod.map _root_.id (repP κ)))
      (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ))).init.eval
      (δ κ) := by
    dsimp only [corruptRouter, hybridWrap, Machine.comp]
    rw [← PMF.bind_pure_comp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, Prod.map_apply, id_eq]
    have h := (hinit κ).bind_left fun sP => (M κ).init.eval.bind fun sA => PMF.pure (sA, sP)
    simpa only [PMF.bind_map, Function.comp_def] using h
  have hrun := Machine.closeTo_eval_run_of_isQueryBounded
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₁ κ)))
    (corruptRouter C ((hybridWrap (NQ := NQ) (NR := NR) (M κ)).comp (P₂ κ)))
    (Prod.map _root_.id (repP κ)) hinitComp
    (closeTo_closeEval_corruptHybrid_sub C (M κ) (P₁ κ) (P₂ κ) (repP κ) (hM κ) (hP κ))
    (hWithin κ r D hD)
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_max, ENNReal.coe_one,
      ENNReal.coe_natCast] using hrun)

/-- **Ideal network oracle closeness (`idealNetOracle`):** comparing `idealNetOracle F₁ C` against
`idealNetOracle F₂ C` along state map `rep` incurs `0` distance on adversary-routed honest party
queries (`i ∉ C`), and `max εIn εBack` on corrupted inputs and backdoors. -/
theorem closeTo_idealNetOracle (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (C : Finset (Fin n)) (rep : F₁.State → F₂.State) {εIn εBack : ℝ≥0∞}
    (hInCorrupt : ∀ {i : Fin n}, i ∈ C → ∀ x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval εIn)
    (hBack : ∀ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval εBack)
    (q : RoutedNetQ n In BackQ) (s : F₁.State) :
    CloseTo ((idealNetOracle F₁ C q s).map (Prod.map _root_.id rep))
      (idealNetOracle F₂ C q (rep s)) (max εIn εBack) := by
  rcases q with ⟨i, x⟩ | b
  · by_cases hi : i ∈ C
    · simp only [idealNetOracle_inl, hi, ↓reduceIte, PMF.map_comp]
      have h := ((hInCorrupt hi x s).map fun p => (Sum.inl (β := BackR) p.1, p.2)).mono
        (le_max_left εIn εBack)
      rwa [PMF.map_comp] at h
    · simp only [idealNetOracle_inl, hi, ↓reduceIte, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · simp only [idealNetOracle_inr, PMF.map_comp]
    have h := ((hBack b s).map fun p => (Sum.inr (α := Option Out) p.1, p.2)).mono
      (le_max_right εIn εBack)
    rwa [PMF.map_comp] at h

/-- **Closed evaluation closeness for `execMachine F.toProtocol S`:** combines
`closeEval_execMachine_ideal_inl`, `closeEval_execMachine_ideal_inr`, and `closeTo_idealNetOracle`
under adversary query bound `tS` to yield activation closeness `max tS 1 * max εIn εBack`. -/
theorem closeTo_closeEval_execMachine_ideal
    (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (rep : F₁.State → F₂.State) {tS : ℕ} {εIn εBack : ℝ≥0∞}
    (hS : ∀ q sS, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run sS) tS)
    (hIn : ∀ i x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval εIn)
    (hBack : ∀ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval εBack)
    (q : (Fin n × In) ⊕ AdvQ) (s : (S κ C).State × F₁.State) :
    CloseTo
      ((Machine.closeEval (((execMachine F₁.toProtocol S κ C).handle q).run s)).map
        (Prod.map _root_.id (Prod.map _root_.id rep)))
      (Machine.closeEval (((execMachine F₂.toProtocol S κ C).handle q).run
        (Prod.map _root_.id rep s)))
      (max tS 1 * max εIn εBack) := by
  rcases s with ⟨sS, sF⟩
  have hOracle : ∀ nq sF',
      CloseTo ((idealNetOracle F₁ C nq sF').map (Prod.map _root_.id rep))
        (idealNetOracle F₂ C nq (rep sF')) (max εIn εBack) :=
    closeTo_idealNetOracle F₁ F₂ C rep (fun _ x s' => hIn _ x s') hBack
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · erw [closeEval_execMachine_ideal_inl_of_mem F₁ S κ hi,
        closeEval_execMachine_ideal_inl_of_mem F₂ S κ hi, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · erw [closeEval_execMachine_ideal_inl_of_notMem F₁ S κ hi,
        closeEval_execMachine_ideal_inl_of_notMem F₂ S κ hi, PMF.map_comp]
      have h := (hIn i x sF).map (fun (o, sF') => (o, (sS, sF')))
      rw [PMF.map_comp] at h
      refine h.mono ?_
      calc
        εIn ≤ max εIn εBack := le_max_left εIn εBack
        _ = (1 : ℕ) * max εIn εBack := by simp
        _ ≤ (max tS 1 : ℕ) * max εIn εBack := by
          gcongr
          exact_mod_cast le_max_right tS 1
  · erw [closeEval_execMachine_ideal_inr F₁ S κ C q sS sF,
      closeEval_execMachine_ideal_inr F₂ S κ C q sS (rep sF), PMF.map_comp]
    have hrun := closeTo_runWith_of_isQueryBounded (idealNetOracle F₁ C) (idealNetOracle F₂ C) rep
      hOracle (((S κ C).handle q).run sS) (hS q sS) sF
    have h := hrun.map (fun ((r, sS'), sF') => (r, (sS', sF')))
    rw [PMF.map_comp] at h
    refine h.mono ?_
    gcongr
    exact_mod_cast le_max_left tS 1

/-- **Concrete `ucGame` ideal-functionality closeness (`{Resource : Type*}`-general):** over
arbitrary `{Resource : Type*}` and environment predicate `Within` enforcing `q κ r` external
queries, transfers closeness of `F₁, F₂` (`δ κ` on `init`, `εIn κ` on `onInput`, `εBack κ` on
`onBackdoor`) to `ucGame F₁.toProtocol S` vs. `ucGame F₂.toProtocol S` with bound
`δ κ + q κ r * (max (tS κ) 1 * max (εIn κ) (εBack κ))`. -/
theorem execMachine_ideal_indistinguishableWithin {Resource : Type*}
    (F₁ F₂ : IdealFunctionality n In Out BackQ BackR)
    (S : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (rep : F₁.State → F₂.State) {tS : ℕ → ℕ} {δ εIn εBack : ℕ → ℝ≥0}
    (hS : ∀ κ C q sS, ProbOracleComp.IsQueryBounded (((S κ C).handle q).run sS) (tS κ))
    (hinit : ∀ κ C, CloseTo ((F₁.init κ C).eval.map rep) (F₂.init κ C).eval (δ κ))
    (hInAt : ∀ κ i x s,
      CloseTo (((F₁.onInput i x).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onInput i x).run (rep s)).eval (εIn κ))
    (hBackAt : ∀ κ b s,
      CloseTo (((F₁.onBackdoor b).run s).eval.map (Prod.map _root_.id rep))
        ((F₂.onBackdoor b).run (rep s)).eval (εBack κ))
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (q : ℕ → Resource → ℕ)
    (hWithin : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (q κ r)) :
    Game.IndistinguishableWithin (ucGame F₁.toProtocol S) (ucGame F₂.toProtocol S)
      Within (fun κ r => δ κ + q κ r * (max (tS κ) 1 * max (εIn κ) (εBack κ))) := by
  intro κ r test hZ
  have hQ : ProbOracleComp.IsQueryBounded (test.env κ test.aux) (q κ r) := hWithin κ r test hZ
  have hinitComp : CloseTo
      (((execMachine F₁.toProtocol S κ test.corrupted).init.eval).map
        (Prod.map _root_.id rep))
      (execMachine F₂.toProtocol S κ test.corrupted).init.eval (δ κ) := by
    dsimp only [execMachine, Machine.comp, Machine.liftRight, liftAdversary, corruptRouter,
      IdealFunctionality.toProtocol]
    rw [← PMF.bind_pure_comp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, Prod.map_apply, id_eq]
    have h := (hinit κ test.corrupted).bind_left fun sF =>
      (S κ test.corrupted).init.eval.bind fun sS => PMF.pure (sS, sF)
    simpa only [PMF.bind_map, Function.comp_def] using h
  have hrun := Machine.closeTo_eval_run_of_isQueryBounded
    (execMachine F₁.toProtocol S κ test.corrupted)
    (execMachine F₂.toProtocol S κ test.corrupted)
    (Prod.map _root_.id rep) hinitComp
    (closeTo_closeEval_execMachine_ideal F₁ F₂ S κ test.corrupted rep (hS κ test.corrupted)
      (hInAt κ) (hBackAt κ)) hQ
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ucGame, exec, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_max, ENNReal.coe_one,
      ENNReal.coe_natCast] using hrun)

/-- **Network-batching closeness for `liftNet (queryNetAll qs >>= k)`:** if two machines have
`δ`-close initial distributions and `ε`-close network activations along `rep`, then issuing a
`qs.length`-call batch `queryNetAll qs` followed by an `m`-bounded continuation `k ()` gives
`δ + (qs.length + m) * ε`-close runs. -/
theorem closeTo_eval_run_liftNet_queryNetAll {α : Type}
    (R₁ R₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : R₁.State → R₂.State) {δ ε : ℝ≥0∞}
    (hinit : CloseTo (R₁.init.eval.map rep) R₂.init.eval δ)
    (hNet : ∀ q s,
      CloseTo ((Machine.closeEval ((R₁.handle (.inr q)).run s)).map (Prod.map _root_.id rep))
        (Machine.closeEval ((R₂.handle (.inr q)).run (rep s))) ε)
    (qs : List NetQ) {m : ℕ} (k : Unit → ProbOracleComp (netSpec NetQ NetR) α)
    (hk : ProbOracleComp.IsQueryBounded (k ()) m) :
    CloseTo (R₁.run (liftNet (queryNetAll (R := NetR) qs >>= k))).eval
      (R₂.run (liftNet (queryNetAll (R := NetR) qs >>= k))).eval
      (δ + (qs.length + m) * ε) := by
  have hQ : ProbOracleComp.IsQueryBounded
      (liftNet (n := n) (In := In) (Out := Out) (queryNetAll (R := NetR) qs >>= k))
      (qs.length + m) :=
    isExtQueryBounded_liftNet
      ((isExtQueryBounded_queryNetAll (R := NetR) qs).bind fun _ => hk)
  simpa only [Nat.cast_add] using
    closeTo_eval_run_satisfies R₁ R₂ rep (Sum.elim (fun _ => False) fun _ => True)
      (fun q' hq' s => match q', hq' with | .inr nq, _ => hNet nq s) hQ
      (queriesSatisfy_liftNet (queryNetAll (R := NetR) qs >>= k)) (hinit := hinit)

end Closeness

section Sharpness

/-- Stateless `1`-party protocol whose network port always returns `false`. -/
@[expose] def zeroNetProto : Protocol 1 Unit Bool Unit Bool :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure (false, s) }

/-- Stateful `1`-party protocol counting network queries from `0`, returning `true` once at
least `k` network queries have been issued. -/
@[expose] def thresholdNetProto (k : ℕ) : Protocol 1 Unit Bool Unit Bool :=
  fun _ _ => {
    State := ℕ
    init := pure 0
    handle
      | .inl _ => fun s => pure (none, s)
      | .inr _ => fun s => pure (decide (k ≤ s + 1), s + 1) }

private theorem thresholdNetProto_runFrom_eq_zeroNetProto {k : ℕ}
    {prog : ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool}
    {m s κ : ℕ} {C : Finset (Fin 1)}
    (hm : ProbOracleComp.IsQueryBounded prog m) (hs : s + m < k) :
    ((thresholdNetProto k κ C).runFrom prog s).map Prod.fst =
      ((zeroNetProto κ C).runFrom prog ()).map Prod.fst := by
  dsimp only [thresholdNetProto, zeroNetProto]
  induction hm generalizing s with
  | pure a n =>
    simp only [Machine.runFrom_pure]
    rfl
  | liftBind q cont n _ ih =>
    erw [Machine.runFrom_bind, Machine.runFrom_bind]
    rcases q with i | q
    · erw [Machine.runFrom_query_inl, Machine.runFrom_query_inl]
      rw [bind_map_left, bind_map_left]
      erw [PFunctor.FreeM.map_bind, PFunctor.FreeM.map_bind]
      exact bind_congr fun a => ih a (s := s) (by
        dsimp only [Sum.elim_inl] at hs
        omega)
    · erw [Machine.runFrom_query, Machine.runFrom_query]
      dsimp only [Sum.elim_inr] at hs
      rcases q with ⟨p, inp⟩ | nq
      · dsimp only [StateT.run]
        simp only [pure_bind]
        exact ih none (s := s) (by omega)
      · have hf : decide (k ≤ s + 1) = false := decide_eq_false (by omega)
        dsimp only [StateT.run]
        simp only [pure_bind, hf]
        exact ih false (s := s + 1) (by omega)

/-- **Sub-threshold `0`-error indistinguishability:** any caller making `m < k` external queries
cannot distinguish `zeroNetProto` from `thresholdNetProto k` at all (`0` advantage). -/
theorem indistinguishableWithin_zero_thresholdNet (k m : ℕ) (hm : m < k) (C : Finset (Fin 1)) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool) κ =>
        ((zeroNetProto κ C).run (D κ)).eval)
      (fun D κ => ((thresholdNetProto k κ C).run (D κ)).eval)
      (fun κ (_ : Unit) D => ProbOracleComp.IsQueryBounded (D κ) m) (fun _ _ => 0) := by
  intro κ _ D hD
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hrun : (thresholdNetProto k κ C).run (D κ) = (zeroNetProto κ C).run (D κ) := by
    simp only [Machine.run, Machine.link, thresholdNetProto, zeroNetProto,
      ProbOracleComp.sample_pure, pure_bind, Machine.closeProgram_map]
    have hrunFrom := thresholdNetProto_runFrom_eq_zeroNetProto
      (k := k) (s := 0) (κ := κ) (C := C) hD (by omega)
    dsimp only [thresholdNetProto, zeroNetProto] at hrunFrom
    convert congrArg Machine.closeProgram hrunFrom using 1
    · exact (Machine.closeProgram_map _ _).symm
    · exact (Machine.closeProgram_map _ _).symm
  dsimp only
  rw [hrun]
  exact CloseTo.refl _

/-- Explicit `qs.length`-query distinguisher for non-empty `qs`: batches `qs.tail` calls via
`queryNetAll`, then issues one final `queryNet ()` to read the threshold reply. -/
@[expose] def batchQueryDist (qs : List Unit) :
    ProbOracleComp (protocolSpec 1 Unit Bool Unit Bool) Bool :=
  liftNet (queryNetAll (R := Bool) qs.tail >>= fun _ => queryNet ())

/-- Exact total-call and external-query budget of `batchQueryDist qs`: `qs.length` when `qs ≠ []`.
-/
theorem isQueryBounded_batchQueryDist {qs : List Unit} (hne : qs ≠ []) :
    OracleComp.IsQueryBounded (batchQueryDist qs) qs.length := by
  have hlen : qs.tail.length + 1 = qs.length := by
    cases qs with
    | nil => exact absurd rfl hne
    | cons _ tl => simp
  rw [← hlen]
  exact isQueryBounded_liftNet
    ((isQueryBounded_queryNetAll (R := Bool) qs.tail).bind fun _ =>
      OracleComp.IsCostBounded.query (cost := fun _ => 1) _)

/-- Evaluating `batchQueryDist qs` against `thresholdNetProto qs.length` returns `true` with
probability `1`. -/
theorem eval_thresholdNetProto_batchQueryDist {qs : List Unit} (hne : qs ≠ []) (κ : ℕ)
    (C : Finset (Fin 1)) :
    ((thresholdNetProto qs.length κ C).run (batchQueryDist qs)).eval = PMF.pure true := by
  let M : Machine OracleSpec.empty (protocolSpec 1 Unit Bool Unit Bool) :=
    { State := ℕ
      init := pure 0
      handle
        | .inl _ => fun s => pure (none, s)
        | .inr _ => fun s => pure (decide (qs.length ≤ s + 1), s + 1) }
  change (M.run (batchQueryDist qs)).eval = PMF.pure true
  have hbatch : M.runFrom (liftNet (queryNetAll (R := Bool) qs.tail)) 0 =
      pure ((), qs.tail.length) := by
    refine (runFrom_liftNet_queryNetAll M
      (fun _ s => (decide (qs.length ≤ s + 1), s + 1)) (fun _ _ => rfl) qs.tail 0).trans ?_
    congr 1
    have hfold : ∀ (ts : List Unit) (s : ℕ), ts.foldl (fun s _ => s + 1) s = s + ts.length := by
      intro ts
      induction ts with
      | nil => intro s; simp
      | cons _ tl ih =>
        intro s
        simp only [List.foldl_cons, ih, List.length_cons]
        omega
    rw [hfold, Nat.zero_add]
  have hlen : qs.length ≤ qs.tail.length + 1 := by
    cases qs with
    | nil => exact absurd rfl hne
    | cons _ tl => simp
  have hfull : M.runFrom (batchQueryDist qs) 0 = pure (true, qs.tail.length + 1) := by
    dsimp only [batchQueryDist]
    rw [runFrom_liftNet_bind_of_pure M _ hbatch]
    dsimp only [liftNet, queryNet]
    erw [Machine.liftRightProgram_query, Machine.runFrom_query]
    dsimp only [M, StateT.run]
    rw [decide_eq_true hlen]
  rw [Machine.eval_run_eq_bind_closeEval]
  change (ProbComp.eval (pure 0)).bind _ = _
  rw [ProbComp.eval_pure]
  erw [PMF.pure_bind, hfull, Machine.closeEval_pure, PMF.pure_map]

/-- **`queryNetAll` batching `= 1` separation:** at `k = qs.length` (`qs ≠ []`), `batchQueryDist
qs` (`qs.length` queries) separates `zeroNetProto` and `thresholdNetProto qs.length` with exact
`Game.advantage = 1`. -/
theorem advantage_batchQueryDist_eq_one {qs : List Unit} (hne : qs ≠ []) (κ : ℕ)
    (C : Finset (Fin 1)) :
    Game.advantage
      ((zeroNetProto κ C).run (batchQueryDist qs)).eval
      ((thresholdNetProto qs.length κ C).run (batchQueryDist qs)).eval = 1 := by
  have hzero : ((zeroNetProto κ C).run (batchQueryDist qs)).eval = PMF.pure false := by
    let M : Machine OracleSpec.empty (protocolSpec 1 Unit Bool Unit Bool) :=
      { State := Unit
        init := pure ()
        handle
          | .inl _ => fun s => pure (none, s)
          | .inr _ => fun s => pure (false, s) }
    change (M.run (batchQueryDist qs)).eval = PMF.pure false
    have hbatch : M.runFrom (liftNet (queryNetAll (R := Bool) qs.tail)) () = pure ((), ()) :=
      (runFrom_liftNet_queryNetAll M
        (fun _ _ => (false, ())) (fun _ _ => rfl) qs.tail ()).trans (by
          congr 1)
    have hfull : M.runFrom (batchQueryDist qs) () = pure (false, ()) := by
      dsimp only [batchQueryDist]
      rw [runFrom_liftNet_bind_of_pure M _ hbatch]
      dsimp only [liftNet, queryNet]
      erw [Machine.liftRightProgram_query, Machine.runFrom_query]
      rfl
    rw [Machine.eval_run_eq_bind_closeEval]
    change (ProbComp.eval (pure ())).bind _ = _
    rw [ProbComp.eval_pure]
    erw [PMF.pure_bind, hfull, Machine.closeEval_pure, PMF.pure_map]
  rw [hzero, eval_thresholdNetProto_batchQueryDist hne κ C]
  simp [Game.advantage, Game.succProbability]

/-- Stateless `2`-party ideal functionality returning `some false` on every party input. -/
@[expose] def zeroIdealFunc : IdealFunctionality 2 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some false)
  onBackdoor _ := pure ()

/-- Stateless `2`-party ideal functionality returning `some true` on party `0` and `some false` on
party `1`. -/
@[expose] def partyZeroBitFunc : IdealFunctionality 2 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput i _ := pure (some (decide (i = 0)))
  onBackdoor _ := pure ()

/-- **Corrupt-routing `= 1` separation on `idealNetOracle` / adversary-routed net port:** when
`0 ∈ C`, `1` query `.inl (0, ())` on the routed network port distinguishes `zeroIdealFunc` from
`partyZeroBitFunc` with exact `Game.advantage = 1` (whereas when `0 ∉ C`, they are `0`-error
indistinguishable on the entire routed network port via
`corruptRouter_net_exact_indistinguishableWithin`). -/
theorem advantage_idealNetOracle_corrupt_eq_one {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C)
    (κ : ℕ) :
    let prog : ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
        (RoutedNetR Bool Unit)) Bool :=
      liftNet (do
        let r ← queryNet (.inl (0, ()))
        return match r with | .inl (some b) => b | _ => false)
    Game.advantage
      ((corruptRouter C (zeroIdealFunc.toProtocol κ C)).run prog).eval
      ((corruptRouter C (partyZeroBitFunc.toProtocol κ C)).run prog).eval = 1 := by
  intro prog
  have hrun (F : IdealFunctionality 2 Unit Bool Unit Unit)
      (s0 : F.State) (hs : F.init κ C = pure s0)
      (b : Bool) (hres : (F.onInput 0 ()).run s0 = pure (some b, s0)) :
      ((corruptRouter C (F.toProtocol κ C)).run prog).eval = PMF.pure b := by
    erw [Machine.eval_run_eq_bind_closeEval]
    change (F.init κ C).eval.bind _ = _
    rw [hs, ProbComp.eval_pure]
    erw [PMF.pure_bind]
    dsimp only [prog, liftNet]
    erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_queryNet_inl F κ C 0 () s0]
    simp_rw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [hC, ↓reduceIte, hres, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, PMF.pure_map]
  rw [hrun zeroIdealFunc () rfl false rfl, hrun partyZeroBitFunc () rfl true rfl]
  simp [Game.advantage, Game.succProbability]

/-- Helper evaluating a deterministic functionality on honest party `0`. -/
private theorem eval_party0_notMem_pure {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (F : IdealFunctionality 2 Unit Bool Unit Unit) (κ : ℕ)
    (s0 : F.State) (hinit : F.init κ C = pure s0)
    (b : Bool) (hres : (F.onInput 0 ()).run s0 = pure (some b, s0)) :
    ((corruptRouter C (F.toProtocol κ C)).run
      (queryParty 0 () >>= fun r => pure (r.getD false))).eval = PMF.pure b := by
  erw [Machine.eval_run_eq_bind_closeEval]
  change (F.init κ C).eval.bind _ = _
  rw [hinit, ProbComp.eval_pure]
  erw [PMF.pure_bind, Machine.runFrom_bind,
    runFrom_corruptRouter_toProtocol_queryParty_pure F κ C hC () s0 (some b, s0) hres,
    pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- **Honest-party `= 1` separation on `corruptRouter`:** when `0 ∉ C`, `1` query `queryParty 0
()` separates `zeroIdealFunc` from `partyZeroBitFunc` with exact `Game.advantage = 1` (whereas when
`0 ∈ C`, `corruptRouter_party_exact_indistinguishableWithin` gives `0` error). -/
theorem advantage_party0_notMem_eq_one {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C) (κ : ℕ) :
    let prog : ProbOracleComp (protocolSpec 2 Unit Bool (RoutedNetQ 2 Unit Unit)
        (RoutedNetR Bool Unit)) Bool :=
      queryParty 0 () >>= fun r => pure (r.getD false)
    Game.advantage
      ((corruptRouter C (zeroIdealFunc.toProtocol κ C)).run prog).eval
      ((corruptRouter C (partyZeroBitFunc.toProtocol κ C)).run prog).eval = 1 := by
  intro prog
  rw [eval_party0_notMem_pure hC zeroIdealFunc κ () rfl false rfl,
    eval_party0_notMem_pure hC partyZeroBitFunc κ () rfl true rfl]
  simp [Game.advantage, Game.succProbability]

end Sharpness

end Cslib.Crypto.Protocols.UC
