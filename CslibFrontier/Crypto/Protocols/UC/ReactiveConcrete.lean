/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PushExecution

/-!
# Concrete Step-Bounded Safety Bounds and Counterexamples for `UC.Push`

This module equips the reactive single-token scheduler `PushSystem` / `TokenState`
(`CslibFrontier/Crypto/Protocols/UC/Reactive.lean`, executed via
`CslibFrontier/Crypto/Protocols/UC/PushExecution.lean`) with concrete `0`-error
`Game.SuccWithin` monotonicity and log-prefix safety bounds together with a sharp non-monotone /
log-divergence counterexample:

* **Deterministic trace step safety (`pushTraceSafetyGame`, `pushTraceSafety_succWithin`):**
  Running any `TokenState.next` outcome trace `driver κ` from any initial `TokenState` `ts₀` never
  violates `halted`-set monotonicity (`ts.halted ⊆ (ts.next S a).halted`) or allowed-write
  append-only log growth (`ts.log <+: (ts.next S a).log`), giving `0`-error `Game.SuccWithin` over
  arbitrary `{Within}` (and over step budgets `fun κ fuel driver => (driver κ).length ≤ fuel`).
* **Probabilistic `PushSystem` step-bounded safety (`stepChecked`, `pushRunSafetyGame`,
  `pushRunSafetyGame_succWithin`):**
  Instruments `Push.step S` inside `(SSP.parFin (S.node κ)).run` over `fuel κ` steps, proving
  that reachable scheduler states preserve both `halted` monotonicity and `log` prefix monotonicity
  at every transition (`Game.SuccWithin` with `0` error against step-bounded drivers).
* **Sharp non-monotone / log-divergence counterexample (`unmonotoneNext`,
  `not_unmonotoneTrace_safety_succWithin_lt`, `not_unmonotoneRun_safety_succWithin_lt`):**
  Constructs an explicit broken scheduler rule `unmonotoneNext` (dropping halted nodes / truncating
  the allowed-write log) and a `2`-step `PushSystem` witness `haltDivergeSystem` /
  `haltDivergeTrace`
  that triggers a safety violation with exact probability `1`, refuting `Game.SuccWithin` below `1`
  over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Push

open scoped ENNReal NNReal

section ReactiveConcrete

/-- Step-wise transition check: `true` iff `ts'` preserves both halted-node monotonicity
(`ts.halted ⊆ ts'.halted`) and append-only allowed-write log prefix (`ts.log <+: ts'.log`). -/
@[expose] def tokenStepSafe {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (ts ts' : TokenState m Msg) : Bool :=
  decide (ts.halted ⊆ ts'.halted) && decide (ts.log <+: ts'.log)

/-- `TokenState.next` satisfies `tokenStepSafe` at every outcome `a`. -/
theorem tokenStepSafe_next {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (ts : TokenState m Msg) (a : Outcome m Msg) :
    tokenStepSafe ts (ts.next S a) = true := by
  simp only [tokenStepSafe, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨TokenState.halted_subset_next S ts a, TokenState.log_prefix_next S ts a⟩

/-- Deterministic trace safety game under an arbitrary scheduler step function `stepFn`: executes a
sequence of outcomes `driver κ` from `ts₀` and outputs `true` iff any step violates
`tokenStepSafe`. -/
@[expose] noncomputable def pushTraceSafetyGame {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (stepFn : TokenState m Msg → Outcome m Msg → TokenState m Msg)
    (ts₀ : TokenState m Msg) (driver : ℕ → List (Outcome m Msg)) (κ : ℕ) : Game :=
  let res := (driver κ).foldl
    (fun (acc : TokenState m Msg × Bool) a =>
      let nxt := stepFn acc.1 a
      (nxt, acc.2 || !tokenStepSafe acc.1 nxt))
    (ts₀, false)
  PMF.pure res.2

private theorem foldl_tokenStepSafe_eq_false {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (ts : TokenState m Msg) (l : List (Outcome m Msg)) :
    (l.foldl
        (fun (acc : TokenState m Msg × Bool) a =>
          let nxt := acc.1.next S a
          (nxt, acc.2 || !tokenStepSafe acc.1 nxt))
        (ts, false)).2 = false := by
  induction l generalizing ts with
  | nil => rfl
  | cons a as ih =>
    rw [List.foldl_cons]
    dsimp only
    rw [tokenStepSafe_next]
    simpa using ih (ts.next S a)

/-- **Concrete step-bounded trace safety (`Game.SuccWithin`):** for every `PushSystem S`, initial
`TokenState ts₀`, and step driver `driver`, `TokenState.next` violates `halted` monotonicity or
`log` prefix safety with probability `0` over arbitrary `{Within}`. -/
theorem pushTraceSafety_succWithin {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (ts₀ : TokenState m Msg) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → List (Outcome m Msg)) → Prop) :
    Game.SuccWithin (pushTraceSafetyGame (TokenState.next S) ts₀) Within (fun _ _ => 0) := by
  intro κ _ driver _
  simp only [pushTraceSafetyGame, foldl_tokenStepSafe_eq_false]
  simp [Game.succProbability]

/-- Step-bounded trace specialization (`Within := fun κ q driver => (driver κ).length ≤ q`). -/
theorem pushTraceSafety_stepBounded_succWithin {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (ts₀ : TokenState m Msg) :
    Game.SuccWithin (pushTraceSafetyGame (TokenState.next S) ts₀)
      (fun κ (q : ℕ) (driver : ℕ → List (Outcome m Msg)) => (driver κ).length ≤ q)
      (fun _ _ => 0) :=
  pushTraceSafety_succWithin S ts₀ _

/-! ### Probabilistic `PushSystem` safety game (`stepChecked`) -/

/-- Instrumented single scheduler step tracking whether any transition violated `tokenStepSafe`. -/
@[expose] def stepChecked {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (stepFn : TokenState m Msg → Outcome m Msg → TokenState m Msg) (initial : Fin m)
    (st : TokenState m Msg × Bool) :
    ProbOracleComp (SSP.sessionSpec m (netSpec (Delivery m Msg) (Outcome m Msg)))
      (TokenState m Msg × Bool) :=
  match st.1.output with
  | some _ => pure st
  | none =>
    if st.1.target ∈ st.1.halted then
      let ts' := { st.1 with target := initial, delivery := .resume }
      pure (ts', st.2 || !tokenStepSafe st.1 ts')
    else do
      let a ← ProbOracleComp.query (st.1.target, st.1.delivery)
      let ts' := stepFn st.1 a
      return (ts', st.2 || !tokenStepSafe st.1 ts')

/-- Concrete step-bounded probabilistic `PushSystem` safety game: runs `stepChecked` for `fuel κ`
scheduler steps inside `SSP.parFin (S.node κ)` from `TokenState.initialFor S.initial z` and
outputs the violation flag. -/
@[expose] noncomputable def pushRunSafetyGame {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (stepFn : TokenState m Msg → Outcome m Msg → TokenState m Msg)
    (z : List Bool) (fuel : ℕ → ℕ) (κ : ℕ) : Game :=
  ((SSP.parFin (S.node κ)).run
    (Prod.snd <$> OracleComp.iterate (fuel κ) (stepChecked stepFn S.initial)
      (TokenState.initialFor S.initial z, false))).eval

private theorem runFrom_fst_map {ιI : Type} {I : ιI → Type} {ιE : Type} {E : ιE → Type}
    (M : Machine I E) {α β : Type} (f : α → β) (prog : ProbOracleComp E α) (s : M.State) :
    Prod.fst <$> M.runFrom (f <$> prog) s = (f ∘ Prod.fst) <$> M.runFrom prog s := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    rw [map_pure, Machine.runFrom_pure, Machine.runFrom_pure, map_pure, map_pure]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, map_bind, Machine.runFrom_bind, map_bind]
    exact bind_congr fun ⟨a, s'⟩ => ih a s'

private theorem runFrom_stepChecked_one_eval {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (κ : ℕ) (st : TokenState m Msg × Bool)
    (s : (SSP.parFin (S.node κ)).State) :
    PMF.map (fun p => p.1.2)
        (Machine.closeProgram
          ((SSP.parFin (S.node κ)).runFrom
            (stepChecked (TokenState.next S) S.initial st) s)).eval =
      PMF.pure st.2 := by
  unfold stepChecked
  cases ho : st.1.output with
  | some _ =>
    rw [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  | none =>
    by_cases hh : st.1.target ∈ st.1.halted
    · simp only [hh, ↓reduceIte]
      have hts : tokenStepSafe st.1 { st.1 with target := S.initial, delivery := .resume } =
          true := by
        simp [tokenStepSafe]
      rw [hts, Bool.not_true, Bool.or_false, Machine.runFrom_pure, Machine.closeProgram_pure,
        ProbComp.eval_pure, PMF.pure_map]
    · simp only [hh, ↓reduceIte, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.closeProgram_bind, ProbComp.eval_bind, PMF.map_bind]
      refine (congrArg (PMF.bind _) (funext fun ⟨a, s'⟩ => ?_)).trans (PMF.bind_const _ _)
      rw [Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map,
        tokenStepSafe_next, Bool.not_true, Bool.or_false]

private theorem runFrom_stepChecked_snd_eval {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (κ : ℕ) (n : ℕ) (st : TokenState m Msg × Bool)
    (s : (SSP.parFin (S.node κ)).State) :
    PMF.map (fun p => p.1.2)
        (Machine.closeProgram
          ((SSP.parFin (S.node κ)).runFrom
            (OracleComp.iterate n (stepChecked (TokenState.next S) S.initial) st) s)).eval =
      PMF.pure st.2 := by
  induction n generalizing st s with
  | zero =>
    rw [OracleComp.iterate_zero, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_map]
  | succ k ih =>
    rw [OracleComp.iterate_succ, Machine.runFrom_bind, Machine.closeProgram_bind,
      ProbComp.eval_bind, PMF.map_bind]
    have hstep :
        (fun x : (TokenState m Msg × Bool) × (SSP.parFin (S.node κ)).State =>
          PMF.map (fun p => p.1.2)
            (Machine.closeProgram
              ((SSP.parFin (S.node κ)).runFrom
                (stepChecked (TokenState.next S) S.initial x.1) x.2)).eval) =
          (fun x => PMF.pure x.1.2) := by
      funext ⟨st', s'⟩
      exact runFrom_stepChecked_one_eval S κ st' s'
    simp_rw [hstep]
    exact ih st s

/-- **Probabilistic `PushSystem` step-bounded monotonicity and log-prefix safety
(`Game.SuccWithin`):** for any `PushSystem S`, auxiliary input `z`, and step schedule `fuel`,
executing `fuel κ` scheduler steps violates `halted` or `log` monotonicity with probability `0` over
arbitrary `{Within}`. -/
theorem pushRunSafetyGame_succWithin {m : ℕ} {Msg : Type} [DecidableEq Msg]
    (S : PushSystem m Msg) (z : List Bool) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ℕ) → Prop) :
    Game.SuccWithin (pushRunSafetyGame S (TokenState.next S) z) Within (fun _ _ => 0) := by
  intro κ _ fuel _
  have hev : pushRunSafetyGame S (TokenState.next S) z fuel κ = PMF.pure false := by
    simp only [pushRunSafetyGame, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind]
    have hrun : ∀ s,
        (Machine.closeProgram
          (Prod.fst <$> (SSP.parFin (S.node κ)).runFrom
            (Prod.snd <$> OracleComp.iterate (fuel κ) (stepChecked (TokenState.next S) S.initial)
              (TokenState.initialFor S.initial z, false)) s)).eval = PMF.pure false := by
      intro s
      rw [runFrom_fst_map, Machine.closeProgram_map, ProbComp.eval_map]
      exact runFrom_stepChecked_snd_eval S κ (fuel κ) (TokenState.initialFor S.initial z, false) s
    simp_rw [hrun, PMF.bind_const]
  rw [hev]
  simp [Game.succProbability]

/-! ### Exact `1`-advantage non-monotone / log-divergence counterexample -/

/-- Broken transition rule (`unmonotoneNext`) that wipes `halted := ∅` and truncates `log := []`
when node `1` sends `.write` or halts, modeling both non-monotone deletion and log divergence. -/
@[expose] def unmonotoneNext {m : ℕ} {Msg : Type} (S : PushSystem m Msg)
    (ts : TokenState m Msg) : Outcome m Msg → TokenState m Msg
  | .halt _ => { ts with target := S.initial, delivery := .resume, halted := ∅, log := [] }
  | a => ts.next S a

/-- Minimal `2`-node push system (`node 0` sends one payload to `node 1`, `node 1` halts with
`false`). -/
@[expose] def haltDivergeSystem : PushSystem 2 Bool where
  node _ i := {
    State := Unit
    init := pure ()
    handle d _ := match i with
      | 0 => match d with
        | .start _ => pure (.write 1 .input true, ())
        | _ => pure (.halt false, ())
      | 1 => pure (.halt false, ()) }
  initial := 0
  control := fun _ _ => true

/-- Concrete `2`-step outcome driver: first logs an allowed write to node `1`, then halts node `1`
(which wipes both `halted` and `log` under `unmonotoneNext`). -/
@[expose] def haltDivergeTrace : ℕ → List (Outcome 2 Bool) :=
  fun _ => [.write 1 .input true, .halt false]

/-- Exact probability `1` safety violation for `haltDivergeTrace` under `unmonotoneNext`. -/
theorem succProbability_unmonotone_trace_eq_one (κ : ℕ) :
    Game.succProbability (pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)
      { target := 1, delivery := .resume, log := [], halted := {1}, output := none }
      haltDivergeTrace κ) = 1 := by
  have hev : pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)
      { target := 1, delivery := .resume, log := [], halted := {1}, output := none }
      haltDivergeTrace κ = PMF.pure true := by
    simp only [pushTraceSafetyGame, haltDivergeTrace, List.foldl_cons, List.foldl_nil,
      unmonotoneNext, haltDivergeSystem, TokenState.next]
    exact congrArg PMF.pure (by decide)
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-- Exact probability `1` safety violation in `pushRunSafetyGame` for `haltDivergeSystem` under
`unmonotoneNext` with `2` scheduler steps. -/
theorem succProbability_unmonotone_run_eq_one (z : List Bool) (κ : ℕ) :
    Game.succProbability (pushRunSafetyGame haltDivergeSystem (unmonotoneNext haltDivergeSystem)
      z (fun _ => 2) κ) = 1 := by
  have hev : pushRunSafetyGame haltDivergeSystem (unmonotoneNext haltDivergeSystem)
      z (fun _ => 2) κ = PMF.pure true := by
    simp only [pushRunSafetyGame, Machine.run, Machine.link,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
      ProbComp.eval_bind]
    let s₀ : (SSP.parFin (haltDivergeSystem.node κ)).State := fun _ => ()
    have hinit : (SSP.parFin (haltDivergeSystem.node κ)).init.eval = PMF.pure s₀ :=
      (ProbComp.eval_pi_congr fun j => by
        fin_cases j <;> simp [haltDivergeSystem, s₀, ProbComp.eval_pure]).trans
        (ProbComp.eval_pi_pure s₀)
    have hnode0 :
        ((haltDivergeSystem.node κ 0).handle (.start z)).run () =
          pure (.write 1 .input true, ()) := rfl
    have hnode1 :
        ((haltDivergeSystem.node κ 1).handle
          (.deliver { sender := 0, recipient := 1, tape := .input, payload := true })).run () =
          pure (.halt false, ()) := rfl
    have hi0 : haltDivergeSystem.initial = 0 := rfl
    rw [hinit, PMF.pure_bind]
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, OracleComp.iterate_zero]
    simp only [stepChecked, TokenState.initialFor, Finset.notMem_empty, ↓reduceIte,
      map_bind, pure_bind, bind_assoc, unmonotoneNext, TokenState.next, tokenStepSafe,
      Bool.false_or]
    erw [Machine.runFrom_bind, Machine.runFrom_query, SSP.parFin_handle]
    rw [hi0, hnode0]
    erw [map_pure]
    simp [haltDivergeSystem, ProbComp.eval_pure]
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Sharp non-monotone / log-divergence counterexample:** over any `{Within}` admitting
`haltDivergeTrace`, `pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)` refutes
`Game.SuccWithin` below `1`. -/
theorem not_unmonotoneTrace_safety_succWithin_lt {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → List (Outcome 2 Bool)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hD : Within κ r haltDivergeTrace) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)
        { target := 1, delivery := .resume, log := [], halted := {1}, output := none })
      Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0)
        = Game.succProbability (pushTraceSafetyGame (unmonotoneNext haltDivergeSystem)
            { target := 1, delivery := .resume, log := [], halted := {1}, output := none }
            haltDivergeTrace κ) := (succProbability_unmonotone_trace_eq_one κ).symm
      _ ≤ ε κ r := hsec κ r haltDivergeTrace hD
  exact hε.not_ge h1

/-- **Probabilistic `PushSystem` non-monotone / log-divergence counterexample:** over any
`{Within}` admitting the `2`-step fuel function `fun _ => 2`, `pushRunSafetyGame haltDivergeSystem
(unmonotoneNext haltDivergeSystem) z` refutes `Game.SuccWithin` below `1`. -/
theorem not_unmonotoneRun_safety_succWithin_lt (z : List Bool) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ℕ) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hF : Within κ r (fun _ => 2)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (pushRunSafetyGame haltDivergeSystem (unmonotoneNext haltDivergeSystem) z)
      Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0)
        = Game.succProbability (pushRunSafetyGame haltDivergeSystem
            (unmonotoneNext haltDivergeSystem) z (fun _ => 2) κ) :=
          (succProbability_unmonotone_run_eq_one z κ).symm
      _ ≤ ε κ r := hsec κ r (fun _ => 2) hF
  exact hε.not_ge h1

end ReactiveConcrete

end Cslib.Crypto.Protocols.UC.Push
