/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.PushExecutionConcrete
import Mathlib.Tactic.NormNum

/-!
# Concrete UC push-execution step-budget, closeness, and sharpness checks

Standalone private test module exercising all public definitions and theorems of
`CslibFrontier.Crypto.Protocols.UC.PushExecutionConcrete` on concrete, non-vacuous push systems:

1. **External-query budgets, step sequencing, and tight per-node call budgets** on a concrete
   `2`-node coin-drawing push system (`2 * 1 + 5 * 1 = 7 < 17`).
2. **Multi-step log/halting support invariants and bounded-log control agreement**
   (`stepCountSystem` vs a `3`-write capped control function, attaining exact `log.length = 3`).
3. **Per-node closeness, single-node replacement, exact state simulation, and non-reflexive
   `2`-hop hybrid transfers** in a genuine `< 1` regime (`3 / 8 < 1` and `3 / 4 < 1`).
4. **One-sided `Game.SuccWithin` (`pushRunWinGame`) and `pushWithinSteps_mono`** (`3 / 8 < 1`).
5. **Minimal-step `4` vs `3` threshold sharpness** (`0` advantage at `≤ 3` steps vs `advantage = 1`
   at `4` steps, refuting `99 / 100` via direct `Game.IndistinguishableWithin.not_of_lt`).
6. **Per-step `k * ε` & exact `1 - (d / (d + 1)) ^ f` error sharpness** at `d = 3` (`1 / 4` exact
   equality at `f = 1`, `37 / 64 > 1 / 4` at `f = 3` refuting step-independent `1 / 4` via direct
   `Game.IndistinguishableWithin.not_of_lt`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcPushExecution

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Push Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### 1. External-query budgets, step sequencing, and tight per-node call budgets -/

/-- Node drawing `2` fair coins on initialization and `1` coin on each activation. -/
private def twoInitCoinNode : ReactiveNode 2 Unit where
  State := Fin 2 × Fin 2
  init := do
    let a ← ProbComp.unifFin 1
    let b ← ProbComp.unifFin 1
    return (a, b)
  handle _ s := do
    let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
    if c = 0 then return (.write 1 .input (), s) else return (.yield, s)

/-- Node drawing `0` coins on initialization and `1` coin on each activation. -/
private def zeroInitCoinNode : ReactiveNode 2 Unit where
  State := Unit
  init := pure ()
  handle _ _ := do
    let c ← ProbOracleComp.sample (ProbComp.unifFin 3)
    if c = 0 then return (.halt true, ()) else return (.yield, ())

/-- Concrete `2`-node push system with heterogeneous initialization budgets `(2, 0)` and
per-activation call budget `1`. -/
private def hetTwoNodeSystem : PushSystem 2 Unit where
  node _
    | 0 => twoInitCoinNode
    | 1 => zeroInitCoinNode
  initial := 0
  control _ _ := true

/-- Concrete `2`-node push system where every node is `1`-bounded (`init` and `handle` each use
at most `1` coin draw). -/
private def uniformTwoNodeSystem : PushSystem 2 Unit where
  node _ _ := zeroInitCoinNode
  initial := 0
  control _ _ := true

private theorem twoInitCoinNode_init_bounded :
    OracleComp.IsQueryBounded twoInitCoinNode.init 2 := by
  unfold twoInitCoinNode ProbComp.unifFin
  exact (OracleComp.IsCostBounded.query 1).bind fun _ =>
    (OracleComp.IsCostBounded.query 1).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem twoInitCoinNode_handle_bounded (d : Delivery 2 Unit) (s : twoInitCoinNode.State) :
    OracleComp.IsQueryBounded ((twoInitCoinNode.handle d).run s) 1 := by
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun c =>
      if c = 0 then pure ((Outcome.write 1 .input () : Outcome 2 Unit), s)
      else pure ((Outcome.yield : Outcome 2 Unit), s)) (1 + 0)
  refine (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 1)).bind fun c => ?_
  split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem zeroInitCoinNode_bounded : zeroInitCoinNode.IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure () 1, fun d s => ?_⟩
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (ProbComp.unifFin 3) >>= fun c =>
      if c = 0 then pure ((Outcome.halt true : Outcome 2 Unit), ())
      else pure ((Outcome.yield : Outcome 2 Unit), ())) (1 + 0)
  refine (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query 3)).bind fun c => ?_
  split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0

private def hetTwoNodeInitState : (SSP.parFin (hetTwoNodeSystem.node 0)).State
  | 0 => (0, 0)
  | 1 => ()

/-- Concrete exercise of step sequencing (`2 + 3 = 5` split), zero-fuel `pushExec`, and tight
heterogeneous (`2 + 5 * 1 = 7`) and uniform (`2 * 1 + 5 * 1 = 7 < 17`) call budgets. -/
private theorem test_step_and_tight_call_budgets :
    OracleComp.IsQueryBounded
      ((SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
        (OracleComp.iterate 2 (step hetTwoNodeSystem) (TokenState.initialFor 0 []))
          hetTwoNodeInitState >>= fun x =>
        (SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
          (OracleComp.iterate 3 (step hetTwoNodeSystem) x.1) x.2) 5 ∧
    OracleComp.IsQueryBounded
      ((SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
        (step hetTwoNodeSystem (TokenState.initialFor 0 [])) hetTwoNodeInitState >>= fun x =>
        (SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
          (OracleComp.iterate 4 (step hetTwoNodeSystem) x.1) x.2) 5 ∧
    ProbOracleComp.IsQueryBounded
      (step hetTwoNodeSystem (TokenState.initialFor 0 []) >>= fun ts₁ =>
        OracleComp.iterate 4 (step hetTwoNodeSystem) ts₁) 5 ∧
    OracleComp.IsQueryBounded (pushRun hetTwoNodeSystem 0 [] 5) 7 ∧
    OracleComp.IsQueryBounded (pushExec hetTwoNodeSystem 0 [] 5) 7 ∧
    OracleComp.IsQueryBounded (pushRun uniformTwoNodeSystem 0 [] 5) 7 ∧
    OracleComp.IsQueryBounded (pushExec uniformTwoNodeSystem 0 [] 5) 7 ∧
    (pushExec hetTwoNodeSystem 0 [] 0).eval = PMF.pure false := by
  have hstepHet : ∀ (j : Fin 2) d st,
      OracleComp.IsQueryBounded (((hetTwoNodeSystem.node 0 j).handle d).run st) 1 := by
    intro j d st; fin_cases j
    · exact twoInitCoinNode_handle_bounded d st
    · exact zeroInitCoinNode_bounded.2 d st
  have hinitHet : ∀ j : Fin 2,
      OracleComp.IsQueryBounded (hetTwoNodeSystem.node 0 j).init (if j = 0 then 2 else 0) := by
    intro j; fin_cases j
    · exact twoInitCoinNode_init_bounded
    · exact OracleComp.IsCostBounded.pure () 0
  have hsum : (∑ j : Fin 2, if j = 0 then 2 else 0) + 5 * 1 = 7 := by decide
  have hrunHet := isQueryBounded_pushRun_het hetTwoNodeSystem 0 [] 5 hinitHet hstepHet
  have hexecHet := isQueryBounded_pushExec_het hetTwoNodeSystem 0 [] 5 hinitHet hstepHet
  rw [hsum] at hrunHet hexecHet
  have hsplit : OracleComp.IsQueryBounded
      ((SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
        (OracleComp.iterate 2 (step hetTwoNodeSystem) (TokenState.initialFor 0 []))
          hetTwoNodeInitState >>= fun x =>
        (SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
          (OracleComp.iterate 3 (step hetTwoNodeSystem) x.1) x.2) 5 := by
    rw [← runFrom_iterate_step_add hetTwoNodeSystem 0 2 3]
    simpa using isQueryBounded_runFrom_iterate_step hetTwoNodeSystem 0 5 hstepHet
      (TokenState.initialFor 0 []) hetTwoNodeInitState
  have hstep14 : OracleComp.IsQueryBounded
      ((SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
        (step hetTwoNodeSystem (TokenState.initialFor 0 [])) hetTwoNodeInitState >>= fun x =>
        (SSP.parFin (hetTwoNodeSystem.node 0)).runFrom
          (OracleComp.iterate 4 (step hetTwoNodeSystem) x.1) x.2) 5 :=
    (isQueryBounded_runFrom_step hetTwoNodeSystem 0 hstepHet _ _).bind fun x => by
      simpa using isQueryBounded_runFrom_iterate_step hetTwoNodeSystem 0 4 hstepHet x.1 x.2
  have hext5 : ProbOracleComp.IsQueryBounded
      (step hetTwoNodeSystem (TokenState.initialFor 0 []) >>= fun ts₁ =>
        OracleComp.iterate 4 (step hetTwoNodeSystem) ts₁) 5 :=
    (isExtQueryBounded_step hetTwoNodeSystem _).bind fun ts₁ =>
      isExtQueryBounded_iterate_step hetTwoNodeSystem 4 ts₁
  exact ⟨hsplit, hstep14, hext5, hrunHet, hexecHet,
    (by simpa using (isQueryBounded_pushRun_tight uniformTwoNodeSystem 0 [] 5 1
      fun _ => zeroInitCoinNode_bounded)),
    (by simpa using (isQueryBounded_pushExec_tight uniformTwoNodeSystem 0 [] 5 1
      fun _ => zeroInitCoinNode_bounded)),
    eval_pushExec_zero hetTwoNodeSystem 0 []⟩

/-! ### 2. Multi-step log/halting support invariants and bounded-log control agreement -/

/-- `stepCountSystem k` paired with a capped control function rejecting writes once
`log.length ≥ cap`. -/
private def stepCountCapSystem (k cap : ℕ) : PushSystem 1 Unit where
  node _ _ := stepCountNode k
  initial := 0
  control log _ := decide (log.length < cap)

/-- Identical-control clone of `stepCountSystem 4` witnessing `step_eq_of_initial_control`. -/
private def stepCountCloneSystem : PushSystem 1 Unit where
  node _ _ := neverHaltNode
  initial := 0
  control _ _ := true

/-- Concrete verification of multi-step log/halting support bounds, exact `log.length = 3`
attainment, and `0`-error bounded-log control invariance up to `K = 3` steps. -/
private theorem test_support_invariants_and_control_agree :
    step (stepCountSystem 4) = step stepCountCloneSystem ∧
    (∃ (ts' : TokenState 1 Unit) (s' : (SSP.parFin ((stepCountSystem 4).node 0)).State),
      ts'.output = none ∧ ts'.log.length = 3 ∧
      (ts', s') ∈
        (Machine.closeEval
          ((SSP.parFin ((stepCountSystem 4).node 0)).runFrom
            (OracleComp.iterate 3 (step (stepCountSystem 4)) (TokenState.initialFor 0 []))
            (fun _ => (0 : ℕ)))).support ∧
      ts'.log.length ≤ (TokenState.initialFor 0 [] : TokenState 1 Unit).log.length + 3 ∧
      ts'.halted.card ≤ (TokenState.initialFor 0 [] : TokenState 1 Unit).halted.card + 3 ∧
      (TokenState.initialFor 0 [] : TokenState 1 Unit).log <+: ts'.log) ∧
    pushRun (stepCountSystem 4) 0 [] 3 = pushRun (stepCountCapSystem 4 3) 0 [] 3 ∧
    pushExec (stepCountSystem 4) 0 [] 3 = pushExec (stepCountCapSystem 4 3) 0 [] 3 ∧
    Game.advantage
      (pushExecGame (stepCountSystem 4) (constStepDriver [] 3) 0)
      (pushExecGame (stepCountCapSystem 4 3) (constStepDriver [] 3) 0) = 0 := by
  have hctrl : ∀ (log : List (Envelope 1 Unit)) (e : Envelope 1 Unit),
      log.length < 3 → (stepCountSystem 4).control log e = (stepCountCapSystem 4 3).control log e :=
    fun log _ hl => by simp [stepCountSystem, stepCountCapSystem, hl]
  obtain ⟨ts', s', ho', hlen', hmem⟩ :=
    exists_mem_support_stepCount_log_length 4 0 [] (f := 3) (by decide)
  obtain ⟨hpref, hlenLe, _, hcardLe⟩ :=
    mem_support_closeEval_runFrom_iterate_step (stepCountSystem 4) 0 3 hmem
  have hind := pushExecGame_indistinguishableWithin_of_control_agree
    (stepCountSystem 4) (stepCountCapSystem 4 3) 3 rfl (fun _ => rfl) hctrl
  have hadv0 : Game.advantage
      (pushExecGame (stepCountSystem 4) (constStepDriver [] 3) 0)
      (pushExecGame (stepCountCapSystem 4 3) (constStepDriver [] 3) 0) ≤ 0 :=
    hind 0 () (constStepDriver [] 3) (constStepDriver_withinSteps [] le_rfl 0)
  exact ⟨step_eq_of_initial_control rfl rfl,
    ⟨ts', s', ho', hlen', hmem, hlenLe, hcardLe, hpref⟩,
    pushRun_eq_of_control_agree (stepCountSystem 4) (stepCountCapSystem 4 3) 0 [] 3 rfl rfl hctrl,
    pushExec_eq_of_control_agree (stepCountSystem 4) (stepCountCapSystem 4 3) 0 [] 3 rfl rfl hctrl,
    le_antisymm hadv0 zero_le⟩

/-! ### 3. Multi-node closeness, single-node replacement, state simulation, and hybrid transfer -/

/-- `2`-node reactive machine that never halts (baseline). -/
private def silentTwoNode : ReactiveNode 2 Unit where
  State := Unit
  init := pure ()
  handle _ _ := pure (.yield, ())

/-- `2`-node reactive machine that halts with `true` with probability `1 / 8` per activation. -/
private def bernTwoNode7 : ReactiveNode 2 Unit where
  State := Unit
  init := pure ()
  handle _ _ := do
    let x ← ProbOracleComp.sample (ProbComp.unifFin 7)
    if x = 0 then return (.halt true, ()) else return (.yield, ())

/-- `2`-node push system with `bernTwoNode7` at both nodes (for non-reflexive `2`-hop hybrid). -/
private def bothBernTwoNodeSystem : PushSystem 2 Unit where
  node _ _ := bernTwoNode7
  initial := 0
  control _ _ := true

/-- `2`-node push system with `bernTwoNode7` at node `0` and `silentTwoNode` at node `1`. -/
private def approxTwoNodeSystem : PushSystem 2 Unit where
  node _
    | 0 => bernTwoNode7
    | 1 => silentTwoNode
  initial := 0
  control _ _ := true

/-- `2`-node push system with `silentTwoNode` at both nodes. -/
private def idealTwoNodeSystem : PushSystem 2 Unit where
  node _ _ := silentTwoNode
  initial := 0
  control _ _ := true

/-- State-tagged copy of `neverHaltNode` carrying an extra `Bool` bit (`rep := Prod.snd`). -/
private def taggedNeverHaltNode : ReactiveNode 1 Unit where
  State := Bool × Unit
  init := pure (false, ())
  handle _ s := pure (.yield, (!s.1, ()))

private def taggedNeverHaltSystem : PushSystem 1 Unit where
  node _ _ := taggedNeverHaltNode
  initial := 0
  control _ _ := true

private def liftOutcome : Outcome 1 Unit → Outcome 2 Unit
  | .halt b => .halt b
  | .yield => .yield
  | .write _ p m => .write 0 p m

private theorem closeTo_bernTwoNode7_silentTwoNode (d : Delivery 2 Unit) (s : Unit) :
    CloseTo
      ((Machine.closeEval ((bernTwoNode7.handle d).run s)).map (Prod.map _root_.id _root_.id))
      (Machine.closeEval ((silentTwoNode.handle d).run s))
      (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) := by
  cases s
  have h1 : Machine.closeEval ((bernTwoNode7.handle d).run ()) =
      (Machine.closeEval (((bernoulliHaltNode 7).handle .resume).run ())).map
        (Prod.map liftOutcome _root_.id) := by
    simp only [bernTwoNode7, bernoulliHaltNode, StateT.run, Machine.closeEval,
      Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : x = 0 <;>
      simp [hx, liftOutcome, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  have h2 : Machine.closeEval ((silentTwoNode.handle d).run ()) =
      (Machine.closeEval ((neverHaltNode.handle .resume).run ())).map
        (Prod.map liftOutcome _root_.id) := by
    simp [silentTwoNode, neverHaltNode, liftOutcome, StateT.run, Machine.closeEval,
      Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
  have hbase := (closeTo_bernoulliHaltNode_neverHalt 7 .resume ()).map
    (Prod.map liftOutcome _root_.id)
  rw [Prod.map_id, PMF.map_id] at hbase ⊢
  convert hbase using 1
  · rfl
  · exact heq_of_eq h1
  · exact heq_of_eq h2
  · congr 1; norm_num

private def approxTwoUnitState : (SSP.parFin (approxTwoNodeSystem.node 0)).State
  | 0 => ()
  | 1 => ()

private def twoNodeRep (j : Fin 2) :
    (approxTwoNodeSystem.node 0 j).State → (idealTwoNodeSystem.node 0 j).State :=
  match j with
  | 0 => _root_.id
  | 1 => _root_.id

/-- Concrete `< 1` bounds (`3 / 8 < 1` and non-reflexive `2`-hop `3 / 4 < 1`) exercising per-node
closeness, single-node replacement, `parFin` init/handle/iterate closeness, exact state simulation
over arbitrary `Resource := Bool × ℕ`, and `Game.IndistinguishableWithin.hybrid`. -/
private theorem test_closeness_replaceNode_represent_and_hybrid :
    let eps8 : ℝ≥0 := (1 : ℝ≥0) / 8
    CloseTo
      ((SSP.parFin (approxTwoNodeSystem.node 0)).init.eval.map fun s j => twoNodeRep j (s j))
      (SSP.parFin (idealTwoNodeSystem.node 0)).init.eval 0 ∧
    CloseTo
      ((Machine.closeEval
        (((SSP.parFin (approxTwoNodeSystem.node 0)).handle (0, .resume)).run
          approxTwoUnitState)).map (Prod.map _root_.id fun st j => twoNodeRep j (st j)))
      (Machine.closeEval
        (((SSP.parFin (idealTwoNodeSystem.node 0)).handle (0, .resume)).run
          fun j => twoNodeRep j (approxTwoUnitState j)))
      (eps8 : ℝ≥0∞) ∧
    CloseTo
      ((Machine.closeEval
        ((SSP.parFin (approxTwoNodeSystem.node 0)).runFrom
          (OracleComp.iterate 3 (step approxTwoNodeSystem) (TokenState.initialFor 0 []))
          approxTwoUnitState)).map (Prod.map _root_.id fun st j => twoNodeRep j (st j)))
      (Machine.closeEval
        ((SSP.parFin (idealTwoNodeSystem.node 0)).runFrom
          (OracleComp.iterate 3 (step idealTwoNodeSystem) (TokenState.initialFor 0 []))
          fun j => twoNodeRep j (approxTwoUnitState j)))
      (3 * (eps8 : ℝ≥0∞)) ∧
    CloseTo (pushRun bothBernTwoNodeSystem 0 [] 3).eval (pushRun idealTwoNodeSystem 0 [] 3).eval
      (3 * (eps8 : ℝ≥0∞)) ∧
    CloseTo (pushExec bothBernTwoNodeSystem 0 [] 3).eval (pushExec idealTwoNodeSystem 0 [] 3).eval
      (3 * (eps8 : ℝ≥0∞)) ∧
    CloseTo (pushRun approxTwoNodeSystem 0 [] 3).eval (pushRun idealTwoNodeSystem 0 [] 3).eval
      (3 * (eps8 : ℝ≥0∞)) ∧
    CloseTo (pushExec approxTwoNodeSystem 0 [] 3).eval (pushExec idealTwoNodeSystem 0 [] 3).eval
      (3 * (eps8 : ℝ≥0∞)) ∧
    Game.advantage
      (pushExecGame approxTwoNodeSystem (constStepDriver [] 3) 0)
      (pushExecGame idealTwoNodeSystem (constStepDriver [] 3) 0) ≤ 3 / 8 ∧
    (pushRun taggedNeverHaltSystem 0 [] 4).eval = (pushRun neverHaltSystem 0 [] 4).eval ∧
    (pushExec taggedNeverHaltSystem 0 [] 4).eval = (pushExec neverHaltSystem 0 [] 4).eval ∧
    Game.advantage
      (pushExecGame taggedNeverHaltSystem (constStepDriver [] 4) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 4) 0) = 0 ∧
    Game.advantage
      (pushExecGame bothBernTwoNodeSystem (constStepDriver [] 3) 0)
      (pushExecGame idealTwoNodeSystem (constStepDriver [] 3) 0) ≤ 3 / 4 := by
  dsimp only
  have hinitPure : CloseTo ((pure () : ProbComp Unit).eval.map _root_.id)
      (pure () : ProbComp Unit).eval 0 := by
    simpa only [PMF.map_id] using CloseTo.refl _
  have hinitAll : ∀ j : Fin 2,
      CloseTo ((approxTwoNodeSystem.node 0 j).init.eval.map (twoNodeRep j))
        (idealTwoNodeSystem.node 0 j).init.eval 0 := fun j => by
    fin_cases j <;> exact hinitPure
  have hinitBoth : ∀ j : Fin 2,
      CloseTo ((bothBernTwoNodeSystem.node 0 j).init.eval.map _root_.id)
        (idealTwoNodeSystem.node 0 j).init.eval 0 := fun _ => hinitPure
  have hstepAll : ∀ (j : Fin 2) d s,
      CloseTo
        ((Machine.closeEval (((approxTwoNodeSystem.node 0 j).handle d).run s)).map
          (Prod.map _root_.id (twoNodeRep j)))
        (Machine.closeEval (((idealTwoNodeSystem.node 0 j).handle d).run (twoNodeRep j s)))
        (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) := fun j d s => by
    fin_cases j
    · exact closeTo_bernTwoNode7_silentTwoNode d s
    · change CloseTo
        ((Machine.closeEval ((silentTwoNode.handle d).run s)).map (Prod.map _root_.id _root_.id))
        (Machine.closeEval ((silentTwoNode.handle d).run s)) (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞)
      simpa only [Prod.map_id, PMF.map_id] using (CloseTo.refl _).mono zero_le
  have hstepBoth : ∀ (j : Fin 2) d s,
      CloseTo
        ((Machine.closeEval (((bothBernTwoNodeSystem.node 0 j).handle d).run s)).map
          (Prod.map _root_.id _root_.id))
        (Machine.closeEval (((idealTwoNodeSystem.node 0 j).handle d).run s))
        (((1 : ℝ≥0) / 8 : ℝ≥0) : ℝ≥0∞) := fun _ d s => closeTo_bernTwoNode7_silentTwoNode d s
  have hother0 : ∀ j : Fin 2, j ≠ 0 → approxTwoNodeSystem.node 0 j = idealTwoNodeSystem.node 0 j :=
    fun j hj => by fin_cases j <;> simp_all [approxTwoNodeSystem, idealTwoNodeSystem]
  have hother1 : ∀ j : Fin 2, j ≠ 1 →
      bothBernTwoNodeSystem.node 0 j = approxTwoNodeSystem.node 0 j :=
    fun j hj => by fin_cases j <;> simp_all [bothBernTwoNodeSystem, approxTwoNodeSystem]
  have hparInit := closeTo_eval_parFin_init (approxTwoNodeSystem.node 0)
    (idealTwoNodeSystem.node 0) twoNodeRep (δ := fun _ => 0) hinitAll
  have hparHandle := closeTo_closeEval_parFin_handle (approxTwoNodeSystem.node 0)
    (idealTwoNodeSystem.node 0) twoNodeRep hstepAll (0, .resume) approxTwoUnitState
  have hrunClose := closeTo_closeEval_runFrom_iterate_step approxTwoNodeSystem idealTwoNodeSystem
    0 3 rfl rfl twoNodeRep hstepAll (TokenState.initialFor 0 []) approxTwoUnitState
  have hpushRunBoth := closeTo_eval_pushRun bothBernTwoNodeSystem idealTwoNodeSystem 0 [] 3
    rfl rfl (fun _ => _root_.id) (δ := fun _ => 0) hinitBoth hstepBoth
  have hpushExecBoth := closeTo_eval_pushExec bothBernTwoNodeSystem idealTwoNodeSystem 0 [] 3
    rfl rfl (fun _ => _root_.id) (δ := fun _ => 0) hinitBoth hstepBoth
  have hrepRun := closeTo_eval_pushRun_replaceNode approxTwoNodeSystem idealTwoNodeSystem 0 [] 3 0
    rfl rfl hother0 _root_.id hinitPure closeTo_bernTwoNode7_silentTwoNode
  have hrepExec := closeTo_eval_pushExec_replaceNode approxTwoNodeSystem idealTwoNodeSystem 0 [] 3 0
    rfl rfl hother0 _root_.id hinitPure closeTo_bernTwoNode7_silentTwoNode
  have hgameHop0 := pushExecGame_indistinguishableWithin_replaceNode bothBernTwoNodeSystem
    approxTwoNodeSystem 1 rfl rfl (fun _ => hother1) (fun _ => _root_.id) (δ := fun _ => 0)
    (ε := fun _ => 1 / 8) (fun _ => hinitPure) (fun _ => closeTo_bernTwoNode7_silentTwoNode)
  have hgameHop1 := pushExecGame_indistinguishableWithin_of_closeTo approxTwoNodeSystem
    idealTwoNodeSystem rfl rfl (fun _ => twoNodeRep) (δ := fun _ _ => 0) (ε := fun _ => 1 / 8)
    (fun _ => hinitAll) (fun _ => hstepAll)
  have hrepInit : ∀ j : Fin 1,
      (taggedNeverHaltSystem.node 0 j).init.eval.map Prod.snd =
        (neverHaltSystem.node 0 j).init.eval := fun _ => by
    change ((pure (false, ()) : ProbComp (Bool × Unit)).eval).map Prod.snd =
      (pure () : ProbComp Unit).eval
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
  have hrepStep : ∀ (j : Fin 1) d s,
      (Machine.closeEval (((taggedNeverHaltSystem.node 0 j).handle d).run s)).map
        (Prod.map _root_.id Prod.snd) =
        Machine.closeEval (((neverHaltSystem.node 0 j).handle d).run s.2) := fun _ d s => by
    simp only [taggedNeverHaltSystem, taggedNeverHaltNode, neverHaltSystem, neverHaltNode,
      StateT.run, Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have hsimGame := pushExecGame_indistinguishableWithin_zero_of_represent
    (Resource := Bool × ℕ) taggedNeverHaltSystem neverHaltSystem rfl rfl
    (fun _ _ => Prod.snd) (fun _ => hrepInit) (fun _ => hrepStep)
    (fun κ r D => pushWithinSteps κ r.2 D)
  have hhyb := Game.IndistinguishableWithin.hybrid
    (fun i => pushExecGame (match i with
      | 0 => bothBernTwoNodeSystem
      | 1 => approxTwoNodeSystem
      | _ => idealTwoNodeSystem)) (fun _ => 2)
    (Within := pushWithinSteps) (stepErr := fun _ k _ => k * ((1 : ℝ≥0) / 8)) (by
      intro κ k i hi D hD
      interval_cases i
      · simpa using hgameHop0 κ k D hD
      · simpa using hgameHop1 κ k D hD)
  have hadvRep := hgameHop1 0 3 (constStepDriver [] 3) (constStepDriver_withinSteps [] le_rfl 0)
  have hadvHyb := hhyb 0 3 (constStepDriver [] 3) (constStepDriver_withinSteps [] le_rfl 0)
  have hadvSim := hsimGame 0 (true, 4) (constStepDriver [] 4)
    (constStepDriver_withinSteps [] le_rfl 0)
  have h38 : (∑ _j : Fin 2, (0 : ℝ≥0)) + (3 : ℕ) * ((1 : ℝ≥0) / 8) = 3 / 8 := by
    apply NNReal.coe_injective; simp only [Finset.sum_const_zero]; push_cast; norm_num
  have h34 : (∑ _i ∈ Finset.range 2, ((3 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 8)) = 3 / 4 := by
    apply NNReal.coe_injective; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast; norm_num
  refine ⟨by simpa only [Finset.sum_const_zero] using hparInit, hparHandle, hrunClose,
    by simpa only [Finset.sum_const_zero, zero_add, Nat.cast_ofNat] using hpushRunBoth,
    by simpa only [Finset.sum_const_zero, zero_add, Nat.cast_ofNat] using hpushExecBoth,
    by simpa only [zero_add, Nat.cast_ofNat] using hrepRun,
    by simpa only [zero_add, Nat.cast_ofNat] using hrepExec,
    hadvRep.trans_eq h38,
    eval_pushRun_eq_of_represent taggedNeverHaltSystem neverHaltSystem 0 [] 4 rfl rfl
      (fun _ => Prod.snd) hrepInit hrepStep,
    eval_pushExec_eq_of_represent taggedNeverHaltSystem neverHaltSystem 0 [] 4 rfl rfl
      (fun _ => Prod.snd) hrepInit hrepStep,
    le_antisymm hadvSim zero_le,
    hadvHyb.trans_eq h34⟩

/-! ### 4. One-sided `Game.SuccWithin` (`pushRunWinGame`) and step-budget monotonicity -/

/-- One-sided winning predicate testing whether `pushRun` halted with `some true`. -/
private def haltedTrueWin : ℕ → List Bool → ℕ → Option Bool → Bool :=
  fun _ _ _ out => out == some true

/-- Genuine `< 1` `Game.SuccWithin` bound (`3 / 8 < 1` for `bernoulliHaltSystem 7` at `3` steps),
plus `pushRunWinGame_constStepDriver`, `pushRunWinGame_succWithin_zero_of_represent`, and
`pushWithinSteps_mono`. -/
private theorem test_succWithin_and_monotonicity :
    Game.succProbability (pushRunWinGame (bernoulliHaltSystem 7) haltedTrueWin
      (constStepDriver [] 3) 0) ≤ 3 / 8 ∧
    pushRunWinGame neverHaltSystem haltedTrueWin (constStepDriver [] 3) 0 = PMF.pure false ∧
    Game.succProbability (pushRunWinGame taggedNeverHaltSystem haltedTrueWin
      (constStepDriver [] 3) 0) = 0 ∧
    Game.advantage
      (pushExecGame (bernoulliHaltSystem 7) (constStepDriver [] 2) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 2) 0) ≤ 3 / 8 ∧
    Game.succProbability (pushRunWinGame (bernoulliHaltSystem 7) haltedTrueWin
      (constStepDriver [] 2) 0) ≤ 3 / 8 := by
  have hzeroSucc : Game.SuccWithin (pushRunWinGame neverHaltSystem haltedTrueWin)
      pushWithinSteps (fun _ _ => 0) := by
    intro κ k D _
    have hEq : pushRunWinGame neverHaltSystem haltedTrueWin D κ = PMF.pure false := by
      rw [pushRunWinGame, ProbComp.eval_bind]
      have hconst : (fun p : List Bool × ℕ =>
          (haltedTrueWin κ p.1 p.2 <$> pushRun neverHaltSystem κ p.1 p.2).eval) =
          fun _ => PMF.pure false := funext fun p => by
        rw [ProbComp.eval_map, eval_pushRun_neverHalt, PMF.pure_map]; rfl
      rw [hconst, PMF.bind_const]
    rw [hEq]; simp [Game.succProbability]
  have hbernSucc := pushRunWinGame_succWithin_of_closeTo (bernoulliHaltSystem 7) neverHaltSystem
    haltedTrueWin rfl rfl (fun _ _ => _root_.id) (δ := fun _ _ => 0) (ε := fun _ => 1 / (7 + 1))
    (fun _ _ => by
      change CloseTo ((pure () : ProbComp Unit).eval.map _root_.id) (pure () : ProbComp Unit).eval 0
      simpa only [PMF.map_id] using CloseTo.refl _)
    (fun _ _ d s => closeTo_bernoulliHaltNode_neverHalt 7 d s) hzeroSucc
  have hrepInit : ∀ κ (j : Fin 1),
      (taggedNeverHaltSystem.node κ j).init.eval.map Prod.snd =
        (neverHaltSystem.node κ j).init.eval := fun _ _ => by
    change ((pure (false, ()) : ProbComp (Bool × Unit)).eval).map Prod.snd =
      (pure () : ProbComp Unit).eval
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
  have hrepStep : ∀ κ (j : Fin 1) d s,
      (Machine.closeEval (((taggedNeverHaltSystem.node κ j).handle d).run s)).map
        (Prod.map _root_.id Prod.snd) =
        Machine.closeEval (((neverHaltSystem.node κ j).handle d).run s.2) := fun _ _ d s => by
    simp only [taggedNeverHaltSystem, taggedNeverHaltNode, neverHaltSystem, neverHaltNode,
      StateT.run, Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  have htaggedSucc := (pushRunWinGame_succWithin_zero_of_represent taggedNeverHaltSystem
    neverHaltSystem haltedTrueWin rfl rfl (fun _ _ => Prod.snd) hrepInit hrepStep
    pushWithinSteps (fun _ _ => 0)).mpr hzeroSucc
  have hwinConst : pushRunWinGame neverHaltSystem haltedTrueWin (constStepDriver [] 3) 0 =
      PMF.pure false := by
    rw [pushRunWinGame_constStepDriver, eval_pushRun_neverHalt, PMF.pure_map]; rfl
  have hsub2 : pushWithinSteps 0 3 (constStepDriver [] 2) :=
    pushWithinSteps_mono (k₁ := 2) (k₂ := 3) (by decide) (constStepDriver_withinSteps [] le_rfl 0)
  have hnumSucc : (0 : ℝ≥0) + (∑ _j : Fin 1, (0 : ℝ≥0)) +
      ((3 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / (7 + 1)) = 3 / 8 := by
    apply NNReal.coe_injective; simp only [Finset.sum_const_zero]; push_cast; norm_num
  have hnumInd : ((3 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / ((7 : ℕ) + 1)) = 3 / 8 := by
    apply NNReal.coe_injective; push_cast; norm_num
  exact ⟨(hbernSucc 0 3 (constStepDriver [] 3)
      (constStepDriver_withinSteps [] le_rfl 0)).trans_eq hnumSucc,
    hwinConst,
    le_antisymm (htaggedSucc 0 3 _ (constStepDriver_withinSteps [] le_rfl 0)) zero_le,
    (indistinguishableWithin_bernoulliHalt_neverHalt 7 0 3 (constStepDriver [] 2) hsub2).trans_eq
      hnumInd,
    (hbernSucc 0 3 (constStepDriver [] 2) hsub2).trans_eq hnumSucc⟩

/-! ### 5. Minimal-step `4` vs `3` sharpness and direct `not_of_lt` refutation -/

/-- Exact `4`-step vs `3`-step threshold separation: `0` advantage at `≤ 3` steps and exact
`advantage = 1` at `4` steps, directly refuting `99 / 100` via
`Game.IndistinguishableWithin.not_of_lt`. -/
private theorem test_stepCount_threshold_sharpness :
    (pushRun (stepCountSystem 4) 0 [] 3).eval = PMF.pure none ∧
    (pushExec (stepCountSystem 4) 0 [] 3).eval = PMF.pure false ∧
    (pushRun (stepCountSystem 4) 0 [] 4).eval = PMF.pure (some true) ∧
    (pushExec (stepCountSystem 4) 0 [] 4).eval = PMF.pure true ∧
    Game.advantage
      (pushExecGame (stepCountSystem 4) (constStepDriver [] 3) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 3) 0) = 0 ∧
    Game.advantage
      (pushExecGame (stepCountSystem 4) (constStepDriver [] 4) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 4) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin (pushExecGame (stepCountSystem 4))
        (pushExecGame neverHaltSystem) pushWithinSteps (fun _ _ => (99 : ℝ≥0) / 100) := by
  have hind3 := indistinguishableWithin_stepCount_neverHalt 4 0 () (constStepDriver [] 3)
    (constStepDriver_withinSteps [] le_rfl 0)
  have hadv4 := advantage_stepCount_neverHalt_eq_one (k := 4) (by decide) [] 0
  refine ⟨eval_pushRun_stepCount_of_lt 4 0 [] (by decide),
    eval_pushExec_stepCount_of_lt 4 0 [] (by decide),
    eval_pushRun_stepCount_of_ge (by decide) 0 [] le_rfl,
    eval_pushExec_stepCount_of_ge (by decide) 0 [] le_rfl,
    le_antisymm hind3 zero_le,
    hadv4,
    Game.IndistinguishableWithin.not_of_lt (n := 0) (r := 4) (constStepDriver [] 4)
      (constStepDriver_withinSteps [] le_rfl 0) (by rw [hadv4]; norm_num)⟩

/-! ### 6. Per-step `k * ε` & exact `1 - (d / (d + 1)) ^ f` error sharpness -/

/-- Exact `d = 3` (`ε = 1 / 4`) per-step error sharpness: `1 * (1 / 4)` attained with equality at
`f = 1`, exact `37 / 64 > 1 / 4` at `f = 3` (inside the `< 1` regime `3 / 4 < 1`), refuting any
step-independent `1 / 4` bound via direct `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem test_bernoulliHalt_per_step_sharpness :
    CloseTo (Machine.closeEval (((bernoulliHaltNode 3).handle .resume).run ()))
      (Machine.closeEval ((neverHaltNode.handle .resume).run ())) (((1 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) ∧
    (pushRun (bernoulliHaltSystem 3) 0 [] 3).eval none = (27 : ℝ≥0∞) / 64 ∧
    (pushExec (bernoulliHaltSystem 3) 0 [] 3).eval true = 1 - (27 : ℝ≥0∞) / 64 ∧
    Game.advantage
      (pushExecGame (bernoulliHaltSystem 3) (constStepDriver [] 1) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 1) 0) = 1 / 4 ∧
    Game.advantage
      (pushExecGame (bernoulliHaltSystem 3) (constStepDriver [] 3) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 3) 0) = 37 / 64 ∧
    Game.advantage
      (pushExecGame (bernoulliHaltSystem 3) (constStepDriver [] 3) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 3) 0) ≤ 3 / 4 ∧
    (pushExecGame neverHaltSystem (constStepDriver [] 3) 0 = PMF.pure false) ∧
    ¬ Game.IndistinguishableWithin (pushExecGame (bernoulliHaltSystem 3))
        (pushExecGame neverHaltSystem) pushWithinSteps (fun _ _ => (1 : ℝ≥0) / 4) := by
  have hstep3 : CloseTo (Machine.closeEval (((bernoulliHaltNode 3).handle .resume).run ()))
      (Machine.closeEval ((neverHaltNode.handle .resume).run ()))
      (((1 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) := by
    have h := closeTo_bernoulliHaltNode_neverHalt 3 .resume ()
    simpa only [Prod.map_id, PMF.map_id] using h.mono (ENNReal.coe_le_coe.mpr (by
      apply NNReal.coe_le_coe.mp; push_cast; norm_num))
  have hnone := eval_pushRun_bernoulliHalt_none 3 0 [] 3
  have htrue := eval_pushExec_bernoulliHalt_true 3 0 [] 3
  have hpowNN : (((3 : ℝ≥0) / (3 + 1 : ℝ≥0)) ^ 3) = (27 : ℝ≥0) / 64 := by
    apply NNReal.coe_injective; push_cast; norm_num
  have hpow : (((3 : ℕ) : ℝ≥0∞) / ((3 + 1 : ℕ) : ℝ≥0∞)) ^ 3 = (27 : ℝ≥0∞) / 64 := by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hpowNN
    simpa only [ENNReal.coe_pow, ENNReal.coe_div (by positivity : (3 + 1 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by positivity : (64 : ℝ≥0) ≠ 0), ENNReal.coe_add, ENNReal.coe_natCast,
      ENNReal.coe_ofNat, ENNReal.coe_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h
  have hadv1 : Game.advantage
      (pushExecGame (bernoulliHaltSystem 3) (constStepDriver [] 1) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 1) 0) = 1 / 4 := by
    rw [advantage_bernoulliHalt_neverHalt_eq]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by apply NNReal.coe_le_coe.mp; push_cast; norm_num)]
    push_cast; norm_num
  have hadv3 : Game.advantage
      (pushExecGame (bernoulliHaltSystem 3) (constStepDriver [] 3) 0)
      (pushExecGame neverHaltSystem (constStepDriver [] 3) 0) = 37 / 64 := by
    rw [advantage_bernoulliHalt_neverHalt_eq]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by apply NNReal.coe_le_coe.mp; push_cast; norm_num)]
    push_cast; norm_num
  have hupper3 := indistinguishableWithin_bernoulliHalt_neverHalt 3 0 3
    (constStepDriver [] 3) (constStepDriver_withinSteps [] le_rfl 0)
  have h34 : ((3 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / ((3 : ℕ) + 1)) = 3 / 4 := by
    apply NNReal.coe_injective; push_cast; norm_num
  have hnever : pushExecGame neverHaltSystem (constStepDriver [] 3) 0 = PMF.pure false := by
    rw [pushExecGame_constStepDriver, eval_pushExec_neverHalt]
  refine ⟨hstep3, by rw [hnone, hpow], by rw [htrue, hpow], hadv1, hadv3,
    hupper3.trans_eq h34, hnever,
    Game.IndistinguishableWithin.not_of_lt (n := 0) (r := 3) (constStepDriver [] 3)
      (constStepDriver_withinSteps [] le_rfl 0) (by rw [hadv3]; norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcPushExecution
