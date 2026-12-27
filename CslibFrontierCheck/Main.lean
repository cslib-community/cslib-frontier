/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

import CslibFrontierCheck.BFS
import CslibFrontierCheck.Witness
import CslibFrontierCheck.Benchmarks.ThreePhaseCommit
import CslibFrontierCheck.Benchmarks.Bakery
import CslibFrontierCheck.Benchmarks.Progress

/-!
# Native CLI runner `cslib-frontier-check`

Runs the `CslibFrontierCheck` explicit-state BFS and iterative Tarjan/Streett liveness
benchmark suites as compiled native code. Imports only pure `Init`/`Std.Data.Hash{Map,Set}`
runtime modules (never `CslibFrontierCheck.Commands`, `CslibFrontierCheck.Benchmarks.Conformance`,
`CslibFrontier`, `Mathlib`, or `Lean`), so the compiled executable does not link `libLean`.

## Main definitions

* `main`: CLI entrypoint supporting `--all`, `--scale`, `--traces`, `--witness`,
  `--only <3pc|bakery|progress|guards>`, and `--help`. Exits `0` when every executed case
  matches its expected verdict (and every extracted witness validates), `1` on mismatch,
  and `2` on invalid CLI arguments.
-/

open CslibFrontierCheck
open CslibFrontierCheck.Benchmarks

private structure CliOptions where
  runScale : Bool := false
  showTraces : Bool := false
  showWitness : Bool := false
  only : Option String := none
  help : Bool := false

private def parseArgs : List String → CliOptions → Except String CliOptions
  | [], opts => .ok opts
  | "--all" :: rest, opts =>
    parseArgs rest { opts with runScale := true, showTraces := true, showWitness := true }
  | "--scale" :: rest, opts => parseArgs rest { opts with runScale := true }
  | "--traces" :: rest, opts => parseArgs rest { opts with showTraces := true }
  | "--witness" :: rest, opts => parseArgs rest { opts with showWitness := true }
  | "--help" :: rest, opts | "-h" :: rest, opts => parseArgs rest { opts with help := true }
  | "--only" :: tag :: rest, opts =>
    if tag ∈ ["3pc", "bakery", "progress", "guards"] then
      parseArgs rest { opts with only := some tag }
    else
      .error s!"unknown --only suite '{tag}' (expected 3pc, bakery, progress, or guards)"
  | ["--only"], _ => .error "missing suite name after --only"
  | arg :: _, _ => .error s!"unknown argument '{arg}'"

private inductive Expected where
  | pass
  | inv (name : String)
  | act (name : String)
  | deadlock
  | live (name : String) (isStutter : Bool)
  | budget
  | configError

private def Expected.matches {σ Act : Type} (exp : Expected) (v : CheckVerdict σ Act) : Bool :=
  match exp, v with
  | .pass, .ok => true
  | .inv n, .invariantViolation m _ => n == m
  | .act n, .actionViolation m _ => n == m
  | .deadlock, .deadlock _ => true
  | .live n st, .livenessLasso m _ _ _ st' verified => n == m && st == st' && verified
  | .budget, .budgetExceeded => true
  | .configError, .configError _ => true
  | _, _ => false

private def checkWitnessValid {σ Act : Type} [BEq σ] [BEq Act]
    (E : ExecSpec σ Act) (cfg : CheckConfig σ Act) (v : CheckVerdict σ Act) : Bool :=
  match v with
  | .ok | .budgetExceeded | .configError _ => true
  | _ =>
    match v.toWitness? with
    | none => false
    | some (.trace _ tw) => tw.valid E
    | some (.lasso propName lw) =>
      match cfg.liveness.find? (fun p => p.name == propName) with
      | some prop => lw.valid E prop
      | none => false

private def runCase {σ Act : Type} [BEq σ] [Hashable σ] [BEq Act] [Repr Act]
    (opts : CliOptions) (actType : String) (name : String) (exp : Expected)
    (E : ExecSpec σ Act) (cfg : CheckConfig σ Act) (printDetail : Bool := true) :
    IO (Nat × Nat) := do
  let res ← checkSpec E cfg
  let showTr := opts.showTraces && printDetail
  IO.println (formatResult name E res showTr)
  let wOk := checkWitnessValid E cfg res.verdict
  if opts.showWitness && printDetail then
    if let some w := res.verdict.toWitness? then
      IO.println (formatWitnessSnippet s!"witness_{name}" w actType)
  let ok := exp.matches res.verdict && wOk
  if !ok then
    IO.eprintln s!"MISMATCH on {name}: got {res.verdict.tag}, witnessValid={wOk}"
  (← IO.getStdout).flush
  return (1, if ok then 0 else 1)

private def addCounts (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

private def run3PC (opts : CliOptions) : IO (Nat × Nat) := do
  IO.println "=== Suite: ThreePhaseCommit (3pc) ==="
  let ty := "CslibFrontierCheck.Benchmarks.ThreePhaseCommit.Action"
  let mut acc := (0, 0)
  let c3 := ThreePhaseCommit.Config.allYes 3
  let c3No := ThreePhaseCommit.Config.oneNo 3
  let c4 := ThreePhaseCommit.Config.allYes 4
  let c5 := ThreePhaseCommit.Config.allYes 5
  let mkSafe (c : ThreePhaseCommit.Config) (cap : Nat := 1024) :
      CheckConfig ThreePhaseCommit.State ThreePhaseCommit.Action := {
    invariants := ThreePhaseCommit.safetyInvs c
    actionProps := #[ThreePhaseCommit.decisionStableProp,
                     ThreePhaseCommit.refinesAbstractCommitProp]
    liveness := #[ThreePhaseCommit.survivorsDecideProp]
    isQuiescent := ThreePhaseCommit.allSurvivorsDecided
    initCapacity := cap
  }
  acc := addCounts acc (← runCase opts ty "3pc_safe_n3_all_yes" .pass
    (ThreePhaseCommit.mkExecSpec c3) (mkSafe c3))
  acc := addCounts acc (← runCase opts ty "3pc_safe_n3_one_no" .pass
    (ThreePhaseCommit.mkExecSpec c3No) (mkSafe c3No))
  acc := addCounts acc (← runCase opts ty "3pc_safe_n4_all_yes" .pass
    (ThreePhaseCommit.mkExecSpec c4) (mkSafe c4 8192))
  acc := addCounts acc (← runCase opts ty "3pc_safe_n5_all_yes" .pass
    (ThreePhaseCommit.mkExecSpec c5) (mkSafe c5 65536))
  let bugNoBarrier := { c3 with requireAllCommittable := false }
  acc := addCounts acc (← runCase opts ty "3pc_bug_skip_precommit_barrier_inv"
    (.inv "NoUncertainAndCommitted")
    (ThreePhaseCommit.mkExecSpec bugNoBarrier)
    { invariants := ThreePhaseCommit.safetyInvs bugNoBarrier
      isQuiescent := ThreePhaseCommit.allSurvivorsDecided })
  acc := addCounts acc (← runCase opts ty "3pc_bug_skip_precommit_barrier_ac1"
    (.inv "UniformAgreement")
    (ThreePhaseCommit.mkExecSpec bugNoBarrier)
    { invariants := #[("UniformAgreement", ThreePhaseCommit.uniformAgreement)]
      isQuiescent := ThreePhaseCommit.allSurvivorsDecided })
  acc := addCounts acc (← runCase opts ty "3pc_bug_skip_precommit_barrier_refine"
    (.act "RefinesAbstractCommit")
    (ThreePhaseCommit.mkExecSpec bugNoBarrier)
    { actionProps := #[ThreePhaseCommit.refinesAbstractCommitProp]
      isQuiescent := ThreePhaseCommit.allSurvivorsDecided } false)
  let bugAbortPre := { c3 with backupRespectsPreCommit := false }
  acc := addCounts acc (← runCase opts ty "3pc_bug_backup_aborts_precommit"
    (.inv "UniformAgreement")
    (ThreePhaseCommit.mkExecSpec bugAbortPre)
    { invariants := #[("UniformAgreement", ThreePhaseCommit.uniformAgreement)]
      isQuiescent := ThreePhaseCommit.allSurvivorsDecided })
  let bugSkipRePre := { c3 with backupRePreCommits := false }
  acc := addCounts acc (← runCase opts ty "3pc_bug_backup_skips_reprecommit"
    (.inv "UniformAgreement")
    (ThreePhaseCommit.mkExecSpec bugSkipRePre)
    { invariants := #[("UniformAgreement", ThreePhaseCommit.uniformAgreement)]
      isQuiescent := ThreePhaseCommit.allSurvivorsDecided })
  let bugNoAllYes := { c3No with requireAllYes := false }
  acc := addCounts acc (← runCase opts ty "3pc_bug_ignore_no_vote"
    (.inv "AbortValidity")
    (ThreePhaseCommit.mkExecSpec bugNoAllYes)
    { invariants := #[("AbortValidity", ThreePhaseCommit.abortValidity bugNoAllYes)]
      isQuiescent := ThreePhaseCommit.allSurvivorsDecided })
  let bugNoBackup1 := { c3 with allowBackup := false, maxCrashes := some 1 }
  acc := addCounts acc (← runCase opts ty "3pc_bug_no_backup_deadlock" .deadlock
    (ThreePhaseCommit.mkExecSpec bugNoBackup1)
    { checkDeadlock := true, isQuiescent := ThreePhaseCommit.allSurvivorsDecided })
  let bugNoBackup := { c3 with allowBackup := false }
  acc := addCounts acc (← runCase opts ty "3pc_bug_no_backup_stutter"
    (.live "SurvivorsDecide" true)
    (ThreePhaseCommit.mkExecSpec bugNoBackup)
    { checkDeadlock := false, liveness := #[ThreePhaseCommit.survivorsDecideProp] })
  if opts.runScale then
    let c6 := ThreePhaseCommit.Config.allYes 6
    acc := addCounts acc (← runCase opts ty "3pc_scale_n6_safety" .pass
      (ThreePhaseCommit.mkExecSpec c6)
      { invariants := ThreePhaseCommit.safetyInvs c6
        actionProps := #[ThreePhaseCommit.decisionStableProp,
                         ThreePhaseCommit.refinesAbstractCommitProp]
        isQuiescent := ThreePhaseCommit.allSurvivorsDecided
        initCapacity := 262144 } false)
    acc := addCounts acc (← runCase opts ty "3pc_scale_n6_liveness" .pass
      (ThreePhaseCommit.mkExecSpec c6) (mkSafe c6 262144) false)
    let c7 := ThreePhaseCommit.Config.allYes 7
    acc := addCounts acc (← runCase opts ty "3pc_scale_n7_safety" .pass
      (ThreePhaseCommit.mkExecSpec c7)
      { invariants := ThreePhaseCommit.safetyInvs c7
        isQuiescent := ThreePhaseCommit.allSurvivorsDecided
        maxStates := 3_000_000, initCapacity := 1048576 } false)
  return acc

private def runBakery (opts : CliOptions) : IO (Nat × Nat) := do
  IO.println "=== Suite: Bakery (bakery) ==="
  let ty := "CslibFrontierCheck.Benchmarks.Bakery.Action"
  let mut acc := (0, 0)
  let b2Safe : Bakery.Config := { numProcs := 2, maxTicket := 3, maxSafeRead := 2,
                                  safeReads := true, allowFail := true }
  acc := addCounts acc (← runCase opts ty "bakery_safe_n2_t3_saferead_fail" .pass
    (Bakery.mkExecSpec b2Safe)
    { invariants := Bakery.safetyInvs, checkDeadlock := false, initCapacity := 16384 })
  let b2Live : Bakery.Config := { numProcs := 2, maxSafeRead := 1, safeReads := true,
                                  maxEntries := some 3, allowFail := false }
  acc := addCounts acc (← runCase opts ty "bakery_safe_n2_e3_liveness_wf" .pass
    (Bakery.mkExecSpec b2Live)
    { invariants := Bakery.safetyInvs
      liveness := #[Bakery.starvationFreeProp 0, Bakery.starvationFreeProp 1]
      isQuiescent := Bakery.isQuiescent
      initCapacity := 16384 })
  let b2NoCh : Bakery.Config := { numProcs := 2, maxTicket := 2, safeReads := false,
                                  checkChoosing := false }
  acc := addCounts acc (← runCase opts ty "bakery_bug_skip_choosing_l2"
    (.inv "MutualExclusion")
    (Bakery.mkExecSpec b2NoCh)
    { invariants := #[("MutualExclusion", Bakery.mutualExclusion)], checkDeadlock := false })
  let b2NoTie : Bakery.Config := { numProcs := 2, maxTicket := 2, safeReads := false,
                                   tieBreakByPid := false }
  acc := addCounts acc (← runCase opts ty "bakery_bug_no_pid_tiebreak"
    (.inv "MutualExclusion")
    (Bakery.mkExecSpec b2NoTie)
    { invariants := #[("MutualExclusion", Bakery.mutualExclusion)], checkDeadlock := false })
  let b2Unfair0 : Bakery.Config := { numProcs := 2, maxSafeRead := 1, safeReads := false,
                                     maxEntries := some 2, fairProc0 := false }
  acc := addCounts acc (← runCase opts ty "bakery_bug_unfair_proc0_stutter"
    (.live "StarvationFree(0)" true)
    (Bakery.mkExecSpec b2Unfair0)
    { liveness := #[Bakery.starvationFreeProp 0], isQuiescent := Bakery.isQuiescent })
  let b2FailWf : Bakery.Config := { numProcs := 2, maxTicket := 2, safeReads := false,
                                    allowFail := true, failProc0 := false,
                                    fairProc0 := true, strongFairProc0 := false }
  acc := addCounts acc (← runCase opts ty "bakery_bug_unbounded_fail_wf"
    (.live "StarvationFree(0)" false)
    (Bakery.mkExecSpec b2FailWf)
    { liveness := #[Bakery.starvationFreeProp 0], checkDeadlock := false, initCapacity := 8192 })
  let b2FailSf : Bakery.Config := { b2FailWf with strongFairProc0 := true }
  acc := addCounts acc (← runCase opts ty "bakery_safe_unbounded_fail_sf" .pass
    (Bakery.mkExecSpec b2FailSf)
    { invariants := Bakery.safetyInvs
      liveness := #[Bakery.starvationFreeProp 0], checkDeadlock := false, initCapacity := 8192 })
  if opts.runScale then
    let b3Atomic : Bakery.Config := { numProcs := 3, maxTicket := 2, safeReads := false,
                                      allowFail := false }
    acc := addCounts acc (← runCase opts ty "bakery_scale_n3_t2_safety" .pass
      (Bakery.mkExecSpec b3Atomic)
      { invariants := Bakery.safetyInvs, checkDeadlock := false, initCapacity := 65536 } false)
    let b3SafeRead : Bakery.Config := { numProcs := 3, maxTicket := 3, maxSafeRead := 2,
                                        safeReads := true, allowFail := false }
    acc := addCounts acc (← runCase opts ty "bakery_scale_n3_t3_saferead" .pass
      (Bakery.mkExecSpec b3SafeRead)
      { invariants := Bakery.safetyInvs, checkDeadlock := false, initCapacity := 262144 } false)
    let b3Live : Bakery.Config := { numProcs := 3, safeReads := false, maxEntries := some 3 }
    acc := addCounts acc (← runCase opts ty "bakery_scale_n3_e3_liveness_wf" .pass
      (Bakery.mkExecSpec b3Live)
      { invariants := Bakery.safetyInvs
        liveness := #[Bakery.starvationFreeProp 0]
        isQuiescent := Bakery.isQuiescent
        initCapacity := 262144 } false)
  return acc

private def runProgress (opts : CliOptions) : IO (Nat × Nat) := do
  IO.println "=== Suite: Progress (RacingClaim & CASCounter) ==="
  let ty := "CslibFrontierCheck.Benchmarks.Progress.StepLabel"
  let mut acc := (0, 0)
  -- RacingClaim
  let rc1 : Progress.RacingClaim.Config := { numProcs := 1, fairMode := .wfAll }
  acc := addCounts acc (← runCase opts ty "rc_safe_n1_solo_wf" .pass
    (Progress.RacingClaim.mkExecSpec rc1)
    { invariants := #[("VerifyImpliesOwned", Progress.RacingClaim.verifyImpliesOwned)]
      liveness := #[Progress.RacingClaim.completesProp 0] })
  let rc2Wf : Progress.RacingClaim.Config := { numProcs := 2, fairMode := .wfAll }
  acc := addCounts acc (← runCase opts ty "rc_bug_n2_livelock_wf"
    (.live "SomeCompletes" false)
    (Progress.RacingClaim.mkExecSpec rc2Wf)
    { invariants := #[("VerifyImpliesOwned", Progress.RacingClaim.verifyImpliesOwned)]
      liveness := #[Progress.RacingClaim.someCompletesProp] })
  let rc2Sf : Progress.RacingClaim.Config := { numProcs := 2, fairMode := .wfAndSfWin0 }
  acc := addCounts acc (← runCase opts ty "rc_safe_n2_sf_win0" .pass
    (Progress.RacingClaim.mkExecSpec rc2Sf)
    { invariants := #[("VerifyImpliesOwned", Progress.RacingClaim.verifyImpliesOwned)]
      liveness := #[Progress.RacingClaim.completesProp 0] })
  let rc2Sub : Progress.RacingClaim.Config := { numProcs := 2, fairMode := .sfWin0NoWf0 }
  acc := addCounts acc (← runCase opts ty "rc_bug_n2_streett_surviving_subscc"
    (.live "Completes(0)" false)
    (Progress.RacingClaim.mkExecSpec rc2Sub)
    { liveness := #[Progress.RacingClaim.completesProp 0] })
  -- CASCounter (bounded)
  let casSafe : Progress.CASCounter.Config := { numProcs := 3, maxOps := 6, useCAS := true }
  acc := addCounts acc (← runCase opts ty "cas_safe_n3_ops6_bounded" .pass
    (Progress.CASCounter.mkExecSpec casSafe)
    { invariants := Progress.CASCounter.boundedInvs
      actionProps := #[Progress.CASCounter.counterMonotoneProp]
      liveness := #[Progress.CASCounter.waitFreeProp 0]
      isQuiescent := Progress.CASCounter.isQuiescent casSafe
      initCapacity := 16384 })
  let casBug : Progress.CASCounter.Config := { numProcs := 2, maxOps := 3, useCAS := false }
  acc := addCounts acc (← runCase opts ty "cas_bug_lost_update"
    (.inv "CounterEqualsCompletions")
    (Progress.CASCounter.mkExecSpec casBug)
    { invariants := #[("CounterEqualsCompletions", Progress.CASCounter.counterEqualsCompletions)]
      isQuiescent := Progress.CASCounter.isQuiescent casBug })
  acc := addCounts acc (← runCase opts ty "cas_bug_non_monotone"
    (.act "CounterMonotone")
    (Progress.CASCounter.mkExecSpec casBug)
    { actionProps := #[Progress.CASCounter.counterMonotoneProp]
      isQuiescent := Progress.CASCounter.isQuiescent casBug })
  -- CASCounter (modular cyclic quotient)
  let casModWf : Progress.CASCounter.Config :=
    { numProcs := 2, modulus? := some 2, fairMode := .wfAll }
  acc := addCounts acc (← runCase opts ty "cas_safe_mod2_lockfree_wf" .pass
    (Progress.CASCounter.mkExecSpec casModWf)
    { liveness := Progress.CASCounter.lockFreeProps 2 })
  acc := addCounts acc (← runCase opts ty "cas_bug_mod2_not_waitfree_wf"
    (.live "WaitFree(0)" false)
    (Progress.CASCounter.mkExecSpec casModWf)
    { liveness := #[Progress.CASCounter.waitFreeProp 0] })
  let casModSfExec : Progress.CASCounter.Config := { casModWf with fairMode := .sfExec0 }
  acc := addCounts acc (← runCase opts ty "cas_bug_mod2_not_waitfree_sf_exec0"
    (.live "WaitFree(0)" false)
    (Progress.CASCounter.mkExecSpec casModSfExec)
    { liveness := #[Progress.CASCounter.waitFreeProp 0] })
  let casModSfWin : Progress.CASCounter.Config := { casModWf with fairMode := .wfAndSfWin0 }
  acc := addCounts acc (← runCase opts ty "cas_safe_mod2_waitfree_sf_win0" .pass
    (Progress.CASCounter.mkExecSpec casModSfWin)
    { liveness := #[Progress.CASCounter.waitFreeProp 0] })
  if opts.runScale then
    let rc8Sf : Progress.RacingClaim.Config := { numProcs := 8, fairMode := .wfAndSfWin0 }
    acc := addCounts acc (← runCase opts ty "rc_scale_n8_sf_win0" .pass
      (Progress.RacingClaim.mkExecSpec rc8Sf)
      { invariants := #[("VerifyImpliesOwned", Progress.RacingClaim.verifyImpliesOwned)]
        liveness := #[Progress.RacingClaim.completesProp 0]
        initCapacity := 131072 } false)
    let rc9Sf : Progress.RacingClaim.Config := { numProcs := 9, fairMode := .wfAndSfWin0 }
    acc := addCounts acc (← runCase opts ty "rc_scale_n9_sf_win0" .pass
      (Progress.RacingClaim.mkExecSpec rc9Sf)
      { invariants := #[("VerifyImpliesOwned", Progress.RacingClaim.verifyImpliesOwned)]
        liveness := #[Progress.RacingClaim.completesProp 0]
        initCapacity := 524288 } false)
    let casScale : Progress.CASCounter.Config := { numProcs := 5, maxOps := 8, useCAS := true }
    acc := addCounts acc (← runCase opts ty "cas_scale_n5_ops8_safety" .pass
      (Progress.CASCounter.mkExecSpec casScale)
      { invariants := Progress.CASCounter.boundedInvs
        actionProps := #[Progress.CASCounter.counterMonotoneProp]
        isQuiescent := Progress.CASCounter.isQuiescent casScale
        initCapacity := 524288 } false)
  return acc

private def runGuards (opts : CliOptions) : IO (Nat × Nat) := do
  IO.println "=== Suite: Configuration & Budget Guards (guards) ==="
  let ty := "CslibFrontierCheck.Benchmarks.ThreePhaseCommit.Action"
  let c3 := ThreePhaseCommit.Config.allYes 3
  let base := ThreePhaseCommit.mkExecSpec c3
  let sym := { base with canon? := some id }
  let mut acc := (0, 0)
  acc := addCounts acc (← runCase opts ty "guard_canon_with_liveness" .configError sym
    { liveness := #[ThreePhaseCommit.survivorsDecideProp] } false)
  acc := addCounts acc (← runCase opts ty "guard_canon_with_action_prop" .configError sym
    { actionProps := #[ThreePhaseCommit.decisionStableProp] } false)
  acc := addCounts acc (← runCase opts ty "guard_maxdepth_with_liveness" .configError base
    { maxDepth := some 3, liveness := #[ThreePhaseCommit.survivorsDecideProp] } false)
  acc := addCounts acc (← runCase opts ty "guard_budget_exceeded" .budget base
    { maxStates := 5, isQuiescent := ThreePhaseCommit.allSurvivorsDecided } false)
  acc := addCounts acc (← runCase opts ty "guard_budget_zero_init" .budget base
    { maxStates := 0, isQuiescent := ThreePhaseCommit.allSurvivorsDecided } false)
  acc := addCounts acc (← runCase opts ty "guard_maxdepth_truncates_bug" .pass
    (ThreePhaseCommit.mkExecSpec { c3 with requireAllCommittable := false })
    { invariants := #[("UniformAgreement", ThreePhaseCommit.uniformAgreement)]
      maxDepth := some 3, isQuiescent := ThreePhaseCommit.allSurvivorsDecided } false)
  return acc

/-- Entrypoint for the native `cslib-frontier-check` benchmark runner. -/
public def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln s!"error: {msg}"
      IO.eprintln "usage: cslib-frontier-check [--all] [--scale] [--traces] [--witness] \
        [--only 3pc|bakery|progress|guards]"
      return 2
  if opts.help then
    IO.println "usage: cslib-frontier-check [--all] [--scale] [--traces] [--witness] \
      [--only 3pc|bakery|progress|guards]"
    return 0
  let want (tag : String) : Bool := match opts.only with | some t => t == tag | none => true
  let mut total := 0
  let mut failed := 0
  for (tag, runner) in [
    ("3pc", run3PC), ("bakery", runBakery), ("progress", runProgress), ("guards", runGuards)
  ] do
    if want tag then
      let (t, f) ← runner opts
      total := total + t
      failed := failed + f
  IO.println s!"=== Summary: {total - failed}/{total} passed, {failed} failed ==="
  return if failed == 0 then 0 else 1
