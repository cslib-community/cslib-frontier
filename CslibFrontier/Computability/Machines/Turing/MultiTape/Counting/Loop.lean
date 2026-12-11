/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Loop

/-!
# Occurrence-preserving counting loops

A halted body branch reaches the blank test. If it reaches the test early, padding the body
clock does not change the final occurrences when all following branches halt within their
own clock. The blank test itself introduces no choices.
-/

namespace Turing.MultiTapeCTM

open Cslib MultiTapeMachine MultiTapeMachine.RepeatUntilBlank MultiTapeTM

variable {k : ℕ} {Symbol State : Type} {input : List Symbol}

/-- The blank test adds one deterministic instruction to the body's nonblocking table. -/
public theorem Nonblocking.repeatUntilBlank (i : Fin k) {body : MultiTapeCTM k Symbol State}
    (hbody : body.Nonblocking) : Nonblocking (MultiTapeMachine.repeatUntilBlank i body) := by
  rintro (q | ⟨⟩) symbol work
  · simpa [MultiTapeMachine.repeatUntilBlank] using hbody q symbol work
  · simp [MultiTapeMachine.repeatUntilBlank]

private theorem runList_repeatUntilBlank_one (i : Fin k) (body : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (h : cfg.state ≠ none) :
    runList (MultiTapeMachine.repeatUntilBlank i body) 1 (cfg.mapState (handOver ())) =
      (body.runList 1 cfg).map (fun c => c.mapState (handOver ())) := by
  have hprogram := RepeatUntilBlank.runConfigFrom_one i body chooseOccurrence chooseOccurrence_map
    Empty.elim (Config.emptyOracleEquiv.symm cfg) h
  have himage := congrArg (List.map Config.tapes) <|
    congrArg (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))) hprogram
  simp only [OracleComp.interpret_map, interpret_runConfigFrom_eq_map_runList,
    List.map_eq_map, List.map_map, Function.comp_def] at himage
  change (runList (MultiTapeMachine.repeatUntilBlank i body) 1
    (cfg.mapState (handOver ()))).map id =
      (body.runList 1 cfg).map (fun c => c.mapState (handOver ())) at himage
  rwa [List.map_id] at himage

/-- Run one body phase and then the rest of the same loop. Padding an early body halt has
no effect when the remaining loop halts within its own bound. Distinct occurrences with
the same body endpoint still receive distinct continuations. -/
private theorem runList_repeatUntilBlank_add (i : Fin k) (body : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol State input) (fuel rest : ℕ)
    (hrest : ∀ result ∈ body.runList fuel cfg, ∀ final ∈
      runList (MultiTapeMachine.repeatUntilBlank i body) rest (result.mapState (handOver ())),
      final.Halted) :
    runList (MultiTapeMachine.repeatUntilBlank i body) (fuel + rest)
      (cfg.mapState (handOver ())) =
      (body.runList fuel cfg).flatMap (fun result =>
        runList (MultiTapeMachine.repeatUntilBlank i body) rest
          (result.mapState (handOver ()))) := by
  induction fuel generalizing cfg with
  | zero => simp
  | succ fuel ih =>
    by_cases h : cfg.state = none
    · have hbody : body.runList (fuel + 1) cfg = [cfg] := body.runList_halted h _
      rw [hbody, List.flatMap_singleton, Nat.add_comm (fuel + 1) rest]
      exact runList_add_of_halted _ rest _ _ (hrest cfg (by rw [hbody]; simp))
    · rw [show fuel + 1 + rest = 1 + (fuel + rest) by omega, runList_add,
        runList_repeatUntilBlank_one i body cfg h, List.flatMap_map,
        show fuel + 1 = 1 + fuel by omega, runList_add, List.flatMap_assoc]
      apply List.flatMap_congr
      intro next hnext
      exact ih next fun r hr => hrest r (by
        rw [show fuel + 1 = 1 + fuel by omega, runList_add]
        exact List.mem_flatMap.mpr ⟨next, hnext, hr⟩)

/-- At the blank test, the next instruction either halts in place or starts a fresh body
on the unchanged tapes. -/
public theorem runList_repeatUntilBlank_check (i : Fin k) (body : MultiTapeCTM k Symbol State)
    (cfg : Cfg k Symbol Unit input) (fuel : ℕ) :
    runList (MultiTapeMachine.repeatUntilBlank i body) (fuel + 1)
      (cfg.withState (some (.inr ()))) =
      if cfg.workTapeSymbols i = none then [cfg.withState none] else
        runList (MultiTapeMachine.repeatUntilBlank i body) fuel
          (cfg.withState (some (.inl body.initial))) := by
  have hactions : actions (MultiTapeMachine.repeatUntilBlank i body)
      (cfg.withState (some (.inr ()))) =
      [Turing.Action.idle ((cfg.workTapeSymbols i).map fun _ =>
        Sum.inl (β := Unit) body.initial)] := rfl
  rw [runList_succ _ _ _ _ rfl, hactions, List.flatMap_singleton, Turing.Action.apply_idle]
  cases cfg.workTapeSymbols i with
  | none =>
    simp only [Option.map_none, ite_true]
    exact runList_halted _ rfl _
  | some _ => rfl

/-- The mathematical list of endpoints after at most this many complete body rounds.
A blank test preserves the current occurrence for all remaining rounds. -/
@[expose] public def runRounds (i : Fin k) (body : MultiTapeCTM k Symbol State) (t : ℕ) :
    ℕ → Cfg k Symbol Unit input → List (Cfg k Symbol Unit input)
  | 0, c => [c]
  | n + 1, c =>
    if c.workTapeSymbols i = none then [c] else
      (body.runList t (c.withState (some body.initial))).flatMap fun result =>
        runRounds i body t n (result.withState none)

/-- Each endpoint of the guarded list execution satisfies the invariant for some
remaining-round count and has a blank continuation flag. -/
public theorem runRounds_terminal (i : Fin k)
    (body : MultiTapeCTM k Symbol State) (t : ℕ)
    (I : ℕ → Cfg k Symbol Unit input → Prop)
    (hzero : ∀ c, I 0 c → c.workTapeSymbols i = none)
    (hstep : ∀ n c, I (n + 1) c → c.workTapeSymbols i ≠ none →
      ∀ next ∈ body.runList t (c.withState (some body.initial)), I n (next.withState none))
    {n : ℕ} {c out : Cfg k Symbol Unit input} (h : I n c)
    (hm : out ∈ runRounds i body t n c) :
    (∃ remaining, I remaining out) ∧ out.workTapeSymbols i = none := by
  induction n generalizing c with
  | zero =>
    simp only [runRounds, List.mem_singleton] at hm
    subst out
    exact ⟨⟨0, h⟩, hzero c h⟩
  | succ n ih =>
    rw [runRounds] at hm
    split at hm
    · rename_i hblank
      simp only [List.mem_singleton] at hm
      subst out
      exact ⟨⟨n + 1, h⟩, hblank⟩
    · rename_i hlive
      obtain ⟨next, hn, hout⟩ := List.mem_flatMap.mp hm
      exact ih (hstep n c h hlive _ hn) hout

/-- A bounded number of guarded rounds, with a uniform body clock. The native run halts
within the sum of those clocks and the tests, with the exact list of endpoint occurrences. -/
public theorem haltsWithin_runList_repeatUntilBlank (i : Fin k)
    (body : MultiTapeCTM k Symbol State) (hnon : body.Nonblocking) (t : ℕ)
    (I : ℕ → Cfg k Symbol Unit input → Prop)
    (hzero : ∀ c, I 0 c → c.workTapeSymbols i = none)
    (hstep : ∀ n c, I (n + 1) c → c.workTapeSymbols i ≠ none →
      body.HaltsWithin t (c.withState (some body.initial)) ∧
        ∀ next ∈ body.runList t (c.withState (some body.initial)), I n (next.withState none))
    (n : ℕ) (cfg : Cfg k Symbol Unit input) (hcfg : I n cfg) :
    let loop := startAtCheck i body
    let start := cfg.withState (some loop.initial)
    HaltsWithin loop (n * (t + 1) + 1) start ∧
      runList loop (n * (t + 1) + 1) start =
        (runRounds i body t n cfg).map (fun c => c.withState none) := by
  let machine := MultiTapeMachine.repeatUntilBlank i body
  have hexact : ∀ n c, I n c →
      runList machine (n * (t + 1) + 1) (c.withState (some (.inr ()))) =
        (runRounds i body t n c).map (fun c => c.withState none) := by
    intro count
    induction count with
    | zero =>
      intro c hc
      rw [Nat.zero_mul]
      change runList machine (0 + 1) _ = [c.withState none]
      rw [runList_repeatUntilBlank_check, ite_eq_left (hzero c hc)]
    | succ m ih =>
      intro c hc
      rw [runList_repeatUntilBlank_check, runRounds]
      by_cases h : c.workTapeSymbols i = none
      · rw [ite_eq_left h, ite_eq_left h, List.map_singleton]
      · rw [ite_eq_right h, ite_eq_right h,
          show (m + 1) * (t + 1) = t + (m * (t + 1) + 1) by rw [Nat.add_mul]; omega]
        obtain ⟨hb, hvalid⟩ := hstep m c hc h
        let b := c.withState (some body.initial)
        have hcheck (r : Cfg k Symbol State input) (hr : r ∈ body.runList t b) :
            r.mapState (handOver ()) = (r.withState (none : Option Unit)).withState
              (some (.inr ())) := by
          have hh : r.state = none := hb.halted_of_mem_runList hr
          simp [Cfg.mapState, Cfg.withState, handOver, hh]
        have htail (r : Cfg k Symbol State input) (hr : r ∈ body.runList t b) :
            runList machine (m * (t + 1) + 1) (r.mapState (handOver ())) =
              (runRounds i body t m (r.withState none)).map (fun c => c.withState none) := by
          rw [hcheck r hr, ih _ (hvalid r hr)]
        change runList machine (t + (m * (t + 1) + 1)) (b.mapState (handOver ())) = _
        rw [runList_repeatUntilBlank_add]
        · rw [List.map_flatMap]
          exact List.flatMap_congr htail
        · intro r hr final hfinal
          rw [htail r hr] at hfinal
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hfinal
          rfl
  have hstart : runList (startAtCheck i body) (n * (t + 1) + 1)
      (cfg.withState (some (.inr ()))) = runList machine (n * (t + 1) + 1)
        (cfg.withState (some (.inr ()))) := by
    let c : Cfg k Symbol (State ⊕ Unit) input := cfg.withState (some (.inr ()))
    have hp := runConfigFrom_startAtCheck i body chooseOccurrence Empty.elim
      (n * (t + 1) + 1) (Config.emptyOracleEquiv.symm c)
    have hm := congrArg (List.map Config.tapes) <|
      congrArg (OracleComp.interpret (fun n => List.ofFn (id : Fin n → Fin n))) hp
    simp only [interpret_runConfigFrom_eq_map_runList, List.map_map] at hm
    change (runList (startAtCheck i body) _ c).map id = (runList machine _ c).map id at hm
    simpa only [List.map_id] using hm
  have hlist := hstart.trans (hexact n cfg hcfg)
  have hn : Nonblocking (startAtCheck i body) := hnon.repeatUntilBlank i
  refine ⟨haltsWithin_of_halted _ hn.actions_ne_nil _ _ ?_, hlist⟩
  intro final hfinal
  change final ∈ runList (startAtCheck i body) (n * (t + 1) + 1)
    (cfg.withState (some (.inr ()))) at hfinal
  rw [hlist] at hfinal
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hfinal
  rfl

end Turing.MultiTapeCTM
