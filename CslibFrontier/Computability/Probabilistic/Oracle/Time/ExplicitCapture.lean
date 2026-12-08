/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Explicit-time halting input-retaining and branching oracle combinators

This module provides explicit-time intrinsically halting oracle machine combinators without
`ComputesTidily`:

* `Cslib.Probability.ComputesOracleInTimeOn.keep_input`: retain the delimited input word beside
  the oracle computation's output, charging `3 * (input a).length + 2` deterministic steps.
* `Cslib.Probability.ComputesOracleInTimeOn.condFalse`: run an oracle branch when a deterministic
  Boolean guard holds, returning `false` without external queries otherwise.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapePTM

section KeepInput

private inductive DelimitInputState
  | read
  | emit (b : Bool)
  | rewind
  deriving DecidableEq

private instance : Fintype DelimitInputState where
  elems := {.read, .emit true, .emit false, .rewind}
  complete q := by cases q with
    | emit b => cases b <;> simp
    | _ => simp

private def delimitInputTr (k : ℕ) :
    DelimitInputState → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool DelimitInputState
  | .read, some b, _ =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some true,
      state := some (.emit b) }
  | .read, none, _ =>
    { inputTape := -1, workTapes := fun _ => (none, 0), output := some false,
      state := some .rewind }
  | .emit b, _, _ =>
    { inputTape := 1, workTapes := fun _ => (none, 0), output := some b, state := some .read }
  | .rewind, some _, _ =>
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none, state := some .rewind }
  | .rewind, none, _ =>
    { inputTape := 1, workTapes := fun _ => (none, 0), output := none, state := none }

private def delimitInputTM (k : ℕ) : MultiTapeTM k Bool DelimitInputState :=
  MultiTapeTM.ofTr .read (delimitInputTr k)

private def blankTapes (k : ℕ) (xs : List Bool) (q : Option DelimitInputState)
    (pos : Fin (xs.length + 2)) (out : List Bool) :
    Cfg k Bool DelimitInputState xs where
  state := q
  inputPos := pos
  workTapes := fun _ _ => none
  workTapePos := fun _ => 0
  output := out

private theorem step_delimitInput_at (k : ℕ) (xs out : List Bool) (q : DelimitInputState)
    {i : ℕ} (hi : i < xs.length) :
    (delimitInputTM k).step (blankTapes k xs (some q) ⟨i + 1, by omega⟩ out) =
      (delimitInputTr k q (some xs[i]) (fun _ => none)).apply
        (blankTapes k xs (some q) ⟨i + 1, by omega⟩ out) := by
  have hsym : (blankTapes k xs (some q) ⟨i + 1, by omega⟩ out).inputSymbol = some xs[i] := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp [blankTapes, inputAt, List.getElem?_eq_getElem hi]
  rw [MultiTapeTM.step_of_state
    (show (blankTapes k xs (some q) ⟨i + 1, by omega⟩ out).state = some q from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  rfl

private theorem step_delimitInput_read_some (k : ℕ) (xs out : List Bool)
    {i : ℕ} (hi : i < xs.length) :
    (delimitInputTM k).step
        (blankTapes k xs (some .read) ⟨i + 1, by omega⟩ out) =
      blankTapes k xs (some (.emit xs[i])) ⟨i + 1, by omega⟩ (out ++ [true]) := by
  rw [step_delimitInput_at k xs out .read hi]
  tm_step [delimitInputTr, blankTapes]

private theorem step_delimitInput_emit (k : ℕ) (xs out : List Bool) (b : Bool)
    {i : ℕ} (hi : i < xs.length) :
    (delimitInputTM k).step
        (blankTapes k xs (some (.emit b)) ⟨i + 1, by omega⟩ out) =
      blankTapes k xs (some .read) ⟨i + 2, by omega⟩ (out ++ [b]) := by
  rw [MultiTapeTM.step_of_state
    (show (blankTapes k xs (some (.emit b)) ⟨i + 1, by omega⟩ out).state = some (.emit b) from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  tm_step [delimitInputTr, blankTapes]

private theorem step_delimitInput_read_none (k : ℕ) (xs out : List Bool) :
    (delimitInputTM k).step
        (blankTapes k xs (some .read) ⟨xs.length + 1, by omega⟩ out) =
      blankTapes k xs (some .rewind) ⟨xs.length, by omega⟩ (out ++ [false]) := by
  have hsym : (blankTapes k xs (some .read) ⟨xs.length + 1, by omega⟩ out).inputSymbol = none := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp [blankTapes, inputAt]
  rw [MultiTapeTM.step_of_state
    (show (blankTapes k xs (some .read) ⟨xs.length + 1, by omega⟩ out).state =
      some .read from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [delimitInputTr, blankTapes]

private theorem step_delimitInput_rewind_succ (k : ℕ) (xs out : List Bool)
    {i : ℕ} (hi : i < xs.length) :
    (delimitInputTM k).step
        (blankTapes k xs (some .rewind) ⟨i + 1, by omega⟩ out) =
      blankTapes k xs (some .rewind) ⟨i, by omega⟩ out := by
  rw [step_delimitInput_at k xs out .rewind hi]
  tm_step [delimitInputTr, blankTapes]

private theorem step_delimitInput_rewind_zero (k : ℕ) (xs out : List Bool) :
    (delimitInputTM k).step (blankTapes k xs (some .rewind) 0 out) =
      blankTapes k xs none 1 out := by
  have hsym : (blankTapes k xs (some .rewind) 0 out).inputSymbol = none := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp [blankTapes, inputAt]
  rw [MultiTapeTM.step_of_state
    (show (blankTapes k xs (some .rewind) 0 out).state = some .rewind from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [delimitInputTr, blankTapes]

private theorem delimitInput_scan (k : ℕ) (xs : List Bool) :
    ∀ (rem i : ℕ) (out : List Bool) (hsum : i + rem = xs.length),
      (delimitInputTM k).runFrom (blankTapes k xs (some .read) ⟨i + 1, by omega⟩ out) (2 * rem) =
        blankTapes k xs (some .read) ⟨xs.length + 1, by omega⟩
          (out ++ (xs.drop i).flatMap fun b => [true, b]) := by
  intro rem
  induction rem with
  | zero =>
    intro i out hsum
    have hi : i = xs.length := by omega
    subst hi
    simp [MultiTapeTM.runFrom]
  | succ rem ih =>
    intro i out hsum
    have hi : i < xs.length := by omega
    rw [show 2 * (rem + 1) = 1 + (1 + 2 * rem) by omega,
      MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, step_delimitInput_read_some k xs out hi,
      MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, step_delimitInput_emit k xs _ xs[i] hi,
      ih (i + 1) _ (by omega)]
    have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop, List.flatMap_cons]
    simp [List.append_assoc]

private theorem delimitInput_rewind (k : ℕ) (xs out : List Bool) :
    ∀ (i : ℕ) (hi : i ≤ xs.length),
      (delimitInputTM k).runFrom (blankTapes k xs (some .rewind) ⟨i, by omega⟩ out) (i + 1) =
        blankTapes k xs none 1 out := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.zero_add, MultiTapeTM.runFrom_one]
    exact step_delimitInput_rewind_zero k xs out
  | succ i ih =>
    intro hi
    rw [show i + 1 + 1 = 1 + (i + 1) by omega, MultiTapeTM.runFrom_add,
      MultiTapeTM.runFrom_one, step_delimitInput_rewind_succ k xs out (by omega)]
    exact ih (by omega)

private theorem runFrom_delimitInputTM (k : ℕ) (xs : List Bool) :
    (delimitInputTM k).runFrom ((delimitInputTM k).initCfg xs) (3 * xs.length + 2) =
      { (delimitInputTM k).initCfg xs with state := none, output := delimit xs } := by
  have hinit : (delimitInputTM k).initCfg xs = blankTapes k xs (some .read) 1 [] := by
    tm_step [initCfg_eq_wordsCfg, blankTapes]
  have htime : 3 * xs.length + 2 = 2 * xs.length + (1 + (xs.length + 1)) := by omega
  have h1 : (1 : Fin (xs.length + 2)) = ⟨0 + 1, by omega⟩ := rfl
  rw [hinit, htime, MultiTapeTM.runFrom_add, h1, delimitInput_scan k xs xs.length 0 [] (by omega),
    MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, step_delimitInput_read_none,
    delimitInput_rewind k xs _ xs.length le_rfl]
  have hdel : ([] ++ (xs.drop 0).flatMap fun b => [true, b]) ++ [false] =
      delimit xs := by
    simp [delimit]
  rw [hdel, ← h1]
  rfl

private def prependOutCfg {k : ℕ} {Symbol State Oracle : Type} {input : List Symbol}
    (pre : List Symbol) (cfg : Config k Symbol State Oracle input) :
    Config k Symbol State Oracle input :=
  { cfg with tapes := { cfg.tapes with output := pre ++ cfg.tapes.output } }

private theorem runConfigFrom_prependOutCfg {k : ℕ} {Symbol State Oracle Query : Type}
    {spec : OracleSpec.{0, 0} Query} [DecidableEq Oracle]
    (machine : MultiTapePTM k Symbol State Oracle)
    (coin : OracleComp spec Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    {input : List Symbol} (pre : List Symbol) (fuel : ℕ)
    (cfg : Config k Symbol State Oracle input) :
    machine.runConfigFrom coin query fuel (prependOutCfg pre cfg) =
      prependOutCfg pre <$> machine.runConfigFrom coin query fuel cfg := by
  refine MultiTapeMachine.runConfigFrom_map machine machine (fun c => c <$> coin)
    (fun c => c <$> coin) query query (prependOutCfg pre) (fun c => ?_) fuel cfg
  cases hs : c.tapes.state with
  | none => simp [MultiTapeMachine.runConfigFrom, prependOutCfg, hs]
  | some q =>
    have hst : (prependOutCfg pre c).tapes.state = some q := hs
    have hin : (prependOutCfg pre c).tapes.inputSymbol = c.tapes.inputSymbol := rfl
    have hwk : (prependOutCfg pre c).tapes.workTapeSymbols = c.tapes.workTapeSymbols := rfl
    have hans : (prependOutCfg pre c).answerSymbols = c.answerSymbols := rfl
    simp only [MultiTapeMachine.runConfigFrom, hs, hst, hin, hwk, hans, bind_map_left, map_bind]
    congr 1 with bit : 1
    cases machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
    | step a qs mv =>
      simp only [map_pure]
      congr 1
      refine Config.ext (Cfg.ext rfl rfl rfl rfl ?_) rfl
      simp [prependOutCfg, Config.step, Turing.Action.apply, List.append_assoc]
    | query op next =>
      simp only [map_bind, map_pure]
      refine congrArg (query _ _ >>= ·) (funext fun ans => congrArg pure ?_)
      refine Config.ext (Cfg.ext rfl rfl rfl rfl ?_) rfl
      simp [prependOutCfg, Config.receive]

private theorem runWith_delimitInputTM {k : ℕ} {Operation State : Type} [DecidableEq Operation]
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (steps : ℕ) (input : List Bool) (cfg : Config k Bool DelimitInputState Operation input)
    (s : State) :
    ProbOracleComp.runWith oracle
        ((ofDeterministic (delimitInputTM k)).runOracleConfigFrom steps cfg) s =
      PMF.pure ({ cfg with tapes := (delimitInputTM k).runFrom cfg.tapes steps }, s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  refine run_interpret_runConfigFrom_ofDeterministic (delimitInputTM k)
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query
      (spec := fun _ : Operation × List Bool => List Bool) (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (Probability.PMF.uniformOfFintype Bool) (fun st => ?_) steps cfg s
  rw [← ProbOracleComp.runWith_eq_run_interpret (oracle := oracle)
    (program := ProbOracleComp.sample (ProbComp.uniform Bool)) (s := st)]
  simp [ProbOracleComp.runWith_sample, ProbComp.eval_uniform]

private theorem keep_input_prepCfg (k : ℕ) {α Operation : Type}
    (input : α ↪ List Bool) (a : α) :
    let prep : MultiTapePTM k Bool DelimitInputState Operation :=
      ofDeterministic (delimitInputTM k)
    ({ prep.initialConfig (input a) with
      tapes := (delimitInputTM k).runFrom (prep.initialConfig (input a)).tapes
        (3 * (input a).length + 2) } : Config k Bool DelimitInputState Operation (input a)) =
      { prep.initialConfig (input a) with
        tapes := { (delimitInputTM k).initCfg (input a) with
          state := (none : Option DelimitInputState), output := delimit (input a) } } :=
  congrArg (fun tp => ({ (ofDeterministic (delimitInputTM k)).initialConfig (input a) with
    tapes := tp } : Config k Bool DelimitInputState Operation (input a)))
    (runFrom_delimitInputTM k (input a))

private theorem keep_input_start {k : ℕ} {α Control Operation : Type}
    (input : α ↪ List Bool) (machine : MultiTapePTM k Bool Control Operation) (a : α) :
    let prep : MultiTapePTM k Bool DelimitInputState Operation :=
      ofDeterministic (delimitInputTM k)
    Sequential.start machine { prep.initialConfig (input a) with
      tapes := { (delimitInputTM k).initCfg (input a) with
        state := (none : Option DelimitInputState), output := delimit (input a) } } =
      prependOutCfg (delimit (input a)) (machine.initialConfig (input a)) := by
  refine Config.ext ?_ rfl
  simp only [Sequential.start, prependOutCfg, initialConfig, Cfg.init, Cfg.withState,
    initCfg_eq_wordsCfg, wordsCfg, tapeOfList_nil, List.append_nil]

private theorem keep_input_runSeq {k : ℕ} {α Control Operation State : Type}
    [DecidableEq Operation] (input : α ↪ List Bool) (t : α → ℕ)
    (machine : MultiTapePTM k Bool Control Operation)
    (oracle : Operation × List Bool → StateT State PMF (List Bool)) (a : α) (s : State)
    (hmachine : ∀ final ∈ (ProbOracleComp.runWith oracle
      (machine.runOracleConfigFrom (t a) (machine.initialConfig (input a))) s).support,
      final.1.tapes.state = none) :
    let prep : MultiTapePTM k Bool DelimitInputState Operation :=
      ofDeterministic (delimitInputTM k)
    ProbOracleComp.runWith oracle
        ((prep.seq machine).runOracleConfigFrom (3 * (input a).length + 2 + t a)
          ((prep.seq machine).initialConfig (input a))) s =
      (ProbOracleComp.runWith oracle
        (machine.runOracleConfigFrom (t a) (machine.initialConfig (input a))) s).map
        (fun x => (Sequential.right (prependOutCfg (delimit (input a)) x.1), x.2)) := by
  intro prep
  have hprepCfg := keep_input_prepCfg (Operation := Operation) k input a
  have hstart := keep_input_start input machine a
  have hseq := run_interpret_runConfigFrom_seq prep machine
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (prep.initialConfig (input a)) (3 * (input a).length + 2) (t a) s
    (fun result hresult => by
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hresult
      change result ∈ (ProbOracleComp.runWith oracle
        (prep.runOracleConfigFrom (3 * (input a).length + 2)
          (prep.initialConfig (input a))) s).support at hresult
      rw [runWith_delimitInputTM, PMF.mem_support_pure_iff] at hresult
      subst hresult
      change ((delimitInputTM k).runFrom ((delimitInputTM k).initCfg (input a))
        (3 * (input a).length + 2)).state = none
      rw [runFrom_delimitInputTM])
    (fun result hresult final hfinal => by
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hresult
      change result ∈ (ProbOracleComp.runWith oracle
        (prep.runOracleConfigFrom (3 * (input a).length + 2)
          (prep.initialConfig (input a))) s).support at hresult
      rw [runWith_delimitInputTM, PMF.mem_support_pure_iff] at hresult
      obtain ⟨hres1, hres2⟩ := Prod.mk.inj hresult
      rw [hres1, hres2, hprepCfg, hstart, runConfigFrom_prependOutCfg,
        ← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_map,
        PMF.mem_support_map_iff] at hfinal
      obtain ⟨final₀, hfinal₀, rfl⟩ := hfinal
      exact hmachine final₀ hfinal₀)
  simp only [← ProbOracleComp.runWith_eq_run_interpret] at hseq
  change ProbOracleComp.runWith oracle ((prep.seq machine).runOracleConfigFrom
      (3 * (input a).length + 2 + t a) ((prep.seq machine).initialConfig (input a))) s =
      (ProbOracleComp.runWith oracle (prep.runOracleConfigFrom (3 * (input a).length + 2)
        (prep.initialConfig (input a))) s).bind (fun result =>
        (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom (t a)
          (Sequential.start machine result.1)) result.2).map
          (fun x => (Sequential.right x.1, x.2))) at hseq
  rw [runWith_delimitInputTM, PMF.pure_bind, hprepCfg, hstart] at hseq
  have hpre : ProbOracleComp.runWith oracle (machine.runOracleConfigFrom (t a)
      (prependOutCfg (delimit (input a)) (machine.initialConfig (input a)))) s =
      (ProbOracleComp.runWith oracle
        (machine.runOracleConfigFrom (t a) (machine.initialConfig (input a))) s).map
        (Prod.map (prependOutCfg (delimit (input a))) id) := by
    rw [← ProbOracleComp.runWith_map]
    exact congrArg (ProbOracleComp.runWith oracle · s)
      (runConfigFrom_prependOutCfg machine _ _ (delimit (input a)) (t a)
        (machine.initialConfig (input a)))
  rw [hseq, hpre, PMF.map_comp]
  rfl

/-- Retain the encoded caller input beside the output of an explicit-time halting oracle
program, charging `3 * (input a).length + 2` deterministic prefix steps and no additional
external queries. -/
theorem ComputesOracleInTimeOn.keep_input {Operation α β : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {t : α → ℕ}
    {program : α → WordOracleComp Operation β}
    (hprogram : ComputesOracleInTimeOn input output t program) :
    ComputesOracleInTimeOn input (encProd input output)
      (fun a => 3 * (input a).length + 2 + t a)
      (fun a => (fun b => (a, b)) <$> program a) := by
  obtain ⟨hops, k, Control, hfin, machine, hmachine⟩ := hprogram
  refine ⟨hops, k, DelimitInputState ⊕ Control, inferInstance,
    (ofDeterministic (delimitInputTM k)).seq machine, fun a State oracle s => ?_⟩
  have hseq := keep_input_runSeq input t machine oracle a s (hmachine a State oracle s).2
  refine ⟨?_, ?_⟩
  · have hout := congrArg (PMF.map (Prod.map (fun c => c.tapes.output) id)) hseq
    rw [← ProbOracleComp.runWith_map, ← MultiTapePTM.runOracle_eq_map] at hout
    rw [PMF.map_comp] at hout
    dsimp only at hout ⊢
    rw [hout]
    have hmain := (hmachine a State oracle s).1
    conv_rhs at hmain => rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
    have hmap : ProbOracleComp.runWith oracle (encProd input output <$>
        (fun b => (a, b)) <$> program a) s =
        (ProbOracleComp.runWith oracle (output <$> program a) s).map
          (Prod.map (fun w => delimit (input a) ++ w) id) := by
      simp only [Functor.map_map, ProbOracleComp.runWith_map, PMF.map_comp]
      rfl
    rw [hmap, hmain, PMF.map_comp]
    rfl
  · intro final hfinal
    rw [hseq, PMF.mem_support_map_iff] at hfinal
    obtain ⟨final₀, hfinal₀, rfl⟩ := hfinal
    change (final₀.1.tapes.state.map Sum.inr) = none
    rw [(hmachine a State oracle s).2 final₀ hfinal₀]
    rfl

end KeepInput

section CondOracleFalse

private def tape₁ {k₁ : ℕ} (k₂ : ℕ) (i : Fin k₁) : Fin (k₁ + k₂ + 1) :=
  ⟨i.val, by omega⟩

private def tape₂ (k₁ : ℕ) {k₂ : ℕ} (j : Fin k₂) : Fin (k₁ + k₂ + 1) :=
  ⟨k₁ + j.val, by omega⟩

private def flagTape (k₁ k₂ : ℕ) : Fin (k₁ + k₂ + 1) :=
  ⟨k₁ + k₂, by omega⟩

private def layout {k₁ k₂ : ℕ} {T : Type*} (w₁ : Fin k₁ → T) (w₂ : Fin k₂ → T) (f : T) :
    Fin (k₁ + k₂ + 1) → T :=
  fun i =>
    if h₁ : i.val < k₁ then w₁ ⟨i.val, h₁⟩
    else if h₂ : i.val < k₁ + k₂ then w₂ ⟨i.val - k₁, by omega⟩
    else f

@[simp]
private theorem layout_tape₁ {k₁ k₂ : ℕ} {T : Type*} (w₁ : Fin k₁ → T) (w₂ : Fin k₂ → T) (f : T)
    (i : Fin k₁) : layout w₁ w₂ f (tape₁ k₂ i) = w₁ i := by
  simp [layout, tape₁, i.isLt]

@[simp]
private theorem layout_tape₂ {k₁ k₂ : ℕ} {T : Type*} (w₁ : Fin k₁ → T) (w₂ : Fin k₂ → T) (f : T)
    (j : Fin k₂) : layout w₁ w₂ f (tape₂ k₁ j) = w₂ j := by
  have h1 : ¬ (k₁ + j.val < k₁) := by omega
  have h2 : k₁ + j.val < k₁ + k₂ := by omega
  simp [layout, tape₂, h1, h2]

@[simp]
private theorem layout_flagTape {k₁ k₂ : ℕ} {T : Type*} (w₁ : Fin k₁ → T) (w₂ : Fin k₂ → T)
    (f : T) : layout w₁ w₂ f (flagTape k₁ k₂) = f := by
  have h1 : ¬ (k₁ + k₂ < k₁) := by omega
  have h2 : ¬ (k₁ + k₂ < k₁ + k₂) := by omega
  simp [layout, flagTape, h1]

private theorem funext_layout {k₁ k₂ : ℕ} {T : Type*} {f g : Fin (k₁ + k₂ + 1) → T}
    (h₁ : ∀ i : Fin k₁, f (tape₁ k₂ i) = g (tape₁ k₂ i))
    (h₂ : ∀ j : Fin k₂, f (tape₂ k₁ j) = g (tape₂ k₁ j))
    (hf : f (flagTape k₁ k₂) = g (flagTape k₁ k₂)) : f = g := by
  funext ⟨x, hx⟩
  by_cases hlt1 : x < k₁
  · exact h₁ ⟨x, hlt1⟩
  · by_cases hlt2 : x < k₁ + k₂
    · simpa [tape₂, show k₁ + (x - k₁) = x by omega] using h₂ ⟨x - k₁, by omega⟩
    · have heq : x = k₁ + k₂ := by omega
      subst heq
      exact hf

private def outClass (word : List Bool) : Option Bool :=
  (MultiTapeNTM.outputClass word).head?

private theorem toList_outClass (word : List Bool) :
    (outClass word).toList = MultiTapeNTM.outputClass word := by
  unfold outClass MultiTapeNTM.outputClass
  cases OutputSummary.ofList word <;> rfl

private theorem outClass_append (word : List Bool) (symbol : Option Bool) :
    outClass ((outClass word).toList ++ symbol.toList) = outClass (word ++ symbol.toList) := by
  rw [toList_outClass, outClass, MultiTapeNTM.outputClass_append]
  rfl

private theorem outClass_eq_some_true {word : List Bool} :
    outClass word = some true ↔ word = [true] := by
  rw [← MultiTapeNTM.outputClass_eq_true_iff, ← toList_outClass]
  cases outClass word <;> simp

private def flagOf {k₁ : ℕ} {S₁ : Type} {input : List Bool} (c : Cfg k₁ Bool S₁ input) :
    ℤ → Option Bool :=
  if c.state.isNone = true ∧ c.output = [true] then
    Function.update (fun _ => none) 0 (some true)
  else fun _ => none

private noncomputable def condPrepTr {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁)
    (k₂ : ℕ) : (S₁ × Option Bool) ⊕ Bool → Option Bool → (Fin (k₁ + k₂ + 1) → Option Bool) →
      Turing.Action (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool)
  | .inl (q, o), sym, work =>
    let a := tm₁.tr q sym (fun i => work (tape₁ k₂ i))
    let o' := outClass (o.toList ++ a.output.toList)
    { inputTape := a.inputTape
      workTapes := layout a.workTapes (fun _ => (none, 0))
        (if a.state.isNone = true ∧ o' = some true then (some (some true), 0) else (none, 0))
      output := none
      state := match a.state with
        | some q' => some (.inl (q', o'))
        | none => some (.inr false) }
  | .inr false, _, _ =>
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none,
      state := some (.inr true) }
  | .inr true, some _, _ =>
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none,
      state := some (.inr true) }
  | .inr true, none, _ =>
    { inputTape := 1, workTapes := fun _ => (none, 0), output := none, state := none }

private noncomputable def condPrepTM {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁)
    (k₂ : ℕ) : MultiTapeTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) :=
  MultiTapeTM.ofTr (.inl (tm₁.q₀, none)) (condPrepTr tm₁ k₂)

private def embedCondCfg {k₁ : ℕ} {S₁ : Type} (k₂ : ℕ) {input : List Bool}
    (c : Cfg k₁ Bool S₁ input) : Cfg (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) input where
  state := match c.state with
    | some q => some (.inl (q, outClass c.output))
    | none => some (.inr false)
  inputPos := c.inputPos
  workTapes := layout c.workTapes (fun _ _ => none) (flagOf c)
  workTapePos := layout c.workTapePos (fun _ => 0) 0
  output := []

private theorem step_condPrepTM {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁) (k₂ : ℕ)
    {input : List Bool} (c : Cfg k₁ Bool S₁ input) (q : S₁) (hq : c.state = some q) :
    (condPrepTM tm₁ k₂).step (embedCondCfg k₂ c) = embedCondCfg k₂ (tm₁.step c) := by
  have hst : (embedCondCfg k₂ c).state = some (.inl (q, outClass c.output)) := by
    simp [embedCondCfg, hq]
  rw [MultiTapeTM.step_of_state hst, MultiTapeTM.step_of_state hq]
  simp only [condPrepTM, MultiTapeTM.tr_ofTr, condPrepTr]
  have hwk : (fun i => (embedCondCfg k₂ c).workTapeSymbols (tape₁ k₂ i)) = c.workTapeSymbols :=
    funext fun i => by simp [Cfg.workTapeSymbols, embedCondCfg]
  have hin : (embedCondCfg k₂ c).inputSymbol = c.inputSymbol := rfl
  rw [hwk, hin]
  set a := tm₁.tr q c.inputSymbol c.workTapeSymbols
  have ho : outClass ((outClass c.output).toList ++ a.output.toList) =
      outClass (c.output ++ a.output.toList) := outClass_append c.output a.output
  have hst' : (match a.state with
      | some q' => some (Sum.inl (q', outClass ((outClass c.output).toList ++ a.output.toList)))
      | none => some (Sum.inr false)) =
      match (a.apply c).state with
      | some q' => some (Sum.inl (q', outClass (a.apply c).output))
      | none => some (Sum.inr false) := by
    simp only [Turing.Action.apply_state, Turing.Action.apply_output, ho]
  have hnone : c.state.isNone = false := by simp [hq]
  refine Cfg.ext (by simp [embedCondCfg, hst']) (by simp [embedCondCfg, Turing.Action.apply])
    ?_ ?_ (by simp [embedCondCfg])
  · refine funext_layout
      (fun _ => by simp [embedCondCfg, Turing.Action.apply_workTapes])
      (fun _ => by simp [embedCondCfg, Turing.Action.apply_workTapes]) ?_
    simp only [embedCondCfg, flagOf, hnone, Bool.false_eq_true, false_and, ↓reduceIte,
      Turing.Action.apply_workTapes, layout_flagTape, Turing.Action.apply_state,
      Turing.Action.apply_output, ho, outClass_eq_some_true]
    split_ifs <;> funext z <;> simp [Function.update]
  · apply funext_layout <;>
      simp only [embedCondCfg, Turing.Action.apply_workTapePos, layout_tape₁, layout_tape₂,
        layout_flagTape] <;> (try split_ifs) <;> simp

private theorem tmRunFrom_halted {k : ℕ} {Symbol State : Type} (tm : MultiTapeTM k Symbol State)
    {input : List Symbol} (c : Cfg k Symbol State input) (hc : c.state = none) :
    ∀ t : ℕ, tm.runFrom c t = c := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show t + 1 = 1 + t by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]
    have hstep : tm.step c = c := by rw [MultiTapeTM.step]; simp [hc]
    rw [hstep, ih]

private theorem condPrepTM_rewind_loop_zero {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁)
    (k₂ : ℕ) {input : List Bool} (w : Fin (k₁ + k₂ + 1) → ℤ → Option Bool)
    (wp : Fin (k₁ + k₂ + 1) → ℤ) :
    (condPrepTM tm₁ k₂).step
        { state := some (.inr true), inputPos := 0, workTapes := w, workTapePos := wp,
          output := [] } =
      ({ state := none, inputPos := 1, workTapes := w, workTapePos := wp, output := [] } :
        Cfg (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) input) := by
  let cfg : Cfg (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) input :=
    { state := some (.inr true), inputPos := 0, workTapes := w, workTapePos := wp, output := [] }
  have hsym : cfg.inputSymbol = none := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp [cfg, inputAt]
  rw [MultiTapeTM.step_of_state (show cfg.state = some (.inr true) from rfl)]
  simp only [condPrepTM, MultiTapeTM.tr_ofTr, hsym, condPrepTr]
  have hpos1 : moveInputPos (0 : Fin (input.length + 2)) 1 = 1 :=
    Fin.ext (by simp [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat])
  refine Cfg.ext rfl (by simp [cfg, Turing.Action.apply, hpos1]) ?_ ?_
    (by simp [cfg, Turing.Action.apply])
  · funext j; simp [cfg, Turing.Action.apply_workTapes]
  · funext j; simp [cfg, Turing.Action.apply_workTapePos]

private theorem condPrepTM_rewind_act_apply {k₁ k₂ : ℕ} {S₁ : Type} {input : List Bool}
    (pos : Fin (input.length + 2)) (w : Fin (k₁ + k₂ + 1) → ℤ → Option Bool)
    (wp : Fin (k₁ + k₂ + 1) → ℤ) (q : (S₁ × Option Bool) ⊕ Bool) :
    ({ inputTape := -1, workTapes := fun _ => (none, 0), output := none,
        state := some (.inr true) } :
        Turing.Action (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool)).apply
        { state := some q, inputPos := pos, workTapes := w, workTapePos := wp, output := [] } =
      { state := some (.inr true), inputPos := moveInputPos pos .neg, workTapes := w,
        workTapePos := wp, output := [] } := by
  refine Cfg.ext rfl rfl ?_ ?_ (by simp [Turing.Action.apply])
  · funext j; simp [Turing.Action.apply_workTapes]
  · funext j; simp [Turing.Action.apply_workTapePos]

private theorem condPrepTM_rewind_loop {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁) (k₂ : ℕ)
    {input : List Bool} (w : Fin (k₁ + k₂ + 1) → ℤ → Option Bool) (wp : Fin (k₁ + k₂ + 1) → ℤ) :
    ∀ (m : ℕ) (pos : Fin (input.length + 2)), pos.val ≤ m → pos.val ≤ input.length →
      (condPrepTM tm₁ k₂).runFrom
          { state := some (.inr true), inputPos := pos, workTapes := w, workTapePos := wp,
            output := [] } (m + 1) =
        { state := none, inputPos := 1, workTapes := w, workTapePos := wp, output := [] } := by
  intro m
  induction m with
  | zero =>
    intro pos hle _
    have hp0 : pos = 0 := Fin.ext (Nat.le_zero.mp hle)
    subst hp0
    rw [MultiTapeTM.runFrom_one]
    exact condPrepTM_rewind_loop_zero tm₁ k₂ w wp
  | succ m ih =>
    intro pos hle hlen
    by_cases hp0 : pos = 0
    · subst hp0
      rw [show m + 1 + 1 = 1 + (m + 1) by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
        condPrepTM_rewind_loop_zero tm₁ k₂ w wp, tmRunFrom_halted (condPrepTM tm₁ k₂) _ rfl]
    · have hne : pos.val ≠ 0 := fun h => hp0 (Fin.ext h)
      let cfg : Cfg (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) input :=
        { state := some (.inr true), inputPos := pos, workTapes := w, workTapePos := wp,
          output := [] }
      have hsym : cfg.inputSymbol = some input[pos.val - 1] := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [cfg, inputAt, hne, show pos.val - 1 < input.length by omega]
      rw [show m + 1 + 1 = 1 + (m + 1) by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
        MultiTapeTM.step_of_state (show cfg.state = some (.inr true) from rfl)]
      simp only [condPrepTM, MultiTapeTM.tr_ofTr, hsym, condPrepTr]
      rw [show _ = _ from condPrepTM_rewind_act_apply pos w wp (.inr true)]
      have hval : (moveInputPos pos .neg).val = pos.val - 1 := by simp
      exact ih (moveInputPos pos .neg) (by omega) (by omega)

private theorem condPrepTM_rewind {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁) (k₂ : ℕ)
    {input : List Bool} (w : Fin (k₁ + k₂ + 1) → ℤ → Option Bool) (wp : Fin (k₁ + k₂ + 1) → ℤ)
    (pos : Fin (input.length + 2)) :
    (condPrepTM tm₁ k₂).runFrom
        { state := some (.inr false), inputPos := pos, workTapes := w, workTapePos := wp,
          output := [] } (input.length + 2) =
      { state := none, inputPos := 1, workTapes := w, workTapePos := wp, output := [] } := by
  let cfg : Cfg (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) input :=
    { state := some (.inr false), inputPos := pos, workTapes := w, workTapePos := wp, output := [] }
  have hsplit := (condPrepTM tm₁ k₂).runFrom_add cfg 1 (input.length + 1)
  rw [show 1 + (input.length + 1) = input.length + 2 by omega] at hsplit
  change (condPrepTM tm₁ k₂).runFrom cfg (input.length + 2) = _
  rw [hsplit, MultiTapeTM.runFrom_one,
    MultiTapeTM.step_of_state (show cfg.state = some (.inr false) from rfl)]
  simp only [condPrepTM, MultiTapeTM.tr_ofTr, condPrepTr]
  rw [condPrepTM_rewind_act_apply pos w wp (.inr false)]
  by_cases hp0 : pos = 0
  · subst hp0
    have hz : moveInputPos (0 : Fin (input.length + 2)) .neg = 0 :=
      Fin.ext (by simp)
    exact condPrepTM_rewind_loop tm₁ k₂ w wp input.length (moveInputPos 0 .neg)
      (by rw [hz]; simp) (by rw [hz]; simp)
  · have hval : (moveInputPos pos .neg).val = pos.val - 1 := by simp
    have hlt := pos.isLt
    exact condPrepTM_rewind_loop tm₁ k₂ w wp input.length (moveInputPos pos .neg)
      (by omega) (by omega)

private theorem runFrom_condPrepTM {k₁ : ℕ} {S₁ : Type} (tm₁ : MultiTapeTM k₁ Bool S₁) (k₂ : ℕ)
    {input : List Bool} :
    ∀ (m : ℕ) (c : Cfg k₁ Bool S₁ input), (tm₁.runFrom c m).state = none →
      (condPrepTM tm₁ k₂).runFrom (embedCondCfg k₂ c) (m + (input.length + 2)) =
        { state := none, inputPos := 1,
          workTapes := layout (tm₁.runFrom c m).workTapes (fun _ _ => none)
            (flagOf (tm₁.runFrom c m)),
          workTapePos := layout (tm₁.runFrom c m).workTapePos (fun _ => 0) 0,
          output := [] } := by
  intro m
  induction m with
  | zero =>
    intro c hc
    have hc0 : c.state = none := hc
    have heq : embedCondCfg k₂ c =
        { state := some (.inr false), inputPos := c.inputPos,
          workTapes := layout c.workTapes (fun _ _ => none) (flagOf c),
          workTapePos := layout c.workTapePos (fun _ => 0) 0, output := [] } := by
      simp [embedCondCfg, hc0]
    rw [zero_add, heq, condPrepTM_rewind]
    rfl
  | succ m ih =>
    intro c hc
    cases hs : c.state with
    | none =>
      have hrun : tm₁.runFrom c (m + 1) = c := tmRunFrom_halted tm₁ c hs (m + 1)
      have heq : embedCondCfg k₂ c =
          { state := some (.inr false), inputPos := c.inputPos,
            workTapes := layout c.workTapes (fun _ _ => none) (flagOf c),
            workTapePos := layout c.workTapePos (fun _ => 0) 0, output := [] } := by
        simp [embedCondCfg, hs]
      rw [show m + 1 + (input.length + 2) = (input.length + 2) + (m + 1) by omega,
        MultiTapeTM.runFrom_add, heq, condPrepTM_rewind, tmRunFrom_halted (condPrepTM tm₁ k₂) _ rfl,
        hrun]
    | some q =>
      rw [show m + 1 + (input.length + 2) = 1 + (m + (input.length + 2)) by omega,
        MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, step_condPrepTM tm₁ k₂ c q hs]
      have hc' : (tm₁.runFrom (tm₁.step c) m).state = none := by
        simpa [show m + 1 = 1 + m by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]
          using hc
      simpa [show m + 1 = 1 + m by omega, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one] using
        ih (tm₁.step c) hc'

private noncomputable def branchOracle {k₂ : ℕ} {S₂ Operation : Type} (k₁ : ℕ)
    (yesM : MultiTapePTM k₂ Bool S₂ Operation) :
    MultiTapePTM (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation where
  initial := .inl ()
  tr q sym work answer bit := match q with
    | .inl () =>
      if work (flagTape k₁ k₂) = some true then
        .step
          { inputTape := 0
            workTapes := fun _ => (none, 0)
            output := none
            state := some (.inr yesM.initial) } (fun _ => none) (fun _ => 0)
      else
        .step
          { inputTape := 0
            workTapes := fun _ => (none, 0)
            output := some false
            state := none } (fun _ => none) (fun _ => 0)
    | .inr q₂ =>
      match yesM.tr q₂ sym (fun j => work (tape₂ k₁ j)) answer bit with
      | .step a querySymbol move =>
        .step
          { inputTape := a.inputTape
            workTapes := layout (fun _ => (none, 0)) a.workTapes (none, 0)
            output := a.output
            state := a.state.map .inr } querySymbol move
      | .query op next => .query op (.inr next)

private def embedBranchCfg {k₁ k₂ : ℕ} {S₂ Operation : Type} {input : List Bool}
    (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (c : Config k₂ Bool S₂ Operation input) :
    Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input where
  tapes :=
    { state := c.tapes.state.map .inr
      inputPos := c.tapes.inputPos
      workTapes := layout W c.tapes.workTapes F
      workTapePos := layout P c.tapes.workTapePos 0
      output := c.tapes.output }
  channels := c.channels

private theorem runConfigFrom_branchOracle_yes {k₁ k₂ : ℕ} {S₂ Operation Query : Type}
    {spec : OracleSpec.{0, 0} Query} [DecidableEq Operation]
    (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (coin : OracleComp spec Bool)
    (query : Operation → List Bool → OracleComp spec (List Bool))
    {input : List Bool} (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (fuel : ℕ) (c : Config k₂ Bool S₂ Operation input) :
    (branchOracle k₁ yesM).runConfigFrom coin query fuel (embedBranchCfg W P F c) =
      embedBranchCfg W P F <$> yesM.runConfigFrom coin query fuel c := by
  refine MultiTapeMachine.runConfigFrom_map yesM (branchOracle k₁ yesM) (fun f => f <$> coin)
    (fun f => f <$> coin) query query (embedBranchCfg W P F) (fun cfg => ?_) fuel c
  cases hs : cfg.tapes.state with
  | none => simp [MultiTapeMachine.runConfigFrom, embedBranchCfg, hs]
  | some q =>
    have hst : (embedBranchCfg W P F cfg).tapes.state = some (.inr q) := by
      simp [embedBranchCfg, hs]
    have hwk : (fun j => (embedBranchCfg W P F cfg).tapes.workTapeSymbols (tape₂ k₁ j)) =
        cfg.tapes.workTapeSymbols :=
      funext fun _ => by simp [embedBranchCfg, Cfg.workTapeSymbols]
    have hin : (embedBranchCfg W P F cfg).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
    have hans : (embedBranchCfg W P F cfg).answerSymbols = cfg.answerSymbols := rfl
    simp only [MultiTapeMachine.runConfigFrom, hs, hst, bind_map_left, map_bind]
    congr 1 with bit : 1
    dsimp only [branchOracle]
    rw [hwk, hin, hans]
    cases yesM.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols bit with
    | step a qSym qMv =>
      simp only [map_pure]
      congr 1
      refine Config.ext
        (Cfg.ext (by simp [embedBranchCfg, Config.step, Turing.Action.apply]) rfl ?_ ?_
          (by simp [embedBranchCfg, Config.step, Turing.Action.apply])) rfl
      · apply funext_layout <;>
          simp [embedBranchCfg, Config.step, Turing.Action.apply_workTapes]
      · apply funext_layout <;>
          simp [embedBranchCfg, Config.step, Turing.Action.apply_workTapePos]
    | query op next =>
      simp only [map_bind, map_pure]
      refine congrArg (query op _ >>= ·) (funext fun ans => congrArg pure ?_)
      refine Config.ext (Cfg.ext rfl rfl rfl rfl rfl) ?_
      simp [embedBranchCfg, Config.receive]

private theorem runConfigFrom_branchOracle_halted {k₁ k₂ : ℕ} {S₂ Operation Query : Type}
    {spec : OracleSpec.{0, 0} Query} [DecidableEq Operation]
    (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (coin : OracleComp spec Bool)
    (query : Operation → List Bool → OracleComp spec (List Bool))
    {input : List Bool} (fuel : ℕ) (cfg : Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input)
    (h : cfg.tapes.state = none) :
    (branchOracle k₁ yesM).runConfigFrom coin query fuel cfg = pure cfg := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    dsimp only [MultiTapePTM.runConfigFrom] at ih ⊢
    rw [show fuel + 1 = 1 + fuel by omega, MultiTapeMachine.runConfigFrom_add]
    have hs1 : MultiTapeMachine.runConfigFrom (branchOracle k₁ yesM) (fun f => f <$> coin) query
        1 cfg = pure cfg := by
      simp [MultiTapeMachine.runConfigFrom, h]
    rw [hs1, pure_bind, ih]

private theorem runWith_branchOracle_yes_step {k₁ k₂ : ℕ} {S₂ Operation State : Type}
    [DecidableEq Operation] (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    {input : List Bool} (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (hfl : F 0 = some true) (s : State) :
    let startCfg : Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input :=
      { tapes :=
          { state := some (.inl ())
            inputPos := 1
            workTapes := layout W (fun _ _ => none) F
            workTapePos := layout P (fun _ => 0) 0
            output := [] }
        channels := fun _ => {} }
    ProbOracleComp.runWith oracle ((branchOracle k₁ yesM).runConfigFrom
        (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query
          (spec := fun _ : Operation × List Bool => List Bool) (op, word)) 1 startCfg) s =
      PMF.pure (embedBranchCfg W P F (yesM.initialConfig input), s) := by
  intro startCfg
  let actYes : Turing.Action (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) :=
    { inputTape := 0
      workTapes := fun _ => (none, 0)
      output := none
      state := some (.inr yesM.initial) }
  have hflSym : startCfg.tapes.workTapeSymbols (flagTape k₁ k₂) = some true := by
    simpa [startCfg, Cfg.workTapeSymbols] using hfl
  have hst : startCfg.tapes.state = some (.inl ()) := rfl
  dsimp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom]
  rw [hst]
  dsimp only [branchOracle]
  simp only [hflSym, ↓reduceIte]
  have hact :
      startCfg.step actYes (fun _ => none) (fun _ => 0) =
        embedBranchCfg W P F (yesM.initialConfig input) := by
    refine Config.ext (Cfg.ext rfl rfl ?_ ?_ (by simp [actYes, startCfg, embedBranchCfg,
        initialConfig, Cfg.init, Config.step, Turing.Action.apply])) rfl
    · apply funext_layout <;> simp [actYes, startCfg, embedBranchCfg, initialConfig, Cfg.init,
        Config.step, Turing.Action.apply_workTapes]
    · apply funext_layout <;> simp [actYes, startCfg, embedBranchCfg, initialConfig, Cfg.init,
        Config.step, Turing.Action.apply_workTapePos]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.bind_map, Function.comp_def,
    Prod.map, ProbOracleComp.runWith_pure, PMF.bind_const]
  exact congrArg (fun x => PMF.pure (x, s)) hact

private theorem runWith_branchOracle_no_step {k₁ k₂ : ℕ} {S₂ Operation State : Type}
    [DecidableEq Operation] (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    {input : List Bool} (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (hfl : F 0 = none) (s : State) :
    let startCfg : Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input :=
      { tapes :=
          { state := some (.inl ())
            inputPos := 1
            workTapes := layout W (fun _ _ => none) F
            workTapePos := layout P (fun _ => 0) 0
            output := [] }
        channels := fun _ => {} }
    let haltCfg : Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input :=
      { tapes :=
          { state := none
            inputPos := 1
            workTapes := layout W (fun _ _ => none) F
            workTapePos := layout P (fun _ => 0) 0
            output := [false] }
        channels := fun _ => {} }
    ProbOracleComp.runWith oracle ((branchOracle k₁ yesM).runConfigFrom
        (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query
          (spec := fun _ : Operation × List Bool => List Bool) (op, word)) 1 startCfg) s =
      PMF.pure (haltCfg, s) := by
  intro startCfg haltCfg
  let actNo : Turing.Action (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) :=
    { inputTape := 0
      workTapes := fun _ => (none, 0)
      output := some false
      state := none }
  have hflSym : startCfg.tapes.workTapeSymbols (flagTape k₁ k₂) ≠ some true := by
    simp [startCfg, Cfg.workTapeSymbols, hfl]
  have hst : startCfg.tapes.state = some (.inl ()) := rfl
  dsimp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom]
  rw [hst]
  dsimp only [branchOracle]
  simp only [hflSym, ↓reduceIte]
  have hact : startCfg.step actNo (fun _ => none) (fun _ => 0) = haltCfg := by
    refine Config.ext (Cfg.ext rfl rfl ?_ ?_ (by simp [actNo, startCfg, haltCfg,
        Config.step, Turing.Action.apply])) rfl
    · apply funext_layout <;> simp [actNo, startCfg, haltCfg, Config.step,
        Turing.Action.apply_workTapes]
    · apply funext_layout <;> simp [actNo, startCfg, haltCfg, Config.step,
        Turing.Action.apply_workTapePos]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_sample, ProbComp.eval_uniform, PMF.bind_map, Function.comp_def,
    Prod.map, ProbOracleComp.runWith_pure, PMF.bind_const]
  exact congrArg (fun x => PMF.pure (x, s)) hact

private theorem runWith_branchOracle_start {k₁ k₂ : ℕ} {S₂ Operation State : Type}
    [DecidableEq Operation] (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    {input : List Bool} (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (condVal : Bool) (hfl : F 0 = if condVal = true then some true else none)
    (fuel : ℕ) (s : State) :
    let startCfg : Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input :=
      { tapes :=
          { state := some (.inl ())
            inputPos := 1
            workTapes := layout W (fun _ _ => none) F
            workTapePos := layout P (fun _ => 0) 0
            output := [] }
        channels := fun _ => {} }
    ProbOracleComp.runWith oracle ((branchOracle k₁ yesM).runOracleConfigFrom (1 + fuel) startCfg)
        s =
      if condVal then
        (ProbOracleComp.runWith oracle
          (yesM.runOracleConfigFrom fuel (yesM.initialConfig input)) s).map
          (Prod.map (embedBranchCfg W P F) id)
      else
        PMF.pure
          ( { tapes :=
                { state := none
                  inputPos := 1
                  workTapes := layout W (fun _ _ => none) F
                  workTapePos := layout P (fun _ => 0) 0
                  output := [false] }
              channels := fun _ => {} },
            s ) := by
  intro startCfg
  dsimp only [MultiTapePTM.runOracleConfigFrom, MultiTapePTM.runConfigFrom]
  rw [MultiTapeMachine.runConfigFrom_add, ProbOracleComp.runWith_bind]
  cases condVal with
  | true =>
    have hs1 :=
      runWith_branchOracle_yes_step (input := input) yesM oracle W P F (by simpa using hfl) s
    dsimp only [MultiTapePTM.runConfigFrom] at hs1
    rw [hs1, PMF.pure_bind]
    simp only [↓reduceIte]
    change ProbOracleComp.runWith oracle ((branchOracle k₁ yesM).runConfigFrom
        (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query
          (spec := fun _ : Operation × List Bool => List Bool) (op, word)) fuel
        (embedBranchCfg W P F (yesM.initialConfig input))) s = _
    rw [runConfigFrom_branchOracle_yes, ProbOracleComp.runWith_map]
    rfl
  | false =>
    have hs1 :=
      runWith_branchOracle_no_step (input := input) yesM oracle W P F (by simpa using hfl) s
    dsimp only [MultiTapePTM.runConfigFrom] at hs1
    rw [hs1, PMF.pure_bind]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change ProbOracleComp.runWith oracle ((branchOracle k₁ yesM).runConfigFrom
        (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query
          (spec := fun _ : Operation × List Bool => List Bool) (op, word)) fuel _) s = _
    rw [runConfigFrom_branchOracle_halted yesM _ _ fuel _ rfl, ProbOracleComp.runWith_pure]

private theorem runWith_prepCond {k₁ k₂ : ℕ} {S₁ Operation State : Type} [DecidableEq Operation]
    (tm₁ : MultiTapeTM k₁ Bool S₁) (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (t : ℕ) {input : List Bool}
    (cfg : Config (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) Operation input) (s : State) :
    ProbOracleComp.runWith oracle
        ((ofDeterministic (condPrepTM tm₁ k₂) :
          MultiTapePTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) Operation).runOracleConfigFrom
          t cfg) s =
      PMF.pure ({ cfg with tapes := (condPrepTM tm₁ k₂).runFrom cfg.tapes t }, s) := by
  rw [ProbOracleComp.runWith_eq_run_interpret]
  exact run_interpret_runConfigFrom_ofDeterministic (condPrepTM tm₁ k₂)
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query
      (spec := fun _ : Operation × List Bool => List Bool) (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (Probability.PMF.uniformOfFintype Bool)
    (fun st => by
      rw [← ProbOracleComp.runWith_eq_run_interpret (oracle := oracle)
        (program := ProbOracleComp.sample (ProbComp.uniform Bool)) (s := st)]
      simp [ProbOracleComp.runWith_sample, ProbComp.eval_uniform])
    t cfg s

private theorem runWith_condFalse_prep {k₁ k₂ : ℕ} {S₁ Operation : Type}
    (tm₁ : MultiTapeTM k₁ Bool S₁) (input : List Bool) (condVal : Bool) (tc : ℕ)
    (hcomp₁ : (tm₁.runFrom (tm₁.initCfg input) tc).Halted ∧
      (tm₁.runFrom (tm₁.initCfg input) tc).output = encBool condVal) :
    let prep : MultiTapePTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) Operation :=
      ofDeterministic (condPrepTM tm₁ k₂)
    let cEnd := tm₁.runFrom (tm₁.initCfg input) tc
    (condPrepTM tm₁ k₂).runFrom (prep.initialConfig input).tapes (tc + (input.length + 2)) =
        { state := none, inputPos := 1,
          workTapes := layout cEnd.workTapes (fun _ _ => none) (flagOf cEnd),
          workTapePos := layout cEnd.workTapePos (fun _ => 0) 0, output := [] } ∧
      flagOf cEnd 0 = if condVal = true then some true else none := by
  intro prep cEnd
  have hinitPrep : (prep.initialConfig input).tapes = embedCondCfg k₂ (tm₁.initCfg input) := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · apply funext_layout <;> simp [prep, condPrepTM, initialConfig, Cfg.init,
        MultiTapeNTM.initCfg, embedCondCfg, flagOf]
    · apply funext_layout <;> simp [prep, condPrepTM, initialConfig, Cfg.init,
        MultiTapeNTM.initCfg, embedCondCfg]
  refine ⟨by rw [hinitPrep, runFrom_condPrepTM tm₁ k₂ tc (tm₁.initCfg input) hcomp₁.1], ?_⟩
  have hnone : cEnd.state.isNone = true := Option.isNone_iff_eq_none.mpr hcomp₁.1
  have hout₁ : cEnd.output = [condVal] := by simpa [cEnd, encBool_apply] using hcomp₁.2
  unfold flagOf; rw [hnone, hout₁]; cases condVal <;> simp

private theorem runWith_condFalse_seq_eq {k₁ k₂ : ℕ} {S₁ S₂ Operation State : Type}
    [DecidableEq Operation] (tm₁ : MultiTapeTM k₁ Bool S₁)
    (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (input : List Bool) (condVal : Bool) (tc ty : ℕ) (s : State)
    (hcomp₁ : (tm₁.runFrom (tm₁.initCfg input) tc).Halted ∧
      (tm₁.runFrom (tm₁.initCfg input) tc).output = encBool condVal)
    (hyesHalt : ∀ final ∈ (ProbOracleComp.runWith oracle
      (yesM.runOracleConfigFrom ty (yesM.initialConfig input)) s).support,
      final.1.tapes.state = none) :
    let prep : MultiTapePTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) Operation :=
      ofDeterministic (condPrepTM tm₁ k₂)
    let branch := branchOracle k₁ yesM
    let cEnd := tm₁.runFrom (tm₁.initCfg input) tc
    let branchStart : Config (k₁ + k₂ + 1) Bool (Unit ⊕ S₂) Operation input :=
      { tapes :=
          { state := some (.inl ())
            inputPos := 1
            workTapes := layout cEnd.workTapes (fun _ _ => none) (flagOf cEnd)
            workTapePos := layout cEnd.workTapePos (fun _ => 0) 0
            output := [] }
        channels := fun _ => {} }
    ProbOracleComp.runWith oracle
        ((prep.seq branch).runOracleConfigFrom (tc + (input.length + 2) + (1 + ty))
          ((prep.seq branch).initialConfig input)) s =
      (ProbOracleComp.runWith oracle
        (branch.runOracleConfigFrom (1 + ty) branchStart) s).map
        (fun x => (Sequential.right x.1, x.2)) := by
  intro prep branch cEnd branchStart
  obtain ⟨hprepTapes, _⟩ := runWith_condFalse_prep (k₂ := k₂) (Operation := Operation)
    tm₁ input condVal tc hcomp₁
  have hstepStart := runWith_branchOracle_start (input := input) yesM oracle
    cEnd.workTapes cEnd.workTapePos (flagOf cEnd) condVal (by
      obtain ⟨_, hfl⟩ := runWith_condFalse_prep (k₂ := k₂) (Operation := Operation)
        tm₁ input condVal tc hcomp₁
      exact hfl) ty s
  have hstart : Sequential.start branch
      { prep.initialConfig input with
        tapes := (condPrepTM tm₁ k₂).runFrom (prep.initialConfig input).tapes
          (tc + (input.length + 2)) } = branchStart := by
    rw [hprepTapes]
    rfl
  have hseq := run_interpret_runConfigFrom_seq prep branch
    (ProbOracleComp.sample (ProbComp.uniform Bool)) (fun op word => ProbOracleComp.query (op, word))
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle)
    (prep.initialConfig input) (tc + (input.length + 2)) (1 + ty) s
    (fun r hr => by
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hr
      change r ∈ (ProbOracleComp.runWith oracle (prep.runOracleConfigFrom _ _) s).support at hr
      rw [runWith_prepCond, PMF.mem_support_pure_iff] at hr
      subst hr
      dsimp only [prep]
      simp [hprepTapes])
    (fun r hr f hf => by
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hr hf
      change r ∈ (ProbOracleComp.runWith oracle (prep.runOracleConfigFrom _ _) s).support at hr
      rw [runWith_prepCond, PMF.mem_support_pure_iff] at hr
      subst hr
      rw [hstart] at hf
      change f ∈
        (ProbOracleComp.runWith oracle (branch.runOracleConfigFrom _ branchStart) s).support at hf
      rw [hstepStart] at hf
      cases hc : condVal <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at hf
      · rw [PMF.mem_support_pure_iff] at hf
        subst hf
        rfl
      · rw [PMF.mem_support_map_iff] at hf
        obtain ⟨f₀, hf₀, rfl⟩ := hf
        change (f₀.1.tapes.state.map Sum.inr) = none
        rw [hyesHalt f₀ hf₀]
        rfl)
  simp only [← ProbOracleComp.runWith_eq_run_interpret] at hseq
  change ProbOracleComp.runWith oracle ((prep.seq branch).runOracleConfigFrom
      (tc + (input.length + 2) + (1 + ty)) (Sequential.left branch (prep.initialConfig input))) s =
      (ProbOracleComp.runWith oracle
        (prep.runOracleConfigFrom (tc + (input.length + 2)) (prep.initialConfig input)) s).bind
        (fun result => (ProbOracleComp.runWith oracle
          (branch.runOracleConfigFrom (1 + ty) (Sequential.start branch result.1)) result.2).map
          (fun x => (Sequential.right x.1, x.2))) at hseq
  rw [runWith_prepCond, PMF.pure_bind, hstart] at hseq
  exact hseq

private theorem runWith_condFalse_seq {k₁ k₂ : ℕ} {S₁ S₂ Operation State : Type}
    [DecidableEq Operation] (tm₁ : MultiTapeTM k₁ Bool S₁)
    (yesM : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT State PMF (List Bool))
    (input : List Bool) (condVal : Bool) (tc ty : ℕ) (s : State)
    (hcomp₁ : (tm₁.runFrom (tm₁.initCfg input) tc).Halted ∧
      (tm₁.runFrom (tm₁.initCfg input) tc).output = encBool condVal)
    (hyesHalt : ∀ final ∈ (ProbOracleComp.runWith oracle
      (yesM.runOracleConfigFrom ty (yesM.initialConfig input)) s).support,
      final.1.tapes.state = none) :
    let prep : MultiTapePTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) Operation :=
      ofDeterministic (condPrepTM tm₁ k₂)
    let branch := branchOracle k₁ yesM
    let cEnd := tm₁.runFrom (tm₁.initCfg input) tc
    ProbOracleComp.runWith oracle
        ((prep.seq branch).runOracleConfigFrom (tc + input.length + 2 + (1 + ty))
          ((prep.seq branch).initialConfig input)) s =
      if condVal then
        (ProbOracleComp.runWith oracle
          (yesM.runOracleConfigFrom ty (yesM.initialConfig input)) s).map
          (fun x => (Sequential.right
            (embedBranchCfg cEnd.workTapes cEnd.workTapePos (flagOf cEnd) x.1), x.2))
      else
        PMF.pure
          (Sequential.right
            { tapes :=
                { state := none
                  inputPos := 1
                  workTapes := layout cEnd.workTapes (fun _ _ => none) (flagOf cEnd)
                  workTapePos := layout cEnd.workTapePos (fun _ => 0) 0
                  output := [false] }
              channels := fun _ => {} }, s) := by
  intro prep branch cEnd
  obtain ⟨_, hflVal⟩ := runWith_condFalse_prep (k₂ := k₂) (Operation := Operation)
    tm₁ input condVal tc hcomp₁
  have hstepStart := runWith_branchOracle_start (input := input) yesM oracle
    cEnd.workTapes cEnd.workTapePos (flagOf cEnd) condVal hflVal ty s
  have hseq := runWith_condFalse_seq_eq tm₁ yesM oracle input condVal tc ty s hcomp₁ hyesHalt
  dsimp only at hseq
  rw [hstepStart] at hseq
  rw [show tc + input.length + 2 + (1 + ty) = tc + (input.length + 2) + (1 + ty) by omega, hseq]
  cases condVal
  · simp
  · simp only [↓reduceIte, PMF.map_comp]
    rfl

/-- Branch on a deterministic Boolean guard `cond a` for a halting oracle program `yes a`,
returning `false` when `cond a = false` without issuing external queries. -/
theorem ComputesOracleInTimeOn.condFalse {Operation α : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {cond : α → Bool} {tc sc ty : α → ℕ}
    {yes : α → WordOracleComp Operation Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesOracleInTimeOn input encBool ty yes) :
    ComputesOracleInTimeOn input encBool
      (fun a => tc a + (input a).length + 2 + (1 + ty a))
      (fun a => if cond a then yes a else pure false) := by
  obtain ⟨k₁, S₁, hfin₁, tm₁, htm₁⟩ := hcond
  obtain ⟨hops, k₂, S₂, hfin₂, yesM, hyesM⟩ := hyes
  let prep : MultiTapePTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) Operation :=
    ofDeterministic (condPrepTM tm₁ k₂)
  refine ⟨hops, k₁ + k₂ + 1, _, inferInstance, prep.seq (branchOracle k₁ yesM),
    fun a State oracle s => ?_⟩
  have hrun := runWith_condFalse_seq tm₁ yesM oracle (input a) (cond a) (tc a) (ty a) s
    ((htm₁ a).runFrom_of_le (le_rfl : tc a ≤ tc a)) (hyesM a State oracle s).2
  dsimp only
  refine ⟨?_, ?_⟩
  · have hout := congrArg (PMF.map (Prod.map (fun c => c.tapes.output) id)) hrun
    rw [← ProbOracleComp.runWith_map, ← MultiTapePTM.runOracle_eq_map] at hout
    rw [hout]
    cases cond a with
    | true =>
      simp only [↓reduceIte, PMF.map_comp]
      have hmain := (hyesM a State oracle s).1
      conv_rhs at hmain => rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
      rw [hmain]
      congr 1 with x : 1
    | false =>
      simp [encBool_apply, Sequential.right]
  · intro final hfinal
    rw [hrun] at hfinal
    cases hc : cond a <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at hfinal
    · rw [PMF.mem_support_pure_iff] at hfinal; subst hfinal; rfl
    · rw [PMF.mem_support_map_iff] at hfinal
      obtain ⟨f₀, hf₀, rfl⟩ := hfinal
      change ((f₀.1.tapes.state.map Sum.inr).map Sum.inr) = none
      rw [(hyesM a State oracle s).2 f₀ hf₀]; rfl

end CondOracleFalse

end Cslib.Probability
