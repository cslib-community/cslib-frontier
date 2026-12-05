/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Concrete time combinators and adversary resources for encryption

Shared explicit-time halting combinators (`computesInTimeOn_keep_input`,
`computesInTimeOn_bind_with`, `computesInTimeOn_map_with`, `computesInTimeOn_condFalse`,
`computesOracleInTimeOn_keep_input`, `computesOracleInTimeOn_condFalse`,
`computesOracleInTimeAndQueriesOn_condFalse`) and concrete adversary time predicates
(`AdversaryWithinTime`, `LoRAdversaryWithinTime`) used by concrete `(t, q, ε)` lattice and
ML-KEM IND-CPA reductions.

Every construction builds directly from halting `MultiTapePTM` machines and `MultiTapePTM.seq` /
`MultiTapePTM.orElse`, with explicit linear-in-length and linear-in-time overhead bounds and no
dependency on `ComputesTidily`. Under `#5285` and `#11120`, `Game.WithinTimeUpTo`,
`Game.WithinTimeAndQueries`, `AdversaryWithinTime`, and `LoRAdversaryWithinTime` bound per-`κ` step
(and query) schedules without bounding finite control (`states` / `tapes`), so reductions using them
give finite conditional resource transfers and not standalone asymptotic `IsPPT` recovery.
-/

@[expose] public section

open Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapeMachine Turing.MultiTapePTM

namespace Cslib.Crypto.Encryption

open scoped NNReal

/-! ### Deterministic polynomial bounds -/

/-- Unwrap a `ComputableInPolyTime` witness into a uniform `ComputableInTimeAndSpace` witness
with explicit polynomial constants `(c, d)` in `((encIn a).length + 1)`. -/
theorem computableInPolyTime_exists_timeAndSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (h : ComputableInPolyTime f encIn encOut) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((encIn a).length + 1) ^ d)
      (fun a => c * ((encIn a).length + 1) ^ d) := by
  obtain ⟨t, s, ht, hs, hcomp⟩ := h.exists_bounds
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨max ct cs, max dt ds, hcomp.mono ?_ ?_⟩
  · intro a
    calc
      t ((encIn a).length) ≤ ct * ((encIn a).length + 1) ^ dt := hct _
      _ ≤ max ct cs * ((encIn a).length + 1) ^ max dt ds :=
        Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  · intro a
    calc
      s ((encIn a).length) ≤ cs * ((encIn a).length + 1) ^ ds := hcs _
      _ ≤ max ct cs * ((encIn a).length + 1) ^ max dt ds :=
        Nat.mul_le_mul (le_max_right _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))

/-! ### Input-retaining halting combinators -/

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

private theorem step_delimitInput_read_some (k : ℕ) (xs out : List Bool)
    {i : ℕ} (hi : i < xs.length) :
    (delimitInputTM k).step
        (blankTapes k xs (some .read) ⟨i + 1, by omega⟩ out) =
      blankTapes k xs (some (.emit xs[i])) ⟨i + 1, by omega⟩ (out ++ [true]) := by
  have hsym : (blankTapes k xs (some .read) ⟨i + 1, by omega⟩ out).inputSymbol = some xs[i] := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp [blankTapes, inputAt, List.getElem?_eq_getElem hi]
  rw [MultiTapeTM.step_of_state (show (blankTapes k xs (some .read) ⟨i + 1, by omega⟩ out).state =
    some .read from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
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
    (show (blankTapes k xs (some .read) ⟨xs.length + 1, by omega⟩ out).state = some .read from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
  tm_step [delimitInputTr, blankTapes]

private theorem step_delimitInput_rewind_succ (k : ℕ) (xs out : List Bool)
    {i : ℕ} (hi : i < xs.length) :
    (delimitInputTM k).step
        (blankTapes k xs (some .rewind) ⟨i + 1, by omega⟩ out) =
      blankTapes k xs (some .rewind) ⟨i, by omega⟩ out := by
  have hsym : (blankTapes k xs (some .rewind) ⟨i + 1, by omega⟩ out).inputSymbol = some xs[i] := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp [blankTapes, inputAt, List.getElem?_eq_getElem hi]
  rw [MultiTapeTM.step_of_state
    (show (blankTapes k xs (some .rewind) ⟨i + 1, by omega⟩ out).state = some .rewind from rfl)]
  simp only [delimitInputTM, MultiTapeTM.tr_ofTr]
  rw [hsym]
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
theorem computesOracleInTimeOn_keep_input {Operation α β : Type} [DecidableEq Operation]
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

/-- Retain the encoded caller input beside the output of an explicit-time halting closed
program, charging `3 * (input a).length + 2` deterministic prefix steps. -/
theorem computesInTimeOn_keep_input {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {t : α → ℕ} {program : α → ProbComp β}
    (hprogram : ComputesInTimeOn input output t program) :
    ComputesInTimeOn input (encProd input output)
      (fun a => 3 * (input a).length + 2 + t a)
      (fun a => (fun b => (a, b)) <$> program a) := by
  have hk := computesOracleInTimeOn_keep_input
    (hprogram.computesOracleInTimeOn (Operation := Empty))
  have hc : ComputesOracleInTimeOn (Operation := Empty) input (encProd input output)
      (fun a => 3 * (input a).length + 2 + t a)
      (fun a => ProbOracleComp.sample ((fun b => (a, b)) <$> program a)) :=
    hk.congr (program' := fun a => ProbOracleComp.sample ((fun b => (a, b)) <$> program a))
      fun a _ _ _ => by simp only [ProbOracleComp.sample_map]
  exact hc.computesInTimeOn

/-- Dependent sequential composition of explicit-time halting closed programs, retaining `a`
across `first` and passing `(a, b)` to `second` in
`6 * (input a).length + 2 * t₁ a + t₂' a + 8` steps. -/
theorem computesInTimeOn_bind_with {α β γ : Type} {input : α ↪ List Bool}
    {left : β ↪ List Bool} {right : γ ↪ List Bool}
    {t₁ t₂' : α → ℕ} {t₂ : α × β → ℕ}
    {first : α → ProbComp β} {second : α → β → ProbComp γ}
    (hfirst : ComputesInTimeOn input left t₁ first)
    (hsecond : ComputesInTimeOn (encProd input left) right t₂ (fun p => second p.1 p.2))
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ (a, b) ≤ t₂' a) :
    ComputesInTimeOn input right
      (fun a => 6 * (input a).length + 2 * t₁ a + t₂' a + 8)
      (fun a => do
        let b ← first a
        second a b) := by
  have hkeep := computesInTimeOn_keep_input hfirst
  have hbind := hkeep.bind hsecond fun a p hp => by
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      (by simpa [ProbComp.eval_map] using hp)
    exact ht₂ a b hb
  refine (hbind.mono fun a => by omega).congr fun a => ?_
  simp [ProbComp.eval_bind]

/-- Dependent deterministic postprocessing of an explicit-time halting closed program. -/
theorem computesInTimeOn_map_with {α β γ : Type} {input : α ↪ List Bool}
    {left : β ↪ List Bool} {right : γ ↪ List Bool}
    {tp tf' : α → ℕ} {tf sf : α × β → ℕ}
    {program : α → ProbComp β} {f : α → β → γ}
    (hprogram : ComputesInTimeOn input left tp program)
    (hf : ComputableInTimeAndSpace (fun p : α × β => f p.1 p.2) (encProd input left) right tf sf)
    (htf : ∀ a b, b ∈ (ProbComp.eval (program a)).support → tf (a, b) ≤ tf' a) :
    ComputesInTimeOn input right
      (fun a => 6 * (input a).length + 2 * tp a + tf' a + 8)
      (fun a => f a <$> program a) := by
  simpa only [bind_pure_comp] using
    computesInTimeOn_bind_with (second := fun a b => pure (f a b)) hprogram
      hf.computesInTimeOn htf

end KeepInput

/-! ### Deterministic Boolean branching (`if cond a then yes a else pure false`) -/

section CondFalse

/-- Run `yes a` when a deterministic Boolean guard `cond a` holds, and return `false` otherwise,
via `MultiTapePTM.orElse` and `Bool.not` with explicit halting overhead. -/
theorem computesInTimeOn_condFalse {α : Type} {input : α ↪ List Bool}
    {cond : α → Bool} {tc sc : α → ℕ} {ty : α → ℕ}
    {yes : α → ProbComp Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesInTimeOn input encBool ty yes)
    {cNot : ℕ}
    (hNot : ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => cNot) (fun _ => 0)) :
    ComputesInTimeOn input encBool
      (fun a => 2 * (2 * tc a + cNot + 4 + ((input a).length + 2 + (2 * ty a + cNot + 4))) +
        cNot + 4)
      (fun a => if cond a then yes a else pure false) := by
  let notCond : α → ProbComp Bool := fun a => pure (!cond a)
  let notYes : α → ProbComp Bool := fun a => Bool.not <$> yes a
  have hnc : ComputesInTimeOn input encBool (fun a => 2 * tc a + cNot + 4) notCond := by
    have h := (hcond.computesInTimeOn.map hNot (tf' := fun _ => cNot) fun _ _ _ => le_rfl).congr
      (program' := notCond) fun a => by simp [notCond]
    exact h
  have hny : ComputesInTimeOn input encBool (fun a => 2 * ty a + cNot + 4) notYes :=
    hyes.map hNot fun _ _ _ => le_rfl
  obtain ⟨k₁, S₁, _, m₁, hm₁⟩ := hnc
  obtain ⟨k₂, S₂, _, m₂, hm₂⟩ := hny
  let M := m₁.orElse m₂
  let tOr : α → ℕ := fun a =>
    (2 * tc a + cNot + 4) + ((input a).length + 2 + (2 * ty a + cNot + 4))
  have hor : ComputesInTimeOn input encBool tOr
      (fun a => if !cond a then pure true else notYes a) := by
    refine ⟨k₁ + k₂ + 1, _, inferInstance, M, fun a => ?_⟩
    refine ⟨?_, MultiTapePTM.orElse_halted m₁ m₂ (input a) _ _ (hm₁ a).2 (hm₂ a).2⟩
    rw [MultiTapePTM.eval_runClosed_orElse m₁ m₂ (input a) _ _ (hm₁ a).2 (hm₂ a).2,
      ← (hm₁ a).1, ← (hm₂ a).1]
    simp only [notCond, ProbComp.eval_pure, PMF.pure_map]
    cases cond a <;> simp [encBool_apply, PMF.pure_map]
  have hfin := hor.map hNot (tf' := fun _ => cNot) fun _ _ _ => le_rfl
  refine hfin.congr fun a => ?_
  cases cond a <;> simp [notYes, Functor.map_map]

end CondFalse

/-! ### Deterministic Boolean branching for halting oracle computations -/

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
  split_ifs <;> rfl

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
      let act : Turing.Action (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) :=
        { inputTape := -1, workTapes := fun _ => (none, 0), output := none,
          state := some (.inr true) }
      have hap : act.apply cfg =
          { state := some (.inr true), inputPos := moveInputPos pos .neg, workTapes := w,
            workTapePos := wp, output := [] } := by
        refine Cfg.ext rfl rfl ?_ ?_ (by simp [act, cfg, Turing.Action.apply])
        · funext j; simp [act, cfg, Turing.Action.apply_workTapes]
        · funext j; simp [act, cfg, Turing.Action.apply_workTapePos]
      rw [show act.apply cfg = _ from hap]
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
  let act : Turing.Action (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ Bool) :=
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none,
      state := some (.inr true) }
  have hap : act.apply cfg =
      { state := some (.inr true), inputPos := moveInputPos pos .neg, workTapes := w,
        workTapePos := wp, output := [] } := by
    refine Cfg.ext rfl rfl ?_ ?_ (by simp [act, cfg, Turing.Action.apply])
    · funext j; simp [act, cfg, Turing.Action.apply_workTapes]
    · funext j; simp [act, cfg, Turing.Action.apply_workTapePos]
  rw [show act.apply cfg = _ from hap]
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
theorem computesOracleInTimeOn_condFalse {Operation α : Type} [DecidableEq Operation]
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

/-- Joint `(t, q)` branching for a deterministic Boolean guard: when `cond a` holds, run `yes a`
within time `tc + input.length + 2 + (1 + ty)` and `qy` queries; otherwise return `false` with `0`
queries. -/
theorem computesOracleInTimeAndQueriesOn_condFalse {Operation α : Type} [DecidableEq Operation]
    {input : α ↪ List Bool} {cond : α → Bool} {tc sc ty qy : α → ℕ}
    {yes : α → WordOracleComp Operation Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesOracleInTimeAndQueriesOn input encBool ty qy yes) :
    ComputesOracleInTimeAndQueriesOn input encBool
      (fun a => tc a + (input a).length + 2 + (1 + ty a)) qy
      (fun a => if cond a then yes a else pure false) := by
  refine ⟨computesOracleInTimeOn_condFalse hcond hyes.1, fun a => ?_⟩
  cases hc : cond a with
  | true => simpa [hc] using hyes.2 a
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure false (qy a)

end CondOracleFalse

/-! ### Concrete two-stage PKE adversary resource bounds -/

section ConcreteAdversary

/-- Explicit halting-time resource predicate for a two-stage `AdversaryOf Msg` at security
parameter `κ`, bounded by budget `r = (tC, tG)` when given public keys of length at most
`pkLen κ` and challenge ciphertexts of length at most `ctLen κ`.

`tC` bounds the step schedule `T₁` of `adversary.choose` on `(κ, pk)` for `pk.length ≤ pkLen κ`
(and hence bounds the encoded `ChoiceOut` length `≤ tC`, so saved adversary state and chosen
messages have length `≤ tC`). `tG` bounds the step schedule `T₂` of `adversary.guess` on
`(κ, st, ct)` whenever `st.length ≤ tC` and `ct.length ≤ ctLen κ`. -/
def AdversaryWithinTime {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen ctLen : ℕ → ℕ) (κ : ℕ) (r : ℕ × ℕ) (adversary : AdversaryOf Msg) : Prop :=
  (∃ T₁ : ℕ → ℕ → ℕ, (∀ m ≤ pkLen κ, T₁ κ m ≤ r.1) ∧
    ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) ∧
  (∃ T₂ : ℕ → ℕ → ℕ → ℕ,
    (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLen κ, T₂ κ l₁ l₂ ≤ r.2) ∧
    ComputesInTimeOn encGuessInput encBool
      (fun ⟨k, st, ct⟩ => T₂ k st.length ct.length)
      (fun ⟨k, st, ct⟩ => adversary.guess k st ct))

/-- Monotonicity of `AdversaryWithinTime` in the second-stage time budget `r.2`. -/
theorem AdversaryWithinTime.mono_guess {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkLen ctLen : ℕ → ℕ} {κ : ℕ} {tC tG tG' : ℕ} {adversary : AdversaryOf Msg}
    (h : AdversaryWithinTime encMsg pkLen ctLen κ (tC, tG) adversary)
    (hle : tG ≤ tG') :
    AdversaryWithinTime encMsg pkLen ctLen κ (tC, tG') adversary := by
  rcases h with ⟨h₁, ⟨T₂, hT₂, hcomp₂⟩⟩
  exact ⟨h₁, ⟨T₂, fun l₁ hl₁ l₂ hl₂ => (hT₂ l₁ hl₁ l₂ hl₂).trans hle, hcomp₂⟩⟩

/-- Every uniform strict PPT two-stage adversary satisfies `AdversaryWithinTime` for
polynomially bounded schedules `(r₁, r₂)` whenever the public-key and ciphertext length bounds
`pkLen`, `ctLen` are polynomially bounded in `κ`. -/
theorem AdversaryWithinTime.of_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkLen ctLen : ℕ → ℕ}
    (hpk : PolyBounded id pkLen) (hct : PolyBounded id ctLen)
    {adversary : AdversaryOf Msg} (hadversary : adversary.IsPPT encMsg) :
    ∃ r₁ r₂ : ℕ → ℕ, PolyBounded id r₁ ∧ PolyBounded id r₂ ∧
      ∀ κ, AdversaryWithinTime encMsg pkLen ctLen κ (r₁ κ, r₂ κ) adversary := by
  obtain ⟨T₁, hT₁pb, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hadversary.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hT₁pb.exists_le
  obtain ⟨t₂, ht₂pb, ht₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadversary.guess
  obtain ⟨c₂, d₂, hc₂⟩ := ht₂pb.exists_le
  let r₁ : ℕ → ℕ := fun κ => c₁ * (κ + pkLen κ + 1) ^ d₁
  let T₂ : ℕ → ℕ → ℕ → ℕ := fun κ l₁ l₂ => c₂ * (4 * κ + 2 * l₁ + l₂ + 9) ^ d₂
  let r₂ : ℕ → ℕ := fun κ => T₂ κ (r₁ κ) (ctLen κ)
  have hr₁_pb : PolyBounded id r₁ := by
    have hsum : PolyBounded id (fun κ => κ + pkLen κ) := PolyBounded.self.add hpk
    exact (PolyBounded.const c₁).mul ((hsum.add (PolyBounded.const 1)).pow d₁)
  have hr₂_pb : PolyBounded id r₂ := by
    have hsum : PolyBounded id (fun κ => 4 * κ + 2 * r₁ κ + ctLen κ) :=
      ((PolyBounded.const 4).mul PolyBounded.self).add
        ((PolyBounded.const 2).mul hr₁_pb) |>.add hct
    exact (PolyBounded.const c₂).mul ((hsum.add (PolyBounded.const 9)).pow d₂)
  refine ⟨r₁, r₂, hr₁_pb, hr₂_pb, fun κ => ?_⟩
  refine ⟨⟨T₁, fun m hm => ?_, hT₁⟩, ⟨T₂, fun l₁ hl₁ l₂ hl₂ => ?_, ?_⟩⟩
  · refine (hc₁ (κ, m)).trans ?_
    exact Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
  · refine Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left ?_ d₂)
    omega
  · refine ht₂.mono fun p => (hc₂ p).trans ?_
    have hlen : (encGuessInput p).length + 1 ≤
        4 * p.1 + 2 * p.2.1.length + p.2.2.length + 9 := by
      have h1 : (encGuessInput p).length =
          2 * p.1 + 1 + (2 * p.2.1.length + 1 + p.2.2.length) := by
        enc_len [encGuessInput]
      omega
    exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hlen d₂)

/-- Compose the first stage `adversary.choose (sec a) (pk a)` with a halting continuation `cont`,
tracking explicit step schedules for `sec`, `pk`, and `cont`. -/
theorem computesInTimeOn_chooseAndBind {α Msg γ : Type} {input : α ↪ List Bool}
    {encMsg : Msg ↪ List Bool} {output : γ ↪ List Bool}
    {sec : α → ℕ} {pk : α → List Bool} {tPrep sPrep : α → ℕ}
    {T₁ : ℕ → ℕ → ℕ} {tCont : α × ChoiceOut Msg → ℕ} {tCont' : α → ℕ}
    {adversary : AdversaryOf Msg} {cont : α → ChoiceOut Msg → ProbComp γ}
    (hprep : ComputableInTimeAndSpace (fun a => (sec a, pk a)) input (encProd encUnary encBits)
      tPrep sPrep)
    (hchoose : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (hcont : ComputesInTimeOn (encProd input (encChoiceOut encMsg)) output tCont
      (fun q => cont q.1 q.2))
    (hbound : ∀ a choice, choice ∈ (ProbComp.eval (adversary.choose (sec a) (pk a))).support →
      tCont (a, choice) ≤ tCont' a) :
    ComputesInTimeOn input output
      (fun a => 6 * (input a).length +
        2 * (2 * tPrep a + T₁ (sec a) (pk a).length + 4) + tCont' a + 8)
      (fun a => do
        let choice ← adversary.choose (sec a) (pk a)
        cont a choice) := by
  have h1 : ComputesInTimeOn input (encChoiceOut encMsg)
      (fun a => 2 * tPrep a + T₁ (sec a) (pk a).length + 4)
      (fun a => adversary.choose (sec a) (pk a)) :=
    hchoose.preprocess hprep
  exact computesInTimeOn_bind_with h1 hcont hbound

/-- Compose the second stage `adversary.guess (sec a) (st a) (ct a)` with a final XOR against
`bit a`, charging an explicit halting schedule over deterministic input preparation and XOR. -/
theorem computesInTimeOn_guessXor {α Msg : Type} {input : α ↪ List Bool}
    {sec : α → ℕ} {st ct : α → List Bool} {bit : α → Bool}
    {tPrep sPrep : α → ℕ} {T₂ : ℕ → ℕ → ℕ → ℕ} {adversary : AdversaryOf Msg}
    (hprep : ComputableInTimeAndSpace (fun a => (sec a, st a, ct a)) input encGuessInput
      tPrep sPrep)
    (hguess : ComputesInTimeOn encGuessInput encBool
      (fun ⟨k, st, ct⟩ => T₂ k st.length ct.length)
      (fun ⟨k, st, ct⟩ => adversary.guess k st ct))
    (hbit : ComputableInPolyTime bit input encBool) :
    ∃ cXor dXor : ℕ,
      ComputesInTimeOn input encBool
        (fun a => 6 * (input a).length +
          2 * (2 * tPrep a + T₂ (sec a) (st a).length (ct a).length + 4) +
          cXor * ((input a).length + 2) ^ dXor + 8)
        (fun a => do
          let guess ← adversary.guess (sec a) (st a) (ct a)
          return guess ^^ bit a) := by
  have hg : ComputesInTimeOn input encBool
      (fun a => 2 * tPrep a + T₂ (sec a) (st a).length (ct a).length + 4)
      (fun a => adversary.guess (sec a) (st a) (ct a)) :=
    hguess.preprocess hprep
  have hfn : ComputableInPolyTime (fun p : α × Bool => p.2 ^^ bit p.1)
      (encProd input encBool) encBool := by
    let hx : ComputableInPolyTime (fun q : Bool × Bool => q.1 ^^ q.2)
        (encProd encBool encBool) encBool :=
      ComputableInPolyTime.of_finite (fun q : Bool × Bool => q.1 ^^ q.2)
    exact hx.comp
      ((ComputableInPolyTime.snd input encBool).prod
        (hbit.comp (ComputableInPolyTime.fst input encBool)))
  obtain ⟨cXor, dXor, hXor⟩ :=
    computableInPolyTime_exists_timeAndSpace hfn
  refine ⟨cXor * 2 ^ dXor, dXor,
    (computesInTimeOn_map_with (f := fun a b => b ^^ bit a) hg hXor
      (tf' := fun a => cXor * 2 ^ dXor * ((input a).length + 2) ^ dXor) fun a b _ => ?_).congr
    fun a => by simp [bind_pure_comp]⟩
  have h1 : (encProd input encBool (a, b)).length =
      2 * (input a).length + 1 + (encBool b).length := by
    simp only [encProd_apply, List.length_append, length_delimit]
  have h2 : (encBool b).length = 1 := encBool_apply b ▸ rfl
  have h3 : (encProd input encBool (a, b)).length + 1 ≤ 2 * ((input a).length + 2) := by omega
  calc cXor * ((encProd input encBool (a, b)).length + 1) ^ dXor
      ≤ cXor * (2 * ((input a).length + 2)) ^ dXor :=
        Nat.mul_le_mul_left cXor (Nat.pow_le_pow_left h3 dXor)
    _ = cXor * 2 ^ dXor * ((input a).length + 2) ^ dXor := by rw [Nat.mul_pow, mul_assoc]

end ConcreteAdversary

/-! ### Concrete stateful adaptive left-or-right adversary bounds -/

section ConcreteLoRAdversary

/-- Two-dimensional monotone envelope of `f` in `(l₁, l₂)` via prefix supremum, keeping explicit
bounding schedules monotone without requiring monotonicity hypotheses on `LoRAdversaryOf`. -/
def mono2D (f : ℕ → ℕ → ℕ) (l₁ l₂ : ℕ) : ℕ :=
  (Finset.range (l₁ + 1)).sup fun i => (Finset.range (l₂ + 1)).sup fun j => f i j

/-- `f l₁ l₂` is bounded by `mono2D f l₁ l₂`. -/
theorem le_mono2D (f : ℕ → ℕ → ℕ) (l₁ l₂ : ℕ) : f l₁ l₂ ≤ mono2D f l₁ l₂ := by
  refine le_trans ?_ (Finset.le_sup (f := fun i => (Finset.range (l₂ + 1)).sup fun j => f i j)
    (Finset.mem_range.mpr (Nat.lt_succ_self l₁)))
  exact Finset.le_sup (f := fun j => f l₁ j) (Finset.mem_range.mpr (Nat.lt_succ_self l₂))

/-- `mono2D f` is monotone in both arguments. -/
theorem mono2D_mono (f : ℕ → ℕ → ℕ) {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    mono2D f a₁ a₂ ≤ mono2D f b₁ b₂ := by
  refine Finset.sup_le fun i hi => ?_
  have hi' : i ∈ Finset.range (b₁ + 1) :=
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ h₁))
  refine le_trans ?_ (Finset.le_sup (f := fun k => (Finset.range (b₂ + 1)).sup fun j => f k j) hi')
  exact Finset.sup_le fun j hj => Finset.le_sup (f := fun j => f i j)
    (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ h₂)))

/-- Any uniform rectangle bound on `f` lifts to `mono2D f`. -/
theorem mono2D_le {f : ℕ → ℕ → ℕ} {M₁ M₂ B : ℕ}
    (h : ∀ i ≤ M₁, ∀ j ≤ M₂, f i j ≤ B) {l₁ l₂ : ℕ} (hl₁ : l₁ ≤ M₁) (hl₂ : l₂ ≤ M₂) :
    mono2D f l₁ l₂ ≤ B := by
  refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => ?_
  exact h i (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hl₁) j
    (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hl₂)

/-- Concrete per-stage resource budget `(start, query, guess, stateGrowth)` for
`LoRAdversaryWithinTime`. -/
structure LoRResource where
  /-- Time bound for `start`. -/
  start : ℕ
  /-- Time bound for each `query` call (and encoded challenge message length). -/
  query : ℕ
  /-- Time bound for `guess`. -/
  guess : ℕ
  /-- Per-query additive state length growth bound. -/
  stateGrowth : ℕ

/-- Explicit halting-time and state-growth resource predicate for a stateful adaptive
`LoRAdversaryOf Msg` at security parameter `κ` and query count `q`, bounded by
`r : LoRResource` when given public keys of length at most `pkLen κ` and challenge ciphertexts of
length at most `ctLen κ`. -/
def LoRAdversaryWithinTime {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen ctLen : ℕ → ℕ) (q κ : ℕ) (r : LoRResource)
    (adversary : LoRAdversaryOf Msg) : Prop :=
  (∃ TS : ℕ → ℕ → ℕ, (∀ l ≤ pkLen κ, TS κ l ≤ r.start) ∧
    ComputesInTime encBits TS adversary.start) ∧
  (∃ TQ : ℕ → ℕ → ℕ → ℕ,
    (∀ l₁ ≤ r.start + q * r.stateGrowth, ∀ l₂ ≤ q * (2 * ctLen κ + 1), TQ κ l₁ l₂ ≤ r.query) ∧
    ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
      (fun ⟨k, st, transc⟩ => TQ k st.length (encList encBits transc).length)
      (fun ⟨k, st, transc⟩ => adversary.query k st transc)) ∧
  (∃ TG : ℕ → ℕ → ℕ → ℕ,
    (∀ l₁ ≤ r.start + q * r.stateGrowth, ∀ l₂ ≤ q * (2 * ctLen κ + 1), TG κ l₁ l₂ ≤ r.guess) ∧
    ComputesInTimeOn encLoRStageInput encBool
      (fun ⟨k, st, transc⟩ => TG k st.length (encList encBits transc).length)
      (fun ⟨k, st, transc⟩ => adversary.guess k st transc)) ∧
  (∀ st tr choice, st.length ≤ r.start + q * r.stateGrowth →
    (encList encBits tr).length ≤ q * (2 * ctLen κ + 1) →
    choice ∈ (ProbComp.eval (adversary.query κ st tr)).support →
    (ChoiceOut.state choice).length ≤ st.length + r.stateGrowth)

/-- Every uniform strict PPT adaptive adversary satisfies `LoRAdversaryWithinTime` for
polynomially bounded schedules `(rS, rQ, rG, stGrow)` whenever `pkLen`, `ctLen`, and `q` are
polynomially bounded in `κ`. -/
theorem LoRAdversaryWithinTime.of_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkLen ctLen q : ℕ → ℕ}
    (hpk : PolyBounded id pkLen) (hct : PolyBounded id ctLen) (hq : PolyBounded id q)
    {adversary : LoRAdversaryOf Msg} (hadversary : adversary.IsPPT encMsg) :
    ∃ rS rQ rG stGrow : ℕ → ℕ,
      PolyBounded id rS ∧ PolyBounded id rQ ∧ PolyBounded id rG ∧ PolyBounded id stGrow ∧
      ∀ κ, LoRAdversaryWithinTime encMsg pkLen ctLen (q κ) κ
        ⟨rS κ, rQ κ, rG κ, stGrow κ⟩ adversary := by
  obtain ⟨TS, hTSpb, hTS⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hadversary.start
  obtain ⟨cS, dS, hcS⟩ := hTSpb.exists_le
  obtain ⟨tQ, htQpb, htQ⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadversary.query
  obtain ⟨cQ, dQ, hcQ⟩ := htQpb.exists_le
  obtain ⟨tG, htGpb, htG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadversary.guess
  obtain ⟨cG, dG, hcG⟩ := htGpb.exists_le
  obtain ⟨stGrowRaw, hstPb, hstGrowth⟩ := hadversary.state_growth
  obtain ⟨cSt, dSt, hcSt⟩ := polynomiallyBounded_iff_le.mp hstPb
  let stGrow : ℕ → ℕ := fun κ => cSt * (κ + 1) ^ dSt
  have hstGrow_pb : PolyBounded id stGrow :=
    (PolyBounded.const cSt).mul ((PolyBounded.self.add (PolyBounded.const 1)).pow dSt)
  let rS : ℕ → ℕ := fun κ => cS * (κ + pkLen κ + 1) ^ dS
  let stMax : ℕ → ℕ := fun κ => rS κ + q κ * stGrow κ
  let trMax : ℕ → ℕ := fun κ => q κ * (2 * ctLen κ + 1)
  let TQ : ℕ → ℕ → ℕ → ℕ := fun κ l₁ l₂ => cQ * (2 * κ + 2 * l₁ + l₂ + 3) ^ dQ
  let TG : ℕ → ℕ → ℕ → ℕ := fun κ l₁ l₂ => cG * (2 * κ + 2 * l₁ + l₂ + 3) ^ dG
  let rQ : ℕ → ℕ := fun κ => TQ κ (stMax κ) (trMax κ)
  let rG : ℕ → ℕ := fun κ => TG κ (stMax κ) (trMax κ)
  have hrS_pb : PolyBounded id rS :=
    (PolyBounded.const cS).mul (((PolyBounded.self.add hpk).add (PolyBounded.const 1)).pow dS)
  have hstMax_pb : PolyBounded id stMax := hrS_pb.add (hq.mul hstGrow_pb)
  have htrMax_pb : PolyBounded id trMax :=
    hq.mul (((PolyBounded.const 2).mul hct).add (PolyBounded.const 1))
  have hrArg_pb : PolyBounded id (fun κ => 2 * κ + 2 * stMax κ + trMax κ + 3) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hstMax_pb)).add htrMax_pb |>.add (PolyBounded.const 3)
  have hrQ_pb : PolyBounded id rQ := (PolyBounded.const cQ).mul (hrArg_pb.pow dQ)
  have hrG_pb : PolyBounded id rG := (PolyBounded.const cG).mul (hrArg_pb.pow dG)
  refine ⟨rS, rQ, rG, stGrow, hrS_pb, hrQ_pb, hrG_pb, hstGrow_pb, fun κ => ?_⟩
  have hlen : ∀ p : ℕ × List Bool × List (List Bool),
      (encLoRStageInput p).length + 1 ≤
        2 * p.1 + 2 * p.2.1.length + (encList encBits p.2.2).length + 3 := by
    intro p
    simp only [encLoRStageInput, encProd_apply, List.length_append, length_delimit,
      encUnary_apply, encBits_apply, List.length_replicate]
    omega
  refine ⟨⟨TS, fun l hl => (hcS (κ, l)).trans (Nat.mul_le_mul_left cS
      (Nat.pow_le_pow_left (by omega) dS)), hTS⟩,
    ⟨TQ, fun l₁ hl₁ l₂ hl₂ => by
        dsimp only at hl₁ hl₂
        dsimp only [TQ, stMax, trMax, rQ]
        exact Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ),
      htQ.mono fun p => (hcQ p).trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (hlen p) dQ))⟩,
    ⟨TG, fun l₁ hl₁ l₂ hl₂ => by
        dsimp only at hl₁ hl₂
        dsimp only [TG, stMax, trMax, rG]
        exact Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by omega) dG),
      htG.mono fun p => (hcG p).trans (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (hlen p) dG))⟩,
    fun st tr choice _ _ hchoice =>
      (hstGrowth κ st tr choice hchoice).trans (Nat.add_le_add_left (hcSt κ) _)⟩

/-- Input encoding `(κ, pk, bit, (st, tr))` for adaptive left-or-right steps and loops. -/
abbrev encLoRRunInput : ℕ × List Bool × Bool × (List Bool × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBool encLoRLoopState))

/-- Exact bit length of `encLoRRunInput`. -/
theorem length_encLoRRunInput (κ : ℕ) (pk : List Bool) (bit : Bool)
    (loopState : List Bool × List (List Bool)) :
    (encLoRRunInput (κ, pk, bit, loopState)).length =
      2 * κ + 2 * pk.length + 2 * loopState.1.length +
        (encList encBits loopState.2).length + 6 := by
  simp only [encLoRRunInput, encLoRLoopState, encProd_apply, List.length_append,
    length_delimit, encUnary_apply, encBits_apply, encBool_apply, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem encChoiceOut_msg_length_le {Msg : Type} (encMsg : Msg ↪ List Bool)
    (choice : ChoiceOut Msg) (bit : Bool) :
    (encMsg (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)).length ≤
      (encChoiceOut encMsg choice).length := by
  cases bit <;>
    simp only [encChoiceOut, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, encProd_apply,
      List.length_append, length_delimit, ↓reduceIte, Bool.false_eq_true] <;>
    omega

private theorem lorStep_encPack {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ cPE dPE cPK dPK : ℕ,
      ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (te : ℕ → ℕ → ℕ → ℕ),
        ComputesInTimeOn (encKeyedInput encMsg) encBits
          (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
          (fun p => encrypt p.1 p.2.1 p.2.2) →
        ComputesInTimeOn (encProd encLoRRunInput (encChoiceOut encMsg)) encLoRLoopState
          (fun q =>
            let L := (encProd encLoRRunInput (encChoiceOut encMsg) q).length
            let teV := mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length
            6 * L + 2 * (2 * (cPE * (L + 1) ^ dPE) + teV + 4) +
              cPK * (2 * L + teV + 4) ^ dPK + 8)
          (fun q => (fun c => (ChoiceOut.state q.2, c :: q.1.2.2.2.2)) <$>
            encrypt q.1.1 q.1.2.1
              (if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2)) := by
  obtain ⟨cPE, dPE, hPE⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun q : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) × ChoiceOut Msg =>
          (q.1.1, q.1.2.1, if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2))
        (encProd encLoRRunInput (encChoiceOut encMsg)) (encKeyedInput encMsg) by
      dsimp only [encLoRRunInput, encKeyedInput, encChoiceOut]; fun_prop)
  obtain ⟨cPK, dPK, hPK⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun r : ((ℕ × List Bool × Bool × (List Bool × List (List Bool))) × ChoiceOut Msg) ×
            List Bool => (ChoiceOut.state r.1.2, r.2 :: r.1.1.2.2.2.2))
        (encProd (encProd encLoRRunInput (encChoiceOut encMsg)) encBits) encLoRLoopState by
      dsimp only [encLoRRunInput, encLoRLoopState, encChoiceOut]; fun_prop)
  refine ⟨cPE, dPE, cPK, dPK, fun encrypt te hencrypt => ?_⟩
  have hE₀ : ComputesInTimeOn (encProd encLoRRunInput (encChoiceOut encMsg)) encBits
      (fun q => 2 * (cPE * ((encProd encLoRRunInput (encChoiceOut encMsg) q).length + 1) ^ dPE) +
        mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length + 4)
      (fun q => encrypt q.1.1 q.1.2.1
        (if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2)) :=
    (hencrypt.preprocess hPE).mono fun q => Nat.add_le_add_right (Nat.add_le_add_left
      ((le_mono2D (te q.1.1) _ _).trans
        (mono2D_mono (te q.1.1) le_rfl (encChoiceOut_msg_length_le encMsg q.2 q.1.2.2.1))) _) 4
  refine computesInTimeOn_map_with
    (f := fun (q : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) × ChoiceOut Msg)
        (c : List Bool) => (ChoiceOut.state q.2, c :: q.1.2.2.2.2))
    hE₀ hPK (tf' := fun q =>
      cPK * (2 * (encProd encLoRRunInput (encChoiceOut encMsg) q).length +
        mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length + 4) ^ dPK)
    fun q c hc => ?_
  have hcLen : c.length ≤ mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length :=
    (hencrypt.length_le (q.1.1, q.1.2.1,
        if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2) hc).trans
      ((le_mono2D (te q.1.1) _ _).trans
        (mono2D_mono (te q.1.1) le_rfl (encChoiceOut_msg_length_le encMsg q.2 q.1.2.2.1)))
  have hlen : (encProd (encProd encLoRRunInput (encChoiceOut encMsg)) encBits (q, c)).length + 1 ≤
      2 * (encProd encLoRRunInput (encChoiceOut encMsg) q).length +
        mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length + 4 := by
    have h1 : (encProd (encProd encLoRRunInput (encChoiceOut encMsg)) encBits (q, c)).length =
        2 * (encProd encLoRRunInput (encChoiceOut encMsg) q).length + 1 + c.length := by
      simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
    omega
  exact Nat.mul_le_mul_left cPK (Nat.pow_le_pow_left hlen dPK)

private theorem lorStep_poly_le (cPQ dPQ cPE dPE cPK dPK B L tq teVal : ℕ)
    (hL : L ≤ B) (htq : tq ≤ B) (hte : teVal ≤ B) (h2 : 2 ≤ B) :
    6 * L + 2 * (2 * (cPQ * (L + 1) ^ dPQ) + tq + 4) +
      (6 * (2 * L + 1 + tq) + 2 * (2 * (cPE * (2 * L + 1 + tq + 1) ^ dPE) + teVal + 4) +
        cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK + 8) + 8 ≤
      (47 + 4 * cPQ * 2 ^ dPQ + 4 * cPE * 17 ^ dPE + cPK * 17 ^ dPK) *
        B ^ max 1 (max dPQ (max dPE dPK)) := by
  have h1B : 1 ≤ B := by omega
  set D := max 1 (max dPQ (max dPE dPK))
  have hpB : B ≤ B ^ D := by simpa using Nat.pow_le_pow_right h1B (Nat.le_max_left 1 _)
  have hlin : 6 * L + 2 * (tq + 4) + 6 * (2 * L + 1 + tq) + 2 * (teVal + 4) + 8 + 8 ≤
      47 * B ^ D :=
    (show 6 * L + 2 * (tq + 4) + 6 * (2 * L + 1 + tq) + 2 * (teVal + 4) + 8 + 8 ≤ 47 * B by
      omega).trans (Nat.mul_le_mul_left 47 hpB)
  have hpow : ∀ {c k a d : ℕ}, a ≤ k * B → d ≤ D → c * a ^ d ≤ c * k ^ d * B ^ D :=
    fun {c k a d} ha hd => (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ha d)).trans
      (by rw [Nat.mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1B hd))
  have hPQ' := hpow (c := cPQ) (k := 2) (a := L + 1) (d := dPQ) (by omega)
    (le_trans (Nat.le_max_left _ _) (Nat.le_max_right 1 _))
  have hPE' := hpow (c := cPE) (k := 17) (a := 2 * L + 1 + tq + 1) (d := dPE) (by omega)
    (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _)))
  have hPK' := hpow (c := cPK) (k := 17) (a := 2 * (2 * L + 1 + tq) + teVal + 4) (d := dPK)
    (by omega)
    (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _)))
  calc 6 * L + 2 * (2 * (cPQ * (L + 1) ^ dPQ) + tq + 4) +
        (6 * (2 * L + 1 + tq) + 2 * (2 * (cPE * (2 * L + 1 + tq + 1) ^ dPE) + teVal + 4) +
          cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK + 8) + 8
      = (6 * L + 2 * (tq + 4) + 6 * (2 * L + 1 + tq) + 2 * (teVal + 4) + 8 + 8) +
          4 * (cPQ * (L + 1) ^ dPQ) + 4 * (cPE * (2 * L + 1 + tq + 1) ^ dPE) +
          cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK := by ring
    _ ≤ 47 * B ^ D + 4 * (cPQ * 2 ^ dPQ * B ^ D) + 4 * (cPE * 17 ^ dPE * B ^ D) +
          cPK * 17 ^ dPK * B ^ D := by gcongr
    _ = _ := by ring

/-- Concrete halting realization of one adaptive left-or-right step `lorStep` with explicit
universal polynomial constants `(cs, ds)` in terms of query and encryption schedules `TQ`, `te`. -/
theorem computesInTimeOn_lorStep {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ cs ds : ℕ,
      ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (adversary : LoRAdversaryOf Msg)
        (TQ te : ℕ → ℕ → ℕ → ℕ),
        ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
          (fun ⟨k, st, transc⟩ => TQ k st.length (encList encBits transc).length)
          (fun ⟨k, st, transc⟩ => adversary.query k st transc) →
        ComputesInTimeOn (encKeyedInput encMsg) encBits
          (fun ⟨k, pk, m⟩ => te k pk.length (encMsg m).length)
          (fun ⟨k, pk, m⟩ => encrypt k pk m) →
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, bit, st, transc⟩ =>
            let tq := mono2D (TQ k) st.length (encList encBits transc).length
            let teVal := mono2D (te k) pk.length tq
            cs * ((encLoRRunInput (k, pk, bit, (st, transc))).length + tq + teVal + 2) ^ ds)
          (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) := by
  obtain ⟨cPQ, dPQ, hPQ⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun a : ℕ × List Bool × Bool × (List Bool × List (List Bool)) =>
          (a.1, a.2.2.2.1, a.2.2.2.2))
        encLoRRunInput encLoRStageInput by
      dsimp only [encLoRRunInput, encLoRStageInput]; fun_prop)
  obtain ⟨cPE, dPE, cPK, dPK, hEP_fn⟩ := lorStep_encPack (encMsg := encMsg)
  refine ⟨47 + 4 * cPQ * 2 ^ dPQ + 4 * cPE * 17 ^ dPE + cPK * 17 ^ dPK,
    max 1 (max dPQ (max dPE dPK)), fun encrypt adversary TQ te hquery hencrypt => ?_⟩
  let tq (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) : ℕ :=
    mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length
  let teVal (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) : ℕ :=
    mono2D (te a.1) a.2.1.length (tq a)
  have hcomb := computesInTimeOn_bind_with
    (second := fun (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (choice : ChoiceOut Msg) =>
      (fun c => (ChoiceOut.state choice, c :: a.2.2.2.2)) <$>
        encrypt a.1 a.2.1 (if a.2.2.1 then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
    (hquery.preprocess hPQ) (hEP_fn encrypt te hencrypt)
    (t₂' := fun a =>
      6 * (2 * (encLoRRunInput a).length + 1 + tq a) +
        2 * (2 * (cPE * ((2 * (encLoRRunInput a).length + 1 + tq a) + 1) ^ dPE) +
          teVal a + 4) +
        cPK * (2 * (2 * (encLoRRunInput a).length + 1 + tq a) + teVal a + 4) ^ dPK + 8)
    fun a choice hchoice => by
      have hchLen : (encChoiceOut encMsg choice).length ≤ tq a :=
        (hquery.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice).trans (le_mono2D (TQ a.1) _ _)
      have hprodLen : (encProd encLoRRunInput (encChoiceOut encMsg) (a, choice)).length ≤
          2 * (encLoRRunInput a).length + 1 + tq a := by
        have h1 : (encProd encLoRRunInput (encChoiceOut encMsg) (a, choice)).length =
            2 * (encLoRRunInput a).length + 1 + (encChoiceOut encMsg choice).length := by
          simp only [encProd_apply, List.length_append, length_delimit]
        omega
      have hte_le : mono2D (te a.1) a.2.1.length (encChoiceOut encMsg choice).length ≤ teVal a :=
        mono2D_mono (te a.1) le_rfl hchLen
      dsimp only
      gcongr
  refine (hcomb.mono fun a => ?_).congr fun a => ?_
  · dsimp only [tq, teVal]
    refine le_trans ?_ (lorStep_poly_le cPQ dPQ cPE dPE cPK dPK
      ((encLoRRunInput a).length + tq a + teVal a + 2) (encLoRRunInput a).length (tq a) (teVal a)
      (by omega) (by omega) (by omega) (by omega))
    have hq_le : TQ a.1 a.2.2.2.1.length (encList encBits a.2.2.2.2).length ≤ tq a :=
      le_mono2D (TQ a.1) _ _
    gcongr
  · rcases a with ⟨k, pk, bit, st, transc⟩
    simp [lorStep, lorStepOn, ProbComp.eval_bind, ProbComp.eval_map]

/-- Explicit recursive step-budget recurrence for `i` remaining iterations of `lorStep`. -/
def lorIterTime (c0 d0 cg dg : ℕ) (stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, κ, lpk, lst, ltr => c0 * (2 * κ + 2 * lpk + 2 * lst + ltr + 8) ^ d0
  | i + 1, κ, lpk, lst, ltr =>
    let len := 2 * κ + 2 * lpk + 2 * lst + ltr + 7
    let nextLen := 2 * sg κ lpk lst ltr + tg κ lpk lst ltr + 1
    6 * len + 2 * stepTime κ lpk lst ltr +
      2 * (cg * (2 * len + 1 + nextLen + 1) ^ dg) +
      lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk (sg κ lpk lst ltr) (tg κ lpk lst ltr) + 12

/-- `lorIterTime` is monotone in `(lst, ltr)` whenever `stepTime`, `sg`, and `tg` are monotone in
`(lst, ltr)`. -/
theorem lorIterTime_mono {c0 d0 cg dg : ℕ} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hstep : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂)
    (hsg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂)
    (htg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) :
    ∀ i κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk a₁ a₂ ≤
        lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk b₁ b₂
  | 0, _, _, _, _, _, _, h₁, h₂ => by
    dsimp only [lorIterTime]
    exact Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0)
  | i + 1, κ, lpk, a₁, b₁, a₂, b₂, h₁, h₂ => by
    dsimp only [lorIterTime]
    have hs := hstep κ lpk h₁ h₂
    have hsg' := hsg κ lpk h₁ h₂
    have htg' := htg κ lpk h₁ h₂
    have hcg : cg * (2 * (2 * κ + 2 * lpk + 2 * a₁ + a₂ + 7) + 1 +
          (2 * sg κ lpk a₁ a₂ + tg κ lpk a₁ a₂ + 1) + 1) ^ dg ≤
        cg * (2 * (2 * κ + 2 * lpk + 2 * b₁ + b₂ + 7) + 1 +
          (2 * sg κ lpk b₁ b₂ + tg κ lpk b₁ b₂ + 1) + 1) ^ dg :=
      Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
    have hi := @lorIterTime_mono c0 d0 cg dg stepTime sg tg hstep hsg htg i κ lpk _ _ _ _
      hsg' htg'
    omega

/-- Inside an invariant box `(lst ≤ st0 + (q - i) * stGrow, ltr ≤ (q - i) * trStep)`,
`lorIterTime` grows only linearly in `i`. -/
theorem lorIterTime_le_box {c0 d0 cg dg : ℕ} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ}
    {κ lpk q st0 stGrow trStep stepMax : ℕ}
    (hsg : ∀ lst ltr, lst ≤ st0 + q * stGrow → ltr ≤ q * trStep → sg κ lpk lst ltr ≤ lst + stGrow)
    (htg : ∀ lst ltr, lst ≤ st0 + q * stGrow → ltr ≤ q * trStep → tg κ lpk lst ltr ≤ ltr + trStep)
    (hstep : ∀ lst ltr, lst ≤ st0 + q * stGrow → ltr ≤ q * trStep →
      stepTime κ lpk lst ltr ≤ stepMax) :
    ∀ i, i ≤ q → ∀ lst ltr, lst ≤ st0 + (q - i) * stGrow → ltr ≤ (q - i) * trStep →
      lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk lst ltr ≤
        let lenMax := 2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7
        let nextMax := 2 * (st0 + q * stGrow) + q * trStep + 1
        c0 * (lenMax + 1) ^ d0 +
          i * (6 * lenMax + 2 * stepMax + 2 * (cg * (2 * lenMax + 1 + nextMax + 1) ^ dg) + 12)
  | 0, _, lst, ltr, hst, htr => by
    dsimp only [lorIterTime]
    have hm₁ : lst ≤ st0 + q * stGrow := hst.trans (by simp)
    have hm₂ : ltr ≤ q * trStep := htr.trans (by simp)
    refine le_trans (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0))
      (Nat.le_add_right _ _)
  | i + 1, hi, lst, ltr, hst, htr => by
    dsimp only [lorIterTime]
    have hmul₁ : (q - i) * stGrow = (q - (i + 1)) * stGrow + stGrow := by
      rw [show q - i = (q - (i + 1)) + 1 by omega, Nat.succ_mul]
    have hmul₂ : (q - i) * trStep = (q - (i + 1)) * trStep + trStep := by
      rw [show q - i = (q - (i + 1)) + 1 by omega, Nat.succ_mul]
    have hstQ : lst ≤ st0 + q * stGrow :=
      hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have htrQ : ltr ≤ q * trStep := htr.trans (Nat.mul_le_mul_right _ (by omega))
    have hnextSt : sg κ lpk lst ltr ≤ st0 + (q - i) * stGrow :=
      (hsg lst ltr hstQ htrQ).trans (by omega)
    have hnextTr : tg κ lpk lst ltr ≤ (q - i) * trStep :=
      (htg lst ltr hstQ htrQ).trans (by omega)
    have hsgQ : sg κ lpk lst ltr ≤ st0 + q * stGrow :=
      hnextSt.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have htgQ : tg κ lpk lst ltr ≤ q * trStep :=
      hnextTr.trans (Nat.mul_le_mul_right _ (by omega))
    have hih := @lorIterTime_le_box c0 d0 cg dg stepTime sg tg κ lpk q st0 stGrow trStep stepMax
      hsg htg hstep i (by omega) _ _ hnextSt hnextTr
    have hs := hstep lst ltr hstQ htrQ
    have hcg : cg * (2 * (2 * κ + 2 * lpk + 2 * lst + ltr + 7) + 1 +
          (2 * sg κ lpk lst ltr + tg κ lpk lst ltr + 1) + 1) ^ dg ≤
        cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) + 1 +
          (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg :=
      Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
    have hlen : 2 * κ + 2 * lpk + 2 * lst + ltr + 7 ≤
        2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7 := by omega
    have hsucc : (i + 1) * (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
          2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
            1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) + 12) =
        i * (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
          2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
            1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) + 12) +
        (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
          2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
            1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) + 12) := Nat.succ_mul i _
    calc lorIterTime c0 d0 cg dg stepTime sg tg (i + 1) κ lpk lst ltr
        = 6 * (2 * κ + 2 * lpk + 2 * lst + ltr + 7) + 2 * stepTime κ lpk lst ltr +
            2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * lst + ltr + 7) + 1 +
              (2 * sg κ lpk lst ltr + tg κ lpk lst ltr + 1) + 1) ^ dg) +
            lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk (sg κ lpk lst ltr) (tg κ lpk lst ltr) +
            12 := rfl
      _ ≤ 6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) + 2 * stepMax +
            2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) + 1 +
              (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) +
            (c0 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7 + 1) ^ d0 +
              i * (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
                2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) +
                  q * trStep + 7) + 1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) +
                12)) + 12 := by gcongr
      _ = _ := by rw [hsucc]; ring

/-- Concrete halting realization of a fixed `q`-round adaptive loop `lorRun ... q` over arbitrary
monotone step and state/transcript growth envelopes, with universal polynomial constants
`(c0, d0, cg, dg)` independent of the scheme, adversary, and query count. -/
private theorem computesInTimeOn_lorRunConst_succ {Msg : Type} {c0 d0 cg dg : ℕ}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
    {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ} {q : ℕ}
    (hstep : ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a : ℕ × List Bool × Bool × (List Bool × List (List Bool)) =>
        stepTime a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2))
    (hsg_supp : ∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) next,
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      next.1.length ≤
        sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
    (htg_supp : ∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) next,
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      (encList encBits next.2).length ≤
        tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
    (hm_step : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂)
    (hm_sg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂)
    (hm_tg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂)
    (hG : ComputableInTimeAndSpace
      (fun p : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) ×
          (List Bool × List (List Bool)) => (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
      (encProd encLoRRunInput encLoRLoopState) encLoRRunInput
      (fun p => cg * ((encProd encLoRRunInput encLoRLoopState p).length + 1) ^ dg)
      (fun p => cg * ((encProd encLoRRunInput encLoRLoopState p).length + 1) ^ dg))
    (ih : ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a => lorIterTime c0 d0 cg dg stepTime sg tg q
        a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorRun encrypt adversary a.1 a.2.1 a.2.2.1 q a.2.2.2)) :
    ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a => lorIterTime c0 d0 cg dg stepTime sg tg (q + 1)
        a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorRun encrypt adversary a.1 a.2.1 a.2.2.1 (q + 1) a.2.2.2) := by
  have hpre := ih.preprocess hG
  have hrec := computesInTimeOn_bind_with
    (second := fun (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (next : List Bool × List (List Bool)) =>
      lorRun encrypt adversary a.1 a.2.1 a.2.2.1 q next)
    hstep hpre
    (t₂' := fun a =>
      let len := (encLoRRunInput a).length
      let sgV := sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length
      let tgV := tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length
      2 * (cg * (2 * len + 1 + (2 * sgV + tgV + 1) + 1) ^ dg) +
        lorIterTime c0 d0 cg dg stepTime sg tg q a.1 a.2.1.length sgV tgV + 4)
    fun a next hnext => by
      have hlen : (encProd encLoRRunInput encLoRLoopState (a, next)).length + 1 ≤
          2 * (encLoRRunInput a).length + 1 +
            (2 * sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length +
              tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length + 1) +
            1 := by
        have hs := hsg_supp a next hnext
        have ht := htg_supp a next hnext
        have h1 : (encProd encLoRRunInput encLoRLoopState (a, next)).length =
            2 * (encLoRRunInput a).length + 1 +
              (2 * next.1.length + 1 + (encList encBits next.2).length) := by
          simp only [encLoRLoopState, encProd_apply, List.length_append, length_delimit,
            encBits_apply]
        omega
      have hcg := Nat.mul_le_mul_left cg (Nat.pow_le_pow_left hlen dg)
      have hit := @lorIterTime_mono c0 d0 cg dg stepTime sg tg hm_step hm_sg hm_tg q
        a.1 a.2.1.length _ _ _ _ (hsg_supp a next hnext) (htg_supp a next hnext)
      rcases a with ⟨κ', pk', bit', loop⟩
      dsimp only at hcg hit ⊢
      omega
  refine (hrec.mono fun ⟨κ', pk', bit', loop⟩ => ?_).congr fun a => ?_
  · have hlen1 : (encLoRRunInput (κ', pk', bit', loop)).length + 1 ≤
        2 * κ' + 2 * pk'.length + 2 * loop.1.length + (encList encBits loop.2).length + 8 := by
      rw [length_encLoRRunInput]; omega
    have hlen' : (encLoRRunInput (κ', pk', bit', loop)).length ≤
        2 * κ' + 2 * pk'.length + 2 * loop.1.length + (encList encBits loop.2).length + 7 := by
      omega
    have hc0 := Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hlen1 d0)
    have hcg' := Nat.mul_le_mul_left cg (Nat.pow_le_pow_left
      (show 2 * (encLoRRunInput (κ', pk', bit', loop)).length + 1 +
          (2 * sg κ' pk'.length loop.1.length (encList encBits loop.2).length +
            tg κ' pk'.length loop.1.length (encList encBits loop.2).length + 1) + 1 ≤
        2 * (2 * κ' + 2 * pk'.length + 2 * loop.1.length +
          (encList encBits loop.2).length + 7) + 1 +
          (2 * sg κ' pk'.length loop.1.length (encList encBits loop.2).length +
            tg κ' pk'.length loop.1.length (encList encBits loop.2).length + 1) + 1 by omega) dg)
    dsimp only [lorIterTime]
    omega
  · simp only [lorRun, lorRunOn, OracleComp.iterate_succ_bind]

/-- Concrete halting realization of the `q`-step adaptive left-or-right loop `lorRun` under
monotone step and state/transcript growth envelopes, with universal polynomial constants
`(c0, d0, cg, dg)` independent of the scheme, adversary, and query count. -/
theorem computesInTimeOn_lorRunConst {Msg : Type} {_encMsg : Msg ↪ List Bool} :
    ∃ c0 d0 cg dg : ℕ,
      ∀ {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
        {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ},
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, _, st, transc⟩ =>
            stepTime k pk.length st.length (encList encBits transc).length)
          (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) →
        (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
          (next : List Bool × List (List Bool)),
          next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
          next.1.length ≤ sg k pk.length st.length (encList encBits transc).length) →
        (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
          (next : List Bool × List (List Bool)),
          next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
          (encList encBits next.2).length ≤
            tg k pk.length st.length (encList encBits transc).length) →
        (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
          stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂) →
        (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂) →
        (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) →
        ∀ q : ℕ,
          ComputesInTimeOn encLoRRunInput encLoRLoopState
            (fun ⟨k, pk, _, st, transc⟩ =>
              lorIterTime c0 d0 cg dg stepTime sg tg q k pk.length st.length
                (encList encBits transc).length)
            (fun ⟨k, pk, bit, st, transc⟩ =>
              lorRun encrypt adversary k pk bit q (st, transc)) := by
  obtain ⟨c0, d0, hId⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun a : ℕ × List Bool × Bool × (List Bool × List (List Bool)) => a.2.2.2)
        encLoRRunInput encLoRLoopState by
      dsimp only [encLoRRunInput, encLoRLoopState]; fun_prop)
  obtain ⟨cg, dg, hG⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun p : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) ×
            (List Bool × List (List Bool)) => (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
        (encProd encLoRRunInput encLoRLoopState) encLoRRunInput by
      dsimp only [encLoRRunInput, encLoRLoopState]; fun_prop)
  refine ⟨c0, d0, cg, dg, fun {encrypt adversary stepTime sg tg}
      hstep hsg_supp htg_supp hm_step hm_sg hm_tg q => ?_⟩
  induction q with
  | zero =>
    refine (hId.computesInTimeOn.mono fun ⟨κ', pk', bit', loop⟩ => ?_).congr
      fun ⟨κ', pk', bit', st, transc⟩ => ?_
    · refine Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left ?_ d0)
      rw [length_encLoRRunInput]
      omega
    · simp [lorRun, lorRunOn, OracleComp.iterate_zero]
  | succ q ih =>
    exact computesInTimeOn_lorRunConst_succ hstep
      (fun a next => hsg_supp a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 next)
      (fun a next => htg_supp a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 next)
      hm_step hm_sg hm_tg hG ih

private def goodSg (TQ : ℕ → ℕ → ℕ → ℕ) (κ_target pkMax stMax trMax stGrow : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  fun κ lpk lst ltr =>
    if κ = κ_target ∧ lpk ≤ pkMax ∧ lst ≤ stMax ∧ ltr ≤ trMax then
      Nat.min (lst + stGrow) (mono2D (TQ κ) lst ltr)
    else
      max (lst + stGrow) (mono2D (TQ κ) lst ltr)

private theorem goodSg_mono (TQ : ℕ → ℕ → ℕ → ℕ) (κ₀ pkM stM trM sg₀ κ lpk : ℕ)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    goodSg TQ κ₀ pkM stM trM sg₀ κ lpk a₁ a₂ ≤ goodSg TQ κ₀ pkM stM trM sg₀ κ lpk b₁ b₂ := by
  have hmono := mono2D_mono (TQ κ) h₁ h₂
  unfold goodSg
  split_ifs with hA hB1 hB2
  · exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (by omega),
      (Nat.min_le_right _ (mono2D (TQ κ) a₁ a₂)).trans hmono⟩
  · exact (Nat.min_le_left _ _).trans ((by omega : a₁ + sg₀ ≤ b₁ + sg₀).trans (Nat.le_max_left _ _))
  · exfalso; exact hA ⟨hB2.1, hB2.2.1, h₁.trans hB2.2.2.1, h₂.trans hB2.2.2.2⟩
  · exact Nat.max_le.mpr ⟨(by omega : a₁ + sg₀ ≤ b₁ + sg₀).trans (Nat.le_max_left _ _),
      hmono.trans (Nat.le_max_right _ _)⟩

private def goodTg (TQ te : ℕ → ℕ → ℕ → ℕ) (κ_target pkMax stMax trMax ctMax : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  fun κ lpk lst ltr =>
    ltr + (2 * (if κ = κ_target ∧ lpk ≤ pkMax ∧ lst ≤ stMax ∧ ltr ≤ trMax then ctMax
      else max ctMax (mono2D (te κ) lpk (mono2D (TQ κ) lst ltr))) + 1)

private theorem goodTg_mono (TQ te : ℕ → ℕ → ℕ → ℕ) (κ₀ pkM stM trM ctM κ lpk : ℕ)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    goodTg TQ te κ₀ pkM stM trM ctM κ lpk a₁ a₂ ≤
      goodTg TQ te κ₀ pkM stM trM ctM κ lpk b₁ b₂ := by
  have hmono := mono2D_mono (te κ) (le_rfl : lpk ≤ lpk) (mono2D_mono (TQ κ) h₁ h₂)
  unfold goodTg
  split_ifs with hA hB1 hB2
  · omega
  · have : ctM ≤ max ctM (mono2D (te κ) lpk (mono2D (TQ κ) b₁ b₂)) := Nat.le_max_left _ _
    omega
  · exfalso; exact hA ⟨hB2.1, hB2.2.1, h₁.trans hB2.2.2.1, h₂.trans hB2.2.2.2⟩
  · have : max ctM (mono2D (te κ) lpk (mono2D (TQ κ) a₁ a₂)) ≤
        max ctM (mono2D (te κ) lpk (mono2D (TQ κ) b₁ b₂)) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, hmono.trans (Nat.le_max_right _ _)⟩
    omega

/-- Bound `choice.state`'s length by the total length of `encChoiceOut encMsg choice`. -/
theorem encChoiceOut_state_length_le {Msg : Type} (encMsg : Msg ↪ List Bool)
    (choice : ChoiceOut Msg) :
    (ChoiceOut.state choice).length ≤ (encChoiceOut encMsg choice).length := by
  simp only [encChoiceOut, ChoiceOut.state, encProd_apply, List.length_append, length_delimit,
    encBits_apply]
  omega

private theorem lorRun_invariant {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ)
    {pk : List Bool} (hpk : pk.length ≤ pkLen κ) (bit : Bool)
    {st0 : List Bool} (hst0 : st0.length ≤ r.start) :
    ∀ i ≤ q, ∀ final ∈
        (ProbComp.eval (lorRun encrypt adversary κ pk bit i (st0, []))).support,
      final.1.length ≤ r.start + i * r.stateGrowth ∧
        (encList encBits final.2).length ≤ i * (2 * ctLen κ + 1)
  | 0, _, final, hfinal => by
    simp only [lorRun, lorRunOn, OracleComp.iterate_zero, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hfinal
    subst hfinal; simp [hst0]
  | i + 1, hi, final, hfinal => by
    simp only [lorRun, lorRunOn, OracleComp.iterate_succ, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hfinal
    obtain ⟨mid, hmid, hstep⟩ := hfinal
    have hinv := lorRun_invariant hadv hct hpk bit hst0 i (by omega) mid hmid
    simp only [lorStepOn, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
    obtain ⟨choice, hchoice, c, hc, rfl⟩ := hstep
    have hstMid : mid.1.length ≤ r.start + q * r.stateGrowth :=
      hinv.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have htrMid : (encList encBits mid.2).length ≤ q * (2 * ctLen κ + 1) :=
      hinv.2.trans (Nat.mul_le_mul_right _ (by omega))
    have hstNext := hadv.2.2.2 mid.1 mid.2 choice hstMid htrMid hchoice
    obtain ⟨TQ, hTQ, hTQcomp⟩ := hadv.2.1
    have hmLen : (encMsg (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)).length ≤
        r.query :=
      (encChoiceOut_msg_length_le encMsg choice bit).trans
        ((hTQcomp.length_le (κ, mid.1, mid.2) hchoice).trans (hTQ _ hstMid _ htrMid))
    have hcLen := hct pk _ c hpk hmLen hc
    refine ⟨?_, ?_⟩
    · dsimp only; rw [Nat.succ_mul]; omega
    · dsimp only
      simp only [encList_cons, encBits_apply, List.length_append, length_delimit]
      have hmul : (i + 1) * (2 * ctLen κ + 1) = i * (2 * ctLen κ + 1) + (2 * ctLen κ + 1) :=
        Nat.succ_mul i (2 * ctLen κ + 1)
      omega

private theorem lorStep_sg_tg_supp {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource}
    {TQ te : ℕ → ℕ → ℕ → ℕ}
    (hTQ : ∀ l₁ ≤ r.start + q * r.stateGrowth, ∀ l₂ ≤ q * (2 * ctLen κ + 1), TQ κ l₁ l₂ ≤ r.query)
    (hTQcomp : ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
      (fun p => TQ p.1 p.2.1.length (encList encBits p.2.2).length)
      (fun p => adversary.query p.1 p.2.1 p.2.2))
    (hsg : ∀ st tr choice, st.length ≤ r.start + q * r.stateGrowth →
      (encList encBits tr).length ≤ q * (2 * ctLen κ + 1) →
      choice ∈ (ProbComp.eval (adversary.query κ st tr)).support →
      (ChoiceOut.state choice).length ≤ st.length + r.stateGrowth)
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
      (fun p => encrypt p.1 p.2.1 p.2.2))
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let stMax := r.start + q * r.stateGrowth
    let trMax := q * (2 * ctLen κ + 1)
    let sg := goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth
    let tg := goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)
    (∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (next : List Bool × List (List Bool)),
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      next.1.length ≤
        sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length) ∧
    (∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (next : List Bool × List (List Bool)),
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      (encList encBits next.2).length ≤
        tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length) := by
  intro stMax trMax sg tg
  refine ⟨fun a next hnext => ?_, fun a next hnext => ?_⟩ <;>
    (simp only [lorStep, lorStepOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hnext;
      obtain ⟨choice, hchoice, c, hc, rfl⟩ := hnext)
  · have hchLen : (ChoiceOut.state choice).length ≤
        mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length :=
      ((encChoiceOut_state_length_le encMsg choice).trans
        (hTQcomp.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice)).trans
        (le_mono2D (TQ a.1) _ _)
    dsimp only [sg]; unfold goodSg
    split_ifs with hgood
    · rcases hgood with ⟨rfl, _, hst, htr⟩
      exact Nat.le_min.mpr ⟨hsg _ _ _ hst htr hchoice, hchLen⟩
    · exact Nat.le_trans hchLen (Nat.le_max_right _ _)
  · have hcLen : c.length ≤ mono2D (te a.1) a.2.1.length
        (mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length) :=
      (hencrypt.length_le (a.1, a.2.1,
          if a.2.2.1 then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) hc).trans
        ((le_mono2D (te a.1) _ _).trans
          (mono2D_mono (te a.1) le_rfl ((encChoiceOut_msg_length_le encMsg choice a.2.2.1).trans
            ((hTQcomp.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice).trans
              (le_mono2D (TQ a.1) _ _)))))
    have hcBound : c.length ≤ if a.1 = κ ∧ a.2.1.length ≤ pkLen κ ∧
        a.2.2.2.1.length ≤ stMax ∧ (encList encBits a.2.2.2.2).length ≤ trMax then ctLen κ
        else max (ctLen κ) (mono2D (te a.1) a.2.1.length
          (mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length)) := by
      split_ifs with hgood
      · rcases hgood with ⟨rfl, hpk, hst, htr⟩
        have hm := (encChoiceOut_msg_length_le encMsg choice a.2.2.1).trans
          ((hTQcomp.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice).trans (hTQ _ hst _ htr))
        exact hct a.2.1 _ c hpk hm hc
      · exact Nat.le_trans hcLen (Nat.le_max_right _ _)
    dsimp only [tg, goodTg]
    simp only [encList_cons, encBits_apply, List.length_append, length_delimit]
    omega

private theorem goodSg_le_box_of_le (TQ : ℕ → ℕ → ℕ → ℕ) {κ pkM lpk stM trM sg₀ lst ltr : ℕ}
    (hlpk : lpk ≤ pkM) (hlst : lst ≤ stM) (hltr : ltr ≤ trM) :
    goodSg TQ κ pkM stM trM sg₀ κ lpk lst ltr ≤ lst + sg₀ := by
  unfold goodSg
  split_ifs with hgood
  · exact Nat.min_le_left _ _
  · exfalso; exact hgood ⟨rfl, hlpk, hlst, hltr⟩

private theorem goodTg_le_box_of_le (TQ te : ℕ → ℕ → ℕ → ℕ)
    {κ pkM lpk stM trM ctM lst ltr : ℕ}
    (hlpk : lpk ≤ pkM) (hlst : lst ≤ stM) (hltr : ltr ≤ trM) :
    goodTg TQ te κ pkM stM trM ctM κ lpk lst ltr ≤ ltr + (2 * ctM + 1) := by
  unfold goodTg
  split_ifs with hgood
  · exact le_rfl
  · exfalso; exact hgood ⟨rfl, hlpk, hlst, hltr⟩

private theorem length_encKeyed (κ : ℕ) (pk : List Bool) :
    (encProd encUnary encBits (κ, pk)).length = 2 * κ + 1 + pk.length := by
  simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
    List.length_replicate]

private theorem length_encKeyBit (κ : ℕ) (pk : List Bool) (bit : Bool) :
    (encProd (encProd encUnary encBits) encBool ((κ, pk), bit)).length =
      4 * κ + 2 * pk.length + 4 := by
  simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
    encBool_apply, List.length_replicate, List.length_singleton]
  omega

private theorem lorKey_box_iter (cs ds c0 d0 cg dg D κ pkM tS tQ tG q stG ctM teM : ℕ)
    (hD : 2 ≤ D) (hds : ds + 1 ≤ D) (hd0 : d0 ≤ D) (hdg : dg + 1 ≤ D) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let lenM := 2 * κ + 2 * pkM + 2 * (tS + q * stG) + q * (2 * ctM + 1) + 7
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let stepM := cs * (lenM + tQ + teM + 2) ^ ds
    c0 * (lenM + 1) ^ d0 +
        q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12) ≤
      (c0 * 21 ^ d0 + 132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D := by
  intro B lenM nextM stepM
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hq : q ≤ B :=
    (Nat.le_mul_of_pos_right q (by omega : 0 < stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hqsg : q * stG ≤ B :=
    (Nat.mul_le_mul_left q (by omega : stG ≤ stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hqct : q * ctM ≤ B :=
    (Nat.mul_le_mul_left q (by omega : ctM ≤ stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hlenM : lenM ≤ 20 * B := by
    rw [show lenM = 2 * κ + 2 * pkM + 2 * tS + 2 * (q * stG) + 2 * (q * ctM) + q + 7 by
      dsimp only [lenM]; ring]
    dsimp only [B] at hB ⊢; omega
  have hnextM : nextM ≤ 7 * B := by
    rw [show nextM = 2 * tS + 2 * (q * stG) + 2 * (q * ctM) + q + 1 by
      dsimp only [nextM]; ring]
    dsimp only [B] at hB ⊢; omega
  have hBM : B * B ^ (D - 1) = B ^ D := by rw [← pow_succ', show D - 1 + 1 = D by omega]
  have hBM1 : B * B ≤ B ^ D :=
    calc B * B = B * B ^ 1 := by rw [pow_one]
      _ ≤ B * B ^ (D - 1) := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hB (by omega))
      _ = B ^ D := hBM
  have hpowM : ∀ {c k a d : ℕ}, a ≤ k * B → d ≤ D - 1 → c * a ^ d ≤ c * k ^ d * B ^ (D - 1) :=
    fun {c k a d} ha hd => (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ha d)).trans
      (by rw [Nat.mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hd))
  have hpowD : ∀ {c k a d : ℕ}, a ≤ k * B → d ≤ D → c * a ^ d ≤ c * k ^ d * B ^ D :=
    fun {c k a d} ha hd => (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ha d)).trans
      (by rw [Nat.mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hd))
  have hstepM : stepM ≤ cs * 24 ^ ds * B ^ (D - 1) := by
    dsimp only [stepM]; exact hpowM (k := 24) (by dsimp only [B]; omega) (by omega)
  have hcgM : cg * (2 * lenM + 1 + nextM + 1) ^ dg ≤ cg * 49 ^ dg * B ^ (D - 1) :=
    hpowM (k := 49) (by omega) (by omega)
  have h0 : c0 * (lenM + 1) ^ d0 ≤ c0 * 21 ^ d0 * B ^ D := hpowD (k := 21) (by omega) hd0
  have hqB : q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12) ≤
      (132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D :=
    calc q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
        ≤ B * (132 * B + 2 * (cs * 24 ^ ds * B ^ (D - 1)) +
            2 * (cg * 49 ^ dg * B ^ (D - 1))) := by
          refine Nat.mul_le_mul hq ?_
          have h6l : 6 * lenM + 12 ≤ 132 * B := by omega
          have h2s : 2 * stepM ≤ 2 * (cs * 24 ^ ds * B ^ (D - 1)) := Nat.mul_le_mul_left 2 hstepM
          have h2c : 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) ≤
              2 * (cg * 49 ^ dg * B ^ (D - 1)) := Nat.mul_le_mul_left 2 hcgM
          omega
      _ = 132 * (B * B) + 2 * cs * 24 ^ ds * (B * B ^ (D - 1)) +
            2 * cg * 49 ^ dg * (B * B ^ (D - 1)) := by ring
      _ ≤ 132 * B ^ D + 2 * cs * 24 ^ ds * B ^ D + 2 * cg * 49 ^ dg * B ^ D := by rw [hBM]; gcongr
      _ = _ := by ring
  calc c0 * (lenM + 1) ^ d0 +
        q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
      ≤ c0 * 21 ^ d0 * B ^ D + (132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D := by gcongr
    _ = _ := by ring

private theorem lorKey_box_guessM (cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG : ℕ)
    (κ pkM tS tQ tG q stG ctM teM D : ℕ)
    (hds : ds + 1 ≤ D) (hd0 : d0 ≤ D) (hdg : dg + 1 ≤ D)
    (hPS : dPS ≤ D) (hPR : dPR ≤ D) (hPG : dPG ≤ D) (hD2 : 2 ≤ D) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let lenM := 2 * κ + 2 * pkM + 2 * (tS + q * stG) + q * (2 * ctM + 1) + 7
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let stepM := cs * (lenM + tQ + teM + 2) ^ ds
    let iterM := c0 * (lenM + 1) ^ d0 +
      q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
    let inM := 4 * κ + 2 * pkM + 4
    let psM := 2 * (cPS * (inM + 1) ^ dPS) + tS + 4
    let midM := 2 * inM + 1 + tS
    let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
    let endM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let guessM := 6 * inM + 2 * runM +
      (2 * (cPG * (2 * inM + 1 + endM + 1) ^ dPG) + tG + 4) + 8
    guessM ≤ (2 * cPG * 31 ^ dPG + 4 * cPR * 23 ^ dPR + 8 * cPS * 11 ^ dPS +
      2 * c0 * 21 ^ d0 + 4 * cs * 24 ^ ds + 4 * cg * 49 ^ dg + 530) * B ^ D := by
  intro B lenM nextM stepM iterM inM psM midM runM endM guessM
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hpB : B ≤ B ^ D := Nat.le_self_pow (by omega : D ≠ 0) B
  have hq : q ≤ B :=
    (Nat.le_mul_of_pos_right q (by omega : 0 < stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hqsg : q * stG ≤ B :=
    (Nat.mul_le_mul_left q (by omega : stG ≤ stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hqct : q * ctM ≤ B :=
    (Nat.mul_le_mul_left q (by omega : ctM ≤ stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hendM : endM ≤ 7 * B := by
    rw [show endM = 2 * tS + 2 * (q * stG) + 2 * (q * ctM) + q + 1 by dsimp only [endM]; ring]
    dsimp only [B]; omega
  have hpowD : ∀ {c k a d : ℕ}, a ≤ k * B → d ≤ D → c * a ^ d ≤ c * k ^ d * B ^ D :=
    fun {c k a d} ha hd => (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ha d)).trans
      (by rw [Nat.mul_pow, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hd))
  have hiterM := lorKey_box_iter cs ds c0 d0 cg dg D κ pkM tS tQ tG q stG ctM teM hD2 hds hd0 hdg
  have hps0 := hpowD (c := cPS) (k := 11) (a := inM + 1) (d := dPS) (by dsimp only [inM, B]; omega)
    hPS
  have hpsM : psM ≤ (2 * cPS * 11 ^ dPS + 5) * B ^ D :=
    calc psM = 2 * (cPS * (inM + 1) ^ dPS) + (tS + 4) := by dsimp only [psM]; ring
      _ ≤ 2 * (cPS * 11 ^ dPS * B ^ D) + 5 * B :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hps0) (by dsimp only [B]; omega)
      _ ≤ 2 * (cPS * 11 ^ dPS * B ^ D) + 5 * B ^ D := by gcongr
      _ = _ := by ring
  have hpr0 := hpowD (c := cPR) (k := 23) (a := midM + 1) (d := dPR)
    (by dsimp only [midM, inM, B]; omega) hPR
  have hrunM : runM ≤ (2 * cPR * 23 ^ dPR + 4 * cPS * 11 ^ dPS + c0 * 21 ^ d0 +
      2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg + 214) * B ^ D :=
    calc runM = (6 * inM + 4 + 8) + 2 * psM + 2 * (cPR * (midM + 1) ^ dPR) + iterM := by
          dsimp only [runM]; ring
      _ ≤ 72 * B + 2 * psM + 2 * (cPR * 23 ^ dPR * B ^ D) + iterM := by
          gcongr; dsimp only [inM, B]; omega
      _ ≤ 72 * B ^ D + 2 * ((2 * cPS * 11 ^ dPS + 5) * B ^ D) + 2 * (cPR * 23 ^ dPR * B ^ D) +
            (c0 * 21 ^ d0 + 132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D := by gcongr
      _ = _ := by ring
  have hpg0 := hpowD (c := cPG) (k := 31) (a := 2 * inM + 1 + endM + 1) (d := dPG)
    (by dsimp only [inM, B]; omega) hPG
  calc guessM = (6 * inM + tG + 4 + 8) + 2 * runM + 2 * (cPG * (2 * inM + 1 + endM + 1) ^ dPG) :=
        by dsimp only [guessM]; ring
    _ ≤ 102 * B + 2 * runM + 2 * (cPG * 31 ^ dPG * B ^ D) := by
        gcongr; dsimp only [inM, B]; omega
    _ ≤ 102 * B ^ D + 2 * ((2 * cPR * 23 ^ dPR + 4 * cPS * 11 ^ dPS + c0 * 21 ^ d0 +
          2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg + 214) * B ^ D) +
          2 * (cPG * 31 ^ dPG * B ^ D) := by gcongr
    _ = _ := by ring

private theorem lorKey_box_arith (cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG cPX dPX : ℕ)
    (κ pkM tS tQ tG q stG ctM teM : ℕ) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let lenM := 2 * κ + 2 * pkM + 2 * (tS + q * stG) + q * (2 * ctM + 1) + 7
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let stepM := cs * (lenM + tQ + teM + 2) ^ ds
    let iterM := c0 * (lenM + 1) ^ d0 +
      q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
    let inM := 4 * κ + 2 * pkM + 4
    let psM := 2 * (cPS * (inM + 1) ^ dPS) + tS + 4
    let midM := 2 * inM + 1 + tS
    let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
    let endM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let guessM := 6 * inM + 2 * runM +
      (2 * (cPG * (2 * inM + 1 + endM + 1) ^ dPG) + tG + 4) + 8
    let keyIn := 2 * κ + 1 + pkM
    let total := 6 * keyIn + 2 + (6 * (2 * keyIn + 2) + 2 * guessM +
      cPX * (2 * (2 * keyIn + 2) + 4) ^ dPX + 8) + 8
    total ≤
      (1130 + 16 * cPS * 11 ^ dPS + 8 * cPR * 23 ^ dPR + 4 * c0 * 21 ^ d0 +
        8 * cs * 24 ^ ds + 8 * cg * 49 ^ dg + 4 * cPG * 31 ^ dPG + cPX * 24 ^ dPX) *
        B ^ (2 + max ds (max d0 (max dg (max dPS (max dPR (max dPG dPX)))))) := by
  intro B lenM nextM stepM iterM inM psM midM runM endM guessM keyIn total
  have hB : 1 ≤ B := by dsimp only [B]; omega
  set D := 2 + max ds (max d0 (max dg (max dPS (max dPR (max dPG dPX)))))
  have hpB : B ≤ B ^ D := Nat.le_self_pow (by omega : D ≠ 0) B
  have hguessM := lorKey_box_guessM cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG κ pkM tS tQ tG q
    stG ctM teM D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx_base : 2 * (2 * keyIn + 2) + 4 ≤ 24 * B := by dsimp only [keyIn, B]; omega
  have hx0 : cPX * (2 * (2 * keyIn + 2) + 4) ^ dPX ≤ cPX * 24 ^ dPX * B ^ D :=
    (Nat.mul_le_mul_left cPX (Nat.pow_le_pow_left hx_base dPX)).trans
      (by
        rw [Nat.mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega)))
  have hlin (a b c d e f g h : ℕ) :
      70 * h + 2 * ((2 * a + 4 * b + 8 * c + 2 * d + 4 * e + 4 * f + 530) * h) + g * h =
        (1130 + 16 * c + 8 * b + 4 * d + 8 * e + 8 * f + 4 * a + g) * h := by ring
  calc total = (6 * keyIn + 2 + 6 * (2 * keyIn + 2) + 8 + 8) + 2 * guessM +
          cPX * (2 * (2 * keyIn + 2) + 4) ^ dPX := by dsimp only [total]; ring
    _ ≤ 70 * B + 2 * guessM + cPX * 24 ^ dPX * B ^ D := by
        gcongr; dsimp only [keyIn, B]; omega
    _ ≤ 70 * B ^ D + 2 * ((2 * cPG * 31 ^ dPG + 4 * cPR * 23 ^ dPR + 8 * cPS * 11 ^ dPS +
          2 * c0 * 21 ^ d0 + 4 * cs * 24 ^ ds + 4 * cg * 49 ^ dg + 530) * B ^ D) +
          cPX * 24 ^ dPX * B ^ D := by gcongr
    _ = (1130 + 16 * cPS * 11 ^ dPS + 8 * cPR * 23 ^ dPR + 4 * c0 * 21 ^ d0 +
          8 * cs * 24 ^ ds + 8 * cg * 49 ^ dg + 4 * cPG * 31 ^ dPG + cPX * 24 ^ dPX) *
            B ^ D := by
        simpa only [mul_assoc] using
          hlin (cPG * 31 ^ dPG) (cPR * 23 ^ dPR) (cPS * 11 ^ dPS) (c0 * 21 ^ d0)
            (cs * 24 ^ ds) (cg * 49 ^ dg) (cPX * 24 ^ dPX) (B ^ D)

private theorem lorDistPlumbing {Msg : Type} {_encMsg : Msg ↪ List Bool} :
    ∃ cPS dPS cPR dPR cPG dPG : ℕ,
      (∀ (TS : ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
        ComputesInTime encBits TS adversary.start →
        ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
          (fun p => 2 * (cPS * ((encProd (encProd encUnary encBits) encBool p).length + 1) ^ dPS) +
            TS p.1.1 p.1.2.length + 4)
          (fun p => adversary.start p.1.1 p.1.2)) ∧
      ComputableInTimeAndSpace
        (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
        (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput
        (fun q =>
          cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
            dPR)
        (fun q =>
          cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
            dPR) ∧
      (∀ (TG : ℕ → ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
        ComputesInTimeOn encLoRStageInput encBool
          (fun p => TG p.1 p.2.1.length (encList encBits p.2.2).length)
          (fun p => adversary.guess p.1 p.2.1 p.2.2) →
        ComputesInTimeOn
          (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState)
          encBool
          (fun r =>
            2 * (cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
              encLoRLoopState r).length + 1) ^ dPG) +
            TG r.1.1.1 r.2.1.length (encList encBits r.2.2).length + 4)
          (fun r => adversary.guess r.1.1.1 r.2.1 r.2.2)) := by
  obtain ⟨cPS, dPS, hPS⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => p.1)
        (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) by fun_prop)
  obtain ⟨cPR, dPR, hPR⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
        (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput by
      dsimp only [encLoRRunInput, encLoRLoopState]; fun_prop)
  obtain ⟨cPG, dPG, hPG⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × Bool) × (List Bool × List (List Bool)) =>
          (r.1.1.1, r.2.1, r.2.2))
        (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState)
        encLoRStageInput by
      dsimp only [encLoRStageInput, encLoRLoopState]; fun_prop)
  refine ⟨cPS, dPS, cPR, dPR, cPG, dPG,
    fun TS adversary hTS => hTS.preprocess hPS,
    hPR,
    fun TG adversary hTG => hTG.preprocess hPG⟩

private theorem lorDist_runStage {Msg : Type} {encMsg : Msg ↪ List Bool}
    {cs ds c0 d0 cg dg cPS dPS cPR dPR : ℕ}
    (hStepFn : ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
      (adversary : LoRAdversaryOf Msg) (TQ te : ℕ → ℕ → ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ p.1 p.2.1.length (encList encBits p.2.2).length)
        (fun p => adversary.query p.1 p.2.1 p.2.2) →
      ComputesInTimeOn (encKeyedInput encMsg) encBits
        (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
        (fun p => encrypt p.1 p.2.1 p.2.2) →
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun a =>
          let tq := mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length
          let teVal := mono2D (te a.1) a.2.1.length tq
          cs * ((encLoRRunInput a).length + tq + teVal + 2) ^ ds)
        (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2))
    (hRunFn : ∀ {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
      {adversary : LoRAdversaryOf Msg} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ},
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun ⟨k, pk, _, st, transc⟩ =>
          stepTime k pk.length st.length (encList encBits transc).length)
        (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        next.1.length ≤ sg k pk.length st.length (encList encBits transc).length) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        (encList encBits next.2).length ≤
          tg k pk.length st.length (encList encBits transc).length) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) →
      ∀ q : ℕ,
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, _, st, transc⟩ =>
            lorIterTime c0 d0 cg dg stepTime sg tg q k pk.length st.length
              (encList encBits transc).length)
          (fun ⟨k, pk, bit, st, transc⟩ =>
            lorRun encrypt adversary k pk bit q (st, transc)))
    (hStartFn : ∀ (TS : ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
        (fun p => 2 * (cPS * ((encProd (encProd encUnary encBits) encBool p).length + 1) ^ dPS) +
          TS p.1.1 p.1.2.length + 4)
        (fun p => adversary.start p.1.1 p.1.2))
    (hPR : ComputableInTimeAndSpace
      (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^ dPR)
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
          dPR))
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {te : ℕ → ℕ → ℕ → ℕ}
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
      (fun p => encrypt p.1 p.2.1 p.2.2))
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource} {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let stMax := r.start + q * r.stateGrowth
    let trMax := q * (2 * ctLen κ + 1)
    let TQ := hadv.2.1.choose
    let TS := hadv.1.choose
    let sg := goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth
    let tg := goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)
    let stepTime : ℕ → ℕ → ℕ → ℕ → ℕ := fun κ' lpk lst ltr =>
      let tq := mono2D (TQ κ') lst ltr
      cs * ((2 * κ' + 2 * lpk + 2 * lst + ltr + 7) + tq + mono2D (te κ') lpk tq + 2) ^ ds
    let tRun (κ' lpk stL : ℕ) : ℕ := lorIterTime c0 d0 cg dg stepTime sg tg q κ' lpk stL 0
    let inLen (κ' lpk : ℕ) : ℕ := 4 * κ' + 2 * lpk + 4
    let psLen (κ' lpk : ℕ) : ℕ := 2 * (cPS * (inLen κ' lpk + 1) ^ dPS) + TS κ' lpk + 4
    let runLen (κ' lpk : ℕ) : ℕ :=
      6 * inLen κ' lpk + 2 * psLen κ' lpk +
        (2 * (cPR * (2 * inLen κ' lpk + 1 + TS κ' lpk + 1) ^ dPR) + tRun κ' lpk (TS κ' lpk) + 4) + 8
    ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encLoRLoopState
      (fun p => runLen p.1.1 p.1.2.length)
      (fun p => do
        let st₀ ← adversary.start p.1.1 p.1.2
        lorRun encrypt adversary p.1.1 p.1.2 p.2 q (st₀, [])) ∧
    (∀ κ' pk' bit st₀ final,
      final ∈ (ProbComp.eval (lorRun encrypt adversary κ' pk' bit q (st₀, []))).support →
      st₀.length ≤ TS κ' pk'.length →
      (encLoRLoopState final).length ≤ tRun κ' pk'.length (TS κ' pk'.length)) := by
  intro stMax trMax TQ TS sg tg stepTime tRun inLen psLen runLen
  obtain ⟨hTS, hTScomp⟩ := hadv.1.choose_spec
  obtain ⟨hTQ, hTQcomp⟩ := hadv.2.1.choose_spec
  have hm_step : ∀ κ' lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      stepTime κ' lpk a₁ a₂ ≤ stepTime κ' lpk b₁ b₂ := fun κ' lpk {a₁ b₁ a₂ b₂} h₁ h₂ => by
    have hq := mono2D_mono (TQ κ') h₁ h₂
    have he := mono2D_mono (te κ') (le_rfl : lpk ≤ lpk) hq
    exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
  have hstep₀ : ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a => stepTime a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2) :=
    (hStepFn encrypt adversary TQ te hTQcomp hencrypt).mono fun a => by
      rcases a with ⟨κ', pk', bit', loop⟩
      dsimp only [stepTime]; rw [length_encLoRRunInput]
      exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
  have hSupp := lorStep_sg_tg_supp hTQ hTQcomp hadv.2.2.2 hencrypt hct
  have hrunBase := hRunFn hstep₀
    (fun k pk bit st transc next => hSupp.1 (k, pk, bit, (st, transc)) next)
    (fun k pk bit st transc next => hSupp.2 (k, pk, bit, (st, transc)) next)
    hm_step
    (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
    (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ)) q
  have hrun₀ := hrunBase.preprocess hPR
  refine ⟨?_, fun κ' pk' bit st₀ final hfin hstL => ?_⟩
  · refine (computesInTimeOn_bind_with
      (second := fun (p : (ℕ × List Bool) × Bool) (st₀ : List Bool) =>
        lorRun encrypt adversary p.1.1 p.1.2 p.2 q (st₀, []))
      (hStartFn TS adversary hTScomp) hrun₀
      (t₂' := fun p => 2 * (cPR * (2 * inLen p.1.1 p.1.2.length + 1 +
          TS p.1.1 p.1.2.length + 1) ^ dPR) + tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length) + 4)
      fun p st₀ hst₀ => ?_).mono fun p => ?_
    · have hstL : st₀.length ≤ TS p.1.1 p.1.2.length := hTScomp.on.length_le p.1 hst₀
      have hlen : (encProd (encProd (encProd encUnary encBits) encBool) encBits (p, st₀)).length +
          1 ≤ 2 * inLen p.1.1 p.1.2.length + 1 + TS p.1.1 p.1.2.length + 1 := by
        have h1 : (encProd (encProd (encProd encUnary encBits) encBool) encBits (p, st₀)).length =
            2 * (encProd (encProd encUnary encBits) encBool p).length + 1 + st₀.length := by
          simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
        rw [length_encKeyBit p.1.1 p.1.2 p.2] at h1
        dsimp only [inLen]; omega
      have hit := @lorIterTime_mono c0 d0 cg dg stepTime sg tg hm_step
        (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
        (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ))
        q p.1.1 p.1.2.length _ _ _ _ hstL (le_rfl : 0 ≤ 0)
      have hpow := Nat.mul_le_mul_left cPR (Nat.pow_le_pow_left hlen dPR)
      dsimp only [tRun, sg, tg, TS, TQ, stMax, trMax] at hstL hit hpow ⊢
      simp only [encList_nil, List.length_nil]
      omega
    · rw [length_encKeyBit p.1.1 p.1.2 p.2]
  · refine (hrunBase.length_le (κ', pk', bit, (st₀, [])) hfin).trans ?_
    dsimp only [tRun]; simp only [encList_nil, List.length_nil]
    exact @lorIterTime_mono c0 d0 cg dg stepTime sg tg hm_step
      (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
      (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ)) q κ' pk'.length _ _ _ _ hstL
      (le_rfl : 0 ≤ 0)

private theorem lorDist_iterBound {Msg : Type} {encMsg : Msg ↪ List Bool}
    {te : ℕ → ℕ → ℕ → ℕ} {cs ds c0 d0 cg dg : ℕ}
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource} {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    {lpk : ℕ} (hlpk : lpk ≤ pkLen κ) :
    let stMax := r.start + q * r.stateGrowth
    let trMax := q * (2 * ctLen κ + 1)
    let TS := hadv.1.choose; let TQ := hadv.2.1.choose
    let sg := goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth
    let tg := goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)
    let stepTime : ℕ → ℕ → ℕ → ℕ → ℕ := fun κ' lpk lst ltr =>
      let tq := mono2D (TQ κ') lst ltr
      cs * ((2 * κ' + 2 * lpk + 2 * lst + ltr + 7) + tq + mono2D (te κ') lpk tq + 2) ^ ds
    let lenM := 2 * κ + 2 * pkLen κ + 2 * stMax + trMax + 7
    let nextM := 2 * stMax + trMax + 1
    let stepM := cs * (lenM + r.query + mono2D (te κ) (pkLen κ) r.query + 2) ^ ds
    lorIterTime c0 d0 cg dg stepTime sg tg q κ lpk (TS κ lpk) 0 ≤
      c0 * (lenM + 1) ^ d0 +
        q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12) := by
  intro stMax trMax TS TQ sg tg stepTime lenM nextM stepM
  obtain ⟨hTS, _⟩ := hadv.1.choose_spec
  obtain ⟨hTQ, _⟩ := hadv.2.1.choose_spec
  refine le_trans (lorIterTime_mono (fun κ' lpk {a₁ b₁ a₂ b₂} h₁ h₂ => by
        have hq := mono2D_mono (TQ κ') h₁ h₂
        have he := mono2D_mono (te κ') (le_rfl : lpk ≤ lpk) hq
        exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
      (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
      (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ))
      q κ lpk (hTS lpk hlpk) (le_rfl : 0 ≤ 0)) ?_
  refine le_trans (lorIterTime_le_box (c0 := c0) (d0 := d0) (cg := cg) (dg := dg)
      (stepTime := stepTime) (sg := sg) (tg := tg) (stepMax := stepM)
      (fun _ _ => goodSg_le_box_of_le TQ hlpk)
      (fun _ _ => goodTg_le_box_of_le TQ te hlpk)
      (fun lst ltr hst htr => by
        have hqM : mono2D (TQ κ) lst ltr ≤ r.query := mono2D_le hTQ hst htr
        have heM := mono2D_mono (te κ) hlpk hqM
        dsimp only [stepTime, stepM]
        exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
      q le_rfl r.start 0 (by simp) (by simp)) ?_
  dsimp only [lenM, nextM, stepM, stMax, trMax]; gcongr

private theorem lorDist_guessStage_bind {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {cPG dPG : ℕ} {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource}
    {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ)
    {tRun : ℕ → ℕ → ℕ → ℕ} {runLen endBound : ℕ → ℕ → ℕ}
    (hRunStage : ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encLoRLoopState
      (fun p => runLen p.1.1 p.1.2.length)
      (fun p => do
        let st₀ ← adversary.start p.1.1 p.1.2
        lorRun encrypt adversary p.1.1 p.1.2 p.2 q (st₀, [])))
    (hFinLen : ∀ κ' pk' bit st₀ final,
      final ∈ (ProbComp.eval (lorRun encrypt adversary κ' pk' bit q (st₀, []))).support →
      st₀.length ≤ hadv.1.choose κ' pk'.length →
      (encLoRLoopState final).length ≤ tRun κ' pk'.length (hadv.1.choose κ' pk'.length))
    (hGuessFn : ∀ (TG : ℕ → ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG p.1 p.2.1.length (encList encBits p.2.2).length)
        (fun p => adversary.guess p.1 p.2.1 p.2.2) →
      ComputesInTimeOn
        (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState) encBool
        (fun r =>
          2 * (cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState r).length + 1) ^ dPG) +
          TG r.1.1.1 r.2.1.length (encList encBits r.2.2).length + 4)
        (fun r => adversary.guess r.1.1.1 r.2.1 r.2.2))
    (hend : ∀ (κ' : ℕ) (pk : List Bool) (final : List Bool × List (List Bool)),
      (κ' = κ ∧ pk.length ≤ pkLen κ → final.1.length ≤ r.start + q * r.stateGrowth ∧
        (encList encBits final.2).length ≤ q * (2 * ctLen κ + 1)) →
      (encLoRLoopState final).length ≤ tRun κ' pk.length (hadv.1.choose κ' pk.length) →
      2 * (4 * κ' + 2 * pk.length + 4) + 1 + (encLoRLoopState final).length ≤
        2 * (4 * κ' + 2 * pk.length + 4) + 1 + endBound κ' pk.length) :
    let TS := hadv.1.choose
    let TG := hadv.2.2.1.choose
    let inLen (κ' lpk : ℕ) : ℕ := 4 * κ' + 2 * lpk + 4
    ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
      (fun p => 6 * inLen p.1.1 p.1.2.length + 2 * runLen p.1.1 p.1.2.length +
        (2 * (cPG * ((2 * inLen p.1.1 p.1.2.length + 1 + endBound p.1.1 p.1.2.length) + 1) ^
          dPG) +
          (if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then r.guess
            else mono2D (TG p.1.1) (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))
              (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))) + 4) + 8)
      (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  intro TS TG inLen
  obtain ⟨hTS, hTScomp⟩ := hadv.1.choose_spec
  obtain ⟨hTG, hTGcomp⟩ := hadv.2.2.1.choose_spec
  refine (computesInTimeOn_bind_with
    (second := fun (p : (ℕ × List Bool) × Bool) (final : List Bool × List (List Bool)) =>
      adversary.guess p.1.1 final.1 final.2)
    hRunStage (hGuessFn TG adversary hTGcomp)
    (t₂' := fun p => 2 * (cPG * ((2 * inLen p.1.1 p.1.2.length + 1 +
        endBound p.1.1 p.1.2.length) + 1) ^ dPG) +
      (if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then r.guess
        else mono2D (TG p.1.1) (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))
          (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))) + 4)
    fun p final hfinal => by
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hfinal
      obtain ⟨st₀, hst₀, hrunS⟩ := hfinal
      have hstL := hTScomp.on.length_le p.1 hst₀
      have hfinLen' : (encLoRLoopState final).length ≤
          tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length) :=
        hFinLen p.1.1 p.1.2 p.2 st₀ final hrunS hstL
      have h1 : (encLoRLoopState final).length =
          2 * final.1.length + 1 + (encList encBits final.2).length := by
        simp only [encLoRLoopState, encProd_apply, List.length_append, length_delimit,
          encBits_apply]
      have h2 : (encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState (p, final)).length =
          2 * inLen p.1.1 p.1.2.length + 1 + (encLoRLoopState final).length := by
        simp only [encProd_apply, List.length_append, length_delimit, inLen,
          encUnary_apply, encBits_apply, encBool_apply, List.length_replicate,
          List.length_singleton]
        omega
      have hprod := hend p.1.1 p.1.2 final
        (fun ⟨hk, hpk⟩ => by
          subst hk
          exact lorRun_invariant hadv hct hpk p.2 (hstL.trans (hTS _ hpk)) q le_rfl final hrunS)
        hfinLen'
      have hpg : cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState (p, final)).length + 1) ^ dPG ≤
          cPG * ((2 * inLen p.1.1 p.1.2.length + 1 + endBound p.1.1 p.1.2.length) + 1) ^ dPG := by
        rw [h2]
        exact Nat.mul_le_mul_left cPG
          (Nat.pow_le_pow_left (Nat.succ_le_succ hprod) dPG)
      split_ifs with hgood
      · rcases hgood with ⟨rfl, hpk⟩
        have hinv :=
          lorRun_invariant hadv hct hpk p.2 (hstL.trans (hTS _ hpk)) q le_rfl final hrunS
        have htg : TG p.1.1 final.1.length (encList encBits final.2).length ≤ r.guess :=
          hTG _ hinv.1 _ hinv.2
        dsimp only at htg hpg ⊢; omega
      · have htg : TG p.1.1 final.1.length (encList encBits final.2).length ≤
            mono2D (TG p.1.1) (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))
              (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length)) :=
          (le_mono2D (TG p.1.1) _ _).trans (mono2D_mono (TG p.1.1) (by omega) (by omega))
        dsimp only at htg hpg ⊢; omega).mono (fun p => by
      rw [length_encKeyBit p.1.1 p.1.2 p.2]) |>.congr fun p => by
    simp only [lorDistinguisher, lorDistinguisherOn, ProbComp.eval_bind, bind_assoc]

private theorem lorDist_guessStage {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {te : ℕ → ℕ → ℕ → ℕ}
    {cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG : ℕ}
    (hStepFn : ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
      (adversary : LoRAdversaryOf Msg) (TQ te : ℕ → ℕ → ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ p.1 p.2.1.length (encList encBits p.2.2).length)
        (fun p => adversary.query p.1 p.2.1 p.2.2) →
      ComputesInTimeOn (encKeyedInput encMsg) encBits
        (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
        (fun p => encrypt p.1 p.2.1 p.2.2) →
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun a =>
          let tq := mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length
          let teVal := mono2D (te a.1) a.2.1.length tq
          cs * ((encLoRRunInput a).length + tq + teVal + 2) ^ ds)
        (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2))
    (hRunFn : ∀ {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
      {adversary : LoRAdversaryOf Msg} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ},
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun ⟨k, pk, _, st, transc⟩ =>
          stepTime k pk.length st.length (encList encBits transc).length)
        (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        next.1.length ≤ sg k pk.length st.length (encList encBits transc).length) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        (encList encBits next.2).length ≤
          tg k pk.length st.length (encList encBits transc).length) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) →
      ∀ q : ℕ,
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, _, st, transc⟩ =>
            lorIterTime c0 d0 cg dg stepTime sg tg q k pk.length st.length
              (encList encBits transc).length)
          (fun ⟨k, pk, bit, st, transc⟩ =>
            lorRun encrypt adversary k pk bit q (st, transc)))
    (hStartFn : ∀ (TS : ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
        (fun p => 2 * (cPS * ((encProd (encProd encUnary encBits) encBool p).length + 1) ^ dPS) +
          TS p.1.1 p.1.2.length + 4)
        (fun p => adversary.start p.1.1 p.1.2))
    (hPR : ComputableInTimeAndSpace
      (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^ dPR)
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
          dPR))
    (hGuessFn : ∀ (TG : ℕ → ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTimeOn encLoRStageInput encBool
        (fun r => TG r.1 r.2.1.length (encList encBits r.2.2).length)
        (fun r => adversary.guess r.1 r.2.1 r.2.2) →
      ComputesInTimeOn
        (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState)
        encBool
        (fun r =>
          2 * (cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState r).length + 1) ^ dPG) +
          TG r.1.1.1 r.2.1.length (encList encBits r.2.2).length + 4)
        (fun r => adversary.guess r.1.1.1 r.2.1 r.2.2))
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
      (fun p => encrypt p.1 p.2.1 p.2.2))
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource} {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let lenM := 2 * κ + 2 * pkLen κ + 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 7
    let nextM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
    let stepM := cs * (lenM + r.query + mono2D (te κ) (pkLen κ) r.query + 2) ^ ds
    let iterM := c0 * (lenM + 1) ^ d0 +
      q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
    let inM := 4 * κ + 2 * pkLen κ + 4
    let psM := 2 * (cPS * (inM + 1) ^ dPS) + r.start + 4
    let midM := 2 * inM + 1 + r.start
    let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
    let endM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
    ∃ tAll : ℕ → ℕ → ℕ,
      (∀ lpk ≤ pkLen κ, tAll κ lpk ≤
        6 * inM + 2 * runM +
          (2 * (cPG * ((2 * inM + 1 + endM) + 1) ^ dPG) + r.guess + 4) + 8) ∧
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
        (fun p => tAll p.1.1 p.1.2.length)
        (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  obtain ⟨hRunStage, hFinLen⟩ := lorDist_runStage hStepFn hRunFn hStartFn hPR hencrypt hadv hct
  obtain ⟨hTS, _⟩ := hadv.1.choose_spec
  let stMax := r.start + q * r.stateGrowth; let trMax := q * (2 * ctLen κ + 1)
  let TS := hadv.1.choose; let TQ := hadv.2.1.choose; let TG := hadv.2.2.1.choose
  let stepTime : ℕ → ℕ → ℕ → ℕ → ℕ := fun κ' lpk lst ltr =>
    let tq := mono2D (TQ κ') lst ltr
    cs * ((2 * κ' + 2 * lpk + 2 * lst + ltr + 7) + tq + mono2D (te κ') lpk tq + 2) ^ ds
  let tRun (κ' lpk stL : ℕ) : ℕ := lorIterTime c0 d0 cg dg stepTime
    (goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth)
    (goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)) q κ' lpk stL 0
  let inLen (κ' lpk : ℕ) : ℕ := 4 * κ' + 2 * lpk + 4
  let runLen (κ' lpk : ℕ) : ℕ := 6 * inLen κ' lpk +
    2 * (2 * (cPS * (inLen κ' lpk + 1) ^ dPS) + TS κ' lpk + 4) +
    (2 * (cPR * (2 * inLen κ' lpk + 1 + TS κ' lpk + 1) ^ dPR) + tRun κ' lpk (TS κ' lpk) + 4) + 8
  let endBound (κ' lpk : ℕ) : ℕ := if κ' = κ ∧ lpk ≤ pkLen κ then 2 * stMax + trMax + 1
    else 2 * tRun κ' lpk (TS κ' lpk) + tRun κ' lpk (TS κ' lpk) + 1
  let tAll (κ' lpk : ℕ) : ℕ := 6 * inLen κ' lpk + 2 * runLen κ' lpk +
    (2 * (cPG * ((2 * inLen κ' lpk + 1 + endBound κ' lpk) + 1) ^ dPG) +
      (if κ' = κ ∧ lpk ≤ pkLen κ then r.guess
        else mono2D (TG κ') (tRun κ' lpk (TS κ' lpk)) (tRun κ' lpk (TS κ' lpk))) + 4) + 8
  refine ⟨tAll, fun lpk hlpk => ?_, ?_⟩
  · have hTS' := hTS lpk hlpk
    have hiter := lorDist_iterBound (te := te) (cs := cs) (ds := ds) (c0 := c0) (d0 := d0)
      (cg := cg) (dg := dg) hadv hlpk
    simp only [tAll, endBound, runLen, inLen, hlpk, and_self, ↓reduceIte]; gcongr
  · refine lorDist_guessStage_bind hadv hct hRunStage hFinLen hGuessFn
      fun κ' pk final hinv hfin => ?_
    have h1 : (encLoRLoopState final).length =
        2 * final.1.length + 1 + (encList encBits final.2).length := by
      simp only [encLoRLoopState, encProd_apply, List.length_append, length_delimit, encBits_apply]
    dsimp only [endBound, TS] at hfin ⊢
    split_ifs with hgood
    · have := hinv hgood; omega
    · omega

private theorem computesInTime_lorDistinguisherConst {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG : ℕ,
      ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (te : ℕ → ℕ → ℕ → ℕ),
        ComputesInTimeOn (encKeyedInput encMsg) encBits
          (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
          (fun p => encrypt p.1 p.2.1 p.2.2) →
        ∀ (pkLen ctLen : ℕ → ℕ) (q κ : ℕ) (r : LoRResource)
          (adversary : LoRAdversaryOf Msg),
          LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary →
          (∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
            c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) →
          ∃ tAll : ℕ → ℕ → ℕ,
            (∀ lpk ≤ pkLen κ, tAll κ lpk ≤
              let lenM := 2 * κ + 2 * pkLen κ + 2 * (r.start + q * r.stateGrowth) +
                q * (2 * ctLen κ + 1) + 7
              let nextM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
              let stepM := cs * (lenM + r.query + mono2D (te κ) (pkLen κ) r.query + 2) ^ ds
              let iterM := c0 * (lenM + 1) ^ d0 +
                q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
              let inM := 4 * κ + 2 * pkLen κ + 4
              let psM := 2 * (cPS * (inM + 1) ^ dPS) + r.start + 4
              let midM := 2 * inM + 1 + r.start
              let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
              let endM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
              6 * inM + 2 * runM +
                (2 * (cPG * ((2 * inM + 1 + endM) + 1) ^ dPG) + r.guess + 4) + 8) ∧
            ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
              (fun p => tAll p.1.1 p.1.2.length)
              (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  obtain ⟨cs, ds, hStepFn⟩ := computesInTimeOn_lorStep (encMsg := encMsg)
  obtain ⟨c0, d0, cg, dg, hRunFn⟩ := computesInTimeOn_lorRunConst (_encMsg := encMsg)
  obtain ⟨cPS, dPS, cPR, dPR, cPG, dPG, hStartFn, hPR, hGuessFn⟩ :=
    lorDistPlumbing (_encMsg := encMsg)
  exact ⟨cs, ds, c0, d0, cg, dg, cPS, dPS, cPR, dPR, cPG, dPG,
    fun encrypt te hencrypt pkLen ctLen q κ r adversary hadv hct =>
      lorDist_guessStage hStepFn hRunFn hStartFn hPR hGuessFn hencrypt hadv hct⟩

/-- Concrete halting time bound for `lorKeyDistinguisher` with fixed query count `q`, producing a
`Game.WithinTimeUpTo encBool pkLen κ` certificate polynomial in
`(κ, pkLen κ, ctLen κ, q, r, teMax)`. -/
theorem withinTimeUpTo_lorKeyDistinguisherConst {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {te : ℕ → ℕ → ℕ → ℕ}
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun ⟨k, pk, m⟩ => te k pk.length (encMsg m).length)
      (fun ⟨k, pk, m⟩ => encrypt k pk m)) :
    ∃ C D : ℕ, ∀ (pkLen ctLen : ℕ → ℕ) (q κ : ℕ) (r : LoRResource)
      (adversary : LoRAdversaryOf Msg),
      LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary →
      (∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
        c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) →
      Game.WithinTimeUpTo encBool pkLen κ
        (C * (κ + pkLen κ + r.start + r.query + r.guess + q * (r.stateGrowth + ctLen κ + 1) +
          mono2D (te κ) (pkLen κ) r.query + 1) ^ D)
        (lorKeyDistinguisher encrypt (fun _ => q) adversary) := by
  obtain ⟨cs, ds, c0, d0, cg, dg, cPS, dPS, cPR, dPR, cPG, dPG, hDistFn⟩ :=
    computesInTime_lorDistinguisherConst (encMsg := encMsg)
  obtain ⟨cPX, dPX, hPX⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun qb : ((ℕ × List Bool) × Bool) × Bool => qb.2 ^^ qb.1.2)
        (encProd (encProd (encProd encUnary encBits) encBool) encBool) encBool by
      let hx : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
          (encProd encBool encBool) encBool :=
        ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 ^^ p.2)
      exact hx.comp
        ((ComputableInPolyTime.snd (encProd (encProd encUnary encBits) encBool) encBool).prod
          ((ComputableInPolyTime.snd (encProd encUnary encBits) encBool).comp
            (ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encBool) encBool))))
  refine ⟨1130 + 16 * cPS * 11 ^ dPS + 8 * cPR * 23 ^ dPR + 4 * c0 * 21 ^ d0 +
      8 * cs * 24 ^ ds + 8 * cg * 49 ^ dg + 4 * cPG * 31 ^ dPG + cPX * 24 ^ dPX,
    2 + max ds (max d0 (max dg (max dPS (max dPR (max dPG dPX))))),
    fun pkLen ctLen q κ r adversary hadv hct => ?_⟩
  obtain ⟨tAll, htAll, hDist⟩ := hDistFn encrypt te hencrypt pkLen ctLen q κ r adversary hadv hct
  have hUnif : ComputesInTimeOn (encProd encUnary encBits) encBool (fun _ => 1)
      (fun _ => ProbComp.uniform Bool) :=
    ComputesInTimeOn.uniform_bool (encProd encUnary encBits)
  have hMap := computesInTimeOn_map_with
      (f := fun (p : (ℕ × List Bool) × Bool) (g : Bool) => g ^^ p.2)
      hDist hPX (tf' := fun p =>
      cPX * (2 * (encProd (encProd encUnary encBits) encBool p).length + 4) ^ dPX)
    fun p g _ => by
      have h1 : (encProd (encProd (encProd encUnary encBits) encBool) encBool (p, g)).length =
          2 * (encProd (encProd encUnary encBits) encBool p).length + 1 + (encBool g).length := by
        simp only [encProd_apply, List.length_append, length_delimit]
      have h2 : (encBool g).length = 1 := encBool_apply g ▸ rfl
      exact Nat.mul_le_mul_left cPX (Nat.pow_le_pow_left (by omega) dPX)
  have hBind := computesInTimeOn_bind_with
    (second := fun (x : ℕ × List Bool) (bit : Bool) =>
      (fun g => g ^^ bit) <$> lorDistinguisher encrypt (fun _ => q) adversary bit x.1 x.2)
    hUnif hMap
    (t₂' := fun x =>
      6 * (2 * (encProd encUnary encBits x).length + 2) + 2 * tAll x.1 x.2.length +
        cPX * (2 * (2 * (encProd encUnary encBits x).length + 2) + 4) ^ dPX + 8)
    fun x bit _ => by
      have hlen : (encProd (encProd encUnary encBits) encBool (x, bit)).length ≤
          2 * (encProd encUnary encBits x).length + 2 := by
        have h1 : (encProd (encProd encUnary encBits) encBool (x, bit)).length =
            2 * (encProd encUnary encBits x).length + 1 + (encBool bit).length := by
          simp only [encProd_apply, List.length_append, length_delimit]
        have h2 : (encBool bit).length = 1 := encBool_apply bit ▸ rfl
        omega
      dsimp only; gcongr
  refine ⟨fun κ' lpk =>
    6 * (2 * κ' + 1 + lpk) + 2 +
      (6 * (2 * (2 * κ' + 1 + lpk) + 2) + 2 * tAll κ' lpk +
        cPX * (2 * (2 * (2 * κ' + 1 + lpk) + 2) + 4) ^ dPX + 8) + 8,
    fun lpk hlpk => ?_, ?_⟩
  · exact le_trans (by dsimp only; have := htAll lpk hlpk; gcongr)
      (lorKey_box_arith cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG cPX dPX
        κ (pkLen κ) r.start r.query r.guess q r.stateGrowth (ctLen κ)
        (mono2D (te κ) (pkLen κ) r.query))
  · refine (hBind.mono fun x => ?_).congr fun x => ?_
    · rw [length_encKeyed]
    · simp only [lorKeyDistinguisher, lorKeyDistinguisherOn, ProbComp.eval_bind, bind_pure_comp]

end ConcreteLoRAdversary

end Cslib.Crypto.Encryption
