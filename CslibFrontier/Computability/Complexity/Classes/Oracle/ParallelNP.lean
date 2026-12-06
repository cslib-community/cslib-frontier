/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ThresholdSearch
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.FewQueries
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buss–Hay Parallel-Query Collapse (`Θ₂P`) and Wagner `OddMaxSAT` Completeness

Formalizes the polynomial-time parallel-query oracle class `P^{NP||}`
(`Cslib.Complexity.PNPParallel`) and proves the **Buss–Hay (1991)** collapse
`P^{NP[O(log n)]} = P^{NP||}` (`Cslib.Complexity.PNPLog_eq_PNPParallel`, completing
`BH ⊆ PNPLog = PNPParallel ⊆ Δ₂P ⊆ Σ₂P ∩ Π₂P` together with `BooleanHierarchy_subset_PNPLog`,
`PNPLog_subset_PWithOracle`, and `PNPLog_subset_SigmaP_two_inter_PiP_two`), and **Wagner's (1990)**
completeness theorem for `OddMaxSAT` (`Cslib.Complexity.OddMaxSAT_PNPLogComplete`).

1. **Adaptive `O(log n)` queries simulate in parallel (`PNPLog ⊆ PNPParallel`):**
   An oracle machine making at most `c * log₂ |enc a| + c` queries has at most
   `2 ^ (c * log₂ |enc a| + c) ≤ 2 ^ c * (|enc a| + 1) ^ c` possible oracle-answer bitstrings.
   Tracing `machine` deterministically across every candidate answer bitstring collects all
   reachable queries into one polynomial-length parallel query list `gen a`; post-processing
   filters the `true`-answered words into a finite list oracle and replays `machine` against it
   via `Turing.MultiTapePTM.listReplyStep` and `replayOutput`.
2. **Parallel `NP` queries simulate in `O(log n)` adaptive queries (`PNPParallel ⊆ PNPLog`):**
   Given a parallel query generator `gen` and post-processor `dec` for an oracle `A ∈ NP`,
   bisection (`computableInPolyTimeWithOracleQueries_bisect`) over the `NP` census language
   `{(qs, t) | t ≤ qs.countP (· ∈ A)}` (routed to `encCNF '' SAT` via `CookLevin.SAT_npHard`)
   recovers the exact YES-count `c*` in `(gen a).length.size = O(log |enc a|)` queries, and one
   final `SAT` query checks existence of `c*` valid `A`-witnesses whose indicator mask makes
   `dec` accept.
3. **Wagner completeness of `OddMaxSAT` (`OddMaxSAT_mem_PNPLog`, `OddMaxSAT_PNPLogComplete`):**
   Bisecting `MaxSATThreshold` on `[1, φ.length + 1)` without assignment recovery decides
   `OddMaxSAT` in `φ.length.size ≤ Nat.log 2 |encCNF φ| + 1` queries. For hardness, any
   `L ∈ PNPLog = PNPParallel` compiles via a single Cook–Levin call into `2 * m + 2` CNFs whose
   satisfiable count is `2 * c* + 1` iff `a ∈ L` and `2 * c* + 2` otherwise; `gapBoost` turns
   each satisfiable CNF into a `+1` clause-score bump over disjoint variable blocks, padded by
   one unit clause to fix base parity.

## Main definitions

* `Cslib.Complexity.PWithParallelQueries`: problems decided in polynomial time by one non-adaptive
  round of parallel queries to a fixed oracle language `A`.
* `Cslib.Complexity.PNPParallel`: `P^{NP||}`, the union of `PWithParallelQueries A` over
  `A ∈ NP encBits`.
* `Cslib.Complexity.OddMaxSAT`: CNF formulas whose maximum number of simultaneously satisfiable
  clauses (`MaxSAT.maxClauseScore`) is odd.

## Main results

* `Cslib.Complexity.PNPLog_eq_PNPParallel`: **Buss–Hay (1991)** collapse
  `P^{NP[O(log n)]} = P^{NP||}`.
* `Cslib.Complexity.OddMaxSAT_mem_PNPLog`: `OddMaxSAT ∈ PNPLog encCNF`.
* `Cslib.Complexity.OddMaxSAT_PNPLogComplete`: **Wagner (1990)** completeness of `OddMaxSAT` for
  `PNPLog` under polynomial-time many-one reductions.

## References

* S. R. Buss and L. Hay, *On truth-table reducibility to SAT*, Information and Computation
  91(1):86–102, 1991.
* K. W. Wagner, *Bounded query classes*, SIAM Journal on Computing 19(5):833–846, 1990.
* [J.-Y. Cai et al., *The Boolean Hierarchy I: Structural Properties*][CaiEtAl1988]
* [L. A. Hemaspaandra, M. Ogihara, *The Complexity Theory Companion*, Section
  1.2][HemaspaandraOgihara2002]
* [J. Kadin, *P^{NP[O(log n)]} and sparse Turing-complete sets for NP*][Kadin1989]
* [K. W. Wagner, *More complicated questions about maxima and minima, and some closures of
  NP*][Wagner1986]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Logic.PL Probability _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Parallel-query oracle classes and `OddMaxSAT` -/

open Classical in
/-- Problems decided in polynomial time with a single non-adaptive round of parallel queries to
the oracle language `A`: `gen` computes a polynomial-length list of query words, and `dec`
computes the decision bit from the instance and the vector of oracle answers. -/
@[expose] def PWithParallelQueries {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ (gen : α → List (List Bool)) (dec : α × List Bool → Bool),
    ComputableInPolyTime gen enc (encList encBits) ∧
    ComputableInPolyTime dec (encProd enc encBits) encBool ∧
    ∀ a, a ∈ L ↔ dec (a, (gen a).map (fun q => decide (q ∈ A))) = true}

/-- **`P^{NP||}` (`Θ₂P`)**: problems decided in polynomial time with one non-adaptive round of
parallel queries to some oracle language in `NP`. -/
@[expose] def PNPParallel {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, PWithParallelQueries A enc

/-- **`OddMaxSAT`**: CNF formulas over `ℕ` whose maximum number of simultaneously satisfiable
clauses (`MaxSAT.maxClauseScore`) is odd. -/
@[expose] def OddMaxSAT : Set (CNF ℕ) :=
  {φ | Odd (MaxSAT.maxClauseScore φ)}

theorem mem_PNPParallel {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ PNPParallel enc ↔ ∃ A ∈ NP encBits, L ∈ PWithParallelQueries A enc := by
  simp only [PNPParallel, Set.mem_iUnion, exists_prop]

theorem mem_OddMaxSAT {φ : CNF ℕ} :
    φ ∈ OddMaxSAT ↔ Odd (MaxSAT.maxClauseScore φ) :=
  Iff.rfl

/-! ### Part 1: `PNPLog ⊆ PNPParallel` via bounded-query trace enumeration and list replay -/

section LogToParallel

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]

/-- Execute one coin-fixed instruction against a list of remaining answers while logging every
submitted query word. -/
private def popTraceStep (machine : MultiTapePTM k Bool Control Operation)
    (st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) × List (List Bool)) :
    (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) × List (List Bool) :=
  if (machine.pendingQuery st.1.1).isSome then
    ((machine.receiveBit (st.1.1, st.1.2.headD false), st.1.2.tail),
      st.2 ++ [machine.pendingRequest st.1.1])
  else
    ((machine.localStep st.1.1, st.1.2), st.2)

/-- List of oracle answer bits received at actual query instructions during a `fuel`-step coin-fixed
run from `cfg` against `g`. -/
private def queryAnswersFrom (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Operation → ℕ → List Bool
  | _, 0 => []
  | cfg, fuel + 1 =>
    let next := machine.answerStep (fun q => [g q.2]) cfg
    if (machine.pendingQuery cfg).isSome then
      g (machine.pendingRequest cfg) :: queryAnswersFrom machine g next fuel
    else
      queryAnswersFrom machine g next fuel

/-- List of query words submitted during a `fuel`-step coin-fixed run from `cfg` against `g`. -/
private def queryWordsFrom (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Operation → ℕ → List (List Bool)
  | _, 0 => []
  | cfg, fuel + 1 =>
    let next := machine.answerStep (fun q => [g q.2]) cfg
    if (machine.pendingQuery cfg).isSome then
      machine.pendingRequest cfg :: queryWordsFrom machine g next fuel
    else
      queryWordsFrom machine g next fuel

omit [DecidableEq Operation] in
private theorem countStep_freeM {β : Type} (answer : Operation × List Bool → List Bool)
    (p : WordQueryComp Operation β) (n : ℕ) :
    ((OracleComp.interpret (m := StateM ℕ) (fun q cnt => (answer q, cnt + 1)) p).run n).2 =
      n + (OracleComp.queriesWith answer p).length := by
  induction p using PFunctor.FreeM.induction generalizing n with
  | pure b => rfl
  | lift_bind q cont ih =>
    erw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.queriesWith_query_bind]
    rw [List.length_cons]
    exact (ih (answer q) (n + 1)).trans (by omega)

omit [DecidableEq Operation] in
private theorem fst_run_interpret_unit {β : Type} (answer : Operation × List Bool → List Bool)
    (p : WordQueryComp Operation β) :
    ((OracleComp.interpret (m := StateM Unit) (fun q _ => (answer q, ())) p).run ()).1 =
      OracleComp.interpret (m := Id) answer p := by
  induction p using PFunctor.FreeM.induction with
  | pure b => rfl
  | lift_bind q cont ih =>
    erw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.interpret_id_query_bind]
    exact ih (answer q)

private theorem countStep_finiteStep (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (n : ℕ) :
    (OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
      (MultiTapeMachine.finiteStep machine
        (fun choices => choices <$> (pure false : OracleComp _ Bool))
        (fun op word => OracleComp.query (op, word)) cfg)).run n =
      (machine.answerStep (fun q => [g q.2]) cfg,
        if (machine.pendingQuery cfg).isSome then n + 1 else n) := by
  cases hs : cfg.tapes.state with
  | none =>
    simp only [MultiTapeMachine.finiteStep, hs, MultiTapePTM.answerStep, MultiTapePTM.pendingQuery,
      Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure]
    rfl
  | some control =>
    cases ht : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
      cfg.answerSymbols false with
    | step action symbol move =>
      simp only [MultiTapeMachine.finiteStep, hs, ht, MultiTapePTM.answerStep,
        MultiTapePTM.pendingQuery, Option.map_some, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, map_pure, pure_bind, OracleComp.interpret_pure]
      rfl
    | query op next =>
      simp only [MultiTapeMachine.finiteStep, hs, ht, MultiTapePTM.answerStep,
        MultiTapePTM.pendingQuery, Option.map_some, Option.isSome_some, ↓reduceIte, map_pure,
        pure_bind]
      rfl

private theorem countStep_run (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (fuel : ℕ) (input : List Bool) (n : ℕ) :
    ((OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
      (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel input)).run n).2 =
      n + (queryAnswersFrom machine g
        (MultiTapeMachine.FiniteConfig.init machine.initial input) fuel).length := by
  change ((OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
    (MultiTapeMachine.run machine (fun choices => choices <$> (pure false : OracleComp _ Bool))
      (fun op word => OracleComp.query (op, word)) fuel input)).run n).2 = _
  rw [← MultiTapeMachine.finiteRunFrom_init, MultiTapeMachine.finiteRunFrom,
    OracleComp.interpret_map, StateT.run_map]
  suffices ∀ (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (m : ℕ),
      (OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
        (OracleComp.iterate fuel
          (MultiTapeMachine.finiteStep machine
            (fun choices => choices <$> (pure false : OracleComp _ Bool))
            (fun op word => OracleComp.query (op, word))) cfg)).run m =
        ((machine.answerStep (fun q => [g q.2]))^[fuel] cfg,
          m + (queryAnswersFrom machine g cfg fuel).length) by
    rw [this]
    rfl
  induction fuel with
  | zero =>
    intro cfg m
    simp only [OracleComp.iterate_zero, OracleComp.interpret_pure, Function.iterate_zero, id_eq,
      queryAnswersFrom, List.length_nil, add_zero]
    rfl
  | succ fuel ih =>
    intro cfg m
    rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind, StateT.run_bind,
      countStep_finiteStep machine g cfg m, Function.iterate_succ_apply]
    refine (ih _ _).trans ?_
    simp only [queryAnswersFrom]
    split_ifs
    · simp only [List.length_cons]; congr 1; omega
    · congr 1

private theorem popTraceStep_iterate_eq_queryWords (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (fuel : ℕ)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation)
    (s : List Bool) (acc : List (List Bool))
    (hs : ∀ i < (queryAnswersFrom machine g cfg fuel).length,
      s.getD i false = (queryAnswersFrom machine g cfg fuel).getD i false) :
    ((popTraceStep machine)^[fuel] ((cfg, s), acc)).2 =
      acc ++ queryWordsFrom machine g cfg fuel := by
  induction fuel generalizing cfg s acc with
  | zero => simp [queryWordsFrom]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, queryWordsFrom]
    by_cases hq : (machine.pendingQuery cfg).isSome
    · have hstep : popTraceStep machine ((cfg, s), acc) =
          ((machine.receiveBit (cfg, s.headD false), s.tail),
            acc ++ [machine.pendingRequest cfg]) := by
        simp only [popTraceStep, hq, ↓reduceIte]
      have h0 : s.headD false = g (machine.pendingRequest cfg) := by
        have hlen : 0 < (queryAnswersFrom machine g cfg (fuel + 1)).length := by
          simp [queryAnswersFrom, hq]
        have hget := hs 0 hlen
        simp only [queryAnswersFrom, hq, ↓reduceIte, List.getD_cons_zero] at hget
        cases s with
        | nil => simpa using hget
        | cons b tl => simpa using hget
      have hcfg : machine.receiveBit (cfg, s.headD false) =
          machine.answerStep (fun q => [g q.2]) cfg := by
        rw [h0, machine.answerStep_bit g cfg, ite_eq_left hq]
      rw [hstep, hcfg, ite_eq_left hq, ih _ s.tail (acc ++ [machine.pendingRequest cfg])]
      · simp [List.append_assoc]
      · intro i hi
        have hi' : i + 1 < (queryAnswersFrom machine g cfg (fuel + 1)).length := by
          simp only [queryAnswersFrom, hq, ↓reduceIte, List.length_cons]; omega
        have hget := hs (i + 1) hi'
        simp only [queryAnswersFrom, hq, ↓reduceIte, List.getD_cons_succ] at hget
        cases s with
        | nil => simpa using hget
        | cons b tl => simpa using hget
    · have hqf : (machine.pendingQuery cfg).isSome = false := Bool.eq_false_iff.2 hq
      have hstep : popTraceStep machine ((cfg, s), acc) = ((machine.localStep cfg, s), acc) := by
        simp only [popTraceStep, hqf, Bool.false_eq_true, ↓reduceIte]
      have hcfg : machine.localStep cfg = machine.answerStep (fun q => [g q.2]) cfg := by
        rw [machine.answerStep_bit g cfg, ite_eq_right hq]
      rw [hstep, hcfg, ite_eq_right hq]
      refine ih _ s acc fun i hi => ?_
      have hi' : i < (queryAnswersFrom machine g cfg (fuel + 1)).length := by
        simpa only [queryAnswersFrom, hqf, Bool.false_eq_true, ↓reduceIte] using hi
      simpa only [queryAnswersFrom, hqf, Bool.false_eq_true, ↓reduceIte] using hs i hi'

private theorem oracleRepliesFrom_congr_of_queryWords
    (machine : MultiTapePTM k Bool Control Operation)
    {g g' : List Bool → Bool} {fuel : ℕ}
    {cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation}
    (h : ∀ w ∈ queryWordsFrom machine g cfg fuel, g' w = g w) :
    machine.oracleRepliesFrom g' cfg fuel = machine.oracleRepliesFrom g cfg fuel := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    simp only [MultiTapePTM.oracleRepliesFrom]
    by_cases hq : (machine.pendingQuery cfg).isSome
    · have hw : g' (machine.pendingRequest cfg) = g (machine.pendingRequest cfg) :=
        h _ (by simp [queryWordsFrom, hq])
      have hstep : machine.answerStep (fun q => [g' q.2]) cfg =
          machine.answerStep (fun q => [g q.2]) cfg := by
        rw [machine.answerStep_bit g' cfg, machine.answerStep_bit g cfg, ite_eq_left hq,
          ite_eq_left hq, hw]
      rw [ite_eq_left hq, ite_eq_left hq, hw, hstep]
      congr 1
      exact ih fun w hw' => h w (by simp [queryWordsFrom, hq, hw'])
    · have hstep : machine.answerStep (fun q => [g' q.2]) cfg =
          machine.answerStep (fun q => [g q.2]) cfg := by
        rw [machine.answerStep_bit g' cfg, machine.answerStep_bit g cfg, ite_eq_right hq,
          ite_eq_right hq]
      rw [ite_eq_right hq, ite_eq_right hq, hstep]
      congr 1
      exact ih fun w hw' => h w (by simp [queryWordsFrom, hq, hw'])

private theorem computableInPolyTime_popTraceStep [Finite Control] [Fintype Operation]
    (machine : MultiTapePTM k Bool Control Operation) :
    ComputableInPolyTime (popTraceStep machine)
      (encProd (encProd encFiniteConfig encBits) (encList encBits))
      (encProd (encProd encFiniteConfig encBits) (encList encBits)) := by
  open ComputableInPolyTime in
  let E := encProd (encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Operation))
    encBits) (encList encBits)
  have hcfg : ComputableInPolyTime
      (fun st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) ×
        List (List Bool) => st.1.1) E encFiniteConfig :=
    (fst encFiniteConfig encBits).comp (fst _ _)
  have hs : ComputableInPolyTime
      (fun st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) ×
        List (List Bool) => st.1.2) E encBits :=
    (snd encFiniteConfig encBits).comp (fst _ _)
  have hacc : ComputableInPolyTime
      (fun st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) ×
        List (List Bool) => st.2) E (encList encBits) :=
    snd _ _
  have hcond : ComputableInPolyTime
      (fun st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) ×
        List (List Bool) => (machine.pendingQuery st.1.1).isSome) E encBool :=
    (of_finite (encIn := encFinite (Option (Operation × Control))) (encOut := encBool)
      Option.isSome).comp (machine.pendingQuery_pt.comp hcfg)
  have htrue : ComputableInPolyTime
      (fun st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) ×
        List (List Bool) =>
        ((machine.receiveBit (st.1.1, st.1.2.headD false), st.1.2.tail),
          st.2 ++ [machine.pendingRequest st.1.1])) E E :=
    ((machine.receiveBit_pt.comp
      (hcfg.prod ((headD (encA := encBool) (encL := encBits) false).comp hs))).prod
      (bitsTail.comp hs)).prod
      (listAppend' hacc (cons' (machine.pendingRequest_pt.comp hcfg) (const [])))
  have hfalse : ComputableInPolyTime
      (fun st : (MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) ×
        List (List Bool) => ((machine.localStep st.1.1, st.1.2), st.2)) E E :=
    ((machine.localStep_pt.comp hcfg).prod hs).prod hacc
  exact ite hcond htrue hfalse

private theorem computableInPolyTime_traceQueries [Finite Control] [Finite Operation]
    {α : Type} {enc : α ↪ List Bool}
    (machine : MultiTapePTM k Bool Control Operation) (cm dm : ℕ) :
    ComputableInPolyTime
      (fun x : α × ℕ =>
        ((popTraceStep machine)^[cm * ((enc x.1).length + 1) ^ dm]
          ((MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2), [])).2)
      (encProd enc encUnary) (encList encBits) := by
  let _ := Fintype.ofFinite Operation
  open ComputableInPolyTime in
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  let EIn := encProd enc encUnary
  let ESt := encProd (encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Operation))
    encBits) (encList encBits)
  have hcount : ComputableInPolyTime (fun x : α × ℕ => cm * ((enc x.1).length + 1) ^ dm)
      EIn encUnary :=
    (((unary_eval (Polynomial.C cm * (Polynomial.X + 1) ^ dm)).comp
      (encoding_length enc)).comp (fst _ _)).of_enc_eq fun x => by simp
  have hbits : ComputableInPolyTime (fun x : α × ℕ => Nat.bits x.2) EIn encBits :=
    (of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits) fun _ => rfl).comp
      (unary_to_binary.comp (snd _ _))
  have hcfgInit : ComputableInPolyTime
      (fun x : α × ℕ =>
        MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Operation)
          machine.initial (enc x.1)) EIn encFiniteConfig :=
    finiteConfig_init (by fun_prop) machine.initial
  have hinit : ComputableInPolyTime
      (fun x : α × ℕ =>
        ((MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Operation)
          machine.initial (enc x.1), Nat.bits x.2), ([] : List (List Bool)))) EIn ESt :=
    (hcfgInit.prod hbits).prod (const [])
  have hinv (x : α × ℕ) (i : ℕ) :
      let st := (popTraceStep machine)^[i]
        ((MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2), [])
      MultiTapeMachine.FiniteConfig.SpaceBound (enc x.1).length i 1 st.1.1 ∧
      st.1.2.length ≤ (Nat.bits x.2).length ∧
      st.2.length ≤ i ∧
      ∀ w ∈ st.2, w.length ≤ i := by
    induction i with
    | zero =>
      exact ⟨MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, le_rfl, le_rfl, by simp⟩
    | succ i ih =>
      obtain ⟨hsb, hslen, hqlen, hqw⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (popTraceStep machine)^[i]
        ((MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2), [])
      unfold popTraceStep
      split_ifs with hq
      · have hsb' : MultiTapeMachine.FiniteConfig.SpaceBound (enc x.1).length (i + 1) 1
            (machine.receiveBit (st.1.1, st.1.2.headD false)) := by
          have := machine.spaceBound_answerStep (fun _ => st.1.2.headD false) hsb
          rwa [machine.answerStep_bit (fun _ => st.1.2.headD false) st.1.1, ite_eq_left hq] at this
        have hreq := machine.length_pendingRequest_le hsb
        refine ⟨hsb', List.length_tail.trans_le ((Nat.sub_le _ 1).trans hslen),
          by simp only [List.length_append, List.length_singleton]; omega, fun w hw => ?_⟩
        rcases List.mem_append.1 hw with hw' | hw'
        · exact (hqw w hw').trans (Nat.le_succ i)
        · simp only [List.mem_singleton] at hw'
          exact hw' ▸ hreq.trans (Nat.le_succ i)
      · have hsb' : MultiTapeMachine.FiniteConfig.SpaceBound (enc x.1).length (i + 1) 1
            (machine.localStep st.1.1) := by
          have := machine.spaceBound_answerStep (fun _ => false) hsb
          rwa [machine.answerStep_bit (fun _ => false) st.1.1, ite_eq_right hq] at this
        exact ⟨hsb', hslen, hqlen.trans (Nat.le_succ i),
          fun w hw => (hqw w hw).trans (Nat.le_succ i)⟩
  have hbound : PolyBounded (fun x : α × ℕ => (EIn x).length)
      (fun x =>
        2 * (2 * (cf * ((EIn x).length + cm * ((EIn x).length + 1) ^ dm + 1 + 1)) + 1 +
          (EIn x).length) + 1 +
        (cm * ((EIn x).length + 1) ^ dm) * (2 * (cm * ((EIn x).length + 1) ^ dm) + 1)) := by
    growth_poly
  have hit := iterate hcount hinit (computableInPolyTime_popTraceStep machine) hbound
    fun x i hi => by
    obtain ⟨hsb, hslen, hqlen, hqw⟩ := hinv x i
    set L := (EIn x).length
    set T := cm * (L + 1) ^ dm
    have hlen_x : (enc x.1).length ≤ L := by
      simp only [L, EIn, length_encProd]; omega
    have hbits_le : (Nat.bits x.2).length ≤ L := by
      have h1 : (Nat.bits x.2).length ≤ x.2 := by
        rw [Nat.size_eq_bits_len]
        exact Nat.size_le.2 Nat.lt_two_pow_self
      have h2 : x.2 ≤ L := by
        simp only [L, EIn, length_encProd, encUnary_apply, List.length_replicate]; omega
      omega
    have hiT : i ≤ T := hi.trans (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left (by omega) dm))
    set initSt := ((MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2),
      ([] : List (List Bool)))
    have hcfg_le : (encFiniteConfig ((popTraceStep machine)^[i] initSt).1.1).length ≤
        cf * (L + T + 1 + 1) :=
      (hcf _ _ _ _ hsb).trans (Nat.mul_le_mul_left cf (by omega))
    have hlist_le : (encList encBits ((popTraceStep machine)^[i] initSt).2).length ≤
        T * (2 * T + 1) := by
      refine (length_encList_le encBits _ (b := T) (fun w hw => ?_)).trans ?_
      · exact (hqw w hw).trans hiT
      · exact Nat.mul_le_mul_right _ (hqlen.trans hiT)
    simp only [ESt, length_encProd, encBits_apply]
    omega
  exact (snd _ _).comp hit

private theorem PNPLog_subset_PNPParallel {α : Type} (enc : α ↪ List Bool) :
    PNPLog enc ⊆ PNPParallel enc := by
  classical
  intro L hL
  obtain ⟨A, hA, c, f, ⟨program, hcert, hprog⟩, hfL⟩ := mem_PNPLog.mp hL
  obtain ⟨k, Control, hfin, machine, cm, dm, hrun⟩ :=
    IsOraclePPTOn.exists_run_pure_false_stateM hcert
  let P : Polynomial ℕ := Polynomial.C (2 ^ (c + 1)) * (Polynomial.X + 1) ^ c
  let T : α → ℕ := fun a => cm * ((enc a).length + 1) ^ dm
  let traceQ : α × ℕ → List (List Bool) := fun x =>
    ((popTraceStep machine)^[T x.1]
      ((MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2), [])).2
  have htraceQ : ComputableInPolyTime traceQ (encProd enc encUnary) (encList encBits) :=
    computableInPolyTime_traceQueries machine cm dm
  let gen : α → List (List Bool) := fun a =>
    (List.range (P.eval (enc a).length)).flatMap (fun j => traceQ (a, j))
  have hgen : ComputableInPolyTime gen enc (encList encBits) := by
    open ComputableInPolyTime in
    exact flatMapWithInput
      (range.comp ((unary_eval P).comp (encoding_length enc)))
      htraceQ
  -- Post-processing: filter the YES-answered queries and replay `machine` against that list oracle
  let yesList : α × List Bool → List (List Bool) := fun x =>
    (((gen x.1).zip (x.2 : List Bool)).filter Prod.snd).map Prod.fst
  have hyesList : ComputableInPolyTime yesList (encProd enc encBits) (encList encBits) := by
    open ComputableInPolyTime in
    have hzip : ComputableInPolyTime
        (fun x : α × List Bool => (gen x.1).zip x.2)
        (encProd enc encBits) (encList (encProd encBits encBool)) :=
      (zip encBits encBool).comp ((hgen.comp (fst _ _)).prod (bitsToList.comp (snd _ _)))
    have hfilt : ComputableInPolyTime
        (fun x : α × List Bool => ((gen x.1).zip x.2).filter Prod.snd)
        (encProd enc encBits) (encList (encProd encBits encBool)) :=
      filterWithInput hzip ((snd encBits encBool).comp (snd _ _))
    exact mapWithInput hfilt ((fst encBits encBool).comp (snd _ _))
  let dec : α × List Bool → Bool := fun x =>
    decide (machine.replayOutput (enc x.1)
      ((machine.listReplyStep (enc x.1, yesList x))^[T x.1] []) = [true])
  have hdec : ComputableInPolyTime dec (encProd enc encBits) encBool := by
    open ComputableInPolyTime in
    have hT : ComputableInPolyTime (fun x : α × List Bool => T x.1)
        (encProd enc encBits) encUnary :=
      (((unary_eval (Polynomial.C cm * (Polynomial.X + 1) ^ dm)).comp
        (encoding_length enc)).comp (fst _ _)).of_enc_eq fun x => by simp [T]
    have hinput' : ComputableInPolyTime (fun x : α × List Bool => enc x.1)
        (encProd enc encBits) encBits :=
      (fst enc encBits).encoding_comp
    have hpar : ComputableInPolyTime (fun x : α × List Bool => (enc x.1, yesList x))
        (encProd enc encBits) (encProd encBits (encList encBits)) :=
      hinput'.prod hyesList
    have hiter : ComputableInPolyTime
        (fun x : α × List Bool => (machine.listReplyStep (enc x.1, yesList x))^[T x.1] [])
        (encProd enc encBits) encBits :=
      iterateWith_of_bounded_growth hpar hT (const [])
        machine.computableInPolyTime_listReplyStep (.const 1) fun _ _ => by
          simp [MultiTapePTM.listReplyStep]
    have hout : ComputableInPolyTime
        (fun x : α × List Bool =>
          machine.replayOutput (enc x.1)
            ((machine.listReplyStep (enc x.1, yesList x))^[T x.1] []))
        (encProd enc encBits) encBits :=
      machine.computableInPolyTime_replayOutput.comp (hinput'.prod hiter)
    exact decide_eq' hout (const [true])
  refine mem_PNPParallel.mpr ⟨A, hA, gen, dec, hgen, hdec, fun a => ?_⟩
  rw [hfL a]
  set ansBits : List Bool := (gen a).map (fun q => decide (q ∈ A))
  set ℓ : List (List Bool) := yesList (a, ansBits)
  have hmem_yes (w : List Bool) (hw : w ∈ gen a) : decide (w ∈ ℓ) = decide (w ∈ A) := by
    have hiff : w ∈ ℓ ↔ w ∈ A := by
      simp only [ℓ, yesList, ansBits, List.mem_map, List.mem_filter, Prod.exists]
      constructor
      · rintro ⟨w', b, ⟨hzip, hb⟩, rfl⟩
        have hlen : (gen a).length = ((gen a).map (fun q => decide (q ∈ A))).length := by simp
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hzip
        rw [List.length_zip, ← hlen, min_self] at hi
        rw [List.getElem_zip] at heq
        have hw' : w' = (gen a)[i] := (Prod.mk.inj heq).1.symm
        have hb' : b = decide ((gen a)[i] ∈ A) := by
          simpa only [List.getElem_map] using (Prod.mk.inj heq).2.symm
        rw [hw']
        exact decide_eq_true_iff.1 (hb' ▸ hb)
      · intro hwA
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
        refine ⟨(gen a)[i], true, ⟨?_, rfl⟩, rfl⟩
        refine List.mem_iff_getElem.2 ⟨i, by simp [hi], ?_⟩
        simp [List.getElem_zip, hwA]
    exact decide_eq_decide.mpr hiff
  -- Show that every query submitted during the true run against `A` belongs to `gen a`
  set initCfg := MultiTapeMachine.FiniteConfig.init machine.initial (enc a)
  set trueAns : List Bool := queryAnswersFrom machine (fun q => decide (q ∈ A)) initCfg (T a)
  have hlen_ans : trueAns.length ≤ c * Nat.log 2 (enc a).length + c := by
    have hcnt_eq := congrArg Prod.snd
      (hrun a ℕ (fun q cnt => (languageOracle A q, cnt + 1)) 0)
    have hlang : (fun q : Unit × List Bool => (fun cnt => (languageOracle A q, cnt + 1))) =
        (fun q cnt => ([decide (q.2 ∈ A)], cnt + 1)) := by
      funext q cnt; rfl
    have h1 := countStep_run machine (fun q => decide (q ∈ A)) (T a) (enc a) 0
    have h2 := countStep_freeM (languageOracle A) (program a) 0
    simp only [Prod.map_snd, id_eq, Nat.zero_add] at hcnt_eq h1 h2
    have hlen_eq :
        trueAns.length = (OracleComp.queriesWith (languageOracle A) (program a)).length := by
      rw [← h1, ← h2]
      exact hcnt_eq
    exact hlen_eq.le.trans (hprog a).2
  have hP_ge : 2 ^ (c * Nat.log 2 (enc a).length + c + 1) ≤ P.eval (enc a).length := by
    have hlog : 2 ^ Nat.log 2 (enc a).length ≤ (enc a).length + 1 :=
      if hn : (enc a).length = 0 then by simp [hn]
      else (Nat.pow_log_le_self 2 hn).trans (Nat.le_succ _)
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [show c * Nat.log 2 (enc a).length + c + 1 = (c + 1) + c * Nat.log 2 (enc a).length by omega,
      pow_add, mul_comm c, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog c)
  set j₀ : ℕ := trueAns.foldr Nat.bit 1
  have hj₀_lt : j₀ < P.eval (enc a).length :=
    (Nat.foldr_bit_one_lt trueAns).trans_le
      ((Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hlen_ans 1)).trans hP_ge)
  have htrace_eq : traceQ (a, j₀) =
      queryWordsFrom machine (fun q => decide (q ∈ A)) initCfg (T a) := by
    have h := popTraceStep_iterate_eq_queryWords machine (fun q => decide (q ∈ A)) (T a)
      initCfg (Nat.bits j₀) [] (fun i hi => by
        rw [Nat.bits_foldr_bit_one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi])
    simpa only [traceQ, List.nil_append] using h
  have hsub_gen : ∀ w ∈ queryWordsFrom machine (fun q => decide (q ∈ A)) initCfg (T a),
      w ∈ gen a := fun w hw =>
    List.mem_flatMap.2 ⟨j₀, List.mem_range.2 hj₀_lt, htrace_eq ▸ hw⟩
  have hrep_eq : machine.oracleReplies (fun w => decide (w ∈ ℓ)) (T a) (enc a) =
      machine.oracleReplies (fun w => decide (w ∈ A)) (T a) (enc a) :=
    oracleRepliesFrom_congr_of_queryWords machine fun w hw => hmem_yes w (hsub_gen w hw)
  have hout_true : machine.replayOutput (enc a)
      (machine.oracleReplies (fun w => decide (w ∈ A)) (T a) (enc a)) = encBool (f a) := by
    rw [machine.replayOutput_oracleReplies]
    change OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word)) (T a) (enc a)) =
      encBool (f a)
    have hstateless := congrArg Prod.fst
      (hrun a Unit (fun q _ => (languageOracle A q, ())) ())
    have hst1 := fst_run_interpret_unit (languageOracle A)
      (machine.run (pure false) (fun op word => OracleComp.query (op, word)) (T a) (enc a))
    have hst2 := fst_run_interpret_unit (languageOracle A) (program a)
    rw [← hst1, hstateless, Prod.map_fst, hst2, (hprog a).1]
  have hdec_eq : dec (a, ansBits) = f a := by
    change decide (machine.replayOutput (enc a)
      ((machine.listReplyStep (enc a, ℓ))^[T a] []) = [true]) = f a
    rw [machine.iterate_listReplyStep, hrep_eq, hout_true]
    cases f a <;> simp [encBool_apply]
  rw [hdec_eq]

end LogToParallel

/-! ### Part 2: `PNPParallel ⊆ PNPLog` via Buss–Hay census binary search -/

section ParallelToLog

/-- Checking a list of optional `NP`-certificates against a list of query words. -/
private def checkOptWitnesses (pA : Polynomial ℕ) (VA : List Bool × List Bool → Bool)
    (qs : List (List Bool)) (ws : List (Option (List Bool))) : Bool :=
  decide (ws.length = qs.length) &&
    (qs.zip ws).all fun p =>
      p.2.elim true fun cert => decide (cert.length = pA.eval p.1.length) && VA (p.1, cert)

private theorem computableInPolyTime_checkOptWitnesses {α : Type} {enc : α ↪ List Bool}
    {pA : Polynomial ℕ} {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool)
    {qs : α → List (List Bool)} {ws : α → List (Option (List Bool))}
    (hqs : ComputableInPolyTime qs enc (encList encBits))
    (hws : ComputableInPolyTime ws enc (encList (encOption encBits))) :
    ComputableInPolyTime (fun a => checkOptWitnesses pA VA (qs a) (ws a)) enc encBool := by
  open ComputableInPolyTime in
  have hlen : ComputableInPolyTime (fun a => decide ((ws a).length = (qs a).length)) enc encBool :=
    decide_eq' (encB := encUnary) ((length_list _).comp hws) ((length_list _).comp hqs)
  have hzip : ComputableInPolyTime (fun a => (qs a).zip (ws a))
      enc (encList (encProd encBits (encOption encBits))) :=
    (zip encBits (encOption encBits)).comp (hqs.prod hws)
  have hcheckPair : ComputableInPolyTime
      (fun p : List Bool × Option (List Bool) =>
        p.2.elim true fun cert => decide (cert.length = pA.eval p.1.length) && VA (p.1, cert))
      (encProd encBits (encOption encBits)) encBool := by
    have hcertCheck : ComputableInPolyTime
        (fun x : (List Bool × Option (List Bool)) × List Bool =>
          decide (x.2.length = pA.eval x.1.1.length) && VA (x.1.1, x.2))
        (encProd (encProd encBits (encOption encBits)) encBits) encBool := by
      have hq : ComputableInPolyTime
          (fun x : (List Bool × Option (List Bool)) × List Bool => x.1.1)
          (encProd (encProd encBits (encOption encBits)) encBits) encBits :=
        (fst _ _).comp (fst _ _)
      have hc : ComputableInPolyTime
          (fun x : (List Bool × Option (List Bool)) × List Bool => x.2)
          (encProd (encProd encBits (encOption encBits)) encBits) encBits :=
        snd _ _
      exact bool_and'
        (decide_eq' (encB := encUnary) (length_bits.comp hc)
          ((unary_eval pA).comp (length_bits.comp hq)))
        (hVA.comp (hq.prod hc))
    exact optionElimWithInput (snd _ _) (const true) hcertCheck
  exact bool_and' hlen (allWithInput hzip (hcheckPair.comp (snd _ _)))

/-- If every `some` entry of `ws` passes `checkOptWitnesses` against `VA`, then every index where
`ws` is `some` corresponds to a member of `A`. -/
private theorem mem_of_checkOptWitnesses {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : IsVerifier encBits pA VA A)
    {qs : List (List Bool)} {ws : List (Option (List Bool))}
    (hchk : checkOptWitnesses pA VA qs ws = true) :
    ws.length = qs.length ∧
      ∀ (i : ℕ) (hi : i < qs.length), (ws.getD i none).isSome = true → qs[i] ∈ A := by
  simp only [checkOptWitnesses, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hlen, hall⟩ := hchk
  refine ⟨hlen, fun i hi hsome => ?_⟩
  have hiw : i < ws.length := hlen ▸ hi
  have hmem : (qs[i], ws[i]'hiw) ∈ qs.zip ws := by
    refine List.mem_iff_getElem.2 ⟨i, by simp [hi, hlen], ?_⟩
    simp [List.getElem_zip]
  have hpair := hall _ hmem
  have hget : ws.getD i none = ws[i]'hiw := by simp [List.getD_eq_getElem?_getD, hiw]
  rw [hget] at hsome
  cases hw : ws[i]'hiw with
  | none => simp [hw] at hsome
  | some cert =>
    simp only [hw, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at hpair
    exact (hVerA qs[i]).2 ⟨cert, hpair.1, hpair.2⟩

/-- Pointwise dominance of a Boolean list `mask` over a predicate `P` on `qs`: if `mask` has the
same length as `qs` and `mask.getD i false = true → P qs[i] = true`, then
`mask.countP id ≤ qs.countP P`, with equality forcing `mask = qs.map P`. -/
private theorem countP_le_and_eq_map_of_imp {β : Type*} (P : β → Bool) :
    ∀ (qs : List β) (mask : List Bool), mask.length = qs.length →
      (∀ (i : ℕ) (hi : i < qs.length), mask.getD i false = true → P qs[i] = true) →
      mask.countP id ≤ qs.countP P ∧ (mask.countP id = qs.countP P → mask = qs.map P)
  | [], [], _, _ => ⟨le_rfl, fun _ => rfl⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | q :: qs, b :: mask, hlen, himp => by
    have hlen' : mask.length = qs.length := by simpa using hlen
    have himp' : ∀ (i : ℕ) (hi : i < qs.length), mask.getD i false = true → P qs[i] = true :=
      fun i hi hb => himp (i + 1) (Nat.succ_lt_succ hi) (by simpa using hb)
    obtain ⟨hle, heq⟩ := countP_le_and_eq_map_of_imp P qs mask hlen' himp'
    have h0 : b = true → P q = true := fun hb => himp 0 (Nat.zero_lt_succ _) (by simpa using hb)
    cases b with
    | true =>
      have hPq : P q = true := h0 rfl
      simp only [List.countP_cons, id_eq, hPq, ↓reduceIte, List.map_cons]
      exact ⟨by omega, fun h => by rw [heq (by omega)]⟩
    | false =>
      cases hPq : P q with
      | true =>
        simp only [List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, hPq]
        exact ⟨by omega, fun h => by omega⟩
      | false =>
        simp only [List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, hPq, List.map_cons]
        exact ⟨hle, fun h => by rw [heq h]⟩

/-- Construct an option-witness list restricted to a valid subset `mask` of `qs`. -/
private theorem exists_optWitnesses_of_mask {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : IsVerifier encBits pA VA A)
    (qs : List (List Bool)) (mask : List Bool) (hmlen : mask.length = qs.length)
    (hmimp : ∀ (i : ℕ) (hi : i < qs.length), mask.getD i false = true → qs[i] ∈ A)
    {B : ℕ} (hB : ∀ q ∈ qs, q.length ≤ B) :
    ∃ ws : List (Option (List Bool)),
      checkOptWitnesses pA VA qs ws = true ∧
      ws.map Option.isSome = mask ∧
      (encList (encOption encBits) ws).length ≤ qs.length * (2 * (pA.eval B + 1) + 1) := by
  have hex (i : Fin qs.length) :
      ∃ o : Option (List Bool),
        o.isSome = mask.getD i.val false ∧
        o.elim true (fun cert =>
          decide (cert.length = pA.eval qs[i.val].length) && VA (qs[i.val], cert)) = true ∧
        (encOption encBits o).length ≤ pA.eval B + 1 := by
    cases hmi : mask.getD i.val false with
    | true =>
      obtain ⟨cert, hclen, hcval⟩ := (hVerA qs[i.val]).1 (hmimp i.val i.isLt hmi)
      simp only [encBits_apply] at hclen
      refine ⟨some cert, by simp, by simp [hclen, hcval], ?_⟩
      simp only [encOption_some, List.length_cons, encBits_apply]
      have hpe := Polynomial.eval_mono pA (hB qs[i.val] (List.getElem_mem i.isLt))
      omega
    | false =>
      exact ⟨none, rfl, rfl, by simp⟩
  choose f hf_some hf_chk hf_len using hex
  let ws : List (Option (List Bool)) := (List.finRange qs.length).map f
  have hws_len : ws.length = qs.length := by simp [ws]
  have hws_map : ws.map Option.isSome = mask := by
    refine List.ext_getElem (by simp [ws, hmlen]) fun i hi₁ hi₂ => ?_
    have hiq : i < qs.length := by simpa [ws] using hi₁
    have hfi := hf_some ⟨i, hiq⟩
    simp only [ws, List.map_map, Function.comp_def, List.getElem_map, List.getElem_finRange]
    simpa [List.getD_eq_getElem?_getD, hi₂] using hfi
  refine ⟨ws, ?_, hws_map, ?_⟩
  · simp only [checkOptWitnesses, hws_len, decide_true, Bool.true_and, List.all_eq_true]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip, hws_len, min_self] at hi
    simp only [ws, List.getElem_zip, List.getElem_map, List.getElem_finRange]
    exact hf_chk ⟨i, hi⟩
  · refine (length_encList_le (encOption encBits) ws (b := pA.eval B + 1) ?_).trans ?_
    · intro o ho
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ho
      exact hf_len i
    · rw [hws_len]

open Classical in
/-- Construct a witness list `ws : List (Option (List Bool))` certifying every `A`-member in `qs`,
with encoded length bounded polynomially in `qs.length` and the max word length `B`. -/
private theorem exists_optWitnesses_of_queries {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : IsVerifier encBits pA VA A)
    (qs : List (List Bool)) {B : ℕ} (hB : ∀ q ∈ qs, q.length ≤ B) :
    ∃ ws : List (Option (List Bool)),
      checkOptWitnesses pA VA qs ws = true ∧
      ws.map Option.isSome = qs.map (fun q => decide (q ∈ A)) ∧
      (encList (encOption encBits) ws).length ≤ qs.length * (2 * (pA.eval B + 1) + 1) := by
  classical
  exact exists_optWitnesses_of_mask hVerA qs (qs.map (fun q => decide (q ∈ A))) (by simp)
    (fun i hi h => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      exact h) hB

open Classical in
/-- Census language for `A`: pairs `(qs, t)` such that at least `t` words of `qs` belong to `A`. -/
private def censusLang (A : Set (List Bool)) : Set (List (List Bool) × ℕ) :=
  {x | x.2 ≤ x.1.countP (fun q => decide (q ∈ A))}

private theorem censusLang_mem_NP {A : Set (List Bool)} (hA : A ∈ NP encBits) :
    censusLang A ∈ NP (encProd (encList encBits) encNat) := by
  classical
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  let EIn := encProd (encList encBits) encNat
  let check : (List (List Bool) × ℕ) × List (Option (List Bool)) → Bool := fun x =>
    checkOptWitnesses pA VA x.1.1 x.2 &&
      decide (x.1.2 ≤ x.2.countP Option.isSome)
  have hcheck : ComputableInPolyTime check (encProd EIn (encList (encOption encBits))) encBool := by
    open ComputableInPolyTime in
    have hqs : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List (Option (List Bool)) => x.1.1)
        (encProd EIn (encList (encOption encBits))) (encList encBits) :=
      (fst _ _).comp (fst _ _)
    have ht : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List (Option (List Bool)) => x.1.2)
        (encProd EIn (encList (encOption encBits))) encNat :=
      (snd _ _).comp (fst _ _)
    have hws : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List (Option (List Bool)) => x.2)
        (encProd EIn (encList (encOption encBits))) (encList (encOption encBits)) :=
      snd _ _
    have hcnt : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List (Option (List Bool)) => x.2.countP Option.isSome)
        (encProd EIn (encList (encOption encBits))) encUnary :=
      countPWithInput hws ((optionIsSome (snd _ _)).of_enc_eq fun _ => rfl)
    exact bool_and' (computableInPolyTime_checkOptWitnesses hVA hqs hws)
      (binary_le' ht (unary_to_binary.comp hcnt))
  let D : Decoder (encList (encOption encBits)) := .list (.option .bits)
  let boundP : Polynomial ℕ := Polynomial.X * (2 * (pA + 1) + 1)
  refine mem_NP_of_check (p := boundP) D hcheck (fun ⟨qs, t⟩ ws h => ?_) (fun ⟨qs, t⟩ hx => ?_)
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, himp⟩ := mem_of_checkOptWitnesses hVerA h.1
    have hdom := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) qs (ws.map Option.isSome)
      (by simp [hlen]) (fun i hi hsome => by
        have hiw : i < ws.length := hlen ▸ hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiw,
          Option.map_some, Option.getD_some] at hsome
        have hget : (ws.getD i none).isSome = true := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
          exact hsome
        exact decide_eq_true (himp i hi hget))).1
    have hcnt_eq : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
      simp [List.countP_map]
    exact h.2.trans (hcnt_eq ▸ hdom)
  · have hqB : ∀ q ∈ qs, q.length ≤ (EIn (qs, t)).length := fun q hq =>
      (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) qs q hq).trans
        (length_le_encProd_left (encList encBits) encNat (qs, t))
    obtain ⟨ws, hchk, hmap, hlen⟩ := exists_optWitnesses_of_queries hVerA qs hqB
    refine ⟨ws, ?_, ?_⟩
    · simp only [check, hchk, Bool.true_and, decide_eq_true_eq]
      have hcnt : ws.countP Option.isSome = qs.countP (fun q => decide (q ∈ A)) := by
        have h1 : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
          simp [List.countP_map]
        have h2 : (qs.map (fun q => decide (q ∈ A))).countP id =
            qs.countP (fun q => decide (q ∈ A)) := by
          simp [List.countP_map]
        rw [← h1, hmap, h2]
      have hx' : t ≤ qs.countP (fun q => decide (q ∈ A)) := hx
      exact hcnt.symm ▸ hx'
    · have hqlen : qs.length ≤ (EIn (qs, t)).length :=
        (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) qs).trans
          (length_le_encProd_left (encList encBits) encNat (qs, t))
      refine hlen.trans ?_
      simp only [boundP, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact Nat.mul_le_mul_right _ hqlen

/-- Final parallel-decision language: pairs `(a, c)` admitting `c` valid `A`-witnesses among
`gen a` whose indicator mask makes `dec` accept. -/
private def finalParallelLang {α : Type} (A : Set (List Bool)) (gen : α → List (List Bool))
    (dec : α × List Bool → Bool) : Set (α × ℕ) :=
  {x | ∃ mask : List Bool,
    mask.length = (gen x.1).length ∧
    (∀ (i : ℕ) (hi : i < (gen x.1).length), mask.getD i false = true → (gen x.1)[i] ∈ A) ∧
    mask.countP id = x.2 ∧
    dec (x.1, mask) = true}

private theorem finalParallelLang_mem_NP {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} (hA : A ∈ NP encBits)
    {gen : α → List (List Bool)} {dec : α × List Bool → Bool}
    (hgen : ComputableInPolyTime gen enc (encList encBits))
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBool) :
    finalParallelLang A gen dec ∈ NP (encProd enc encNat) := by
  classical
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  let EIn := encProd enc encNat
  let check : (α × ℕ) × List (Option (List Bool)) → Bool := fun x =>
    checkOptWitnesses pA VA (gen x.1.1) x.2 &&
      decide (x.2.countP Option.isSome = x.1.2) &&
      dec (x.1.1, x.2.map Option.isSome)
  have hcheck : ComputableInPolyTime check (encProd EIn (encList (encOption encBits))) encBool := by
    open ComputableInPolyTime in
    have ha : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.1.1)
        (encProd EIn (encList (encOption encBits))) enc :=
      (fst _ _).comp (fst _ _)
    have hc : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.1.2)
        (encProd EIn (encList (encOption encBits))) encNat :=
      (snd _ _).comp (fst _ _)
    have hws : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.2)
        (encProd EIn (encList (encOption encBits))) (encList (encOption encBits)) :=
      snd _ _
    have hcnt : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.2.countP Option.isSome)
        (encProd EIn (encList (encOption encBits))) encUnary :=
      countPWithInput hws ((optionIsSome (snd _ _)).of_enc_eq fun _ => rfl)
    have hmask : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.2.map Option.isSome)
        (encProd EIn (encList (encOption encBits))) encBits :=
      listToBits.comp (mapWithInput hws ((optionIsSome (snd _ _)).of_enc_eq fun _ => rfl))
    exact bool_and'
      (bool_and' (computableInPolyTime_checkOptWitnesses hVA (hgen.comp ha) hws)
        (decide_eq' (encB := encNat) (unary_to_binary.comp hcnt) hc))
      (hdec.comp (ha.prod hmask))
  obtain ⟨pg, hpg⟩ := hgen.polyBounded_length.exists_polynomial
  let D : Decoder (encList (encOption encBits)) := .list (.option .bits)
  let boundP : Polynomial ℕ := pg * (2 * (pA.comp pg + 1) + 1)
  refine mem_NP_of_check (p := boundP) D hcheck (fun ⟨a, c⟩ ws h => ?_) (fun ⟨a, c⟩ hx => ?_)
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hchk, hcnt⟩, hdecT⟩ := h
    obtain ⟨hlen, himp⟩ := mem_of_checkOptWitnesses hVerA hchk
    refine ⟨ws.map Option.isSome, by simp [hlen], fun i hi hsome => ?_, ?_, hdecT⟩
    · have hiw : i < ws.length := hlen ▸ hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiw,
        Option.map_some, Option.getD_some] at hsome
      exact himp i hi (by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
        exact hsome)
    · simpa [List.countP_map] using hcnt
  · obtain ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩ := hx
    have hqlen_gen : (encList encBits (gen a)).length ≤ pg.eval (EIn (a, c)).length :=
      (hpg a).trans (Polynomial.eval_mono pg (length_le_encProd_left enc encNat (a, c)))
    have hqB : ∀ q ∈ gen a, q.length ≤ pg.eval (EIn (a, c)).length := fun q hq =>
      (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) _ q hq).trans
        hqlen_gen
    obtain ⟨ws, hchk, hws_map, hlen_ws⟩ :=
      exists_optWitnesses_of_mask hVerA (gen a) mask hmlen hmimp hqB
    refine ⟨ws, ?_, ?_⟩
    · simp only [check, hchk, hws_map, hmdec, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      have hcnt : ws.countP Option.isSome = mask.countP id := by
        rw [← hws_map, List.countP_map]; rfl
      rw [hcnt, hmcnt]
    · have hgen_le : (gen a).length ≤ pg.eval (EIn (a, c)).length :=
        (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
          hqlen_gen
      refine hlen_ws.trans ?_
      simp only [boundP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_comp]
      exact Nat.mul_le_mul_right _ hgen_le

private theorem PNPParallel_subset_PNPLog {α : Type} (enc : α ↪ List Bool) :
    PNPParallel enc ⊆ PNPLog enc := by
  classical
  intro L hL
  obtain ⟨A, hA, gen, dec, hgen, hdec, hLspec⟩ := mem_PNPParallel.mp hL
  -- Reduce both `censusLang A` and `finalParallelLang A gen dec` to `SAT` via Cook–Levin
  obtain ⟨r₁, hr₁, hr₁_iff⟩ := CookLevin.SAT_npHard _ (censusLang A) (censusLang_mem_NP hA)
  obtain ⟨r₂, hr₂, hr₂_iff⟩ :=
    CookLevin.SAT_npHard _ (finalParallelLang A gen dec) (finalParallelLang_mem_NP hA hgen hdec)
  set SATImg : Set (List Bool) := encCNF '' SAT
  have hSAT_iff (φ : CNF ℕ) : encCNF φ ∈ SATImg ↔ φ ∈ SAT :=
    ⟨fun ⟨_, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨φ, h, rfl⟩⟩
  -- Step 1: oracle bisection over `[1, (gen a).length + 1)` recovers `exactCount a + 1`
  obtain ⟨cg, dg, hpg⟩ := hgen.polyBounded_length.exists_le
  have hlog_gen (a : α) :
      ((gen a).length + 1 - 1).size ≤ (dg + cg + 2) * Nat.log 2 (enc a).length + (dg + cg + 2) := by
    rw [Nat.add_sub_cancel]
    have hlen : (gen a).length ≤ cg * ((enc a).length + 1) ^ dg :=
      (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
        (hpg a)
    have hpow_le : cg * ((enc a).length + 1) ^ dg <
        2 ^ ((dg + cg + 1) * Nat.log 2 (enc a).length + (dg + cg + 1)) := by
      have hbase : (enc a).length + 1 ≤ 2 ^ (Nat.log 2 (enc a).length + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (enc a).length
      have hcg : cg < 2 ^ cg := Nat.lt_two_pow_self
      have h1 : cg * ((enc a).length + 1) ^ dg <
          2 ^ cg * (2 ^ (Nat.log 2 (enc a).length + 1)) ^ dg :=
        Nat.mul_lt_mul_of_lt_of_le' hcg (Nat.pow_le_pow_left hbase dg) (by positivity)
      rw [← pow_mul, ← pow_add] at h1
      refine h1.trans_le (Nat.pow_le_pow_right (by omega) ?_)
      have hm1 : (Nat.log 2 (enc a).length + 1) * dg = dg * Nat.log 2 (enc a).length + dg := by ring
      have hm2 : (dg + cg + 1) * Nat.log 2 (enc a).length =
          dg * Nat.log 2 (enc a).length + (cg + 1) * Nat.log 2 (enc a).length := by ring
      omega
    refine (Nat.size_le.2 (hlen.trans_lt hpow_le)).trans ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  let req₁ : α → ℕ → List Bool := fun a m => encCNF (r₁ (gen a, m))
  have hreq₁ : ComputableInPolyTime (fun q : OracleThresholdQuery α => req₁ q.inst q.target)
      (encOracleThresholdQuery enc) encBits := by
    open ComputableInPolyTime in
    exact (of_eq (encIn := encCNF) (encOut := encBits) fun _ => rfl).comp
      (hr₁.comp ((hgen.comp (encOracleThresholdQuery_inst_polyTime id')).prod
        (encOracleThresholdQuery_target_polyTime id')))
  have hlo : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat :=
    ComputableInPolyTime.const 1
  have hhi : ComputableInPolyTime (fun a : α => (gen a).length + 1) enc encNat := by
    open ComputableInPolyTime in
    exact binary_add' (unary_to_binary.comp ((length_list encBits).comp hgen)) (const 1)
  let rBis : ℕ → ℕ := fun n => (dg + cg + 2) * Nat.log 2 n + (dg + cg + 2)
  have hbis :=
    computableInPolyTimeWithOracleQueries_bisect (r := rBis) SATImg hreq₁ hlo hhi hlog_gen
  -- Identify the bisection result as `exactCount a + 1`
  have hbis_eq (a : α) :
      ((bisectStep (fun m => decide (req₁ a m ∈ SATImg)))^[((gen a).length + 1 - 1).size]
        ⟨1, (gen a).length + 1⟩).lo =
        (gen a).countP (fun q => decide (q ∈ A)) + 1 := by
    set exactCount : ℕ := (gen a).countP (fun q => decide (q ∈ A))
    have hreq₁_iff (m : ℕ) : decide (req₁ a m ∈ SATImg) = true ↔ m ≤ exactCount := by
      simp only [decide_eq_true_eq, req₁, hSAT_iff, ← hr₁_iff, censusLang, Set.mem_ofPred_eq,
        exactCount]
    have hmono : ∀ m m', 1 ≤ m → m ≤ m' → m' < (gen a).length + 1 →
        decide (req₁ a m' ∈ SATImg) = true → decide (req₁ a m ∈ SATImg) = true :=
      fun _ _ _ hmm' _ h => (hreq₁_iff _).2 (hmm'.trans ((hreq₁_iff _).1 h))
    obtain ⟨hlo', hhi', htrue, hfalse⟩ :=
      iterate_bisectStep_spec (lo := 1) (hi := (gen a).length + 1) hmono
    set k := ((bisectStep (fun m => decide (req₁ a m ∈ SATImg)))^[((gen a).length + 1 - 1).size]
      ⟨1, (gen a).length + 1⟩).lo
    have hex_le : exactCount ≤ (gen a).length := List.countP_le_length
    have hk_le : k ≤ exactCount + 1 := by
      by_contra hgt
      have ht := htrue (exactCount + 1) (by omega) (by omega)
      have := (hreq₁_iff (exactCount + 1)).1 ht
      omega
    have hk_ge : exactCount + 1 ≤ k := by
      by_contra hlt
      have hf := hfalse k le_rfl (by omega)
      have hne : ¬ k ≤ exactCount := fun h => by
        have := (hreq₁_iff k).2 h
        rw [this] at hf
        exact Bool.noConfusion hf
      omega
    omega
  -- Step 2: 1 final SAT query for `(a, k - 1) ∈ finalParallelLang A gen dec`
  let req₂ : α × ℕ → List Bool := fun p => encCNF (r₂ (p.1, p.2 - 1))
  have hreq₂ : ComputableInPolyTime req₂ (encProd enc encNat) encBits := by
    open ComputableInPolyTime in
    exact (of_eq (encIn := encCNF) (encOut := encBits) fun _ => rfl).comp
      (hr₂.comp ((fst _ _).prod (binary_sub' (snd _ _) (const 1))))
  have hfinal := computableInPolyTimeWithOracleQueries_query hreq₂ SATImg
  let midLen : ℕ → ℕ := fun n => 2 * n + 1 + (cg * (n + 1) ^ dg + 1)
  have hmid (a : α) :
      (encProd enc encNat
        (a, ((bisectStep (fun m => decide (req₁ a m ∈ SATImg)))^[((gen a).length + 1 - 1).size]
          ⟨1, (gen a).length + 1⟩).lo)).length ≤ midLen (enc a).length := by
    rw [hbis_eq a, length_encProd]
    have hcnt : (gen a).countP (fun q => decide (q ∈ A)) ≤ (gen a).length := List.countP_le_length
    have hlen : (gen a).length ≤ cg * ((enc a).length + 1) ^ dg :=
      (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
        (hpg a)
    have hnat : (encNat ((gen a).countP (fun q => decide (q ∈ A)) + 1)).length ≤
        (gen a).countP (fun q => decide (q ∈ A)) + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.2 Nat.lt_two_pow_self
    dsimp only [midLen]
    omega
  have hcomb := ComputableInPolyTimeWithOracleQueries.bind_with
    (g := fun a k => decide (req₂ (a, k) ∈ SATImg))
    (r₁ := rBis) (r₂ := fun _ => 1) (midLen := midLen) hbis hfinal (fun _ _ _ => le_rfl) hmid
  refine mem_PNPLog_of_mem_PWithOracleQueries image_SAT_mem_NP (c := dg + cg + 3) ?_
  refine ⟨_, hcomb.mono (fun n => by dsimp only [rBis]; nlinarith), fun a => ?_⟩
  set exactCount : ℕ := (gen a).countP (fun q => decide (q ∈ A))
  -- Evaluate the final query at `exactCount`
  rw [hbis_eq a]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq, req₂, hSAT_iff, ← hr₂_iff,
    finalParallelLang, Set.mem_ofPred_eq, hLspec a]
  constructor
  · intro hdecT
    refine ⟨(gen a).map (fun q => decide (q ∈ A)), by simp, fun i hi h => ?_, ?_, hdecT⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      exact h
    · simp [List.countP_map]
  · rintro ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩
    have hmask_eq := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a) mask hmlen
      (fun i hi hb => decide_eq_true (hmimp i hi hb))).2 hmcnt
    rwa [hmask_eq] at hmdec

end ParallelToLog

/-- **Buss–Hay (1991) collapse (`P^{NP[O(log n)]} = P^{NP||}`):** polynomial time with `O(log n)`
adaptive `NP` queries coincides with polynomial time with one round of parallel `NP` queries. -/
theorem PNPLog_eq_PNPParallel {α : Type} (enc : α ↪ List Bool) :
    PNPLog enc = PNPParallel enc :=
  Set.Subset.antisymm (PNPLog_subset_PNPParallel enc) (PNPParallel_subset_PNPLog enc)

/-! ### Part 3: Wagner (1990) `PNPLog`-completeness of `OddMaxSAT` -/

/-- **`OddMaxSAT ∈ PNPLog encCNF`**: bisecting `MaxSATThreshold` on `[1, φ.length + 1)` computes
`MaxSAT.maxClauseScore φ` in at most `φ.length.size ≤ Nat.log 2 |encCNF φ| + 1` queries to `SAT`,
followed by reading bit `0`. -/
theorem OddMaxSAT_mem_PNPLog : OddMaxSAT ∈ PNPLog encCNF := by
  classical
  obtain ⟨r, hr, hr_iff⟩ := CookLevin.SAT_npHard encMaxSATQuery MaxSATThreshold
    MaxSAT.mem_NP_threshold
  set SATImg : Set (List Bool) := encCNF '' SAT
  have hSAT_iff (φ : CNF ℕ) : encCNF φ ∈ SATImg ↔ φ ∈ SAT :=
    ⟨fun ⟨_, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨φ, h, rfl⟩⟩
  let req : CNF ℕ → ℕ → List Bool := fun φ m => encCNF (r ⟨φ, m⟩)
  have hreq : ComputableInPolyTime (fun q : OracleThresholdQuery (CNF ℕ) => req q.inst q.target)
      (encOracleThresholdQuery encCNF) encBits := by
    open ComputableInPolyTime in
    exact (of_eq (encIn := encCNF) (encOut := encBits) fun _ => rfl).comp
      (hr.comp (encMaxSATQuery_mk_polyTime
        (encOracleThresholdQuery_inst_polyTime id')
        (encOracleThresholdQuery_target_polyTime id')))
  have hlo : ComputableInPolyTime (fun _ : CNF ℕ => (1 : ℕ)) encCNF encNat :=
    ComputableInPolyTime.const 1
  have hhi : ComputableInPolyTime (fun φ : CNF ℕ => φ.length + 1) encCNF encNat := by
    open ComputableInPolyTime in
    exact binary_add' (unary_to_binary.comp (SAT.computableInPolyTime_length id')) (const 1)
  have hr_bound (φ : CNF ℕ) :
      (φ.length + 1 - 1).size ≤ 1 * Nat.log 2 (encCNF φ).length + 1 := by
    rw [Nat.add_sub_cancel, one_mul]
    have hlen : φ.length ≤ (encCNF φ).length :=
      SizedListEncoding.length_le (encA := encList (encProd encNat encBool))
        (encL := encList (encList (encProd encNat encBool))) φ
    refine (Nat.size_le_size hlen).trans ?_
    exact Nat.size_le.2 (Nat.lt_pow_succ_log_self (by omega) (encCNF φ).length)
  have hbis := computableInPolyTimeWithOracleQueries_bisect
    (r := fun n => 1 * Nat.log 2 n + 1) SATImg hreq hlo hhi hr_bound
  have hodd_pt : ComputableInPolyTime (fun k : ℕ => (k - 1).testBit 0) encNat encBool := by
    open ComputableInPolyTime in
    exact binary_testBit (binary_sub' id' (const 1)) (const 0)
  refine mem_PNPLog_of_mem_PWithOracleQueries image_SAT_mem_NP (c := 1)
    ⟨_, hbis.map hodd_pt, fun φ => ?_⟩
  have hreq_iff (m : ℕ) :
      decide (req φ m ∈ SATImg) = true ↔ MaxSATQuery.mk φ m ∈ MaxSATThreshold := by
    simp only [decide_eq_true_eq, req, hSAT_iff, ← hr_iff]
  have hfn : (fun m => decide (req φ m ∈ SATImg)) =
      fun m => decide (MaxSATQuery.mk φ m ∈ MaxSATThreshold) :=
    funext fun m => Bool.eq_iff_iff.2 ((hreq_iff m).trans decide_eq_true_iff.symm)
  have hmono : ∀ m m', 1 ≤ m → m ≤ m' → m' < φ.length + 1 →
      decide (MaxSATQuery.mk φ m' ∈ MaxSATThreshold) = true →
      decide (MaxSATQuery.mk φ m ∈ MaxSATThreshold) = true := by
    intro m m' _ hmm' _ ht
    simp only [decide_eq_true_eq, mem_MaxSATThreshold_iff] at ht ⊢
    obtain ⟨σ, hσ⟩ := ht
    exact ⟨σ, hmm'.trans hσ⟩
  have hval :
      ((bisectStep (fun m => decide (req φ m ∈ SATImg)))^[(φ.length + 1 - 1).size]
        ⟨1, φ.length + 1⟩).lo - 1 = MaxSAT.maxClauseScore φ := by
    rw [hfn]
    obtain ⟨hlo', hhi', htrue, hfalse⟩ :=
      iterate_bisectStep_spec (lo := 1) (hi := φ.length + 1) hmono
    set k := ((bisectStep (fun m => decide (MaxSATQuery.mk φ m ∈ MaxSATThreshold)))^[
      (φ.length + 1 - 1).size] ⟨1, φ.length + 1⟩).lo
    obtain ⟨hmax_le, ⟨σ₀, hσ₀⟩, hupper⟩ := MaxSAT.maxClauseScore_spec φ
    have hk_le : k - 1 ≤ MaxSAT.maxClauseScore φ := by
      rcases Nat.eq_or_lt_of_le hlo' with heq | hgt
      · omega
      · have ht := htrue (k - 1) (by omega) (by omega)
        simp only [decide_eq_true_eq, mem_MaxSATThreshold_iff] at ht
        obtain ⟨σ, hσ⟩ := ht
        exact hσ.trans (hupper σ)
    have hk_ge : MaxSAT.maxClauseScore φ ≤ k - 1 := by
      by_contra hgt
      have hf := hfalse k le_rfl (by omega)
      simp only [decide_eq_false_iff_not, mem_MaxSATThreshold_iff] at hf
      exact hf ⟨σ₀, by omega⟩
    omega
  rw [mem_OddMaxSAT, hval, Nat.testBit_zero, decide_eq_true_eq, Nat.odd_iff]

section WagnerHardness

/-- Variable-disjointness additivity of `MaxSAT.maxClauseScore`. -/
private theorem maxClauseScore_append_of_disjoint {φ₁ φ₂ : CNF ℕ}
    (hdisj : ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) :
    MaxSAT.maxClauseScore (φ₁ ++ φ₂) =
      MaxSAT.maxClauseScore φ₁ + MaxSAT.maxClauseScore φ₂ := by
  obtain ⟨-, ⟨σ₁, hσ₁⟩, hle₁⟩ := MaxSAT.maxClauseScore_spec φ₁
  obtain ⟨-, ⟨σ₂, hσ₂⟩, hle₂⟩ := MaxSAT.maxClauseScore_spec φ₂
  obtain ⟨-, ⟨σ, hσ⟩, hle⟩ := MaxSAT.maxClauseScore_spec (φ₁ ++ φ₂)
  refine le_antisymm ?_ ?_
  · rw [← hσ, List.countP_append]
    exact Nat.add_le_add (hle₁ σ) (hle₂ σ)
  · classical
    let τ : ℕ → Bool := fun v => if v ∈ φ₁.vars then σ₁ v else σ₂ v
    have h1 : φ₁.countP (Clause.eval τ) = MaxSAT.maxClauseScore φ₁ := by
      rw [← hσ₁]
      exact CNF.countP_eval_congr fun v hv => by simp [τ, hv]
    have h2 : φ₂.countP (Clause.eval τ) = MaxSAT.maxClauseScore φ₂ := by
      rw [← hσ₂]
      exact CNF.countP_eval_congr fun v hv => by
        have hnot : v ∉ φ₁.vars := fun h => hdisj v h hv
        simp [τ, hnot]
    have := hle τ
    rw [List.countP_append, h1, h2] at this
    exact this

private theorem maxClauseScore_flatten_of_pairwise_disjoint :
    ∀ (fs : List (CNF ℕ)),
      fs.Pairwise (fun φ₁ φ₂ => ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) →
      MaxSAT.maxClauseScore fs.flatten = (fs.map MaxSAT.maxClauseScore).sum
  | [], _ => by
    obtain ⟨h0, -, -⟩ := MaxSAT.maxClauseScore_spec []
    simp only [List.flatten_nil, List.map_nil, List.sum_nil]
    simp only [List.length_nil] at h0
    omega
  | φ :: fs, hpw => by
    rw [List.pairwise_cons] at hpw
    rw [List.flatten_cons, List.map_cons, List.sum_cons,
      maxClauseScore_append_of_disjoint, maxClauseScore_flatten_of_pairwise_disjoint fs hpw.2]
    intro v hv hmem
    obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hmem
    obtain ⟨ψ, hψ, hcψ⟩ := List.mem_flatten.1 hc
    exact hpw.1 ψ hψ v hv (CNF.mem_vars.2 ⟨c, hcψ, b, hlb⟩)

/-- Parity-preserving gap booster: adds `(y, true)` to every clause of `ψ` and appends the unit
clause `[(y, false)]`. When `y ∉ ψ.vars`, its `maxClauseScore` is `ψ.length + 1` if `ψ` is
satisfiable and `ψ.length` otherwise. -/
private def gapBoost (ψ : CNF ℕ) (y : ℕ) : CNF ℕ :=
  ψ.map (fun C => (y, true) :: C) ++ [[(y, false)]]

open Classical in
private theorem maxClauseScore_gapBoost {ψ : CNF ℕ} {y : ℕ} (hy : y ∉ ψ.vars) :
    MaxSAT.maxClauseScore (gapBoost ψ y) =
      ψ.length + if ψ.Satisfiable then 1 else 0 := by
  obtain ⟨hbound, ⟨σopt, hσopt⟩, hle⟩ := MaxSAT.maxClauseScore_spec (gapBoost ψ y)
  have hlen : (gapBoost ψ y).length = ψ.length + 1 := by simp [gapBoost]
  by_cases hsat : ψ.Satisfiable
  · rw [ite_eq_left hsat]
    refine le_antisymm (hbound.trans_eq hlen) ?_
    obtain ⟨σ, hσ⟩ := hsat
    let τ : ℕ → Bool := fun v => if v = y then false else σ v
    have hcount : (gapBoost ψ y).countP (Clause.eval τ) = ψ.length + 1 := by
      rw [gapBoost, List.countP_append, List.countP_singleton]
      have hunit : Clause.eval τ [(y, false)] = true := by simp [τ]
      have hall : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval τ) = ψ.length := by
        rw [List.countP_map]
        refine List.countP_eq_length.2 fun C hC => ?_
        have hCtrue : Clause.eval σ C = true := (CNF.eval_eq_true_iff σ ψ).1 hσ C hC
        obtain ⟨l, hlC, hlσ⟩ := (Clause.eval_eq_true_iff σ C).1 hCtrue
        have hly : l.1 ≠ y := fun heq => hy (heq ▸ CNF.mem_vars.2 ⟨C, hC, l.2, hlC⟩)
        have hCτ : Clause.eval τ C = true :=
          (Clause.eval_eq_true_iff τ C).2 ⟨l, hlC, by simp [τ, hly, hlσ]⟩
        simp [hCτ]
      simp [hunit, hall]
    exact hcount ▸ hle τ
  · rw [ite_eq_right hsat, add_zero]
    refine le_antisymm ?_ ?_
    · rw [← hσopt, gapBoost, List.countP_append, List.countP_singleton]
      cases hyval : σopt y with
      | true =>
        have hunitF : Clause.eval σopt [(y, false)] = false := by simp [hyval]
        rw [hunitF, ite_eq_right (by decide : ¬ false = true), add_zero]
        exact (List.countP_le_length).trans_eq (List.length_map ..)
      | false =>
        have hnotall : ¬ ∀ C ∈ ψ, Clause.eval σopt C = true := fun hall =>
          hsat ⟨σopt, (CNF.eval_eq_true_iff σopt ψ).2 hall⟩
        push Not at hnotall
        obtain ⟨C₀, hC₀, hC₀f⟩ := hnotall
        have hC₀false : Clause.eval σopt ((y, true) :: C₀) = false := by
          simp [hyval, Bool.eq_false_iff.2 hC₀f]
        have hle_len : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval σopt) ≤ ψ.length :=
          List.countP_le_length.trans_eq (List.length_map ..)
        have hne_len : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval σopt) ≠ ψ.length := by
          intro heq
          have hall := List.countP_eq_length.1 (heq.trans (List.length_map ..).symm)
          have hT := hall ((y, true) :: C₀) (List.mem_map_of_mem hC₀)
          rw [hC₀false] at hT
          exact Bool.noConfusion hT
        have hlt : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval σopt) < ψ.length := by
          omega
        simp only [Clause.eval_cons, Literal.eval, hyval, beq_self_eq_true, Bool.true_or,
          ↓reduceIte]
        omega
    · let τ : ℕ → Bool := fun _ => true
      have hcount : ψ.length ≤ (gapBoost ψ y).countP (Clause.eval τ) := by
        rw [gapBoost, List.countP_append]
        have hall : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval τ) = ψ.length := by
          rw [List.countP_map]
          have : ∀ C ∈ ψ, (Clause.eval τ ∘ fun C => (y, true) :: C) C = true := fun C _ => by
            simp [τ]
          exact (List.countP_eq_length.2 this)
        omega
      exact hcount.trans (hle τ)

/-- Shift every variable `v` in `ψ` to `stride * (v + 1) + t`. -/
private def shiftCNF (stride t : ℕ) (ψ : CNF ℕ) : CNF ℕ :=
  ψ.relabel (fun v => stride * (v + 1) + t)

private theorem shiftCNF_satisfiable_iff {stride t : ℕ} (hs : 1 ≤ stride) (ψ : CNF ℕ) :
    (shiftCNF stride t ψ).Satisfiable ↔ ψ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [shiftCNF, CNF.eval_relabel] at hσ
    exact ⟨fun v => σ (stride * (v + 1) + t), hσ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun u => σ ((u - t) / stride - 1), ?_⟩
    rw [shiftCNF, CNF.eval_relabel]
    have hcomp : (fun u => σ ((u - t) / stride - 1)) ∘ (fun v => stride * (v + 1) + t) = σ := by
      funext v
      simp only [Function.comp_apply, Nat.add_sub_cancel,
        Nat.mul_div_cancel_left _ (by omega : 0 < stride)]
    rwa [hcomp]

private theorem mem_vars_shiftCNF {stride t : ℕ} {ψ : CNF ℕ} {u : ℕ}
    (hu : u ∈ (shiftCNF stride t ψ).vars) : ∃ v, u = stride * (v + 1) + t := by
  obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hu
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨⟨v, b'⟩, -, hlit⟩ := List.mem_map.1 hlb
  exact ⟨v, (Prod.mk.inj hlit).1.symm⟩

private theorem mem_vars_boostBlock {stride t : ℕ} {ψ : CNF ℕ} {u : ℕ}
    (hu : u ∈ (gapBoost (shiftCNF stride t ψ) t).vars) :
    u = t ∨ ∃ v, u = stride * (v + 1) + t := by
  obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hu
  rcases List.mem_append.1 hc with hmap | hunit
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hmap
    rcases List.mem_cons.1 hlb with heq | hmem
    · exact Or.inl (Prod.mk.inj heq).1
    · exact Or.inr (mem_vars_shiftCNF (CNF.mem_vars.2 ⟨c₀, hc₀, b, hmem⟩))
  · simp only [List.mem_singleton] at hunit
    subst hunit
    simp only [List.mem_singleton, Prod.mk.injEq] at hlb
    exact Or.inl hlb.1

private theorem mod_eq_of_mem_vars_boostBlock {stride t : ℕ} (ht : t < stride)
    {ψ : CNF ℕ} {u : ℕ} (hu : u ∈ (gapBoost (shiftCNF stride t ψ) t).vars) :
    u % stride = t := by
  rcases mem_vars_boostBlock hu with rfl | ⟨v, rfl⟩
  · exact Nat.mod_eq_of_lt ht
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

open Classical in
/-- Unified Wagner `NP` predicate family indexed by `(a, t)` (`t = 2 * c` checks `c ≤ c*`;
`t = 2 * c + 1` checks `c + 1 ≤ c*` or `c` valid witnesses with `dec = false`). -/
private def wagnerLang {α : Type} (A : Set (List Bool)) (gen : α → List (List Bool))
    (dec : α × List Bool → Bool) : Set (α × ℕ) :=
  {x |
    if x.2.testBit 0 = false then
      x.2 >>> 1 ≤ (gen x.1).countP (fun q => decide (q ∈ A))
    else
      x.2 >>> 1 + 1 ≤ (gen x.1).countP (fun q => decide (q ∈ A)) ∨
        ∃ mask : List Bool,
          mask.length = (gen x.1).length ∧
          (∀ (i : ℕ) (hi : i < (gen x.1).length), mask.getD i false = true → (gen x.1)[i] ∈ A) ∧
          mask.countP id = x.2 >>> 1 ∧
          dec (x.1, mask) = false}

private theorem wagnerLang_mem_NP {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} (hA : A ∈ NP encBits)
    {gen : α → List (List Bool)} {dec : α × List Bool → Bool}
    (hgen : ComputableInPolyTime gen enc (encList encBits))
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBool) :
    wagnerLang A gen dec ∈ NP (encProd enc encNat) := by
  classical
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  let EIn := encProd enc encNat
  let check : (α × ℕ) × List (Option (List Bool)) → Bool := fun x =>
    let cnt := x.2.countP Option.isSome
    let c := x.1.2 >>> 1
    checkOptWitnesses pA VA (gen x.1.1) x.2 &&
      if !(x.1.2.testBit 0) then
        decide (c ≤ cnt)
      else
        decide (c + 1 ≤ cnt) || (decide (cnt = c) && !dec (x.1.1, x.2.map Option.isSome))
  have hcheck : ComputableInPolyTime check (encProd EIn (encList (encOption encBits))) encBool := by
    open ComputableInPolyTime in
    have ha : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.1.1)
        (encProd EIn (encList (encOption encBits))) enc :=
      (fst _ _).comp (fst _ _)
    have ht : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.1.2)
        (encProd EIn (encList (encOption encBits))) encNat :=
      (snd _ _).comp (fst _ _)
    have hws : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.2)
        (encProd EIn (encList (encOption encBits))) (encList (encOption encBits)) :=
      snd _ _
    have hcnt : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.2.countP Option.isSome)
        (encProd EIn (encList (encOption encBits))) encNat :=
      unary_to_binary.comp (countPWithInput hws ((optionIsSome (snd _ _)).of_enc_eq fun _ => rfl))
    have hc : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.1.2 >>> 1)
        (encProd EIn (encList (encOption encBits))) encNat :=
      binary_shiftRight' ht (const 1)
    have hmask : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => x.2.map Option.isSome)
        (encProd EIn (encList (encOption encBits))) encBits :=
      listToBits.comp (mapWithInput hws ((optionIsSome (snd _ _)).of_enc_eq fun _ => rfl))
    have heven : ComputableInPolyTime
        (fun x : (α × ℕ) × List (Option (List Bool)) => !(x.1.2.testBit 0))
        (encProd EIn (encList (encOption encBits))) encBool :=
      bool_not.comp (binary_testBit ht (const 0))
    have hbranch := ite' heven
      (binary_le' hc hcnt)
      (bool_or' (binary_le' (binary_add' hc (const 1)) hcnt)
        (bool_and' (decide_eq' (encB := encNat) hcnt hc)
          (bool_not.comp (hdec.comp (ha.prod hmask)))))
    exact bool_and' (computableInPolyTime_checkOptWitnesses hVA (hgen.comp ha) hws) hbranch
  obtain ⟨pg, hpg⟩ := hgen.polyBounded_length.exists_polynomial
  let D : Decoder (encList (encOption encBits)) := .list (.option .bits)
  let boundP : Polynomial ℕ := pg * (2 * (pA.comp pg + 1) + 1)
  refine mem_NP_of_check (p := boundP) D hcheck (fun ⟨a, t⟩ ws h => ?_) (fun ⟨a, t⟩ hx => ?_)
  · simp only [check, Bool.and_eq_true] at h
    obtain ⟨hchk, hbr⟩ := h
    obtain ⟨hlen, himp⟩ := mem_of_checkOptWitnesses hVerA hchk
    have hdom := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a)
      (ws.map Option.isSome) (by simp [hlen]) (fun i hi hsome => by
        have hiw : i < ws.length := hlen ▸ hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiw,
          Option.map_some, Option.getD_some] at hsome
        have hget : (ws.getD i none).isSome = true := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
          exact hsome
        exact decide_eq_true (himp i hi hget))).1
    have hcnt_eq : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
      simp [List.countP_map]
    simp only [wagnerLang, Set.mem_ofPred_eq]
    cases hb : t.testBit 0 with
    | false =>
      simp only [hb, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hbr ⊢
      exact hbr.trans (hcnt_eq ▸ hdom)
    | true =>
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbr ⊢
      rcases hbr with hge | ⟨heq, hdecF⟩
      · exact Or.inl (hge.trans (hcnt_eq ▸ hdom))
      · refine Or.inr ⟨ws.map Option.isSome, by simp [hlen], fun i hi hsome => ?_, ?_, hdecF⟩
        · have hiw : i < ws.length := hlen ▸ hi
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiw,
            Option.map_some, Option.getD_some] at hsome
          exact himp i hi (by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
            exact hsome)
        · rw [hcnt_eq, heq]
  · have hqlen_gen : (encList encBits (gen a)).length ≤ pg.eval (EIn (a, t)).length :=
      (hpg a).trans (Polynomial.eval_mono pg (length_le_encProd_left enc encNat (a, t)))
    have hqB : ∀ q ∈ gen a, q.length ≤ pg.eval (EIn (a, t)).length := fun q hq =>
      (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) _ q hq).trans
        hqlen_gen
    have hgen_le : (gen a).length ≤ pg.eval (EIn (a, t)).length :=
      (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
        hqlen_gen
    have hbound_finish : ∀ ws : List (Option (List Bool)),
        (encList (encOption encBits) ws).length ≤
          (gen a).length * (2 * (pA.eval (pg.eval (EIn (a, t)).length) + 1) + 1) →
        (encList (encOption encBits) ws).length ≤ boundP.eval (EIn (a, t)).length := by
      intro ws hlen_ws
      refine hlen_ws.trans ?_
      simp only [boundP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
        Polynomial.eval_one, Polynomial.eval_comp]
      exact Nat.mul_le_mul_right _ hgen_le
    simp only [wagnerLang, Set.mem_ofPred_eq] at hx
    cases hb : t.testBit 0 with
    | false =>
      simp only [hb, ↓reduceIte] at hx
      obtain ⟨ws, hchk, hws_map, hlen_ws⟩ := exists_optWitnesses_of_queries hVerA (gen a) hqB
      refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
      have hcnt : ws.countP Option.isSome = (gen a).countP (fun q => decide (q ∈ A)) := by
        have h1 : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
          simp [List.countP_map]
        have h2 : ((gen a).map (fun q => decide (q ∈ A))).countP id =
            (gen a).countP (fun q => decide (q ∈ A)) := by simp [List.countP_map]
        rw [← h1, hws_map, h2]
      simp only [check, hchk, hb, Bool.not_false, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
      exact hcnt.symm ▸ hx
    | true =>
      simp only [hb, Bool.true_eq_false, ↓reduceIte] at hx
      rcases hx with hge | ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩
      · obtain ⟨ws, hchk, hws_map, hlen_ws⟩ := exists_optWitnesses_of_queries hVerA (gen a) hqB
        refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
        have hcnt : ws.countP Option.isSome = (gen a).countP (fun q => decide (q ∈ A)) := by
          have h1 : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
            simp [List.countP_map]
          have h2 : ((gen a).map (fun q => decide (q ∈ A))).countP id =
              (gen a).countP (fun q => decide (q ∈ A)) := by simp [List.countP_map]
          rw [← h1, hws_map, h2]
        simp only [check, hchk, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (hcnt.symm ▸ hge)
      · obtain ⟨ws, hchk, hws_map, hlen_ws⟩ :=
          exists_optWitnesses_of_mask hVerA (gen a) mask hmlen hmimp hqB
        refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
        have hcnt : ws.countP Option.isSome = mask.countP id := by
          rw [← hws_map, List.countP_map]; rfl
        simp only [check, hchk, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hws_map,
          hmdec, hcnt, hmcnt, decide_true, Bool.not_false, Bool.and_true, Bool.or_true]

private theorem sum_range_indicator (N k : ℕ) (hk : k < N) (p : ℕ → Bool)
    (hlt : ∀ t < k, p t = true) (hgt : ∀ t, k < t → t < N → p t = false) :
    ((List.range N).map (fun t => if p t = true then 1 else 0)).sum =
      k + if p k = true then 1 else 0 := by
  have hgen : ∀ n ≤ N,
      ((List.range n).map (fun t => if p t = true then 1 else 0)).sum =
        if n ≤ k then n else k + if p k = true then 1 else 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih (by omega)]
      by_cases h1 : n < k
      · simp only [show n ≤ k by omega, show n + 1 ≤ k by omega, hlt n h1, ↓reduceIte]
      · by_cases h2 : n = k
        · subst h2
          simp only [le_rfl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
        · simp only [show ¬ n ≤ k by omega, show ¬ n + 1 ≤ k by omega,
            hgt n (by omega) (by omega), Bool.false_eq_true, ↓reduceIte, add_zero]
  have := hgen N le_rfl
  rwa [ite_eq_right (by omega : ¬ N ≤ k)] at this

/-- Shifting and adding a guard literal to a clause is polynomial-time in `((stride, t), C)`. -/
private theorem computableInPolyTime_boostClause :
    ComputableInPolyTime
      (fun y : (ℕ × ℕ) × Clause ℕ =>
        (y.1.2, true) :: y.2.map (fun l => (y.1.1 * (l.1 + 1) + y.1.2, l.2)))
      (encProd (encProd encNat encNat) (encList (encProd encNat encBool)))
      (encList (encProd encNat encBool)) := by
  open ComputableInPolyTime in
  let EP := encProd encNat encNat
  let ELit := encProd encNat encBool
  let EClause := encList ELit
  have hshiftLit : ComputableInPolyTime
      (fun z : (ℕ × ℕ) × Literal ℕ => (z.1.1 * (z.2.1 + 1) + z.1.2, z.2.2))
      (encProd EP ELit) ELit := by
    have hstr : ComputableInPolyTime (fun z : (ℕ × ℕ) × Literal ℕ => z.1.1)
        (encProd EP ELit) encNat := (fst encNat encNat).comp (fst EP ELit)
    have ht : ComputableInPolyTime (fun z : (ℕ × ℕ) × Literal ℕ => z.1.2)
        (encProd EP ELit) encNat := (snd encNat encNat).comp (fst EP ELit)
    have hv : ComputableInPolyTime (fun z : (ℕ × ℕ) × Literal ℕ => z.2.1)
        (encProd EP ELit) encNat := (fst encNat encBool).comp (snd EP ELit)
    have hb : ComputableInPolyTime (fun z : (ℕ × ℕ) × Literal ℕ => z.2.2)
        (encProd EP ELit) encBool := (snd encNat encBool).comp (snd EP ELit)
    exact (binary_add' (binary_mul' hstr (binary_add' hv (const 1))) ht).prod hb
  have hmap : ComputableInPolyTime
      (fun y : (ℕ × ℕ) × Clause ℕ =>
        y.2.map (fun l => (y.1.1 * (l.1 + 1) + y.1.2, l.2)))
      (encProd EP EClause) EClause :=
    mapWith hshiftLit (fst EP EClause) (snd EP EClause)
  exact cons' (((snd encNat encNat).comp (fst EP EClause)).prod (const true)) hmap

/-- Polynomial-time computability of the Wagner parity-boosted disjoint-block CNF compiler. -/
private theorem computableInPolyTime_wagnerBlock {α : Type} {enc : α ↪ List Bool}
    {stride : α → ℕ} {redW : α × ℕ → CNF ℕ}
    (hstride : ComputableInPolyTime stride enc encNat)
    (hredW_u : ComputableInPolyTime redW (encProd enc encUnary) encCNF) :
    ComputableInPolyTime
      (fun x : α × ℕ => gapBoost (shiftCNF (stride x.1) x.2 (redW x)) x.2)
      (encProd enc encUnary) encCNF := by
  open ComputableInPolyTime in
  let E := encProd enc encUnary
  let EP := encProd encNat encNat
  let EClause := encList (encProd encNat encBool)
  have hpar : ComputableInPolyTime (fun x : α × ℕ => (stride x.1, x.2)) E EP :=
    (hstride.comp (fst enc encUnary)).prod (unary_to_binary.comp (snd enc encUnary))
  have hredW_list : ComputableInPolyTime redW E (encList EClause) :=
    hredW_u.of_enc_eq fun _ => rfl
  have hmain : ComputableInPolyTime
      (fun x : α × ℕ =>
        (shiftCNF (stride x.1) x.2 (redW x)).map (fun C => (x.2, true) :: C))
      E (encList EClause) :=
    (mapWith computableInPolyTime_boostClause hpar hredW_list).of_enc_eq fun x => by
      congr 1
      simp [shiftCNF, CNF.relabel, Clause.relabel, List.map_map, Function.comp_def]
  have hunit : ComputableInPolyTime (fun x : α × ℕ => [[(x.2, false)]]) E (encList EClause) :=
    cons' (cons' ((unary_to_binary.comp (snd enc encUnary)).prod (const false)) (const []))
      (const [])
  exact (listAppend' hmain hunit).of_enc_eq fun _ => rfl

/-- **Wagner (1990) completeness (`OddMaxSAT` is complete for `PNPLog = PNPParallel`):**
every problem in `PNPLog` reduces in polynomial time to `OddMaxSAT`. -/
theorem OddMaxSAT_PNPLogComplete : PolyTimeComplete @PNPLog encCNF OddMaxSAT := by
  classical
  refine ⟨OddMaxSAT_mem_PNPLog, fun α enc L hL => ?_⟩
  dsimp only at hL ⊢
  rw [PNPLog_eq_PNPParallel] at hL
  obtain ⟨A, hA, gen, dec, hgen, hdec, hLspec⟩ := mem_PNPParallel.mp hL
  obtain ⟨redW, hredW, hredW_iff⟩ :=
    CookLevin.SAT_npHard _ (wagnerLang A gen dec) (wagnerLang_mem_NP hA hgen hdec)
  -- Reduction map `F : α → CNF ℕ`
  let numBlocks : α → ℕ := fun a => 2 * (gen a).length + 2
  let stride : α → ℕ := fun a => 2 * (gen a).length + 3
  let blockCNF : α × ℕ → CNF ℕ := fun x =>
    gapBoost (shiftCNF (stride x.1) x.2 (redW x)) x.2
  let totalClauses : α → ℕ := fun a =>
    ((List.range (numBlocks a)).flatMap (fun t => redW (a, t))).length
  let F : α → CNF ℕ := fun a =>
    ((List.range (numBlocks a)).flatMap (fun t => blockCNF (a, t))) ++
      if (totalClauses a).testBit 0 then [[(numBlocks a, true)]] else []
  have hnumBlocks : ComputableInPolyTime numBlocks enc encUnary := by
    open ComputableInPolyTime in
    have hm : ComputableInPolyTime (fun a => (gen a).length) enc encUnary :=
      (length_list encBits).comp hgen
    exact (unary_add' (unary_add' hm hm) (const 2)).of_enc_eq fun a => by
      dsimp only [numBlocks]; congr 1; omega
  have hstride : ComputableInPolyTime stride enc encNat := by
    open ComputableInPolyTime in
    exact (binary_add' (unary_to_binary.comp hnumBlocks) (const 1)).of_enc_eq fun _ => rfl
  have hredW_u : ComputableInPolyTime (fun x : α × ℕ => redW x)
      (encProd enc encUnary) encCNF :=
    hredW.comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have hblockCNF : ComputableInPolyTime blockCNF (encProd enc encUnary) encCNF :=
    computableInPolyTime_wagnerBlock hstride hredW_u
  have hF : ComputableInPolyTime F enc encCNF := by
    open ComputableInPolyTime in
    let EClause := encList (encProd encNat encBool)
    have hblocks : ComputableInPolyTime
        (fun a => (List.range (numBlocks a)).flatMap (fun t => blockCNF (a, t)))
        enc (encList EClause) :=
      flatMapWithInput (encIn := enc) (encA := encUnary) (encB := EClause)
        (range.comp hnumBlocks) (hblockCNF.of_enc_eq fun _ => rfl)
    have htot : ComputableInPolyTime totalClauses enc encUnary :=
      (length_list EClause).comp
        (flatMapWithInput (encIn := enc) (encA := encUnary) (encB := EClause)
          (range.comp hnumBlocks) (hredW_u.of_enc_eq fun _ => rfl))
    have hpad : ComputableInPolyTime
        (fun a => if (totalClauses a).testBit 0 then [[(numBlocks a, true)]] else ([] : CNF ℕ))
        enc (encList EClause) :=
      ite' (unary_testBit' htot (const 0))
        (cons' (cons' ((unary_to_binary.comp hnumBlocks).prod (const true)) (const [])) (const []))
        (const [])
    exact (listAppend' hblocks hpad).of_enc_eq fun _ => rfl
  refine ⟨F, hF, fun a => ?_⟩
  -- Compute exact `MaxSAT.maxClauseScore (F a)` via pairwise variable disjointness
  set N := numBlocks a
  set str := stride a
  have hstr_pos : 1 ≤ str := by dsimp only [str, stride]; omega
  set blocks : List (CNF ℕ) := (List.range N).map (fun t => blockCNF (a, t))
  set padCNF : CNF ℕ := if (totalClauses a).testBit 0 then [[(N, true)]] else []
  have hF_eq : F a = blocks.flatten ++ padCNF := by
    simp only [F, blocks, padCNF, N, List.flatMap_def]
  have hpw : blocks.Pairwise (fun φ₁ φ₂ => ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {t₁ t₂} ht₁ ht₂ hlt v hv₁ hv₂ => ?_)
      List.pairwise_lt_range
    have ht₁_lt : t₁ < str := by
      have := List.mem_range.1 ht₁; dsimp only [str, stride, N, numBlocks] at *; omega
    have ht₂_lt : t₂ < str := by
      have := List.mem_range.1 ht₂; dsimp only [str, stride, N, numBlocks] at *; omega
    have hm₁ := mod_eq_of_mem_vars_boostBlock ht₁_lt hv₁
    have hm₂ := mod_eq_of_mem_vars_boostBlock ht₂_lt hv₂
    omega
  have hdisj_pad : ∀ v ∈ CNF.vars (blocks.flatten : CNF ℕ), v ∉ padCNF.vars := by
    intro v hv hvp
    obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hv
    obtain ⟨φ, hφ, hcφ⟩ := List.mem_flatten.1 hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hφ
    have ht_lt : t < str := by
      have := List.mem_range.1 ht; dsimp only [str, stride, N, numBlocks] at *; omega
    have hm := mod_eq_of_mem_vars_boostBlock ht_lt (CNF.mem_vars.2 ⟨c, hcφ, b, hlb⟩)
    have hvN : v = N := by
      dsimp only [padCNF] at hvp
      split_ifs at hvp
      · simpa [CNF.vars] using hvp
      · simp [CNF.vars] at hvp
    have hN_lt : N < str := by dsimp only [str, stride, N, numBlocks]; omega
    rw [hvN, Nat.mod_eq_of_lt hN_lt] at hm
    have := List.mem_range.1 ht
    omega
  have hscore_block (t : ℕ) (ht : t < N) :
      MaxSAT.maxClauseScore (blockCNF (a, t)) =
        (redW (a, t)).length + if decide ((a, t) ∈ wagnerLang A gen dec) = true then 1 else 0 := by
    have ht_lt : t < str := by dsimp only [str, stride, N, numBlocks] at *; omega
    have hnot : t ∉ (shiftCNF str t (redW (a, t))).vars := by
      intro hm
      obtain ⟨v, hv⟩ := mem_vars_shiftCNF hm
      have : str ≤ str * (v + 1) := Nat.le_mul_of_pos_right str (Nat.succ_pos v)
      omega
    rw [show blockCNF (a, t) = gapBoost (shiftCNF str t (redW (a, t))) t from rfl,
      maxClauseScore_gapBoost hnot]
    have hlen : (shiftCNF str t (redW (a, t))).length = (redW (a, t)).length := by
      simp [shiftCNF, CNF.relabel]
    rw [hlen, shiftCNF_satisfiable_iff hstr_pos]
    have hsat : (redW (a, t)).Satisfiable ↔ (a, t) ∈ wagnerLang A gen dec := (hredW_iff (a, t)).symm
    simp only [decide_eq_true_eq, hsat]
  have hscore_pad :
      MaxSAT.maxClauseScore padCNF = if (totalClauses a).testBit 0 then 1 else 0 := by
    dsimp only [padCNF]
    split_ifs
    · obtain ⟨h1, -, hle⟩ := MaxSAT.maxClauseScore_spec [[(N, true)]]
      have hge : 1 ≤ MaxSAT.maxClauseScore [[(N, true)]] := by
        have := hle (fun _ => true)
        simpa using this
      simp only [List.length_singleton] at h1
      omega
    · obtain ⟨h0, -, -⟩ := MaxSAT.maxClauseScore_spec []
      simp only [List.length_nil] at h0
      omega
  have hblocks_sum :
      (blocks.map MaxSAT.maxClauseScore).sum =
        totalClauses a +
          ((List.range N).map (fun t =>
            if decide ((a, t) ∈ wagnerLang A gen dec) = true then 1 else 0)).sum := by
    have hmap : blocks.map MaxSAT.maxClauseScore =
        (List.range N).map (fun t =>
          (redW (a, t)).length +
            if decide ((a, t) ∈ wagnerLang A gen dec) = true then 1 else 0) := by
      simp only [blocks, List.map_map, Function.comp_def]
      exact List.map_congr_left fun t ht => hscore_block t (List.mem_range.1 ht)
    rw [hmap]
    have hsplit : ∀ (l : List ℕ) (f₁ f₂ : ℕ → ℕ),
        (l.map fun t => f₁ t + f₂ t).sum = (l.map f₁).sum + (l.map f₂).sum := by
      intro l f₁ f₂
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    rw [hsplit]
    congr 1
    simp only [totalClauses, List.length_flatMap, N]
  -- Evaluate the exact count of `t < N` in `wagnerLang`
  set cstar := (gen a).countP (fun q => decide (q ∈ A))
  have hcstar_le : cstar ≤ (gen a).length := List.countP_le_length
  have hk_lt : 2 * cstar + 1 < N := by dsimp only [N, numBlocks]; omega
  have hwag_lt : ∀ t < 2 * cstar + 1, decide ((a, t) ∈ wagnerLang A gen dec) = true := by
    intro t ht
    rw [decide_eq_true_eq]
    simp only [wagnerLang, Set.mem_ofPred_eq, Nat.shiftRight_eq_div_pow, pow_one]
    cases hb : t.testBit 0 with
    | false =>
      simp only [↓reduceIte]
      omega
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hodd : t % 2 = 1 := by simpa [Nat.testBit_zero] using hb
      exact Or.inl (by omega)
  have hwag_gt : ∀ t, 2 * cstar + 1 < t → t < N →
      decide ((a, t) ∈ wagnerLang A gen dec) = false := by
    intro t ht _
    rw [decide_eq_false_iff_not]
    simp only [wagnerLang, Set.mem_ofPred_eq, Nat.shiftRight_eq_div_pow, pow_one]
    cases hb : t.testBit 0 with
    | false =>
      simp only [↓reduceIte]
      have heven : t % 2 = 0 := by
        have h := Nat.testBit_zero t
        rw [hb] at h
        have hne : t % 2 ≠ 1 := by simpa using h.symm
        omega
      omega
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      rintro (hge | ⟨mask, hmlen, hmimp, hmcnt, -⟩)
      · omega
      · have hdom := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a) mask hmlen
          (fun i hi hb' => decide_eq_true (hmimp i hi hb'))).1
        omega
  have hwag_at : decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true ↔ a ∉ L := by
    rw [decide_eq_true_eq, hLspec a]
    have htb : (2 * cstar + 1).testBit 0 = true := by
      rw [Nat.testBit_zero]; simp
    have hsh : (2 * cstar + 1) >>> 1 = cstar := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
    simp only [wagnerLang, Set.mem_ofPred_eq, htb, Bool.true_eq_false, ↓reduceIte, hsh]
    constructor
    · rintro (hge | ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩)
      · omega
      · have hmask_eq := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a) mask hmlen
          (fun i hi hb' => decide_eq_true (hmimp i hi hb'))).2 hmcnt
        rw [hmask_eq] at hmdec
        simp [hmdec]
    · intro hnot
      refine Or.inr ⟨(gen a).map (fun q => decide (q ∈ A)), by simp, ?_, ?_, ?_⟩
      · intro i hi h
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some, decide_eq_true_eq] at h
        exact h
      · simp [List.countP_map, cstar]
      · exact Bool.eq_false_iff.2 hnot
  have hsum_wag := sum_range_indicator N (2 * cstar + 1) hk_lt
    (fun t => decide ((a, t) ∈ wagnerLang A gen dec)) hwag_lt hwag_gt
  have hscore_F : MaxSAT.maxClauseScore (F a) =
      (totalClauses a + if (totalClauses a).testBit 0 then 1 else 0) +
        (2 * cstar + 1 +
          if decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true then 1 else 0) := by
    rw [hF_eq, maxClauseScore_append_of_disjoint hdisj_pad,
      maxClauseScore_flatten_of_pairwise_disjoint blocks hpw, hblocks_sum, hscore_pad, hsum_wag]
    omega
  have heven_base : (totalClauses a + if (totalClauses a).testBit 0 then 1 else 0) % 2 = 0 := by
    cases hb : (totalClauses a).testBit 0 with
    | true =>
      have h1 : totalClauses a % 2 = 1 := by simpa [Nat.testBit_zero] using hb
      simp only [↓reduceIte]; omega
    | false =>
      have h0 : totalClauses a % 2 = 0 := by
        have h := Nat.testBit_zero (totalClauses a)
        rw [hb] at h
        have hne : totalClauses a % 2 ≠ 1 := by simpa using h.symm
        omega
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  rw [mem_OddMaxSAT, hscore_F, Nat.odd_iff]
  by_cases ha : a ∈ L
  · have hf : ¬ decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true := fun h =>
      (hwag_at.1 h) ha
    rw [ite_eq_right hf]
    simp only [ha, add_zero, true_iff]
    omega
  · have ht : decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true := hwag_at.2 ha
    rw [ite_eq_left ht]
    simp only [ha, false_iff]
    omega

end WagnerHardness

end Cslib.Complexity

