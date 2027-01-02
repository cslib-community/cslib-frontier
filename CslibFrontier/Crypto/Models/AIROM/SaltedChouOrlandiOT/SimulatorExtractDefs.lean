/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch

/-!
# Black-Box 5-Mode Square-DH Extractor Definitions for Salted Chou-Orlandi OT

Defines the key-value trace handler `coOtKeyLog`, the stage-2 adaptive interception handler
`coOtInterceptHandler`, the 5-mode `2 * T`-query Square-DH extractor `coOtSimToSqDH`, its query
bound `isQueryBounded_coOtSimToSqDH`, and basic execution identities used by `SimulatorExtract`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.coOtKeyLog`: newest-first `(query, reply)` trace handler.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.CoOtInterceptState`: stage-2 interception state.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.coOtInterceptHandler`: adaptive interception handler.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.coOtSimExtractMode`: mode body of `coOtSimToSqDH`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.coOtSimToSqDH`: 5-mode `2 * T`-query black-box
  Square-DH extractor.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.isQueryBounded_coOtSimToSqDH`: `2 * T`-query bound.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section ExtractorDefs

variable {Salt G State : Type} {q mLen T : ℕ}

/-- Extract the DH element from a domain query without chained projections. -/
@[expose] public def coOtDomDhElem (x : SaltedCoOtDomain Salt G) : G :=
  let (_, tag) := x
  tag.dhElem

/-- Extract the DH element from an optional domain query, defaulting to `0`. -/
@[expose] public def coOtOptDhElem [Zero G] (o : Option (SaltedCoOtDomain Salt G)) : G :=
  match o with
  | none => 0
  | some x => coOtDomDhElem x

/-- Trace handler recording `(query, reply)` pairs in newest-first order. -/
@[expose] public noncomputable def coOtKeyLog :
    SaltedCoOtDomain Salt G →
      StateT (List (SaltedCoOtDomain Salt G × BitString mLen))
        (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
    (fun x r => [(x, r)])

private theorem isQueryBounded_coOtKeyLog (x : SaltedCoOtDomain Salt G)
    (log : List (SaltedCoOtDomain Salt G × BitString mLen)) :
    (coOtKeyLog x log).IsQueryBounded 1 := by
  simp only [coOtKeyLog, OracleComp.traceHandler_apply, map_eq_pure_bind]
  exact ((IsQueryBounded.query x).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- State of the stage-2 adaptive interception handler used in Modes 3 and 4 of `coOtSimToSqDH`. -/
public structure CoOtInterceptState (Salt G : Type) where
  /-- Number of stage-2 queries observed so far. -/
  step : ℕ
  /-- Query intercepted at index `i` (answered with the programmed pad). -/
  first : Option (SaltedCoOtDomain Salt G)
  /-- Query recorded at index `j` after interception. -/
  second : Option (SaltedCoOtDomain Salt G)

/-- Stage-2 adaptive interception handler: intercepts the `i`-th query with `pad` (consistently
replaying `pad` on repeats of that query without querying the oracle) and records the `j`-th
distinct query in `second`. Makes at most `1` outer oracle query per call. -/
@[expose] public noncomputable def coOtInterceptHandler [DecidableEq Salt] [DecidableEq G]
    (i j : ℕ) (pad : BitString mLen) :
    SaltedCoOtDomain Salt G →
      StateT (CoOtInterceptState Salt G)
        (ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (BitString mLen) :=
  fun x st =>
    let ⟨step, first, second⟩ := st
    match first with
    | some qF =>
      if x = qF then
        pure (pad, ⟨step + 1, some qF, second⟩)
      else do
        let r ← ProbOracleComp.query x
        let second' := if step = j then some x else second
        pure (r, ⟨step + 1, some qF, second'⟩)
    | none =>
      if step = i then
        pure (pad, ⟨step + 1, some x, second⟩)
      else do
        let r ← ProbOracleComp.query x
        pure (r, ⟨step + 1, none, second⟩)

private theorem isQueryBounded_coOtInterceptHandler [DecidableEq Salt] [DecidableEq G]
    (i j : ℕ) (pad : BitString mLen) (x : SaltedCoOtDomain Salt G)
    (st : CoOtInterceptState Salt G) :
    (coOtInterceptHandler i j pad x st).IsQueryBounded 1 := by
  rcases st with ⟨step, first, second⟩
  cases first with
  | none =>
    dsimp only [coOtInterceptHandler]
    by_cases h : step = i
    · simp only [h, ↓reduceIte]
      exact .pure _ 1
    · simp only [h, ↓reduceIte]
      exact ((IsQueryBounded.query x).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  | some qF =>
    dsimp only [coOtInterceptHandler]
    by_cases h : x = qF
    · simp only [h, ↓reduceIte]
      exact .pure _ 1
    · simp only [h, ↓reduceIte]
      exact ((IsQueryBounded.query x).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- Mode body of `coOtSimToSqDH` after stage 1 produces `out1` and key-value trace `kvLog1`. -/
@[expose] public noncomputable def coOtSimExtractMode [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] (m0 m1 : BitString mLen) (B : SaltedCoOtOnline Salt G State mLen)
    (s : Salt) (A : G) (out1 : SaltedCoOtStage1Out G State)
    (kvLog1 : List (SaltedCoOtDomain Salt G × BitString mLen)) (mode : Fin 5) (i j : ℕ) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) G :=
  match mode.val with
  | 0 =>
    let dhs := kvLog1.map fun (q, _) => coOtDomDhElem q
    pure (dhs.getD i 0 - dhs.getD j 0)
  | 1 =>
    match kvLog1[i]? with
    | none => pure 0
    | some (q0Guess, k0Guess) => do
      let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let (_, log2) ← (ProbOracleComp.simulateState coOtTrace
        (B (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0Guess, ct1⟩⟩))).run []
      let dhs2 := log2.map coOtDomDhElem
      return coOtDomDhElem q0Guess - dhs2.getD j 0
  | 2 =>
    match kvLog1[i]? with
    | none => pure 0
    | some (q1Guess, k1Guess) => do
      let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
      let (_, log2) ← (ProbOracleComp.simulateState coOtTrace
        (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1Guess⟩⟩))).run []
      let dhs2 := log2.map coOtDomDhElem
      return dhs2.getD j 0 - coOtDomDhElem q1Guess
  | 3 => do
    let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let (_, st) ← (ProbOracleComp.simulateState (coOtInterceptHandler i j (ct0 + m0))
      (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run ⟨0, none, none⟩
    return coOtOptDhElem st.first - coOtOptDhElem st.second
  | _ => do
    let ct0 ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let ct1 ← ProbOracleComp.sample ($ᵗ BitString mLen)
    let (_, st) ← (ProbOracleComp.simulateState (coOtInterceptHandler i j (ct1 + m1))
      (B (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩))).run ⟨0, none, none⟩
    return coOtOptDhElem st.second - coOtOptDhElem st.first

/-- Black-box `2 * T`-query Square-DH extractor from a two-stage Chou-Orlandi OT distinguisher:
runs stage 1 once with `coOtKeyLog`, then uniformly selects a mode in `Fin 5` and index pair
`(i, j)` in `Fin T x Fin T` to extract `q0.dhElem - q1.dhElem = (a * a) smul g`. -/
@[expose] public noncomputable def coOtSimToSqDH [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] (T : ℕ) (m0 m1 : BitString mLen)
    (B : SaltedCoOtOnline Salt G State mLen) :
    Salt × G → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) G :=
  fun (s, A) =>
    match T with
    | 0 => pure 0
    | t + 1 => do
      let (r1, kvLog1) ← (ProbOracleComp.simulateState coOtKeyLog (B (Sum.inl (s, A)))).run []
      match r1 with
      | Sum.inr _ => return 0
      | Sum.inl out1 =>
        let mode ← ProbOracleComp.sample ($ᵗ Fin 5)
        let i ← ProbOracleComp.sample ($ᵗ Fin (t + 1))
        let j ← ProbOracleComp.sample ($ᵗ Fin (t + 1))
        coOtSimExtractMode m0 m1 B s A out1 kvLog1 mode i.val j.val

private theorem isQueryBounded_coOtSimExtractMode [DecidableEq Salt] [Zero G] [Sub G]
    [DecidableEq G] {m0 m1 : BitString mLen} {B : SaltedCoOtOnline Salt G State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (s : Salt) (A : G) (out1 : SaltedCoOtStage1Out G State)
    (kvLog1 : List (SaltedCoOtDomain Salt G × BitString mLen)) (mode : Fin 5) (i j : ℕ) :
    (coOtSimExtractMode m0 m1 B s A out1 kvLog1 mode i j).IsQueryBounded T := by
  unfold coOtSimExtractMode
  cases mode.val with
  | zero => exact .pure _ T
  | succ m1' =>
    cases m1' with
    | zero =>
      cases kvLog1[i]? with
      | none => exact .pure _ T
      | some entry =>
        rcases entry with ⟨q0Guess, k0Guess⟩
        refine ((IsQueryBounded.sample _).bind (m := T) fun ct1 => ?_).mono (by omega)
        have h2 := (simulateState_isQueryBounded coOtTrace isQueryBounded_coOtTrace
          (hB (Sum.inr ⟨s, A, out1.state, ⟨m0 + k0Guess, ct1⟩⟩)) []).mono (m := T) (by omega)
        exact (h2.bind (m := 0) fun _ => .pure _ 0).mono (by omega)
    | succ m2' =>
      cases m2' with
      | zero =>
        cases kvLog1[i]? with
        | none => exact .pure _ T
        | some entry =>
          rcases entry with ⟨q1Guess, k1Guess⟩
          refine ((IsQueryBounded.sample _).bind (m := T) fun ct0 => ?_).mono (by omega)
          have h2 := (simulateState_isQueryBounded coOtTrace isQueryBounded_coOtTrace
            (hB (Sum.inr ⟨s, A, out1.state, ⟨ct0, m1 + k1Guess⟩⟩)) []).mono (m := T) (by omega)
          exact (h2.bind (m := 0) fun _ => .pure _ 0).mono (by omega)
      | succ m3' =>
        cases m3' with
        | zero =>
          refine ((IsQueryBounded.sample _).bind (m := T) fun ct0 =>
            ((IsQueryBounded.sample _).bind (m := T) fun ct1 => ?_).mono (by omega)).mono (by omega)
          have h2 := (simulateState_isQueryBounded (coOtInterceptHandler i j (ct0 + m0))
            (isQueryBounded_coOtInterceptHandler i j (ct0 + m0))
            (hB (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩)) ⟨0, none, none⟩).mono (m := T) (by omega)
          exact (h2.bind (m := 0) fun _ => .pure _ 0).mono (by omega)
        | succ _ =>
          refine ((IsQueryBounded.sample _).bind (m := T) fun ct0 =>
            ((IsQueryBounded.sample _).bind (m := T) fun ct1 => ?_).mono (by omega)).mono (by omega)
          have h2 := (simulateState_isQueryBounded (coOtInterceptHandler i j (ct1 + m1))
            (isQueryBounded_coOtInterceptHandler i j (ct1 + m1))
            (hB (Sum.inr ⟨s, A, out1.state, ⟨ct0, ct1⟩⟩)) ⟨0, none, none⟩).mono (m := T) (by omega)
          exact (h2.bind (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- `coOtSimToSqDH T m0 m1 B` makes at most `2 * T` random-oracle queries. -/
public theorem isQueryBounded_coOtSimToSqDH [DecidableEq Salt] [Zero G] [Sub G] [DecidableEq G]
    {m0 m1 : BitString mLen} {B : SaltedCoOtOnline Salt G State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (c : Salt × G) :
    (coOtSimToSqDH T m0 m1 B c).IsQueryBounded (2 * T) := by
  rcases c with ⟨s, A⟩
  cases T with
  | zero => exact .pure 0 0
  | succ t =>
    unfold coOtSimToSqDH
    have h1 := (simulateState_isQueryBounded coOtKeyLog isQueryBounded_coOtKeyLog
      (hB (Sum.inl (s, A))) []).mono (m := t + 1) (by omega)
    refine (h1.bind (m := t + 1) fun (r1, kvLog1) => ?_).mono (by omega)
    cases r1 with
    | inr _ => exact .pure 0 (t + 1)
    | inl out1 =>
      exact ((IsQueryBounded.sample ($ᵗ Fin 5)).bind (m := t + 1) fun mode =>
        ((IsQueryBounded.sample ($ᵗ Fin (t + 1))).bind (m := t + 1) fun i =>
          ((IsQueryBounded.sample ($ᵗ Fin (t + 1))).bind (m := t + 1) fun j =>
            isQueryBounded_coOtSimExtractMode hB s A out1 kvLog1 mode i.val j.val
          ).mono (by omega)).mono (by omega)).mono (by omega)

end ExtractorDefs

/-! ### Execution Identities for Trace, Latch, and Adaptive Interception -/

section Identities

variable {Salt G : Type} {mLen : ℕ}

/-- Running `coOtKeyLog` against deterministic oracle `H` maps each entry of `coOtTrace` to
`(x, H x)`. -/
public theorem run_coOtKeyLog_eq_map_trace {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (log : List (SaltedCoOtDomain Salt G)) :
    ((ProbOracleComp.simulateState coOtKeyLog p).run (log.map fun x => (x, H x))).run
        (fun x => pure (H x)) =
      (fun (a, l) => (a, l.map fun x => (x, H x))) <$>
        ((ProbOracleComp.simulateState coOtTrace p).run log).run (fun x => pure (H x)) := by
  induction p using OracleComp.induction generalizing log with
  | pure a =>
    simp only [simulateState_pure, StateT.run_pure, run_pure, map_pure]
  | query_bind qx cont ih =>
    cases qx with
    | inl m =>
      change ((ProbOracleComp.simulateState coOtKeyLog
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run _).run _ =
        (fun (a, l) => (a, l.map fun x => (x, H x))) <$>
          ((ProbOracleComp.simulateState coOtTrace
            (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run log).run _
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        run_bind, run_sample, bind_assoc, pure_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun a => ih a log)
    | inr x =>
      change ((ProbOracleComp.simulateState coOtKeyLog
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont)).run _).run _ =
        (fun (a, l) => (a, l.map fun x => (x, H x))) <$>
          ((ProbOracleComp.simulateState coOtTrace
            (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
              cont)).run log).run _
      rw [simulateState_bind, simulateState_query, StateT.run_bind,
        simulateState_bind, simulateState_query, StateT.run_bind, run_bind, run_bind]
      simp only [coOtKeyLog, coOtTrace, StateT.run, OracleComp.traceHandler_apply,
        map_eq_pure_bind, run_bind, run_query, run_pure, pure_bind, List.singleton_append]
      simpa only [StateT.run, coOtKeyLog, coOtTrace, map_eq_pure_bind, List.map_cons] using
        ih (H x) (x :: log)

/-- Running a single-point `latchHandler` against deterministic oracle `H` projects `coOtTrace`
via `decide (q0 in log)`. -/
public theorem run_latch_eq_map_trace [DecidableEq Salt] [DecidableEq G] {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen) (q0 : SaltedCoOtDomain Salt G)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (log : List (SaltedCoOtDomain Salt G)) :
    ((ProbOracleComp.simulateState
      (OracleComp.latchHandler
        (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen))
        (fun x _ => decide (x = q0)))
      p).run (decide (q0 ∈ log))).run (fun x => pure (H x)) =
      (fun (a, l) => (a, decide (q0 ∈ l))) <$>
        ((ProbOracleComp.simulateState coOtTrace p).run log).run (fun x => pure (H x)) := by
  induction p using OracleComp.induction generalizing log with
  | pure a =>
    simp only [simulateState_pure, StateT.run_pure, run_pure, map_pure]
  | query_bind qx cont ih =>
    cases qx with
    | inl m =>
      change ((ProbOracleComp.simulateState _
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run _).run _ =
        (fun (a, l) => (a, decide (q0 ∈ l))) <$>
          ((ProbOracleComp.simulateState coOtTrace
            (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run log).run _
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        run_bind, run_sample, bind_assoc, pure_bind]
      exact congrArg (ProbComp.unifFin m >>= ·) (funext fun a => ih a log)
    | inr x =>
      change ((ProbOracleComp.simulateState _
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont)).run _).run _ =
        (fun (a, l) => (a, decide (q0 ∈ l))) <$>
          ((ProbOracleComp.simulateState coOtTrace
            (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
              cont)).run log).run _
      rw [simulateState_bind, simulateState_query, StateT.run_bind,
        simulateState_bind, simulateState_query, StateT.run_bind, run_bind, run_bind]
      simp only [OracleComp.latchHandler_apply, coOtTrace, StateT.run,
        OracleComp.traceHandler_apply, map_eq_pure_bind, run_bind, run_query, run_pure, pure_bind,
        List.singleton_append]
      have hmem : (decide (q0 ∈ log) || decide (x = q0)) = decide (q0 ∈ x :: log) := by
        by_cases h1 : q0 ∈ log
        · simp [h1]
        · by_cases h2 : x = q0
          · simp [h1, h2]
          · have h2' : q0 ≠ x := Ne.symm h2
            simp [h1, h2, h2']
      rw [hmem]
      simpa only [StateT.run, coOtTrace, map_eq_pure_bind] using ih (H x) (x :: log)

/-- Once `coOtInterceptHandler` has recorded `(some qF, some qS)` and `step > j`, both recorded
queries are preserved on every execution path. -/
public theorem intercept_preserve_both [DecidableEq Salt] [DecidableEq G] {α : Type}
    (H : SaltedCoOtDomain Salt G → BitString mLen) (i j : ℕ) (pad : BitString mLen)
    (qF qS : SaltedCoOtDomain Salt G)
    (p : ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) α)
    (step : ℕ) (hgt : j < step) :
    ProbComp.eval (((ProbOracleComp.simulateState (coOtInterceptHandler i j pad) p).run
      ⟨step, some qF, some qS⟩ >>= fun (_, st') =>
        pure (decide (st'.first = some qF ∧ st'.second = some qS))).run fun x => pure (H x)) =
      PMF.pure true := by
  induction p using OracleComp.induction generalizing step with
  | pure a =>
    simp only [simulateState_pure, StateT.run_pure, pure_bind, and_self, decide_true, run_pure,
      ProbComp.eval_pure]
  | query_bind qx cont ih =>
    cases qx with
    | inl m =>
      change ProbComp.eval (((ProbOracleComp.simulateState _
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run _ >>= _).run _) = _
      rw [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        bind_assoc, bind_assoc, run_bind, run_sample, ProbComp.eval_bind]
      refine (congrArg (PMF.bind _) (funext fun a => ?_)).trans (PMF.bind_const _ _)
      rw [pure_bind]
      exact ih a step hgt
    | inr x =>
      change ProbComp.eval (((ProbOracleComp.simulateState _
          (ProbOracleComp.query (spec := fun _ : SaltedCoOtDomain Salt G => BitString mLen) x >>=
            cont)).run _ >>= _).run _) = _
      rw [simulateState_bind, simulateState_query, StateT.run_bind, bind_assoc]
      dsimp only [StateT.run, coOtInterceptHandler]
      by_cases hx : x = qF
      · simp only [hx, ↓reduceIte, pure_bind]
        exact ih pad (step + 1) (by omega)
      · have hne : step ≠ j := by omega
        simp only [hx, hne, ↓reduceIte, bind_assoc, pure_bind, run_bind, run_query,
          ProbComp.eval_bind]
        simpa only [StateT.run, run_bind, ProbComp.eval_bind] using ih (H x) (step + 1) (by omega)

end Identities

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
