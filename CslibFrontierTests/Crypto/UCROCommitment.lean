/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.CorruptCommitter
import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment

/-!
# Tests for UC Bit Commitment in the Local Random-Oracle Hybrid Model

This test suite exercises `fro`, `froDyadic`, `froUniform`, `roCommitProtocol`, `roCommitSim`,
and the concrete and asymptotic UC realization theorems. It has two parts. The first part uses
only the random-oracle functionality, `ROCommitment.Basic` and `ROCommitment.CorruptCommitter`.
The second part also uses the honest-committer case and the assembled realization theorems.

First part:

* **`F_ro` non-vacuity, edge cases, and consistency**: `dyadicSample id 0` is `PMF.pure 0`,
  `froDyadic` and `froUniform` satisfy `PolyBounded 1`, and `onInput` followed by `onBackdoor`
  returns identical values with probability `1`.
* **Honest end-to-end completeness (`C = ∅`)**: an 8-query environment `honestCommitOpenEnv b`
  runs `.commit b → readCommit → deliverCommit → query 1 → openCom → readOpen → deliverOpen →
  query 1` against `roCommitProtocol id (2 * ·)` and accepts with probability `1` for every
  `b : Bool` and `κ : ℕ` (including `κ = 0`).
* **Protocol edge cases**: early `openCom` and second `.commit` are ignored; forged
  `deliverCommit` is rejected under `C = ∅`; under `C = {0}`, an invalid `deliverOpen` preserves
  `some .receipt` on receiver `1` (regression against `PlainCommitmentScheme`'s `.finished none`),
  and a subsequent valid `deliverOpen` still opens cleanly.
* **Corrupted committer, concrete bounds**: `C = {0, 1}` (advantage `0`) and `C = {0}`
  (`6 / 2 ^ (2 * κ)`).

Second part:

* **Honest committer, concrete bounds**: `C = ∅` (`7 / 2 ^ κ`) and `C = {1}` (`2 / 2 ^ κ`,
  probing corrupted receiver `1`'s `F_ro` port).
* **Main realizations and textbook parameters**: `realizes_roCommit` for `(id, id)` and
  `(id, (2 * ·))`, plus concrete `realizesWithin_roCommit` and `roCommitError_mono`.
* **UC composition**: concrete outer `flipCommitHybrid` (`PolyBounded 1`) plugged into
  `Realizes.compose`, `EmulatesDummyWithin.compose`, and `RealizesWithin.compose_trans`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCROCommitment

open Polynomial
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Random oracle functionality: non-vacuity and consistency -/

private theorem dyadicSample_id_zero : (dyadicSample id 0).eval = PMF.pure 0 := by
  ext y
  rw [eval_dyadicSample_apply, PMF.pure_apply]
  cases y with
  | zero => simp
  | succ k => simp

private theorem froDyadic_std_polyBounded :
    (froDyadic 2 ROCommitQuery (2 * ·)).toProtocol.PolyBounded 1 :=
  froDyadic_polyBounded 2 ROCommitQuery (2 * ·)

private theorem froUniform_fin_polyBounded :
    (froUniform 2 ℕ (Fin 256)).toProtocol.PolyBounded 1 :=
  froUniform_polyBounded 2 ℕ (Fin 256)

private theorem froDyadic_input_backdoor_consistent (κ : ℕ) (q : ROCommitQuery) :
    (do
      let s₀ ← (froDyadic 2 ROCommitQuery (2 * ·)).init κ ∅
      let (v₁, s₁) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onInput 0 q).run s₀
      let (v₂, _) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onBackdoor q).run s₁
      return decide (v₁ = some v₂)).eval = PMF.pure true := by
  have hrep := congrArg ProbComp.eval (evalRandomOracle_repeat
    (sample := fun κ _ => dyadicSample (2 * ·) κ) (q := q) { secParam := κ, cache := [] })
  have hprog : (do
      let s₀ ← (froDyadic 2 ROCommitQuery (2 * ·)).init κ ∅
      let (v₁, s₁) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onInput 0 q).run s₀
      let (v₂, _) ← ((froDyadic 2 ROCommitQuery (2 * ·)).onBackdoor q).run s₁
      return decide (v₁ = some v₂)).eval =
    (do
      let (v₁, s₁) ← (evalRandomOracle (fun κ _ => dyadicSample (2 * ·) κ) q).run
        { secParam := κ, cache := [] }
      let (v₂, s₂) ← (evalRandomOracle (fun κ _ => dyadicSample (2 * ·) κ) q).run s₁
      return ((v₁, v₂), s₂)).eval.map fun (p : (ℕ × ℕ) × RandomOracleState ROCommitQuery ℕ) =>
        decide (some p.1.1 = some p.1.2) := by
    simp only [froDyadic, fro, StateT.run_bind, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  rw [hprog, hrep]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_const, decide_true]

/-! ### Honest end-to-end completeness (`C = ∅`) -/

private abbrev ROEnv : Type :=
  Environment 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (RoutedNetR CommitmentOutput ROCommitFullNetR)

private abbrev ROProg : Type → Type := ProbOracleComp ROExecSpec

private def qParty (i : Fin 2) (x : CommitmentInput) : ROProg (Option CommitmentOutput) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inl (i, x))

private def qPlain (q : ROCommitNetQ) :
    ROProg (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inl q)))

private def qROParty (i : Fin 2) (q : ROCommitQuery) :
    ROProg (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inr (.inl (i, q)))))

private def qROBack (q : ROCommitQuery) :
    ROProg (RoutedNetR CommitmentOutput ROCommitFullNetR) :=
  ProbOracleComp.query (spec := ROExecSpec) (.inr (.inr (.inr (.inr q))))

private theorem isQueryBounded_q (q : (Fin 2 × CommitmentInput) ⊕
    RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := ROExecSpec) q) 1 :=
  OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)

/-- The honest schedule after the commit input: read and deliver the digest, poll the receiver,
open, read and deliver the opening, and poll again. Accepts when the first poll shows the
receipt and the second shows the bit `b`. -/
private def deliverAndOpen (b : Bool) : ROProg Bool := do
  match ← qPlain .readCommit with
  | .inr (.inl (.commitMsg (some h))) =>
      let _ ← qPlain (.deliverCommit h)
      let r₁ ← qParty 1 .query
      let _ ← qParty 0 .openCom
      match ← qPlain .readOpen with
      | .inr (.inl (.openMsg (some o))) =>
          let _ ← qPlain (.deliverOpen o)
          let r₂ ← qParty 1 .query
          return decide (r₁ = some .receipt ∧ r₂ = some (.opened b))
      | _ => return false
  | _ => return false

private def honestCommitOpenEnv (b : Bool) : ROEnv := fun _ _ => do
  let _ ← qParty 0 (.commit b)
  deliverAndOpen b

private abbrev RealState : Type :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

/-- Output law of a program run against a step function from a given state. -/
private noncomputable def runOut {ι σ α : Type} {spec : ι → Type}
    (step : (q : ι) → σ → PMF (spec q × σ)) (prog : ProbOracleComp spec α) (st : σ) : PMF α :=
  (ProbOracleComp.runWith step prog st).map Prod.fst

private theorem runOut_pure {ι σ α : Type} {spec : ι → Type}
    (step : (q : ι) → σ → PMF (spec q × σ)) (a : α) (st : σ) :
    runOut step (pure a : ProbOracleComp spec α) st = PMF.pure a := by
  simp [runOut, ProbOracleComp.runWith_pure]

/-- A query followed by a continuation: the law of the step, then the run of the continuation
from the state that the step reached. Every port of the real and of the ideal execution uses
this one calculation. -/
private theorem runOut_query {ι σ α : Type} {spec : ι → Type}
    {step : (q : ι) → σ → PMF (spec q × σ)} {q : ι} {k : spec q → ProbOracleComp spec α}
    {st : σ} {d : PMF (spec q × σ)} (hd : step q st = d) :
    runOut step (ProbOracleComp.query (spec := spec) q >>= k) st =
      d.bind fun p => runOut step (k p.1) p.2 := by
  subst hd
  unfold runOut
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]

/-- One activation of the real execution with the dummy adversary. -/
private noncomputable def realStep (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : RealState) : PMF (ROExecSpec q × RealState) :=
  Machine.closeEval (((corruptRouter C (roCommitProtocol id (2 * ·) κ C)).handle q).run s)

private noncomputable def realRun (C : Finset (Fin 2)) (κ : ℕ) {α : Type}
    (prog : ROProg α) (st : RealState) : PMF α :=
  runOut (realStep C κ) prog st

private theorem eval_exec_real_eq (C : Finset (Fin 2)) (Z : ROEnv) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) C Z κ z).eval =
      realRun C κ (Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] }) := by
  rw [exec_dummyAdversary]
  exact eval_machine_run_of_pure_init (M := corruptRouter C (roCommitProtocol id (2 * ·) κ C))
    _ (closeEval_real_init id (2 * ·) κ C) (Z κ z)

private theorem bind_memoize_none {α β γ : Type} [BEq α] (d : PMF β) (q : α)
    (cache : List (α × β)) (h : cache.lookup q = none) (f : β × List (α × β) → PMF γ) :
    (memoize (fun _ => d) q cache).bind f = d.bind fun v => f (v, (q, v) :: cache) := by
  rw [memoize_of_none _ _ _ h]
  change (d.bind fun v => PMF.pure (v, (q, v) :: cache)).bind f = _
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem bind_memoize_some {α β γ : Type} [BEq α] (d : PMF β) (q : α)
    (cache : List (α × β)) (v : β) (h : cache.lookup q = some v) (f : β × List (α × β) → PMF γ) :
    (memoize (fun _ => d) q cache).bind f = f (v, cache) := by
  rw [memoize_of_some _ _ _ _ h]
  exact PMF.pure_bind _ _

private theorem realRun_pure (C : Finset (Fin 2)) (κ : ℕ) {α : Type} (a : α) (st : RealState) :
    realRun C κ (pure a) st = PMF.pure a :=
  runOut_pure _ a st

private theorem realRun_party {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    {i : Fin 2} {x : CommitmentInput} {k : Option CommitmentOutput → ROProg α}
    {st : CommitterState ℕ ROCommitQuery × ROReceiverState}
    {ro : RandomOracleState ROCommitQuery ℕ}
    {d : PMF (Option CommitmentOutput × RealState)}
    (hd : Machine.closeEval (((corruptRouter C (roCommitProtocol id (2 * ·) κ C)).handle
        (.inl (i, x))).run (st, ro)) = d) :
    realRun C κ (do let r ← qParty i x; k r) (st, ro) =
      d.bind fun p => realRun C κ (k p.1) p.2 :=
  runOut_query (step := realStep C κ) (q := .inl (i, x)) hd

private theorem realRun_plain {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    {q : ROCommitNetQ} {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α}
    {st : CommitterState ℕ ROCommitQuery × ROReceiverState}
    {ro : RandomOracleState ROCommitQuery ℕ}
    {d : PMF (RoutedNetR CommitmentOutput ROCommitFullNetR × RealState)}
    (hd : Machine.closeEval (((corruptRouter C (roCommitProtocol id (2 * ·) κ C)).handle
        (.inr (.inr (.inl q)))).run (st, ro)) = d) :
    realRun C κ (do let r ← qPlain q; k r) (st, ro) =
      d.bind fun p => realRun C κ (k p.1) p.2 :=
  runOut_query (step := realStep C κ) (q := .inr (.inr (.inl q))) hd

private theorem realRun_commit {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (b : Bool) (rState : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ)
    {k : Option CommitmentOutput → ROProg α} :
    realRun C κ (do let r ← qParty 0 (.commit b); k r) ((.idle, rState), ro) =
      (dyadicSample id κ).eval.bind fun r =>
        (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) (b, r) ro.cache).bind fun (h, cache') =>
          realRun C κ (k none) ((.committed h (b, r), rState), { ro with cache := cache' }) := by
  rw [realRun_party (closeEval_real_inl_commit id (2 * ·) κ C h0 b rState ro hsec)]
  erw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  erw [PMF.bind_map]
  rfl

private theorem realRun_deliverOpen {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h1 : (1 : Fin 2) ∉ C) (comm : CommitterState ℕ ROCommitQuery) (h : ℕ) (o : ROCommitQuery)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ)
    (hcond : (0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    realRun C κ (do let r ← qPlain (.deliverOpen o); k r) ((comm, .committed h), ro) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) o ro.cache).bind fun (v, cache') =>
        realRun C κ (k (.inr (.inl .ack)))
          ((comm, if v = h then .opened o.1 else .committed h), { ro with cache := cache' }) := by
  rw [realRun_plain (closeEval_real_deliverOpen_query id (2 * ·) κ C h1 comm h o ro hsec hcond)]
  erw [PMF.bind_map]
  rfl

private theorem realRun_roBack_memo {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (q : ROCommitQuery) (st : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    realRun C κ (do let r ← qROBack q; k r) (st, ro) =
      (memoize (fun _ => (dyadicSample (2 * ·) ro.secParam).eval) q ro.cache).bind
        fun (v, cache') =>
          realRun C κ (k (.inr (.inr (.inr v)))) (st, { ro with cache := cache' }) := by
  refine (runOut_query (step := realStep C κ) (q := .inr (.inr (.inr (.inr q))))
    (closeEval_real_roBackdoor id (2 * ·) κ C q st ro)).trans ?_
  erw [PMF.bind_map]
  rfl

/-- From the state reached by an honest commitment to `b` with salt `r` and digest `h`, the rest
of the honest schedule accepts with probability one. -/
private theorem realRun_deliverAndOpen (b : Bool) (κ r h : ℕ) :
    realRun ∅ κ (deliverAndOpen b)
        ((.committed h (b, r), .waiting), { secParam := κ, cache := [((b, r), h)] }) =
      PMF.pure true := by
  unfold deliverAndOpen
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ .readCommit _ _ _
    (.commitMsg (some h)) (by simp [roCommitHybrid, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ (.deliverCommit h) _
    (.committed h (b, r), .committed h) _ .ack
    (by simp [roCommitHybrid, h0, h1, StateT.run])), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h1 .query _ _ _ (some .receipt)
    (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h0 .openCom _
    (.opened h (b, r), .committed h) _ none
    (by simp [roCommitHybrid, h0, StateT.run])), PMF.pure_bind]
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ .readOpen _ _ _
    (.openMsg (some (b, r))) (by simp [roCommitHybrid, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_deliverOpen h1 (.opened h (b, r)) h (b, r)
    { secParam := κ, cache := [((b, r), h)] } rfl (Or.inr ⟨h, rfl⟩)]
  have hhit : ([((b, r), h)] : List (ROCommitQuery × ℕ)).lookup (b, r) = some h := by simp
  rw [bind_memoize_some _ _ _ _ hhit]
  dsimp only
  simp only [↓reduceIte]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h1 .query _ _ _ (some (.opened b))
    (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
  simp

private theorem deliverAndOpen_isQueryBounded (b : Bool) :
    OracleComp.IsQueryBounded (deliverAndOpen b) 7 := by
  refine ((isQueryBounded_q _).bind (m := 6) fun r => ?_).mono (by omega)
  rcases r with _ | (⟨(_ | h) | _ | _⟩ | _) <;> try exact OracleComp.IsCostBounded.pure _ 6
  refine ((isQueryBounded_q _).bind (m := 5) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 4) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 3) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 2) fun r' => ?_).mono (by omega)
  rcases r' with _ | (⟨_ | (_ | o) | _⟩ | _) <;> try exact OracleComp.IsCostBounded.pure _ 2
  refine ((isQueryBounded_q _).bind (m := 1) fun _ => ?_).mono (by omega)
  exact ((isQueryBounded_q _).bind (m := 0) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem honestCommitOpenEnv_polyBounded (b : Bool) :
    (honestCommitOpenEnv b).PolyBounded 8 := by
  intro κ z
  rw [Polynomial.eval_ofNat]
  exact ((isQueryBounded_q _).bind (m := 7) fun _ => deliverAndOpen_isQueryBounded b).mono
    (by omega)

private theorem eval_exec_honestCommitOpenEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
      (honestCommitOpenEnv b) κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold honestCommitOpenEnv
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_commit h0 b .waiting { secParam := κ, cache := [] } rfl]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  rw [bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  exact realRun_deliverAndOpen b κ r h

example : (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
    (honestCommitOpenEnv false) 0 []).eval = PMF.pure true := by
  simpa using eval_exec_honestCommitOpenEnv false 0 []

example : (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
    (honestCommitOpenEnv true) 4 [true]).eval = PMF.pure true := by
  simpa using eval_exec_honestCommitOpenEnv true 4 [true]

/-! ### Protocol edge cases -/

/-- Early `openCom` before committing and a second `.commit false` after `.commit true` are both
ignored by honest committer `0`: the honest schedule then opens to `true`. -/
private def earlyOpenAndRecommitEnv : ROEnv := fun _ _ => do
  let _ ← qParty 0 .openCom
  let _ ← qParty 0 (.commit true)
  let _ ← qParty 0 (.commit false)
  deliverAndOpen true

private theorem eval_exec_earlyOpenAndRecommitEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
      earlyOpenAndRecommitEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold earlyOpenAndRecommitEnv
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h0 .openCom _ _ _ none
    (by simp [roCommitHybrid, h0, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_commit h0 true .waiting { secParam := κ, cache := [] } rfl]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  rw [bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h0 (.commit false) _ _ _ none
    (by simp [roCommitHybrid, h0, StateT.run]; rfl)), PMF.pure_bind]
  exact realRun_deliverAndOpen true κ r h

/-- Under `C = ∅`, a forged `deliverCommit` before committer `0` commits is rejected by honest
receiver `1`. -/
private def forgedDeliverCommitEnv : ROEnv := fun _ _ => do
  let _ ← qPlain (.deliverCommit 42)
  let r ← qParty 1 .query
  return decide (r = none)

private theorem eval_exec_forgedDeliverCommitEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) ∅
      forgedDeliverCommitEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold forgedDeliverCommitEnv
  have h0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ ∅ (.deliverCommit 42) _ _ _ .ack
    (by simp [roCommitHybrid, h0, h1, StateT.run]; rfl)), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ ∅ h1 .query _ _ _ none
    (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
  simp

/-- Under `C = {0}`, an invalid `deliverOpen` (whose hash cannot match `2 ^ (2 * κ)`) preserves
`some .receipt` on receiver `1` rather than transitioning to `none`. -/
private def invalidOpenPreservesReceiptEnv : ROEnv := fun κ _ => do
  let _ ← qPlain (.deliverCommit (2 ^ (2 * κ)))
  let r₁ ← qParty 1 .query
  let _ ← qPlain (.deliverOpen (true, 0))
  let r₂ ← qParty 1 .query
  return decide (r₁ = some .receipt ∧ r₂ = some .receipt)

private theorem eval_exec_invalidOpenPreservesReceiptEnv (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) {0}
      invalidOpenPreservesReceiptEnv κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold invalidOpenPreservesReceiptEnv
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ {0} (.deliverCommit (2 ^ (2 * κ))) _
    (.idle, .committed (2 ^ (2 * κ))) _ .ack
    (by simp [roCommitHybrid, h0, h1, StateT.run])), PMF.pure_bind]
  rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _
    (.idle, .committed (2 ^ (2 * κ))) _ (some .receipt)
    (by simp [roCommitHybrid, h1, StateT.run])), PMF.pure_bind]
  rw [realRun_deliverOpen h1 .idle (2 ^ (2 * κ)) (true, 0)
    { secParam := κ, cache := [] } rfl (Or.inl h0)]
  rw [bind_memoize_none _ _ _ rfl]
  have hsupp : ∀ v ∈ (dyadicSample (2 * ·) κ).eval.support, v ≠ 2 ^ (2 * κ) := by
    intro v hv heq
    rw [PMF.mem_support_iff, eval_dyadicSample_apply, heq] at hv
    simp at hv
  have hcongr : (dyadicSample (2 * ·) κ).eval.bind (fun v =>
      realRun {0} κ (do
        let r₂ ← qParty 1 .query
        return decide (some CommitmentOutput.receipt = some .receipt ∧ r₂ = some .receipt))
        ((CommitterState.idle, if v = 2 ^ (2 * κ) then ROReceiverState.opened true
            else ROReceiverState.committed (2 ^ (2 * κ))),
          { secParam := κ, cache := [((true, 0), v)] })) =
      (dyadicSample (2 * ·) κ).eval.bind (fun _ => PMF.pure true) := by
    ext a
    simp only [PMF.bind_apply]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ (dyadicSample (2 * ·) κ).eval.support
    · have hne := hsupp v hv
      simp only [hne, ↓reduceIte]
      rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _ _ _ (some .receipt)
        (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
      simp
    · simp only [PMF.mem_support_iff, not_not] at hv
      rw [hv, zero_mul, zero_mul]
  simpa only [PMF.pure_bind, PMF.bind_const] using hcongr

/-- Under `C = {0}`, delivering an invalid opening (`(!b, 0)` with distinct digest `h' ≠ h`) keeps
receiver `1` in `some .receipt`, and a subsequent valid opening `(b, 0)` still opens to
`some (.opened b)`. -/
private def invalidThenValidOpenEnv (b : Bool) : ROEnv := fun _ _ => do
  match ← qROBack (b, 0) with
  | .inr (.inr (.inr h)) =>
      match ← qROBack (!b, 0) with
      | .inr (.inr (.inr h')) =>
          if h' = h then return true
          else
            let _ ← qPlain (.deliverCommit h)
            let _ ← qPlain (.deliverOpen (!b, 0))
            let r₁ ← qParty 1 .query
            let _ ← qPlain (.deliverOpen (b, 0))
            let r₂ ← qParty 1 .query
            return decide (r₁ = some .receipt ∧ r₂ = some (.opened b))
      | _ => return false
  | _ => return false

private theorem eval_exec_invalidThenValidOpenEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (roCommitProtocol id (2 * ·)) (dummyAdversary 2 _ _) {0}
      (invalidThenValidOpenEnv b) κ z).eval = PMF.pure true := by
  rw [eval_exec_real_eq]
  unfold invalidThenValidOpenEnv
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [realRun_roBack_memo (b, 0) (.idle, .waiting) { secParam := κ, cache := [] }]
  rw [bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [realRun_roBack_memo (!b, 0) (.idle, .waiting) { secParam := κ, cache := [((b, 0), h)] }]
  have hmiss : ([((b, 0), h)] : List (ROCommitQuery × ℕ)).lookup (!b, 0) = none := by
    cases b <;> simp
  rw [bind_memoize_none _ _ _ hmiss]
  refine (congrArg (PMF.bind _) (funext fun h' => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  by_cases heq : h' = h
  · simp only [heq, ↓reduceIte, realRun_pure]
  · simp only [heq, ↓reduceIte]
    rw [realRun_plain (closeEval_real_plainNet_pure id (2 * ·) κ {0} (.deliverCommit h) _
      (.idle, .committed h) _ .ack
      (by simp [roCommitHybrid, h0, h1, StateT.run])), PMF.pure_bind]
    rw [realRun_deliverOpen h1 .idle h (!b, 0)
      { secParam := κ, cache := [((!b, 0), h'), ((b, 0), h)] } rfl (Or.inl h0)]
    have hhit1 : ([((!b, 0), h'), ((b, 0), h)] : List (ROCommitQuery × ℕ)).lookup (!b, 0) =
        some h' := by simp
    rw [bind_memoize_some _ _ _ _ hhit1]
    dsimp only
    simp only [heq, ↓reduceIte]
    rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _ _ _ (some .receipt)
      (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind]
    rw [realRun_deliverOpen h1 .idle h (b, 0)
      { secParam := κ, cache := [((!b, 0), h'), ((b, 0), h)] } rfl (Or.inl h0)]
    have hhit2 : ([((!b, 0), h'), ((b, 0), h)] : List (ROCommitQuery × ℕ)).lookup (b, 0) =
        some h := by cases b <;> rfl
    rw [bind_memoize_some _ _ _ _ hhit2]
    dsimp only
    simp only [↓reduceIte]
    rw [realRun_party (closeEval_real_inl_pure id (2 * ·) κ {0} h1 .query _ _ _ (some (.opened b))
      (by simp [roCommitHybrid, h1, StateT.run]; rfl)), PMF.pure_bind, realRun_pure]
    simp

/-! ### Corrupted committer: concrete bounds for `C = {0, 1}` and `C = {0}` -/

/-- For `C = {0, 1}`, real and ideal executions have identical output distributions
(`advantage = 0`). -/
private theorem advantage_corruptBoth_zero (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim id (2 * ·)) {0, 1}
      (honestCommitOpenEnv true) κ z = 0 := by
  rw [advantage, Game.advantage, eval_exec_roCommit_corruptBoth, nndist_self]

/-- Concrete `C = {0}` environment making `4` queries: queries the `F_ro` backdoor at `(b, 0)`,
delivers the digest and the opening `(b, 0)` to honest receiver `1`, and reads receiver `1`'s
output. -/
private def corruptCommitterProbeEnv (b : Bool) : ROEnv := fun _ _ => do
  match ← qROBack (b, 0) with
  | .inr (.inr (.inr h)) =>
      let _ ← qPlain (.deliverCommit h)
      let _ ← qPlain (.deliverOpen (b, 0))
      let r ← qParty 1 .query
      return decide (r = some (.opened b))
  | _ => return false

private theorem corruptCommitterProbeEnv_polyBounded (b : Bool) :
    (corruptCommitterProbeEnv b).PolyBounded 4 := by
  intro κ z
  rw [Polynomial.eval_ofNat]
  refine ((isQueryBounded_q _).bind (m := 3) fun r => ?_).mono (by omega)
  rcases r with _ | (_ | (_ | h)) <;> try exact OracleComp.IsCostBounded.pure _ 3
  refine ((isQueryBounded_q _).bind (m := 2) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 1) fun _ => ?_).mono (by omega)
  exact ((isQueryBounded_q _).bind (m := 0) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem advantage_corruptCommitterProbeEnv_le (b : Bool) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim id (2 * ·)) {0}
      (corruptCommitterProbeEnv b) κ z ≤ (6 : ℝ≥0) / (2 : ℝ≥0) ^ (2 * κ) := by
  have h := advantage_roCommit_corruptCommitter id (2 * ·)
    (corruptCommitterProbeEnv_polyBounded b) κ z
  have h4 : (4 : ℕ).choose 2 = 6 := by decide
  simpa [Polynomial.eval_ofNat, h4] using h

/-! ### PR 2: Honest-committer and full realization tests -/

/-! ### Honest committer: concrete bounds for `C = ∅` and `C = {1}` -/

/-- Concrete `C = ∅` bound instantiated on `honestCommitOpenEnv b` (budget `8`,
bound `7 / 2 ^ κ`). -/
private theorem advantage_honestCommitOpenEnv_le (b : Bool) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim id (2 * ·)) ∅
      (honestCommitOpenEnv b) κ z ≤ (7 : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have h := advantage_roCommit_honestCommitter id (2 * ·) (C := ∅) (by simp)
    (honestCommitOpenEnv_polyBounded b) κ z
  simpa [Polynomial.eval_ofNat] using h

/-- Concrete `C = {1}` environment: honest `0` commits, adversary reads the commitment, and
corrupted receiver `1` probes `F_ro` through its party port `.inr (.inr (.inl (1, _)))`. -/
private def corruptReceiverProbeEnv : ROEnv := fun _ _ => do
  let _ ← qParty 0 (.commit true)
  match ← qPlain .readCommit with
  | .inr (.inl (.commitMsg (some h))) =>
      match ← qROParty 1 (false, 0) with
      | .inr (.inr (.inl (some v))) => return decide (v = h)
      | _ => return false
  | _ => return false

private theorem corruptReceiverProbeEnv_polyBounded : corruptReceiverProbeEnv.PolyBounded 3 := by
  intro κ z
  rw [Polynomial.eval_ofNat]
  refine ((isQueryBounded_q _).bind (m := 2) fun _ => ?_).mono (by omega)
  refine ((isQueryBounded_q _).bind (m := 1) fun r => ?_).mono (by omega)
  rcases r with _ | (⟨(_ | h) | _ | _⟩ | _) <;> try exact OracleComp.IsCostBounded.pure _ 1
  refine ((isQueryBounded_q _).bind (m := 0) fun r' => ?_).mono (by omega)
  rcases r' with _ | (_ | ((_ | v) | _)) <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem advantage_corruptReceiverProbeEnv_le (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim id (2 * ·)) {1}
      corruptReceiverProbeEnv κ z ≤ (2 : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  have h := advantage_roCommit_honestCommitter id (2 * ·) (C := {1}) (by decide)
    corruptReceiverProbeEnv_polyBounded κ z
  simpa [Polynomial.eval_ofNat] using h

/-! ### Main realizations, textbook parameters, and error monotonicity -/

private theorem realizes_roCommit_id : Realizes (roCommitProtocol id id) fcom :=
  realizes_roCommit (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)

private theorem realizes_roCommit_std : Realizes (roCommitProtocol id (2 * ·)) fcom :=
  realizes_roCommit (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun κ => by omega)

private theorem roCommitError_mono_concrete (κ : ℕ) :
    roCommitError id (2 * ·) 1 8 κ ≤ roCommitError id (2 * ·) 2 8 κ :=
  roCommitError_mono id (2 * ·) 1 2 8 κ fun κ' => by simp

private theorem realizesWithin_roCommit_std_inst :
    ∃ S : ExecAdversary 2 CommitmentInput CommitmentOutput _ _
        (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
        (RoutedNetR CommitmentOutput ROCommitFullNetR),
      ∃ pS : Polynomial ℕ, S.PolyBounded pS ∧
        ∀ (C : Finset (Fin 2)) (Z : ROEnv), Z.PolyBounded 8 → ∀ κ z,
          advantage (roCommitProtocol id (2 * ·)) fcom.toProtocol
            (dummyAdversary 2 _ _) S C Z κ z ≤ roCommitError id (2 * ·) 1 8 κ := by
  obtain ⟨S, pS, hS, _, hadv⟩ := realizesWithin_roCommit id (2 * ·) _ _
    (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  exact ⟨S, pS, hS, fun C Z hZ κ z => hadv C Z 8 hZ κ z⟩

/-! ### UC composition witness (`flipCommitHybrid`) -/

/-- Two-party outer hybrid protocol that flips the committed bit on committer `0`'s `.commit`
input and flips receiver `1`'s `.opened` output. -/
private def flipCommitHybrid :
    HybridProtocol 2 CommitmentInput CommitmentOutput Unit Unit CommitmentInput CommitmentOutput :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle q _ :=
      match q with
      | .inl (0, .commit b) => do
          let r ← ProbOracleComp.query (spec := partySpec 2 CommitmentInput CommitmentOutput)
            (0, .commit (!b))
          return (r, ())
      | .inl (0, x) => do
          let r ← ProbOracleComp.query (spec := partySpec 2 CommitmentInput CommitmentOutput) (0, x)
          return (r, ())
      | .inl (1, x) => do
          let r ← ProbOracleComp.query (spec := partySpec 2 CommitmentInput CommitmentOutput) (1, x)
          let r' := match r with
            | some (.opened b) => some (.opened (!b))
            | other => other
          return (r', ())
      | .inr () => pure ((), ()) }

private theorem flipCommitHybrid_polyBounded : flipCommitHybrid.PolyBounded 1 := by
  intro κ C
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => ?_⟩
  have hq : ∀ p : Fin 2 × CommitmentInput,
      OracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := partySpec 2 CommitmentInput CommitmentOutput) p) 1 :=
    fun p => OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr p)
  rcases q with ⟨i, x⟩ | ⟨⟩
  · fin_cases i
    · cases x <;>
        exact ((hq _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact ((hq _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ 1

private theorem emulates_flipCommit_compose :
    Emulates (compose flipCommitHybrid (roCommitProtocol id (2 * ·)))
      (compose flipCommitHybrid fcom.toProtocol) :=
  realizes_roCommit_std.compose flipCommitHybrid_polyBounded

private theorem emulatesDummyWithin_flipCommit_compose :
    EmulatesDummyWithin (compose flipCommitHybrid (roCommitProtocol id (2 * ·)))
      (compose flipCommitHybrid fcom.toProtocol) (3 + 1)
      (fun pZ => roCommitDummyError id (2 * ·) (absorbPoly pZ 1)) :=
  (emulatesDummyWithin_roCommit id (2 * ·)).compose flipCommitHybrid_polyBounded

private theorem realizesWithin_flipCommit_compose_trans {GQ GR : Type}
    {G : IdealFunctionality 2 CommitmentInput CommitmentOutput GQ GR}
    {g' : Polynomial ℕ} {ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρG : RealizesWithin (compose flipCommitHybrid fcom.toProtocol) G g' ε')
    (hmono : ∀ p p' pZ κ, (∀ κ', p.eval κ' ≤ p'.eval κ') → ε' p pZ κ ≤ ε' p' pZ κ) :
    RealizesWithin (compose flipCommitHybrid (roCommitProtocol id (2 * ·))) G
      (g'.comp (Polynomial.X + compSimPoly ((compSimPoly 3).comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ =>
        roCommitError id (2 * ·) 1 (absorbPoly (absorbPoly pZ pA) 1) κ +
          ε' ((compSimPoly ((compSimPoly 3).comp (Polynomial.X + 1) + 1)).comp
            (Polynomial.X + pA)) pZ κ) :=
  (realizesWithin_roCommit id (2 * ·)).compose_trans flipCommitHybrid_polyBounded hρG hmono

end CslibFrontierTests.Crypto.UCROCommitment
