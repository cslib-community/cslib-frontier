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
* **Ideal execution, corrupted committer (`C = {0}`)**: against `fcom` and `roCommitSim`, a
  digest obtained from the oracle at `(b, 0)` and then opened to `(b, 0)` makes the ideal receiver
  report `some (.opened b)` with probability `1`, for both bits; a digest delivered before any
  oracle lookup is never opened, whatever opening is proposed.

Second part:

* **Honest committer, concrete bounds**: `C = ∅` (`7 / 2 ^ κ`) and `C = {1}` (`2 / 2 ^ κ`,
  probing corrupted receiver `1`'s `F_ro` port).
* **Ideal execution, corrupted receiver (`C = {1}`)**: before the opening, the view of a receiver
  that reads the digest and probes the oracle at two fixed points has the same law for a
  commitment to `true` and to `false`, for every decision function of the view; after the
  opening, the oracle queried at the revealed `(b, r)` returns the published digest with
  probability `1`.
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

/-! ### Ideal execution with a corrupted committer (`C = {0}`) -/

private abbrev IdealState : Type := ROCommitSimState × CommitmentState

/-- One activation of the ideal execution of `fcom` with the simulator `roCommitSim id (2 * ·)`. -/
private noncomputable def idealStep (C : Finset (Fin 2)) (κ : ℕ)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : IdealState) : PMF (ROExecSpec q × IdealState) :=
  Machine.closeEval
    (((execMachine fcom.toProtocol (roCommitSim id (2 * ·)) κ C).handle q).run s)

private noncomputable def idealRun (C : Finset (Fin 2)) (κ : ℕ) {α : Type}
    (prog : ROProg α) (st : IdealState) : PMF α :=
  runOut (idealStep C κ) prog st

private theorem eval_exec_ideal_eq (C : Finset (Fin 2)) (Z : ROEnv) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) C Z κ z).eval =
      idealRun C κ (Z κ z) ({}, .idle) := by
  rw [exec]
  exact eval_machine_run_of_pure_init _ _ (closeEval_ideal_init id (2 * ·) κ C) (Z κ z)

private theorem idealRun_pure (C : Finset (Fin 2)) (κ : ℕ) {α : Type} (a : α) (st : IdealState) :
    idealRun C κ (pure a) st = PMF.pure a :=
  runOut_pure _ a st

/-- An honest party's input in the ideal execution, when the functionality answers `r` and moves
to `sF'`: the simulator is not involved. -/
private theorem idealRun_party {C : Finset (Fin 2)} {κ : ℕ} {α : Type} {i : Fin 2} (hi : i ∉ C)
    (x : CommitmentInput) (s : ROCommitSimState) (sF sF' : CommitmentState)
    (r : Option CommitmentOutput) (hF : (fcom.onInput i x).run sF = pure (r, sF'))
    {k : Option CommitmentOutput → ROProg α} :
    idealRun C κ (do let y ← qParty i x; k y) (s, sF) = idealRun C κ (k r) (s, sF') := by
  have hF' : ((fcom.onInput i x).run sF).eval = PMF.pure (r, sF') :=
    (congrArg ProbComp.eval hF).trans (ProbComp.eval_pure ..)
  refine (runOut_query (step := idealStep C κ) (q := .inl (i, x))
    (closeEval_ideal_inl id (2 * ·) κ C hi x s sF)).trans ?_
  rw [hF']
  erw [PMF.pure_map, PMF.pure_bind]
  rfl

/-- A query on the oracle's backdoor port in the ideal execution is answered from the simulator's
cache. -/
private theorem idealRun_roBack {C : Finset (Fin 2)} {κ : ℕ} {α : Type} (q : ROCommitQuery)
    (s : ROCommitSimState) (sF : CommitmentState)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qROBack q; k y) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) q s.cache).bind fun (v, cache') =>
        idealRun C κ (k (.inr (.inr (.inr v)))) ({ s with cache := cache' }, sF) := by
  refine (runOut_query (step := idealStep C κ) (q := .inr (.inr (.inr (.inr q))))
    (closeEval_ideal_roBackdoor id (2 * ·) κ C q s sF)).trans ?_
  erw [PMF.bind_map]
  rfl

/-- A message that the simulator sends for a corrupted party reaches the functionality as that
party's input. -/
private theorem closeEval_fcom_queryNet_corrupt (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∈ C) (x : CommitmentInput) (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (queryNet (.inl (i, x)))) sF) =
      (((fcom.onInput i x).run sF).eval).map fun (r, sF') => ((.inl r), sF') := by
  change Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
    (ProbOracleComp.query (.inr (.inl (i, x)))) sF) = _
  erw [Machine.runFrom_query]
  rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
  erw [closeEval_stateMap, closeEval_toProtocol_inl]; rfl

/-- `C = {0}`: on the first delivered digest `c`, the simulator looks for a preimage of `c` in
its oracle cache, commits the bit it finds (`false` if there is none) to the functionality, and
delivers the receipt. -/
private theorem idealRun_deliverCommit_c0 {κ : ℕ} {α : Type} (c : ℕ) (s : ROCommitSimState)
    (hs : s.recState = .waiting)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun {0} κ (do let y ← qPlain (.deliverCommit c); k y) (s, .idle) =
      idealRun {0} κ (k (.inr (.inl .ack)))
        ({ s with recState := .committed c, extracted := findPreimageBit s.cache c },
          .active ((findPreimageBit s.cache c).getD false)
            { opened := false, recDelivered := true, openDelivered := false }) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hstep : idealStep {0} κ (.inr (.inr (.inl (.deliverCommit c)))) (s, .idle) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
        ({ s with recState := .committed c, extracted := findPreimageBit s.cache c },
          .active ((findPreimageBit s.cache c).getD false)
            { opened := false, recDelivered := true, openDelivered := false })) := by
    unfold idealStep
    erw [closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hs, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_fcom_queryNet_corrupt κ h0 _ .idle]
    simp only [↓reduceIte, fcom, StateT.run, eq_self, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_fcom_queryNet_inr κ {0} .deliverCommit]
    simp only [fcom, CommitmentState.committed, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  refine (runOut_query (step := idealStep {0} κ) hstep).trans ?_
  rw [PMF.pure_bind]
  rfl

/-- `C = {0}`: an opening whose oracle value is already cached and equals the delivered digest,
and whose bit is the extracted one, is forwarded to the functionality and delivered. -/
private theorem idealRun_deliverOpen_c0_accept {κ : ℕ} {α : Type} (b' : Bool) (r' c : ℕ)
    (s : ROCommitSimState) (hs : s.recState = .committed c) (hext : s.extracted = some b')
    (hhit : s.cache.lookup (b', r') = some c) (b : Bool)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun {0} κ (do let y ← qPlain (.deliverOpen (b', r')); k y)
        (s, .active b { opened := false, recDelivered := true, openDelivered := false }) =
      idealRun {0} κ (k (.inr (.inl .ack)))
        ({ s with recState := .opened },
          .active b { opened := true, recDelivered := true, openDelivered := true }) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hstep : idealStep {0} κ (.inr (.inr (.inl (.deliverOpen (b', r')))))
      (s, .active b { opened := false, recDelivered := true, openDelivered := false }) =
      PMF.pure ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
        ({ s with recState := .opened },
          .active b { opened := true, recDelivered := true, openDelivered := true })) := by
    unfold idealStep
    erw [closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hs, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_simROEval]
    erw [PMF.bind_map, bind_memoize_some _ _ _ _ hhit]
    simp only [Function.comp_apply, hext, and_self, ↓reduceIte,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_fcom_queryNet_corrupt κ h0 .openCom]
    simp only [↓reduceIte, fcom, StateT.run, eq_self, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_fcom_queryNet_inr κ {0} .deliverOpen]
    simp only [fcom, StateT.run, Bool.true_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  refine (runOut_query (step := idealStep {0} κ) hstep).trans ?_
  rw [PMF.pure_bind]
  rfl

/-- `C = {0}`: with no extracted bit the simulator accepts no opening. It evaluates its oracle at
the proposed opening and leaves the functionality untouched, whatever the oracle returns. -/
private theorem idealRun_deliverOpen_c0_unextracted {κ : ℕ} {α : Type} (b' : Bool) (r' c : ℕ)
    (s : ROCommitSimState) (hs : s.recState = .committed c) (hext : s.extracted = none)
    (sF : CommitmentState) {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun {0} κ (do let y ← qPlain (.deliverOpen (b', r')); k y) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) (b', r') s.cache).bind fun (_, cache') =>
        idealRun {0} κ (k (.inr (.inl .ack))) ({ s with cache := cache' }, sF) := by
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  have hstep : idealStep {0} κ (.inr (.inr (.inl (.deliverOpen (b', r'))))) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) (b', r') s.cache).map fun (_, cache') =>
        ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with cache := cache' }, sF)) := by
    unfold idealStep
    erw [closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hs, hext, ↓reduceIte,
      StateT.run, reduceCtorEq, and_false, Machine.liftRightProgram_bind,
      Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_simROEval]
    simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.bind_map, PMF.map_bind,
      Function.comp_apply, PMF.pure_map, hs, hext]
    rfl
  refine (runOut_query (step := idealStep {0} κ) hstep).trans ?_
  erw [PMF.bind_map]
  rfl

/-- Ideal execution, `C = {0}`: a digest obtained from the oracle at `(b, 0)` and then opened to
`(b, 0)` makes the ideal receiver report `some (.opened b)` with probability `1`, for both bits:
the simulator extracts `b` from its cache when the digest is delivered. -/
private theorem eval_exec_ideal_corruptCommitterProbeEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {0} (corruptCommitterProbeEnv b) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_ideal_eq]
  unfold corruptCommitterProbeEnv
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [idealRun_roBack (b, 0) {} .idle, bind_memoize_none _ _ _ rfl]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  have hfind : findPreimageBit [((b, 0), h)] h = some b := by simp [findPreimageBit]
  rw [idealRun_deliverCommit_c0 h { cache := [((b, 0), h)] } rfl, hfind]
  rw [idealRun_deliverOpen_c0_accept b 0 h
    { cache := [((b, 0), h)], recState := .committed h, extracted := some b } rfl rfl (by simp)]
  rw [idealRun_party h1 .query _ _ _ (some (.opened b)) (by rfl), idealRun_pure]
  simp

/-- Under `C = {0}`: deliver a digest `c` before any oracle lookup, poll receiver `1`, propose
the opening `(b', r')`, and poll again. Accepts when both polls show the receipt. -/
private def unmatchedDigestEnv (c : ℕ) (b' : Bool) (r' : ℕ) : ROEnv := fun _ _ => do
  let _ ← qPlain (.deliverCommit c)
  let r₁ ← qParty 1 .query
  let _ ← qPlain (.deliverOpen (b', r'))
  let r₂ ← qParty 1 .query
  return decide (r₁ = some .receipt ∧ r₂ = some .receipt)

/-- Ideal execution, `C = {0}`, control: a digest delivered before any oracle lookup matches no
cached preimage, so the simulator extracts nothing and the ideal receiver stays at
`some .receipt` after any proposed opening, with probability `1`. -/
private theorem eval_exec_ideal_unmatchedDigestEnv (c : ℕ) (b' : Bool) (r' κ : ℕ)
    (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {0} (unmatchedDigestEnv c b' r') κ z).eval =
      PMF.pure true := by
  rw [eval_exec_ideal_eq]
  unfold unmatchedDigestEnv
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  rw [idealRun_deliverCommit_c0 c {} rfl]
  rw [idealRun_party h1 .query _ _ _ (some .receipt) (by rfl)]
  rw [idealRun_deliverOpen_c0_unextracted b' r' c _ (by rfl) (by rfl)]
  refine (congrArg (PMF.bind _) (funext fun ⟨v, cache'⟩ => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [idealRun_party h1 .query _ _ _ (some .receipt) (by rfl), idealRun_pure]
  simp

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

/-! ### Ideal execution with a corrupted receiver (`C = {1}`) -/

/-- A query on a corrupted party's oracle port in the ideal execution is answered from the
simulator's cache. -/
private theorem idealRun_roParty {C : Finset (Fin 2)} {κ : ℕ} {α : Type} {i : Fin 2}
    (hi : i ∈ C) (q : ROCommitQuery) (s : ROCommitSimState) (sF : CommitmentState)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qROParty i q; k y) (s, sF) =
      (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) q s.cache).bind fun (v, cache') =>
        idealRun C κ (k (.inr (.inr (.inl (some v))))) ({ s with cache := cache' }, sF) := by
  refine (runOut_query (step := idealStep C κ) (q := .inr (.inr (.inr (.inl (i, q)))))
    (closeEval_ideal_roParty id (2 * ·) κ C i q s sF)).trans ?_
  simp only [hi, ↓reduceIte]
  erw [PMF.bind_map]
  rfl

/-- The simulator draws a private sample and returns: the law of the draw, mapped to the result,
with the functionality's state unchanged. -/
private theorem closeEval_sim_sample_pure {σA α β : Type} {κ : ℕ} {C : Finset (Fin 2)}
    (d : ProbComp β) (f : β → α × σA) (sF : CommitmentState) :
    (Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (R := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
          (RoutedNetR CommitmentOutput (Option CommitmentOutput)))
        (ProbOracleComp.sample d >>= fun v => pure (f v))) sF)).map
      (Equiv.prodAssoc _ _ _) = d.eval.map fun v => ((f v).1, ((f v).2, sF)) := by
  rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample]
  erw [Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_bind,
    Machine.closeEval_map, Machine.closeEval_sample, Machine.closeEval_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply]; rfl

/-- With an honest committer, the simulator answers the first `readCommit` after a commitment
with a fresh uniform digest, whatever the committed bit and the phase. -/
private theorem idealRun_readCommit_fresh {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (s : ROCommitSimState) (hsc : s.simCommit = none) (b : Bool)
    (ph : CommitmentPhase) {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qPlain .readCommit; k y) (s, .active b ph) =
      (dyadicSample (2 * ·) κ).eval.bind fun h =>
        idealRun C κ (k (.inr (.inl (.commitMsg (some h)))))
          ({ s with simCommit := some h }, .active b ph) := by
  have hstep : idealStep C κ (.inr (.inr (.inl .readCommit))) (s, .active b ph) =
      (dyadicSample (2 * ·) κ).eval.map fun h =>
        ((.inr (.inl (.commitMsg (some h))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with simCommit := some h }, .active b ph)) := by
    unfold idealStep
    erw [closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, hsc, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
    cases hop : ph.opened <;> (
      simp only [fcom, hop, Bool.false_eq_true, ↓reduceIte, StateT.run, ProbComp.eval_pure,
        PMF.pure_map]
      erw [PMF.pure_bind, closeEval_sim_sample_pure])
  refine (runOut_query (step := idealStep C κ) hstep).trans ?_
  erw [PMF.bind_map]
  rfl

/-- With an honest committer who has opened, the simulator answers the first `readOpen` with the
committed bit and a fresh uniform salt, and programs its oracle to map this opening to the
digest it published. -/
private theorem idealRun_readOpen_fresh {C : Finset (Fin 2)} {κ : ℕ} {α : Type}
    (h0 : (0 : Fin 2) ∉ C) (s : ROCommitSimState) (hso : s.simOpen = none) (h : ℕ)
    (hsc : s.simCommit = some h) (b : Bool) (ph : CommitmentPhase) (hop : ph.opened = true)
    {k : RoutedNetR CommitmentOutput ROCommitFullNetR → ROProg α} :
    idealRun C κ (do let y ← qPlain .readOpen; k y) (s, .active b ph) =
      (dyadicSample id κ).eval.bind fun r =>
        idealRun C κ (k (.inr (.inl (.openMsg (some (b, r))))))
          ({ s with
              cache := ((b, r), h) :: s.cache
              simCommit := some h
              simOpen := some (b, r) }, .active b ph) := by
  have hstep : idealStep C κ (.inr (.inr (.inl .readOpen))) (s, .active b ph) =
      (dyadicSample id κ).eval.map fun r =>
        ((.inr (.inl (.openMsg (some (b, r)))) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ({ s with
              cache := ((b, r), h) :: s.cache
              simCommit := some h
              simOpen := some (b, r) }, .active b ph)) := by
    unfold idealStep
    erw [closeEval_comp_handle]
    simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, hso, ↓reduceIte, StateT.run,
      Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_fcom_queryNet_inr]
    simp only [fcom, hop, ↓reduceIte, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    erw [PMF.pure_bind]
    simp only [hsc, pure_bind]
    erw [closeEval_sim_sample_pure]
  refine (runOut_query (step := idealStep C κ) hstep).trans ?_
  erw [PMF.bind_map]
  rfl

/-- `C = {1}`: honest `0` commits to `b` and opens; the environment reads the digest and the
opening, and corrupted receiver `1` queries the oracle at the revealed opening. Accepts when the
oracle returns the published digest and the opening carries the bit `b`. -/
private def openThenProbeEnv (b : Bool) : ROEnv := fun _ _ => do
  let _ ← qParty 0 (.commit b)
  match ← qPlain .readCommit with
  | .inr (.inl (.commitMsg (some h))) =>
      let _ ← qParty 0 .openCom
      match ← qPlain .readOpen with
      | .inr (.inl (.openMsg (some o))) =>
          match ← qROParty 1 o with
          | .inr (.inr (.inl (some v))) => return decide (v = h ∧ o.1 = b)
          | _ => return false
      | _ => return false
  | _ => return false

/-- Ideal execution, `C = {1}`, after the opening: the simulator's oracle, queried at the
revealed opening `(b, r)`, returns the digest that the simulator published before it knew `b`,
with probability `1`. -/
private theorem eval_exec_ideal_openThenProbeEnv (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1} (openThenProbeEnv b) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_ideal_eq]
  unfold openThenProbeEnv
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
  rw [idealRun_party h0 (.commit b) _ _ (.active b {}) none (by rfl)]
  rw [idealRun_readCommit_fresh h0 _ (by rfl)]
  refine (congrArg (PMF.bind _) (funext fun h => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  rw [idealRun_party h0 .openCom _ _
    (.active b { opened := true, recDelivered := false, openDelivered := false }) none (by rfl)]
  rw [idealRun_readOpen_fresh h0 _ (by rfl) h (by rfl) _ _ (by rfl)]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
  dsimp only
  have hhit : ([((b, r), h)] : List (ROCommitQuery × ℕ)).lookup (b, r) = some h := by simp
  rw [idealRun_roParty h1 (b, r) _ _, bind_memoize_some _ _ _ _ hhit]
  dsimp only
  rw [idealRun_pure]
  simp

/-- `C = {1}`: honest `0` commits to `b`; the environment reads the digest, corrupted receiver
`1` queries the oracle at the two fixed points `q₁` and `q₂`, and the environment outputs
`D h v₁ v₂` for the digest `h` and the two oracle values `v₁`, `v₂`. -/
private def preOpenViewEnv (q₁ q₂ : ROCommitQuery) (D : ℕ → ℕ → ℕ → Bool) (b : Bool) : ROEnv :=
  fun _ _ => do
    let _ ← qParty 0 (.commit b)
    match ← qPlain .readCommit with
    | .inr (.inl (.commitMsg (some h))) =>
        match ← qROParty 1 q₁ with
        | .inr (.inr (.inl (some v₁))) =>
            match ← qROParty 1 q₂ with
            | .inr (.inr (.inl (some v₂))) => return D h v₁ v₂
            | _ => return false
        | _ => return false
    | _ => return false

/-- Ideal execution, `C = {1}`, before the opening: the output law of `preOpenViewEnv` is a
uniform digest and two oracle values drawn independently of it, and does not mention the
committed bit `b`. -/
private theorem eval_exec_ideal_preOpenViewEnv (q₁ q₂ : ROCommitQuery) (D : ℕ → ℕ → ℕ → Bool)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1} (preOpenViewEnv q₁ q₂ D b) κ z).eval =
      (dyadicSample (2 * ·) κ).eval.bind fun h =>
        (dyadicSample (2 * ·) κ).eval.bind fun v₁ =>
          (memoize (fun _ => (dyadicSample (2 * ·) κ).eval) q₂ [(q₁, v₁)]).bind fun p =>
            PMF.pure (D h v₁ p.1) := by
  rw [eval_exec_ideal_eq]
  unfold preOpenViewEnv
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by simp
  rw [idealRun_party h0 (.commit b) _ _ (.active b {}) none (by rfl)]
  rw [idealRun_readCommit_fresh h0 _ (by rfl)]
  refine congrArg (PMF.bind _) (funext fun h => ?_)
  dsimp only
  rw [idealRun_roParty h1 q₁ _ _, bind_memoize_none _ _ _ (by rfl)]
  refine congrArg (PMF.bind _) (funext fun v₁ => ?_)
  dsimp only
  rw [idealRun_roParty h1 q₂ _ _]
  refine congrArg (PMF.bind _) (funext fun ⟨v₂, cache'⟩ => ?_)
  dsimp only
  rw [idealRun_pure]

/-- Ideal execution, `C = {1}`, before the opening: a receiver that reads the digest and probes
the oracle at two fixed points has the same view for a commitment to `true` and for a commitment
to `false`. The statement holds for every decision function `D` of the view. -/
private theorem eval_exec_ideal_preOpenViewEnv_true_eq_false (q₁ q₂ : ROCommitQuery)
    (D : ℕ → ℕ → ℕ → Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1}
        (preOpenViewEnv q₁ q₂ D true) κ z).eval =
      (exec fcom.toProtocol (roCommitSim id (2 * ·)) {1}
        (preOpenViewEnv q₁ q₂ D false) κ z).eval :=
  (eval_exec_ideal_preOpenViewEnv q₁ q₂ D true κ z).trans
    (eval_exec_ideal_preOpenViewEnv q₁ q₂ D false κ z).symm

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
