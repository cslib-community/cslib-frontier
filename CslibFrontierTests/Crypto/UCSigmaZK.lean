/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Tests for UC Zero-Knowledge from Sigma Protocols in the Commitment-Hybrid Model

We exercise concrete instantiations of `fzk`, `fcomVal`, and `sigmaZKProtocol`:

1. **Ideal functionality `fzk` unit tests** on a non-trivial relation
   `testRel : Bool → Fin 3 → Prop`
   (`w = true ∧ x = 1`) where `1` is in the language and `0` is not: verifying honest-prover
   acceptance of a valid `(x, w)` pair, honest-prover rejection of an invalid witness, and
   corrupted-prover acceptance iff `∃ w, testRel w x`, plus an end-to-end `fzk` UC execution test.
2. **Concrete Schnorr instantiation over `ZMod 7`**: explicit `ProbComp` commit sampler
   `schnorr7Commit` and HVZK simulator `schnorr7Sim` in `do`-notation, yielding:
   * concrete `RealizesWithin` with exact error `(7 : ℝ≥0)⁻¹` (`realizesWithin_schnorr7`),
   * asymptotic `Realizes` via `(κ + 1)`-fold parallel repetition (`realizes_schnorr7_repeated`),
   * UC composition with any protocol realizing `fcomVal` (`realizes_compose_schnorr7_repeated`).
3. **Honest-execution non-vacuity** (`eval_exec_honestRunEnv_schnorr7`): an explicit 9-query
   environment drives the real commitment-hybrid protocol `sigmaZKProtocol` for Schnorr over
   `ZMod 7` in the uncorrupted case (`C = ∅`) on `(x = 3, w = 3)` and observes `some (.verified 3)`
   at the honest verifier with probability `1`.
-/

namespace CslibFrontierTests.Crypto.UCSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. Concrete `fzk` and `fcomVal` unit tests -/

/-- Concrete test relation on `Bool × Fin 3`: only statement `1` has a valid witness (`true`). -/
def testRel (w : Bool) (x : Fin 3) : Prop := w = true ∧ x = 1

instance : DecidableRel testRel := fun w x => inferInstanceAs (Decidable (w = true ∧ x = 1))

/-- Honest prover with valid witness `(x = 1, w = true)` records `stmt = some 1`; delivery exposes
`some (.verified 1)` to the honest verifier. -/
example :
    let s0 : ZKState (Fin 3) := { corrupt0 := false }
    (((fzk testRel).onInput 0 (.prove 1 true)).run s0) =
      pure (none, { corrupt0 := false, stmt := some 1, delivered := false }) ∧
    (((fzk testRel).onBackdoor .deliver).run
        { corrupt0 := false, stmt := some 1, delivered := false }) =
      pure (none, { corrupt0 := false, stmt := some 1, delivered := true }) ∧
    (((fzk testRel).onInput 1 .query).run
        { corrupt0 := false, stmt := some 1, delivered := true }) =
      pure (some (.verified 1), { corrupt0 := false, stmt := some 1, delivered := true }) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fzk, testRel, StateT.run]
  · simp [fzk, StateT.run]
  · simp [fzk, StateT.run]

/-- Honest prover with invalid witness `(x = 1, w = false)` leaves `fzk` idle. -/
example :
    let s0 : ZKState (Fin 3) := { corrupt0 := false }
    (((fzk testRel).onInput 0 (.prove 1 false)).run s0) = pure (none, s0) := by
  simp [fzk, testRel, StateT.run]

/-- Corrupted prover (`corrupt0 = true`) can prove `1` (which has witness `true`) but cannot prove
`0` (which has no witness). -/
example :
    let s0 : ZKState (Fin 3) := { corrupt0 := true }
    (((fzk testRel).onBackdoor (.corruptProve 1)).run s0) =
      pure (none, { corrupt0 := true, stmt := some 1, delivered := false }) ∧
    (((fzk testRel).onBackdoor (.corruptProve 0)).run s0) = pure (none, s0) := by
  refine ⟨?_, ?_⟩
  · simp [fzk, testRel, StateT.run]
  · simp [fzk, testRel, StateT.run]

/-- End-to-end honest UC execution of `fzk testRel` with `dummyAdversary`: proving `(1, true)` and
delivering via the backdoor yields `some (.verified 1)` at the honest verifier, whereas proving
`(1, false)` yields `none`. -/
def fzkHonestEnv (x : Fin 3) (w : Bool) :
    Environment 2 (ZKInput (Fin 3) Bool) (ZKOutput (Fin 3))
      (RoutedNetQ 2 (ZKInput (Fin 3) Bool) (ZKBackdoor (Fin 3)))
      (RoutedNetR (ZKOutput (Fin 3)) (Option (Fin 3))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (0, ZKInput.prove x w))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr ZKBackdoor.deliver))
    let out ← ProbOracleComp.query (Sum.inl (1, ZKInput.query))
    return decide (out = some (.verified x))

private theorem stateT_run_map {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x : StateT σ m β) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

theorem eval_exec_fzk_valid (κ : ℕ) (z : List Bool) :
    (exec (fzk testRel).toProtocol (dummyAdversary 2 _ _) ∅ (fzkHonestEnv 1 true) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkHonestEnv, IdealFunctionality.toProtocol, fzk, testRel,
    corruptRouter, StateT.run, stateT_run_map]

theorem eval_exec_fzk_invalid (κ : ℕ) (z : List Bool) :
    (exec (fzk testRel).toProtocol (dummyAdversary 2 _ _) ∅ (fzkHonestEnv 1 false) κ z).eval =
      PMF.pure false := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkHonestEnv, IdealFunctionality.toProtocol, fzk, testRel,
    corruptRouter, StateT.run, stateT_run_map]

/-! ### 2. Concrete Schnorr Sigma protocol over `ZMod 7` -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete Schnorr Sigma protocol over the additive group `ZMod 7` with generator `1`. -/
noncomputable abbrev schnorr7 : SigmaProtocol (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)

/-- Relation proved by `schnorr7`: `w • (1 : ZMod 7) = x`. -/
def schnorr7Rel (w x : ZMod 7) : Prop := w • (1 : ZMod 7) = x

instance : DecidableRel schnorr7Rel := fun w x =>
  inferInstanceAs (Decidable (w • (1 : ZMod 7) = x))

/-- `ProbComp` commitment sampler for `schnorr7`. -/
noncomputable def schnorr7Commit (_ : ZMod 7) (_ : ZMod 7) : ProbComp (ZMod 7 × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • (1 : ZMod 7), r)

/-- `ProbComp` challenge-conditioned HVZK simulator for `schnorr7`. -/
noncomputable def schnorr7Sim (x e : ZMod 7) : ProbComp (ZMod 7 × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • (1 : ZMod 7) - e • x, z)

theorem schnorr7Commit_realized : schnorr7.CommitRealizedBy schnorr7Commit := by
  intro w x
  simp only [schnorr7Commit, schnorr7, schnorr, linear, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply]

theorem schnorr7Commit_bounded (w x : ZMod 7) : (schnorr7Commit w x).IsQueryBounded 1 := by
  have hunif : (ProbComp.uniform (ZMod 7)).IsQueryBounded 1 := by
    simpa [ProbComp.uniform, OracleComp.isCostBounded_map_iff] using
      ProbComp.isQueryBounded_unifFin _
  simpa [schnorr7Commit] using
    hunif.bind fun r => OracleComp.IsCostBounded.pure (r • (1 : ZMod 7), r) 0

theorem schnorr7Sim_bounded (x e : ZMod 7) : (schnorr7Sim x e).IsQueryBounded 1 := by
  have hunif : (ProbComp.uniform (ZMod 7)).IsQueryBounded 1 := by
    simpa [ProbComp.uniform, OracleComp.isCostBounded_map_iff] using
      ProbComp.isQueryBounded_unifFin _
  simpa [schnorr7Sim] using
    hunif.bind fun z => OracleComp.IsCostBounded.pure (z • (1 : ZMod 7) - e • x, z) 0

theorem schnorr7Sim_eval (x e : ZMod 7) :
    (schnorr7Sim x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) (1 : ZMod 7))
        id (Function.Embedding.refl (ZMod 7)) x e := by
  simp only [schnorr7Sim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
    Function.Embedding.refl_apply, id_eq]

/-- Concrete single-round UC realization of `fzk schnorr7Rel` by `schnorr7` in the
`fcomVal`-hybrid model with exact statistical error `1 / 7`. -/
theorem realizesWithin_schnorr7 :
    RealizesWithin (sigmaZKProtocol (constParams schnorr7Rel schnorr7 schnorr7Commit))
      (fzk schnorr7Rel) (compSimPoly (1 + Polynomial.C 1 + 2)) (fun _ _ _ => (7 : ℝ≥0)⁻¹) := by
  have h := realizesWithin_sigmaZK_const (R := schnorr7Rel) schnorr7 schnorr7Commit schnorr7Sim
    schnorr7Commit_realized schnorr7Commit_bounded schnorr7Sim_bounded
    schnorr_specialSoundness schnorr_specialHVZK schnorr7Sim_eval
  simpa [ZMod.card] using h

/-- Asymptotic UC realization of `fzk schnorr7Rel` via `(κ + 1)`-fold parallel repetition of
`schnorr7` in the `fcomVal`-hybrid model. -/
theorem realizes_schnorr7_repeated :
    Realizes (sigmaZKProtocol (listRepetitionParams schnorr7Rel schnorr7 schnorr7Commit))
      (fzk schnorr7Rel) :=
  realizes_sigmaZK_listRepetition (R := schnorr7Rel) schnorr7 (by simp [ZMod.card])
    schnorr7Commit schnorr7Sim schnorr7Commit_realized schnorr7Commit_bounded schnorr7Sim_bounded
    schnorr_specialSoundness schnorr_specialHVZK schnorr7Sim_eval

/-- UC composition instantiation: replacing `fcomVal 1 (List (ZMod 7))` in the parallel-repeated
Schnorr protocol by any protocol `π` realizing `fcomVal 1 (List (ZMod 7))` realizes
`fzk schnorr7Rel`. -/
theorem realizes_compose_schnorr7_repeated {NQ NR : Type}
    {π : Protocol 2 (ValComInput (List (ZMod 7))) (ValComOutput (List (ZMod 7))) NQ NR}
    (hπ : Realizes π (fcomVal 1 (List (ZMod 7)))) :
    Realizes (UC.compose (sigmaZKHybrid (listRepetitionParams schnorr7Rel schnorr7 schnorr7Commit))
      π) (fzk schnorr7Rel) :=
  Realizes.compose_trans
    (sigmaZKHybrid_polyBounded (listRepetitionParams schnorr7Rel schnorr7 schnorr7Commit)
      (pCom := Polynomial.X + 1) (pCh := Polynomial.X + 1)
      (fun κ w x => by
        simpa [listRepetitionParams, listRepetition, Polynomial.eval_add] using
          listRepetitionCommit_isQueryBounded schnorr7 schnorr7Commit_bounded (κ + 1) w x)
      (fun κ => by
        have hunif : (ProbComp.uniform (ZMod 7)).IsQueryBounded 1 := by
          simpa [ProbComp.uniform, OracleComp.isCostBounded_map_iff] using
            ProbComp.isQueryBounded_unifFin _
        simpa [listRepetitionParams, Polynomial.eval_add] using
          sampleReplicate_isQueryBounded hunif (κ + 1)))
    hπ realizes_schnorr7_repeated

/-! ### 3. Honest-execution non-vacuity of `sigmaZKProtocol` -/

/-- Concrete 9-query environment driving the honest commit-challenge-first protocol on `(x, w)`:
1. prover receives `.prove x w`,
2. verifier initializes and commits to its challenge `e`,
3. `fcomVal` delivers the commitment receipt to the prover,
4. adversary reads the prover's `(x, t)` message and delivers it to the verifier,
5. `fcomVal` delivers the opened challenge `e` to the prover,
6. adversary reads the prover's response `z` and delivers it to the verifier,
7. environment queries the verifier and outputs `true` iff it received `some (.verified x)`. -/
def honestRunEnv (x w : ZMod 7) :
    Environment 2 (ZKInput (ZMod 7) (ZMod 7)) (ZKOutput (ZMod 7))
      (RoutedNetQ 2 (ZKInput (ZMod 7) (ZMod 7))
        (SigmaZKFullNetQ (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7)))
      (RoutedNetR (ZKOutput (ZMod 7))
        (SigmaZKFullNetR (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (0, ZKInput.prove x w))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.initChallenge)))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr CommitmentBackdoor.deliverCommit))))
    let rc ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.readCommit)))
    let (x', t) : ZMod 7 × ZMod 7 :=
      match rc with
      | .inr (.inl (.commitMsg (some p))) => p
      | _ => (0, 0)
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inl (SigmaZKNetQ.deliverCommit x' t))))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))))
    let rr ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.readResp)))
    let z : ZMod 7 :=
      match rr with
      | .inr (.inl (.respMsg (some z))) => z
      | _ => 0
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (SigmaZKNetQ.deliverResp z))))
    let out ← ProbOracleComp.query (Sum.inl (1, ZKInput.query))
    return decide (out = some (.verified x))

/-- On a valid pair `(x = 3, w = 3)`, executing `sigmaZKProtocol` for `schnorr7` with
`honestRunEnv 3 3` in the uncorrupted case (`C = ∅`) outputs `true` with probability `1`. -/
theorem eval_exec_honestRunEnv_schnorr7 (κ : ℕ) (z : List Bool) :
    (exec (sigmaZKProtocol (constParams schnorr7Rel schnorr7 schnorr7Commit))
      (dummyAdversary 2 _ _) ∅ (honestRunEnv 3 3) κ z).eval = PMF.pure true := by
  rw [SigmaZKInternal.exec_real_eq_runWith]
  simp [honestRunEnv, SigmaZKInternal.realStep, SigmaZKInternal.ensureProverCommitPMF,
    SigmaZKInternal.ensureProverRespVal, constParams, schnorr7, schnorr, linear, schnorr7Commit,
    schnorr7Rel, valComStepInput, valComStepBackdoor, valComApplyOpen, valComApplyDeliverCommit,
    valComApplyDeliverOpen, valComReceiverView, ValComState.committed,
    LinearMap.toSpanSingleton_apply, Function.comp_def, smul_eq_mul, mul_one, PMF.map_bind,
    PMF.bind_const]

end CslibFrontierTests.Crypto.UCSigmaZK
