/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Tests for Language-Membership UC Zero-Knowledge from Sigma Protocols

We exercise concrete instantiations of `fzkMembership`, `fcomVal`, and `sigmaZKProtocol`:

1. **Ideal functionality `fzkMembership` and `fcomVal` unit/delivery-order tests** on a non-trivial
   relation `testRel : Bool → Fin 3 → Prop` (`w = true ∧ x = 1`) where `1` is in the language and
   `0` is not (honest-prover acceptance/rejection, corrupted-prover membership test, end-to-end
   `fzkMembership` execution), plus `fcomValReceiptOrderEnv` verifying the receipt-before-open
   delivery order on both `fcomVal 1 (ZMod 7)` (`eval_exec_fcomVal_zmod7_receiptBeforeOpen`) and
   its bit-commitment specialization `fcom = fcomVal 0 Bool` (`eval_exec_fcom_receiptBeforeOpen`):
   premature `deliverOpen` before `deliverCommit` leaves the state unchanged (`none`),
   `deliverCommit` releases `some .receipt`, and subsequent `deliverOpen` releases
   `some (.opened v)`.
2. **Concrete Schnorr instantiation over `ZMod 7`**: explicit `ProbComp` commit sampler
   `schnorr7Commit` and HVZK simulator `schnorr7Sim` in `do`-notation, yielding:
   * concrete `RealizesWithin` with advantage at most `(7 : ℝ≥0)⁻¹` (matching the uniform
     challenge atom `1 / 7`; `realizesWithin_schnorr7`),
   * asymptotic `Realizes` via `(κ + 1)`-fold parallel repetition (`realizes_schnorr7_repeated`),
   * UC composition with any protocol realizing `fcomVal` (`realizes_compose_schnorr7_repeated`).
   Note that `schnorr7Rel` (`w • 1 = x` over `ZMod 7`) is surjective, so its false-statement bad
   event is empty; Section 4 exercises a genuine non-surjective Schnorr relation.
3. **Honest-execution non-vacuity** (`eval_exec_honestRunEnv_schnorr7`): an explicit 9-query
   environment drives the real commitment-hybrid protocol `sigmaZKProtocol` for Schnorr over
   `ZMod 7` in the uncorrupted case (`C = ∅`) on `(x = 3, w = 3)` and observes `some (.verified 3)`
   at the honest verifier with probability `1`.
4. **Non-surjective linear Schnorr regression over `ZMod 7 × ZMod 7`** with generator `(1, 0)`:
   proves `(0, 1)` genuinely has no witness (`schnorr7ProdRel_not_mem`), checks that
   `fzkMembership schnorr7ProdRel` rejects `corruptProve (0, 1)` and accepts `corruptProve (3, 0)`,
   instantiates concrete `RealizesWithin` (advantage at most `1 / 7`, uniform challenge atom
   `1 / 7`) and asymptotic `Realizes` (`realizesWithin_schnorr7Prod`,
   `realizes_schnorr7Prod_repeated`), and exercises the generic honest-run completeness theorems
   (`eval_exec_honest_schnorr7Prod`, `eval_exec_honest_schnorr7Prod_repeated`).
-/

namespace CslibFrontierTests.Crypto.UCSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped NNReal

/-! ### 1. Concrete `fzkMembership` and `fcomVal` unit tests -/

/-- Concrete test relation on `Bool × Fin 3`: only statement `1` has a valid witness (`true`). -/
def testRel (w : Bool) (x : Fin 3) : Prop := w = true ∧ x = 1

instance : DecidableRel testRel := fun w x => inferInstanceAs (Decidable (w = true ∧ x = 1))

/-- Honest prover with valid witness `(x = 1, w = true)` records `stmt = some 1`; delivery exposes
`some (.verified 1)` to the honest verifier. -/
example :
    let s0 : ZKState (Fin 3) := { corrupt0 := false }
    (((fzkMembership testRel).onInput 0 (.prove 1 true)).run s0) =
      pure (none, { corrupt0 := false, stmt := some 1, delivered := false }) ∧
    (((fzkMembership testRel).onBackdoor .deliver).run
        { corrupt0 := false, stmt := some 1, delivered := false }) =
      pure (none, { corrupt0 := false, stmt := some 1, delivered := true }) ∧
    (((fzkMembership testRel).onInput 1 .query).run
        { corrupt0 := false, stmt := some 1, delivered := true }) =
      pure (some (.verified 1), { corrupt0 := false, stmt := some 1, delivered := true }) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fzkMembership, testRel, StateT.run]
  · simp [fzkMembership, StateT.run]
  · simp [fzkMembership, StateT.run]

/-- Honest prover with invalid witness `(x = 1, w = false)` leaves `fzkMembership` idle. -/
example :
    let s0 : ZKState (Fin 3) := { corrupt0 := false }
    (((fzkMembership testRel).onInput 0 (.prove 1 false)).run s0) = pure (none, s0) := by
  simp [fzkMembership, testRel, StateT.run]

/-- Corrupted prover (`corrupt0 = true`) can prove `1` (which has witness `true`) but cannot prove
`0` (which has no witness). -/
example :
    let s0 : ZKState (Fin 3) := { corrupt0 := true }
    (((fzkMembership testRel).onBackdoor (.corruptProve 1)).run s0) =
      pure (none, { corrupt0 := true, stmt := some 1, delivered := false }) ∧
    (((fzkMembership testRel).onBackdoor (.corruptProve 0)).run s0) = pure (none, s0) := by
  refine ⟨?_, ?_⟩
  · simp [fzkMembership, testRel, StateT.run]
  · simp [fzkMembership, testRel, StateT.run]

/-- End-to-end honest UC execution of `fzkMembership testRel` with `dummyAdversary`: proving
`(1, true)` and delivering via the backdoor yields `some (.verified 1)` at the honest verifier,
whereas proving `(1, false)` yields `none`. -/
def fzkMembershipHonestEnv (x : Fin 3) (w : Bool) :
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

theorem eval_exec_fzkMembership_valid (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership testRel).toProtocol (dummyAdversary 2 _ _) ∅
      (fzkMembershipHonestEnv 1 true) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkMembershipHonestEnv, IdealFunctionality.toProtocol,
    fzkMembership, testRel, corruptRouter, StateT.run, stateT_run_map]

theorem eval_exec_fzkMembership_invalid (κ : ℕ) (z : List Bool) :
    (exec (fzkMembership testRel).toProtocol (dummyAdversary 2 _ _) ∅
      (fzkMembershipHonestEnv 1 false) κ z).eval = PMF.pure false := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fzkMembershipHonestEnv, IdealFunctionality.toProtocol,
    fzkMembership, testRel, corruptRouter, StateT.run, stateT_run_map]

/-- Environment exercising the receipt-before-open delivery order on `fcomVal sender E`:
committer `sender` commits `v` and immediately opens; the adversary sends a premature `deliverOpen`
before `deliverCommit` (receiver `recv` still reads `none`), then sends `deliverCommit` (receiver
reads `some .receipt`), then sends `deliverOpen` (receiver reads `some (.opened v)`). -/
def fcomValReceiptOrderEnv {E : Type} [DecidableEq E] (sender recv : Fin 2) (v : E) :
    Environment 2 (ValComInput E) (ValComOutput E)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (sender, ValComInput.commit v))
    let _ ← ProbOracleComp.query (Sum.inl (sender, ValComInput.openCom))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))
    let rPremature ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverCommit))
    let rReceipt ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))
    let rOpened ← ProbOracleComp.query (Sum.inl (recv, ValComInput.query))
    return decide (rPremature = none ∧ rReceipt = some .receipt ∧ rOpened = some (.opened v))

/-- Premature `deliverOpen` leaves `fcomVal sender E` unchanged until `deliverCommit` is sent,
after which `deliverOpen` releases `some (.opened v)` to receiver `recv`. -/
theorem eval_exec_fcomVal_receiptBeforeOpen {E : Type} [DecidableEq E]
    (sender recv : Fin 2) (hne : recv ≠ sender) (v : E) (κ : ℕ) (z : List Bool) :
    (exec (fcomVal sender E).toProtocol (dummyAdversary 2 _ _) ∅
      (fcomValReceiptOrderEnv sender recv v) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  simp [Machine.run, Machine.link, fcomValReceiptOrderEnv, IdealFunctionality.toProtocol,
    fcomVal, ValComState.stepInput, ValComState.stepBackdoor, ValComState.committed,
    ValComState.applyOpen, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
    ValComState.receiverView, corruptRouter, hne, StateT.run, stateT_run_map]

/-- Concrete receipt-before-open check for `fcomVal 1 (ZMod 7)` (challenge commitment in
`sigmaZKProtocol`). -/
theorem eval_exec_fcomVal_zmod7_receiptBeforeOpen (v : ZMod 7) (κ : ℕ) (z : List Bool) :
    (exec (fcomVal 1 (ZMod 7)).toProtocol (dummyAdversary 2 _ _) ∅
      (fcomValReceiptOrderEnv 1 0 v) κ z).eval = PMF.pure true :=
  eval_exec_fcomVal_receiptBeforeOpen 1 0 (by decide) v κ z

/-- Specializing `fcomVal` to `sender = 0` and `E = Bool` (`fcom`) obeys the exact same
receipt-before-open delivery order: premature `deliverOpen` leaves the state unchanged until
`deliverCommit` is delivered. -/
theorem eval_exec_fcom_receiptBeforeOpen (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec fcom.toProtocol (dummyAdversary 2 _ _) ∅
      (fcomValReceiptOrderEnv 0 1 b) κ z).eval = PMF.pure true :=
  eval_exec_fcomVal_receiptBeforeOpen 0 1 (by decide) b κ z

/-! ### 2. Concrete Schnorr Sigma protocol over `ZMod 7` -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private noncomputable def schnorr7GroupCommit {G : Type} [AddCommGroup G] [Module (ZMod 7) G]
    (g : G) (_ : ZMod 7) (_ : G) : ProbComp (G × ZMod 7) := do
  let r ← ProbComp.uniform (ZMod 7)
  return (r • g, r)

private noncomputable def schnorr7GroupSim {G : Type} [AddCommGroup G] [Module (ZMod 7) G]
    (g x : G) (e : ZMod 7) : ProbComp (G × ZMod 7) := do
  let z ← ProbComp.uniform (ZMod 7)
  return (z • g - e • x, z)

private theorem schnorr7GroupCommit_realized {G : Type} [AddCommGroup G] [Module (ZMod 7) G]
    [DecidableEq G] (g : G) :
    (schnorr (Function.Embedding.refl (ZMod 7)) g).CommitRealizedBy (schnorr7GroupCommit g) := by
  intro w x
  simp only [schnorr7GroupCommit, schnorr, linear, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply]

private theorem isQueryBounded_uniform_zmod7 : (ProbComp.uniform (ZMod 7)).IsQueryBounded 1 := by
  simpa [ProbComp.uniform, OracleComp.isCostBounded_map_iff] using ProbComp.isQueryBounded_unifFin _

private theorem schnorr7GroupCommit_bounded {G : Type} [AddCommGroup G] [Module (ZMod 7) G]
    (g : G) (w : ZMod 7) (x : G) : (schnorr7GroupCommit g w x).IsQueryBounded 1 := by
  simpa [schnorr7GroupCommit] using
    isQueryBounded_uniform_zmod7.bind fun r => OracleComp.IsCostBounded.pure (r • g, r) 0

private theorem schnorr7GroupSim_bounded {G : Type} [AddCommGroup G] [Module (ZMod 7) G]
    (g x : G) (e : ZMod 7) : (schnorr7GroupSim g x e).IsQueryBounded 1 := by
  simpa [schnorr7GroupSim] using
    isQueryBounded_uniform_zmod7.bind fun z => OracleComp.IsCostBounded.pure (z • g - e • x, z) 0

private theorem schnorr7GroupSim_eval {G : Type} [AddCommGroup G] [Module (ZMod 7) G]
    (g x : G) (e : ZMod 7) :
    (schnorr7GroupSim g x e).eval =
      linearSimulate (fun _ => LinearMap.toSpanSingleton (ZMod 7) G g)
        id (Function.Embedding.refl (ZMod 7)) x e := by
  simp only [schnorr7GroupSim, linearSimulate, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map, Function.comp_def, LinearMap.toSpanSingleton_apply,
    Function.Embedding.refl_apply, id_eq]

/-- Concrete Schnorr Sigma protocol over the additive group `ZMod 7` with generator `1`. -/
noncomputable abbrev schnorr7 : SigmaProtocol (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) (1 : ZMod 7)

/-- Relation proved by `schnorr7`: `w • (1 : ZMod 7) = x` (surjective; see Section 4 for a
non-surjective linear Schnorr relation). -/
def schnorr7Rel (w x : ZMod 7) : Prop := w • (1 : ZMod 7) = x

instance : DecidableRel schnorr7Rel := fun w x =>
  inferInstanceAs (Decidable (w • (1 : ZMod 7) = x))

/-- `ProbComp` commitment sampler for `schnorr7`. -/
noncomputable abbrev schnorr7Commit : ZMod 7 → ZMod 7 → ProbComp (ZMod 7 × ZMod 7) :=
  schnorr7GroupCommit (1 : ZMod 7)

/-- `ProbComp` challenge-conditioned HVZK simulator for `schnorr7`. -/
noncomputable abbrev schnorr7Sim : ZMod 7 → ZMod 7 → ProbComp (ZMod 7 × ZMod 7) :=
  schnorr7GroupSim (1 : ZMod 7)

/-- Concrete single-round UC realization of `fzkMembership schnorr7Rel` by `schnorr7` in the
`fcomVal`-hybrid model with advantage at most `1 / 7` (the uniform challenge atom is `1 / 7`). -/
theorem realizesWithin_schnorr7 :
    RealizesWithin (sigmaZKProtocol (constParams schnorr7Rel schnorr7 schnorr7Commit))
      (fzkMembership schnorr7Rel) (compSimPoly (1 + Polynomial.C 1 + 2))
      (fun _ _ _ => (7 : ℝ≥0)⁻¹) := by
  have h := realizesWithin_sigmaZK_const (R := schnorr7Rel) schnorr7 schnorr7Commit schnorr7Sim
    (schnorr7GroupCommit_realized 1) (schnorr7GroupCommit_bounded 1) (schnorr7GroupSim_bounded 1)
    schnorr_specialSoundness schnorr_specialHVZK (schnorr7GroupSim_eval 1)
  simpa [ZMod.card] using h

/-- Asymptotic UC realization of `fzkMembership schnorr7Rel` via `(κ + 1)`-fold parallel repetition
of `schnorr7` in the `fcomVal`-hybrid model. -/
theorem realizes_schnorr7_repeated :
    Realizes (sigmaZKProtocol (listRepetitionParams schnorr7Rel schnorr7 schnorr7Commit))
      (fzkMembership schnorr7Rel) :=
  realizes_sigmaZK_listRepetition (R := schnorr7Rel) schnorr7 (by simp [ZMod.card])
    schnorr7Commit schnorr7Sim (schnorr7GroupCommit_realized 1) (schnorr7GroupCommit_bounded 1)
    (schnorr7GroupSim_bounded 1) schnorr_specialSoundness schnorr_specialHVZK
    (schnorr7GroupSim_eval 1)

/-- UC composition instantiation: replacing `fcomVal 1 (List (ZMod 7))` in the parallel-repeated
Schnorr protocol by any protocol `π` realizing `fcomVal 1 (List (ZMod 7))` realizes
`fzkMembership schnorr7Rel`. -/
theorem realizes_compose_schnorr7_repeated {NQ NR : Type}
    {π : Protocol 2 (ValComInput (List (ZMod 7))) (ValComOutput (List (ZMod 7))) NQ NR}
    (hπ : Realizes π (fcomVal 1 (List (ZMod 7)))) :
    Realizes (UC.compose (sigmaZKHybrid (listRepetitionParams schnorr7Rel schnorr7 schnorr7Commit))
      π) (fzkMembership schnorr7Rel) :=
  Realizes.compose_trans
    (sigmaZKHybrid_polyBounded (listRepetitionParams schnorr7Rel schnorr7 schnorr7Commit)
      (pCom := Polynomial.X + 1) (pCh := Polynomial.X + 1)
      (fun κ w x => by
        simpa [listRepetitionParams, listRepetition, Polynomial.eval_add] using
          listRepetitionCommit_isQueryBounded schnorr7 (schnorr7GroupCommit_bounded 1) (κ + 1) w x)
      (fun κ => by
        simpa [listRepetitionParams, Polynomial.eval_add] using
          isCostBounded_replicate isQueryBounded_uniform_zmod7 (κ + 1)))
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
    schnorr7GroupCommit, schnorr7Rel, ValComState.stepRouted, ValComState.stepInput,
    ValComState.stepBackdoor, ValComState.applyOpen, ValComState.applyDeliverCommit,
    ValComState.applyDeliverOpen, ValComState.receiverView, ValComState.committed,
    Function.comp_def, smul_eq_mul, mul_one, PMF.map_bind, PMF.bind_const]

/-! ### 4. Non-surjective linear Schnorr regression over `ZMod 7 × ZMod 7` -/

/-- Generator `(1, 0)` spanning a proper 1-dimensional subspace of `ZMod 7 × ZMod 7`. -/
abbrev schnorr7ProdGen : ZMod 7 × ZMod 7 := (1, 0)

/-- Linear Schnorr Sigma protocol in `ZMod 7 × ZMod 7` with generator `(1, 0)`. -/
noncomputable abbrev schnorr7Prod :
    SigmaProtocol (ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7) (ZMod 7) :=
  schnorr (Function.Embedding.refl (ZMod 7)) schnorr7ProdGen

/-- Non-surjective relation proved by `schnorr7Prod`: `w • (1, 0) = x`. -/
def schnorr7ProdRel (w : ZMod 7) (x : ZMod 7 × ZMod 7) : Prop := w • schnorr7ProdGen = x

instance : DecidableRel schnorr7ProdRel := fun w x =>
  inferInstanceAs (Decidable (w • schnorr7ProdGen = x))

/-- Genuine negative statement: `(0, 1) : ZMod 7 × ZMod 7` has no witness under `schnorr7ProdRel`.
-/
theorem schnorr7ProdRel_not_mem : ¬ ∃ w : ZMod 7, schnorr7ProdRel w (0, 1) := by
  rintro ⟨w, hw⟩
  have h2 := congrArg Prod.snd hw
  simp [schnorr7ProdGen] at h2

/-- `fzkMembership schnorr7ProdRel` rejects `corruptProve (0, 1)` (outside the language) and
accepts `corruptProve (3, 0)` (in the language with witness `3`). -/
example :
    let s0 : ZKState (ZMod 7 × ZMod 7) := { corrupt0 := true }
    (((fzkMembership schnorr7ProdRel).onBackdoor (.corruptProve (0, 1))).run s0) = pure (none, s0) ∧
    (((fzkMembership schnorr7ProdRel).onBackdoor (.corruptProve (3, 0))).run s0) =
      pure (none, { corrupt0 := true, stmt := some (3, 0), delivered := false }) := by
  refine ⟨?_, ?_⟩
  · simp [fzkMembership, schnorr7ProdRel_not_mem, StateT.run]
  · have hmem : ∃ w : ZMod 7, schnorr7ProdRel w (3, 0) :=
      ⟨3, by simp [schnorr7ProdRel, schnorr7ProdGen]⟩
    simp [fzkMembership, hmem, StateT.run]

/-- Concrete single-round UC realization of `fzkMembership schnorr7ProdRel` on the non-surjective
`(ZMod 7) × (ZMod 7)` relation with advantage at most `1 / 7` (uniform challenge atom `1 / 7`). -/
theorem realizesWithin_schnorr7Prod :
    RealizesWithin
      (sigmaZKProtocol (constParams schnorr7ProdRel schnorr7Prod
        (schnorr7GroupCommit schnorr7ProdGen)))
      (fzkMembership schnorr7ProdRel) (compSimPoly (1 + Polynomial.C 1 + 2))
      (fun _ _ _ => (7 : ℝ≥0)⁻¹) := by
  have h := realizesWithin_sigmaZK_const (R := schnorr7ProdRel) schnorr7Prod
    (schnorr7GroupCommit schnorr7ProdGen) (schnorr7GroupSim schnorr7ProdGen)
    (schnorr7GroupCommit_realized schnorr7ProdGen) (schnorr7GroupCommit_bounded schnorr7ProdGen)
    (schnorr7GroupSim_bounded schnorr7ProdGen) schnorr_specialSoundness schnorr_specialHVZK
    (schnorr7GroupSim_eval schnorr7ProdGen)
  simpa [ZMod.card] using h

/-- Asymptotic UC realization of `fzkMembership schnorr7ProdRel` via `(κ + 1)`-fold parallel
repetition on the non-surjective `(ZMod 7) × (ZMod 7)` relation. -/
theorem realizes_schnorr7Prod_repeated :
    Realizes
      (sigmaZKProtocol (listRepetitionParams schnorr7ProdRel schnorr7Prod
        (schnorr7GroupCommit schnorr7ProdGen)))
      (fzkMembership schnorr7ProdRel) :=
  realizes_sigmaZK_listRepetition (R := schnorr7ProdRel) schnorr7Prod (by simp [ZMod.card])
    (schnorr7GroupCommit schnorr7ProdGen) (schnorr7GroupSim schnorr7ProdGen)
    (schnorr7GroupCommit_realized schnorr7ProdGen) (schnorr7GroupCommit_bounded schnorr7ProdGen)
    (schnorr7GroupSim_bounded schnorr7ProdGen) schnorr_specialSoundness schnorr_specialHVZK
    (schnorr7GroupSim_eval schnorr7ProdGen)

/-- Honest-run completeness instantiation for single-round `schnorr7Prod` on `((3, 0), 3)`. -/
theorem eval_exec_honest_schnorr7Prod (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (constParams schnorr7ProdRel schnorr7Prod
      (schnorr7GroupCommit schnorr7ProdGen))) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv (3, 0) 3) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv_const (R := schnorr7ProdRel) schnorr7Prod
    (schnorr7GroupCommit schnorr7ProdGen) (schnorr7GroupCommit_realized schnorr7ProdGen)
    schnorr_specialHVZK (by simp [schnorr7ProdRel, schnorr7ProdGen]) κ aux

/-- Honest-run completeness instantiation for parallel-repeated `schnorr7Prod` on `((3, 0), 3)`. -/
theorem eval_exec_honest_schnorr7Prod_repeated (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (listRepetitionParams schnorr7ProdRel schnorr7Prod
      (schnorr7GroupCommit schnorr7ProdGen))) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv (3, 0) 3) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv_listRepetition (R := schnorr7ProdRel) schnorr7Prod
    (schnorr7GroupCommit schnorr7ProdGen) (schnorr7GroupCommit_realized schnorr7ProdGen)
    schnorr_specialHVZK (by simp [schnorr7ProdRel, schnorr7ProdGen]) κ aux

end CslibFrontierTests.Crypto.UCSigmaZK
