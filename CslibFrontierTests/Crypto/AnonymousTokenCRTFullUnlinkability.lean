/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTFullUnlinkability
-- `import all`: unfolds unexposed `multiProofZK*Game` and `simProofOracle` in the fixture check.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability

/-!
# Finite checks for additive divergence and the CRT batch simulation step

The tests evaluate a programming-failure example and instantiate the conditional composition for
an issuer with one pre-challenge and one challenge spend. The toy proof system is not FAEST.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenCRTFullUnlinkability

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open CRTDecoupling CRTFullUnlinkability CRTHazard Unlinkability
open Probability
open Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal NNReal Matrix

example :
    let real : Game := PMF.pure true
    let ideal : Game := uniformOfFintype Bool
    (real.succProbability : ℝ) ≤ 2 * (ideal.succProbability : ℝ) ∧
    (real.failProbability : ℝ) ≤ 2 * (ideal.failProbability : ℝ) ∧
    (Game.advantage real ideal : ℝ) = 1 / 2 :=
  multiplicative_two_has_constant_advantage

private noncomputable def idealWithProgrammingFailure : PMF (Option Bool) :=
  (uniformOfFintype Bool).map fun b => if b then some true else none

-- Negating the adversary does not turn the ideal failure into a successful test.
example :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ 1 / 2 := by
  have accept : idealWithProgrammingFailure.map (· == some true) = uniformOfFintype Bool := by
    rw [idealWithProgrammingFailure, PMF.map_comp]
    convert PMF.map_id (uniformOfFintype Bool) using 2
    funext b
    cases b <;> rfl
  have reject : idealWithProgrammingFailure.map (· == some false) = PMF.pure false := by
    rw [idealWithProgrammingFailure, PMF.map_comp]
    convert PMF.map_const (uniformOfFintype Bool) false using 2
    funext b
    cases b <;> rfl
  have h := advantage_le_of_multiplicative_comparisons (PMF.pure true) idealWithProgrammingFailure
    (ρ := 1) (ε := 1 / 2) le_rfl
    (by rw [accept]
        norm_num [Game.succProbability, uniformOfFintype_apply, ENNReal.toNNReal_ofNat])
    (by rw [reject]; norm_num [Game.failProbability, Game.succProbability])
  norm_num at h
  exact h

example : ∃ setup : G85Setup Unit (Fin 1 → ZMod 2) Unit Unit Unit 1 1 1 1,
    0 < Game.advantage (g8Game setup) (correctionOnlyBatchGame setup) :=
  correctionOnlyBatchGame_can_change_advantage

private noncomputable def toyCom : OpeningCommitment Unit (CommitMsg Bool Bool) Unit
    (Fin 1 → ZMod 2) where
  keyGen := pure ()
  openSample := ProbComp.uniform (Fin 1 → ZMod 2)
  eval _ _ _ := ()

private noncomputable def batch : G85Setup Unit Unit Bool Bool (Fin 4) 1 1 1 4 where
  Com := toyCom
  msgs _ j := ⟨j.val == 0, false, 3⟩
  ivGen _ j := pure j
  baseLabel _ _ _ := 0
  adv _ _ := ProbOracleComp.sample (ProbComp.uniform Bool)

private noncomputable def adaptiveBatch : G85Setup Unit Unit Bool Bool (Fin 4) 1 1 1 4 :=
  { batch with adv := fun _ tokens => do
      let t := tokens 0
      let first ← ProbOracleComp.query ⟨t.iv, 0, t.d⟩
      let second ← ProbOracleComp.query ⟨t.iv, 0, t.d + first⟩
      return decide (first = second) }

example : g85Game adaptiveBatch = g85SimulatorGame adaptiveBatch :=
  g85Game_eq_simulator adaptiveBatch

example :
    let x := (2 : ℝ) ^ 64 * 54069 / (2 : ℝ) ^ 128
    voleCommitHidingFactor (2 ^ 64) 54069 - 1 ≤ x + x ^ 2 := by
  have h := voleCommitHidingFactor_sub_one_le (2 ^ 64) 54069 (by norm_num)
  norm_num at h ⊢
  exact h

private def signer : Signature.Scheme Unit Unit Unit Unit where
  keyGen := pure ((), ())
  sign _ _ := pure ()
  verify _ _ _ := true

private def toyProof : ProverSystem Unit Unit Unit Bool Bool (Fin 1 → ZMod 2) Unit Bool where
  prove _ _ _ := pure true
  simulate _ _ := pure true

private def issuer : UnlinkAdversary Unit Unit Bool Unit Bool Bool Unit Bool 1 1 where
  init _ := pure ⟨(), false, 3, 2, false⟩
  issue _ _ proof _ _ := pure ⟨(), (), proof⟩
  choosePre _ s := pure ⟨s, 1, s⟩
  finalizePre _ s _ _ _ _ := pure ⟨1, (), s⟩
  chooseChallenge _ s := pure ⟨1, s⟩
  finalizeChallenge _ s _ _ _ proof := pure ⟨0, (), s && proof⟩
  guess s := pure s

private noncomputable def nfGen : ProbComp Bool := ProbComp.uniform Bool
private def tag (_ : Unit) (_ : ℕ) : Unit := ()

private lemma unlink_real (b : Bool) :
    unlinkabilityExperiment toyCom nfGen tag signer 8 toyProof issuer b = PMF.pure true := by
  cases b <;>
    simp [unlinkabilityExperiment, unlinkOracleProgram, issuer, toyCom, nfGen, tag, signer,
      toyProof, preLoopOracle, challengeLoopOracle, realProofOracle, validStatement,
      spendAdmissible, ProbOracleComp.run_bind, PMF.map, Function.comp_def, PMF.bind_const]

private lemma real_eq_fair :
    multiProofZKRealGame toyCom tag signer 8 toyProof
      (zkDistinguisher toyCom nfGen tag signer 8 issuer) = uniformOfFintype Bool := by
  have hrun (b : Bool) :
      ProbComp.eval ((unlinkOracleProgram toyCom nfGen tag signer 8 issuer true b ()).run
        (realProofOracle toyCom tag signer 8 toyProof ())) = PMF.pure true := by
    simpa [unlinkabilityExperiment, toyCom] using unlink_real b
  rw [multiProofZKRealGame, ProbComp.eval_bind, show toyCom.keyGen = pure () from rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  simp only [zkDistinguisher, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  simp_rw [hrun, PMF.pure_bind]
  change (uniformOfFintype Bool).map (fun b => decide (true = b)) = _
  convert PMF.map_id (uniformOfFintype Bool) using 2
  funext b
  cases b <;> rfl

private lemma sim_eq_real :
    multiProofZKSimGame toyCom tag signer 8 toyProof (zkDistinguisher toyCom nfGen tag signer 8
        issuer) =
      multiProofZKRealGame toyCom tag signer 8 toyProof (zkDistinguisher toyCom nfGen tag signer 8
        issuer) := by
  have oracle (ck : Unit) : simProofOracle toyCom tag signer 8 toyProof ck =
      realProofOracle toyCom tag signer 8 toyProof ck := by
    funext q
    simp [simProofOracle, realProofOracle, toyProof]
  simp_rw [multiProofZKSimGame, multiProofZKRealGame, oracle]

private lemma batch_g8_fair : g8Game batch = uniformOfFintype Bool := by
  simp [g8Game, batch, toyCom, PMF.bind_const]

private lemma batch_sim_fair : g85SimulatorGame batch = uniformOfFintype Bool := by
  simp [g85SimulatorGame, sampleDecoupledCRTBatch, batch, toyCom, PMF.bind_const]

private noncomputable def testHiding : ℝ :=
  Experiment.advantage
    (toyCom.toScheme.hidingExperiment (unlinkHidingReduction toyCom nfGen tag signer 8 toyProof
      issuer) false)
    (toyCom.toScheme.hidingExperiment (unlinkHidingReduction toyCom nfGen tag signer 8 toyProof
      issuer) true)

-- All endpoint-comparison premises hold with zero slack for these finite fixture games.
example :
    (Game.advantage (unlinkabilityExperiment toyCom nfGen tag signer 8 toyProof issuer false)
      (unlinkabilityExperiment toyCom nfGen tag signer 8 toyProof issuer true) : ℝ) ≤
      2 * (voleCommitHidingFactor 4 1 - 1 + crtDecouplingCost batch) + 8 * testHiding := by
  let post := (uniformOfFintype Bool).map some
  have post_true : post.map (· == some true) = uniformOfFintype Bool := by
    dsimp only [post]
    rw [PMF.map_comp]
    exact PMF.map_id _
  have post_false : post.map (· == some false) = (uniformOfFintype Bool).map Bool.not := by
    dsimp only [post]
    rw [PMF.map_comp]
    congr 1
  have hρ : 1 ≤ voleCommitHidingFactor 4 1 := by
    rw [voleCommitHidingFactor, Real.one_le_exp_iff]
    positivity
  have h := unlinkabilityExperiment_le_of_batch_comparisons batch nfGen tag signer 8 toyProof
    issuer 4 1 (uniformOfFintype Bool) post
    (εStart := 0) (εHide := 0) (εSetup := 0) (εFinish := 0)
    (by change (Game.advantage (multiProofZKRealGame toyCom tag signer 8 toyProof
          (zkDistinguisher toyCom nfGen tag signer 8 issuer)) _ : ℝ) ≤ 0
        rw [real_eq_fair, Game.advantage_self]; norm_num)
    (by rw [post_true, add_zero]; exact le_mul_of_one_le_left (by positivity) hρ)
    (by rw [post_false, Game.succProbability_not, add_zero]
        exact le_mul_of_one_le_left (by positivity) hρ)
    (by rw [post_true, batch_g8_fair, Game.advantage_self]; norm_num)
    (by rw [batch_sim_fair]
        change (Game.advantage _ (multiProofZKSimGame toyCom tag signer 8 toyProof
          (zkDistinguisher toyCom nfGen tag signer 8 issuer)) : ℝ) ≤ 0
        rw [sim_eq_real, real_eq_fair, Game.advantage_self]; norm_num)
  norm_num [batch, testHiding] at h ⊢
  exact h

-- This separate fixture uses honest masked CRT tables, not raw H5 values.
example :
    let sub := Function.Embedding.refl (Fin 1)
    let H : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
    let F : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    let r : Fin 1 → ZMod 2 := fun _ => 1
    let gReal : Game := (uniformOfFintype (H5Query Unit 1 1 → Fin 2 → ZMod 2)).bind fun h5 =>
      let table := honestCRTMaskTable () 0 r r (fun _ => false) F (0 : Fin 2 → Fin 1 → ZMod 2) h5
      let active := fun i : Fin 1 => h5 ⟨(), sub i, table.activeLabel (sub i)⟩
      ProbComp.eval ((crtPrefixTest sub H table active r).run fun q => pure (h5 q))
    let gSim : Game := (uniformOfFintype (Fin 2 → Fin 1 → ZMod 2)).bind fun masks =>
      (uniformOfFintype (Fin 1 → ZMod 2)).bind fun d =>
        (uniformOfFintype (H5Query Unit 1 1 → Fin 2 → ZMod 2)).bind fun h5 =>
          let table : CRTMaskTable Unit 1 1 2 := ⟨(), 0, d, masks⟩
          let active := fun i : Fin 1 => h5 ⟨(), sub i, 0⟩
          ProbComp.eval ((crtPrefixTest sub H table active r).run fun q => pure (h5 q))
    (3 / 4 : ℝ) ≤ Game.advantage gReal gSim := by
  intro sub H F r gReal gSim
  have hzero : H * F.submatrix sub id = 0 := by simp [H, F, sub]
  have hsurj : Function.Surjective H.mulVecLin := fun z => ⟨z, by simp [H]⟩
  have h := rFirst_breaks_witnessKnowingZK (nMask := 2) sub H F hzero hsurj () 0 r r
    (fun _ => false) 0
  norm_num at h
  exact h

end CslibFrontierTests.Crypto.AnonymousTokenCRTFullUnlinkability
