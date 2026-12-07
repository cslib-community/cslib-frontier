/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification.Concrete

/-!
# Concrete tests for `ZeroKnowledge.Amplification.Concrete`

Substantive finite checks exercising every public API family of
`CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification.Concrete` (all declarations
`private`; `0` exported declarations):
* `soundness_replicate_succWithin`, `soundness_replicate_succWithin_of_initInvariant`,
  `succWithin_acceptProb_negligible`, `ZKProof.succWithin`, and
  `ZKProof.negligibleSoundness_of_le_pow` on explicit ground constructions;
* `not_soundness_replicate_succWithin_of_reset_attack`, `GMW.gmwSeqVerifier_succWithin`,
  `GMW.not_gmwVerifier_succWithin`, `GMW.not_gmwSeqVerifier_succWithin` tightened to singleton
  cheating-prover resource classes;
* a non-trivial `< 1` instantiation `(7 / 8) ^ (n + 1)` (`δ := 0`, distinct `z` and `z'`) of
  `GMW.gmwSeqView_indistinguishableWithin_of_reduction_within`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteZkAmplification

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

private def unsatFormula : CNF ℕ := [[(0, true)], [(0, false)]]

private theorem unsatFormula_not_mem_ThreeSAT : unsatFormula ∉ ThreeSAT := by
  rintro ⟨_, ⟨assign, hsat⟩⟩
  have heval := (CNF.eval_eq_true_iff assign unsatFormula).mp hsat
  have h0 := heval [(0, true)] (by simp [unsatFormula])
  have h1 := heval [(0, false)] (by simp [unsatFormula])
  cases h : assign 0 <;> simp [Clause.eval, Literal.eval, h] at h0 h1

private theorem unsatFormula_width :
    (unsatFormula.all fun c => decide (c.length ≤ 3)) = true := by
  decide

private noncomputable def coinVerifier (_ : ℕ) : WordOracleComp Unit Bool :=
  (fun bs => bs.all id) <$> ProbOracleComp.sample (BitString.sampleList 1)

private theorem acceptProb_coinVerifier_eq (n : ℕ) (P : Prover Unit) :
    acceptProb (coinVerifier n) P = 1 / 2 := by
  have hsingle : BitString.uniformList 1 [true] = 1 / 2 := by
    have hcard : (Finset.univ.filter fun r : Fin 1 → Bool => List.ofFn r = [true]).card = 1 := by
      decide
    have h := BitString.uniformList_map_apply id 1 [true]
    simp only [PMF.map_id, id_eq, hcard, Nat.cast_one] at h
    simp [h]
  simp only [acceptProb, Prover.run, coinVerifier, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, PMF.map_comp, Function.comp_def,
    Prod.map_fst, PMF.map_apply]
  rw [tsum_eq_single [true] (fun bs hbs => by
    by_cases hmem : bs ∈ (BitString.uniformList 1).support
    · have hlen := BitString.length_of_mem_support_uniformList hmem
      rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at hlen
      cases b
      · simp
      · exact False.elim (hbs rfl)
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem])]
  simp [hsingle]

/-- Concrete `Game.SuccWithin` sequential repetition (`(1 / 2) ^ 3`), negligible verifier
acceptance recovery, and singleton cheating-prover refutation (`P = Prover.const []`). -/
private theorem test_soundness_replicate_and_sharpness :
    Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) ∧
    Negligible (fun n =>
      (acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (n + 1) (coinVerifier n))
        (Prover.const [])).toNNReal) ∧
    ¬ Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
      (fun _ (_ : Unit) P => P = Prover.const []) (fun _ _ => 1 / 9) := by
  have hrep3 :
      Game.SuccWithin
        (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) :=
    soundness_replicate_succWithin (fun _ => 3) (c := fun _ => 1 / 2) fun n P => le_of_eq (by
      simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using acceptProb_coinVerifier_eq n P)
  have hrepN :
      Game.SuccWithin
        (soundnessGame fun n =>
          (fun bs => bs.all id) <$> OracleComp.replicate (n + 1) (coinVerifier n))
        (fun _ (_ : Unit) _ => True) (fun n _ => (1 / 2 : ℝ≥0) ^ (n + 1)) :=
    soundness_replicate_succWithin (fun n => n + 1) (c := fun _ => 1 / 2) fun n P => le_of_eq (by
      simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using acceptProb_coinVerifier_eq n P)
  have hneg :
      Negligible fun n =>
        (acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (n + 1) (coinVerifier n))
          (Prover.const [])).toNNReal :=
    succWithin_acceptProb_negligible (fun _ => Prover.const []) (fun _ => ()) (fun _ => trivial)
      hrepN (negligible_pow_of_lt_one (by norm_num) Nat.le_succ)
  refine ⟨hrep3, hneg, not_soundness_replicate_succWithin_of_reset_attack (k := fun _ => 3)
    (p := 1 / 2) (n := 0) (r := ()) (Prover.const []) ?_ ?_ rfl
    (NNReal.coe_lt_coe.mp (by norm_num))⟩
  · intro st' hmem
    simp only [Prover.run, coinVerifier, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨_, _, h⟩
    exact (Prod.ext_iff.mp h).2.symm
  · simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using le_of_eq (acceptProb_coinVerifier_eq 0 (Prover.const [])).symm

/-- Non-trivial `WithinSingle` invariant instantiation of
`soundness_replicate_succWithin_of_initInvariant`. -/
private theorem test_soundness_replicate_of_initInvariant :
    Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
      (fun _ (_ : Unit) P => P = ⟨Bool, true, fun _ _ => PMF.pure ([], false)⟩)
      (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) := by
  refine soundness_replicate_succWithin_of_initInvariant
    (WithinSingle := fun _ (_ : Unit) P =>
      ∃ b : Bool, P = ⟨Bool, b, fun _ _ => PMF.pure ([], false)⟩)
    (fun _ => 3) (c := fun _ _ => 1 / 2)
    (fun _ _ P st ⟨_, hb⟩ _ => by subst hb; exact ⟨st, rfl⟩)
    (fun _ _ P h => ⟨true, h⟩) fun n _ P _ => by
      rw [succProbability_soundnessGame, acceptProb_coinVerifier_eq n P]
      simp only [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat, le_refl]

/-- Concrete ground `ZKProof` instance for `∅` with soundness `(1 / 3) ^ (n + 1)` for testing
`ZKProof.succWithin` and `ZKProof.negligibleSoundness_of_le_pow`. -/
private noncomputable def emptySeqZKProof :
    ZKProof encBits (∅ : Set (List Bool)) (fun n => (1 / 3 : ENNReal) ^ (n + 1)) where
  verifier _ _ := pure false
  prover _ _ _ :=
    { State := GMW.TwoRoundState
      init := .init
      respond := fun q s => PMF.pure (GMW.twoRoundStep (fun _ => []) (fun _ => []) q.2 s) }
  isWitness _ _ := false
  polyTime_isWitness := ComputableInPolyTime.const false
  mem_iff_exists_witness a := by simp
  isOraclePPT_verifier := (ComputableInPolyTime.const false).isOraclePPTOn
  interact _ _ _ prog :=
    Prod.fst <$> GMW.runTwoRound (fun _ => []) (fun _ => []) prog .init
  eval_interact _ _ _ prog :=
    (ProbComp.eval_map _ _).trans
      (congrArg (PMF.map Prod.fst)
        (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) prog .init))
  isPPT_interact {Vstar} hV := by
    let eAux := encProd encUnary (encProd encBits (encProd encBits encBits))
    have hrun := GMW.isPPTOn_runTwoRound hV
      (input := eAux)
      (prepare := fun p : ℕ × List Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2.2))
      (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
      ((ComputableInPolyTime.fst _ _).prod
        (((ComputableInPolyTime.snd _ _).fst').prod ((ComputableInPolyTime.snd _ _).snd').snd'))
      (ComputableInPolyTime.const []) (ComputableInPolyTime.const []) (ComputableInPolyTime.const 0)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact hrun.map (ComputableInPolyTime.fst _ _)
  complete _ _ _ hw := Bool.noConfusion hw
  sound _ _ _ P := by simp [acceptProb, Prover.run]
  zero_knowledge {_} _ :=
    ⟨fun _ _ _ => pure [], (ComputableInPolyTime.const []).isPPTOn,
      fun _ _ _ _ _ _ hw => Bool.noConfusion (hw 0)⟩

/-- Ground instantiation of `ZKProof.succWithin` and `ZKProof.negligibleSoundness_of_le_pow` on
`emptySeqZKProof`. -/
private theorem test_zkProof_succWithin :
    Game.SuccWithin (soundnessGame fun n => emptySeqZKProof.verifier n [])
      (fun _ (_ : Unit) _ => True) (fun n _ => (1 / 3 : ℝ≥0) ^ (n + 1)) ∧
      emptySeqZKProof.NegligibleSoundness := by
  refine ⟨?_, emptySeqZKProof.negligibleSoundness_of_le_pow (c := 1 / 3) (by norm_num)
    Nat.le_succ fun _ => by
      have hcoe : ((1 / 3 : ℝ≥0) : ENNReal) = 1 / 3 := by
        rw [show (1 / 3 : ℝ≥0) = (3 : ℝ≥0)⁻¹ from one_div 3,
          ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, ← one_div]
      rw [hcoe, Nat.succ_eq_add_one]⟩
  simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_one,
    ENNReal.toNNReal_ofNat] using
    emptySeqZKProof.succWithin (fun _ => ENNReal.pow_ne_top (by norm_num))
      (fun _ => []) (fun _ => by simp)

/-- Concrete `(1 / 3) ^ 3 = 1 / 27` GMW soundness and singleton-class `1 / 8` / `1 / 64`
cheating-prover sharpness attacks on `unsatFormula`. -/
private theorem test_gmw_succWithin_and_cheat_sharpness :
    let gen : List Bool → List Bool := fun s => List.replicate (3 * s.length + 1) false
    let len : ℕ → ℕ := fun m => 3 * m + 1
    let cheat : ℕ → Prover Unit := fun n =>
      GMW.gmwFixedChallengeCheatProver gen (n + 7) (len (n + 7)) unsatFormula
    Game.SuccWithin
      (soundnessGame fun n => GMW.gmwSeqVerifier gen len id (fun _ => 3) n unsatFormula)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0) ^ 3) ∧
    ¬ Game.SuccWithin
      (soundnessGame fun n => GMW.gmwVerifier gen len id n unsatFormula)
      (fun n (_ : Unit) P => P = cheat n) (fun _ _ => 1 / 9) ∧
    ¬ Game.SuccWithin
      (soundnessGame fun n => GMW.gmwSeqVerifier gen len id (fun _ => 2) n unsatFormula)
      (fun n (_ : Unit) P => P = cheat n) (fun _ _ => 1 / 65) := by
  intro gen len cheat
  refine ⟨GMW.gmwSeqVerifier_succWithin (fun _ => List.length_replicate) (fun _ => le_rfl)
      id (fun _ => unsatFormula) (fun _ => unsatFormula_not_mem_ThreeSAT),
    GMW.not_gmwVerifier_succWithin (Within := fun n (_ : Unit) P => P = cheat n)
      id (fun _ => unsatFormula) (n := 0) (r := ())
      (by simp [gen, len]) unsatFormula_width rfl (NNReal.coe_lt_coe.mp (by norm_num)),
    GMW.not_gmwSeqVerifier_succWithin (Within := fun n (_ : Unit) P => P = cheat n)
      (k := fun _ => 2) id (fun _ => unsatFormula) (n := 0) (r := ())
      (by simp [gen, len]) unsatFormula_width rfl (NNReal.coe_lt_coe.mp (by norm_num))⟩

private def satFormula : CNF ℕ := [[(0, true), (1, false)]]

private theorem satFormula_verified : ThreeSAT.verifier (satFormula, [true, false]) = true := by
  decide

private noncomputable def dummyVstar : ℕ → CNF ℕ → List Bool → WordOracleComp Unit (List Bool) :=
  fun _ _ _ => pure []

private theorem isOraclePPTOn_dummyVstar :
    IsOraclePPTOn (encInstanceAuxInput encCNF) encBits
      (fun (n, x, aux) => dummyVstar n x aux) :=
  (ComputableInPolyTime.const []).isOraclePPTOn

/-- Non-trivial `< 1` instantiation of `GMW.gmwSeqView_indistinguishableWithin_of_reduction_within`
on `satFormula` using `generator := id`, `length := id`, `k := fun _ => 1`, `δ := 0`, and
distinct auxiliary inputs `z := []`, `z' := [true]`, giving bound `(7 / 8 : ℝ≥0) ^ (n + 1) < 1`. -/
private theorem test_gmwSeqView_indistinguishableWithin_finite :
    Game.IndistinguishableWithin
      (fun (D : ZKDistinguisher (CNF ℕ)) n => distinguishingGame
        (zkRealView (GMW.gmwSeqProver id (n + 7) (n + 7) satFormula [true, false] 1)
          (dummyVstar n satFormula []))
        (D n satFormula [true]))
      (fun (D : ZKDistinguisher (CNF ℕ)) n => distinguishingGame
        (ProbComp.eval
          (GMW.gmwSeqSimulator encCNF id id id (fun _ => 1) dummyVstar n satFormula []))
        (D n satFormula [true]))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (7 / 8 : ℝ≥0) ^ (n + 1)) := by
  have h := GMW.gmwSeqView_indistinguishableWithin_of_reduction_within
    (Resource := Unit) (TargetResource := Unit) (α := CNF ℕ) (enc := encCNF)
    (WithinZK := fun _ (_ : Unit) _ => True) (WithinPRG := fun _ (_ : Unit) _ => True)
    (mapRes := fun _ r => r) id id id (fun _ => 1) isOraclePPTOn_dummyVstar
    (a := fun _ => satFormula) (w := fun _ => [true, false])
    (z := fun _ => []) (z' := fun _ => [true])
    (fun _ => satFormula_verified) (δ := fun _ _ => 0)
    (fun _ _ _ _ => trivial) fun n _ D _ => by
      simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_id, id_eq,
        Game.advantage_self, le_refl]
  simpa only [id_eq, Nat.cast_one, one_mul, mul_zero, add_zero] using h

end CslibFrontierTests.Crypto.ConcreteZkAmplification
