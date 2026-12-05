/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification.Concrete
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Concrete tests for `ZeroKnowledge.Amplification.Concrete`

Non-vacuity and sharpness sanity checks for `soundness_replicate_succWithin`,
`not_soundness_replicate_succWithin_of_reset_attack`, `GMW.gmwSeqVerifier_succWithin`,
`GMW.not_gmwVerifier_succWithin`, and `GMW.gmwSeqView_indistinguishableWithin_of_singlePRG`.
-/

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

private noncomputable def coinVerifier (_ : ℕ) (_ : Unit) : WordOracleComp Unit Bool :=
  (fun bs => bs.all id) <$> ProbOracleComp.sample (BitString.sampleList 1)

private theorem acceptProb_coinVerifier_eq (n : ℕ) (P : Prover Unit) :
    acceptProb (coinVerifier n ()) P = 1 / 2 := by
  have hsingle : BitString.uniformList 1 [true] = (1 / 2 : ℝ≥0∞) := by
    have hcard : (Finset.univ.filter fun f : Fin 1 → Bool =>
        List.ofFn f = [true]).card = 1 := by decide
    have h := BitString.uniformList_map_apply id 1 [true]
    simp only [PMF.map_id, id_eq, hcard, Nat.cast_one] at h
    norm_num at h
    rw [one_div]
    exact h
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

/-- Concrete `Game.SuccWithin` sequential repetition (`(1 / 2) ^ 3 = 1 / 8`) and sharpness via
`not_soundness_replicate_succWithin_of_reset_attack`. -/
theorem test_soundness_replicate_and_sharpness :
    Game.SuccWithin
      (soundnessGame (fun n x =>
        (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n x)) (fun _ => ()))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) ∧
    ¬ Game.SuccWithin
      (soundnessGame (fun n x =>
        (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n x)) (fun _ => ()))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 9) := by
  refine ⟨soundness_replicate_succWithin (fun _ => 3) (c := fun _ => 1 / 2)
    (fun n P => le_of_eq (by
      simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using acceptProb_coinVerifier_eq n P)), ?_⟩
  refine not_soundness_replicate_succWithin_of_reset_attack (k := fun _ => 3) (p := 1 / 2)
    (n := 0) (r := ()) (Prover.const []) ?_ ?_ trivial
    (NNReal.coe_lt_coe.mp (by norm_num))
  · intro b st' hmem
    simp only [Prover.run, coinVerifier, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨_, _, h⟩
    exact (Prod.ext_iff.mp h).2.symm
  · simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using le_of_eq (acceptProb_coinVerifier_eq 0 (Prover.const [])).symm

/-- Concrete `(1 / 3) ^ 3 = 1 / 27` soundness amplification of `GMW.gmwSeqVerifier` on
`unsatFormula`. -/
theorem test_gmwSeqVerifier_succWithin_unsat :
    Game.SuccWithin
      (soundnessGame (GMW.gmwSeqVerifier (fun s => List.replicate (3 * s.length + 1) false)
        (fun m => 3 * m + 1) id (fun _ => 3)) (fun _ => unsatFormula))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0) ^ 3) :=
  GMW.gmwSeqVerifier_succWithin (fun _ => List.length_replicate) (fun _ => le_rfl)
    id (fun _ => unsatFormula) (fun _ => unsatFormula_not_mem_ThreeSAT)

/-- Unamplified `1 / 8` and sequential `(1 / 8) ^ 2 = 1 / 64` cheating-prover sharpness attacks
against GMW on `unsatFormula`. -/
theorem test_gmw_cheat_sharpness_unsat :
    ¬ Game.SuccWithin
        (soundnessGame (GMW.gmwVerifier (fun s => List.replicate (3 * s.length + 1) false)
          (fun m => 3 * m + 1) id) (fun _ => unsatFormula))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 9) ∧
    ¬ Game.SuccWithin
        (soundnessGame (GMW.gmwSeqVerifier (fun s => List.replicate (3 * s.length + 1) false)
          (fun m => 3 * m + 1) id (fun _ => 2)) (fun _ => unsatFormula))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 65) :=
  ⟨GMW.not_gmwVerifier_succWithin (Within := fun _ (_ : Unit) _ => True)
      (generator := fun s => List.replicate (3 * s.length + 1) false)
      (length := fun m => 3 * m + 1) (ε := fun _ _ => 1 / 9)
      (fun _ => List.length_replicate) id (fun _ => unsatFormula)
      (n := 0) (r := ()) unsatFormula_width trivial (NNReal.coe_lt_coe.mp (by norm_num)),
    GMW.not_gmwSeqVerifier_succWithin (Within := fun _ (_ : Unit) _ => True)
      (generator := fun s => List.replicate (3 * s.length + 1) false)
      (length := fun m => 3 * m + 1) (k := fun _ => 2) (ε := fun _ _ => 1 / 65)
      (fun _ => List.length_replicate) id (fun _ => unsatFormula)
      (n := 0) (r := ()) unsatFormula_width trivial (NNReal.coe_lt_coe.mp (by norm_num))⟩

private def satFormula : CNF ℕ := [[(0, true), (1, false)]]

private theorem satFormula_verified : ThreeSAT.verifier (satFormula, [true, false]) = true := by
  decide

private noncomputable def dummyVstar : ℕ → CNF ℕ → List Bool → WordOracleComp Unit (List Bool) :=
  fun _ _ _ => pure []

private theorem isOraclePPTOn_dummyVstar :
    IsOraclePPTOn (encInstanceAuxInput encCNF) encBits
      (fun (n, x, aux) => dummyVstar n x aux) :=
  (ComputableInPolyTime.const []).isOraclePPTOn

/-- Non-vacuous finite instantiation of `GMW.gmwSeqView_indistinguishableWithin_of_singlePRG` on
`satFormula` (`totalLen satFormula = 36`). -/
theorem test_gmwSeqView_indistinguishableWithin_finite :
    Game.IndistinguishableWithin
      (fun (D : ZKDistinguisher (CNF ℕ)) n => distinguishingGame
        (zkRealView (GMW.gmwSeqProver (fun s => List.replicate (3 * s.length + 1) false)
          (n + 7) (3 * (n + 7) + 1) satFormula [true, false] (n + 1))
          (dummyVstar n satFormula []))
        (D n satFormula []))
      (fun (D : ZKDistinguisher (CNF ℕ)) n => distinguishingGame
        (ProbComp.eval (GMW.gmwSeqSimulator encCNF
          (fun s => List.replicate (3 * s.length + 1) false) (fun m => 3 * m + 1) id
          (fun n => n + 1) dummyVstar n satFormula []))
        (D n satFormula []))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (n + 1 : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize ((n + 1) * ((n + 1) * GMW.totalLen satFormula)) : ℝ≥0) * 1) := by
  have h := GMW.gmwSeqView_indistinguishableWithin_of_singlePRG
    (Resource := Unit) (TargetResource := Unit) (α := CNF ℕ) (enc := encCNF)
    (WithinZK := fun _ (_ : Unit) _ => True)
    (WithinPRG := fun _ (_ : Unit) _ => True)
    (mapRes := fun _ r => r)
    (fun s => List.replicate (3 * s.length + 1) false) (fun m => 3 * m + 1) id (fun n => n + 1)
    isOraclePPTOn_dummyVstar (a := fun _ => satFormula) (w := fun _ => [true, false])
    (z := fun _ => []) (fun _ => satFormula_verified) (δ := fun _ _ => 1)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => Game.advantage_le_one _ _)
  dsimp only [id_eq] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

end CslibFrontierTests.Crypto.ConcreteZkAmplification
