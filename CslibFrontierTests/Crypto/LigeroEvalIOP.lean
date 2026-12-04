/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroEvalIOP
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Finite-field witness tests for the prover-committed Ligero evaluation IOP and BCS knowledge

Exercises `CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroEvalIOP` via ordinary
`module` imports over `ZMod 17` (`d = 2, n = 4, m = 2, k = 2, e = 1, q = 3`, at the exact
unique-decoding boundary `2 * e + k = 4 = 2 ^ d`):

1. **Polynomial-matrix tensor reshaping and honest BCS ROM completeness**: verifies `polyToMatrix`
   / `matrixToPoly` round-trip and `ligeroEval_polyToMatrix` on `p(X) = 3 + 5 X + 2 X² + 7 X³` at
   `z = 4` (`p.eval 4 = 10`), exact query count `q + k = 5`, honest BCS ROM completeness
   (`rsLigeroPolyEvalBCS_honestROMGame_eq_pure_true`), and verifier Merkle budget `15`.
2. **Straight-line Berlekamp–Welch extraction and negative/boundary witnesses**:
   * Corrupting column `0` (`1 ≤ e = 1` error) of the round-`0` committed column oracle still
     extracts the exact polynomial `p` via `rsLigeroPolyExtract`.
   * Claiming the false evaluation `(4, 11)` on the honest commitment is rejected (`iopVerify =
     false`).
   * Corrupting `2 > e = 1` disjoint-row columns causes `berlekampWelchInterleaved` to return
     `none` (`rsLigeroPolyExtract = 0`), witnessing the tightness of `2 * e + k ≤ 2 ^ d`.
3. **Non-vacuous (`< 1`) adaptive two-channel BCS ROM straight-line knowledge soundness and
   soundness**: instantiates `rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness` and
   `rsCurveLigeroEvalBCS_romSoundness` (with concrete injective `encLigeroSym17` / `decLigeroSym17`
   and an explicit unsatisfiable query `⟨0, 0, 1⟩`), verifying the concrete bound is `< 1`.
4. **Same-root evaluation binding**: instantiates `rsLigeroPolyEval_binding_of_same_root` over
   `ZMod 17`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.LigeroEvalIOP

open Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.BCS
  Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal Polynomial

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def pts4_17 : Fin (2 ^ 2) → ZMod 17 := fun i => (i.val : ZMod 17)

lemma pts4_17_injective : Function.Injective pts4_17 := by
  decide

private def splitFalse : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | true :: rest =>
      let p := splitFalse rest
      (true :: p.1, p.2)

private lemma splitFalse_replicate_true (a b : ℕ) :
    splitFalse (List.replicate a true ++ false :: List.replicate b true) =
      (List.replicate a true, List.replicate b true) := by
  induction a with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, splitFalse, ih]

private def encPair17 (a b : ZMod 17) : List Bool :=
  List.replicate a.val true ++ false :: List.replicate b.val true

private def decPair17 (bs : List Bool) : ZMod 17 × ZMod 17 :=
  let sp := splitFalse bs
  ((sp.1.length : ZMod 17), (sp.2.length : ZMod 17))

private lemma decPair17_encPair17 (a b : ZMod 17) : decPair17 (encPair17 a b) = (a, b) := by
  simp only [decPair17, encPair17, splitFalse_replicate_true, List.length_replicate,
    ZMod.natCast_zmod_val]

def encLigeroSym17 : LigeroOracleSym (ZMod 17) 2 → List Bool
  | Sum.inl col => false :: encPair17 (col 0) (col 1)
  | Sum.inr p => true :: encPair17 p.1 p.2

def decLigeroSym17 : List Bool → LigeroOracleSym (ZMod 17) 2
  | false :: rest =>
      let p := decPair17 rest
      Sum.inl ![p.1, p.2]
  | true :: rest => Sum.inr (decPair17 rest)
  | [] => Sum.inr (0, 0)

lemma leftInverse_decLigeroSym17 : Function.LeftInverse decLigeroSym17 encLigeroSym17 := by
  intro sym
  rcases sym with col | ⟨a, b⟩
  · simp only [encLigeroSym17, decLigeroSym17, decPair17_encPair17]
    congr 1
    funext i
    fin_cases i <;> rfl
  · simp only [encLigeroSym17, decLigeroSym17, decPair17_encPair17]

/-! ### 1. Polynomial reshaping, query budget, and honest BCS ROM completeness -/

def testPolyU : Matrix (Fin 2) (Fin 2) (ZMod 17) := ![![3, 5], ![2, 7]]

noncomputable def testPoly : (ZMod 17)[X] := matrixToPoly testPolyU

theorem test_polyReshape_and_honestBCS :
    let hk : 2 ≤ 2 ^ 2 := by omega
    polyToMatrix 2 2 testPoly = testPolyU ∧
      testPoly.degree < (2 * 2 : ℕ) ∧
      testPoly.eval 4 = 10 ∧
      ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 10 ∧
      (∀ chals, ((rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3).queries (4, 10) chals).length = 5) ∧
      bcsHonestROMGame (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) encLigeroSym17
        (4, 10) testPoly 128 = PMF.pure true := by
  intro hk
  have hdeg : testPoly.degree < (2 * 2 : ℕ) := degree_matrixToPoly_lt testPolyU
  have heval_mat :
      ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 10 := by
    decide
  have heval : testPoly.eval 4 = 10 := by
    rw [testPoly, eval_matrixToPoly, heval_mat]
  refine ⟨polyToMatrix_matrixToPoly testPolyU, hdeg, heval, heval_mat,
    fun chals => length_rsLigeroPolyEvalIOP_queries 2 hk pts4_17 3 (ligeroPowWeights 2) (4, 10)
      chals,
    rsLigeroPolyEvalBCS_honestROMGame_eq_pure_true 2 hk pts4_17 3 (ligeroPowWeights 2)
      encLigeroSym17 ⟨hdeg, heval⟩ 128⟩

/-! ### 2. Straight-line extraction under `e = 1` corruption, false claim, and `e = 2` boundary -/

def corruptCol0Oracle : OracleTable 2 (LigeroOracleSym (ZMod 17) 2) :=
  fun j =>
    if j = 0 then Sum.inl ![0, 0]
    else Sum.inl fun i => (testPolyU * reedSolomonGenerator pts4_17 2) i j

theorem test_straightLineExtract_corruptCol0 :
    let hk : 2 ≤ 2 ^ 2 := by omega
    let dummyOracles : Fin 2 → OracleTable 2 (LigeroOracleSym (ZMod 17) 2) :=
      fun _ => corruptCol0Oracle
    rsLigeroPolyExtract pts4_17 1 2 (4, 10) dummyOracles = testPoly ∧
      (∀ chals,
        iopVerify (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (4, 11) chals
          (iopProverOracles (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (4, 10) testPoly chals) =
          false) := by
  intro hk dummyOracles
  refine ⟨?_, fun chals => ?_⟩
  · have hclaim :
        (⟨ligeroMatrixOfOracle corruptCol0Oracle,
          ligeroPolyRowWeights 2 2 4, ligeroPolyColWeights 2 4, 10⟩ :
          LigeroEvalClaim (ZMod 17) 2 2 4) ∈
        ligeroEvalProximityLang (reedSolomonGenerator pts4_17 2) 1 := by
      refine ⟨testPolyU, ?_, by decide⟩
      decide
    obtain ⟨P, hbw, _⟩ :=
      (mem_ligeroEvalProximityLang_reedSolomon_iff pts4_17_injective (by omega)).1 hclaim
    have hP_eq : Matrix.of (fun i (t : Fin 2) => (P i).coeff t.val) = testPolyU := by
      have hdeg := degree_lt_of_berlekampWelchInterleaved_eq_some hbw
      have hdist := hammingDist_le_of_berlekampWelchInterleaved_eq_some hbw
      have hdist_honest : hammingDist (Function.swap (ligeroMatrixOfOracle corruptCol0Oracle))
          (Function.swap (testPolyU * reedSolomonGenerator pts4_17 2)) ≤ 1 := by
        decide
      have hU_eq : Matrix.of (fun i (t : Fin 2) => (P i).coeff t.val) *
          reedSolomonGenerator pts4_17 2 = testPolyU * reedSolomonGenerator pts4_17 2 := by
        ext i j
        have hrow :
            (fun j' => (P i).eval (pts4_17 j')) =
              fun j' => (testPolyU * reedSolomonGenerator pts4_17 2) i j' := by
          refine eq_of_hammingDist_le_reedSolomon (e := 1) (f := fun j' => ligeroMatrixOfOracle
              corruptCol0Oracle i j') pts4_17_injective (by simp)
            (mem_reedSolomon.2 ⟨P i, hdeg i, rfl⟩)
            ((codeOfGenerator_reedSolomonGenerator pts4_17 2) ▸
              vecMul_mem_codeOfGenerator _ (testPolyU i)) ?_ ?_
          · exact le_trans (Finset.card_le_card fun j' hj' => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
              exact fun hEq => hj' (congrFun hEq i).symm) hdist
          · exact le_trans (Finset.card_le_card fun j' hj' => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
              exact fun hEq => hj' (congrFun hEq i)) hdist_honest
        have heval_i := congrFun hrow j
        have hp_coeff : (P i).eval (pts4_17 j) =
            ((fun t : Fin 2 => (P i).coeff t.val) ᵥ* reedSolomonGenerator pts4_17 2) j := by
          by_cases hp0 : P i = 0
          · simp [hp0, Matrix.vecMul, dotProduct]
          · have hlt : (P i).natDegree < 2 := (Polynomial.natDegree_lt_iff_degree_lt hp0).2 (hdeg i)
            rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
            simp only [Matrix.vecMul, dotProduct, reedSolomonGenerator_apply]
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct] using
          hp_coeff.symm.trans heval_i
      ext i t
      have hinj := vecMul_reedSolomonGenerator_injective (k := 2) pts4_17_injective (by omega)
      have hrow_eq : (fun t' : Fin 2 => (P i).coeff t'.val) ᵥ* reedSolomonGenerator pts4_17 2 =
          testPolyU i ᵥ* reedSolomonGenerator pts4_17 2 := funext fun j => by
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct] using
          congrFun (congrFun hU_eq i) j
      exact congrFun (hinj hrow_eq) t
    simp only [rsLigeroPolyExtract, rsLigeroEvalExtract, dummyOracles, hbw, hP_eq, testPoly]
  · rw [Bool.eq_false_iff]
    intro hver
    have hiff := (iopVerify_rsLigeroEvalIOP_eq_true_iff 2 hk pts4_17 3 (ligeroPowWeights 2)
      (ligeroPolyEvalQuery 2 2 (4, 11)) chals
      (iopProverOracles (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (4, 10) testPoly chals)).1 hver
    simp only [ligeroBatchEvalVerify, Bool.and_eq_true, decide_eq_true_eq] at hiff
    have hrep :
        (ligeroReplyOfOracle hk
          (iopProverOracles (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3)
            (4, 10) testPoly chals 1)).evalComb =
        ligeroRowComb (ligeroPolyRowWeights 2 2 4) testPolyU := by
      ext t
      have ht : t.val ≤ 1 := by omega
      simp [ligeroReplyOfOracle, iopProverOracles, rsCurveLigeroPolyEvalIOP, rsLigeroPolyEvalIOP,
        rsLigeroEvalIOP, ligeroPairOfSym, ht, testPoly, polyToMatrix_matrixToPoly,
        ligeroPolyEvalQuery]
    have hdot :
        ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 11 := by
      simpa only [ligeroEval, ligeroPolyEvalQuery, hrep] using hiff.1
    have hten :
        ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 10 := by
      decide
    have : (10 : ZMod 17) = 11 := hten.symm.trans hdot
    exact (by decide : (10 : ZMod 17) ≠ 11) this

def farOracle_17 : OracleTable 2 (LigeroOracleSym (ZMod 17) 2) :=
  fun j =>
    if j.val = 0 then Sum.inl ![1, 0]
    else if j.val = 1 then Sum.inl ![0, 1]
    else Sum.inl ![0, 0]

/-- Beyond unique decoding (`2 > e = 1` corrupted columns on disjoint rows):
`berlekampWelchInterleaved` returns `none` and `rsLigeroPolyExtract` returns `0`. -/
theorem test_beyondUniqueDecoding_extract_zero :
    berlekampWelchInterleaved pts4_17 1 2
        (Function.swap (ligeroMatrixOfOracle farOracle_17)) = none ∧
      rsLigeroPolyExtract pts4_17 1 2 (4, 10) (fun _ => farOracle_17) = 0 := by
  have hnone :
      berlekampWelchInterleaved pts4_17 1 2 (Function.swap (ligeroMatrixOfOracle farOracle_17)) =
        none := by
    rw [berlekampWelchInterleaved_eq_none_iff pts4_17_injective (by simp)]
    intro V hV
    by_contra hle
    have hle1 : hammingDist (Function.swap (ligeroMatrixOfOracle farOracle_17)) V ≤ 1 :=
      Nat.le_of_not_lt hle
    have hV0 : V = 0 := by
      funext j i
      have hrow : hammingDist (fun j' => ligeroMatrixOfOracle farOracle_17 i j')
          (fun j' => V j' i) ≤ 1 :=
        le_trans (Finset.card_le_card fun j' hj' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          exact fun hEq => hj' (congrFun hEq i)) hle1
      have hrow0 : hammingDist (fun j' => ligeroMatrixOfOracle farOracle_17 i j') 0 ≤ 1 := by
        fin_cases i <;> decide
      exact congrFun (eq_of_hammingDist_le_reedSolomon
        (f := fun j' => ligeroMatrixOfOracle farOracle_17 i j') pts4_17_injective (by simp)
        (mem_interleavedLinear.1 hV i) (Submodule.zero_mem _) hrow hrow0) j
    rw [hV0] at hle1
    have h2 : hammingDist (Function.swap (ligeroMatrixOfOracle farOracle_17)) 0 = 2 := by decide
    omega
  refine ⟨hnone, ?_⟩
  unfold rsLigeroPolyExtract rsLigeroEvalExtract
  rw [hnone]
  simp [matrixToPoly]

/-! ### 3. Non-vacuous (`< 1`) BCS ROM knowledge soundness and unsatisfiable-query soundness -/

theorem test_rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness_lt_one :
    let hk : 2 ≤ 2 ^ 2 := by omega
    let dummyPrf : BCSProof 2 (LigeroOracleSym (ZMod 17) 2) := ⟨fun _ => [], []⟩
    let P_cheat : OracleComp
        (BCSROMSpec (ZMod 17 × ZMod 17) (LigeroIOPChal (ZMod 17) 2 3))
        ((ZMod 17 × ZMod 17) × BCSProof 2 (LigeroOracleSym (ZMod 17) 2)) :=
      pure ((4, 11), dummyPrf)
    bcsKnowledgeSoundnessGame (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (ligeroPolyEvalRel 2 2)
        (rsLigeroPolyExtract pts4_17 1 2) encLigeroSym17 decLigeroSym17 (Sum.inr (0, 0))
        P_cheat 128 true ≤
      2 * (max (4 / 17) ((2 / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ))) ∧
    (2 * (max (4 / 17) ((2 / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ))) : ℝ≥0∞) < 1 := by
  intro hk dummyPrf P_cheat
  have hMT : IsCostBounded bcsMTCost P_cheat 0 := IsCostBounded.pure _ 0
  have hFS : IsCostBounded bcsFSCost P_cheat 0 := IsCostBounded.pure _ 0
  have hV : ∀ zy prf, (zy, prf) ∈ P_cheat.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) encLigeroSym17 zy prf) 0 := by
    intro zy prf hsupp
    change (zy, prf) = ((4, 11), dummyPrf) at hsupp
    rcases Prod.mk.inj hsupp with ⟨_, rfl⟩
    exact isCostBounded_bcsMTCost_bcsVerifyROM _ encLigeroSym17 zy dummyPrf
  have hb := rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness 2 (q := 3) (e := 1) hk
    pts4_17_injective (by omega) leftInverse_decLigeroSym17 (Sum.inr (0, 0)) 128 hMT hFS hV
  have hcard : Fintype.card (ZMod 17) = 17 := ZMod.card 17
  rw [hcard] at hb
  refine ⟨by norm_num at hb ⊢; exact hb, ?_⟩
  have hnn : (2 * (max ((4 : ℝ≥0) / 17) (((2 : ℝ≥0) / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ)))) < 1 := by
    have hle : (((2 : ℝ≥0) / 4) ^ 3) ≤ (4 : ℝ≥0) / 17 :=
      NNReal.coe_le_coe.1 (by norm_num)
    rw [max_eq_left hle]
    exact NNReal.coe_lt_coe.1 (by norm_num)
  simpa [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_max,
    ENNReal.coe_div (by norm_num : (17 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : ((17 * 64 : ℕ) : ℝ≥0) ≠ 0)] using ENNReal.coe_lt_coe.2 hnn

theorem test_rsCurveLigeroEvalBCS_unsatisfiable_soundness :
    let hk : 2 ≤ 2 ^ 2 := by omega
    let badQ : LigeroEvalQuery (ZMod 17) 2 2 := ⟨0, 0, 1⟩
    let dummyPrf : BCSProof 2 (LigeroOracleSym (ZMod 17) 2) := ⟨fun _ => [], []⟩
    let P_cheat : OracleComp
        (BCSROMSpec (LigeroEvalQuery (ZMod 17) 2 2) (LigeroIOPChal (ZMod 17) 2 3))
        (LigeroEvalQuery (ZMod 17) 2 2 × BCSProof 2 (LigeroOracleSym (ZMod 17) 2)) :=
      pure (badQ, dummyPrf)
    badQ ∉ {x | ∃ U, ligeroEvalRel x U} ∧
      bcsSoundnessGame (rsCurveLigeroEvalIOP 2 hk pts4_17 3) encLigeroSym17
          {x | ∃ U, ligeroEvalRel x U} P_cheat 128 true ≤
        2 * (max (4 / 17) ((2 / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ))) := by
  intro hk badQ dummyPrf P_cheat
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    simp only [ligeroEvalRel, ligeroEval, ligeroRowComb, badQ, Matrix.zero_vecMul,
      dotProduct_zero] at hU
    exact (by decide : (0 : ZMod 17) ≠ 1) hU
  · have hMT : IsCostBounded bcsMTCost P_cheat 0 := IsCostBounded.pure _ 0
    have hFS : IsCostBounded bcsFSCost P_cheat 0 := IsCostBounded.pure _ 0
    have hV : ∀ x prf, (x, prf) ∈ P_cheat.support →
        IsCostBounded bcsMTCost
          (bcsVerifyROM (rsCurveLigeroEvalIOP 2 hk pts4_17 3) encLigeroSym17 x prf) 0 := by
      intro x prf hsupp
      change (x, prf) = (badQ, dummyPrf) at hsupp
      rcases Prod.mk.inj hsupp with ⟨_, rfl⟩
      exact isCostBounded_bcsMTCost_bcsVerifyROM _ encLigeroSym17 x dummyPrf
    have hb := rsCurveLigeroEvalBCS_romSoundness 2 (q := 3) (e := 1) hk pts4_17_injective
      (by omega) leftInverse_decLigeroSym17 (Sum.inr (0, 0)) 128 hMT hFS hV
    have hcard : Fintype.card (ZMod 17) = 17 := ZMod.card 17
    rw [hcard] at hb
    norm_num at hb ⊢
    exact hb

/-! ### 4. Same-root trace evaluation binding check -/

example {H : List Bool → List Bool → List Bool} {key : List Bool}
    {hFS : (ZMod 17 × ZMod 17) → List (List Bool) → LigeroIOPChal (ZMod 17) 2 3}
    {tr_MT : List (List Bool × List Bool)} (hfree : TraceCollisionFree tr_MT)
    {z y₁ y₂ : ZMod 17} {prf₁ prf₂ : BCSProof 2 (LigeroOracleSym (ZMod 17) 2)}
    (hroot : prf₁.roots 0 = prf₂.roots 0)
    (hver₁ : bcsVerify (rsCurveLigeroPolyEvalIOP 2 (k := 2) (by omega) pts4_17 3) H key
      encLigeroSym17 hFS (z, y₁) prf₁ = true)
    (hver₂ : bcsVerify (rsCurveLigeroPolyEvalIOP 2 (k := 2) (by omega) pts4_17 3) H key
      encLigeroSym17 hFS (z, y₂) prf₂ = true)
    (hcov₁ : BCSOpeningsQueriedInTrace H key
      (rsCurveLigeroPolyEvalIOP 2 (k := 2) (by omega) pts4_17 3)
      encLigeroSym17 tr_MT (z, y₁) (bcsChallenge hFS (z, y₁) prf₁.roots) prf₁)
    (hcov₂ : BCSOpeningsQueriedInTrace H key
      (rsCurveLigeroPolyEvalIOP 2 (k := 2) (by omega) pts4_17 3)
      encLigeroSym17 tr_MT (z, y₂) (bcsChallenge hFS (z, y₂) prf₂.roots) prf₂)
    (hd₁ : rsLigeroEvalDoomed 2 (k := 2) (by omega) pts4_17 3 1 (ligeroPowWeights 2)
      (ligeroPolyEvalQuery 2 2 (z, y₁))
      (List.ofFn fun j : Fin 2 =>
        (bcsExtractOracles decLigeroSym17 (Sum.inr (0, 0)) tr_MT 2 prf₁.roots j,
         bcsChallenge hFS (z, y₁) prf₁.roots j)))
    (hd₂ : rsLigeroEvalDoomed 2 (k := 2) (by omega) pts4_17 3 1 (ligeroPowWeights 2)
      (ligeroPolyEvalQuery 2 2 (z, y₂))
      (List.ofFn fun j : Fin 2 =>
        (bcsExtractOracles decLigeroSym17 (Sum.inr (0, 0)) tr_MT 2 prf₂.roots j,
         bcsChallenge hFS (z, y₂) prf₂.roots j))) :
    y₁ = y₂ :=
  rsLigeroPolyEval_binding_of_same_root 2 (k := 2) (by omega) pts4_17_injective 3 1 (by omega)
    (ligeroPowWeights 2) leftInverse_decLigeroSym17 (Sum.inr (0, 0)) hfree hroot hver₁ hver₂
    hcov₁ hcov₂ hd₁ hd₂

end CslibFrontierTests.Crypto.LigeroEvalIOP
