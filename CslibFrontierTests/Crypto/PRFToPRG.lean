/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.Coins
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Label
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Label.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
import CslibFrontier.Crypto.Primitives.PRF.ToPRG

set_option linter.privateModule false

/-!
# Concrete and Boundary Tests for PRF Coins, Labels, Multi-Key, and PRF-to-PRG

Consolidates concrete evaluation and boundary witnesses for `PRF.Coins`, `PRF.Label`,
`PRF.MultiKey`, and `PRF.ToPRG`:
1. `padRequest` / `unpadRequest` (including full-width non-injectivity), `prfCoins`, `labelCodec`
   malformed tweak rejection, and `keyBlock` / poly-key out-of-range & wrong-length rejection.
2. Finite `PRF.toPRG` advantage `1 / 2`, necessity of distinct evaluation points (`0` vs `1 / 2`),
   word-level `prgFromPRF` evaluation, and necessity of `hlength` (`1` vs `0`).
-/

namespace CslibFrontierTests.Crypto.PRFToPRG

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. PRF coins, labels, and multi-key boundary checks -/

private def xorWordFamily (key query : List Bool) : List Bool := List.zipWith xor key query

example :
    padRequest 6 [true, false] = [true, false, true, false, false, false] ∧
    padRequest 4 [] = [true, false, false, false] ∧
    padRequest 4 [false] ≠ padRequest 4 [false, false] ∧
    padRequest 3 [false, false, false] = padRequest 3 [false, false, false, true] ∧
    unpadRequest (padRequest 6 [true, false]) = [true, false] ∧
    prfCoins xorWordFamily [true, true, false, false] [false] 3 = [true, false, false] ∧
    PRF.atLevel xorWordFamily 2 ![true, false] ![false, true] = ![true, true] ∧
    PRF.label (PRF.atLevel xorWordFamily 2) ![true, false] ![true] = (![true, true], false) ∧
    (labelCodec 1).decodeQuery ((), [true]) = some ![true] ∧
    (labelCodec 1).decodeQuery ((), [true, false]) = none ∧
    keyBlock 2 0 [true, false, false, true, true, true] = [true, false] ∧
    keyBlock 2 3 [true, false, false, true, true, true] = [] := by
  decide

private def checkReply (tweak expected : List Bool) : OracleDistinguisher := fun _ _ => do
  let reply ← ProbOracleComp.query ((), tweak)
  return reply == expected

example (g : BitString 1 → BitString 2 × Bool) :
    ((labelCodec 1).adapt (checkReply [true] [true, true, false] 1 [])).run
      (fun t => pure (PRF.label (PRF.atLevel xorWordFamily 2) ![true, false] t)) = pure true ∧
    ((labelCodec 1).adapt (checkReply [true, false] [] 1 [])).run (fun t => pure (g t)) =
      pure true := by
  exact ⟨rfl, by simp [checkReply, OracleCodec.functionOracle, labelCodec, OracleCodec.bitString]⟩

-- Out-of-range channels and wrong-length queries are rejected with `[]` in poly-key games.
example (family : List Bool → List Bool → List Bool) :
    let probe : OracleDistinguisher := fun _ _ => do
      let oob ← ProbOracleComp.query ((), encMultiKeyRequest (2, [true]))
      let short ← ProbOracleComp.query ((), encMultiKeyRequest (0, []))
      let long ← ProbOracleComp.query ((), encMultiKeyRequest (0, [true, false]))
      return oob.isEmpty && short.isEmpty && long.isEmpty
    ProbComp.eval (prfPolyMultiRealGame (fun _ => 1) (fun _ => 2) family probe 2) =
      PMF.pure true ∧
    ProbComp.eval (prfPolyMultiIdealGame (fun _ => 1) (fun _ => 2) (fun _ => 2) probe 2) =
      PMF.pure true := by
  constructor
  · simp only [prfPolyMultiRealGame, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, decodeMultiKeyRequest_encode, pure_bind, prfOracle]
    simp [PMF.map, Function.comp_def]
  · simp only [prfPolyMultiIdealGame, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, decodeMultiKeyRequest_encode, pure_bind, randomFunctionOracle]
    simp [PMF.map, Function.comp_def]

/-! ### 2. Finite PRF-to-PRG advantage and distinct-point / `hlength` boundaries -/

private def xor1 : Bool → Bool → Bool := fun k d => k != d
private def twoBools : Fin 2 ↪ Bool := ⟨fun i => i.val == 0, by decide⟩
private def eqTest : (Fin 2 → Bool) → ProbComp Bool := fun y => pure (y 0 == y 1)

private theorem real_xor1_eqTest :
    (PRF.toPRG xor1 twoBools).realExperiment (fun y => ProbComp.eval (eqTest y)) =
      PMF.pure false := by
  refine PMF.ext fun b => ?_
  simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map, eqTest,
    ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [tsum_fintype, Fintype.sum_bool]
  cases b
  · suffices (2 : ENNReal)⁻¹ + 2⁻¹ = 1 by simpa [PRF.toPRG, xor1, twoBools] using this
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (a := (2 : ENNReal)) (by simp) (by simp)
  · simp [PRF.toPRG, xor1, twoBools]

private theorem ideal_eqTest :
    PRG.Generator.idealExperiment (fun y : Fin 2 → Bool => ProbComp.eval (eqTest y)) true =
      (1 / 2 : ENNReal) := by
  simp only [PRG.Generator.idealExperiment, eqTest, ProbComp.eval_pure, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.reducePow, Nat.cast_ofNat]
  rw [tsum_fintype]
  have hu :
      (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  rw [hu]
  simp only [PMF.pure_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← two_mul]
  calc
    (2 : ENNReal) * (4 : ENNReal)⁻¹ = 2 * ((2 : ENNReal) * 2)⁻¹ := by norm_num
    _ = 2 * (2⁻¹ * 2⁻¹) := by rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp))]
    _ = (2 * 2⁻¹) * 2⁻¹ := by rw [mul_assoc]
    _ = 2⁻¹ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

example :
    (PRF.toPRG xor1 twoBools).advantage (fun y => ProbComp.eval (eqTest y)) = 1 / 2 ∧
      (PRF.advantage xor1 (PRF.prgReduction twoBools eqTest) : ℝ) = 1 / 2 := by
  have hreal :
      (PRF.toPRG xor1 twoBools).realExperiment (fun y => ProbComp.eval (eqTest y)) true = 0 := by
    rw [real_xor1_eqTest]
    simp
  have hadv :
      (PRF.toPRG xor1 twoBools).advantage (fun y => ProbComp.eval (eqTest y)) = 1 / 2 := by
    rw [PRG.Generator.advantage_eq_game]
    simp only [Game.advantage, Game.succProbability, hreal, ideal_eqTest,
      ENNReal.toNNReal_zero, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]
    norm_num
  exact ⟨hadv, by rw [← PRF.advantage_toPRG_eq xor1 twoBools eqTest, hadv]⟩

private def idealBoolPRF : BitString 2 → Bool → Bool := fun k d => k (if d then 1 else 0)
private def badDupPRG : PRG.Generator (BitString 2) (Fin 2 → Bool) where
  toFun k _ := idealBoolPRF k false

example :
    (PRF.toPRG idealBoolPRF twoBools).advantage (fun y => ProbComp.eval (eqTest y)) = 0 ∧
      badDupPRG.advantage (fun y => ProbComp.eval (eqTest y)) = 1 / 2 := by
  have hgoodReal :
      (PRF.toPRG idealBoolPRF twoBools).realExperiment (fun y => ProbComp.eval (eqTest y)) =
        PRG.Generator.idealExperiment (fun y => ProbComp.eval (eqTest y)) := by
    let equiv : BitString 2 ≃ (Fin 2 → Bool) :=
      { toFun := PRF.toPRG idealBoolPRF twoBools
        invFun := fun y i => y (if i = 0 then 1 else 0)
        left_inv := fun k => funext fun i => by fin_cases i <;> rfl
        right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
    simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist,
      PRG.Generator.idealExperiment]
    have hmap :
        (PMF.uniformOfFintype (BitString 2)).map (PRF.toPRG idealBoolPRF twoBools) =
          PMF.uniformOfFintype (Fin 2 → Bool) :=
      PMF.uniformOfFintype_map_equiv equiv
    rw [hmap]
  have hbadReal :
      badDupPRG.realExperiment (fun y => ProbComp.eval (eqTest y)) = PMF.pure true := by
    refine PMF.ext fun b => ?_
    simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map, eqTest,
      ProbComp.eval_pure, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.reducePow, Nat.cast_ofNat]
    rw [tsum_fintype]
    have hu :
        (Finset.univ : Finset (BitString 2)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    rw [hu]
    cases b
    · simp [badDupPRG, idealBoolPRF]
    · suffices (4 : ENNReal) * 4⁻¹ = 1 by simpa [badDupPRG, idealBoolPRF] using this
      exact ENNReal.mul_inv_cancel (a := (4 : ENNReal)) (by simp) (by simp)
  refine ⟨by rw [PRG.Generator.advantage_eq_game, hgoodReal]; simp, ?_⟩
  rw [PRG.Generator.advantage_eq_game, hbadReal]
  simp [Game.advantage, Game.succProbability, ideal_eqTest, ENNReal.toNNReal_ofNat, NNReal.dist_eq]
  norm_num

private def twoWordPts : ∀ n : ℕ, Fin 2 ↪ BitString (n + 1) := fun _ =>
  ⟨fun i => if i = 0 then (fun _ => false) else fun k => decide (k.val = 0), by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 : false = true := congrFun hij 0
      contradiction
    · have h0 : true = false := congrFun hij 0
      contradiction
    · rfl⟩

private def pt0 : ∀ _ : ℕ, Fin 1 ↪ BitString 0 := fun _ =>
  ⟨fun _ i => i.elim0, fun _ _ _ => Subsingleton.elim _ _⟩

private def isEmptyTest : Distinguisher := fun _ w => pure w.isEmpty

-- Concrete word evaluation and `hlength` necessity (`1` vs `0`).
example :
    prgFromPRF xorWordFamily (fun _ => 2) (fun n => n + 1) twoWordPts [true, false] =
      [true, false, false, false] ∧
    ProbComp.eval (prgRealGame (prgFromPRF (fun _ _ => []) (fun _ => 1) (fun _ => 0) pt0)
        isEmptyTest 0) true = 1 ∧
    ProbComp.eval (prfRealGame (fun _ => 0) (fun _ _ => [])
        (prgFromPRFReduction (fun _ => 1) (fun _ => 0) (fun _ => 1) pt0 isEmptyTest) 0)
        true = 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [prgRealGame, prgFromPRF, isEmptyTest, List.ofFn_succ]
  · have hrun (key : List Bool) :
        (prgFromPRFReduction (fun _ => 1) (fun _ => 0) (fun _ => 1) pt0 isEmptyTest 0 []).run
          (fun request => pure (prfOracle (fun _ _ => []) 0 key request.2)) = pure false := by
      simp [prgFromPRFReduction, PRF.prgReduction, ProbOracleComp.run_simulate,
        ProbOracleComp.run_map, ProbOracleComp.run_query, PRF.run_queryPoints, prfOracle,
        isEmptyTest, List.ofFn_succ]
    simp [prfRealGame, hrun]

/-! ### 3. Concrete label security, Garbling transfer, and 1-query refutations -/

example :
    (∀ (A : ProbOracleComp (fun _ : BitString 1 => BitString 2 × Bool) Bool),
      A.IsQueryBounded 3 → (ProbOracleComp.simulate PRF.labelQuery A).IsQueryBounded 6) ∧
    (∀ W q aux, (W 0 []).IsQueryBounded q → (labelReduction W 1 aux).IsQueryBounded (2 * q)) ∧
    PRF.advantage (PRF.label (PRF.atLevel xorWordFamily 1))
      ((labelCodec 0).adapt ((fun _ _ => pure false : OracleDistinguisher) 0 [])) = 0 ∧
    (∀ (A : PRF.Adversary (BitString 1) (BitString 2 × Bool)),
      A.IsQueryBounded 3 →
      PRF.advantage (PRF.label (id : (BitString 2 → BitString 2) → BitString 2 → BitString 2))
        A = 0) := by
  refine ⟨fun A hA => PRF.isQueryBounded_simulate_labelQuery A hA,
    fun W q aux hW => isQueryBounded_labelReduction W 1 q aux hW,
    PRF.label_zeroQueries_advantage_eq_zero xorWordFamily (fun _ _ => pure false) 0
      (OracleComp.IsCostBounded.pure false 0),
    fun A hA => PRF.advantage_label_eq_zero_of_isKWiseIndependentHash
      (Probability.isKWiseIndependentHash_id (X := BitString 2) (Y := BitString 2) 6) le_rfl hA⟩

example
    {Key : Type} [Fintype Key] [Nonempty Key]
    {n q k : ℕ} {ε : NNReal}
    (F : Key → BitString (n + 1) → BitString (n + 1))
    (hF : ∀ B : PRF.Adversary (BitString (n + 1)) (BitString (n + 1)),
      B.IsQueryBounded (2 * q) → PRF.advantage F B ≤ ε)
    (hK : Probability.IsKWiseIndependentHash k F) (hqk : 2 * q ≤ k)
    (A : PRF.Adversary (BitString n) (BitString (n + 1) × Bool)) (hA : A.IsQueryBounded q) :
    PRF.advantage (PRF.label F) A ≤ ε ∧ PRF.advantage (PRF.label F) A = 0 :=
  ⟨PRF.advantage_label_le_of_isQueryBounded F hF hA,
   PRF.advantage_label_eq_zero_of_isKWiseIndependentHash hK hqk hA⟩

example
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → NNReal}
    (hF : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (prfRealGame id family A m))
      (fun A m => ProbComp.eval (prfIdealGame id id A m))
      Game.WithinQueries ε)
    (W : OracleDistinguisher) (n q : ℕ) (hW : (W n []).IsQueryBounded q)
    {σ : Type} (B : ℕ → Garbling.PrvSimAdversary Garbling.ValidCircuit σ)
    (k wireCap gateCap : ℕ)
    (hP : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ gateCap)
    (hk : 8 * wireCap ≤ 2 ^ k) :
    PRF.advantage (PRF.label (PRF.atLevel family (n + 1))) ((labelCodec n).adapt (W n [])) ≤
      ε (n + 1) (2 * q) ∧
    ProbOracleComp.IsQueryBounded
      (Garbling.PointPermute.prvSimReduction family B (fun _ => wireCap) k [])
      (8 * gateCap) ∧
    ((labelCodec k).adapt (Garbling.PointPermute.prvSimReduction family B (fun _ => wireCap)
      k [])).IsQueryBounded (8 * gateCap) ∧
    (labelReduction (Garbling.PointPermute.prvSimReduction family B (fun _ => wireCap))
      (k + 1) []).IsQueryBounded (16 * gateCap) ∧
    Garbling.prvSimAdvantage (Garbling.PointPermute.scheme family)
        Garbling.phiTopo k (Garbling.PointPermute.simWord family k) (B k) =
      dyadicSize wireCap *
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (labelReduction (Garbling.PointPermute.prvSimReduction family B (fun _ => wireCap)))
            (k + 1)))
          (ProbComp.eval (prfIdealGame id id
            (labelReduction (Garbling.PointPermute.prvSimReduction family B (fun _ => wireCap)))
            (k + 1))) :=
  ⟨PRF.advantage_label_atLevel_le_of_withinQueries hlength hF hW,
   Garbling.PointPermute.isQueryBounded_prvSimReduction_of_gateCap B (fun _ => wireCap) k
     gateCap hgate,
   Garbling.PointPermute.isQueryBounded_adapt_prvSimReduction_of_gateCap family B
     (fun _ => wireCap) k gateCap hgate,
   Garbling.PointPermute.isQueryBounded_labelReduction_prvSimReduction_of_gateCap family B
     (fun _ => wireCap) k gateCap hgate,
   Garbling.PointPermute.prvSimAdvantage_simWord_eq_dyadicSize_mul_prfAdvantage
     family hlength B k wireCap hP hk⟩

example
    {σ : Type} (family : List Bool → List Bool → List Bool)
    (B : ℕ → Garbling.PrvSimAdversary Garbling.ValidCircuit σ) (k wireCap : ℕ)
    (hP : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.n + query.fn.val.q ≤ wireCap)
    (hgate : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → query.fn.val.q ≤ 0)
    (hk : 8 * wireCap ≤ 2 ^ k) :
    Garbling.prvSimAdvantage (Garbling.PointPermute.scheme family)
        Garbling.phiTopo k (Garbling.PointPermute.simWord family k) (B k) = 0 :=
  Garbling.PointPermute.prvSimAdvantage_simWord_eq_zero_of_gateCap_zero
    family B k wireCap hP hgate hk

example :
    (labelZeroTweakDist 0 []).IsQueryBounded 1 ∧
    IsOraclePPT (Operation := Unit) encBool labelZeroTweakDist ∧
    PRF.advantage
      (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) 1))
      ((labelCodec 0).adapt (labelZeroTweakDist 0 [])) = (3 / 4 : NNReal) ∧
    (¬ Game.IndistinguishableWithin
      (fun W m => ProbComp.eval (PRF.realExperiment
        (PRF.label (PRF.atLevel (fun key _ => List.replicate key.length false) (m + 1)))
        ((labelCodec m).adapt (W m []))))
      (fun W m => ProbComp.eval (PRF.idealExperiment ((labelCodec m).adapt (W m []))))
      Game.WithinQueries (fun _ _ => (1 / 2 : NNReal))) ∧
    (labelColourBitDist 0 []).IsQueryBounded 1 ∧
    IsOraclePPT (Operation := Unit) encBool labelColourBitDist ∧
    PRF.advantage
      (PRF.label (PRF.atLevel
        (fun key q => if q.headD false then List.replicate key.length false else key) 1))
      ((labelCodec 0).adapt (labelColourBitDist 0 [])) = (1 / 2 : NNReal) ∧
    (¬ Game.IndistinguishableWithin
      (fun W m => ProbComp.eval (PRF.realExperiment
        (PRF.label (PRF.atLevel
          (fun key q => if q.headD false then List.replicate key.length false else key) (m + 1)))
        ((labelCodec m).adapt (W m []))))
      (fun W m => ProbComp.eval (PRF.idealExperiment ((labelCodec m).adapt (W m []))))
      Game.WithinQueries (fun _ _ => (1 / 4 : NNReal))) := by
  refine ⟨isQueryBounded_labelZeroTweakDist 0 [], isOraclePPT_labelZeroTweakDist, ?_, ?_,
    isQueryBounded_labelColourBitDist 0 [], isOraclePPT_labelColourBitDist, ?_, ?_⟩
  · rw [advantage_labelZeroTweakDist_zeroFamily 0, ← NNReal.coe_inj,
      NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  · refine not_label_indistinguishableWithin_zeroFamily (n := 0) (r := 1)
      (isQueryBounded_labelZeroTweakDist 0 []) ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  · exact advantage_labelColourBitDist_eq_half fun _ h => by simp [h]
  · exact not_label_indistinguishableWithin_colourBit (n := 0) (r := 1)
      (fun _ h => by simp [h]) (isQueryBounded_labelColourBitDist 0 []) (by norm_num)

end CslibFrontierTests.Crypto.PRFToPRG
