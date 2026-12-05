/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.ElGamal.Concrete
import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Concrete security and non-vacuity tests for ElGamal and CTR mode

Exercises the explicit TM step-simulation bounds, unconditional reducer-advantage inequalities, and
caller-parameterized concrete reduction transfers in
`CslibFrontier/Crypto/Computational/ElGamal/Concrete.lean` and
`CslibFrontier/Crypto/Computational/Encryption/CTRMode/Concrete.lean`, together with non-vacuity
witnesses for `PrimeOrderGroupFamily.DDHWithin` and `PRFWithin` against explicit uniform
distinguishers.

## Main results

* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.not_ddhWithin_const`: non-vacuity witness showing
  `PrimeOrderGroupFamily.DDHWithin` fails for a constant group setup under any resource class
  admitting the uniform PPT distinguisher `PrimeOrderGroupFixture.identityTest`.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.not_prfWithin_zeroFamily`: non-vacuity witness
  showing `PRFWithin` fails for `allFalseFamily` under any resource class admitting the explicit
  `1`-query uniform distinguisher `firstBitFalseOracle`.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_scalar_step_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_bit_advantage_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_constFalse_bit_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_caller_within_zero_bound`: concrete
  ElGamal step-budget, constant-adversary, and advantage bounds.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrBlock_randomFunction_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_withinTimeAndQueries_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_firstBitFalse_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_zero_queries`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_caller_within_128`: concrete `(K, ε)`,
  `(t, q)`, uniform-adversary, and caller-parameterized `(q, L)` CTR mode bounds.
-/

namespace CslibFrontierTests.Crypto.ConcreteElGamalCTR

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Non-Vacuity Negative Witnesses -/

/-- Negative non-vacuity witness for `PrimeOrderGroupFamily.DDHWithin`: no concrete `DDHWithin`
bound over a deterministic constant group setup `fun _ => PMF.pure d` can hold for any resource
predicate `Within` and schedule `r` admitting the uniform PPT distinguisher
`PrimeOrderGroupFixture.identityTest F` with negligible error `ε n (r n)`. -/
theorem not_ddhWithin_const {F : PrimeOrderGroupFamily} (d : F.Desc)
    {Resource : Type*} {Within : ℕ → Resource → F.DDHDistinguisher → Prop}
    {ε : ℕ → Resource → NNReal} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) (PrimeOrderGroupFixture.identityTest F))
    (hneg : Negligible fun n => ε n (r n)) :
    ¬ F.DDHWithin (fun _ => PMF.pure d) Within ε := by
  intro hDDH
  refine not_negligible_const (c := (F.order d : NNReal)⁻¹ - (F.order d : NNReal)⁻¹ ^ 2) ?_
    (negligible_of_le hneg fun n => ?_)
  · intro heq
    have hq1 : (1 : ℝ) < F.order d := by exact_mod_cast (F.prime_order d).one_lt
    have hinv_pos : (0 : ℝ) < ((F.order d : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt : ((F.order d : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hlt : ((F.order d : ℝ))⁻¹ ^ 2 < ((F.order d : ℝ))⁻¹ := by nlinarith
    have hle : ((F.order d : NNReal))⁻¹ ^ 2 ≤ ((F.order d : NNReal))⁻¹ := by
      exact_mod_cast hlt.le
    have hr : ((F.order d : ℝ))⁻¹ - ((F.order d : ℝ))⁻¹ ^ 2 = 0 := by
      have hc := congrArg (fun x : NNReal => (x : ℝ)) heq
      rw [NNReal.coe_sub hle, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast,
        NNReal.coe_zero] at hc
      exact hc
    linarith
  · have hadv := hDDH n (r n) (PrimeOrderGroupFixture.identityTest F) (hadmit n)
    rw [Game.advantage, PrimeOrderGroupFixture.succProbability_ddhRealGame_identityTest,
      PrimeOrderGroupFixture.succProbability_ddhRandomGame_identityTest, NNReal.nndist_eq] at hadv
    exact le_trans (le_max_left _ _) hadv

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `DDHWithin` fails for a deterministic constant
group setup against any resource schedule admitting `PrimeOrderGroupFixture.identityTest`. -/
theorem not_ddhWithin_const_invTwoPow {F : PrimeOrderGroupFamily} (d : F.Desc)
    {Resource : Type*} {Within : ℕ → Resource → F.DDHDistinguisher → Prop} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) (PrimeOrderGroupFixture.identityTest F)) :
    ¬ F.DDHWithin (fun _ => PMF.pure d) Within (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_ddhWithin_const d r hadmit negligible_inv_two_pow

private def allFalseFamily : List Bool → List Bool → List Bool :=
  fun _ query => List.replicate query.length false

private noncomputable def firstBitFalseOracle : OracleDistinguisher := fun n _ =>
  (fun y => decide (y.headD true = false)) <$>
    (List.take n <$> ProbOracleComp.query ((), List.replicate n false))

private theorem firstBitFalseOracle_isOraclePPT :
    IsOraclePPT Encoding.encBool firstBitFalseOracle := by
  unfold firstBitFalseOracle
  have hrep : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate p.1 false)
      (Encoding.encProd encUnary encBits) encBits := by
    fun_prop
  have hq : IsOraclePPTOn (Encoding.encProd encUnary encBits) encBits fun p : ℕ × List Bool =>
      List.take p.1 <$> ProbOracleComp.query ((), List.replicate p.1 false) :=
    IsOraclePPTOn.query_take () hrep (by fun_prop)
  exact hq.map (by fun_prop)

private theorem eval_prfRealGame_firstBitFalseOracle (n : ℕ) :
    (prfRealGame id allFalseFamily firstBitFalseOracle (n + 1)).eval = PMF.pure true := by
  ext b
  simp only [prfRealGame, firstBitFalseOracle, id_eq, ProbOracleComp.run_map, ProbComp.eval_bind,
    ProbComp.eval_map, ProbOracleComp.run_query, ProbComp.eval_pure, prfOracle, allFalseFamily,
    List.length_replicate, ↓reduceIte]
  rw [List.replicate_succ]
  simp

private theorem head_uniform_bitString (m : ℕ) :
    ((PMF.uniformOfFintype (BitString (m + 1))).map
      (fun v => decide (v 0 = false))) true = (1 / 2 : ENNReal) := by
  let hsplit : BitString (m + 1) ≃ Bool × BitString m :=
    { toFun := fun v => (v 0, fun i => v i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => funext (Fin.cases rfl fun _ => rfl)
      right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
  rw [PMF.map_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [tsum_fintype]
  have hsum :
      (∑ v : BitString (m + 1),
          if true = decide (v 0 = false) then ((2 ^ (m + 1) : ℕ) : ENNReal)⁻¹ else 0) =
        ∑ p : Bool × BitString m,
          if p.1 = false then ((2 ^ (m + 1) : ℕ) : ENNReal)⁻¹ else 0 := by
    refine Fintype.sum_equiv hsplit _ _ fun v => ?_
    cases h : v 0 <;> simp [hsplit, h]
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ite_eq_right (fun h => Bool.noConfusion h), ite_true, mul_zero, zero_add, pow_succ,
    ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero m (by norm_num))
      (ENNReal.pow_ne_top (by norm_num)), one_mul, one_div]

private theorem take_headD_list_ofFn {m : ℕ} (v : BitString (m + 1)) :
    ((List.ofFn v).take (m + 1)).headD true = v 0 := by
  rw [List.take_of_length_le (by simp), List.ofFn_succ]
  rfl

private theorem eval_prfIdealGame_firstBitFalseOracle (n : ℕ) :
    ((prfIdealGame id id firstBitFalseOracle (n + 1)).eval) true = (1 / 2 : ENNReal) := by
  rw [prfIdealGame_eq_lazy]
  dsimp only [id_eq]
  have hmap :
      PMF.map Prod.fst
          ((OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
                fun request => lazyRandomFunctionOracle (n + 1) (n + 1) request.2)
              (firstBitFalseOracle (n + 1) [])).run fun _ => none) =
        (PMF.uniformOfFintype (BitString (n + 1))).map (fun v => decide (v 0 = false)) := by
    dsimp only [firstBitFalseOracle, id_eq]
    rw [OracleComp.interpret_map, OracleComp.interpret_map]
    dsimp only [ProbOracleComp.query]
    rw [OracleComp.interpret_query, OracleComp.sumHandler_inr]
    dsimp only [lazyRandomFunctionOracle, randomFunctionQuery]
    simp only [List.length_replicate, ↓reduceIte]
    rw [OracleComp.interpret_map]
    dsimp only [ProbOracleComp.query]
    rw [OracleComp.interpret_query, OracleComp.sumHandler_inr]
    simp only [StateT.run_map]
    change PMF.map Prod.fst
      (PMF.map (fun p : List Bool × _ => (decide (p.1.headD true = false), p.2))
        (PMF.map (fun p : List Bool × _ => (List.take (n + 1) p.1, p.2))
          (PMF.map (fun p : BitString (n + 1) × _ => (List.ofFn p.1, p.2))
            (PMF.map (fun value =>
                (value, Function.update (fun _ => none)
                  (BitString.ofList (n + 1) (List.replicate (n + 1) false)) (some value)))
              (PMF.uniformOfFintype (BitString (n + 1))))))) = _
    simp only [PMF.map_comp, Function.comp_def, take_headD_list_ofFn]
  rw [hmap]
  exact head_uniform_bitString n

private theorem advantage_firstBitFalseOracle (n : ℕ) :
    (1 / 2 : NNReal) ≤
      Game.advantage
        (prfRealGame id allFalseFamily firstBitFalseOracle (n + 1)).eval
        (prfIdealGame id id firstBitFalseOracle (n + 1)).eval := by
  rw [Game.advantage]
  have hreal :
      Game.succProbability
        (prfRealGame id allFalseFamily firstBitFalseOracle (n + 1)).eval = 1 := by
    simp [Game.succProbability, eval_prfRealGame_firstBitFalseOracle]
  have hideal :
      Game.succProbability
        (prfIdealGame id id firstBitFalseOracle (n + 1)).eval = (1 / 2 : NNReal) := by
    rw [Game.succProbability, eval_prfIdealGame_firstBitFalseOracle, one_div,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  rw [hreal, hideal]
  change (1 / 2 : NNReal) ≤ nndist (1 : NNReal) (1 / 2)
  rw [NNReal.nndist_eq, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_max, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat, le_max_iff]
  left
  rw [NNReal.coe_sub (by norm_num)]
  norm_num

/-- Negative non-vacuity witness for `PRFWithin`: no concrete `(Within, ε)` PRF bound for
`allFalseFamily` can hold against any resource predicate `Within` and schedule `r` admitting the
explicit `1`-query uniform `IsOraclePPT` distinguisher `firstBitFalseOracle` (certified by
`firstBitFalseOracle_isOraclePPT`) with negligible error `ε n (r n)`. -/
theorem not_prfWithin_zeroFamily {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → NNReal}
    (r : ℕ → Resource) (hadmit : ∀ n, Within n (r n) firstBitFalseOracle)
    (hneg : Negligible fun n => ε n (r n)) :
    ¬ PRFWithin id id allFalseFamily Within ε := by
  intro hprf
  have hle : Negligible fun n =>
      Game.advantage
        (prfRealGame id allFalseFamily firstBitFalseOracle n).eval
        (prfIdealGame id id firstBitFalseOracle n).eval :=
    negligible_of_le hneg fun n => hprf.secure n (r n) firstBitFalseOracle (hadmit n)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hle 0)) (1 / 4) (by norm_num)
  have hbig := hN (N + 1) (Nat.le_succ N)
  have hsmall :
      (Game.advantage
          (prfRealGame id allFalseFamily firstBitFalseOracle (N + 1)).eval
          (prfIdealGame id id firstBitFalseOracle (N + 1)).eval : ℝ) < 1 / 4 := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hbig
    simp only [pow_zero, one_mul] at hbig
    exact hbig
  have hlow : (1 / 2 : ℝ) ≤
      Game.advantage
        (prfRealGame id allFalseFamily firstBitFalseOracle (N + 1)).eval
        (prfIdealGame id id firstBitFalseOracle (N + 1)).eval := by
    exact_mod_cast advantage_firstBitFalseOracle N
  linarith

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `PRFWithin` fails for `allFalseFamily`
against any resource schedule admitting `firstBitFalseOracle`. -/
theorem not_prfWithin_zeroFamily_invTwoPow {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) firstBitFalseOracle) :
    ¬ PRFWithin id id allFalseFamily Within (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_prfWithin_zeroFamily r hadmit negligible_inv_two_pow

/-! ### Section 2: Concrete ElGamal Step-Budget and Advantage Bounds -/

/-- Instantiates `withinDDHTimeUpTo_elGamalMsgToDDHDistinguisher` at `n = 128`, `t = 64`:
instantiated premises are `(n = 128, t = 64)`, the concrete `elGamalDDHScalarBound` /
`elGamalGuessLenBound` overhead maps, and `WithinElGamalTimeUpTo` -> `WithinDDHTimeUpTo` simulation;
assumed premises are `hvalid`, `henc`, `maxLen`, and the target adversary's scalar step budget. -/
theorem elGamal_scalar_step_128 {F : PrimeOrderGroupFamily} (maxLen : ℕ → ℕ)
    {Msg : Type} {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun x => match x with | (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (henc : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (Encoding.encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d_exp, 1 ≤ c ∧ 1 ≤ d_exp ∧
      ∀ (adversary : Encryption.AdversaryOf Msg) (bit : Bool),
        Encryption.WithinElGamalTimeUpTo encMsg maxLen
          (PrimeOrderGroupFamily.elGamalGuessLenBound c d_exp maxLen) 128 64 adversary →
        F.WithinDDHTimeUpTo maxLen 128
          (PrimeOrderGroupFamily.elGamalDDHScalarBound c d_exp (maxLen 128) 64)
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) := by
  obtain ⟨c, d_exp, hc, hd, hsim⟩ :=
    F.withinDDHTimeUpTo_elGamalMsgToDDHDistinguisher hvalid henc maxLen
  exact ⟨c, d_exp, hc, hd, fun adversary bit hA => hsim 128 64 adversary bit hA⟩

/-- Instantiates `advantage_elGamalEncryptProb_le_ideal` for bit ElGamal (`F.encodeBit`) at
`n = 128`: instantiated premises are `Msg := Bool`, `valid := fun _ _ _ _ => true`,
`encodeMsg := F.encodeBit` (discharged via `F.admitsGroupElements_encodeBit`), `n = 128`, and the
`4 / 2 ^ 128` modular-sampling error; assumed parameters are `(F, d, adversary)` with no unproved
hardness premise. -/
theorem elGamal_bit_advantage_128 {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.game (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
        adversary false 128).eval
      (Encryption.game (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
        adversary true 128).eval ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit adversary false) 128)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit adversary false) 128) +
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit adversary true) 128)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit adversary true) 128) +
      4 / 2 ^ 128 :=
  F.advantage_elGamalEncryptProb_le_ideal (fun _ _ _ _ => true) F.encodeBit d adversary 128
    F.admitsGroupElements_encodeBit

private noncomputable def constFalseBitAdversary : Encryption.Adversary where
  choose := fun _ _ => pure ((false, true), [])
  guess := fun _ _ _ => pure false

private theorem constFalseBitAdversary_withinElGamalTime :
    ∃ T : (ℕ → ℕ) × (ℕ → ℕ),
      PolynomiallyBounded T.1 ∧ PolynomiallyBounded T.2 ∧
      Encryption.WithinElGamalTime Encoding.encBool 0 T constFalseBitAdversary := by
  obtain ⟨k₁, S₁, hf₁, m₁, c₁, d₁, ho₁, hh₁⟩ := (ComputableInPolyTime.const
    (encOut := Encryption.encChoiceOut Encoding.encBool)
    (encIn := Encoding.encProd encUnary Encoding.encBits)
    (((false, true), []) : Encryption.ChoiceOut Bool)).isPPTOn.exists_halting_machine
  obtain ⟨k₂, S₂, hf₂, m₂, c₂, d₂, ho₂, hh₂⟩ := (ComputableInPolyTime.const
    (encOut := Encoding.encBool) (encIn := Encryption.encGuessInput)
    false).isPPTOn.exists_halting_machine
  refine ⟨(fun m => c₁ * (m + 1) ^ d₁, fun m => c₂ * (m + 1) ^ d₂),
    (PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁),
    (PolynomiallyBounded.const c₂).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₂),
    ⟨k₁, S₁, hf₁, m₁, fun a => ⟨ho₁ a, hh₁ _⟩⟩,
    ⟨k₂, S₂, hf₂, m₂, fun a => ⟨ho₂ a, hh₂ _⟩⟩⟩

/-- Instantiates `elGamal_bit_advantage_128` and `WithinElGamalTime` on the concrete uniform PPT
adversary `constFalseBitAdversary` at `n = 128`: instantiated premises are
`adversary := constFalseBitAdversary`, `WithinElGamalTime` polynomial schedules `(T.1, T.2)`,
`n = 128`, and the `4 / 2 ^ 128` sampling loss; assumed parameters are `(F, d)`. -/
theorem elGamal_constFalse_bit_128 {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc) :
    (∃ T : (ℕ → ℕ) × (ℕ → ℕ), PolynomiallyBounded T.1 ∧ PolynomiallyBounded T.2 ∧
      Encryption.WithinElGamalTime Encoding.encBool 0 T constFalseBitAdversary) ∧
    Game.advantage
      (Encryption.game (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
        constFalseBitAdversary false 128).eval
      (Encryption.game (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d)
        constFalseBitAdversary true 128).eval ≤
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit
            constFalseBitAdversary false) 128)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit
            constFalseBitAdversary false) 128) +
      Game.advantage
        (F.ddhRealGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit
            constFalseBitAdversary true) 128)
        (F.ddhRandomGame (fun n => PMF.pure (d n))
          (F.elGamalMsgToDDHDistinguisher (fun _ _ _ _ => true) F.encodeBit
            constFalseBitAdversary true) 128) +
      4 / 2 ^ 128 :=
  ⟨constFalseBitAdversary_withinElGamalTime, elGamal_bit_advantage_128 d constFalseBitAdversary⟩

/-- Instantiates `DDHWithin.indcpaWithin_elGamalEncryptProb_of_reduction_le` with concrete DDH error
`ε := fun n _ => (2 ^ n : NNReal)⁻¹`: instantiated premises are `ε` and the resulting `6 / 2 ^ n`
IND-CPA bound (`2 * (2 ^ n)⁻¹ + 4 / 2 ^ n`); assumed premises are `hadmit`, the caller's coherent
`DDHWithinPred` hardness assumption `hddh`, and reducer preservation `hwithin`. -/
theorem elGamal_caller_within_zero_bound {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    {DDHResource ElGamalResource : Type*} {Msg : Type}
    {DDHWithinPred : ℕ → DDHResource → F.DDHDistinguisher → Prop}
    {ElGamalWithinPred : ℕ → ElGamalResource → Encryption.AdversaryOf Msg → Prop}
    (mapRes : ℕ → ElGamalResource → DDHResource)
    (hddh : F.DDHWithin (fun n => PMF.pure (d n)) DDHWithinPred (fun n _ => (2 ^ n : NNReal)⁻¹))
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hadmit : F.AdmitsGroupElements encodeMsg valid)
    (hwithin : ∀ n r adversary (bit : Bool), ElGamalWithinPred n r adversary →
      DDHWithinPred n (mapRes n r)
        (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit)) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (Encryption.gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb encodeMsg d) adversary false n).eval)
      (fun adversary n =>
        (Encryption.gameOn valid (F.elGamalKeyGenProb d)
          (F.elGamalEncryptProb encodeMsg d) adversary true n).eval)
      ElGamalWithinPred fun n _ => 6 / 2 ^ n := by
  refine (hddh.indcpaWithin_elGamalEncryptProb_of_reduction_le mapRes hadmit hwithin).mono ?_
  intro n _
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring_nf
  rfl

/-! ### Section 3: Concrete CTR Mode `(K, ε)` and `(t, q)` Instantiations -/

/-- Information-theoretic concrete birthday instantiation for block-mode CTR at `n = 128`,
`ℓ = 16`, `K = 1024`: instantiated premises are `(ctrModCounter 128, n = 128, ℓ = 16, K = 1024)`,
`16 ≤ 2 ^ 128`, and the birthday bound `2 * (1024 ^ 2 / 2 ^ 128)`; assumed premise is the block
cost bound `hcost` on `adversary`. -/
theorem ctrBlock_randomFunction_128 (adversary : BlockModeAdversary 128)
    (hcost : OracleComp.IsCostBounded (blockModeCost 16) adversary 1024) :
    (ctrCpaGame (@ctrModCounter 128) (fun f => f) 16 false adversary).advantage
      (ctrCpaGame (@ctrModCounter 128) (fun f => f) 16 true adversary) ≤
      2 * ((1024 : NNReal) ^ 2 / 2 ^ 128) :=
  ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin (n := 128) (ℓ := 16)
    (by norm_num) 128 1024 adversary hcost

/-- Instantiates word-level concrete `(t, q)` CTR security under
`Game.WithinTimeAndQueries Encoding.encBool` at `n = 128`, `t = 1024`, `q = 16`: instantiated
premises are `(n = 128, t = 1024, q = 16)`, query-length bound `≤ 1024` derived from `hwithin`, and
the birthday term `2 * (16 * 1024) ^ 2 / 2 ^ 128`; assumed premises are PRF length preservation
`hlen` and target budget `hwithin`. -/
theorem ctrWord_withinTimeAndQueries_128 {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher)
    (hwithin : Game.WithinTimeAndQueries Encoding.encBool 128 (1024, 16) adversary) :
    Game.advantage
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary false 128).eval
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary true 128).eval ≤
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary false) 128).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary false) 128).eval +
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary true) 128).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary true) 128).eval +
      2 * ((16 : NNReal) * 1024) ^ 2 / 2 ^ 128 :=
  ctrWordCPAGame_advantage_le_of_withinTimeAndQueries hlen adversary hwithin

/-- Zero-query boundary instantiation (`q = 0`) for
`ctrWordCPAGame_advantage_le_of_withinTimeAndQueries`: instantiates `q = 0` to eliminate the
birthday collision loss while assuming `hlen` and `hwithin` on `adversary`. -/
theorem ctrWord_zero_queries {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) {n t : ℕ}
    (hwithin : Game.WithinTimeAndQueries Encoding.encBool n (t, 0) adversary) :
    Game.advantage
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary false n).eval
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary true n).eval ≤
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary false) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary false) n).eval +
      Game.advantage
        (prfRealGame id family (ctrToPrfDistinguisher adversary true) n).eval
        (prfIdealGame id id (ctrToPrfDistinguisher adversary true) n).eval := by
  simpa using ctrWordCPAGame_advantage_le_of_withinTimeAndQueries hlen adversary hwithin

/-- Concrete adversary instantiation of `ctrWordCPAGame_advantage_le_of_withinTimeAndQueries`
on the explicit uniform `IsOraclePPT` distinguisher `firstBitFalseOracle` at `n = 128`:
instantiated premises are `adversary := firstBitFalseOracle`, its polynomial time/query bounds
`Game.WithinTimeAndQueries Encoding.encBool 128 (T 128 0, Q 128 0) firstBitFalseOracle`, and the
resulting birthday collision term; assumed premise is PRF length preservation `hlen`. -/
theorem ctrWord_firstBitFalse_128 {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    ∃ t q : ℕ,
      Game.WithinTimeAndQueries Encoding.encBool 128 (t, q) firstBitFalseOracle ∧
      Game.advantage
        (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
            firstBitFalseOracle false 128).eval
        (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
            firstBitFalseOracle true 128).eval ≤
        Game.advantage
          (prfRealGame id family (ctrToPrfDistinguisher firstBitFalseOracle false) 128).eval
          (prfIdealGame id id (ctrToPrfDistinguisher firstBitFalseOracle false) 128).eval +
        Game.advantage
          (prfRealGame id family (ctrToPrfDistinguisher firstBitFalseOracle true) 128).eval
          (prfIdealGame id id (ctrToPrfDistinguisher firstBitFalseOracle true) 128).eval +
        2 * ((q : NNReal) * t) ^ 2 / 2 ^ 128 := by
  obtain ⟨T₀, Q₀, _, _, hcomp, hqueries⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp
      firstBitFalseOracle_isOraclePPT
  have hw : Game.WithinTimeAndQueries Encoding.encBool 128 (T₀ 128 0, Q₀ 128 0)
      firstBitFalseOracle :=
    ⟨Game.withinOracleTime_iff.mpr ⟨T₀, le_rfl, hcomp⟩, hqueries 128 []⟩
  exact ⟨T₀ 128 0, Q₀ 128 0, hw,
    ctrWordCPAGame_advantage_le_of_withinTimeAndQueries hlen firstBitFalseOracle hw⟩

/-- Instantiates `PRFWithin.ctrWordCPAGame_indistinguishableWithin_of_reduction_le` at `n = 128`,
`q = 16`, `L = 1024` with PRF error `ε_prf := fun n _ => (2 ^ n : NNReal)⁻¹`: instantiated
premises are the numerical parameters `(n = 128, q = 16, L = 1024)`, `ε_prf`, and the resulting
advantage bound `2 * (2 ^ 128 : NNReal)⁻¹ + 2 * ((16 : NNReal) * 1024) ^ 2 / 2 ^ 128`; assumed
premises are the caller's coherent `PRFWithin` instance `hprf`, adversary query/length bounds
`(hq, hL)`, and reducer preservation `hwithin`. -/
theorem ctrWord_caller_within_128 {PRFResource CPAResource : Type*}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → PRFResource → OracleDistinguisher → Prop}
    {CPAWithin : ℕ → CPAResource → OracleDistinguisher → Prop}
    (mapRes : ℕ → CPAResource → PRFResource)
    (hprf : PRFWithin id id family Within fun n _ => (2 ^ n : NNReal)⁻¹)
    (hq : ∀ n r adversary, CPAWithin n r adversary →
      ProbOracleComp.IsQueryBounded (adversary n []) 16)
    (hL : ∀ n r adversary, CPAWithin n r adversary →
      ProbOracleComp.QueriesSatisfy (fun request => request.2.length ≤ 1024) (adversary n []))
    (hwithin : ∀ n r adversary (b : Bool), CPAWithin n r adversary →
      Within n (mapRes n r) (ctrToPrfDistinguisher adversary b))
    (r : CPAResource) (adversary : OracleDistinguisher) (hA : CPAWithin 128 r adversary) :
    Game.advantage
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary false 128).eval
      (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
          adversary true 128).eval ≤
      2 * (2 ^ 128 : NNReal)⁻¹ + 2 * ((16 : NNReal) * 1024) ^ 2 / 2 ^ 128 :=
  hprf.ctrWordCPAGame_indistinguishableWithin_of_reduction_le mapRes (fun _ _ => 16)
    (fun _ _ => 1024) hq hL hwithin 128 r adversary hA

end CslibFrontierTests.Crypto.ConcreteElGamalCTR
