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

Exercises the concrete bounds and concrete-to-asymptotic recovery theorems in
`CslibFrontier/Crypto/Computational/ElGamal/Concrete.lean` and
`CslibFrontier/Crypto/Computational/Encryption/CTRMode/Concrete.lean`, together with negative
non-vacuity witnesses for `PrimeOrderGroupFamily.DDHWithin` and `PRFWithin`.

## Main results

* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.not_ddhWithin_const`: negative non-vacuity witness
  for `PrimeOrderGroupFamily.DDHWithin`.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.not_prfWithin_zeroFamily`: negative non-vacuity
  witness for `PRFWithin`.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_scalar_bound_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_concrete_to_indcpa`: concrete `(t, ε)`
  instantiation and concrete-to-asymptotic `INDCPA` recovery for ElGamal.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrBlock_concrete_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_withinTimeAndQueries_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_concrete_to_indcpa`: concrete `(K, ε)` and
  `(t, q, ε)` instantiations plus concrete-to-asymptotic `SymmetricINDCPAOn` recovery for CTR
  mode.
-/

namespace CslibFrontierTests.Crypto.ConcreteElGamalCTR

open Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Non-Vacuity Negative Witnesses -/

/-- Negative non-vacuity witness for `PrimeOrderGroupFamily.DDHWithin`: no concrete
`WithinDDHTime` bound whose polynomial schedules have negligible advantage can hold for a
deterministic constant group setup `fun _ => PMF.pure d`. -/
theorem not_ddhWithin_const {F : PrimeOrderGroupFamily} (d : F.Desc)
    {ε : ℕ → (ℕ → ℕ) → NNReal}
    (hneg : ∀ T, PolynomiallyBounded T → Negligible fun n => ε n T) :
    ¬ F.DDHWithin (fun _ => PMF.pure d) F.WithinDDHTime ε :=
  fun h => CslibFrontierTests.Crypto.PrimeOrderGroupFixture.not_ddh_const F d (h.ddh hneg)

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `DDHWithin` fails for a deterministic
constant group setup. -/
theorem not_ddhWithin_const_invTwoPow {F : PrimeOrderGroupFamily} (d : F.Desc) :
    ¬ F.DDHWithin (fun _ => PMF.pure d) F.WithinDDHTime (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_ddhWithin_const d (fun _ _ => negligible_inv_two_pow)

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

/-- Negative non-vacuity witness for `PRFWithin`: no concrete `(Game.WithinTimeAndQueries, ε)`
PRF bound whose polynomial `(T, Q)` schedules vanish asymptotically holds for `allFalseFamily`. -/
theorem not_prfWithin_zeroFamily {ε : ℕ → ℕ × ℕ → NNReal}
    (hneg : ∀ T Q, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    ¬ PRFWithin id id allFalseFamily (Game.WithinTimeAndQueries Encoding.encBool) ε := by
  intro hprf
  have hsec :
      Game.Indistinguishable
        (fun adversary n => (prfRealGame id allFalseFamily adversary n).eval)
        (fun adversary n => (prfIdealGame id id adversary n).eval)
        (IsOraclePPT Encoding.encBool) :=
    (hprf.pseudorandomFunction_of_timeAndQueryBounded hneg).secure
  have hadv : Negligible fun n =>
      Game.advantage
        (prfRealGame id allFalseFamily firstBitFalseOracle n).eval
        (prfIdealGame id id firstBitFalseOracle n).eval :=
    hsec firstBitFalseOracle firstBitFalseOracle_isOraclePPT
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hadv 0)) (1 / 4) (by norm_num)
  have hbig := hN (N + 1) (Nat.le_succ N)
  have hle :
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

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `PRFWithin` over
`Game.WithinTimeAndQueries Encoding.encBool` fails for `allFalseFamily`. -/
theorem not_prfWithin_zeroFamily_invTwoPow :
    ¬ PRFWithin id id allFalseFamily (Game.WithinTimeAndQueries Encoding.encBool)
      (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_prfWithin_zeroFamily (fun _ _ _ _ => negligible_inv_two_pow)

/-! ### Section 2: Concrete ElGamal `(t, ε)` Instantiations and Asymptotic Recovery -/

/-- Instantiates `DDHWithin.indcpaWithin_upTo_elGamalEncryptProb` with a concrete scalar
adversary DDH bound `ε n t := t^2 / 2^n` and evaluates the concrete ciphertext-length bound at
`(n = 128, t = 64)` and at zero time `t = 0`. -/
theorem elGamal_scalar_bound_128 {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (maxLen : ℕ → ℕ)
    (hddh : F.DDHWithin (fun n => PMF.pure (d n)) (F.WithinDDHTimeUpTo maxLen)
      (fun n t => (t : NNReal) ^ 2 / 2 ^ n))
    {Msg : Type} {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun x => match x with | (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hadmit : F.AdmitsGroupElements encodeMsg valid)
    (henc : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (Encoding.encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d_exp, 1 ≤ c ∧ 1 ≤ d_exp ∧
      ∀ adversary,
        Encryption.WithinElGamalTimeUpTo encMsg maxLen
          (PrimeOrderGroupFamily.elGamalGuessLenBound c d_exp maxLen) 128 64 adversary →
        Game.advantage
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary false 128).eval
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary true 128).eval ≤
          2 * ((PrimeOrderGroupFamily.elGamalDDHScalarBound c d_exp (maxLen 128) 64 : NNReal) ^ 2 /
            2 ^ 128) + 4 / 2 ^ 128 := by
  obtain ⟨c, d_exp, hc, hd, hgame⟩ :=
    hddh.indcpaWithin_upTo_elGamalEncryptProb hvalid hadmit henc
  exact ⟨c, d_exp, hc, hd, fun adversary hadv => hgame 128 64 adversary hadv⟩

/-- Concrete boundary check: at `t = 0` and security parameter `n`, the scalar ElGamal bound
simplifies to `2 * ε n (elGamalDDHScalarBound c d_exp (maxLen n) 0) + 4 / 2 ^ n`. -/
theorem elGamal_scalar_zero_time_bound {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (maxLen : ℕ → ℕ)
    (hddh : F.DDHWithin (fun n => PMF.pure (d n)) (F.WithinDDHTimeUpTo maxLen)
      (fun n _ => (2 ^ n : NNReal)⁻¹))
    {Msg : Type} {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun x => match x with | (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) Encoding.encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hadmit : F.AdmitsGroupElements encodeMsg valid)
    (henc : ComputableInPolyTime (fun p => encodeMsg p.1 p.2)
      (Encoding.encProd F.encDesc encMsg) Encoding.encBits) :
    ∃ c d_exp, 1 ≤ c ∧ 1 ≤ d_exp ∧
      ∀ n adversary,
        Encryption.WithinElGamalTimeUpTo encMsg maxLen
          (PrimeOrderGroupFamily.elGamalGuessLenBound c d_exp maxLen) n 0 adversary →
        Game.advantage
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary false n).eval
          (Encryption.gameOn valid (F.elGamalKeyGenProb d)
            (F.elGamalEncryptProb encodeMsg d) adversary true n).eval ≤
          6 / 2 ^ n := by
  obtain ⟨c, d_exp, hc, hd, hgame⟩ :=
    hddh.indcpaWithin_upTo_elGamalEncryptProb hvalid hadmit henc
  refine ⟨c, d_exp, hc, hd, fun n adversary hadv => ?_⟩
  have h := hgame n 0 adversary hadv
  have h6 : (2 * ((2 ^ n : NNReal)⁻¹) + 4 / 2 ^ n : NNReal) = 6 / 2 ^ n := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  exact h.trans_eq h6

private theorem negligible_poly_sq_div_two_pow {T : ℕ → ℕ} (hT : PolynomiallyBounded T) :
    Negligible fun n => (T n : NNReal) ^ 2 / 2 ^ n := by
  have hsq : PolynomiallyBounded (fun n => T n * T n) := hT.mul hT
  have hmul : Negligible fun n => ((T n * T n : ℕ) : NNReal) * (2 ^ n : NNReal)⁻¹ :=
    negligible_inv_two_pow.polynomiallyBounded_mul hsq
  simpa [sq, div_eq_mul_inv, Nat.cast_mul] using hmul

/-- Concrete-to-asymptotic ElGamal test: a `WithinDDHTime` assumption with quadratic-over-`2ⁿ`
advantage recovers `Encryption.INDCPA` for `elGamalEncryptProb F.encodeBit d`. -/
theorem elGamal_concrete_to_indcpa {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    {len : ℕ → ℕ} (hlen : PolynomiallyBounded len)
    (hddh : F.DDHWithin (fun n => PMF.pure (d n)) F.WithinDDHTime
      (fun n T => (T (len n) : NNReal) ^ 2 / 2 ^ n)) :
    Encryption.INDCPA (F.elGamalKeyGenProb d) (F.elGamalEncryptProb F.encodeBit d) := by
  refine hddh.indcpa_elGamalBitEncryptProb fun T hT => ?_
  exact negligible_poly_sq_div_two_pow (hT.comp hlen)

/-! ### Section 3: Concrete CTR Mode `(K, ε)` and `(t, q, ε)` Instantiations -/

/-- Instantiates block-mode CTR (`ctrCpaGame_ctrModCounter_indistinguishableWithin`) at
`n = 128`, `ℓ = 16`, `K = 1024`, checking the concrete birthday bound `2 * (1024^2 / 2^128)`. -/
theorem ctrBlock_concrete_128 {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → BitString 128 → BitString 128)
    {ε : ℕ → ℕ → NNReal}
    (hprf :
      Game.IndistinguishableWithin
        (fun (D : ℕ → List Bool → PRF.Adversary (BitString 128) (BitString 128)) k =>
          (PRF.realExperiment F (D k [])).eval)
        (fun D k => (PRF.idealExperiment (D k [])).eval)
        Game.WithinQueries ε)
    (adversary : BlockModeAdversary 128)
    (hcost : OracleComp.IsCostBounded (blockModeCost 16) adversary 1024) :
    (ctrCpaGame ctrModCounter F 16 false adversary).advantage
      (ctrCpaGame ctrModCounter F 16 true adversary) ≤
      2 * ε 128 1024 + 2 * ((1024 : NNReal) ^ 2 / 2 ^ 128) :=
  ctrCpaGame_ctrModCounter_indistinguishableWithin F (by norm_num) hprf 128 1024 adversary hcost

/-- Concrete random-function and zero-query boundary instantiations for block-mode CTR. -/
theorem ctrBlock_randomFunction_128 (adversary : BlockModeAdversary 128)
    (hcost : OracleComp.IsCostBounded (blockModeCost 16) adversary 1024) :
    (ctrCpaGame (@ctrModCounter 128) (fun f => f) 16 false adversary).advantage
      (ctrCpaGame (@ctrModCounter 128) (fun f => f) 16 true adversary) ≤
      2 * ((1024 : NNReal) ^ 2 / 2 ^ 128) :=
  ctrCpaGame_ctrModCounter_randomFunction_indistinguishableWithin (n := 128) (ℓ := 16)
    (by norm_num) 128 1024 adversary hcost

/-- Instantiates word-level concrete `(t, q)` CTR security under
`Game.WithinTimeAndQueries Encoding.encBool` at `n = 128`, `t = 1024`, `q = 16`, plus the zero-query
boundary (`q = 0` gives zero birthday collision loss). -/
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

/-- Zero-query boundary instantiation for `ctrWordCPAGame_advantage_le_of_withinTimeAndQueries`. -/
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

/-- Instantiates `PRFWithin.ctrWordCPAGame_advantage_le_of_isOraclePPT` and recovers asymptotic
`SymmetricINDCPAOn` from a concrete `(t + q)^2 / 2^n` `PRFWithin` bound over
`Game.WithinTimeAndQueries Encoding.encBool`. -/
theorem ctrWord_concrete_to_indcpa {family : List Bool → List Bool → List Bool}
    (hprf : PRFWithin id id family (Game.WithinTimeAndQueries Encoding.encBool)
      (fun n r => ((r.1 + r.2 : ℕ) : NNReal) ^ 2 / 2 ^ n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ctrWordEncrypt family) := by
  refine hprf.indcpa_ctrWordEncrypt_of_timeAndQueryBounded fun T Q hT hQ => ?_
  exact negligible_poly_sq_div_two_pow (hT.add hQ)

end CslibFrontierTests.Crypto.ConcreteElGamalCTR
