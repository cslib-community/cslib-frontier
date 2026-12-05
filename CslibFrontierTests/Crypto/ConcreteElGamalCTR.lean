/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.ElGamal.Concrete
import CslibFrontier.Crypto.Computational.Encryption.CTRMode.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PPT
import CslibFrontierTests.Crypto.AssumptionNonvacuity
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
  showing `PRFWithin` fails for `AssumptionNonvacuity.zeroFamily id` under any resource class
  admitting the explicit `1`-query uniform distinguisher `AssumptionNonvacuity.firstBitZero`.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_constFalse_withinDDHTime`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_bit_advantage_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_constFalse_bit_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.elGamal_caller_within_six_div_twoPow`: concrete
  ElGamal step-profile simulation, constant-adversary, and advantage bounds.
* `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrBlock_randomFunction_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_withinTimeAndQueries_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_firstBitZero_128`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_zero_queries`,
  `CslibFrontierTests.Crypto.ConcreteElGamalCTR.ctrWord_caller_within_128`: concrete `(K, ε)`,
  `(t, q)`, uniform-adversary, and caller-parameterized `(q, L)` CTR mode bounds.
-/

namespace CslibFrontierTests.Crypto.ConcreteElGamalCTR

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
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

/-- Negative non-vacuity witness for `PRFWithin`: no concrete `(Within, ε)` PRF bound for
`AssumptionNonvacuity.zeroFamily id` can hold against any resource predicate `Within` and schedule
`r` admitting the explicit `1`-query uniform `IsOraclePPT` distinguisher
`AssumptionNonvacuity.firstBitZero` (certified by `AssumptionNonvacuity.firstBitZero_isOraclePPT`)
with negligible error `ε n (r n)`. -/
theorem not_prfWithin_zeroFamily {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → NNReal}
    (r : ℕ → Resource) (hadmit : ∀ n, Within n (r n) AssumptionNonvacuity.firstBitZero)
    (hneg : Negligible fun n => ε n (r n)) :
    ¬ PRFWithin id id (AssumptionNonvacuity.zeroFamily id) Within ε := by
  intro hprf
  have hshift : Negligible fun n =>
      Game.advantage
        (prfRealGame id (AssumptionNonvacuity.zeroFamily id)
          AssumptionNonvacuity.firstBitZero (n + 1)).eval
        (prfIdealGame id id AssumptionNonvacuity.firstBitZero (n + 1)).eval :=
    (negligible_of_le hneg fun n =>
      hprf.secure n (r n) AssumptionNonvacuity.firstBitZero (hadmit n)).shift 1
  simp only [AssumptionNonvacuity.eval_prfRealGame_firstBitZero (outLen := id) Nat.succ_pos,
    AssumptionNonvacuity.eval_prfIdealGame_firstBitZero (outLen := id) Nat.succ_pos] at hshift
  refine not_negligible_const ?_ hshift
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- Explicit `2⁻ⁿ` non-vacuity instantiation showing `PRFWithin` fails for
`AssumptionNonvacuity.zeroFamily id` against any resource schedule admitting
`AssumptionNonvacuity.firstBitZero`. -/
theorem not_prfWithin_zeroFamily_invTwoPow {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} (r : ℕ → Resource)
    (hadmit : ∀ n, Within n (r n) AssumptionNonvacuity.firstBitZero) :
    ¬ PRFWithin id id (AssumptionNonvacuity.zeroFamily id) Within
      (fun n _ => (2 ^ n : NNReal)⁻¹) :=
  not_prfWithin_zeroFamily r hadmit negligible_inv_two_pow

/-! ### Section 2: Concrete ElGamal Step-Profile and Advantage Bounds -/

/-- Instantiates `advantage_elGamalEncryptProb_le` for bit ElGamal (`F.encodeBit`) at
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
  F.advantage_elGamalEncryptProb_le (fun _ _ _ _ => true) F.encodeBit d adversary 128
    F.admitsGroupElements_encodeBit

private noncomputable def constFalseBitAdversary : Encryption.Adversary where
  choose := fun _ _ => pure ((false, true), [])
  guess := fun _ _ _ => pure false

private theorem constFalseBitAdversary_withinElGamalTime :
    ∃ T : (ℕ → ℕ) × (ℕ → ℕ),
      PolynomiallyBounded T.1 ∧ PolynomiallyBounded T.2 ∧
      Encryption.WithinElGamalTime Encoding.encBool T constFalseBitAdversary := by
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

/-- Instantiates `withinDDHTime_elGamalMsgToDDHDistinguisherWith` on the concrete adversary
`constFalseBitAdversary`, showing its DDH reduction executes within `elGamalDDHTimeBound c d T`
for both challenge bits `bit`. -/
theorem elGamal_constFalse_withinDDHTime {F : PrimeOrderGroupFamily} :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∃ T : (ℕ → ℕ) × (ℕ → ℕ),
      PolynomiallyBounded T.1 ∧ PolynomiallyBounded T.2 ∧
      ∀ bit : Bool,
        F.WithinDDHTime (PrimeOrderGroupFamily.elGamalDDHTimeBound c d T)
          (F.elGamalMsgToDDHDistinguisherWith (fun _ _ _ _ _ => true) F.encodeBit
            constFalseBitAdversary bit) := by
  obtain ⟨c, d, hc, hd, hsim⟩ := F.withinDDHTime_elGamalMsgToDDHDistinguisherWith
    (encMsg := Encoding.encBool) (guard := fun _ _ _ _ _ => true) (by polytime)
    F.computableInPolyTime_encodeBit
  obtain ⟨T, hT1, hT2, hwithin⟩ := constFalseBitAdversary_withinElGamalTime
  exact ⟨c, d, hc, hd, T, hT1, hT2, fun bit => hsim constFalseBitAdversary T bit hwithin⟩

/-- Instantiates `elGamal_bit_advantage_128` and `WithinElGamalTime` on the concrete uniform PPT
adversary `constFalseBitAdversary` at `n = 128`: instantiated premises are
`adversary := constFalseBitAdversary`, `WithinElGamalTime` polynomial schedules `(T.1, T.2)`,
`n = 128`, and the `4 / 2 ^ 128` sampling loss; assumed parameters are `(F, d)`. -/
theorem elGamal_constFalse_bit_128 {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc) :
    (∃ T : (ℕ → ℕ) × (ℕ → ℕ), PolynomiallyBounded T.1 ∧ PolynomiallyBounded T.2 ∧
      Encryption.WithinElGamalTime Encoding.encBool T constFalseBitAdversary) ∧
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
theorem elGamal_caller_within_six_div_twoPow {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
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
on the explicit uniform `IsOraclePPT` distinguisher `AssumptionNonvacuity.firstBitZero` at
`n = 128`: instantiated premises are `adversary := AssumptionNonvacuity.firstBitZero`, its
polynomial time/query bounds `Game.WithinTimeAndQueries Encoding.encBool 128 (T 128 0, Q 128 0)
AssumptionNonvacuity.firstBitZero`, and the resulting birthday collision term; assumed premise is
PRF length preservation `hlen`. -/
theorem ctrWord_firstBitZero_128 {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    ∃ t q : ℕ,
      Game.WithinTimeAndQueries Encoding.encBool 128 (t, q) AssumptionNonvacuity.firstBitZero ∧
      Game.advantage
        (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
            AssumptionNonvacuity.firstBitZero false 128).eval
        (symmetricCPAGameOn blockPairValid BitString.sampleList (ctrWordEncrypt family)
            AssumptionNonvacuity.firstBitZero true 128).eval ≤
        Game.advantage
          (prfRealGame id family
            (ctrToPrfDistinguisher AssumptionNonvacuity.firstBitZero false) 128).eval
          (prfIdealGame id id
            (ctrToPrfDistinguisher AssumptionNonvacuity.firstBitZero false) 128).eval +
        Game.advantage
          (prfRealGame id family
            (ctrToPrfDistinguisher AssumptionNonvacuity.firstBitZero true) 128).eval
          (prfIdealGame id id
            (ctrToPrfDistinguisher AssumptionNonvacuity.firstBitZero true) 128).eval +
        2 * ((q : NNReal) * t) ^ 2 / 2 ^ 128 := by
  obtain ⟨T₀, Q₀, _, _, hcomp, hqueries⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp
      AssumptionNonvacuity.firstBitZero_isOraclePPT
  have hw : Game.WithinTimeAndQueries Encoding.encBool 128 (T₀ 128 0, Q₀ 128 0)
      AssumptionNonvacuity.firstBitZero :=
    ⟨Game.withinOracleTime_iff.mpr ⟨T₀, le_rfl, hcomp⟩, hqueries 128 []⟩
  exact ⟨T₀ 128 0, Q₀ 128 0, hw,
    ctrWordCPAGame_advantage_le_of_withinTimeAndQueries hlen AssumptionNonvacuity.firstBitZero hw⟩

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
