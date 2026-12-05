/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.Crypto.Computational.CramerShoup.Concrete
import CslibFrontier.Crypto.Computational.GoldwasserMicali.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontierTests.Crypto.AssumptionNonvacuity
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture

/-!
# Concrete security tests for Cramer–Shoup, Paillier, and Goldwasser–Micali

Exercises the concrete bounds and concrete-to-asymptotic recovery theorems in
`CslibFrontier/Crypto/Computational/CramerShoup/Concrete.lean`,
`CslibFrontier/Crypto/Computational/Paillier/Concrete.lean`, and
`CslibFrontier/Crypto/Computational/GoldwasserMicali/Concrete.lean`, together with the explicit
overhead arithmetic of `CslibFrontier/Crypto/Computational/Encryption/StageTime.lean`.

## Main results

* `CslibFrontierTests.Crypto.ConcretePkeSuite.twoStageWrapperTime_one_one_zero`: the explicit
  wrapper overhead evaluated at small glue constants.
* `CslibFrontierTests.Crypto.ConcretePkeSuite.not_dcrWithin_const`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.not_qrWithin_const`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.not_ddhWithin_const`: negative non-vacuity witnesses:
  no negligible concrete premise holds for a fixed modulus or group.
* `CslibFrontierTests.Crypto.ConcretePkeSuite.paillier_trivial_premise`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.goldwasserMicali_trivial_premise`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.cramerShoup_trivial_premise`: positive non-vacuity
  witnesses: the concrete premises with error `1` always hold.
* `CslibFrontierTests.Crypto.ConcretePkeSuite.paillier_bound_128`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.goldwasserMicali_bound_128`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.cramerShoup_bound_128`: 128-bit instantiations.
* `CslibFrontierTests.Crypto.ConcretePkeSuite.cramerShoup_zero_queries`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.paillier_upTo_zero_budget`: boundary instantiations.
* `CslibFrontierTests.Crypto.ConcretePkeSuite.paillier_concrete_to_indcpaOn`,
  `CslibFrontierTests.Crypto.ConcretePkeSuite.goldwasserMicali_concrete_to_indcpa`:
  concrete-to-asymptotic recovery.
-/

namespace CslibFrontierTests.Crypto.ConcretePkeSuite

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Encryption
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Explicit overhead arithmetic -/

/-- The glue polynomial `2 * (3 + 1) ^ 1`. -/
theorem gluePoly_two_one_three : gluePoly 2 1 3 = 8 := rfl

/-- The step charge `2 * 3 + 3 + 4` of two identity-budget stages on a length-`3` input. -/
theorem seqTime_id_id_three : seqTime (fun m => m) (fun m => m) 3 = 13 := rfl

/-- The constant profile's envelope is the constant. -/
theorem stepEnvelope_const_five : stepEnvelope (fun _ => 5) 7 = 5 := stepEnvelope_const 5 7

/-- The explicit wrapper overhead with glue constants `(1, 1)` and zero adversary profiles on the
empty input: `2 * 7 + (2 * 16 + (2 * 55 + 56 + 4) + 4) + 4 = 224` steps. -/
theorem twoStageWrapperTime_one_one_zero :
    twoStageWrapperTime 1 1 (fun _ => 0, fun _ => 0) 0 = 224 := by
  simp only [twoStageWrapperTime, seqTime, callTime, gluePoly, stepEnvelope_const]
  norm_num

/-- The scalar input-length thresholds for glue constants `(1, 1)`, budget `0`, and length `0`. -/
theorem stage_lens_one_one_zero : stageChooseLen 1 1 0 = 1 ∧ stageGuessLen 1 1 0 0 = 17 := by
  simp only [stageChooseLen, stageGuessLen, callTime, gluePoly, stepEnvelope_const]
  decide

/-! ### Negative non-vacuity witnesses -/

/-- No concrete DCR bound against step profiles whose error is negligible along polynomial
profiles holds for a fixed balanced modulus. -/
theorem not_dcrWithin_const (d : BalancedModulus.Desc) {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    ¬ Game.IndistinguishableWithin (dcrRealGame fun _ => PMF.pure d)
      (dcrRandomGame fun _ => PMF.pure d) Paillier.WithinDCRTime ε := fun h =>
  AssumptionNonvacuity.not_dcr_const d (indistinguishable_of_withinStepProfile h hneg)

/-- No concrete QR bound against step profiles whose error is negligible along polynomial
profiles holds for a fixed modulus. -/
theorem not_qrWithin_const (d : ModulusDesc) {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    ¬ Game.IndistinguishableWithin (fun D n => qrRealGame (fun _ => PMF.pure d) D n)
      (fun D n => qrIdealGame (fun _ => PMF.pure d) D n) GoldwasserMicali.WithinQRTime ε :=
  fun h => AssumptionNonvacuity.not_quadraticResiduosityHard_const d
    (indistinguishable_of_withinStepProfile h hneg)

/-- No concrete DDH bound against step profiles whose error is negligible along polynomial
profiles holds for a fixed group. -/
theorem not_ddhWithin_const {F : PrimeOrderGroupFamily} (d : F.Desc) {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible fun n => ε n T) :
    ¬ Game.IndistinguishableWithin (F.ddhRealGame fun _ => PMF.pure d)
      (F.ddhRandomGame fun _ => PMF.pure d) F.WithinDDHProfile ε := fun h =>
  PrimeOrderGroupFixture.not_ddh_const F d (PrimeOrderGroupFamily.ddh_of_ddhWithin h hneg)

/-! ### Positive non-vacuity witnesses -/

/-- The concrete DCR premise with error `1` holds for every modulus law, so the concrete Paillier
theorem applies; it yields the trivial bound `2 + 10 / 2 ^ n`. -/
theorem paillier_trivial_premise {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt adversary false n))
      (fun adversary n => ProbComp.eval
        (gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt adversary true n))
      (WithinStageTime encNat) fun n _ => 2 * 1 + 10 / 2 ^ n := by
  obtain ⟨c, d, h⟩ := Paillier.indcpaWithin_paillier (ε := fun _ _ => 1) hsize
    fun _ _ _ _ => Game.advantage_le_one _ _
  exact h

/-- The concrete QR premise with error `1` holds for every modulus law, so the concrete
Goldwasser–Micali theorem applies. -/
theorem goldwasserMicali_trivial_premise {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval
        (game (GoldwasserMicali.textbookKeyGen gen) GoldwasserMicali.encrypt adversary false n))
      (fun adversary n => ProbComp.eval
        (game (GoldwasserMicali.textbookKeyGen gen) GoldwasserMicali.encrypt adversary true n))
      (WithinStageTime encBool) fun n _ => 2 * 1 + 12 / 2 ^ n := by
  obtain ⟨c, d, h⟩ := GoldwasserMicali.indcpaWithin_textbookGoldwasserMicali (ε := fun _ _ => 1)
    hsize fun _ _ _ _ => Game.advantage_le_one _ _
  exact h

/-- The concrete DDH and collision-resistance premises with error `1` hold for every setup law, so
the concrete Cramer–Shoup theorem applies. -/
theorem cramerShoup_trivial_premise (F : PrimeOrderGroupFamily) (hasAD : Bool) {Msg AD : Type}
    (encodeMsg : F.Desc × Msg → List Bool) (encodeAD : F.Desc × AD → List Bool)
    (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (isElem : F.Desc × List Bool → Bool)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hAD : ∀ p, hasAD = true ∨ encodeAD p = [])
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary false n)
      (fun adversary n =>
        F.cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem adversary true n)
      (F.WithinCramerShoupResources hasAD encodeMsg encodeAD setup H isElem)
      (PrimeOrderGroupFamily.cramerShoupConcreteError (fun _ _ => 1) (fun _ _ => 1) m) :=
  F.indcca2Within_cramerShoupMsgCCA2Game hasAD encodeMsg encodeAD setup H isElem hmem hAD hm0 hm
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ _ _ => Game.succProbability_le_one _)

/-! ### 128-bit instantiations -/

/-- If every step-profile DCR distinguisher has advantage at most `2⁻ⁿ`, then at `n = 128` every
step-profile adversary has Paillier IND-CPA advantage at most `12 / 2 ^ 128`. -/
theorem paillier_bound_128 {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRTime
      fun n _ => 1 / 2 ^ n) :
    ∀ (adversary : AdversaryOf ℕ) (T : (ℕ → ℕ) × (ℕ → ℕ)),
      WithinStageTime encNat 128 T adversary →
      Game.advantage (ProbComp.eval
          (gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt adversary false
            128))
        (ProbComp.eval
          (gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt adversary true
            128))
        ≤ 12 / 2 ^ 128 := by
  obtain ⟨c, d, h⟩ := Paillier.indcpaWithin_paillier hsize hDCR
  exact fun adversary T hA => (h 128 T adversary hA).trans_eq (by ring)

/-- If every step-profile QR distinguisher has advantage at most `2⁻ⁿ`, then at `n = 128` every
step-profile single-bit adversary has Goldwasser–Micali IND-CPA advantage at most
`14 / 2 ^ 128`. -/
theorem goldwasserMicali_bound_128 {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) GoldwasserMicali.WithinQRTime
      fun n _ => 1 / 2 ^ n) :
    ∀ (adversary : Adversary) (T : (ℕ → ℕ) × (ℕ → ℕ)),
      WithinStageTime encBool 128 T adversary →
      Game.advantage (ProbComp.eval
          (game (GoldwasserMicali.textbookKeyGen gen) GoldwasserMicali.encrypt adversary false 128))
        (ProbComp.eval
          (game (GoldwasserMicali.textbookKeyGen gen) GoldwasserMicali.encrypt adversary true 128))
        ≤ 14 / 2 ^ 128 := by
  obtain ⟨c, d, h⟩ := GoldwasserMicali.indcpaWithin_textbookGoldwasserMicali hsize hQR
  exact fun adversary T hA => (h 128 T adversary hA).trans_eq (by ring)

/-- A 128-bit Cramer–Shoup instantiation: with DDH and collision errors `2⁻ⁿ`, group order at
least `2 ^ 127`, and at most `2 ^ 30` decryption queries in each phase, the 1CCA advantage at
`n = 128` is at most `(46 + 2 ^ 33 + 4) / 2 ^ 128`, below `2⁻⁹⁴`. -/
theorem cramerShoup_bound_128 :
    PrimeOrderGroupFamily.cramerShoupConcreteError (fun n _ => 1 / 2 ^ n) (fun n _ => 1 / 2 ^ n)
        (fun _ => 2 ^ 127) 128 (fun _ => 0, fun _ => 0, 2 ^ 30, 2 ^ 30) ≤ 1 / 2 ^ 94 := by
  simp only [PrimeOrderGroupFamily.cramerShoupConcreteError]
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

/-- Boundary instantiation: without decryption queries the statistical term of the concrete
Cramer–Shoup error is `2 / m n`. -/
theorem cramerShoup_zero_queries (εD εC : ℕ → (ℕ → ℕ) → ℝ≥0) (m : ℕ → ℕ) (n : ℕ)
    (TD TC : ℕ → ℕ) :
    PrimeOrderGroupFamily.cramerShoupConcreteError εD εC m n (TD, TC, 0, 0) =
      2 * εD n TD + 2 * εC n TC + 2 / (m n : ℝ≥0) + 42 / 2 ^ n := by
  simp [PrimeOrderGroupFamily.cramerShoupConcreteError]

/-- Small-group check of the statistical term: in a group of order at least `11`, one decryption
query in each phase contributes `6 / 11`. -/
theorem cramerShoup_soundness_order_eleven :
    ((2 * 1 + 2 * 1 + 2 : ℕ) : ℝ≥0) / ((11 : ℕ) : ℝ≥0) = 6 / 11 := by
  norm_num

/-- Boundary instantiation of the scalar Paillier theorem at budget `t = 0`: the concrete error is
`2 * ε n (twoStageWrapperTime c d (fun _ => 0, fun _ => 0) (maxLen n)) + 10 / 2 ^ n`. -/
theorem paillier_upTo_zero_budget {gen : ℕ → ProbComp BalancedModulus.Desc} {maxLen : ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n))
      (fun n t D => WithinStepProfileUpTo encModulusChallengeInput encBool maxLen n t
        (fun x => D x.1 x.2)) ε) :
    ∃ c d : ℕ, ∀ (n : ℕ) (adversary : AdversaryOf ℕ),
      WithinStageTimeUpTo encNat (fun n _ => stageChooseLen c d (maxLen n))
        (fun n t => stageGuessLen c d t (maxLen n)) n 0 adversary →
      Game.advantage (ProbComp.eval
          (gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt adversary false n))
        (ProbComp.eval
          (gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt adversary true n))
        ≤ 2 * ε n (twoStageWrapperTime c d (fun _ => 0, fun _ => 0) (maxLen n)) + 10 / 2 ^ n := by
  obtain ⟨c, d, h⟩ := Paillier.indcpaWithin_upTo_paillier hsize hDCR
  exact ⟨c, d, fun n adversary hA => h n 0 adversary hA⟩

/-! ### Concrete-to-asymptotic recovery -/

/-- A concrete DCR bound `2⁻ⁿ` against step profiles gives asymptotic Paillier IND-CPA security. -/
theorem paillier_concrete_to_indcpaOn {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (gen n))
      (dcrRandomGame fun n => ProbComp.eval (gen n)) Paillier.WithinDCRTime
      fun n _ => 1 / 2 ^ n) :
    INDCPAOn Paillier.validMessages encNat (Paillier.keyGen gen) Paillier.encrypt :=
  Paillier.indcpaOn_paillier_of_dcrWithin hsize hDCR fun _ _ => negligible_const_div_two_pow 1

/-- A concrete QR bound `2⁻ⁿ` against step profiles gives asymptotic Goldwasser–Micali IND-CPA
security. -/
theorem goldwasserMicali_concrete_to_indcpa {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (gen k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (gen k)) D n) GoldwasserMicali.WithinQRTime
      fun n _ => 1 / 2 ^ n) :
    INDCPA (GoldwasserMicali.textbookKeyGen gen) GoldwasserMicali.encrypt :=
  GoldwasserMicali.indcpa_textbookGoldwasserMicali_of_qrWithin hsize hQR
    fun _ _ => negligible_const_div_two_pow 1

end CslibFrontierTests.Crypto.ConcretePkeSuite
