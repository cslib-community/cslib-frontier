/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.RSALeastSignificantBit.Concrete
import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Relations
import CslibFrontier.Crypto.Computational.TargetCollisionResistant
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Concrete tests for RSA bit-prediction bounds and hash reduction helpers

Finite instantiations of the average-case doubling bounds in
`CslibFrontier.Crypto.Computational.RSALeastSignificantBit.Concrete` on modulus `33 = 3 * 11`
(`N.size = 6`, a noisy `32 / 33` oracle forcing `9 / 11 ≤ succProbability`), the strict-PPT
certificates `isPPT_halfInverter` and `isPPT_tcrToCollisionFinder`, external unfolding of exposed
definitions (`rsaHalfGame`, `halfInverter`, `tcrToCollisionFinder`),
`eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder` evaluated at non-trivial `1 / 2`,
and the concrete `(1 / 2) ^ 2 = 1 / 4` lower bound from
`le_succProbability_inversionOn_plantEasyBranch` at `k = 2`, `n = 3`. All declarations are
`private` with zero exported definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteRsaBitAndHash

open Cslib Cslib.Crypto Cslib.Crypto.RSABitConcrete Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Toy RSA key `N = 3 * 11 = 33`, `e = 3`, `d = 7`. -/
private def desc33 : RSADesc :=
  { p := 3, q := 11, e := 3, d := 7, hp := by decide, hq := by decide, hpq := by decide,
    he := by decide, hed := by decide }

/-- Constant toy RSA key generator outputting `desc33`. -/
private noncomputable def gen33 : RSAGen := fun _ => PMF.pure desc33

/-- An RSA LSB predictor exact on `Fin 33 \ {1}` and flipped at challenge `1`. -/
private def oneErrLSBPred : RSAPredictor :=
  fun _ _ y => pure (if (y : ℕ) == 1 then false else (rsaInvert 33 7 y).testBit 0)

/-- An RSA half predictor exact on `Fin 33 \ {1}` and flipped at challenge `1`. -/
private def oneErrHalfPred : RSAPredictor :=
  fun _ _ y => pure (if (y : ℕ) == 1 then true else decide (33 < 2 * rsaInvert 33 7 y))

/-- A concrete two-stage target-collision adversary copying the key bit into stage 2. -/
private def toyTCRFinder : TargetCollisionFinder :=
  { choose := fun _ => pure ([false], [])
    find := fun _ _ key => pure (key.take 1) }

/-- External `module` check confirming exposed definitions can be unfolded directly. -/
private example (n : ℕ) (H : RSAPredictor) :
    halfInverter H = lsbInverter (halfToLSBPredictor H) ∧
      rsaHalfGame gen33 H n = (do
        let desc ← gen33 n
        ProbComp.eval (predictionExperiment (ProbComp.uniform (Fin desc.modulus))
          desc.publicKey.eval (fun x => decide (desc.modulus < 2 * x)) (H n desc.publicKey))) ∧
      tcrToCollisionFinder toyTCRFinder n = (fun k => do
        let choice ← toyTCRFinder.choose n
        let m₁ ← toyTCRFinder.find n choice.2 k
        return (choice.1, m₁)) :=
  ⟨rfl, rfl, rfl⟩

/-- Uniform PPT certificates for `halfInverter` and `tcrToCollisionFinder`. -/
private theorem test_isPPT_halfInverter_and_tcrToCollisionFinder :
    (halfInverter (fun _ _ _ => ProbComp.uniform Bool)).IsPPT ∧
      IsPPT (encProd encBits encBits) (tcrToCollisionFinder toyTCRFinder) := by
  refine ⟨isPPT_halfInverter (isPPTOn_uniform_bool encRSAInput),
    isPPT_tcrToCollisionFinder ⟨?_, ?_⟩⟩
  · exact (ComputableInPolyTime.const ([false], ([] : List Bool))).isPPTOn
  · have hp := ComputableInPolyTime.id'
      (encIn := encProd encUnary (encProd encBits encBits))
    exact (hp.snd'.snd'.bitsTakeWithInput (ComputableInPolyTime.const 1)).isPPTOn

private theorem gen33_odd_size6 :
    ∀ desc ∈ (gen33 0).support, Odd desc.modulus ∧ desc.modulus.size ≤ 6 := by
  intro desc hdesc
  rw [gen33, PMF.support_pure, Set.mem_singleton_iff] at hdesc
  subst hdesc
  decide

private theorem succProbability_uniform33_decide (p : Fin 33 → Bool)
    (hcard : (Finset.univ.filter (fun x : Fin 33 => p x = true)).card = 32) :
    Game.succProbability ((PMF.uniformOfFintype (Fin 33)).bind fun x => PMF.pure (p x)) =
      (32 : ℝ≥0) / 33 := by
  have henn :
      ((PMF.uniformOfFintype (Fin 33)).bind (fun x => PMF.pure (p x)) true) =
        (32 : ℝ≥0∞) / 33 := by
    rw [PMF.bind_apply, tsum_fintype]
    have hsum :
        (∑ x : Fin 33, (PMF.uniformOfFintype (Fin 33) x) * (PMF.pure (p x) true)) =
          (33 : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (fun x : Fin 33 => p x = true)).card : ℝ≥0∞) := by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, PMF.pure_apply]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      cases p x <;> simp
    rw [hsum, hcard]
    simp [mul_comm, div_eq_mul_inv]
  rw [Game.succProbability, henn, ENNReal.toNNReal_div]
  simp only [ENNReal.toNNReal_ofNat]

private theorem test_oneErrLSBPred_succ :
    Game.succProbability (rsaLSBGame gen33 oneErrLSBPred 0) = (32 : ℝ≥0) / 33 := by
  rw [rsaLSBGame_eq]
  simp only [gen33, PMF.monad_bind_eq_bind, PMF.pure_bind, oneErrLSBPred, RSAPublicKey.val_eval,
    desc33, ProbComp.eval_pure]
  have hcard :
      (Finset.univ.filter fun x : Fin 33 =>
        ((if (x.val ^ 3 % 33 == 1) then false else (rsaInvert 33 7 (x.val ^ 3 % 33)).testBit 0) ==
          x.val.testBit 0) = true).card = 32 := by
    decide
  exact succProbability_uniform33_decide _ hcard

private theorem test_oneErrHalfPred_succ :
    Game.succProbability (rsaHalfGame gen33 oneErrHalfPred 0) = (32 : ℝ≥0) / 33 := by
  rw [rsaHalfGame_eq]
  simp only [gen33, PMF.monad_bind_eq_bind, PMF.pure_bind, oneErrHalfPred, RSAPublicKey.val_eval,
    desc33, ProbComp.eval_pure]
  have hcard :
      (Finset.univ.filter fun x : Fin 33 =>
        ((if (x.val ^ 3 % 33 == 1) then true
          else decide (33 < 2 * rsaInvert 33 7 (x.val ^ 3 % 33))) ==
          decide (33 < 2 * x.val)) = true).card = 32 := by
    decide
  exact succProbability_uniform33_decide _ hcard

private theorem nnreal_le_nine_elevenths {p : ℝ≥0}
    (hp : (1 : ℝ≥0) ≤ p + (6 : ℝ≥0) * (1 - (32 : ℝ≥0) / 33)) :
    (9 : ℝ≥0) / 11 ≤ p := by
  have h211 : (6 : ℝ≥0) * (1 - (32 : ℝ≥0) / 33) = 2 / 11 := by
    apply NNReal.coe_injective
    have hsub : (32 : ℝ≥0) / 33 ≤ 1 := div_le_one_of_le₀ (by norm_num) (by norm_num)
    push_cast
    rw [NNReal.coe_sub hsub]
    norm_num
  have h911 : (9 : ℝ≥0) / 11 + 2 / 11 = 1 := by norm_num
  rw [h211] at hp
  exact le_of_add_le_add_right (hp.trans_eq' h911.symm)

/-- Quantitative non-trivial inversion lower bounds (`9 / 11 ≤ succProbability`) and upper bounds
for `oneErrLSBPred` and `oneErrHalfPred` on `desc33` (`maxBits = 6`, accuracy `32 / 33`). -/
private theorem test_quantitative_rsa_lsb_and_half_bounds :
    ((9 : ℝ≥0) / 11 ≤
        Game.succProbability (rsaInversionGame gen33 (lsbInverter oneErrLSBPred) 0) ∧
      Game.succProbability (rsaLSBGame gen33 oneErrLSBPred 0) ≤
        1 - (1 - Game.succProbability (rsaInversionGame gen33 (lsbInverter oneErrLSBPred) 0)) /
          (6 : ℝ≥0)) ∧
    ((9 : ℝ≥0) / 11 ≤
        Game.succProbability (rsaInversionGame gen33 (halfInverter oneErrHalfPred) 0) ∧
      Game.succProbability (rsaHalfGame gen33 oneErrHalfPred 0) ≤
        1 - (1 - Game.succProbability (rsaInversionGame gen33 (halfInverter oneErrHalfPred) 0)) /
          (6 : ℝ≥0)) := by
  have hlsb1 :=
    one_le_succProbability_lsbInverter_add_mul_lsbError gen33 oneErrLSBPred gen33_odd_size6
  have hlsb2 :=
    succProbability_rsaLSBGame_le_of_lsbInverter gen33 oneErrLSBPred gen33_odd_size6
  have hhalf1 :=
    one_le_succProbability_halfInverter_add_mul_halfError gen33 oneErrHalfPred gen33_odd_size6
  have hhalf2 :=
    succProbability_rsaHalfGame_le_of_halfInverter gen33 oneErrHalfPred gen33_odd_size6
  rw [test_oneErrLSBPred_succ] at hlsb1
  rw [test_oneErrHalfPred_succ] at hhalf1
  exact ⟨⟨nnreal_le_nine_elevenths hlsb1, hlsb2⟩, ⟨nnreal_le_nine_elevenths hhalf1, hhalf2⟩⟩

/-- Concrete non-trivial `= 1 / 2` check for
`eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder` (`n = 1`) and concrete
`(1 / 4 : ℝ≥0) ≤ succProbability` lower bound from `le_succProbability_inversionOn_plantEasyBranch`
at `k = 2`, `n = 3`. -/
private theorem test_tcr_and_plantEasyBranch_bounds :
    Game.succProbability (ProbComp.eval (targetCollisionGame id (fun _ _ _ => [false])
        (fun _ _ => true) toyTCRFinder 1)) = (1 : ℝ≥0) / 2 ∧
      Game.succProbability (ProbComp.eval (collisionGame (fun _ _ => [false])
        (fun _ _ => true) (tcrToCollisionFinder toyTCRFinder) 1)) = (1 : ℝ≥0) / 2 ∧
    ((1 / 4 : ℝ≥0) : ℝ≥0) ≤
      Game.succProbability (ProbComp.eval
        (inversionGameOn (plantEasyBranch 2 fun _ => [true]) (fun _ w => decide (w.length = 3))
          (plantEasyBranchInverter 2) 3)) := by
  have htcr :
      Game.succProbability (ProbComp.eval (targetCollisionGame id (fun _ _ _ => [false])
          (fun _ _ => true) toyTCRFinder 1)) = (1 : ℝ≥0) / 2 := by
    have hev :
        ProbComp.eval (targetCollisionGame id (fun _ _ _ => [false])
            (fun _ _ => true) toyTCRFinder 1) = PMF.uniformOfFintype Bool := by
      simp only [targetCollisionGame, toyTCRFinder, id_eq, BitString.eval_sampleList,
        BitString.uniformList_succ, BitString.uniformList_zero, pmf_norm]
      refine (congrArg _ (funext fun b => congrArg PMF.pure (by cases b <;> decide))).trans
        (PMF.bind_pure _)
    rw [hev, Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_inv]
    simp only [Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_ofNat, one_div]
  have hcol :
      Game.succProbability (ProbComp.eval (collisionGame (fun _ _ => [false])
          (fun _ _ => true) (tcrToCollisionFinder toyTCRFinder) 1)) = (1 : ℝ≥0) / 2 := by
    rw [← eval_targetCollisionGame_eq_collisionGame_tcrToCollisionFinder]
    exact htcr
  refine ⟨htcr, hcol, ?_⟩
  have hplant := le_succProbability_inversionOn_plantEasyBranch 2 (fun _ => [true])
    (valid := fun _ w => decide (w.length = 3)) (n := 3) (by decide) fun _ hx => by simp [hx]
  norm_num at hplant
  exact hplant

end CslibFrontierTests.Crypto.ConcreteRsaBitAndHash
