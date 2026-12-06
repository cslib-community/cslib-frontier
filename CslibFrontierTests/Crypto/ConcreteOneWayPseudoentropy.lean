/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.OneWay.Concrete
import CslibFrontier.Crypto.Computational.Pseudoentropy.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Checked Concrete Security Bounds and Refutations for OneWay and Pseudoentropy

Finite non-vacuous instantiations, boundary checks, and lower-bound refutations for
`CslibFrontier/Crypto/Computational/OneWay/Concrete.lean` and
`CslibFrontier/Crypto/Computational/Pseudoentropy/Concrete.lean`:

* Repeated inversion and collision barriers: `repeatedInversion_oblivious_step`
  (oblivious-adversary concrete instance of `succWithin_repeatedInversionGameOn_of_reduction_le`)
  and `firstBit_collision_break` (collision-probability barrier via
  `not_succWithin_inversionGame_of_collision_ge`).
* Leftover hash extraction: `extractLabels_zeroBits_indistinguishableWithin` (`0`-bit exact),
  `extractLabels_uniformBool_24_to_1_indistinguishableWithin` (`k = 24, b = 1, m = 1, δ = 1, s = 6`
  with error `≤ 2⁻¹`), and `extractLabels_constLabel_twoBit_refutation` (`1 - 4⁻¹ = 3 / 4 > 2⁻¹`
  deterministic-label attack).
* Holenstein Lemma 4 finite break: `holensteinLemma4_finite_id_break` on `BitString 1` with `7`
  hash lengths.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteOneWayPseudoentropy

open Cslib Cslib.Crypto Cslib.Crypto.Pseudoentropy Cslib.Probability Cslib.BitString
open scoped NNReal ENNReal

/-- Unconditional concrete instance of `succWithin_repeatedInversionGameOn_of_reduction_le`: for
challenge-oblivious `RevealInverter`s (`∀ raw₁ raw₂, adv n raw₁ = adv n raw₂`) against `id`,
`repeatedInversionGameOn id valid (fun _ => 1)` succeeds with probability at most
`dyadicSize 1 * (2⁻¹) ^ n`. -/
private theorem repeatedInversion_oblivious_step :
    Game.SuccWithin
      (fun adv n => ProbComp.eval
        (repeatedInversionGameOn id (fun n w => decide (w.length = n)) (fun _ => 1) adv n))
      (fun n (_ : Unit) adv => ∀ raw₁ raw₂, adv n raw₁ = adv n raw₂)
      (fun n _ => dyadicSize 1 * (2 : ℝ≥0)⁻¹ ^ n) := by
  let SourceWithin : ℕ → Unit → Inverter → Prop := fun n _ inv => ∀ y₁ y₂, inv n y₁ = inv n y₂
  have hsource : Game.SuccWithin
      (fun adv n => ProbComp.eval (inversionGameOn id (fun n w => decide (w.length = n)) adv n))
      SourceWithin (fun n _ => (2 : ℝ≥0)⁻¹ ^ n) := by
    intro n _ inv hinv
    have heval : ProbComp.eval (inversionGameOn id (fun n w => decide (w.length = n)) inv n) =
        (ProbComp.eval (inv n [])).bind fun z =>
          (BitString.uniformList n).map fun x => decide (z.length = n) && (z == x) := by
      simp only [inversionGameOn, id_eq, pmf_norm, BitString.eval_sampleList]
      have hcong : (BitString.uniformList n).bind (fun x => (ProbComp.eval (inv n x)).bind
          fun z => PMF.pure (decide (z.length = n) && (z == x))) =
          (BitString.uniformList n).bind (fun x => (ProbComp.eval (inv n [])).bind
            fun z => PMF.pure (decide (z.length = n) && (z == x))) := by
        refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
        rw [congrArg ProbComp.eval (hinv x [])]
      rw [hcong, PMF.bind_comm]
      rfl
    dsimp only
    rw [heval, ← NNReal.coe_le_coe, Game.coe_succProbability]
    simp only [PMF.bind_apply, PMF.map, Function.comp_def]
    have hterm : ∀ z : List Bool, (∑' a, (BitString.uniformList n) a *
        (PMF.pure (decide (z.length = n) && (z == a))) true) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
      intro z
      rw [tsum_eq_single z]
      · exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans
          ((BitString.uniformList_apply_le n z).trans_eq (by rw [one_div, ENNReal.inv_pow]))
      · intro a ha
        simp [Ne.symm ha]
    have hsum : (∑' z, (ProbComp.eval (inv n []) z) * ∑' a, (BitString.uniformList n) a *
        (PMF.pure (decide (z.length = n) && (z == a))) true) ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
      (tsum_le_tsum fun z => mul_le_mul_of_nonneg_left (hterm z) zero_le).trans_eq
        (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    exact (ENNReal.toReal_mono (by simp) hsum).trans_eq (by simp)
  have hwithin : ∀ (n : ℕ) (_r : Unit) adv, (∀ raw₁ raw₂, adv n raw₁ = adv n raw₂) →
      SourceWithin n () (repeatedInverter id (fun _ => 1) adv) := by
    intro n _ adv hadv y₁ y₂
    simp only [repeatedInverter, slotInverter, RevealInverter.toTyped, Nat.mod_one, Nat.lt_irrefl,
      ↓reduceIte]
    refine congrArg (ProbComp.sampleDyadicIndex 1).bind (funext fun g => ?_)
    split_ifs
    · refine congrArg _ (funext fun front => ?_)
      exact congrArg _ (funext fun back => by rw [hadv])
    · rfl
  exact succWithin_repeatedInversionGameOn_of_reduction_le id
    (fun n w => decide (w.length = n)) (fun _ => 1) SourceWithin
    (fun n (_ : Unit) adv => ∀ raw₁ raw₂, adv n raw₁ = adv n raw₂) (fun _ _ => ())
    (fun n _ => (2 : ℝ≥0)⁻¹ ^ n) (fun _ _ hx => decide_eq_true hx) hsource hwithin

/-- First-bit truncation `xs ↦ [xs.headD false]` on `2`-bit strings has collision probability
`2⁻¹`, refuting `Game.SuccWithin` below `2⁻¹` (at `3⁻¹`) via blind guessing. -/
private theorem firstBit_collision_break :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval (inversionGame (fun xs => [xs.headD false]) adv m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹) := by
  have hmap : (BitString.uniformList 2).map (fun xs => [xs.headD false]) =
      (PMF.uniformOfFintype Bool).map (fun b : Bool => [b]) := by
    rw [BitString.uniformList_succ 1, PMF.map_bind]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, List.headD_cons,
      PMF.bind_const]
  have hinj : Function.Injective (fun b : Bool => [b]) := fun _ _ hab => (List.cons.inj hab).1
  refine not_succWithin_inversionGame_of_collision_ge (fun xs => [xs.headD false])
    (fun _ (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0)⁻¹) (n := 2) (r₀ := ()) trivial ?_
  rw [hmap, PMF.collisionProbability_map_of_injective _ _ hinj, PMF.collisionProbability_uniform,
    Fintype.card_bool, Nat.cast_ofNat]
  norm_num

/-- Unconditional `0`-error repeated extraction when extracting `0` output bits. -/
private theorem extractLabels_zeroBits_indistinguishableWithin :
    Game.IndistinguishableWithin
      (extractLabelsRealGame (fun _ => pure ((), false)) (fun _ => 4) (fun _ => 0)
        (fun _ => pure ()) (fun _ _ _ => Fin.elim0))
      (extractLabelsIdealGame (fun _ => pure ((), false)) (fun _ => 4) (fun _ => 0)
        (fun _ => pure ()))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro n _ test _
  have : Subsingleton (BitString 0) := inferInstance
  rw [extractLabelsRealGame, extractLabelsIdealGame, eval_extractLabels_of_subsingleton,
    Game.advantage_self]

/-- Boolean-matrix linear hash over `List Bool` reading the first `count` bits. -/
private def listMatrixHash (count outputBits : ℕ)
    (rows : Fin outputBits → BitString count) (labels : List Bool) : BitString outputBits :=
  LinearHash.hash rows fun i => labels.getD i.val false

/-- Unconditional finite Leftover Hash Lemma check (`count = 24`, `infoBits = 1`, `outputBits = 1`,
`δ = 1`, `slack = 6`) for uniform Boolean labels with Boolean-matrix `LinearHash`, proving concrete
`Game.IndistinguishableWithin` advantage at most `2⁻¹`. -/
private theorem extractLabels_uniformBool_24_to_1_indistinguishableWithin :
    Game.IndistinguishableWithin
      (extractLabelsRealGame (fun _ => ((), ·) <$> ProbComp.uniform Bool)
        (fun _ => 24) (fun _ => 1)
        (fun _ => ProbComp.uniform (Fin 1 → BitString 24))
        (fun _ => listMatrixHash 24 1))
      (extractLabelsIdealGame (fun _ => ((), ·) <$> ProbComp.uniform Bool)
        (fun _ => 24) (fun _ => 1)
        (fun _ => ProbComp.uniform (Fin 1 → BitString 24)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  have hmass : ∀ (_n : ℕ) (v : Unit × Bool),
      v ∈ (ProbComp.eval (((), ·) <$> ProbComp.uniform Bool)).support →
      (2 : ℝ) ^ (-((1 : ℕ) : ℝ)) ≤
        (ProbComp.eval (((), ·) <$> ProbComp.uniform Bool) v).toReal := by
    intro _ ⟨_, b⟩ _
    have hinj : Function.Injective (fun x : Bool => ((), x)) := fun _ _ h => (Prod.mk.inj h).2
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply_of_injective _ hinj b]
    simp [PMF.uniformOfFintype_apply]
    norm_num
  have hhash : ∀ (_n : ℕ), IsTwoUniversal (ProbComp.eval (ProbComp.uniform (Fin 1 → BitString 24)))
      (fun key (values : Fin 24 → Bool) => listMatrixHash 24 1 key (List.ofFn values)) := by
    intro _
    rw [ProbComp.eval_uniform]
    have hfn : (fun (key : Fin 1 → BitString 24) (values : Fin 24 → Bool) =>
        listMatrixHash 24 1 key (List.ofFn values)) = LinearHash.hash := by
      funext key values
      simp only [listMatrixHash]
      exact congrArg (LinearHash.hash key) (funext fun i => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
          Option.getD_some])
    rw [hfn]
    exact LinearHash.isTwoUniversal 24 1
  have hentropy : ∀ (_n : ℕ), (1 : ℝ) ≤
      PMF.conditionalEntropy (ProbComp.eval (((), ·) <$> ProbComp.uniform Bool)) := by
    intro _
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.conditionalEntropy_map_const,
      PMF.entropy_uniform, Fintype.card_bool, Nat.cast_ofNat]
    rw [Real.logb_self_eq_one (by norm_num)]
  have hbound := indistinguishableWithin_extractLabels
    (fun _ => ((), ·) <$> ProbComp.uniform Bool)
    (fun _ => 24) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 6)
    hmass (fun _ => ProbComp.uniform (Fin 1 → BitString 24))
    (fun _ => listMatrixHash 24 1) hhash hentropy (fun _ => by norm_num)
    (fun _ (_ : Unit) _ => True)
  refine hbound.mono fun _ _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  simp only [Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_ofNat]
  have hexp : Real.exp (-2 * (6 : ℝ) ^ 2 / (24 * (1 : ℝ) ^ 2)) ≤ 1 / 8 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow : (2 : ℝ) ^ 3 < Real.exp 3 := by
      simpa only [← Real.exp_natCast_mul, mul_one, Nat.cast_ofNat] using
        pow_lt_pow_left₀ h2 zero_le_two (by norm_num : (3 : ℕ) ≠ 0)
    rw [show (-2 * (6 : ℝ) ^ 2 / (24 * (1 : ℝ) ^ 2)) = -3 from by norm_num, Real.exp_neg,
      ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsqrt : Real.sqrt ((2 ^ 1 : ℝ) * (2 * (2 : ℝ) ^ (-(24 * (1 : ℝ) - 6)))) / 2 =
      1 / 512 := by
    have hpow : (2 ^ 1 : ℝ) * (2 * (2 : ℝ) ^ (-(24 * (1 : ℝ) - 6))) = (1 / 256 : ℝ) ^ 2 := by
      rw [show -(24 * (1 : ℝ) - 6) = (-18 : ℝ) from by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    rw [hpow, Real.sqrt_sq (by norm_num)]
    norm_num
  linarith [hexp, hsqrt]

/-- Deterministic-label attack refuting `Game.IndistinguishableWithin` at error `2⁻¹` when
extracting `2` bits from a constant `false` label (`advantage = 1 - 4⁻¹ = 3 / 4 > 2⁻¹`). -/
private theorem extractLabels_constLabel_twoBit_refutation :
    ¬ Game.IndistinguishableWithin
        (extractLabelsRealGame (fun _ => (·, false) <$> (pure () : ProbComp Unit))
          (fun _ => 1) (fun _ => 2) (fun _ => pure ()) (fun _ _ _ _ => false))
        (extractLabelsIdealGame (fun _ => (·, false) <$> (pure () : ProbComp Unit))
          (fun _ => 1) (fun _ => 2) (fun _ => pure ()))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) := by
  refine not_indistinguishableWithin_extractLabels_of_deterministic
    (fun _ => (pure () : ProbComp Unit)) (fun _ => false) (fun _ => 1) (fun _ => 2)
    (fun _ => pure ()) (fun _ _ _ _ => false) (fun _ (_ : Unit) _ => True)
    (fun _ _ => (2 : ℝ≥0)⁻¹) (n := 0) (r₀ := ()) trivial ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (pow_le_one₀ (by norm_num) (by norm_num))]
  norm_num

/-- Holenstein Lemma 4 finite inversion lower-bound refutation on `BitString 1` with `id` and
`count = 7` hash lengths (`inBits + 6 ≤ 7`, `prec = 56`): predicting `x ⬝ᵥ q` from image `x`
gives `matrixInverter` concrete success probability exceeding
`(128 * 7 * (dyadicSize 112) ^ 2)⁻¹ / 2`. -/
private theorem holensteinLemma4_finite_id_break :
    ¬ Game.SuccWithin
        (fun (adv : ∀ _m : ℕ, BitString 1 → PMF (BitString 1)) m =>
          inversionExperiment (PMF.uniformOfFintype (BitString 1)) id (adv m))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ =>
          Real.toNNReal (1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2)) / 2) := by
  let pred : MatrixPredictor 1 7 (BitString 1) := fun x _ _ _ q => x ⬝ᵥ q
  have hmatrix : matrixPrediction (n := 1) (count := 7) id pred = PMF.pure true := by
    simp only [matrixPrediction, pred, PMF.monad_bind_eq_bind, PMF.map, id_eq]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun x _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun _ _ => ?_).trans (PMF.bind_const _ _)
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun q _ => ?_).trans (PMF.bind_const _ _)
    simp only [beq_self_eq_true, Function.comp_apply]
  have hpred : 1 - PMF.conditionalEntropy (HashPair.joint (count := 7) (id : BitString 1 → _)) -
      1 / ((7 : ℕ) : ℝ) ≤
      2 * (Game.succProbability (matrixPrediction (n := 1) (count := 7) id pred) : ℝ) - 1 := by
    rw [hmatrix]
    have hsucc1 : Game.succProbability (PMF.pure true) = 1 := by
      simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
    rw [hsucc1, NNReal.coe_one]
    have hH : 0 ≤ PMF.conditionalEntropy (HashPair.joint (count := 7) (id : BitString 1 → _)) :=
      PMF.conditionalEntropy_nonneg _
    linarith [hH]
  refine not_succWithin_inversionExperiment_of_matrixPrediction (inBits := fun _ => 1)
    (count := 7) (prec := 56) (Image := fun _ => BitString 1)
    (fun _ => id) (fun _ (_ : Unit) _ => True)
    (fun _ _ => Real.toNNReal (1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2)) / 2)
    (n := 0) (r₀ := ()) (by omega) (by omega) pred hpred
    (fun _ => matrixInverter (id : BitString 1 → BitString 1) pred 56) rfl trivial ?_
  have hpos : (0 : ℝ) < 1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2) := by
    have hd : (0 : ℝ) < dyadicSize (16 * 7) := Nat.cast_pos.mpr (dyadicSize_pos _)
    positivity
  have hposN : 0 < Real.toNNReal (1 / (128 * 7 * (dyadicSize (16 * 7) : ℝ) ^ 2)) :=
    Real.toNNReal_pos.mpr hpos
  exact half_lt_self hposN

end CslibFrontierTests.Crypto.ConcreteOneWayPseudoentropy
