/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.HardCore
import CslibFrontier.Crypto.Computational.HardCore.Concrete
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Tactic.PPT

/-! Finite/list security agreement, honest sampling programs, and hard-core prediction tests. -/

namespace CslibFrontierTests.HardCore

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

-- The finite-test restriction is inhabited for every declared output length.
example (length : ℕ → ℕ) :
    IsPPTBitStringTest (fun n (_ : BitString (length n)) => PMF.pure true) :=
  ⟨fun _ _ => pure true, by ppt, fun _ _ => rfl⟩

-- Security without stretching is inhabited, and the bridge includes the empty seed.
example : (PRG.wordFamily id id).Secure IsPPTBitStringTest := by
  apply (PRG.wordFamily_secure_iff (fun _ => rfl)).mpr
  rw [show generatorEnsemble id = BitString.uniformList from funext fun _ => PMF.map_id _]
  exact ComputationallyIndistinguishable.refl BitString.uniformList

-- No security hypothesis is needed to compute the declared output length of a concrete generator.
example : ComputableInPolyTime (fun n => n + 1) encUnary encUnary :=
  PRG.polyTime_length (generator := fun word : List Bool => word ++ [false]) (by fun_prop) (by simp)

example (adversary : Distinguisher) (ha : IsPPT encBool adversary) :
    IsPPT encBool (fun n _ => prgIdealGame (fun k => k * k + 1) adversary n) := by ppt

section

attribute [local irreducible] hardCorePredictor prgRealGame prgIdealGame

-- Folded reduction programs compose with new parameters and auxiliary inputs.
example (adversary : Distinguisher) (ha : IsPPT encBool adversary) :
    IsPPT encBool (fun n word => hardCorePredictor adversary true (n + 1) (word ++ word)) := by
  ppt

end

-- A fresh fair trial predicts a perfectly distinguishing label exactly.
example (truth : Bool) :
    ProbComp.eval ((fun guess => guess == truth) <$>
      bitPredictor (fun trial => pure (trial == truth))) = PMF.pure true := by
  have h (trial : Bool) : ((if trial = truth then trial else !trial) == truth) = true := by
    cases trial <;> cases truth <;> decide
  simp [bitPredictor, trialPredictor, PMF.map, Function.comp_def, h]

-- A constant image hides the uniform seed's first bit perfectly for every nonempty length.
private theorem hidden_head (adversary : Distinguisher) (n : ℕ) :
    ProbComp.eval (predictionGame (fun _ => []) (fun word => word.headD false) adversary (n + 1)) =
      PMF.uniformOfFintype Bool := by
  simp only [predictionGame, predictionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList_succ, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.headD_cons,
    ProbComp.eval_pure, PMF.bind_const]
  rw [PMF.bind_comm]
  convert PMF.bind_const (ProbComp.eval (adversary (n + 1) [])) (PMF.uniformOfFintype Bool) using 1
  congr 1 with guess : 1
  ext bit
  cases guess <;> cases bit <;> simp [PMF.bind_apply]

-- The hard-core definition has a concrete instance; it does not assume one-wayness of f.
example : Cslib.Crypto.HardCore (fun _ => []) (fun word => word.headD false) := by
  refine ⟨by fun_prop, fun adversary _ => ?_⟩
  apply negligible_zero.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : n ≠ 0)
  simp only [hidden_head, Game.advantage_self]

-- A primitive's plain certificate composes directly in an ordinary client proof.
example {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (h : Cslib.Crypto.HardCore f predicate) :
    ComputableInPolyTime (fun word => !(predicate word)) encBits encBool := by
  have hp := h.polyTime
  fun_prop

section HardCoreConcrete

-- Concrete finite-control step budget check and polynomial closure of `hardCorePredictorSteps`.
example :
    hardCorePredictorSteps 1 1 (fun m => m + 1) 0 = 29 ∧
      PolynomiallyBounded (hardCorePredictorSteps 1 1 (fun m => m + 1)) := by
  refine ⟨?_, polynomiallyBounded_hardCorePredictorSteps ?_⟩
  · have hse : ControlTime.stepEnvelope (fun m => m + 1) 1 = 2 := by
      apply le_antisymm
      · exact ControlTime.stepEnvelope_le fun k hk => by omega
      · exact ControlTime.le_stepEnvelope (fun m => m + 1) (le_refl 1)
    simp only [hardCorePredictorSteps, ControlTime.seqTime, ControlTime.prepareSteps,
      ControlTime.gluePoly, zero_add, one_pow, mul_one, hse]
    norm_num
  · exact PolynomiallyBounded.of_forall_le 2 1 fun m => by simp only [Nat.pow_one]; omega

-- Concrete finite-control `hardCorePredictor` overhead & unconditional positive/sharp-zero check
-- on `f₀ _ = []`, `predicate₀ w = w.headD false` (error `2⁻¹` at `n = 0`, `0` at `n ≥ 1`).
example :
    let f₀ : List Bool → List Bool := fun _ => []
    let p₀ : List Bool → Bool := fun word => word.headD false
    let ε₀ : ℕ → ControlTime.ControlProfile → ℝ≥0 := fun n _ => if n = 0 then (2 : ℝ≥0)⁻¹ else 0
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ n B (D : Distinguisher) trial,
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (hardCorePredictorControlProfile kGlue sGlue c d B)
          (hardCorePredictor D trial)) ∧
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prgRealGame (fun seed => f₀ seed ++ [p₀ seed]) D n))
        (fun D n => distinguishingGame (hardCoreIdeal f₀ n) (D n))
        WithinDistinguisherControl
        (fun n B => ε₀ n (hardCorePredictorControlProfile kGlue sGlue c d B))) ∧
    Cslib.Crypto.HardCore f₀ p₀ ∧
    ComputationallyIndistinguishable
      (generatorEnsemble fun seed => f₀ seed ++ [p₀ seed]) (hardCoreIdeal f₀) ∧
    (∃ B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B₀.profile ∧
      WithinDistinguisherControl 0 B₀ (fun _ _ => pure (p₀ [])) ∧
      ¬ Game.IndistinguishableWithin
          (fun P m => ProbComp.eval (predictionGame f₀ p₀ P m))
          (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl
          (fun _ _ => (3 : ℝ≥0)⁻¹)) := by
  intro f₀ p₀ ε₀
  have hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f₀ p₀ P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε₀ := by
    intro n _ P _
    cases n with
    | zero =>
        apply NNReal.coe_le_coe.mp
        rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
        have h0 : 0 ≤ (ProbComp.eval (predictionGame f₀ p₀ P 0) true).toReal :=
          ENNReal.toReal_nonneg
        have h1 : (ProbComp.eval (predictionGame f₀ p₀ P 0) true).toReal ≤ 1 := by
          simpa [Game.coe_succProbability] using NNReal.coe_le_coe.mpr
            (Game.succProbability_le_one (ProbComp.eval (predictionGame f₀ p₀ P 0)))
        have hhalf : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 := by simp
        rw [hhalf, abs_le]
        simp only [ε₀, ↓reduceIte, NNReal.coe_inv, NNReal.coe_ofNat]
        constructor <;> linarith
    | succ k =>
        dsimp only [f₀, p₀]
        rw [hidden_head P k]
        simp [ε₀]
  have hneg : ∀ B : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible (fun n => ε₀ n B) := by
    intro B _
    apply negligible_zero.congr'
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [ε₀, show n ≠ 0 by omega]
  have hwithin : ∃ B₀ : ControlTime.ControlProfile, PolynomiallyBounded B₀.profile ∧
      WithinDistinguisherControl 0 B₀ (fun _ _ => pure (p₀ [])) := by
    obtain ⟨B₀, hB₀, hw₀⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
      (by ppt : IsPPT encBool (fun _ _ => pure (p₀ [])))
    exact ⟨B₀, hB₀, hw₀ 0⟩
  rcases hwithin with ⟨B₀, hB₀, hw₀⟩
  exact ⟨exists_withinControlProfile_hardCorePredictor,
    indistinguishableWithin_hardCoreIdeal_of_control hpred,
    hardCore_of_controlWithin (by fun_prop) hpred hneg,
    hardCore_indistinguishable_of_controlWithin hpred hneg,
    ⟨B₀, hB₀, hw₀, not_indistinguishableWithin_prediction_zero f₀ p₀ WithinDistinguisherControl
      (fun _ _ => (3 : ℝ≥0)⁻¹) hw₀ (by norm_num)⟩⟩

-- Uniform PRG transfer, concrete `< 1 / 2` regime arithmetic, and asymptotic PRG recovery.
example {f : List Bool → List Bool} {predicate : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hp : ComputableInPolyTime predicate encBits encBool)
    (hlen : ∀ word, (f word).length = word.length)
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hpred : Game.IndistinguishableWithin
      (fun P n => ProbComp.eval (predictionGame f predicate P n))
      (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D n))
        (fun D n => distinguishingGame (BitString.uniformList (n + 1)) (D n))
        WithinDistinguisherControl
        (fun n B => ε n (hardCorePredictorControlProfile kGlue sGlue c d B)) ∧
      ∀ n B, ε n (hardCorePredictorControlProfile kGlue sGlue c d B) ≤ (4 : ℝ≥0)⁻¹ →
        ε n (hardCorePredictorControlProfile kGlue sGlue c d B) < (2 : ℝ≥0)⁻¹) ∧
    PseudorandomGenerator (fun seed => f seed ++ [predicate seed]) (fun n => n + 1) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hind⟩ :=
    indistinguishableWithin_uniform_of_control huniform hpred
  refine ⟨⟨kGlue, sGlue, c, d, hc, hd, hind, fun n B hle => hle.trans_lt (by norm_num)⟩,
    hardCore_pseudorandomGenerator_of_controlWithin hf hp hlen huniform hpred hneg⟩

-- Concrete `WithinInverterControl` transfer for `appendPredicate` (with `< 1` `2 * ε` regime).
example {f : List Bool → List Bool} {b : List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hb : ComputableInPolyTime b encBits encBool)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hinv : Game.SuccWithin (fun I n => ProbComp.eval (inversionGame f I n))
      WithinInverterControl ε)
    (hneg : ∀ B : ControlTime.ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ n B (I : Inverter), WithinInverterControl n B I →
        WithinInverterControl n (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)
          (guessBitInverter I)) ∧
    (∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (fun I n => ProbComp.eval (inversionGame (appendPredicate f b) I n))
        WithinInverterControl
        (fun n B => 2 * ε n (ControlTime.samplePrepareControlProfile kGlue sGlue c d B)) ∧
      ∀ n B, ε n (ControlTime.samplePrepareControlProfile kGlue sGlue c d B) ≤ (8 : ℝ≥0)⁻¹ →
        2 * ε n (ControlTime.samplePrepareControlProfile kGlue sGlue c d B) < 1) ∧
    OneWay f ∧ OneWay (appendPredicate f b) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hsucc⟩ :=
    succWithin_inversionGame_appendPredicate_of_control b hinv
  exact ⟨exists_withinControlProfile_guessBitInverter,
    ⟨kGlue, sGlue, c, d, hc, hd, hsucc, fun n B hle =>
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt (by norm_num)⟩,
    oneWay_of_controlWithin hf hinv hneg,
    oneWay_appendPredicate_of_controlWithin hf hb hinv hneg⟩

-- Explicit finite-control `2⁻¹` refutations on `appendPredicate` and `id`.
example (n : ℕ) :
    let f : List Bool → List Bool := List.reverse
    let b : List Bool → Bool := fun word => word.headD false
    (∃ B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B₀.profile ∧
      WithinDistinguisherControl n B₀ lastBitPredictor ∧
      ¬ Game.IndistinguishableWithin
          (fun P m => ProbComp.eval (predictionGame (appendPredicate f b) b P m))
          (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl
          (fun _ _ => (3 : ℝ≥0)⁻¹)) ∧
    (∃ B₁ : ControlTime.ControlProfile,
      PolynomiallyBounded B₁.profile ∧
      WithinDistinguisherControl n B₁ lastTwoEqualDistinguisher ∧
      Game.advantage
          (ProbComp.eval (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed])
            lastTwoEqualDistinguisher n))
          (distinguishingGame (hardCoreIdeal (appendPredicate f b) n)
            (lastTwoEqualDistinguisher n)) = (2 : ℝ≥0)⁻¹ ∧
      ¬ Game.IndistinguishableWithin
          (fun D m => ProbComp.eval
            (prgRealGame (fun seed => appendPredicate f b seed ++ [b seed]) D m))
          (fun D m => distinguishingGame (hardCoreIdeal (appendPredicate f b) m) (D m))
          WithinDistinguisherControl (fun _ _ => (4 : ℝ≥0)⁻¹)) ∧
    (∃ B₂ : ControlTime.ControlProfile,
      PolynomiallyBounded B₂.profile ∧
      WithinDistinguisherControl n B₂ (fun _ y => pure (b y)) ∧
      ¬ Game.IndistinguishableWithin
          (fun P m => ProbComp.eval (predictionGame id b P m))
          (fun _ _ => PMF.uniformOfFintype Bool) WithinDistinguisherControl
          (fun _ _ => (3 : ℝ≥0)⁻¹)) := by
  intro f b
  obtain ⟨B₀, hB₀, hw₀⟩ := exists_controlProfile_lastBitPredictor
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_controlProfile_lastTwoEqualDistinguisher
  obtain ⟨B₂, hB₂, hw₂⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (by ppt : IsPPT encBool (fun _ y => pure (b y)))
  refine ⟨⟨B₀, hB₀, hw₀ n, not_indistinguishableWithin_prediction_appendPredicate f b
      WithinDistinguisherControl (fun _ _ => (3 : ℝ≥0)⁻¹) (hw₀ n) (by norm_num)⟩,
    ⟨B₁, hB₁, hw₁ n, advantage_prg_appendPredicate_lastTwoEqualDistinguisher f b n,
      not_indistinguishableWithin_prg_appendPredicate f b WithinDistinguisherControl
        (fun _ _ => (4 : ℝ≥0)⁻¹) (hw₁ n) (by norm_num)⟩,
    ⟨B₂, hB₂, hw₂ n, not_indistinguishableWithin_prediction_id b WithinDistinguisherControl
      (fun _ _ => (3 : ℝ≥0)⁻¹) (hw₂ n) (by norm_num)⟩⟩

end HardCoreConcrete

end CslibFrontierTests.HardCore

/-! Complete hashed-parity observations, ordinary program clients and encoded tape budgets. -/

namespace CslibFrontierTests.HashedParity

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Cslib.Crypto.Pseudoentropy
open Cslib.Crypto.Pseudoentropy.HashPair Turing.MultiTapeTM
open Cslib.Probability.PMF

-- The sampler contract is inhabited even for a maximally noninjective function.
-- This supplies no one-wayness assumption and makes no security claim about that function.
private noncomputable def constantPair : SamplablePair :=
  pair (fun _ => []) (by fun_prop) (fun _ _ => ())
    (fun _ => ⟨fun _ => [], fun _ _ _ => Subsingleton.elim _ _⟩) (fun _ _ => rfl)

example : IsPPTOn encUnary (encProd encBits encBool) constantPair.sample := constantPair.efficient

-- Named programs compose with computed parameters under an alternative caller encoding.
example : IsPPTOn (encProd (encList encBool) encUnary) (encProd encBits encBool)
    (fun input : List Bool × ℕ => sample List.reverse (input.2 + input.1.length)) := by ppt

-- The five-sample inverter accepts a typed Boolean callback and an unbounded auxiliary word.
example : IsPPT encBits
    (wordInverter List.reverse (fun input coins => input.2 == coins) 2 3 3) := by ppt

-- No hidden parity remains in dimension zero, despite the nontrivial sampled hash length.
example : (ProbComp.eval (sample id 0)).map Prod.snd = PMF.pure false := by
  simp [sample, sampleList, ProbComp.eval_map, Function.comp_def, PMF.map,
    PMF.bind_const]

-- Distinguish retained fields, even when the function image and digest agree.
example : wordObservation [] 0 [true] [false] [false] ≠
    wordObservation [] 0 [true] [false] [true] := by decide

example : wordObservation [] 0 [false] [false] [true] ≠
    wordObservation [] 0 [true] [false] [true] := by decide

-- At dimension 8 the maximal index is 15. The old 2*n allowance misses four cells;
-- small dimensions could hide this error in the additive slack.
example : (encProd encUnary encBits (8,
    wordObservation [] 15 (List.replicate 128 false) (List.replicate 16 false)
      (List.replicate 8 false))).length + 1 = 348 := by
  simp only [wordObservation, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  norm_num

example : coinBudget 1 1 8 0 = 352 := by decide

example : ¬ (encProd encUnary encBits (8,
    wordObservation [] 15 (List.replicate 128 false) (List.replicate 16 false)
      (List.replicate 8 false))).length + 1 ≤
      2 * (hashCount 8 * 8) + 4 * hashCount 8 + 2 * 8 + 8 := by
  simp only [wordObservation, length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
    show hashCount 8 = 16 from by decide]
  norm_num

-- The actual bound also covers arbitrary images and every supported digest length.
example (c d n : ℕ) (image : List Bool) (index : Fin (hashCount n))
    (matrix : BitString (hashCount n * n)) (digest : BitString (index.val + 1))
    (query : BitString n) :
    c * ((encProd encUnary encBits (n, wordObservation image index.val (List.ofFn matrix)
      (List.ofFn digest) (List.ofFn query))).length + 1) ^ d ≤
        coinBudget c d n image.length :=
  observation_coinBudget_le c d n image index matrix digest query

-- Dot notation works outside the construction namespace, with an empty hash prefix.
example (precision : ℕ) (hp : 0 < precision) :
    (∑ x : BitString 1, (PMF.uniformOfFintype (BitString 1) x).toReal *
      (2 * GoldreichLevin.agreement (fun _ => false) x - 1)) ≤
      1 / (precision : ℝ) + 2 * Real.sqrt (1 * collisionProbability
        (PMF.uniformOfFintype (BitString 1))) +
      2 * (((guessInverter (fun _ : BitString 1 => ())
        (fun _ : Unit => fun _ : BitString 0 × Unit => fun _ => false)
        (PMF.pure ()) precision ()).map (fun _ => true)) true).toReal := by
  have hhash : IsTwoUniversal (PMF.pure ())
      (fun _ : Unit => fun _ : BitString 1 => (0 : BitString 0)) := by
    intro x y hxy
    simp
  simpa using hhash.correlation_le_guessInverter (hash := fun _ _ => (0, ()))
    (fun _ : BitString 1 => ()) ()
    (PMF.uniformOfFintype (BitString 1)) (by intros; rfl)
    (fun _ : Unit => fun _ : BitString 0 × Unit => fun _ => false) precision hp

end CslibFrontierTests.HashedParity
