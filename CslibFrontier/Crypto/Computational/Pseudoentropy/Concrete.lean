/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.WordReduction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Game-Based Bounds for Pseudoentropy Extraction and Prediction

Concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` theorems for the pseudoentropy
extraction and prediction-to-inversion constructions in `Pseudoentropy/`:

* **Repeated Leftover Hash Lemma (`Pseudoentropy.RepeatedExtraction`):**
  `indistinguishableWithin_extractLabels` states the finite Chernoff + leftover hash distinguishing
  bound `2 * exp(-2 s² / (k b²)) + √(2^m · 2 · 2^{-(k δ - s)}) / 2` directly in terms of
  `Game.IndistinguishableWithin` over arbitrary `(Resource, Within)`; and
  `constLabelDistinguisher` / `not_indistinguishableWithin_extractLabels_of_deterministic` give a
  sharp `1 - (2⁻¹)^m` distinguishing attack when conditional label entropy vanishes.
* **Holenstein Lemma 4 Prediction-to-Inversion Bound (`Pseudoentropy.HashReduction`,
  `Pseudoentropy.WordReduction`):**
  `not_succWithin_inversionExperiment_of_matrixPrediction` converts any `MatrixPredictor` beating
  the entropy threshold `1 - H(b | x) - 1 / count` into a concrete `Game.SuccWithin` inversion
  lower bound; `wordPrediction_entropy_le_of_reduction_le` states the conditional finite Holenstein
  entropy-correlation bound over `wordInverter` relative to caller-supplied `(InvWithin, mapRes)`.

Asymptotic hardness statements are not recovered over transition-only time bounds because explicit
halting schedules omit description-size budgets.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for Any
  Hardness*][Holenstein2006], Sections 3.3, 4 (Lemma 4), and 5.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF BitString GoldreichLevin Turing.MultiTapeTM
open scoped NNReal ENNReal

section RepeatedExtractionConcrete

/-- Concrete real-world repeated label extraction game running a Boolean test `test n` on the
observations, public hash seed, and hashed output digest. -/
noncomputable def extractLabelsRealGame {Observation Label Seed : ℕ → Type}
    (source : ∀ n, ProbComp (Observation n × Label n)) (count outputBits : ℕ → ℕ)
    (seed : ∀ n, ProbComp (Seed n)) (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (test : ∀ n, List (Observation n) × Seed n × BitString (outputBits n) → Game) (n : ℕ) :
    Game :=
  (ProbComp.eval (extractLabelsReal (source n) (count n) (seed n) (hash n))).bind (test n)

/-- Concrete ideal-world repeated label extraction game preserving public observations and seed
while replacing the hash digest with uniform bits. -/
noncomputable def extractLabelsIdealGame {Observation Label Seed : ℕ → Type}
    (source : ∀ n, ProbComp (Observation n × Label n)) (count outputBits : ℕ → ℕ)
    (seed : ∀ n, ProbComp (Seed n))
    (test : ∀ n, List (Observation n) × Seed n × BitString (outputBits n) → Game) (n : ℕ) :
    Game :=
  (extractLabelsIdeal (Output := BitString (outputBits n))
    (Prod.fst <$> source n) (count n) (seed n)).bind (test n)

/-- Finite concrete Leftover Hash Lemma (`Game.IndistinguishableWithin`) for arbitrary repetition
count `count n`, min-entropy bit bound `infoBits n`, conditional entropy lower bound `δ n`,
concentration slack `slack n ≥ 0`, and output length `outputBits n`, holding over arbitrary
`(Resource, Within)`. -/
theorem indistinguishableWithin_extractLabels {Resource : Type*}
    {Observation Label Seed : ℕ → Type}
    [∀ n, Finite (Observation n)] [∀ n, Finite (Label n)] [∀ n, Finite (Seed n)]
    (source : ∀ n, ProbComp (Observation n × Label n))
    (count infoBits outputBits : ℕ → ℕ) (δ slack : ℕ → ℝ)
    (hmass : ∀ n value, value ∈ (ProbComp.eval (source n)).support →
      (2 : ℝ) ^ (-(infoBits n : ℝ)) ≤ (ProbComp.eval (source n) value).toReal)
    (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (hhash : ∀ n, IsTwoUniversal (ProbComp.eval (seed n))
      (fun key (values : Fin (count n) → Label n) => hash n key (List.ofFn values)))
    (hentropy : ∀ n, δ n ≤ conditionalEntropy (ProbComp.eval (source n)))
    (hslack : ∀ n, 0 ≤ slack n)
    (Within : ℕ → Resource →
      (∀ n, List (Observation n) × Seed n × BitString (outputBits n) → Game) → Prop) :
    Game.IndistinguishableWithin
      (extractLabelsRealGame source count outputBits seed hash)
      (extractLabelsIdealGame source count outputBits seed) Within
      (fun n _ => Real.toNNReal
        (2 * Real.exp (-2 * (slack n) ^ 2 / (count n * (infoBits n : ℝ) ^ 2)) +
          Real.sqrt ((2 ^ outputBits n : ℝ) *
            (2 * (2 : ℝ) ^ (-(count n * δ n - slack n)))) / 2)) := by
  intro n _ test _
  apply NNReal.coe_le_coe.mp
  rw [Game.advantage_eq_nndist, coe_nndist]
  have h := extractLabels_dist_bind_le (source n) (count n) (infoBits n) (hmass n)
    (seed n) (hash n) (hhash n) (hentropy n) (hslack n) (test n)
  have hcard : (Fintype.card (BitString (outputBits n)) : ℝ) = (2 : ℝ) ^ outputBits n := by
    simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hcard] at h
  exact h.trans (Real.le_coe_toNNReal _)

/-- Deterministic-label distinguisher checking whether the extracted digest equals
`hash n key (List.replicate (count n) (labelFn n))`. -/
noncomputable def constLabelDistinguisher {Observation Label Seed : ℕ → Type}
    (count outputBits : ℕ → ℕ) (labelFn : ∀ n, Label n)
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n)) :
    ∀ n, List (Observation n) × Seed n × BitString (outputBits n) → Game :=
  fun n ⟨_, key, digest⟩ =>
    PMF.pure (decide (digest = hash n key (List.replicate (count n) (labelFn n))))

private theorem constLabelDistinguisher_real_eq_one {Observation Label Seed : ℕ → Type}
    (obsSource : ∀ n, ProbComp (Observation n)) (labelFn : ∀ n, Label n)
    (count outputBits : ℕ → ℕ) (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n)) (n : ℕ) :
    extractLabelsRealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed hash
        (constLabelDistinguisher count outputBits labelFn hash) n = PMF.pure true := by
  simp only [pmf_norm, extractLabelsRealGame, extractLabelsReal, extractLabels,
    constLabelDistinguisher, OracleComp.replicate_map]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun xs hxs => ?_).trans
    (PMF.bind_const _ _)
  have hlen : xs.length = count n := ((ProbComp.mem_support_replicate_iff _ _ _).mp hxs).1
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key _ => ?_).trans
    (PMF.bind_const _ _)
  have hmap : (List.map (fun obs => (obs, labelFn n)) xs).map Prod.snd =
      List.replicate (count n) (labelFn n) := by
    simp only [List.map_map, Function.comp_def, List.map_const', hlen]
  simp only [hmap, decide_true]

private theorem constLabelDistinguisher_ideal_succProbability {Observation Label Seed : ℕ → Type}
    (obsSource : ∀ n, ProbComp (Observation n)) (labelFn : ∀ n, Label n)
    (count outputBits : ℕ → ℕ) (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n)) (n : ℕ) :
    Game.succProbability
      (extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed
        (constLabelDistinguisher count outputBits labelFn hash) n) =
      (2 : ℝ≥0)⁻¹ ^ outputBits n := by
  have hideal : extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits
      seed (constLabelDistinguisher count outputBits labelFn hash) n =
      (ProbComp.eval (seed n)).bind fun key =>
        (PMF.uniformOfFintype (BitString (outputBits n))).bind fun digest =>
          PMF.pure (decide (digest = hash n key (List.replicate (count n) (labelFn n)))) := by
    simp only [pmf_norm, extractLabelsIdealGame, extractLabelsIdeal, constLabelDistinguisher]
    exact PMF.bind_const _ _
  have hinner : ∀ key : Seed n,
      ((PMF.uniformOfFintype (BitString (outputBits n))).bind fun digest =>
        PMF.pure (decide (digest = hash n key (List.replicate (count n) (labelFn n))))) true =
        ((2 : ℝ≥0∞)⁻¹ ^ outputBits n) := by
    intro key
    rw [PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single (hash n key (List.replicate (count n) (labelFn n)))]
    · simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, decide_true, ↓reduceIte, mul_one,
        BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, ENNReal.inv_pow]
    · intro d _ hne
      simp only [PMF.pure_apply, decide_eq_false hne, Bool.true_eq_false, ↓reduceIte, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have htrue : (extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits
      seed (constLabelDistinguisher count outputBits labelFn hash) n) true =
      ((2 : ℝ≥0∞)⁻¹ ^ outputBits n) := by
    rw [hideal, PMF.bind_apply]
    simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability, htrue]
  have hcast : ((2 : ℝ≥0∞)⁻¹ ^ outputBits n) = ((((2 : ℝ≥0)⁻¹ ^ outputBits n : ℝ≥0) : ℝ≥0∞)) := by
    rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  rw [hcast, ENNReal.toNNReal_coe]

/-- Zero-entropy lower-bound attack on repeated extraction: when the source outputs a deterministic
label `labelFn n`, `constLabelDistinguisher` achieves distinguishing advantage
`1 - (2⁻¹) ^ outputBits n`, refuting `Game.IndistinguishableWithin` for any smaller `ε n r₀`. -/
theorem not_indistinguishableWithin_extractLabels_of_deterministic {Resource : Type*}
    {Observation Label Seed : ℕ → Type}
    (obsSource : ∀ n, ProbComp (Observation n)) (labelFn : ∀ n, Label n)
    (count outputBits : ℕ → ℕ) (seed : ∀ n, ProbComp (Seed n))
    (hash : ∀ n, Seed n → List (Label n) → BitString (outputBits n))
    (Within : ℕ → Resource →
      (∀ n, List (Observation n) × Seed n × BitString (outputBits n) → Game) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (constLabelDistinguisher count outputBits labelFn hash))
    (hε : ε n r₀ < 1 - (2 : ℝ≥0)⁻¹ ^ outputBits n) :
    ¬ Game.IndistinguishableWithin
        (extractLabelsRealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed hash)
        (extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed)
        Within ε := by
  let dist : ∀ m, List (Observation m) × Seed m × BitString (outputBits m) → Game :=
    constLabelDistinguisher count outputBits labelFn hash
  intro hind
  have hle := hind n r₀ dist hWithin
  have hadv : Game.advantage
      (extractLabelsRealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed hash
        dist n)
      (extractLabelsIdealGame (fun m => (·, labelFn m) <$> obsSource m) count outputBits seed
        dist n) = 1 - (2 : ℝ≥0)⁻¹ ^ outputBits n := by
    rw [constLabelDistinguisher_real_eq_one, Game.advantage, NNReal.nndist_eq,
      constLabelDistinguisher_ideal_succProbability]
    have hsucc1 : Game.succProbability (PMF.pure true) = 1 := by
      simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
    have hpowLe : (2 : ℝ≥0)⁻¹ ^ outputBits n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    rw [hsucc1, tsub_eq_zero_of_le hpowLe, max_eq_left zero_le]
  rw [hadv] at hle
  exact not_lt_of_ge hle hε

end RepeatedExtractionConcrete

section MatrixPredictionAndWordReduction

/-- Concrete inversion lower-bound refutation from Holenstein's Lemma 4 ([Holenstein2006], Lemma 4):
if `predictor` beats `1 - H(b | x) - 1 / count n` at parameter `n`, then `Game.SuccWithin` fails for
any budget admitting `matrixInverter` at `(n, r₀)` with error below
`Real.toNNReal (1 / (128 * count n * (dyadicSize (16 * count n) : ℝ) ^ 2))`. -/
theorem not_succWithin_inversionExperiment_of_matrixPrediction {Resource : Type*}
    {inBits count prec : ℕ → ℕ} [∀ n, NeZero (count n)]
    {Image : ℕ → Type} [∀ n, Finite (Image n)] [∀ n, DecidableEq (Image n)]
    (f : ∀ n, BitString (inBits n) → Image n)
    (Within : ℕ → Resource → (∀ n, Image n → PMF (BitString (inBits n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hcount : inBits n + 6 ≤ count n) (hp : 8 * count n ≤ prec n)
    (predictor : MatrixPredictor (inBits n) (count n) (Image n))
    (hpred : 1 - conditionalEntropy (HashPair.joint (count := count n) (f n)) -
        1 / (count n : ℝ) ≤
      2 * (Game.succProbability (matrixPrediction (f n) predictor) : ℝ) - 1)
    (hWithin : Within n r₀ fun m =>
      if hm : m = n then hm ▸ matrixInverter (f n) predictor (prec n)
      else fun _ => PMF.pure 0)
    (hε : ε n r₀ <
      Real.toNNReal (1 / (128 * count n * (dyadicSize (16 * count n) : ℝ) ^ 2))) :
    ¬ Game.SuccWithin
        (fun adv m => inversionExperiment (PMF.uniformOfFintype _) (f m) (adv m)) Within ε := by
  let invAdv : ∀ m, Image m → PMF (BitString (inBits m)) := fun m =>
    if hm : m = n then hm ▸ matrixInverter (f n) predictor (prec n) else fun _ => PMF.pure 0
  intro hsucc
  have hle := hsucc n r₀ invAdv hWithin
  dsimp only at hle
  have hgeR := matrixInverter_success_ge (f n) hcount predictor (prec n) hp
    (by simpa only [Game.coe_succProbability] using hpred)
  have hge : Real.toNNReal (1 / (128 * count n * (dyadicSize (16 * count n) : ℝ) ^ 2)) ≤
      Game.succProbability (inversionExperiment (PMF.uniformOfFintype _) (f n)
        (matrixInverter (f n) predictor (prec n))) := by
    rw [← NNReal.coe_le_coe, Game.coe_succProbability]
    exact (Real.coe_toNNReal _ (by positivity)).le.trans hgeR
  have heq : invAdv n = matrixInverter (f n) predictor (prec n) := by
    simp only [invAdv, dite_true]
  rw [heq] at hle
  exact not_lt_of_ge (hge.trans hle) hε

/-- Conditional concrete reduction step helper: under a `Game.SuccWithin` inversion bound `ε`
for `inversionGame f` over caller-supplied `(InvWithin, mapRes)`, any word distinguisher
realized by `(c, d, evaluate)` satisfies Holenstein's finite correlation-entropy bound against
`ε n (mapRes n r)`. Does not recover asymptotic security from transition-only schedules. -/
theorem wordPrediction_entropy_le_of_reduction_le {InvResource PredResource : Type*}
    {n imageLength : ℕ} {Image : Type*} [Finite Image]
    (f : List Bool → List Bool) (finiteFunction : BitString n → Image)
    (encodeImage : Image ↪ List Bool)
    (hf : ∀ x, f (List.ofFn x) = encodeImage (finiteFunction x))
    (hlength : ∀ image, (encodeImage image).length = imageLength)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (hp : 8 * HashPair.hashCount n ≤ precision degree n)
    (InvWithin : ℕ → InvResource → Inverter → Prop)
    (PredWithin : ℕ → PredResource → Distinguisher → Prop)
    (mapRes : ℕ → PredResource → InvResource) (ε : ℕ → InvResource → ℝ≥0)
    (hinv : Game.SuccWithin (fun adv m => ProbComp.eval (inversionGame f adv m)) InvWithin ε)
    (adversary : Distinguisher) {r : PredResource}
    (hrealize : ∀ m input budget,
      c * ((encProd encUnary encBits (m, input)).length + 1) ^ d ≤ budget →
      ProbComp.eval (adversary m input) =
        (uniformList budget).map (evaluate (m, input)))
    (hpred : PredWithin n r adversary)
    (hwithin : PredWithin n r adversary →
      InvWithin n (mapRes n r) (HashPair.wordInverter f evaluate c d degree)) :
    2 * (Game.succProbability (ProbComp.eval (predictionGame (HashPair.sample f) adversary n)) :
        ℝ) - 1 +
      conditionalEntropy (HashPair.joint (count := HashPair.hashCount n) finiteFunction) ≤
      1 - 2 / (HashPair.hashCount n : ℝ) +
        128 * (dyadicSize (16 * HashPair.hashCount n) : ℝ) ^ 2 * ε n (mapRes n r) := by
  have hword := HashPair.word_prediction_entropy_le f finiteFunction encodeImage hf hlength
    adversary evaluate c d hrealize degree hp
  have hs := hinv n (mapRes n r) (HashPair.wordInverter f evaluate c d degree) (hwithin hpred)
  dsimp only at hs
  have hsR : (Game.succProbability
      (ProbComp.eval (inversionGame f (HashPair.wordInverter f evaluate c d degree) n)) : ℝ) ≤
      ε n (mapRes n r) := NNReal.coe_le_coe.mpr hs
  rw [Game.coe_succProbability] at hsR
  have hscale : (0 : ℝ) ≤ 128 * (dyadicSize (16 * HashPair.hashCount n) : ℝ) ^ 2 := by positivity
  simp only [Game.coe_succProbability]
  exact hword.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsR hscale))

end MatrixPredictionAndWordReduction

end Cslib.Crypto.Pseudoentropy
