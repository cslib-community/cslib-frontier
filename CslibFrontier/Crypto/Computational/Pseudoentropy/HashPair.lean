/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Parameters
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.UniformNat
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.LinearHash
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Guessing
import CslibFrontier.Probability.HashIsolation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SumRing
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The hashed parity pair and its finite prediction-to-inversion reduction

This module defines the hashed parity pair (`HashPair.joint`, `HashPair.sample`, `HashPair.pair`),
proves its conditional-entropy upper bound and strict PPT sampling certificate, and establishes
the finite prediction-to-inversion bounds via digest guessing and Goldreich--Levin decoding
(`guessInverter`, `matrixInverter`).

Revealing a function image, a random hash length, a public Boolean matrix, the corresponding hash
prefix, and an independent parity query leaves the inner-product label hard to predict past its
conditional entropy threshold. Splitting a leaked matrix hash into an almost uniform prefix and a
short suffix lets `matrixInverter` guess the entire digest uniformly and invoke Goldreich--Levin
without knowing the split point or fiber size. `Pseudoentropy.OneWay` implements this inverter as
a strict PPT word program and derives the asymptotic prediction gap from one-wayness.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.guessInverter`: guess the digest and run Goldreich–Levin.
* `Cslib.Crypto.Pseudoentropy.HashPair.Observation`: the five named public fields.
* `Cslib.Crypto.Pseudoentropy.HashPair.encObservation`: their word encoding, with a unary index.
* `Cslib.Crypto.Pseudoentropy.HashPair.joint`: the complete finite hashed-parity experiment.
* `Cslib.Crypto.Pseudoentropy.HashPair.sample`: its executable sampler.
* `Cslib.Crypto.Pseudoentropy.HashPair.pair`: package the exact law and efficiency certificate.
* `Cslib.Crypto.Pseudoentropy.matrixPrediction`: prediction from a leaked matrix hash.
* `Cslib.Crypto.Pseudoentropy.matrixInverter`: one inverter for all fibers and hash lengths.

## Main results

* `Cslib.Crypto.Pseudoentropy.correlation_le_guessInverter`: prediction-to-inversion bound.
* `Cslib.Probability.IsTwoUniversal.fiber_correlation_le_guessInverter`: specialize to a uniform
  fiber without regularity assumptions.
* `Cslib.Crypto.Pseudoentropy.HashPair.conditionalEntropy_joint_le`: the entropy upper bound.
* `Cslib.Crypto.Pseudoentropy.HashPair.isPPTOn_sample`: uniform strict PPT sampling.
* `Cslib.Crypto.Pseudoentropy.HashPair.eval_sample`: exact agreement of the two representations.
* `Cslib.Crypto.Pseudoentropy.matrixPrediction_entropy_le_of_coins`: entropy threshold with
  independent saved predictor randomness.
* `Cslib.Crypto.Pseudoentropy.matrixInverter_success_ge`: the resulting polynomial loss.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Section 4, equations (4) and (5), Lemmas 3 and 4, Games 1--5.
  We use Boolean matrices in place of field multiplication, sample the hash length uniformly in a
  dyadic range, and use decoder success as the nonnegative game score.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, reusing the
pinned finite-PMF distance, shared bit-string and tidy machine APIs, and shared decoder.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF BitString GoldreichLevin

variable {n : ℕ} {Image Seed Digest : Type*} [DecidableEq Image]

/-- Guess the entire leakage and run the Goldreich–Levin decoder. Its behavior is independent of
the prefix/suffix split used to analyze it. `seed` may include saved predictor coins. -/
noncomputable def guessInverter [Fintype Digest] [Nonempty Digest]
    (f : BitString n → Image) (predictor : Seed → Digest → BitString n → Bool)
    (seed : PMF Seed) (precision : ℕ) (image : Image) : PMF (BitString n) :=
  seed.bind fun s => (PMF.uniformOfFintype Digest).bind fun digest =>
    invertFixed f (predictor s digest) (maskCount n precision) image

/-- Re-encoding the guessed digest by an equivalence preserves the inverter exactly. -/
theorem guessInverter_equiv [Fintype Digest] [Nonempty Digest]
    {Other : Type*} [Fintype Other] [Nonempty Other]
    (f : BitString n → Image) (predictor : Seed → Digest → BitString n → Bool)
    (seed : PMF Seed) (precision : ℕ) (image : Image) (e : Other ≃ Digest) :
    guessInverter f (fun s digest => predictor s (e digest)) seed precision image =
      guessInverter f predictor seed precision image := by
  unfold guessInverter
  congr 1 with s : 1
  rw [← uniformOfFintype_map_equiv e, PMF.bind_map]
  rfl

/-- Guessing the leakage converts parity correlation into inversion success. Only its prefix
must be statistically close to uniform; its suffix costs the number of possible guesses. -/
theorem correlation_le_guessInverter [Fintype Seed]
    {Prefix Suffix : Type*} [Fintype Prefix] [Fintype Suffix]
    [Nonempty Prefix] [Nonempty Suffix]
    (f : BitString n → Image) (image : Image) (source : PMF (BitString n))
    (hsource : ∀ x ∈ source.support, f x = image)
    (predictor : Seed → Prefix × Suffix → BitString n → Bool)
    (seed : PMF Seed) (hash : Seed → BitString n → Prefix × Suffix)
    (precision : ℕ) (hp : 0 < precision) :
    (∑ s, (seed s).toReal * ∑ x, (source x).toReal *
      (2 * agreement (predictor s (hash s x)) x - 1)) ≤
      1 / (precision : ℝ) +
      4 * dist (seededHash seed source (fun s x => (hash s x).1))
        (seed.bind (fun s => (PMF.uniformOfFintype Prefix).map (s, ·))) +
      2 * Fintype.card Suffix *
        (((guessInverter f predictor seed precision image).map
          (fun x => f x == image)) true).toReal := by
  let success (s : Seed) (digest : Prefix × Suffix) : ℝ :=
    (((invertFixed f (predictor s digest) (maskCount n precision) image).map
      (fun x => f x == image)) true).toReal
  have hsuccess (s : Seed) (digest : Prefix × Suffix) :
      0 ≤ success s digest ∧ success s digest ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩
  have hpoint (s : Seed) (x : BitString n) :
      (source x).toReal * (2 * agreement (predictor s (hash s x)) x - 1) ≤
        (source x).toReal * (1 / (precision : ℝ) + 2 * success s (hash s x)) := by
    rcases eq_or_ne (source x) 0 with hx | hx
    · simp [hx]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simpa only [hsource x ((PMF.mem_support_iff _ _).2 hx), success] using
        correlation_le_invertFixed f (predictor s (hash s x)) x precision hp
  have hprediction :
      (∑ s, (seed s).toReal * ∑ x, (source x).toReal *
        (2 * agreement (predictor s (hash s x)) x - 1)) ≤
      1 / (precision : ℝ) + 2 *
        ∑ s, (seed s).toReal * ∑ x, (source x).toReal * success s (hash s x) :=
    sum_le_affine seed fun s =>
      (Finset.sum_le_sum fun x _ => hpoint s x).trans_eq (sum_affine source _ _ _)
  have hguess := score_le_uniform_guess (seededHash seed source hash) seed success hsuccess
  simp only [pmf_norm, seededHash, sum_bind_mul, sum_map_mul] at hguess
  have hprob : (((guessInverter f predictor seed precision image).map
      (fun x => f x == image)) true).toReal =
      ∑ s, (seed s).toReal * ∑ digest,
        (PMF.uniformOfFintype (Prefix × Suffix) digest).toReal * success s digest := by
    simp only [guessInverter, PMF.map_bind, bind_apply_toReal, success]
  rw [hprob]
  dsimp only [seededHash]
  nlinarith

/-- Universal hashing supplies the prefix error in the prediction-to-inversion bound. -/
theorem _root_.Cslib.Probability.IsTwoUniversal.correlation_le_guessInverter [Fintype Seed]
    {Prefix Suffix : Type*} [Fintype Prefix] [Fintype Suffix]
    [Nonempty Prefix] [Nonempty Suffix]
    (f : BitString n → Image) (image : Image) (source : PMF (BitString n))
    (hsource : ∀ x ∈ source.support, f x = image)
    (predictor : Seed → Prefix × Suffix → BitString n → Bool)
    {seed : PMF Seed} {hash : Seed → BitString n → Prefix × Suffix}
    (hhash : IsTwoUniversal seed (fun s x => (hash s x).1))
    (precision : ℕ) (hp : 0 < precision) :
    (∑ s, (seed s).toReal * ∑ x, (source x).toReal *
      (2 * agreement (predictor s (hash s x)) x - 1)) ≤
      1 / (precision : ℝ) +
      2 * Real.sqrt (Fintype.card Prefix * collisionProbability source) +
      2 * Fintype.card Suffix *
        (((guessInverter f predictor seed precision image).map
          (fun x => f x == image)) true).toReal := by
  linarith [Pseudoentropy.correlation_le_guessInverter
    f image source hsource predictor seed hash precision hp, hhash.leftover_hash source]

open Classical in
/-- On a uniform fiber, the extraction error depends on its size. No regularity assumption
is made about the other fibers of the function. -/
theorem _root_.Cslib.Probability.IsTwoUniversal.fiber_correlation_le_guessInverter [Fintype Seed]
    {Prefix Suffix : Type*} [Fintype Prefix] [Fintype Suffix]
    [Nonempty Prefix] [Nonempty Suffix]
    (f : BitString n → Image) (image : Image) [Nonempty {x // f x = image}]
    (predictor : Seed → Prefix × Suffix → BitString n → Bool)
    {seed : PMF Seed} {hash : Seed → BitString n → Prefix × Suffix}
    (hhash : IsTwoUniversal seed (fun s x => (hash s x).1))
    (precision : ℕ) (hp : 0 < precision) :
    (∑ s, (seed s).toReal * ∑ x : {x // f x = image},
      (PMF.uniformOfFintype {x // f x = image} x).toReal *
        (2 * agreement (predictor s (hash s x)) x - 1)) ≤
      1 / (precision : ℝ) +
      2 * Real.sqrt (Fintype.card Prefix / (Nat.card {x // f x = image} : ℝ)) +
      2 * Fintype.card Suffix *
        (((guessInverter f predictor seed precision image).map
          (fun x => f x == image)) true).toReal := by
  let source := (PMF.uniformOfFintype {x // f x = image}).map Subtype.val
  have hsource : ∀ x ∈ source.support, f x = image := by
    simp only [source, PMF.support_map, Set.forall_mem_image]
    exact fun ⦃preimage⦄ _ => preimage.property
  have h := IsTwoUniversal.correlation_le_guessInverter
    f image source hsource predictor hhash precision hp
  simpa only [source, sum_map_mul,
    collisionProbability_map_of_injective _ _ Subtype.val_injective,
    collisionProbability_uniform, Nat.card_eq_fintype_card, div_eq_mul_inv] using h

end Cslib.Crypto.Pseudoentropy

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.HashPair

open Cslib.ProbComp Cslib.Probability Cslib.Probability.PMF BitString Turing.MultiTapeTM

/-- The number of possible hash lengths. Six extra lengths leave room for the truncation
threshold in the inversion proof; rounding up makes sampling exact with fair bits. -/
def hashCount (n : ℕ) : ℕ := dyadicSize (n + 6)

instance (n : ℕ) : NeZero (hashCount n) := inferInstanceAs (NeZero (dyadicSize (n + 6)))

/-- Every fiber's logarithmic size plus six lies inside the sampled hash range. -/
theorem hashCount_ge (n : ℕ) : n + 6 ≤ hashCount n := (lt_dyadicSize (n + 6)).le

/-- The enlarged hash range is still linear in the input length. -/
theorem hashCount_le (n : ℕ) : hashCount n ≤ 2 * (n + 7) := dyadicSize_le (n + 6)

/-- Sampling among the enlarged hash lengths requires only a polynomial range. -/
@[fun_prop] theorem hashCount_polynomiallyBounded : PolynomiallyBounded hashCount :=
  dyadicSize_polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 6))

/-- Compute the sampling range from an efficiently available unary parameter. -/
@[fun_prop]
theorem computableInPolyTime_hashCount {α : Type} {encode : α ↪ List Bool}
    {parameter : α → ℕ} (hparameter : ComputableInPolyTime parameter encode encUnary) :
    ComputableInPolyTime (fun a => hashCount (parameter a)) encode encUnary :=
  (hparameter.unary_add' (.const 6)).trans .unary_dyadicSize

/-- A flat matrix seed and an independent parity query, both retained in the public output. -/
abbrev Seed (n count : ℕ) := BitString (count * n) × BitString n

/-- The information revealed by the hashed parity experiment. The digest contains exactly the
number of bits selected by the public index. -/
structure Observation (n count : ℕ) (Image : Type*) where
  /-- The image of the hidden input under the function being inverted. -/
  image : Image
  /-- The sampled index; the number of revealed hash bits is `index.val + 1`. -/
  index : Fin count
  /-- The complete public matrix, flattened row by row. -/
  matrix : BitString (count * n)
  /-- The hash of the hidden input under the selected initial rows. -/
  digest : BitString (index.val + 1)
  /-- The independent query whose inner product with the input is hidden. -/
  query : BitString n

private def observationEquiv {n count : ℕ} {Image : Type*} :
    Observation n count Image ≃
      (Σ i : Fin count, Seed n count × Image × BitString (i.val + 1)) where
  toFun observation :=
    ⟨observation.index, (observation.matrix, observation.query),
      observation.image, observation.digest⟩
  invFun := fun ⟨index, (matrix, query), image, digest⟩ => ⟨image, index, matrix, digest, query⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {n count : ℕ} {Image : Type*} [Finite Image] : Finite (Observation n count Image) :=
  Finite.of_equiv _ observationEquiv.symm

section

variable {n count : ℕ} {Image : Type*}

/-- Encode the image, unary index, matrix bits, digest bits and query bits in that order.
Every field except the final query is self-delimited. -/
enc_structure encObservation (encodeImage : Image ↪ List Bool) : Observation n count Image where
  image : encodeImage using encodeImage.injective,
  index : ((Fin.valEmbedding (n := count)).trans encUnary),
  matrix : (encBitString (count * n)),
  digest : List.ofFn using List.ofFn_injective,
  query : (encBitString n)

end

/-- Hash with the requested initial rows of the public matrix. -/
def prefixHash {n count : ℕ} (i : Fin count) (seed : Seed n count) (x : BitString n) :
    BitString (i.val + 1) :=
  LinearHash.hash (blocksEquiv seed.1 ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x

/-- The query can be included in the public seed without changing hash universality. -/
theorem prefixHash_isTwoUniversal {n count : ℕ} (i : Fin count) :
    IsTwoUniversal (PMF.uniformOfFintype (Seed n count)) (prefixHash i) := by
  refine IsUniversalHash.precompose_seed _ Prod.fst (hash := fun matrix =>
    LinearHash.hash (blocksEquiv (m := count) (k := n) matrix ∘
      Fin.castLE (Nat.succ_le_of_lt i.isLt))) ?_
  rw [uniformOfFintype_prod_map_fst]
  refine IsUniversalHash.precompose_seed _ (blocksEquiv (m := count) (k := n)) (hash := fun rows =>
    LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt))) ?_
  rw [uniformOfFintype_map_equiv]
  exact LinearHash.isTwoUniversal_prefix (Nat.succ_le_of_lt i.isLt)

/-- The public observation and hidden parity bit under independent uniform inputs. -/
noncomputable def joint {n count : ℕ} [NeZero count] {Image : Type*}
    (f : BitString n → Image) : PMF (Observation n count Image × Bool) :=
  (PMF.uniformOfFintype (Fin count)).bind (fun i =>
    (PMF.uniformOfFintype (Seed n count)).bind (fun (matrix, query) =>
      (PMF.uniformOfFintype (BitString n)).map (fun x =>
        (({ image := f x, index := i, matrix, digest := prefixHash i (matrix, query) x,
            query } : Observation n count Image), x ⬝ᵥ query))))

/-- Holenstein's entropy bound for the complete hashed parity experiment. No regularity,
injectivity, or computational hardness of the function is assumed. -/
theorem conditionalEntropy_joint_le {n count : ℕ} [NeZero count]
    {Image : Type*} [Finite Image] (f : BitString n → Image) :
    conditionalEntropy (joint (count := count) f) ≤
      ((∑ x, Real.logb 2 (Nat.card {y // f y = f x})) / (2 : ℝ) ^ n + 2) / count := by
  refine (conditionalEntropy_map_fst_ge (joint (count := count) f) observationEquiv).trans ?_
  simpa only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def, observationEquiv,
    Equiv.coe_fn_mk, PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    conditionalEntropy_random_hash_le count
      (PMF.uniformOfFintype (Seed n count)) (PMF.uniformOfFintype (BitString n))
      f prefixHash prefixHash_isTwoUniversal (fun _ seed x => x ⬝ᵥ seed.2)

/-- Self-delimiting encoding of the five public fields. -/
def wordObservation (image : List Bool) (index : ℕ) (matrix digest query : List Bool) : List Bool :=
  encProd encBits (encProd encUnary (encProd encBits (encProd encBits encBits)))
    (image, index, matrix, digest, query)

/-- Assemble the public fields using the ordinary tuple encoding. -/
@[fun_prop]
theorem computableInPolyTime_wordObservation {α : Type} {encode : α ↪ List Bool}
    {image matrix digest query : α → List Bool} {index : α → ℕ}
    (himage : ComputableInPolyTime image encode encBits)
    (hindex : ComputableInPolyTime index encode encUnary)
    (hmatrix : ComputableInPolyTime matrix encode encBits)
    (hdigest : ComputableInPolyTime digest encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime (fun a => wordObservation (image a) (index a)
      (matrix a) (digest a) (query a)) encode encBits :=
  (himage.prod (hindex.prod (hmatrix.prod (hdigest.prod hquery)))).trans (.of_eq fun _ => rfl)

/-- Write a finite observation using any image map, without assuming that map is injective.
For an injective image encoding this is exactly `encObservation`. -/
def encodeObservation {n count : ℕ} {Image : Type*} (encodeImage : Image → List Bool)
    (observation : Observation n count Image) : List Bool :=
  wordObservation (encodeImage observation.image) observation.index.val
    (List.ofFn observation.matrix) (List.ofFn observation.digest) (List.ofFn observation.query)

/-- Sample the hashed parity pair using only fair bits and ordinary word operations. -/
noncomputable def sample (f : List Bool → List Bool) (n : ℕ) : ProbComp (List Bool × Bool) := do
  let index ← sampleDyadicIndex (n + 6)
  let matrix ← sampleList (hashCount n * n)
  let query ← sampleList n
  let input ← sampleList n
  return (wordObservation (f input) index matrix
    (LinearHash.wordHash (index + 1) matrix input) query,
    listDot input query)

/-- The construction is strict PPT whenever the given function is polynomial time. -/
@[program_certificate]
theorem isPPTOn_sample (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) :
    IsPPTOn encUnary (encProd encBits encBool) (sample f) := by
  realize_ppt [sample]

/-- The executable observation and hidden bit have exactly the finite joint distribution. -/
theorem eval_sample {n : ℕ} {Image : Type*} (f : List Bool → List Bool)
    (finiteFunction : BitString n → Image) (encodeImage : Image → List Bool)
    (hf : ∀ x, f (List.ofFn x) = encodeImage (finiteFunction x)) :
    ProbComp.eval (sample f n) =
      (joint (count := hashCount n) finiteFunction).map
        (fun pair => (encodeObservation encodeImage pair.1, pair.2)) := by
  have hhash (i : Fin (hashCount n)) (matrix : BitString (hashCount n * n)) (x : BitString n) :
      LinearHash.wordHash (i.val + 1) (List.ofFn matrix) (List.ofFn x) =
        List.ofFn (LinearHash.hash
          (blocksEquiv matrix ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) := by
    rw [LinearHash.wordHash_eq_ofFn, block_ofList_prefix (Nat.succ_le_of_lt i.isLt),
      ofList_ofFn]; rfl
  have hindex : ProbComp.eval (sampleDyadicIndex (n + 6)) =
      (PMF.uniformOfFintype (Fin (hashCount n))).map Fin.val := eval_sampleDyadicIndex (n + 6)
  simp only [pmf_norm, sample, eval_sampleList, hindex, joint, Seed, ← PMF.uniformOfFintype_prod,
    uniformList]
  simp only [Function.comp_def, hf, hhash, encodeObservation, prefixHash,
    listDot_ofFn, PMF.map]

/-- Package the efficient sampler with its finite observation type and exact joint law.
The image representation is needed for entropy bookkeeping, not as an extra algorithmic oracle. -/
noncomputable def pair {Image : ℕ → Type} [∀ n, Finite (Image n)]
    (f : List Bool → List Bool) (hf : ComputableInPolyTime f encBits encBits)
    (finiteFunction : ∀ n, BitString n → Image n) (encodeImage : ∀ n, Image n ↪ List Bool)
    (hencode : ∀ n x, f (List.ofFn x) = encodeImage n (finiteFunction n x)) : SamplablePair where
  Observation n := Observation n (hashCount n) (Image n)
  encode n := encObservation (encodeImage n)
  joint n := joint (finiteFunction n)
  sample := sample f
  efficient := isPPTOn_sample f hf
  eval_sample n := eval_sample f (finiteFunction n) (encodeImage n) (hencode n)

end Cslib.Crypto.Pseudoentropy.HashPair

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Probability.PMF BitString GoldreichLevin

/-- The parity predictor receives the image, length, full public matrix, and leaked digest. -/
abbrev MatrixPredictor (n count : ℕ) (Image : Type*) :=
  Image → (i : Fin count) → (Fin count → BitString n) → BitString (i.val + 1) →
    BitString n → Bool

/-- The prediction game for the hashed parity construction, with uniform matrices. -/
noncomputable def matrixPrediction {n count : ℕ} [NeZero count] {Image : Type*}
    (f : BitString n → Image) (predictor : MatrixPredictor n count Image) : PMF Bool := do
  let x ← PMF.uniformOfFintype (BitString n)
  let i ← PMF.uniformOfFintype (Fin count)
  let rows ← PMF.uniformOfFintype (Fin count → BitString n)
  (PMF.uniformOfFintype (BitString n)).map fun query =>
    predictor (f x) i rows
      (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x) query == x ⬝ᵥ query

/-- The inverter guesses a length, matrix, and digest, then invokes the common decoder. -/
noncomputable def matrixInverter {n count : ℕ} [NeZero count] {Image : Type*}
    [DecidableEq Image] (f : BitString n → Image) (predictor : MatrixPredictor n count Image)
    (precision : ℕ) (image : Image) : PMF (BitString n) := do
  let i ← PMF.uniformOfFintype (Fin count)
  guessInverter f (predictor image i) (PMF.uniformOfFintype (Fin count → BitString n))
    precision image

/-- A digest at most six bits longer than the logarithmic fiber size can be split into
an almost uniform prefix and a suffix with polynomially many guesses. This split is used only
in the proof; neither the inverter nor the predictor is given the fiber size. -/
theorem exists_short_hash_split (size width count : ℕ) (hsize : 0 < size) (hcount : 0 < count)
    (hwidth : width ≤ Nat.log 2 size + 6) :
    ∃ initial rest, width = initial + rest ∧
      (if initial = 0 then 0 else 2 * Real.sqrt ((2 : ℝ) ^ initial / size)) ≤
        1 / (8 * (count : ℝ)) ∧
      (2 : ℝ) ^ (rest + 1) ≤ 128 * (dyadicSize (16 * count) : ℝ) ^ 2 := by
  let margin := 2 * (Nat.log 2 (16 * count) + 1)
  let initial := min width (Nat.log 2 size - margin)
  have hpower : (2 : ℝ) ^ margin = (dyadicSize (16 * count) : ℝ) ^ 2 := by
    simp only [margin, dyadicSize, Nat.cast_pow, Nat.cast_ofNat, pow_mul, mul_comm 2]
  refine ⟨initial, width - initial, by dsimp [initial]; omega, ?_, ?_⟩
  · split_ifs with hzero
    · positivity
    · have hsizePow : (2 : ℝ) ^ initial * (dyadicSize (16 * count) : ℝ) ^ 2 ≤ size := by
        rw [← hpower, ← pow_add]
        exact_mod_cast (Nat.pow_le_pow_right two_pos (by dsimp [initial] at *; omega)).trans
          (Nat.pow_log_le_self 2 hsize.ne')
      have hscale : (0 : ℝ) < dyadicSize (16 * count) := by
        exact_mod_cast dyadicSize_pos (16 * count)
      have hroot : Real.sqrt ((2 : ℝ) ^ initial / size) ≤ 1 / (dyadicSize (16 * count) : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ (by exact_mod_cast hsize)).mpr ?_⟩
        simpa only [div_pow, one_pow, div_mul_eq_mul_div, one_mul] using
          (le_div_iff₀ (sq_pos_of_pos hscale)).mpr hsizePow
      have hinv := one_div_le_one_div_of_le (b := (dyadicSize (16 * count) : ℝ))
        (by exact_mod_cast Nat.mul_pos (by decide) hcount : (0 : ℝ) < 16 * count)
        (by exact_mod_cast (lt_dyadicSize (16 * count)).le)
      have hcancel : 2 * (1 / (16 * (count : ℝ))) = 1 / (8 * count) := by ring
      linarith only [hroot, hinv, hcancel]
  · calc (2 : ℝ) ^ (width - initial + 1)
      _ ≤ (2 : ℝ) ^ (margin + 7) :=
        pow_le_pow_right₀ (by norm_num)
          (by dsimp [initial]; omega)
      _ = _ := by rw [pow_add, hpower]; norm_num; ring

open Classical in
/-- On each fiber, prediction from a matrix hash is bounded by the decoder's accuracy,
the prefix extraction error, and inversion with a uniform digest guess. The public matrix may
contain additional unused rows. -/
theorem matrix_fiber_correlation_le {n count initial rest : ℕ} {Image : Type*}
    [DecidableEq Image] (f : BitString n → Image) (image : Image)
    [Nonempty {x // f x = image}] (hlen : initial + rest ≤ count)
    (predictor : (Fin count → BitString n) → BitString (initial + rest) → BitString n → Bool)
    (precision : ℕ) (hp : 0 < precision) :
    (∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
      ∑ x : {x // f x = image}, (PMF.uniformOfFintype {x // f x = image} x).toReal *
        (2 * agreement (predictor rows
          (LinearHash.hash (rows ∘ Fin.castLE hlen) x)) x - 1)) ≤
      1 / (precision : ℝ) +
      (if initial = 0 then 0 else
        2 * Real.sqrt ((2 : ℝ) ^ initial / Nat.card {x // f x = image})) +
      2 ^ (rest + 1) *
        (((guessInverter f predictor (PMF.uniformOfFintype (Fin count → BitString n))
          precision image).map (fun x => f x == image)) true).toReal := by
  let seed := PMF.uniformOfFintype (Fin count → BitString n)
  let source := (PMF.uniformOfFintype {x // f x = image}).map Subtype.val
  let append := Fin.appendEquiv (α := Bool) initial rest
  let hash (rows : Fin count → BitString n) x :=
    append.symm (LinearHash.hash (rows ∘ Fin.castLE hlen) x)
  have hsource : ∀ x ∈ source.support, f x = image := by
    simp only [source, PMF.support_map, Set.forall_mem_image]
    exact fun ⦃preimage⦄ _ => preimage.property
  have h := correlation_le_guessInverter f image source hsource
    (fun rows digest => predictor rows (append digest)) seed hash precision hp
  have hprefix : 4 * dist (seededHash seed source (fun rows x => (hash rows x).1))
      (seed.bind (fun rows => (PMF.uniformOfFintype (BitString initial)).map (rows, ·))) ≤
      if initial = 0 then 0 else
        2 * Real.sqrt ((2 : ℝ) ^ initial / Nat.card {x // f x = image}) := by
    split_ifs with hzero
    · subst initial
      rw [seededHash_eq_uniform_of_subsingleton, dist_self, mul_zero]
    · have hhash : IsTwoUniversal seed (fun rows x => (hash rows x).1) :=
        LinearHash.isTwoUniversal_prefix (by omega : initial ≤ count)
      have hdist := hhash.leftover_hash source
      simp only [source, collisionProbability_map_of_injective _ _ Subtype.val_injective,
        collisionProbability_uniform,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        ← div_eq_mul_inv] at hdist
      rw [Nat.card_eq_fintype_card]
      dsimp only [source]
      linarith only [hdist]
  simp only [source, sum_map_mul, hash, Equiv.apply_symm_apply,
    guessInverter_equiv f predictor seed precision image append, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ'] at h
  dsimp only [seed] at h hprefix
  linarith only [h, hprefix]

open Classical in
/-- A hash within six bits of the logarithmic fiber size has a uniform polynomial reduction
loss. This one inverter works for every fiber; their sizes determine only its analysis. -/
theorem matrix_fiber_correlation_le_of_length {n count width : ℕ} {Image : Type*}
    [DecidableEq Image] (f : BitString n → Image) (image : Image)
    [Nonempty {x // f x = image}] (hcount : 0 < count) (hlen : width ≤ count)
    (hwidth : width ≤ Nat.log 2 (Nat.card {x // f x = image}) + 6)
    (predictor : (Fin count → BitString n) → BitString width → BitString n → Bool)
    (precision : ℕ) (hp : 8 * count ≤ precision) :
    (∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
      ∑ x : {x // f x = image}, (PMF.uniformOfFintype {x // f x = image} x).toReal *
        (2 * agreement (predictor rows
          (LinearHash.hash (rows ∘ Fin.castLE hlen) x)) x - 1)) ≤
      1 / (4 * (count : ℝ)) + 128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
        (((guessInverter f predictor (PMF.uniformOfFintype (Fin count → BitString n))
          precision image).map (fun x => f x == image)) true).toReal := by
  obtain ⟨initial, rest, rfl, herror, hguess⟩ :=
    exists_short_hash_split _ width count Nat.card_pos hcount hwidth
  have h := matrix_fiber_correlation_le f image hlen predictor precision
    (Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hcount) hp)
  have haccuracy := one_div_le_one_div_of_le (b := (precision : ℝ))
    (by exact_mod_cast Nat.mul_pos (by decide) hcount : (0 : ℝ) < 8 * count) (by exact_mod_cast hp)
  have hweighted := mul_le_mul_of_nonneg_right hguess (ENNReal.toReal_nonneg
    (a := ((guessInverter f predictor
      (PMF.uniformOfFintype (Fin count → BitString n)) precision image).map
        (fun x => f x == image)) true))
  have hcancel : 1 / (8 * (count : ℝ)) + 1 / (8 * count) = 1 / (4 * count) := by ring
  linarith only [h, herror, haccuracy, hweighted, hcancel]

open Classical in
/-- Averaging all hash lengths removes the restriction on digest size. A range at least
`n + 6` makes the truncation threshold valid even for the largest possible fiber. -/
theorem matrix_fiber_mean_correlation_le {n count : ℕ} [NeZero count] {Image : Type*}
    [DecidableEq Image] (f : BitString n → Image) (image : Image)
    [Nonempty {x // f x = image}] (hcount : n + 6 ≤ count)
    (predictor : MatrixPredictor n count Image) (precision : ℕ) (hp : 8 * count ≤ precision) :
    (∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
      ∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
        ∑ x : {x // f x = image}, (PMF.uniformOfFintype {x // f x = image} x).toReal *
          (2 * agreement (predictor image i rows
            (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x - 1)) ≤
      1 - ((Nat.log 2 (Nat.card {x // f x = image}) : ℝ) + 6) / count +
        1 / (4 * (count : ℝ)) + 128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
        (((matrixInverter f predictor precision image).map
          (fun x => f x == image)) true).toReal := by
  let cutoff := Nat.log 2 (Nat.card {x // f x = image}) + 6
  let success (i : Fin count) : ℝ :=
    (((guessInverter f (predictor image i) (PMF.uniformOfFintype (Fin count → BitString n))
      precision image).map (fun x => f x == image)) true).toReal
  have hcutoff : cutoff ≤ count := by
    have hcard : Nat.card {x // f x = image} ≤ 2 ^ n := by
      simpa [Nat.card_eq_fintype_card] using Fintype.card_subtype_le fun x => f x = image
    have hlog := (Nat.log_mono_right hcard).trans_eq (Nat.log_pow Nat.one_lt_two n)
    omega
  have hpoint (i : Fin count) :
      (∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
        ∑ x : {x // f x = image}, (PMF.uniformOfFintype {x // f x = image} x).toReal *
          (2 * agreement (predictor image i rows
            (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x - 1)) ≤
      (if cutoff ≤ i.val then 1 else 0) + 1 / (4 * (count : ℝ)) +
        128 * (dyadicSize (16 * count) : ℝ) ^ 2 * success i := by
    split_ifs with hlong
    · rw [add_assoc]
      refine le_add_of_le_of_nonneg (sum_mul_le _ _ _ fun rows => sum_mul_le _ _ _ fun x => ?_)
        (by dsimp only [success]; positivity)
      linarith [agreement_le_one (predictor image i rows
        (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x]
    · simpa only [zero_add] using matrix_fiber_correlation_le_of_length f image (by omega)
        (Nat.succ_le_of_lt i.isLt) (by dsimp [cutoff] at hlong; omega)
        (predictor image i) precision hp
  calc
    _ ≤ ∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
        ((if cutoff ≤ i.val then 1 else 0) + 1 / (4 * (count : ℝ)) +
          128 * (dyadicSize (16 * count) : ℝ) ^ 2 * success i) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) ENNReal.toReal_nonneg)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_toReal, one_mul, mul_left_comm _ (128 * (dyadicSize (16 * count) : ℝ) ^ 2),
        ← Finset.mul_sum, sum_uniformFin_mul_ite_le count cutoff hcutoff,
        cutoff, Nat.cast_add, Nat.cast_ofNat,
        matrixInverter, monad_bind_eq_bind, PMF.map_bind, bind_apply_toReal, success]

/-- The complete finite reduction bound, averaged over images as well as hash lengths.
All fibers share one inverter and one precision; no regularity or injectivity is required. -/
theorem matrixPrediction_correlation_le {n count : ℕ} [NeZero count] {Image : Type*}
    [Finite Image] [DecidableEq Image] (f : BitString n → Image) (hcount : n + 6 ≤ count)
    (predictor : MatrixPredictor n count Image) (precision : ℕ) (hp : 8 * count ≤ precision) :
    2 * (matrixPrediction f predictor true).toReal - 1 ≤
      1 - ((∑ x, (PMF.uniformOfFintype (BitString n) x).toReal *
        Real.logb 2 (Nat.card {y // f y = f x})) + 4) / count +
      128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
        (inversionExperiment (PMF.uniformOfFintype _) f
          (matrixInverter f predictor precision) true).toReal := by
  classical
  let source := PMF.uniformOfFintype (BitString n)
  let joint := source.map (fun x => (f x, x))
  let correlation (image : Image) (x : BitString n) : ℝ :=
    ∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
      ∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
        (2 * agreement (predictor image i rows
          (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) x)) x - 1)
  let success (image : Image) : ℝ :=
    (((matrixInverter f predictor precision image).map (fun x => f x == image)) true).toReal
  have hpoint (x : BitString n) :
      (∑ y, (conditionalSnd joint (f x) y).toReal * correlation (f x) y) ≤
        1 - (Real.logb 2 (Nat.card {y // f y = f x}) + 4) / count +
          128 * (dyadicSize (16 * count) : ℝ) ^ 2 * success (f x) := by
    let : Nonempty {y // f y = f x} := ⟨⟨x, rfl⟩⟩
    have h := matrix_fiber_mean_correlation_le f (f x) hcount predictor precision hp
    have hgroup : (∑ y, (conditionalSnd joint (f x) y).toReal * correlation (f x) y) =
        ∑ i : Fin count, (PMF.uniformOfFintype (Fin count) i).toReal *
          ∑ rows, (PMF.uniformOfFintype (Fin count → BitString n) rows).toReal *
            ∑ y : {y // f y = f x},
              (PMF.uniformOfFintype {y // f y = f x} y).toReal *
                (2 * agreement (predictor (f x) i rows
                  (LinearHash.hash (rows ∘ Fin.castLE (Nat.succ_le_of_lt i.isLt)) y)) y - 1) := by
      dsimp only [joint, source]
      rw [conditionalSnd_uniform_map, sum_map_mul]
      sum_ring [correlation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_eq_nat_card]
    have hlog : Real.logb 2 (Nat.card {y // f y = f x}) <
        (Nat.log 2 (Nat.card {y // f y = f x}) : ℝ) + 1 := by
      simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.natFloor_logb_natCast] using
        Nat.lt_floor_add_one (Real.logb 2 (Nat.card {y // f y = f x}))
    have hmargin : (Real.logb 2 (Nat.card {y // f y = f x}) + 4) / (count : ℝ) ≤
        ((Nat.log 2 (Nat.card {y // f y = f x}) : ℝ) + 6) / count - 1 / (4 * count) := by
      calc
        _ ≤ ((Nat.log 2 (Nat.card {y // f y = f x}) : ℝ) + 23 / 4) / count :=
          div_le_div_of_nonneg_right (by linarith only [hlog]) (Nat.cast_nonneg count)
        _ = _ := by ring
    rw [hgroup]
    dsimp only [success]
    linarith only [h, hmargin]
  have havg := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (hpoint x) (ENNReal.toReal_nonneg (a := source x)))
  rw [sum_conditionalSnd_map] at havg
  have hprediction : (∑ x, (source x).toReal * correlation (f x) x) =
      2 * (matrixPrediction f predictor true).toReal - 1 := by
    have ha (value : ℝ) : 2 * value - 1 = -1 + 2 * value := by ring
    simp only [correlation, ha, sum_affine, agreement_eq_probability,
      matrixPrediction, monad_bind_eq_bind, bind_apply_toReal, source]
  refine (hprediction ▸ havg).trans_eq ?_
  simp only [mul_add, mul_sub, mul_one, ← mul_div_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_toReal, one_mul,
    mul_left_comm _ (128 * (dyadicSize (16 * count) : ℝ) ^ 2), ← Finset.mul_sum,
    inversionExperiment_eq_bind_map, bind_apply_toReal, success, source]

/-- Prediction beyond the hashed pair's entropy threshold forces inversion with polynomial
loss. This is the finite content of Holenstein's Lemma 4, for public matrix hashing. -/
theorem matrixPrediction_entropy_le {n count : ℕ} [NeZero count] {Image : Type*}
    [Finite Image] [DecidableEq Image] (f : BitString n → Image) (hcount : n + 6 ≤ count)
    (predictor : MatrixPredictor n count Image) (precision : ℕ) (hp : 8 * count ≤ precision) :
    2 * (matrixPrediction f predictor true).toReal - 1 +
        conditionalEntropy (HashPair.joint (count := count) f) ≤
      1 - 2 / (count : ℝ) + 128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
        (inversionExperiment (PMF.uniformOfFintype _) f
          (matrixInverter f predictor precision) true).toReal := by
  have hprediction := matrixPrediction_correlation_le f hcount predictor precision hp
  have hentropy := HashPair.conditionalEntropy_joint_le (count := count) f
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ← div_eq_inv_mul, ← Finset.sum_div] at hprediction
  apply (add_le_add hprediction hentropy).trans_eq
  ring

/-- The entropy reduction survives independent predictor randomness. The inverter samples one
coin tape and reuses the resulting deterministic predictor throughout all decoder calls. -/
theorem matrixPrediction_entropy_le_of_coins {n count : ℕ} [NeZero count] {Image Coins : Type*}
    [Finite Image] [DecidableEq Image] [Finite Coins]
    (f : BitString n → Image) (hcount : n + 6 ≤ count) (coins : PMF Coins)
    (predictor : Coins → MatrixPredictor n count Image)
    (precision : ℕ) (hp : 8 * count ≤ precision) :
    2 * ((coins.bind (fun seed => matrixPrediction f (predictor seed))) true).toReal - 1 +
        conditionalEntropy (HashPair.joint (count := count) f) ≤
      1 - 2 / (count : ℝ) + 128 * (dyadicSize (16 * count) : ℝ) ^ 2 *
        (inversionExperiment (PMF.uniformOfFintype _) f (fun image => coins.bind
          (fun seed => matrixInverter f (predictor seed) precision image)) true).toReal := by
  let := Fintype.ofFinite Coins
  have h := Finset.sum_le_sum (s := Finset.univ) (fun seed _ =>
    mul_le_mul_of_nonneg_left (matrixPrediction_entropy_le f hcount (predictor seed) precision hp)
      (ENNReal.toReal_nonneg (a := coins seed)))
  simpa only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm _ (2 : ℝ), mul_left_comm _ (128 * (dyadicSize (16 * count) : ℝ) ^ 2),
    ← Finset.mul_sum, ← Finset.sum_mul, sum_toReal, one_mul, inversionExperiment_bind,
    bind_apply_toReal] using h

/-- Beating the entropy threshold by `1 / count` yields inverse-polynomial inversion success.
Since `dyadicSize (16 * count) ≤ 32 * count + 2`, the denominator is cubic in the hash range. -/
theorem matrixInverter_success_ge {n count : ℕ} [NeZero count] {Image : Type*}
    [Finite Image] [DecidableEq Image] (f : BitString n → Image) (hcount : n + 6 ≤ count)
    (predictor : MatrixPredictor n count Image) (precision : ℕ) (hp : 8 * count ≤ precision)
    (hprediction : 1 - conditionalEntropy (HashPair.joint (count := count) f) - 1 / (count : ℝ) ≤
      2 * (matrixPrediction f predictor true).toReal - 1) :
    1 / (128 * count * (dyadicSize (16 * count) : ℝ) ^ 2) ≤
      (inversionExperiment (PMF.uniformOfFintype _) f
        (matrixInverter f predictor precision) true).toReal := by
  have h := matrixPrediction_entropy_le f hcount predictor precision hp
  have hscale : (0 : ℝ) < dyadicSize (16 * count) := Nat.cast_pos.mpr (dyadicSize_pos _)
  have hdiv : (1 : ℝ) / (128 * count * (dyadicSize (16 * count) : ℝ) ^ 2) =
      1 / count / (128 * (dyadicSize (16 * count) : ℝ) ^ 2) := by ring
  rw [hdiv, div_le_iff₀' (by positivity)]
  have htwo : (2 : ℝ) / count = 2 * (1 / count) := by ring
  linarith only [h, hprediction, htwo]

end Cslib.Crypto.Pseudoentropy

end
