/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Regev.Security
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import Mathlib.Data.Nat.Log

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Moments.SubGaussian

/-!
# Regev encryption with rounded Gaussian keys

Decryption correctness and decision-LWE security of Regev's bit encryption scheme
([Regev2009, Section 5]; [AnthropicLattices2026P04, Section 8.1]) at modulus `q = 2 ^ w` when the
public-key errors are independent rounded Gaussians `roundedGaussian (2 ^ w) α` rather than
uniformly bounded centered-binomial errors.

For any key pair `(A, t)` drawn from `keyPairLaw n m w (roundedGaussian (2 ^ w) α)` and any fixed
binary coin vector `x ∈ {0, 1}^m`, the decryption residual is
`μ * 2 ^ (w - 1) + ∑_{i ∈ S} ⌊y_i + 1/2⌋` modulo `2 ^ w`, where `y_i` are independent centered
real Gaussians of width `α * 2 ^ w` (`roundedGaussian_eq_toPMF_map_floor`). The rounding shifts
the sum by at most `|S| / 2 ≤ m / 2`, while `∑_{i ∈ S} y_i` is sub-Gaussian with variance proxy
`|S| * (α * 2 ^ w)² / (2π) ≤ m * (α * 2 ^ w)² / (2π)`, so `|∑_{i ∈ S} y_i| < t * α * 2 ^ w * √m`
except with probability at most `2 * exp (-π * t²)` (`decryptionError_roundedGaussian_le`). Under
the margin `t * (α * 2 ^ w * √m) + m / 2 ≤ 2 ^ w / 4`, the integer decryption error has magnitude
strictly below `2 ^ w / 4` and `Regev.decrypt` recovers `μ` exactly.

Specializing to the parameters of [AnthropicLattices2026P04], Corollary 1.4 and Lemma 8.2
(`sampleCount`, `noiseRate`, `growingFactor`) gives the concrete error bound
`2 * exp (-π * ⌈log₂ n⌉²)` (Lemma 8.2(a)), its negligibility for both fixed `k` (Corollary 1.4(a))
and growing `k(n) = ⌊log_{⌈log₂ n⌉}(n^{c₀})⌋` (Corollary 1.4(b)), the concrete adversary-to-LWE
margin inequality (Lemma 8.2(b)), and asymptotic IND-CPA security from `DecisionLWE` with
arbitrary modular error laws (`indCPA_publicKeyGame_of_decisionLWE`).

## Conventions and deviations from [AnthropicLattices2026P04], Definition 8.1

* The modulus is restricted to powers of two `q = 2 ^ w` (`0 < w`), matching `Regev.lean` and
  `DecisionLWE`; this covers Corollary 1.4 (`q = 2 ^ n`) exactly.
* `Regev.decrypt` decodes via `LWE.decode w` (selecting the half-open middle interval
  `[2 ^ w / 4, 3 * 2 ^ w / 4)`), whereas Definition 8.1 breaks both quarter-boundary ties toward
  `true`. The two decoders agree everywhere except at the single residue `3 * 2 ^ (w - 2)`, and
  both recover `μ` whenever `4 * error.natAbs < 2 ^ w`.
* Because `roundedGaussian` is a noncomputable `PMF` over `ZMod (2 ^ w)`, the IND-CPA theorems here
  state security on `Encryption.publicKeyGame (LWE.realEnsemble n m w noise)` rather than through
  an executable `ProbComp` Gaussian sampler; encryption (`Regev.encryptSerialized`), decryption
  (`Regev.decryptSerialized`), and the hidden-bit reduction (`Regev.lweDistinguisher`) remain
  uniform strict PPT.

## Main definitions

* `Cslib.Crypto.Regev.keyPairLaw`: Regev key-pair law `(A, t)` for an arbitrary modular error law.
* `Cslib.Crypto.Regev.decryptLaw`: round-trip decryption outcome for a bit `μ`.
* `Cslib.Crypto.Regev.decryptionError`: probability that `decryptLaw` returns `!μ`.
* `Cslib.Crypto.Regev.sampleCount`: `m = (k * n + 1) * n + 2 * n` (Corollary 1.4).
* `Cslib.Crypto.Regev.noiseRate`: `α = 1 / (8 * ⌈log₂ n⌉ * √m)` (Corollary 1.4).
* `Cslib.Crypto.Regev.growingFactor`: `k(n) = Nat.log (Nat.clog 2 n) (n ^ c₀)` (Corollary 1.4(b)).

## Main results

* `Cslib.Crypto.Regev.keyPairLaw_map_fst`,
  `Cslib.Crypto.Regev.keyPairLaw_noiseLaw_eq_eval_keyGen`: compatibility with
  `LWE.publicMatrixLaw` and `LWE.keyGen`.
* `Cslib.Crypto.Regev.measureReal_pi_gaussianReal_abs_sum_ge_le`,
  `Cslib.Crypto.Regev.natAbs_noise_round_le`,
  `Cslib.Crypto.Regev.roundedGaussian_pi_toMeasure_eq_map`: Gaussian subset-sum tail, deterministic
  rounding bound, and product-measure pushforward law for independent rounded Gaussians.
* `Cslib.Crypto.Regev.toOuterMeasure_decrypt_ne_le`,
  `Cslib.Crypto.Regev.decryptionError_roundedGaussian_le`: fixed-coin and averaged
  decryption-error tails `≤ 2 * exp (-π * t²)` under `t * (α * 2 ^ w * √m) + m / 2 ≤ 2 ^ w / 4`.
* `Cslib.Crypto.Regev.decryptionError_roundedGaussian_le_exp_clog`: Lemma 8.2(a) for
  `8 * m ≤ 2 ^ w`.
* `Cslib.Crypto.Regev.negligible_two_mul_exp_neg_pi_clog_sq`,
  `Cslib.Crypto.Regev.eventually_decryptionError_le_of_poly_bound`,
  `Cslib.Crypto.Regev.negligible_decryptionError_of_poly_bound`,
  `Cslib.Crypto.Regev.eventually_decryptionError_fixed`,
  `Cslib.Crypto.Regev.negligible_decryptionError_fixed`,
  `Cslib.Crypto.Regev.eventually_decryptionError_growing`,
  `Cslib.Crypto.Regev.negligible_decryptionError_growing`: Corollary 1.4 decryption bounds and
  negligibility for both fixed and growing `k`.
* `Cslib.Crypto.Regev.advantage_publicKeyGame_realEnsemble_le`,
  `Cslib.Crypto.Regev.advantage_publicKeyGame_sub_inv_two_pow_le`,
  `Cslib.Crypto.Regev.indCPA_publicKeyGame_of_decisionLWE`,
  `Cslib.Crypto.Regev.indCPA_roundedGaussian_fixed_of_decisionLWE`: concrete (Lemma 8.2(b)) and
  asymptotic IND-CPA reductions to `DecisionLWE` for arbitrary and rounded-Gaussian error laws.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Section 5][Regev2009]
* [Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction
  to decision LWE in dimension kn with exponential modulus*, Corollary 1.4, p. 3, and
  Section 8.1, Definition 8.1 and Lemma 8.2, pp. 35–36][AnthropicLattices2026P04]
-/

public section

namespace Cslib.Crypto.Regev

open MeasureTheory ProbabilityTheory Probability Probability.PMF Filter
open Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal BigOperators

/-! ### Key-pair and round-trip decryption laws -/

/-- Draw a Regev key pair `(A, t)` at modulus `2 ^ w` with `n` secret coordinates, `m` samples,
and independent modular errors from `noise`. -/
@[expose] noncomputable def keyPairLaw (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) :
    PMF (PublicKey n m w × (Fin n → ZMod (2 ^ w))) := do
  let secret ← PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let publicPart ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let error ← PMF.pi (fun _ : Fin m => noise)
  return (LWE.publicMatrix publicPart secret error, secret)

/-- The public-key marginal of `keyPairLaw` is `LWE.publicMatrixLaw`. -/
theorem keyPairLaw_map_fst (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) :
    (keyPairLaw n m w noise).map Prod.fst = LWE.publicMatrixLaw n m noise := by
  simp only [keyPairLaw, LWE.publicMatrixLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map]

/-- For centered-binomial noise `LWE.noiseLaw w η`, `keyPairLaw` agrees with `LWE.keyGen`. -/
theorem keyPairLaw_noiseLaw_eq_eval_keyGen (n m w η : ℕ) :
    keyPairLaw n m w (LWE.noiseLaw w η) = ProbComp.eval (LWE.keyGen n m w η) := by
  simp only [keyPairLaw, LWE.keyGen, LWE.eval_sampleKeyInputs, LWE.publicMatrixInt,
    ← LWE.eval_errorVector_mod m w η, pmf_norm]

/-- The round-trip decryption outcome for bit `μ`: draw `(A, t) ← keyPairLaw n m w noise`,
encrypt `μ` under `A` with uniform binary coins, and decrypt with `t`. -/
@[expose] noncomputable def decryptLaw (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) (μ : Bool) :
    PMF Bool := do
  let keys ← keyPairLaw n m w noise
  let c ← ProbComp.eval (encrypt keys.1 μ)
  return decrypt keys.2 c

/-- The decryption error probability for bit `μ` under `keyPairLaw n m w noise`. -/
@[expose] noncomputable def decryptionError (n m w : ℕ) (noise : PMF (ZMod (2 ^ w)))
    (μ : Bool) : ℝ :=
  ((decryptLaw n m w noise μ).toOuterMeasure {b | b ≠ μ}).toReal

/-- The decryption error probability is nonnegative. -/
theorem decryptionError_nonneg (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) (μ : Bool) :
    0 ≤ decryptionError n m w noise μ :=
  ENNReal.toReal_nonneg

/-- For a Boolean message `μ`, the decryption error probability is the mass on `!μ`. -/
theorem decryptionError_eq_apply_not (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) (μ : Bool) :
    decryptionError n m w noise μ = (decryptLaw n m w noise μ (!μ)).toReal := by
  have hset : {b : Bool | b ≠ μ} = {!μ} := by
    ext b
    cases b <;> cases μ <;> simp
  rw [decryptionError, hset, PMF.toOuterMeasure_apply_singleton]

/-! ### Sub-Gaussian tails and rounded Gaussian decryption error -/

private theorem hasSubgaussianMGF_eval_pi_gaussianReal {m : ℕ} (v : ℝ≥0) (i : Fin m) :
    HasSubgaussianMGF (fun y : Fin m → ℝ => y i) v
      (Measure.pi fun _ : Fin m => gaussianReal 0 v) := by
  have hlaw : HasLaw (fun y : Fin m → ℝ => y i) (gaussianReal 0 v)
      (Measure.pi fun _ : Fin m => gaussianReal 0 v) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hlaw]
    exact Real.exp_pos _
  · rw [mgf_gaussianReal hlaw, zero_mul, zero_add]

/-- Two-sided Gaussian tail for any nonempty subset sum of `m` independent centered real Gaussians
of width `s` (variance `s² / (2π)`): the sum exceeds `t * s * √m` in magnitude with probability at
most `2 * exp (-π * t²)`. -/
theorem measureReal_pi_gaussianReal_abs_sum_ge_le {m : ℕ} (S : Finset (Fin m))
    (hS : S.Nonempty) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)).real
        {y | t * (s * Real.sqrt m) ≤ |∑ i ∈ S, y i|} ≤
      2 * Real.exp (-Real.pi * t ^ 2) := by
  let v : ℝ≥0 := (s ^ 2 / (2 * Real.pi)).toNNReal
  let μ := Measure.pi fun _ : Fin m => gaussianReal 0 v
  have hind : iIndepFun (fun (i : Fin m) (y : Fin m → ℝ) => y i) μ :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hsum : HasSubgaussianMGF (fun y : Fin m → ℝ => ∑ i ∈ S, y i) (∑ _ ∈ S, v) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hind
      (fun i _ => hasSubgaussianMGF_eval_pi_gaussianReal v i)
  let ε : ℝ := t * (s * Real.sqrt m)
  have hε : 0 ≤ ε := by positivity
  have hsub : {y : Fin m → ℝ | ε ≤ |∑ i ∈ S, y i|} ⊆
      {y | ε ≤ ∑ i ∈ S, y i} ∪ {y | ε ≤ -(∑ i ∈ S, y i)} := fun y hy => by
    rcases le_abs.mp (show ε ≤ |∑ i ∈ S, y i| from hy) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hpos := hsum.measure_ge_le hε
  have hneg := hsum.neg.measure_ge_le hε
  have hv_coe : (v : ℝ) = s ^ 2 / (2 * Real.pi) := Real.coe_toNNReal _ (by positivity)
  have hv_pos : (0 : ℝ) < v := by
    rw [hv_coe]
    positivity
  have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hScard_le : (S.card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  have hm_pos : (0 : ℝ) < m := hScard_pos.trans_le hScard_le
  have hexp_le : Real.exp (-ε ^ 2 / (2 * ((∑ _ ∈ S, v : ℝ≥0) : ℝ))) ≤
      Real.exp (-Real.pi * t ^ 2) := by
    apply Real.exp_le_exp.mpr
    simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    have hdenom : 0 < 2 * ((S.card : ℝ) * v) := by positivity
    have hdenom_le : 2 * ((S.card : ℝ) * v) ≤ 2 * ((m : ℝ) * v) := by gcongr
    have hdiv : ε ^ 2 / (2 * ((m : ℝ) * v)) ≤ ε ^ 2 / (2 * ((S.card : ℝ) * v)) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) hdenom hdenom_le
    have heq : ε ^ 2 / (2 * ((m : ℝ) * v)) = Real.pi * t ^ 2 := by
      rw [hv_coe]
      dsimp only [ε]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hs0 : s ≠ 0 := hs.ne'
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [neg_div, neg_mul]
    linarith
  have hunion : μ.real {y | ε ≤ |∑ i ∈ S, y i|} ≤
      μ.real {y | ε ≤ ∑ i ∈ S, y i} + μ.real {y | ε ≤ -(∑ i ∈ S, y i)} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hneg' : μ.real {y | ε ≤ -(∑ i ∈ S, y i)} ≤
      Real.exp (-ε ^ 2 / (2 * ((∑ _ ∈ S, v : ℝ≥0) : ℝ))) := hneg
  linarith

/-- Rounding `m` real errors moves a binary subset sum `noise x (round ∘ y)` by at most `m / 2`
from the unrounded subset sum over the selected indices. -/
theorem natAbs_noise_round_le {m : ℕ} (x : Fin m → Bool) (y : Fin m → ℝ) :
    ((noise x fun i => round (y i)).natAbs : ℝ) ≤
      |∑ i ∈ Finset.univ.filter (fun i => x i = true), y i| + (m : ℝ) / 2 := by
  let S := Finset.univ.filter (fun i : Fin m => x i = true)
  have hnoise : noise x (fun i => round (y i)) = ∑ i ∈ S, round (y i) := by
    rw [noise, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  have hcast : ((noise x fun i => round (y i)).natAbs : ℝ) = |∑ i ∈ S, (round (y i) : ℝ)| := by
    rw [hnoise, ← Int.cast_sum, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hsplit : ∑ i ∈ S, (round (y i) : ℝ) =
      (∑ i ∈ S, y i) + ∑ i ∈ S, ((round (y i) : ℝ) - y i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have herr : |∑ i ∈ S, ((round (y i) : ℝ) - y i)| ≤ (S.card : ℝ) / 2 := by
    calc |∑ i ∈ S, ((round (y i) : ℝ) - y i)|
        ≤ ∑ i ∈ S, |(round (y i) : ℝ) - y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [abs_sub_comm]
          exact abs_sub_round (y i)
      _ = (S.card : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hcard : (S.card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
  rw [hcast, hsplit]
  linarith [abs_add_le (∑ i ∈ S, y i) (∑ i ∈ S, ((round (y i) : ℝ) - y i))]

private theorem measurable_round_intCast (q : ℕ) :
    Measurable fun x : ℝ => ((round x : ℤ) : ZMod q) := by
  have hfun : (fun x : ℝ => ((round x : ℤ) : ZMod q)) =
      fun x => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q) := funext fun x => by rw [round_eq]
  rw [hfun]
  exact (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_add_const _))

/-- The product of `m` independent rounded Gaussians `roundedGaussian (2 ^ w) α` is the
coordinatewise nearest-integer pushforward of `m` independent continuous Gaussians of width
`α * 2 ^ w`. -/
theorem roundedGaussian_pi_toMeasure_eq_map (m w : ℕ) (α : ℝ) :
    (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).toMeasure =
      (Measure.pi fun _ : Fin m =>
          gaussianReal 0 (((α * (2 ^ w : ℕ)) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun y i => ((round (y i) : ℤ) : ZMod (2 ^ w)) := by
  have hcoord : (roundedGaussian (2 ^ w) α).toMeasure =
      (gaussianReal 0 (((α * (2 ^ w : ℕ)) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun x : ℝ => ((round x : ℤ) : ZMod (2 ^ w)) := by
    rw [roundedGaussian_eq_toPMF_map_floor (2 ^ w) α, Measure.toPMF_toMeasure]
    congr 1
    funext x
    rw [round_eq]
  rw [PMF.toMeasure_pi]
  simp only [hcoord]
  exact (Measure.pi_map_pi fun _ => (measurable_round_intCast (2 ^ w)).aemeasurable).symm

/-- Fixed-coin decryption error tail for Regev encryption with rounded Gaussian keys: for any
fixed matrix `B`, secret `s`, bit `μ`, and binary coin vector `x`, the event that decryption fails
over `e ← roundedGaussian (2 ^ w) α ^ m` has probability at most `2 * exp (-π * t²)`. -/
theorem toOuterMeasure_decrypt_ne_le {n m w : ℕ} {α t : ℝ}
    (hw : 0 < w) (hα : 0 < α) (ht : 0 ≤ t)
    (hmargin : t * (α * (2 ^ w : ℝ) * Real.sqrt m) + (m : ℝ) / 2 ≤ (2 ^ w : ℝ) / 4)
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (μ : Bool) (x : Fin m → Bool) :
    (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).toOuterMeasure
        {e | decrypt s (encryptWithCoins (LWE.publicMatrix B s e) μ x) ≠ μ} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * t ^ 2)) := by
  let roundVec : (Fin m → ℝ) → (Fin m → ZMod (2 ^ w)) :=
    fun y i => ((round (y i) : ℤ) : ZMod (2 ^ w))
  have hmeas_vec : Measurable roundVec := Measurable.of_eval fun i =>
    (measurable_round_intCast (2 ^ w)).comp (measurable_pi_apply i)
  let bad : Set (Fin m → ZMod (2 ^ w)) :=
    {e | decrypt s (encryptWithCoins (LWE.publicMatrix B s e) μ x) ≠ μ}
  let v : ℝ≥0 := ((α * (2 ^ w : ℕ)) ^ 2 / (2 * Real.pi)).toNNReal
  let ν := Measure.pi fun _ : Fin m => gaussianReal 0 v
  have hlhs : (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).toOuterMeasure bad =
      ν (roundVec ⁻¹' bad) := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
      roundedGaussian_pi_toMeasure_eq_map,
      Measure.map_apply hmeas_vec MeasurableSet.of_discrete]
  rw [hlhs]
  let S := Finset.univ.filter (fun i : Fin m => x i = true)
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hempty : roundVec ⁻¹' bad = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => hy ?_
      have hnoise0 : noise x (fun i => round (y i)) = 0 := by
        have hsum : noise x (fun i => round (y i)) = ∑ i ∈ S, round (y i) := by
          rw [noise, Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp
        rw [hsum, hS, Finset.sum_empty]
      change decrypt s (encryptWithCoins (LWE.publicMatrixInt B s (fun i => round (y i))) μ x) = μ
      rw [decrypt, encryptWithCoins_dotProduct_secretVector, hnoise0]
      exact LWE.decode_eq_of_error hw μ 0 (by positivity)
    rw [hempty, measure_empty]
    exact bot_le
  · have hsub : roundVec ⁻¹' bad ⊆
        {y : Fin m → ℝ | t * (α * (2 ^ w : ℕ) * Real.sqrt m) ≤ |∑ i ∈ S, y i|} := by
      intro y hy
      by_contra hlt
      have hlt' : |∑ i ∈ S, y i| < t * (α * (2 ^ w : ℕ) * Real.sqrt m) := not_le.mp hlt
      have hboundR : ((noise x fun i => round (y i)).natAbs : ℝ) < (2 ^ w : ℝ) / 4 := by
        have h1 := natAbs_noise_round_le x y
        have hpow : ((2 ^ w : ℕ) : ℝ) = (2 ^ w : ℝ) := by norm_cast
        rw [hpow] at hlt'
        linarith
      have hbound : 4 * (noise x fun i => round (y i)).natAbs < 2 ^ w := by
        have h4 : (4 : ℝ) * ((noise x fun i => round (y i)).natAbs : ℝ) < (2 ^ w : ℝ) := by
          linarith
        exact_mod_cast h4
      have hdec : decrypt s
          (encryptWithCoins (LWE.publicMatrixInt B s (fun i => round (y i))) μ x) = μ := by
        rw [decrypt, encryptWithCoins_dotProduct_secretVector]
        exact LWE.decode_eq_of_error hw μ _ hbound
      exact hy hdec
    have htail := measureReal_pi_gaussianReal_abs_sum_ge_le S hS
      (s := α * (2 ^ w : ℕ)) (by positivity) ht
    have hreal : ν.real (roundVec ⁻¹' bad) ≤ 2 * Real.exp (-Real.pi * t ^ 2) :=
      (measureReal_mono hsub).trans htail
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Decryption error bound for Regev encryption with rounded Gaussian public-key errors
([Regev2009, Claim 5.2]; [AnthropicLattices2026P04, Proof of Lemma 8.2(a), p. 36]):
whenever `0 < w`, `0 < α`, `0 ≤ t`, and `t * (α * 2 ^ w * √m) + m / 2 ≤ 2 ^ w / 4`,
the round-trip decryption failure probability for each bit `μ` is at most `2 * exp (-π * t²)`. -/
theorem decryptionError_roundedGaussian_le {n m w : ℕ} {α t : ℝ}
    (hw : 0 < w) (hα : 0 < α) (ht : 0 ≤ t)
    (hmargin : t * (α * (2 ^ w : ℝ) * Real.sqrt m) + (m : ℝ) / 2 ≤ (2 ^ w : ℝ) / 4)
    (μ : Bool) :
    decryptionError n m w (roundedGaussian (2 ^ w) α) μ ≤ 2 * Real.exp (-Real.pi * t ^ 2) := by
  have henn : (decryptLaw n m w (roundedGaussian (2 ^ w) α) μ).toOuterMeasure {b | b ≠ μ} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * t ^ 2)) := by
    have hlaw : decryptLaw n m w (roundedGaussian (2 ^ w) α) μ =
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun s =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun B =>
            (PMF.uniformOfFintype (Fin m → Bool)).bind fun x =>
              (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).map fun e =>
                decrypt s (encryptWithCoins (LWE.publicMatrix B s e) μ x) := by
      simp only [decryptLaw, keyPairLaw, eval_encrypt, PMF.map, pmf_norm]
      pmf_swap
    rw [hlaw]
    refine toOuterMeasure_bind_le _ _ _ fun s =>
      toOuterMeasure_bind_le _ _ _ fun B =>
        toOuterMeasure_bind_le _ _ _ fun x => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_decrypt_ne_le hw hα ht hmargin B s μ x
  rw [decryptionError]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) henn

/-! ### Lemma 8.2(a) and Corollary 1.4 parameters -/

/-- The number of public-key samples `m = (k * n + 1) * n + 2 * n` of
[AnthropicLattices2026P04], Corollary 1.4, p. 3. -/
@[expose] def sampleCount (k n : ℕ) : ℕ :=
  (k * n + 1) * n + 2 * n

/-- Expanded polynomial form `sampleCount k n = k * n ^ 2 + 3 * n`
([AnthropicLattices2026P04], Section 8.1, p. 36). -/
theorem sampleCount_eq (k n : ℕ) : sampleCount k n = k * n ^ 2 + 3 * n := by
  unfold sampleCount
  ring

/-- Public-key bit length `m * ((k * n + 1) * n) = k² n⁴ + 4 k n³ + 3 n²`
([AnthropicLattices2026P04], Section 8.1, p. 36). -/
theorem sampleCount_mul_rowBits (k n : ℕ) :
    sampleCount k n * ((k * n + 1) * n) = k ^ 2 * n ^ 4 + 4 * k * n ^ 3 + 3 * n ^ 2 := by
  unfold sampleCount
  ring

/-- `sampleCount k n` meets the `2 * n` entropy surplus required by Regev's leftover-hash bound. -/
theorem sampleCount_entropy_margin (k n : ℕ) : (k * n + 1) * n + 2 * n ≤ sampleCount k n :=
  le_rfl

/-- The rounded Gaussian noise rate `α = 1 / (8 * ⌈log₂ n⌉ * √m)` of
[AnthropicLattices2026P04], Corollary 1.4, p. 3, and Lemma 8.2, p. 36. -/
@[expose] noncomputable def noiseRate (k n : ℕ) : ℝ :=
  1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt (sampleCount k n))

/-- The growing dimension multiplier `k(n) = ⌊log_{⌈log₂ n⌉}(n^{c₀})⌋` of
[AnthropicLattices2026P04], Corollary 1.4(b), p. 3: the largest integer `k` with
`⌈log₂ n⌉ ^ k ≤ n ^ c₀` for `n ≥ 4`. -/
@[expose] def growingFactor (c₀ n : ℕ) : ℕ :=
  Nat.log (Nat.clog 2 n) (n ^ c₀)

/-- `growingFactor c₀ n ≤ n ^ c₀` unconditionally. -/
theorem growingFactor_le (c₀ n : ℕ) : growingFactor c₀ n ≤ n ^ c₀ :=
  Nat.log_le_self _ _

/-- For `0 < n`, `growingFactor c₀ n` satisfies `⌈log₂ n⌉ ^ k ≤ n ^ c₀`. -/
theorem clog_pow_growingFactor_le {c₀ n : ℕ} (hn : 0 < n) :
    Nat.clog 2 n ^ growingFactor c₀ n ≤ n ^ c₀ :=
  Nat.pow_log_le_self _ (by positivity)

/-- For `3 ≤ n`, `growingFactor c₀ n` is maximal: `n ^ c₀ < ⌈log₂ n⌉ ^ (k + 1)`. -/
theorem lt_clog_pow_growingFactor_succ {c₀ n : ℕ} (hn : 3 ≤ n) :
    n ^ c₀ < Nat.clog 2 n ^ (growingFactor c₀ n + 1) :=
  Nat.lt_pow_succ_log_self ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)) _

/-- [AnthropicLattices2026P04], Lemma 8.2(a) (p. 36) at power-of-two modulus `q = 2 ^ w`:
for `n ≥ 2`, `m ≥ 1`, `8 * m ≤ 2 ^ w`, and `α = 1 / (8 * ⌈log₂ n⌉ * √m)`, decryption fails with
probability at most `2 * exp (-π * ⌈log₂ n⌉²)`. -/
theorem decryptionError_roundedGaussian_le_exp_clog {d m w n : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m) (hq : 8 * m ≤ 2 ^ w) (μ : Bool) :
    decryptionError d m w
        (roundedGaussian (2 ^ w) (1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt m))) μ ≤
      2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) := by
  have hw : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    omega
  have hclog : (0 : ℝ) < Nat.clog 2 n := Nat.cast_pos.mpr (Nat.clog_pos Nat.one_lt_two hn)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hqR : 8 * (m : ℝ) ≤ (2 ^ w : ℝ) := by exact_mod_cast hq
  refine decryptionError_roundedGaussian_le hw (by positivity) hclog.le ?_ μ
  have hterm : (Nat.clog 2 n : ℝ) *
      (1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt m) * (2 ^ w : ℝ) * Real.sqrt m) =
      (2 ^ w : ℝ) / 8 := by
    field_simp
  linarith

/-- The Corollary 1.4 decryption-error bound `2 * exp (-π * ⌈log₂ n⌉²)` is negligible in `n`. -/
theorem negligible_two_mul_exp_neg_pi_clog_sq :
    Negligible fun n => Real.toNNReal (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) := by
  rw [negligible_iff]
  intro k δ hδ
  have hδR : (0 : ℝ) < δ := hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (δ : ℝ))
  refine ⟨max (2 ^ k + 1) (max M 1), fun n hn => ?_⟩
  have hn1 : 2 ^ k < n := by omega
  have hnM : M ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hclog_ge : k + 1 ≤ Nat.clog 2 n := by
    have hlt : k < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hn1
    omega
  have hle_exp : (n : ℝ) ≤ Real.exp (Nat.clog 2 n : ℝ) := by
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
      exact_mod_cast Nat.le_pow_clog Nat.one_lt_two n
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := hpow
      _ ≤ (Real.exp 1) ^ Nat.clog 2 n := pow_le_pow_left₀ (by positivity) h2e _
      _ = Real.exp (Nat.clog 2 n : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hexp_bound : ((k + 1 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) ≤
      Real.pi * (Nat.clog 2 n : ℝ) ^ 2 := by
    cast_nlinarith [sq_nonneg (Nat.clog 2 n : ℝ)]
  have hprod : (n : ℝ) ^ (k + 1) * (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) ≤ 2 := by
    calc (n : ℝ) ^ (k + 1) * (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2))
        ≤ (Real.exp (Nat.clog 2 n : ℝ)) ^ (k + 1) *
            (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) := by
          gcongr
      _ = 2 * Real.exp (((k + 1 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) -
            Real.pi * (Nat.clog 2 n : ℝ) ^ 2) := by
          rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
          ring_nf
      _ ≤ 2 * Real.exp 0 := by
          gcongr
          linarith
      _ = 2 := by simp
  have hlt_real : (n : ℝ) ^ k * (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) < δ := by
    have hstep : (n : ℝ) ^ k * (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) ≤ 2 / n := by
      rw [le_div_iff₀ hn_pos]
      simpa only [pow_succ, mul_assoc, mul_comm (n : ℝ)] using hprod
    have h2n : 2 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hn_pos]
      rw [div_lt_iff₀ hδR] at hM
      cast_nlinarith
    exact hstep.trans_lt h2n
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity)]
  exact hlt_real

private theorem eventually_eight_mul_sampleCount_le_two_pow {k : ℕ → ℕ} {e : ℕ}
    (hk : ∀ᶠ n in atTop, k n ≤ n ^ e) :
    ∀ᶠ n in atTop, 8 * sampleCount (k n) n ≤ 2 ^ n := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt (e + 4) (r := (2 : ℝ)) (by norm_num)
  have hlt : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (e + 4) / (2 : ℝ) ^ n < 1 :=
    (tendsto_order.mp htend).2 1 zero_lt_one
  filter_upwards [hk, hlt, eventually_ge_atTop 6] with n hkn hpow hn6
  have hpow_nat : n ^ (e + 4) ≤ 2 ^ n := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hR : (n : ℝ) ^ (e + 4) < (2 : ℝ) ^ n := (div_lt_one hpos).mp hpow
    exact_mod_cast hR.le
  have h1 : 8 * sampleCount (k n) n ≤ 32 * n ^ (e + 2) := by
    rw [sampleCount_eq]
    have hn_le : n ≤ n ^ (e + 2) := le_self_pow₀ (by omega) (by omega)
    have hkn2 : k n * n ^ 2 ≤ n ^ (e + 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hkn
    omega
  have h2 : 32 * n ^ (e + 2) ≤ n ^ (e + 4) := by
    have h32 : 32 ≤ n ^ 2 := by nlinarith
    calc 32 * n ^ (e + 2) ≤ n ^ 2 * n ^ (e + 2) := Nat.mul_le_mul_right _ h32
      _ = n ^ (e + 4) := by
          rw [← pow_add]
          congr 1
          omega
  exact (h1.trans h2).trans hpow_nat

/-- Decryption-error sentence of [AnthropicLattices2026P04], Corollary 1.4 (p. 3): for every
polynomially bounded multiplier `k(n) ≤ n ^ e`, the Regev scheme with `m = sampleCount (k n) n`,
modulus `2 ^ n`, and rounded Gaussian rate `α = noiseRate (k n) n` eventually errs with
probability at most `2 * exp (-π * ⌈log₂ n⌉²)`. -/
theorem eventually_decryptionError_le_of_poly_bound {k : ℕ → ℕ} {e : ℕ}
    (hk : ∀ᶠ n in atTop, k n ≤ n ^ e) :
    ∀ᶠ n in atTop, ∀ μ : Bool,
      decryptionError (k n * n) (sampleCount (k n) n) n
          (roundedGaussian (2 ^ n) (noiseRate (k n) n)) μ ≤
        2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) := by
  filter_upwards [eventually_eight_mul_sampleCount_le_two_pow hk, eventually_ge_atTop 2]
    with n hq hn2 μ
  have hm : 0 < sampleCount (k n) n := by
    unfold sampleCount
    omega
  exact decryptionError_roundedGaussian_le_exp_clog hn2 hm hq μ

/-- For any polynomially bounded multiplier `k(n)`, the Corollary 1.4 decryption error is
negligible in `n`. -/
theorem negligible_decryptionError_of_poly_bound {k : ℕ → ℕ} {e : ℕ}
    (hk : ∀ᶠ n in atTop, k n ≤ n ^ e) (μ : Bool) :
    Negligible fun n => Real.toNNReal (decryptionError (k n * n) (sampleCount (k n) n) n
      (roundedGaussian (2 ^ n) (noiseRate (k n) n)) μ) := by
  have hne : Negligible fun x =>
      Real.toNNReal (2 * Real.exp (-Real.pi * ((Nat.clog 2 x ^ 2 : ℕ) : ℝ))) := by
    simpa only [Nat.cast_pow] using negligible_two_mul_exp_neg_pi_clog_sq
  have hle : ∀ᶠ n in atTop,
      Real.toNNReal (decryptionError (k n * n) (sampleCount (k n) n) n
        (roundedGaussian (2 ^ n) (noiseRate (k n) n)) μ) ≤
      Real.toNNReal (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) :=
    (eventually_decryptionError_le_of_poly_bound hk).mono fun _ h => Real.toNNReal_le_toNNReal (h μ)
  negligible eventually hle

/-- Corollary 1.4(a) decryption bound: fixed multiplier `k`. -/
theorem eventually_decryptionError_fixed (k : ℕ) :
    ∀ᶠ n in atTop, ∀ μ : Bool,
      decryptionError (k * n) (sampleCount k n) n
          (roundedGaussian (2 ^ n) (noiseRate k n)) μ ≤
        2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) :=
  eventually_decryptionError_le_of_poly_bound (e := 1) <| by
    filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [pow_one] using hn

/-- Corollary 1.4(a) decryption error is negligible for every fixed multiplier `k`. -/
theorem negligible_decryptionError_fixed (k : ℕ) (μ : Bool) :
    Negligible fun n => Real.toNNReal (decryptionError (k * n) (sampleCount k n) n
      (roundedGaussian (2 ^ n) (noiseRate k n)) μ) :=
  negligible_decryptionError_of_poly_bound (e := 1) (by
    filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [pow_one] using hn) μ

/-- Corollary 1.4(b) decryption bound: growing multiplier `k(n) = growingFactor c₀ n`. -/
theorem eventually_decryptionError_growing (c₀ : ℕ) :
    ∀ᶠ n in atTop, ∀ μ : Bool,
      decryptionError (growingFactor c₀ n * n) (sampleCount (growingFactor c₀ n) n) n
          (roundedGaussian (2 ^ n) (noiseRate (growingFactor c₀ n) n)) μ ≤
        2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) :=
  eventually_decryptionError_le_of_poly_bound (e := c₀)
    (Eventually.of_forall (growingFactor_le c₀))

/-- Corollary 1.4(b) decryption error is negligible for every `c₀`. -/
theorem negligible_decryptionError_growing (c₀ : ℕ) (μ : Bool) :
    Negligible fun n => Real.toNNReal
      (decryptionError (growingFactor c₀ n * n) (sampleCount (growingFactor c₀ n) n) n
        (roundedGaussian (2 ^ n) (noiseRate (growingFactor c₀ n) n)) μ) :=
  negligible_decryptionError_of_poly_bound (e := c₀)
    (Eventually.of_forall (growingFactor_le c₀)) μ

/-! ### IND-CPA security for arbitrary and rounded Gaussian error laws -/

/-- Concrete single-challenge IND-CPA bound for serialized Regev encryption with an arbitrary
modular error law `noise`: the public-key game advantage is at most twice the `DecisionLWE`
advantage of `lweDistinguisher` plus `hidingError`. -/
theorem advantage_publicKeyGame_realEnsemble_le (n m w : ℕ → ℕ)
    (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) (adversary : Encryption.Adversary) (security : ℕ) :
    Game.advantage
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) ≤
      2 * Game.advantage
          (distinguishingGame (LWE.realEnsemble n m w noise security)
            (lweDistinguisher n m w adversary security))
          (distinguishingGame (LWE.uniformEnsemble n m w security)
            (lweDistinguisher n m w adversary security)) +
        hidingError (n security) (m security) (w security) :=
  (Encryption.advantage_publicKeyGame_le _ (LWE.uniformEnsemble n m w security)
    _ adversary security).trans
    (add_le_add le_rfl (advantage_uniformEnsemble_le n m w adversary security))

/-- Under the entropy surplus `(n + 1) * w + 2 * κ ≤ m`, the leftover-hash slack is at most
`1 / 2 ^ κ`. -/
theorem hidingError_le_inv_two_pow {n m w κ : ℕ} (hm : (n + 1) * w + 2 * κ ≤ m) :
    (hidingError n m w : ℝ) ≤ 1 / (2 : ℝ) ^ κ := by
  rw [hidingError, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_pow,
    NNReal.coe_ofNat]
  have hdiv : (2 : ℝ) ^ ((n + 1) * w) / (2 : ℝ) ^ m ≤ (1 / (2 : ℝ) ^ κ) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc Real.sqrt ((2 : ℝ) ^ ((n + 1) * w) / (2 : ℝ) ^ m)
      ≤ Real.sqrt ((1 / (2 : ℝ) ^ κ) ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = 1 / (2 : ℝ) ^ κ := Real.sqrt_sq (by positivity)

/-- Quantitative adversary-to-LWE reduction ([AnthropicLattices2026P04], Lemma 8.2(b), p. 36):
under `(n κ + 1) * w κ + 2 * κ ≤ m κ`, the hidden-bit distinguisher `lweDistinguisher` achieves
at least half of `(CPA advantage - 1 / 2 ^ κ)`. In particular, any adversary of advantage at least
`1 / p` with `p ≤ 2 ^ (κ - 2)` yields `DecisionLWE` advantage at least `1 / (4 * p)`. -/
theorem advantage_publicKeyGame_sub_inv_two_pow_le (n m w : ℕ → ℕ)
    (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) (adversary : Encryption.Adversary) {κ : ℕ}
    (hm : (n κ + 1) * w κ + 2 * κ ≤ m κ) :
    (Game.advantage
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise κ)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false κ)
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise κ)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true κ) : ℝ) -
      1 / (2 : ℝ) ^ κ ≤
      2 * Game.advantage
        (distinguishingGame (LWE.realEnsemble n m w noise κ)
          (lweDistinguisher n m w adversary κ))
        (distinguishingGame (LWE.uniformEnsemble n m w κ)
          (lweDistinguisher n m w adversary κ)) := by
  have h1 : (Game.advantage
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise κ)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false κ)
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise κ)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true κ) : ℝ) ≤
      2 * Game.advantage
          (distinguishingGame (LWE.realEnsemble n m w noise κ)
            (lweDistinguisher n m w adversary κ))
          (distinguishingGame (LWE.uniformEnsemble n m w κ)
            (lweDistinguisher n m w adversary κ)) +
        hidingError (n κ) (m κ) (w κ) := by
    exact_mod_cast advantage_publicKeyGame_realEnsemble_le n m w noise adversary κ
  have h2 := hidingError_le_inv_two_pow hm
  linarith

/-- Asymptotic IND-CPA security of serialized Regev encryption under `DecisionLWE` for an
arbitrary modular error law `noise` (such as `roundedGaussian`), given efficient dimensions with
an eventual entropy surplus of `2 * security`. -/
theorem indCPA_publicKeyGame_of_decisionLWE {n m w : ℕ → ℕ}
    {noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hmargin : ∀ᶠ security in atTop, (n security + 1) * w security + 2 * security ≤ m security)
    (hLWE : DecisionLWE n m w noise)
    (adversary : Encryption.Adversary) (hadversary : adversary.IsPPT) :
    Negligible fun security => Game.advantage
      (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary false security)
      (Encryption.publicKeyGame (LWE.realEnsemble n m w noise security)
        (fun k => encryptSerialized (n k) (m k) (w k)) adversary true security) := by
  have hsource := hLWE.encoded (lweDistinguisher n m w adversary)
    (isPPT_lweDistinguisher hn hm hw hadversary)
  have := negligible_sqrt_pow_two_div_pow_two hmargin
  negligible [hidingError] using advantage_publicKeyGame_realEnsemble_le n m w noise adversary

/-- Corollary 1.4(a) security half: for any fixed multiplier `k`, serialized Regev encryption at
dimension `k * n`, sample count `sampleCount k n`, modulus `2 ^ n`, and rounded Gaussian error
`roundedGaussian (2 ^ n) (noiseRate k n)` is IND-CPA secure under the corresponding `DecisionLWE`
assumption. -/
theorem indCPA_roundedGaussian_fixed_of_decisionLWE (k : ℕ)
    (hLWE : DecisionLWE (fun n => k * n) (fun n => sampleCount k n) id
      (fun n => roundedGaussian (2 ^ n) (noiseRate k n)))
    (adversary : Encryption.Adversary) (hadversary : adversary.IsPPT) :
    Negligible fun security => Game.advantage
      (Encryption.publicKeyGame
        (LWE.realEnsemble (fun n => k * n) (fun n => sampleCount k n) id
          (fun n => roundedGaussian (2 ^ n) (noiseRate k n)) security)
        (fun n => encryptSerialized (k * n) (sampleCount k n) n) adversary false security)
      (Encryption.publicKeyGame
        (LWE.realEnsemble (fun n => k * n) (fun n => sampleCount k n) id
          (fun n => roundedGaussian (2 ^ n) (noiseRate k n)) security)
        (fun n => encryptSerialized (k * n) (sampleCount k n) n) adversary true security) :=
  indCPA_publicKeyGame_of_decisionLWE (by fun_prop) (by fun_prop [sampleCount])
    (by fun_prop) (Eventually.of_forall (sampleCount_entropy_margin k)) hLWE adversary hadversary

end Cslib.Crypto.Regev
