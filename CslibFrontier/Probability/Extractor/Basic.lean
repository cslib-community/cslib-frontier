/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Positivity

/-!
# Seeded randomness extractors

A *`(k, ε)`-extractor* `ext : Input → Seed → Output` turns every source of min-entropy at least `k`,
together with an independent uniform seed, into an output within statistical distance `ε` of
uniform (`Cslib.Probability.IsExtractor`). It is *strong* if the output stays `ε`-close to uniform
even when the seed is revealed: the pair `(seed, ext x seed)` is `ε`-close to a uniform pair
(`Cslib.Probability.IsStrongExtractor`) [Nisan, Zuckerman][NisanZuckerman1996],
[Vadhan, Chapter 6][Vadhan2012].

Strong extractors are extractors (`IsStrongExtractor.isExtractor`), and both notions apply to
`(k, δ)`-sources at the cost of `δ` (`IsExtractor.dist_le_of_isSource`,
`IsStrongExtractor.dist_le_of_isSource`).

The seed cannot be dropped. Without one, no function to `Bool` extracts even from sources missing
only one bit of min-entropy: some output value has at least half of the inputs as preimages, and
the uniform distribution on those inputs makes the output constant
(`not_isExtractor_bool_of_subsingleton`) [Vadhan, Chapter 6][Vadhan2012]. Seeded extractors and
two-source extractors are the two standard ways around this.

## Main definitions

* `Cslib.Probability.IsExtractor`: `(k, ε)`-extractors.
* `Cslib.Probability.IsStrongExtractor`: strong `(k, ε)`-extractors, whose seed may be revealed.

## Main results

* `Cslib.Probability.IsStrongExtractor.isExtractor`: strong extractors are extractors.
* `Cslib.Probability.IsExtractor.dist_le_of_isSource`,
  `Cslib.Probability.IsStrongExtractor.dist_le_of_isSource`: extraction from `(k, δ)`-sources.
* `Cslib.Probability.IsExtractor.card_bad_avgSampler_lt`: Zuckerman's two-sided weak-source
  averaging sampler ([ChattopadhyayZuckerman2019], Theorem 2.12).
* `Cslib.Probability.exists_minEntropy_map_eq_pure_bool`: a reusable Boolean-fiber witness.
* `Cslib.Probability.exists_minEntropy_map_first_eq_pure`: positive-length bit-string witness,
  fixed first output coordinate and distance at least `1 / 2` (Arora–Barak draft, exercise 16.7).
* `Cslib.Probability.not_isExtractor_bitString`: the immediate multibit non-extractor consequence.
* `Cslib.Probability.not_isExtractor_bool_of_subsingleton`: seedless extraction of one bit fails
  for sources missing one bit of min-entropy.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07],
  January 8, 2007 draft, Chapter 16, Exercise 7
* [E. Chattopadhyay, D. Zuckerman, *Explicit Two-Source Extractors and Resilient
  Functions*][ChattopadhyayZuckerman2019], Theorem 2.12 (p. 670)
* [N. Nisan, D. Zuckerman, *Randomness is Linear in Space*][NisanZuckerman1996]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6
-/

@[expose] public section

namespace Cslib.Probability

open Cslib.Probability.PMF
open scoped NNReal

variable {Input Seed Output : Type*} [Fintype Seed] [Nonempty Seed] [Fintype Output]
  [Nonempty Output]

/-- A **`(k, ε)`-extractor**: for every source of min-entropy at least `k`, applying `ext` to a
sample of the source and an independent uniform seed gives an output within statistical distance
`ε` of uniform. -/
def IsExtractor (ext : Input → Seed → Output) (k ε : ℝ) : Prop :=
  ∀ source : PMF Input, k ≤ minEntropy source →
    dist (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s)
      (PMF.uniformOfFintype Output) ≤ ε

/-- A **strong `(k, ε)`-extractor**: for every source of min-entropy at least `k`, the seed paired
with the output of `ext` is within statistical distance `ε` of a uniform pair, so the output stays
nearly uniform even given the seed. -/
def IsStrongExtractor (ext : Input → Seed → Output) (k ε : ℝ) : Prop :=
  ∀ source : PMF Input, k ≤ minEntropy source →
    dist (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, ext x s))
      (PMF.uniformOfFintype (Seed × Output)) ≤ ε

variable {ext : Input → Seed → Output} {k k' ε ε' : ℝ}

/-- Extractors remain extractors for sources with more min-entropy and with more error. -/
theorem IsExtractor.mono (h : IsExtractor ext k ε) (hk : k ≤ k') (hε : ε ≤ ε') :
    IsExtractor ext k' ε' :=
  fun source hsource => (h source (hk.trans hsource)).trans hε

/-- Strong extractors remain strong extractors for sources with more min-entropy and with more
error. -/
theorem IsStrongExtractor.mono (h : IsStrongExtractor ext k ε) (hk : k ≤ k') (hε : ε ≤ ε') :
    IsStrongExtractor ext k' ε' :=
  fun source hsource => (h source (hk.trans hsource)).trans hε

omit [Fintype Output] [Nonempty Output] in
/-- Forgetting the revealed seed of a strong extractor leaves its plain output. -/
private theorem map_snd_strong (ext : Input → Seed → Output) (source : PMF Input) :
    (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, ext x s)).map Prod.snd =
      (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s) := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Strong extractors are extractors**: discarding the revealed seed cannot increase statistical
distance. -/
theorem IsStrongExtractor.isExtractor (h : IsStrongExtractor ext k ε) : IsExtractor ext k ε :=
  fun source hsource => by
    have huniform : (PMF.uniformOfFintype (Seed × Output)).map Prod.snd =
        PMF.uniformOfFintype Output := by
      rw [← uniformOfFintype_prod, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      exact (PMF.bind_const _ _).trans (PMF.map_id _)
    rw [← map_snd_strong, ← huniform]
    exact (dist_map_le _ _ Prod.snd).trans (h source hsource)

variable [Fintype Input]

/-- **Extraction from `(k, δ)`-sources.** A `(k, ε)`-extractor applied to a `(k, δ)`-source gives an
output within `δ + ε` of uniform. -/
theorem IsExtractor.dist_le_of_isSource (h : IsExtractor ext k ε) {source : PMF Input}
    {δ : ℝ≥0} (hsource : IsSource source k δ) :
    dist (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s)
      (PMF.uniformOfFintype Output) ≤ δ + ε :=
  let ⟨close, hclose, hdist⟩ := hsource
  (dist_triangle _ (close.bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s) _).trans
    (add_le_add ((dist_bind_le source close _).trans hdist) (h close hclose))

/-- **Strong extraction from `(k, δ)`-sources.** A strong `(k, ε)`-extractor applied to a
`(k, δ)`-source gives a seed and output within `δ + ε` of a uniform pair. -/
theorem IsStrongExtractor.dist_le_of_isSource (h : IsStrongExtractor ext k ε)
    {source : PMF Input} {δ : ℝ≥0} (hsource : IsSource source k δ) :
    dist (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, ext x s))
      (PMF.uniformOfFintype (Seed × Output)) ≤ δ + ε :=
  let ⟨close, hclose, hdist⟩ := hsource
  (dist_triangle _
      (close.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, ext x s)) _).trans
    (add_le_add ((dist_bind_le source close _).trans hdist) (h close hclose))

/-! ### Weak-source averaging samplers (Zuckerman) -/

section AveragingSampler
open Finset

private theorem IsExtractor.card_bad_avgSampler_oneSided_lt [DecidableEq Output]
    (h : IsExtractor ext k ε) (R : Finset Output) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let D : ℝ := (Fintype.card Seed : ℝ)
    let μR : ℝ := (#R : ℝ) / Fintype.card Output
    (#(Finset.univ.filter fun x : Input =>
      ε * D < sgn * ((#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ) - μR * D)) : ℝ) <
      (2 : ℝ) ^ k := by
  classical
  intro D μR
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  let cnt (x : Input) : ℝ := (#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ)
  by_contra hge
  push Not at hge
  let B := Finset.univ.filter fun x : Input => ε * D < sgn * (cnt x - μR * D)
  have hB_pos : 0 < #B := by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ k) hge
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos
  have hU_ent : k ≤ minEntropy (uniformOfFinset B hB_ne) := by
    rw [minEntropy_uniformOfFinset]
    simpa [Real.logb_rpow two_pos one_lt_two.ne'] using
      Real.logb_le_logb_of_le one_lt_two (by positivity) hge
  let P := (uniformOfFinset B hB_ne).bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hP_R : (P.toOuterMeasure (R : Set Output)).toReal = (∑ x ∈ B, cnt x / D) / (#B : ℝ) := by
    rw [toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
    simp_rw [sum_map_mul, PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      uniformOfFinset_apply_toReal, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, div_eq_inv_mul, Finset.sum_boole]
    simp only [cnt, Finset.mem_coe, D, inv_mul_eq_div]
  have hdiff : (∑ x ∈ B, cnt x / D) / (#B : ℝ) - μR =
      (∑ x ∈ B, (cnt x - μR * D) / D) / (#B : ℝ) := by
    have hsum : ∑ x ∈ B, (cnt x - μR * D) / D = (∑ x ∈ B, cnt x / D) - (#B : ℝ) * μR := by
      rw [show (fun x => (cnt x - μR * D) / D) = fun x => cnt x / D - μR from funext fun x => by
            rw [sub_div, mul_div_cancel_right₀ _ hD.ne'],
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hB_pos.ne')]
  have havg : ε < sgn * ((P.toOuterMeasure (R : Set Output)).toReal - μR) := by
    rw [hP_R, hdiff, mul_div_assoc', lt_div_iff₀ (Nat.cast_pos.mpr hB_pos), Finset.mul_sum]
    calc ε * (#B : ℝ) = ∑ _x ∈ B, ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ < ∑ x ∈ B, sgn * ((cnt x - μR * D) / D) :=
        Finset.sum_lt_sum_of_nonempty hB_ne fun x hx => by
          rw [← mul_div_assoc, lt_div_iff₀ hD]
          exact (Finset.mem_filter.mp hx).2
  have hdist := abs_toOuterMeasure_toReal_sub_le_dist P (PMF.uniformOfFintype Output)
    (R : Set Output)
  rw [toOuterMeasure_uniformOfFintype_toReal,
    show (#(Finset.univ.filter fun x => x ∈ (R : Set Output)) : ℝ) / Fintype.card Output = μR by
      simp [μR]] at hdist
  have habs : sgn * ((P.toOuterMeasure (R : Set Output)).toReal - μR) ≤
      |(P.toOuterMeasure (R : Set Output)).toReal - μR| := by
    rcases hsgn with rfl | rfl
    · exact (one_mul _).trans_le (le_abs_self _)
    · exact (neg_one_mul _).trans_le (neg_le_abs _)
  linarith [h (uniformOfFinset B hB_ne) hU_ent]

/-- **Zuckerman's two-sided weak-source averaging sampler** ([ChattopadhyayZuckerman2019],
Theorem 2.12, p. 670): for any `(k, ε)`-extractor `ext` and target `R : Finset Output` with
density `μ_R = #R / |Output|`, fewer than `2 ^ (k + 1)` inputs deviate from `μ_R * |Seed|` by
strictly more than `ε * |Seed|`. -/
theorem IsExtractor.card_bad_avgSampler_lt [DecidableEq Output] (h : IsExtractor ext k ε)
    (R : Finset Output) :
    let D : ℝ := (Fintype.card Seed : ℝ)
    let μR : ℝ := (#R : ℝ) / Fintype.card Output
    (#(Finset.univ.filter fun x : Input =>
      ε * D < |(#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ) - μR * D|) : ℝ) <
      (2 : ℝ) ^ (k + 1) := by
  classical
  intro D μR
  let cnt (x : Input) : ℝ := (#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ)
  have hsub : (Finset.univ.filter fun x : Input => ε * D < |cnt x - μR * D|) ⊆
      (Finset.univ.filter fun x : Input => ε * D < (1 : ℝ) * (cnt x - μR * D)) ∪
        (Finset.univ.filter fun x : Input => ε * D < (-1 : ℝ) * (cnt x - μR * D)) := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases lt_abs.mp hx with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hcard : (#(Finset.univ.filter fun x : Input => ε * D < |cnt x - μR * D|) : ℝ) ≤
      (#(Finset.univ.filter fun x : Input => ε * D < (1 : ℝ) * (cnt x - μR * D)) : ℝ) +
        (#(Finset.univ.filter fun x : Input => ε * D < (-1 : ℝ) * (cnt x - μR * D)) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    ring
  linarith [h.card_bad_avgSampler_oneSided_lt R 1 (Or.inl rfl),
    h.card_bad_avgSampler_oneSided_lt R (-1) (Or.inr rfl)]

end AveragingSampler

/-! ### Seedless extraction is impossible -/

/-- A Boolean map has a flat source missing at most one bit of entropy on which it is constant. -/
theorem exists_minEntropy_map_eq_pure_bool [Nonempty Input] (f : Input → Bool) :
    ∃ (source : PMF Input) (b : Bool),
      Real.logb 2 (Fintype.card Input) - 1 ≤ minEntropy source ∧
      source.map f = PMF.pure b := by
  classical
  -- One of the two preimages of `f` contains at least half of the inputs.
  obtain ⟨b, hb⟩ : ∃ b : Bool,
      Fintype.card Input ≤ 2 * (Finset.univ.filter fun x => f x = b).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Input)) (fun x => f x = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
    by_cases ht : Fintype.card Input ≤ 2 * (Finset.univ.filter fun x => f x = true).card
    · exact ⟨true, ht⟩
    · exact ⟨false, by omega⟩
  set T := Finset.univ.filter fun x => f x = b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos]
    have := Fintype.card_pos (α := Input)
    omega
  have hentropy : Real.logb 2 (Fintype.card Input) - 1 ≤ minEntropy (uniformOfFinset T hT) := by
    rw [minEntropy_uniformOfFinset]
    have hcard : (0 : ℝ) < Fintype.card Input := by exact_mod_cast Fintype.card_pos
    have hle : (Fintype.card Input : ℝ) ≤ 2 * T.card := by exact_mod_cast hb
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hlog : Real.logb 2 (Fintype.card Input) ≤ Real.logb 2 (2 * T.card) :=
      Real.logb_le_logb_of_le (by norm_num) hcard hle
    rw [Real.logb_mul (by norm_num) hTpos.ne', Real.logb_self_eq_one (by norm_num)] at hlog
    linarith
  refine ⟨uniformOfFinset T hT, b, hentropy, ?_⟩
  exact PMF.map_eq_pure_iff.mpr fun x hx =>
    (Finset.mem_filter.mp ((mem_support_uniformOfFinset_iff hT x).mp hx)).2

/-- **Seedless extraction fails.** With a seed carrying no randomness, no function to `Bool` is a
`(log₂ |Input| - 1, ε)`-extractor for `ε < 1 / 2`: some output value `b` has at least half of the
inputs as preimages, and the uniform distribution on those inputs has min-entropy at least
`log₂ |Input| - 1` while its output is constantly `b`. -/
theorem not_isExtractor_bool_of_subsingleton [Nonempty Input] [Subsingleton Seed]
    (ext : Input → Seed → Bool) (hε : ε < 1 / 2) :
    ¬ IsExtractor ext (Real.logb 2 (Fintype.card Input) - 1) ε := by
  classical
  intro h
  obtain ⟨s₀⟩ := (inferInstance : Nonempty Seed)
  obtain ⟨source, b, hentropy, hmap⟩ := exists_minEntropy_map_eq_pure_bool (fun x => ext x s₀)
  have hseed : PMF.uniformOfFintype Seed = PMF.pure s₀ := by
    ext s
    simp [Fintype.card_eq_one_iff.mpr ⟨s₀, fun y => Subsingleton.elim y s₀⟩,
      Subsingleton.elim s s₀]
  have hdist := h _ hentropy
  simp only [hseed, PMF.map, PMF.pure_bind, Function.comp_def] at hmap hdist
  rw [hmap, dist_uniformOfFintype_bool] at hdist
  cases b <;> norm_num at hdist <;> linarith

/-- Explicit seedless impossibility on bit strings: a source of real min-entropy at least
`n - 1` fixes the first output bit and has output distance at least `1 / 2` from uniform.
This is [AroraBarak07], Chapter 16, §7 (printed page 319), with first coordinate indexed by
zero in Lean. Both lengths are positive; there is no efficiency assumption. -/
theorem exists_minEntropy_map_first_eq_pure {n m : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (f : BitString n → BitString m) :
    ∃ (source : PMF (BitString n)) (b : Bool),
      (n : ℝ) - 1 ≤ minEntropy source ∧
      (source.map f).map (fun y => y ⟨0, hm⟩) = PMF.pure b ∧
      1 / 2 ≤ dist (source.map f) (PMF.uniformOfFintype (BitString m)) := by
  obtain ⟨source, b, hentropy, hmap⟩ :=
    exists_minEntropy_map_eq_pure_bool (fun x => f x ⟨0, hm⟩)
  have hcard : Real.logb 2 (Fintype.card (BitString n)) = n := by
    simp [Real.logb_pow, Real.logb_self_eq_one]
  rw [hcard] at hentropy
  have hfirst : (source.map f).map (fun y => y ⟨0, hm⟩) = PMF.pure b := by
    simpa only [PMF.map_comp, Function.comp_def] using hmap
  refine ⟨source, b, hentropy, hfirst, ?_⟩
  have huniform : (PMF.uniformOfFintype (BitString m)).map (fun y => y ⟨0, hm⟩) =
      PMF.uniformOfFintype Bool := by
    rw [← pi_uniformOfFintype, pi_map_eval]
  have hdist := dist_map_le (source.map f) (PMF.uniformOfFintype (BitString m))
    (fun y => y ⟨0, hm⟩)
  rw [hfirst, huniform, dist_uniformOfFintype_bool] at hdist
  cases b <;> norm_num at hdist ⊢ <;> exact hdist

/-- With a singleton seed, no positive-length bit-string map extracts at error below `1 / 2`
from all sources of min-entropy at least the real number `n - 1`. -/
theorem not_isExtractor_bitString {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (f : BitString n → BitString m) (hε : ε < 1 / 2) :
    ¬ IsExtractor (fun x (_ : Unit) => f x) ((n : ℝ) - 1) ε := by
  intro h
  obtain ⟨source, _, hentropy, _, hdist⟩ := exists_minEntropy_map_first_eq_pure hn hm f
  have hupper := h source hentropy
  rw [show PMF.uniformOfFintype Unit = PMF.pure () from PMF.ext fun _ => by simp] at hupper
  exact not_le.mpr (hupper.trans_lt hε)
    (by simpa only [PMF.map, PMF.pure_bind, Function.comp_def] using hdist)

end Cslib.Probability
