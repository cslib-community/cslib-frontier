/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.PPT

/-!
# Statistically far yet computationally indistinguishable ensembles

Computational indistinguishability is strictly weaker than statistical closeness. Pseudorandom
generators and hard-core predicates both give polynomial-time constructible ensembles that no
efficient test tells apart although they are statistically far apart
[Goldreich2007DraftR4], Section 8.2.3.2 and Exercises 8.7 and 8.8.

* A word function `g` on `n`-bit seeds takes at most `2 ^ n` values, so its output on a uniform seed
  is at statistical distance at least `1 - 2 ^ n / 2 ^ m` from a uniform `m`-bit word
  (`Cslib.Crypto.one_sub_div_le_of_closeTo_generatorEnsemble`). For a generator with stretch
  `ℓ(n) > n` this is at least `1 / 2`.
* If `f` is one-to-one on `n`-bit words, the word `f(x) b(x)` for a uniform `x` determines the
  bit `b(x)`. Replacing that bit by a fair coin therefore moves the distribution by exactly `1 / 2`
  in statistical distance, for every predicate `b`
  (`Cslib.Crypto.closeTo_generatorEnsemble_hardCoreIdeal_iff`).

Polynomial-time constructibility follows [Goldreich2007DraftR4], Section 8.2.3.3: one
probabilistic polynomial-time sampler `S` with `S(1ⁿ)` distributed as the `n`-th member. It is
stated as in `Cslib.Crypto.ComputationallyIndistinguishable.replicate_bind`, by samplers
`ℕ → ProbComp (List Bool)` that are `IsPPTOn encUnary encBits`. Statistical distance is
`Cslib.Probability.CloseTo`: `CloseTo μ ν ε` says the variation distance is at most `ε`. The
headlines prove distance at least `1 / 2` at every `n`. The draft's "statistically far apart"
(Exercise 8.9: distance greater than `1 / p(n)` for a positive polynomial `p` and all large `n`)
follows with `p = 3`.

## Main definitions

* `Cslib.Crypto.generatorImageDist`: unbounded distinguisher deciding membership in the `n`-bit
  image of a word function.

## Main results

* `Cslib.Crypto.one_sub_div_le_of_closeTo_generatorEnsemble`: the support-size lower bound.
* `Cslib.Crypto.advantage_prg_generatorImageDist_ge`,
  `Cslib.Crypto.PseudorandomGenerator.far_and_not_isPPT`,
  `Cslib.Crypto.PseudorandomGenerator.exists_far_indistinguishable`: [Goldreich2007DraftR4],
  Exercise 8.7, together with the explicit non-PPT image-membership separation.
* `Cslib.Crypto.closeTo_generatorEnsemble_hardCoreIdeal_iff`,
  `Cslib.Crypto.advantage_hardCore_generatorImageDist_eq`,
  `Cslib.Crypto.OneWay.far_and_not_isPPT_of_injective`,
  `Cslib.Crypto.OneWay.exists_far_indistinguishable_of_injective`: [Goldreich2007DraftR4],
  Exercise 8.8, through the Goldreich–Levin hard core (`GoldreichLevin.padded_hardCore`) of the
  padded function `(x, r) ↦ (f(x), r)`, together with the explicit `1 / 2` non-PPT separation.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft
  r4][Goldreich2007DraftR4], Section 8.2.3 and Exercises 8.7–8.8 (PDF pp. 60–61 and 107,
  printed pp. 324–325 and 371).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal NNReal

/-! ### Support size bounds the distance from uniform -/

private def generatorImage (generator : List Bool → List Bool) (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image fun r : Fin n → Bool => generator (List.ofFn r)

private theorem toOuterMeasure_uniformList_generatorImage_le (generator : List Bool → List Bool)
    (n m : ℕ) :
    (BitString.uniformList m).toOuterMeasure (generatorImage generator n : Set (List Bool)) ≤
      2 ^ n / 2 ^ m := by
  have hcard : ((generatorImage generator n).card : ℝ≥0∞) ≤ 2 ^ n := by
    simpa only [generatorImage, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ≥0∞)).2
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n → Bool)))
          (f := fun r => generator (List.ofFn r)))
  refine (BitString.toOuterMeasure_uniformList_finset_le m (generatorImage generator n)).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact ENNReal.div_le_div_right hcard _

/-- **A word function of `n`-bit seeds is far from uniform on `m` bits**: its output on a uniform
seed takes at most `2 ^ n` values, so its statistical distance from a uniform `m`-bit word is at
least `1 - 2 ^ n / 2 ^ m`. This is the guideline of [Goldreich2007DraftR4], Exercise 8.7. -/
theorem one_sub_div_le_of_closeTo_generatorEnsemble (generator : List Bool → List Bool)
    (n m : ℕ) {ε : ℝ≥0∞}
    (h : CloseTo (generatorEnsemble generator n) (BitString.uniformList m) ε) :
    1 - 2 ^ n / 2 ^ m ≤ ε := by
  classical
  have hreal : (generatorEnsemble generator n).toOuterMeasure
      (generatorImage generator n : Set (List Bool)) = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro word hword
    rw [generatorEnsemble, BitString.uniformList, PMF.map_comp, PMF.mem_support_map_iff] at hword
    obtain ⟨r, -, rfl⟩ := hword
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  calc 1 - 2 ^ n / 2 ^ m ≤
        1 - (BitString.uniformList m).toOuterMeasure
          (generatorImage generator n : Set (List Bool)) :=
        tsub_le_tsub_left (toOuterMeasure_uniformList_generatorImage_le generator n m) 1
    _ ≤ ε := tsub_le_iff_left.2 (hreal ▸ h (generatorImage generator n))

/-- Explicit unbounded distinguisher deciding membership in the `n`-bit image of `generator`. -/
def generatorImageDist (generator : List Bool → List Bool) : Distinguisher :=
  fun n word => pure (decide (word ∈ generatorImage generator n))

private theorem bind_pure_decide_mem_finset (μ : PMF (List Bool)) (s : Finset (List Bool)) :
    (μ.bind fun w => PMF.pure (decide (w ∈ s))) true = μ.toOuterMeasure (s : Set (List Bool)) := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun w => ?_
  by_cases hw : w ∈ s
  · simp [hw]
  · simp [hw]

private theorem eval_prgRealGame_generatorImageDist (generator : List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (prgRealGame generator (generatorImageDist generator) n) = PMF.pure true := by
  simp only [prgRealGame, generatorImageDist, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff List.ofFn
    (PMF.uniformOfFintype (Fin n → Bool)) v).mp hv
  simp [generatorImage, Finset.mem_image_of_mem _ (Finset.mem_univ r)]

/-- **Generator-image advantage lower bound:** `generatorImageDist generator` achieves
distinguishing advantage at least `1 - 2 ^ n / 2 ^ length n` between `prgRealGame generator` and
`prgIdealGame length`. -/
theorem advantage_prg_generatorImageDist_ge (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (n : ℕ) :
    1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ≤
      Game.advantage (ProbComp.eval (prgRealGame generator (generatorImageDist generator) n))
        (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) := by
  have hideal : Game.succProbability
      (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) ≤
        ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) := by
    have htrue : ProbComp.eval (prgIdealGame length (generatorImageDist generator) n) true ≤
        (((2 : ℝ≥0) ^ n / (2 : ℝ≥0) ^ length n : ℝ≥0) : ℝ≥0∞) := by
      rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
      simp only [generatorImageDist, ProbComp.eval_pure]
      rw [bind_pure_decide_mem_finset _ (generatorImage generator n)]
      refine (toOuterMeasure_uniformList_generatorImage_le generator n (length n)).trans_eq ?_
      rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_pow,
        ENNReal.coe_ofNat]
    rw [Game.succProbability]
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue).trans_eq (ENNReal.toNNReal_coe _)
  have hpure : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [eval_prgRealGame_generatorImageDist, Game.advantage, hpure, NNReal.nndist_eq,
    tsub_eq_zero_of_le (Game.succProbability_le_one _), max_eq_left zero_le]
  exact tsub_le_tsub_left hideal 1

/-- Any stretching pseudorandom generator separates uniform PPT distinguishers from the unbounded
image distinguisher `generatorImageDist generator`: it is asymptotically indistinguishable against
`IsPPT encBool`, yet `generatorImageDist generator` achieves advantage at least
`1 - 2 ^ n / 2 ^ length n ≥ 1 / 2` everywhere, so `generatorImageDist generator` is not PPT. -/
theorem PseudorandomGenerator.far_and_not_isPPT
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hPRG : PseudorandomGenerator generator length) :
    Game.Indistinguishable
        (fun D n => ProbComp.eval (prgRealGame generator D n))
        (fun D n => ProbComp.eval (prgIdealGame length D n)) (IsPPT encBool) ∧
      (∀ n, (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ∧
        1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ≤
          Game.advantage (ProbComp.eval (prgRealGame generator (generatorImageDist generator) n))
            (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n))) ∧
      ¬ IsPPT encBool (generatorImageDist generator) := by
  have hind : Game.Indistinguishable
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame length D n)) (IsPPT encBool) := fun D hD => by
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hPRG.indistinguishable D hD
  have hhalf (n : ℕ) : (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) := by
    have hpow : (2 : ℝ≥0) ^ (n + 1) ≤ (2 : ℝ≥0) ^ length n :=
      pow_le_pow_right₀ (by norm_num) (hPRG.stretch n)
    have hle : ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (pow_pos (by norm_num) _), one_div, mul_comm,
        le_mul_inv_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
      simpa [pow_succ] using hpow
    calc
      (1 / 2 : ℝ≥0) = 1 - 1 / 2 := eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))
      _ ≤ 1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) := tsub_le_tsub_left hle 1
  have hnot : ¬ IsPPT encBool (generatorImageDist generator) := by
    intro hppt
    have hneg := hind (generatorImageDist generator) hppt
    exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (negligible_of_le hneg fun n =>
        (hhalf n).trans (advantage_prg_generatorImageDist_ge generator length n))
  exact ⟨hind, fun n => ⟨hhalf n, advantage_prg_generatorImageDist_ge generator length n⟩, hnot⟩

/-- The constructible form of a generator ensemble: sample a seed, then evaluate. -/
private theorem eval_map_sampleList (generator : List Bool → List Bool) (n : ℕ) :
    ProbComp.eval (generator <$> BitString.sampleList n) = generatorEnsemble generator n := by
  simp [generatorEnsemble]

/-- **Pseudorandom generators give far yet indistinguishable ensembles**
([Goldreich2007DraftR4], Exercise 8.7): the generator's output on a uniform seed and a uniform word
of the output length have polynomial-time samplers and are computationally indistinguishable, yet
their statistical distance is at least `1 - 2 ^ (n - ℓ(n)) ≥ 1 / 2` at every seed length `n`. -/
theorem PseudorandomGenerator.exists_far_indistinguishable
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (h : PseudorandomGenerator generator length) :
    ∃ X Y : ℕ → ProbComp (List Bool), IsPPTOn encUnary encBits X ∧ IsPPTOn encUnary encBits Y ∧
      ComputationallyIndistinguishable (fun n => ProbComp.eval (X n))
        (fun n => ProbComp.eval (Y n)) ∧
      ∀ n ε, CloseTo (ProbComp.eval (X n)) (ProbComp.eval (Y n)) ε → 1 / 2 ≤ ε := by
  have hg := h.polyTime
  have hl := h.polyTime_length
  refine ⟨fun n => generator <$> BitString.sampleList n,
    fun n => BitString.sampleList (length n), ?_, ?_,
    by simpa only [eval_map_sampleList, BitString.eval_sampleList] using h.indistinguishable,
    fun n ε hε => ?_⟩
  · ppt
  · ppt
  · simp only [eval_map_sampleList, BitString.eval_sampleList] at hε
    refine le_trans ?_ (one_sub_div_le_of_closeTo_generatorEnsemble generator n (length n) hε)
    have hpow : (2 : ℝ≥0∞) ^ (n + 1) ≤ 2 ^ length n :=
      pow_le_pow_right₀ one_le_two (h.stretch n)
    have hhalf : (2 : ℝ≥0∞) ^ n / 2 ^ length n ≤ 1 / 2 := by
      rw [ENNReal.div_le_iff (by positivity) (by simp), one_div, pow_succ] at *
      calc (2 : ℝ≥0∞) ^ n = 2⁻¹ * (2 ^ n * 2) := by
            rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
              mul_one]
        _ ≤ 2⁻¹ * 2 ^ length n := by gcongr
    calc (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ 1 - 2 ^ n / 2 ^ length n := tsub_le_tsub_left hhalf 1

/-! ### Hiding one bit of a one-to-one image -/

/-- The ideal hybrid of a hard-core predicate as a mixture over the seed. -/
private theorem hardCoreIdeal_eq_bind (f : List Bool → List Bool) (n : ℕ) :
    hardCoreIdeal f n = (BitString.uniformList n).bind
      (fun seed => (PMF.uniformOfFintype Bool).map (fun bit => f seed ++ [bit])) :=
  rfl

/-- Replacing the appended bit by a fair coin at least halves the probability of every word, so
the two laws are within statistical distance `1 / 2`, for every `f` and predicate. -/
private theorem closeTo_generatorEnsemble_hardCoreIdeal (f : List Bool → List Bool)
    (predicate : List Bool → Bool) (n : ℕ) :
    CloseTo (generatorEnsemble (fun seed => f seed ++ [predicate seed]) n) (hardCoreIdeal f n)
      (1 / 2) := by
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
    simp
  refine (show ENNReal.ofReal (1 / 2) = 1 / 2 by rw [hhalf, one_div]) ▸
    (CloseTo.of_le_apply (by norm_num) fun word => ?_).symm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf, generatorEnsemble, ← PMF.bind_pure_comp,
    hardCoreIdeal_eq_bind, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun seed => ?_
  rw [mul_left_comm]
  gcongr
  simp only [Function.comp_apply, PMF.pure_apply]
  split_ifs with hword
  · rw [mul_one, PMF.map_apply]
    exact le_trans (by simp [hword]) (le_tsum _ (predicate seed))
  · simp

/-- **Hiding the bit of a one-to-one image moves the law by exactly `1 / 2`**: if `f` is
one-to-one on `n`-bit words, then `f(x) b(x)` and `f(x) σ`, for a uniform `n`-bit `x` and an
independent fair bit `σ`, are at statistical distance exactly `1 / 2`, for every predicate `b`
([Goldreich2007DraftR4], Exercise 8.8). The word `f(x) b(x)` determines `b(x)`, so the event that
the last bit is the predicate of the preimage has probability `1` and `1 / 2`. -/
theorem closeTo_generatorEnsemble_hardCoreIdeal_iff {f : List Bool → List Bool}
    (predicate : List Bool → Bool) {n : ℕ} (hf : Set.InjOn f {seed | seed.length = n})
    {ε : ℝ≥0∞} :
    CloseTo (generatorEnsemble (fun seed => f seed ++ [predicate seed]) n) (hardCoreIdeal f n) ε ↔
      1 / 2 ≤ ε := by
  refine ⟨fun h => ?_, (closeTo_generatorEnsemble_hardCoreIdeal f predicate n).mono⟩
  let event : Set (List Bool) :=
    {word | ∃ seed, seed.length = n ∧ word = f seed ++ [predicate seed]}
  have hreal : (generatorEnsemble (fun seed => f seed ++ [predicate seed]) n).toOuterMeasure event
      = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro word hword
    rw [generatorEnsemble, PMF.mem_support_map_iff] at hword
    obtain ⟨seed, hseed, rfl⟩ := hword
    exact ⟨seed, BitString.length_of_mem_support_uniformList hseed, rfl⟩
  have hideal : (hardCoreIdeal f n).toOuterMeasure event ≤ 2⁻¹ := by
    rw [hardCoreIdeal_eq_bind, PMF.toOuterMeasure_bind_apply]
    refine Probability.PMF.tsum_mul_le_of_support _ fun seed hseed => ?_
    rw [PMF.toOuterMeasure_map_apply]
    calc (PMF.uniformOfFintype Bool).toOuterMeasure ((fun bit => f seed ++ [bit]) ⁻¹' event)
        ≤ (PMF.uniformOfFintype Bool).toOuterMeasure {predicate seed} := by
          refine (PMF.uniformOfFintype Bool).toOuterMeasure.mono
            fun bit ⟨other, hother, heq⟩ => ?_
          obtain ⟨himage, hbit⟩ := List.append_inj' heq rfl
          cases hf (BitString.length_of_mem_support_uniformList hseed) hother himage
          simpa using hbit
      _ = 2⁻¹ := by simp
  calc (1 : ℝ≥0∞) / 2 = 1 - 2⁻¹ := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ ε := tsub_le_iff_left.2 ((hreal ▸ h event).trans (add_le_add_left hideal ε))

/-- The padded function `(x, r) ↦ (f(x), r)` of a one-to-one `f` is one-to-one on each length. -/
private theorem injOn_paddedFunction {f : List Bool → List Bool} (hf : Function.Injective f)
    (n : ℕ) : Set.InjOn (GoldreichLevin.paddedFunction f) {seed | seed.length = n} := by
  intro seed hseed other hother heq
  simp only [Set.mem_ofPred_eq] at hseed hother
  simp only [GoldreichLevin.paddedFunction, hseed, hother] at heq
  obtain ⟨himage, hrest⟩ := List.append_inj' heq (by simp [hseed, hother])
  rw [← List.take_append_drop (n / 2) seed, ← List.take_append_drop (n / 2) other, hf himage,
    hrest]

/-- **One-to-one one-way functions give far yet indistinguishable ensembles**
([Goldreich2007DraftR4], Exercise 8.8): for a one-to-one one-way `f`, the padded function
`g(x, r) = (f(x), r)` is one-to-one with the Goldreich–Levin hard core `b(x, r) = ⟨x, r⟩`
([Goldreich2007DraftR4], Theorem 7.7; `GoldreichLevin.padded_hardCore`). The ensembles
`g(Uₙ) b(Uₙ)` and `g(Uₙ) U₁` have polynomial-time samplers and are computationally
indistinguishable, yet at statistical distance exactly `1 / 2` at every `n`. -/
theorem OneWay.exists_far_indistinguishable_of_injective {f : List Bool → List Bool}
    (hf : OneWay f) (hinj : Function.Injective f) :
    ∃ X Y : ℕ → ProbComp (List Bool), IsPPTOn encUnary encBits X ∧ IsPPTOn encUnary encBits Y ∧
      ComputationallyIndistinguishable (fun n => ProbComp.eval (X n))
        (fun n => ProbComp.eval (Y n)) ∧
      ∀ n ε, CloseTo (ProbComp.eval (X n)) (ProbComp.eval (Y n)) ε ↔ 1 / 2 ≤ ε := by
  have hg := GoldreichLevin.polyTime_paddedFunction hf.polyTime
  have hideal (n : ℕ) : ProbComp.eval (do
      let seed ← BitString.sampleList n
      let bit ← ProbComp.uniform Bool
      return GoldreichLevin.paddedFunction f seed ++ [bit]) =
        hardCoreIdeal (GoldreichLevin.paddedFunction f) n := by
    simp [hardCoreIdeal_eq_bind, PMF.map, Function.comp_def]
  have hsample := (ComputableInPolyTime.id' (encIn := encUnary)).sampleList
  have hp := ComputableInPolyTime.id' (encIn := encProd encBits encBool)
  refine ⟨fun n => (fun seed => GoldreichLevin.paddedFunction f seed ++
      [GoldreichLevin.paddedPredicate seed]) <$> BitString.sampleList n,
    fun n => do
      let seed ← BitString.sampleList n
      let bit ← ProbComp.uniform Bool
      return GoldreichLevin.paddedFunction f seed ++ [bit],
    hsample.map (ComputableInPolyTime.bitsAppend hg
      (ComputableInPolyTime.bitsCons GoldreichLevin.polyTime_paddedPredicate
        (ComputableInPolyTime.const []))),
    by simpa only [bind_pure_comp] using hsample.bind ((isPPTOn_uniform_bool encBits).map_with
      (f := fun seed bit => GoldreichLevin.paddedFunction f seed ++ [bit])
      (ComputableInPolyTime.bitsAppend (hg.comp hp.fst')
        (ComputableInPolyTime.bitsCons hp.snd' (ComputableInPolyTime.const [])))),
    by simpa only [eval_map_sampleList, hideal] using
      (GoldreichLevin.padded_hardCore hf).indistinguishable,
    fun n ε => by
      simp only [eval_map_sampleList, hideal]
      exact closeTo_generatorEnsemble_hardCoreIdeal_iff _ (injOn_paddedFunction hinj n)⟩

/-- **Exact `1 / 2` hard-core statistical separation.** Whenever `f` is injective on `n`-bit
words, `generatorImageDist (fun seed => f seed ++ [predicate seed])` separates
`f(x) ‖ predicate(x)` from `hardCoreIdeal f n` with exact distinguishing advantage `1 / 2`. -/
theorem advantage_hardCore_generatorImageDist_eq {f : List Bool → List Bool}
    (predicate : List Bool → Bool) {n : ℕ} (hf : Set.InjOn f {seed | seed.length = n}) :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed])
          (generatorImageDist (fun seed => f seed ++ [predicate seed])) n))
        (distinguishingGame (hardCoreIdeal f n)
          (generatorImageDist (fun seed => f seed ++ [predicate seed]) n)) = 1 / 2 := by
  have hideal :
      distinguishingGame (hardCoreIdeal f n)
          (generatorImageDist (fun seed => f seed ++ [predicate seed]) n) =
        PMF.uniformOfFintype Bool := by
    rw [distinguishingGame_eq_bind]
    dsimp only [hardCoreIdeal]
    simp_rw [PMF.monad_bind_eq_bind]
    rw [PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    rw [PMF.bind_map]
    simp only [Function.comp_def, generatorImageDist, ProbComp.eval_pure]
    have hiff (bit : Bool) :
        (f seed ++ [bit] ∈ generatorImage (fun s => f s ++ [predicate s]) n) ↔
          bit = predicate seed := by
      simp only [generatorImage, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, heq⟩
        obtain ⟨himg, hbit⟩ := List.append_inj' heq (by simp)
        have hseq := hf List.length_ofFn hlen himg
        rw [hseq] at hbit
        simpa using hbit.symm
      · rintro rfl
        exact ⟨BitString.ofList n seed, by simp [BitString.ofFn_ofList hlen]⟩
    have hfun : (fun bit : Bool =>
        PMF.pure (decide (f seed ++ [bit] ∈ generatorImage (fun s => f s ++ [predicate s]) n))) =
        (fun bit : Bool => PMF.pure (decide (bit = predicate seed))) :=
      funext fun bit => congrArg PMF.pure (decide_eq_decide.mpr (hiff bit))
    rw [hfun]
    change (PMF.uniformOfFintype Bool).map (fun bit => decide (bit = predicate seed)) =
      PMF.uniformOfFintype Bool
    exact PMF.uniformOfFintype_map_equiv
      ⟨fun bit => decide (bit = predicate seed), fun bit => decide (bit = predicate seed),
        fun b => by cases b <;> cases predicate seed <;> rfl,
        fun b => by cases b <;> cases predicate seed <;> rfl⟩
  have hpure : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hunif : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    rw [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  rw [eval_prgRealGame_generatorImageDist, hideal, Game.advantage, hpure, hunif, NNReal.nndist_eq,
    tsub_eq_zero_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1), max_eq_left zero_le]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

/-- **Statistical-vs-computational separation for injective one-way functions.** For any
injective `OneWay f`, the Goldreich–Levin padded pair `(paddedFunction f, paddedPredicate)` is
computationally indistinguishable from `hardCoreIdeal`, yet `generatorImageDist` on the padded
graph attains exact advantage `1 / 2` at every length `n` and is therefore not uniform PPT. -/
theorem OneWay.far_and_not_isPPT_of_injective
    {f : List Bool → List Bool} (hf : OneWay f) (hinj : Function.Injective f) :
    Game.Indistinguishable
        (fun D n => ProbComp.eval
          (prgRealGame (fun seed => GoldreichLevin.paddedFunction f seed ++
            [GoldreichLevin.paddedPredicate seed]) D n))
        (fun D n => distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction f) n) (D n))
        (IsPPT encBool) ∧
      (∀ n, Game.advantage
          (ProbComp.eval (prgRealGame (fun seed => GoldreichLevin.paddedFunction f seed ++
            [GoldreichLevin.paddedPredicate seed])
            (generatorImageDist (fun seed => GoldreichLevin.paddedFunction f seed ++
              [GoldreichLevin.paddedPredicate seed])) n))
          (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction f) n)
            (generatorImageDist (fun seed => GoldreichLevin.paddedFunction f seed ++
              [GoldreichLevin.paddedPredicate seed]) n)) = 1 / 2) ∧
      ¬ IsPPT encBool (generatorImageDist (fun seed => GoldreichLevin.paddedFunction f seed ++
        [GoldreichLevin.paddedPredicate seed])) := by
  have hind : Game.Indistinguishable
      (fun D n => ProbComp.eval
        (prgRealGame (fun seed => GoldreichLevin.paddedFunction f seed ++
          [GoldreichLevin.paddedPredicate seed]) D n))
      (fun D n => distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction f) n) (D n))
      (IsPPT encBool) := fun D hD => by
    simpa only [eval_prgRealGame] using (GoldreichLevin.padded_hardCore hf).indistinguishable D hD
  have hadv (n : ℕ) :=
    advantage_hardCore_generatorImageDist_eq (f := GoldreichLevin.paddedFunction f)
      GoldreichLevin.paddedPredicate (injOn_paddedFunction hinj n)
  have hnot : ¬ IsPPT encBool (generatorImageDist (fun seed =>
      GoldreichLevin.paddedFunction f seed ++ [GoldreichLevin.paddedPredicate seed])) := by
    intro hppt
    have hneg := hind _ hppt
    exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (negligible_of_le hneg fun n => (hadv n).ge)
  exact ⟨hind, hadv, hnot⟩

end Cslib.Crypto
