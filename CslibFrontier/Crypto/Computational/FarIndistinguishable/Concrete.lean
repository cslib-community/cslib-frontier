/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FarIndistinguishable
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete statistical-vs-computational separations for `FarIndistinguishable`

`CslibFrontier.Crypto.Computational.FarIndistinguishable` proves statistical-distance lower
bounds (`one_sub_div_le_of_closeTo_generatorEnsemble`,
`closeTo_generatorEnsemble_hardCoreIdeal_iff`) alongside computational indistinguishability of
pseudorandom generators (`PseudorandomGenerator.exists_far_indistinguishable`) and injective
Goldreich–Levin hard-core pairs (`OneWay.exists_far_indistinguishable_of_injective`).

This module materializes those statistical barriers as explicit Boolean distinguishers and concrete
`Game.IndistinguishableWithin` separations:

* **Support-membership attack (`generatorImageDist`):** Any word function `g` on `n`-bit seeds has
  an explicit distinguisher `generatorImageDist g` achieving distinguishing advantage at least
  `1 - 2 ^ n / 2 ^ length n` against uniform `length n`-bit words
  (`advantage_prg_generatorImageDist_ge`). Any resource predicate `Within` admitting
  `generatorImageDist g` therefore fails `Game.IndistinguishableWithin` below that threshold
  (`not_indistinguishableWithin_generatorImage`). For any stretching `PseudorandomGenerator`,
  this yields a concrete statistical-vs-computational separation
  (`PseudorandomGenerator.concrete_far_and_indistinguishableWithin`) and proves
  `¬ IsPPT encBool (generatorImageDist g)`.
* **Exact `1 / 2` hard-core graph attack (`hardCoreGraphDist`):** When `f` is injective on `n`-bit
  inputs, `hardCoreGraphDist f predicate` separates `f(x) ‖ predicate(x)` from `hardCoreIdeal f n`
  with exact advantage `1 / 2` (`advantage_hardCore_hardCoreGraphDist_eq`), refuting
  `Game.IndistinguishableWithin` below `1 / 2` for every `Within` admitting it
  (`not_indistinguishableWithin_hardCoreGraph`) and proving non-PPTness of the padded graph
  test (`OneWay.hardCoreGraphDist_not_isPPT_of_injective`).

## Main definitions

* `Cslib.Crypto.generatorImageDist`: unbounded image-membership distinguisher for
  `generatorEnsemble`.
* `Cslib.Crypto.hardCoreGraphDist`: unbounded graph-membership distinguisher for hard-core pairs.

## Main results

* `Cslib.Crypto.advantage_prg_generatorImageDist_ge`,
  `Cslib.Crypto.not_indistinguishableWithin_generatorImage`: `1 - 2 ^ n / 2 ^ length n` advantage
  lower bound and arbitrary-`Within` refutation.
* `Cslib.Crypto.one_sub_div_le_of_indistinguishableWithin_allTests`,
  `Cslib.Crypto.prg_indistinguishableWithin_of_closeTo`: concrete all-test variational lower and
  upper bounds matching `one_sub_div_le_of_closeTo_generatorEnsemble`.
* `Cslib.Crypto.PseudorandomGenerator.concrete_far_and_indistinguishableWithin`: joint concrete PRG
  computational bound and `≥ 1 / 2` statistical separation, plus non-PPT witness
  `generatorImageDist_not_isPPT`.
* `Cslib.Crypto.advantage_hardCore_hardCoreGraphDist_eq`,
  `Cslib.Crypto.not_indistinguishableWithin_hardCoreGraph`,
  `Cslib.Crypto.OneWay.concrete_far_and_indistinguishableWithin_of_injective`: exact `1 / 2`
  hard-core separation and non-PPT witness.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section ImageSupportSeparation

/-- Explicit unbounded distinguisher testing membership in the `n`-bit image of `generator`. -/
@[expose] def generatorImageDist (generator : List Bool → List Bool) : Distinguisher :=
  fun n word =>
    pure (decide (word ∈ Finset.univ.image fun r : Fin n → Bool => generator (List.ofFn r)))

private theorem bind_pure_decide_mem_finset (μ : PMF (List Bool)) (s : Finset (List Bool)) :
    (μ.bind fun w => PMF.pure (decide (w ∈ s))) true = μ.toOuterMeasure (s : Set (List Bool)) := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun w => ?_
  by_cases hw : w ∈ s <;> simp [hw]

/-- **Concrete statistical lower bound for any word generator.** `generatorImageDist generator`
achieves distinguishing advantage at least `1 - 2 ^ n / 2 ^ length n` between
`prgRealGame generator` and `prgIdealGame length`. -/
theorem advantage_prg_generatorImageDist_ge (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (n : ℕ) :
    1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ≤
      Game.advantage (ProbComp.eval (prgRealGame generator (generatorImageDist generator) n))
        (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) := by
  let image : Finset (List Bool) :=
    Finset.univ.image fun r : Fin n → Bool => generator (List.ofFn r)
  have hreal : ProbComp.eval (prgRealGame generator (generatorImageDist generator) n) =
      PMF.pure true := by
    simp only [prgRealGame, generatorImageDist, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
    have hmem : generator v ∈ image := by
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff List.ofFn
        (PMF.uniformOfFintype (Fin n → Bool)) v).mp hv
      exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    simp [image, hmem]
  have hideal : Game.succProbability
      (ProbComp.eval (prgIdealGame length (generatorImageDist generator) n)) ≤
        ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) := by
    have htrue : ProbComp.eval (prgIdealGame length (generatorImageDist generator) n) true ≤
        (((2 : ℝ≥0) ^ n / (2 : ℝ≥0) ^ length n : ℝ≥0) : ℝ≥0∞) := by
      rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
      simp only [generatorImageDist, ProbComp.eval_pure]
      rw [bind_pure_decide_mem_finset _ image]
      have hcard : (image.card : ℝ≥0∞) ≤ 2 ^ n := by
        simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ≥0∞)).2
            (Finset.card_image_le (s := (Finset.univ : Finset (Fin n → Bool)))
              (f := fun r => generator (List.ofFn r)))
      calc
        (BitString.uniformList (length n)).toOuterMeasure (image : Set (List Bool))
          ≤ image.card * ((1 : ℝ≥0∞) / 2 ^ length n) :=
            BitString.toOuterMeasure_uniformList_finset_le (length n) image
        _ ≤ 2 ^ n * ((1 : ℝ≥0∞) / 2 ^ length n) := mul_le_mul_of_nonneg_right hcard zero_le
        _ = 2 ^ n / 2 ^ length n := by rw [← mul_div_assoc, mul_one]
        _ = (((2 : ℝ≥0) ^ n / (2 : ℝ≥0) ^ length n : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_pow,
              ENNReal.coe_ofNat]
    rw [Game.succProbability]
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue).trans_eq (ENNReal.toNNReal_coe _)
  have hpure : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  rw [Game.advantage, hreal, hpure, NNReal.nndist_eq,
    tsub_eq_zero_of_le (Game.succProbability_le_one _), max_eq_left zero_le]
  exact tsub_le_tsub_left hideal 1

/-- Any resource predicate `Within` admitting `generatorImageDist generator` fails
`Game.IndistinguishableWithin` strictly below `1 - 2 ^ n / 2 ^ length n`. -/
theorem not_indistinguishableWithin_generatorImage {Resource : Type*}
    (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hD : Within n r (generatorImageDist generator))
    (hε : ε n r < 1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n)) :
    ¬ Game.IndistinguishableWithin
      (fun D m => ProbComp.eval (prgRealGame generator D m))
      (fun D m => ProbComp.eval (prgIdealGame length D m)) Within ε := by
  intro h
  have hle := h n r (generatorImageDist generator) hD
  exact not_le_of_gt hε ((advantage_prg_generatorImageDist_ge generator length n).trans hle)

/-- Statistical `CloseTo` gives an all-test concrete `Game.IndistinguishableWithin` upper bound. -/
theorem prg_indistinguishableWithin_of_closeTo {Resource : Type*}
    (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → ℝ≥0)
    (hclose : ∀ n, CloseTo (generatorEnsemble generator n)
      (BitString.uniformList (length n)) (ε n)) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame length D n)) Within (fun n _ => ε n) := by
  intro n _ D _
  dsimp only
  rw [eval_prgRealGame, eval_prgIdealGame, distinguishingGame_eq_bind, distinguishingGame_eq_bind]
  exact Game.advantage_bind_le_of_closeTo (hclose n) fun w => ProbComp.eval (D n w)

/-- Every all-test concrete `Game.IndistinguishableWithin` bound for `(generator, length)` must be
at least `1 - 2 ^ n / 2 ^ length n`. -/
theorem one_sub_div_le_of_indistinguishableWithin_allTests (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (ε : ℕ → Unit → ℝ≥0)
    (h : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prgRealGame generator D n))
      (fun D n => ProbComp.eval (prgIdealGame length D n)) (fun _ _ _ => True) ε) (n : ℕ) :
    1 - ((2 : ℝ≥0) ^ n) / ((2 : ℝ≥0) ^ length n) ≤ ε n () :=
  (advantage_prg_generatorImageDist_ge generator length n).trans
    (h n () (generatorImageDist generator) trivial)

/-- Any stretching pseudorandom generator separates uniform PPT distinguishers from the unbounded
statistical distinguisher `generatorImageDist generator`: it is asymptotically indistinguishable
against `IsPPT encBool`, yet `generatorImageDist generator` achieves advantage at least
`1 - 2 ^ n / 2 ^ length n ≥ 1 / 2` at every length, so `generatorImageDist generator` is not PPT. -/
theorem PseudorandomGenerator.concrete_far_and_indistinguishableWithin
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

end ImageSupportSeparation

section HardCoreSeparation

open Classical in
/-- Explicit unbounded distinguisher deciding membership in the graph `{f(x) ‖ b(x) | |x| = n}`. -/
@[expose] noncomputable def hardCoreGraphDist (f : List Bool → List Bool)
    (predicate : List Bool → Bool) : Distinguisher :=
  fun n word => pure (decide (∃ seed, seed.length = n ∧ word = f seed ++ [predicate seed]))

/-- **Exact `1 / 2` hard-core statistical separation.** Whenever `f` is injective on `n`-bit
words, `hardCoreGraphDist f predicate` separates `f(x) ‖ predicate(x)` from `hardCoreIdeal f n`
with exact distinguishing advantage `1 / 2`. -/
theorem advantage_hardCore_hardCoreGraphDist_eq {f : List Bool → List Bool}
    (predicate : List Bool → Bool) {n : ℕ} (hf : Set.InjOn f {seed | seed.length = n}) :
    Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed])
          (hardCoreGraphDist f predicate) n))
        (distinguishingGame (hardCoreIdeal f n) (hardCoreGraphDist f predicate n)) = 1 / 2 := by
  have hreal :
      ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed])
        (hardCoreGraphDist f predicate) n) = PMF.pure true := by
    simp only [prgRealGame, hardCoreGraphDist, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (PMF.bind_const _ _)
    have hlen := BitString.length_of_mem_support_uniformList hseed
    rw [@decide_eq_true _ (Classical.propDecidable _) ⟨seed, hlen, rfl⟩]
  have hideal :
      distinguishingGame (hardCoreIdeal f n) (hardCoreGraphDist f predicate n) =
        PMF.uniformOfFintype Bool := by
    rw [distinguishingGame_eq_bind]
    dsimp only [hardCoreIdeal]
    simp_rw [PMF.monad_bind_eq_bind]
    rw [PMF.bind_bind]
    have hinner : ∀ seed ∈ (BitString.uniformList n).support,
        ((PMF.uniformOfFintype Bool).map (fun bit => f seed ++ [bit])).bind
            (fun word => ProbComp.eval (hardCoreGraphDist f predicate n word)) =
          PMF.uniformOfFintype Bool := by
      intro seed hseed
      have hlen := BitString.length_of_mem_support_uniformList hseed
      rw [PMF.bind_map]
      simp only [Function.comp_def, hardCoreGraphDist, ProbComp.eval_pure]
      have hiff : ∀ bit : Bool,
          (∃ s, s.length = n ∧ f seed ++ [bit] = f s ++ [predicate s]) ↔ bit = predicate seed := by
        intro bit
        constructor
        · rintro ⟨s, hs, heq⟩
          obtain ⟨himg, hbit⟩ := List.append_inj' heq (by simp)
          have hseq := hf hlen hs himg
          subst hseq
          simpa using hbit
        · rintro rfl
          exact ⟨seed, hlen, rfl⟩
      have hfun : (fun bit : Bool =>
          PMF.pure (@decide (∃ s : List Bool, s.length = n ∧
            f seed ++ [bit] = f s ++ [predicate s]) (Classical.propDecidable _))) =
          (fun bit : Bool => PMF.pure (decide (bit = predicate seed))) := by
        funext bit
        by_cases hbit : bit = predicate seed
        · rw [@decide_eq_true _ (Classical.propDecidable _) ((hiff bit).mpr hbit),
            decide_eq_true hbit]
        · rw [@decide_eq_false _ (Classical.propDecidable _) (mt (hiff bit).mp hbit),
            decide_eq_false hbit]
      rw [hfun]
      change (PMF.uniformOfFintype Bool).map (fun bit => decide (bit = predicate seed)) =
        PMF.uniformOfFintype Bool
      exact PMF.uniformOfFintype_map_equiv
        ⟨fun bit => decide (bit = predicate seed), fun bit => decide (bit = predicate seed),
          fun b => by cases b <;> cases predicate seed <;> rfl,
          fun b => by cases b <;> cases predicate seed <;> rfl⟩
    exact (PMF.bind_congr_on_support _ _ _ hinner).trans (PMF.bind_const _ _)
  have hpure : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  have hunif : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    rw [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]
  rw [hreal, hideal, Game.advantage, hpure, hunif, NNReal.nndist_eq,
    tsub_eq_zero_of_le (by norm_num : (1 / 2 : ℝ≥0) ≤ 1), max_eq_left zero_le]
  exact (eq_tsub_of_add_eq (add_halves (1 : ℝ≥0))).symm

/-- Any resource predicate `Within` admitting `hardCoreGraphDist f predicate` fails
`Game.IndistinguishableWithin` strictly below `1 / 2` when `f` is injective on `n`-bit inputs. -/
theorem not_indistinguishableWithin_hardCoreGraph {Resource : Type*} {f : List Bool → List Bool}
    (predicate : List Bool → Bool) (Within : ℕ → Resource → Distinguisher → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hf : Set.InjOn f {seed | seed.length = n})
    (hD : Within n r (hardCoreGraphDist f predicate)) (hε : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun D m => ProbComp.eval (prgRealGame (fun seed => f seed ++ [predicate seed]) D m))
      (fun D m => distinguishingGame (hardCoreIdeal f m) (D m)) Within ε := by
  intro h
  have hle := h n r (hardCoreGraphDist f predicate) hD
  rw [advantage_hardCore_hardCoreGraphDist_eq predicate hf] at hle
  exact not_le_of_gt hε hle

private theorem injOn_paddedFunction_len {f : List Bool → List Bool} (hf : Function.Injective f)
    (n : ℕ) : Set.InjOn (GoldreichLevin.paddedFunction f) {seed | seed.length = n} := by
  intro seed hseed other hother heq
  simp only [Set.mem_ofPred_eq] at hseed hother
  simp only [GoldreichLevin.paddedFunction, hseed, hother] at heq
  obtain ⟨himage, hrest⟩ := List.append_inj' heq (by simp [hseed, hother])
  rw [← List.take_append_drop (n / 2) seed, ← List.take_append_drop (n / 2) other, hf himage,
    hrest]

/-- **Concrete statistical-vs-computational separation for injective one-way functions.** For
any injective `OneWay f`, the Goldreich–Levin padded pair `(paddedFunction f, paddedPredicate)`
is computationally indistinguishable from `hardCoreIdeal`, yet `hardCoreGraphDist` attains exact
advantage `1 / 2` at every length `n` and is therefore not uniform PPT. -/
theorem OneWay.concrete_far_and_indistinguishableWithin_of_injective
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
            (hardCoreGraphDist (GoldreichLevin.paddedFunction f)
              GoldreichLevin.paddedPredicate) n))
          (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction f) n)
            (hardCoreGraphDist (GoldreichLevin.paddedFunction f)
              GoldreichLevin.paddedPredicate n)) = 1 / 2) ∧
      ¬ IsPPT encBool (hardCoreGraphDist (GoldreichLevin.paddedFunction f)
        GoldreichLevin.paddedPredicate) := by
  have hind : Game.Indistinguishable
      (fun D n => ProbComp.eval
        (prgRealGame (fun seed => GoldreichLevin.paddedFunction f seed ++
          [GoldreichLevin.paddedPredicate seed]) D n))
      (fun D n => distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction f) n) (D n))
      (IsPPT encBool) := fun D hD => by
    simpa only [eval_prgRealGame] using (GoldreichLevin.padded_hardCore hf).indistinguishable D hD
  have hadv (n : ℕ) :
      Game.advantage
        (ProbComp.eval (prgRealGame (fun seed => GoldreichLevin.paddedFunction f seed ++
          [GoldreichLevin.paddedPredicate seed])
          (hardCoreGraphDist (GoldreichLevin.paddedFunction f)
            GoldreichLevin.paddedPredicate) n))
        (distinguishingGame (hardCoreIdeal (GoldreichLevin.paddedFunction f) n)
          (hardCoreGraphDist (GoldreichLevin.paddedFunction f)
            GoldreichLevin.paddedPredicate n)) = 1 / 2 :=
    advantage_hardCore_hardCoreGraphDist_eq _ (injOn_paddedFunction_len hinj n)
  have hnot : ¬ IsPPT encBool (hardCoreGraphDist (GoldreichLevin.paddedFunction f)
      GoldreichLevin.paddedPredicate) := by
    intro hppt
    have hneg := hind _ hppt
    exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (negligible_of_le hneg fun n => (hadv n).ge)
  exact ⟨hind, hadv, hnot⟩

end HardCoreSeparation

end Cslib.Crypto
