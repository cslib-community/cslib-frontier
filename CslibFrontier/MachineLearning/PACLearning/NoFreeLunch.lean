/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.MachineLearning.PACLearning.VCDimension
public import Cslib.Probability.PMF
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# The No-Free-Lunch Theorem for Binary Classification

For any binary concept class `C : ConceptClass α Bool` that shatters a nonempty finite set
`W : Finset α` with `2 * m ≤ W.card` and any deterministic learner
`A : LabeledSample α Bool m → α → Bool`, this module constructs a concept `c ∈ C` such that
under the explicit uniform marginal `P = (PMF.uniformOfFinset W hW_ne).toMeasure` and its
realizable joint distribution
`D = ((PMF.uniformOfFinset W hW_ne).map (fun x => (x, c x))).toMeasure`
(satisfying `error D c = 0` and `IsRealizableBy D C`), an `m`-element i.i.d. sample triggers
misclassification error at least `1 / 4` with probability at least `1 / 2`. No measurability
hypothesis is required on `c` or on `A S`, only `[MeasurableSingletonClass α]`.

## Comparison with the textbook constants and size bounds

In [ShalevShwartzBenDavid2014, §5.1, Theorem 5.1] (with `C = Set.univ` and `2 * m ≤ |X|`) and
[ShalevShwartzBenDavid2014, §6.2, Corollary 6.4] (on a shattered set of size `2 * m`), the proof
first establishes expected risk at least `1 / 4` by averaging over labelings paired off the
observed sample, and then applies a reverse Markov inequality (`(1/4 - 1/8) / (1 - 1/8) = 1/7`)
to deduce `ℙ(error ≥ 1 / 8) ≥ 1 / 7`. Here we apply the off-sample negation pairing directly to
the indicator of `{error ≥ 1 / 4}`: for any fixed sample `xs : Fin m → W`, at least
`W.card - m` points of `W` are unseen, and any hypothesis errs on every unseen point under one
of the two paired labelings, so `e₁ + e₂ ≥ W.card - m`. When `W.card ≥ 1` and `2 * m ≤ W.card`,
we cannot have both `4 * e₁ < W.card` and `4 * e₂ < W.card` (as `4 * (e₁ + e₂) ≤ 2 * W.card - 2`
contradicts `2 * W.card ≤ 4 * (W.card - m)`). Thus at least half of all `2 ^ W.card` labelings
incur error at least `1 / 4` on every fixed sample, and double-counting selects a single `c ∈ C`
with `ℙ(error ≥ 1 / 4) ≥ 1 / 2`.

This keeps the weak size bound `2 * m ≤ W.card` (covering both the exact equality
`W.card = 2 * m` for `m ≥ 1` in Corollary 6.4 and the strict inequality `2 * m < W.card`) while
strengthening `(1 / 8, 1 / 7)` to `(1 / 4, 1 / 2)`. Because `1 / 8 ≤ 1 / 4` and `1 / 7 ≤ 1 / 2`,
the textbook `(1 / 8, 1 / 7)` statements follow immediately in
`exists_realizable_prob_error_ge_eighth_ge_seventh` and `no_free_lunch`. For the general
`(ε, δ)` Ehrenfeucht–Haussler–Kearns–Valiant sample-complexity lower bound (including randomized
PAC learners), see `CslibFrontier.MachineLearning.PACLearning.VCLowerBound`.

## Main results

* `Cslib.MachineLearning.PACLearning.exists_concept_uniformOfFinset_prob_error_ge`: under
  `P = (PMF.uniformOfFinset W hW_ne).toMeasure` with `2 * m ≤ W.card`, some `c ∈ C` forces
  `P {x | A S x ≠ c x} ≥ 1 / 4` with `P^m`-probability at least `1 / 2`.
* `Cslib.MachineLearning.PACLearning.exists_realizable_uniformOfFinset_prob_error_ge`: the same
  `(1 / 4, 1 / 2)` bound stated for the joint realizable distribution
  `D = ((PMF.uniformOfFinset W hW_ne).map (fun x => (x, c x))).toMeasure` and `error D (A S)`.
* `Cslib.MachineLearning.PACLearning.exists_realizable_prob_error_ge_eighth_ge_seventh`:
  textbook `(1 / 8, 1 / 7)` shattered-set lower bound
  [ShalevShwartzBenDavid2014, §6.2, Corollary 6.4].
* `Cslib.MachineLearning.PACLearning.no_free_lunch`: textbook `(1 / 8, 1 / 7)` No-Free-Lunch
  theorem on a finite nonempty domain with `2 * m ≤ Fintype.card α`
  [ShalevShwartzBenDavid2014, §5.1, Theorem 5.1].

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open Cslib.Probability Finset MeasureTheory
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

variable {α : Type*}

/-- On a shattered finite set `W` with `W.Nonempty` and `2 * m ≤ W.card`, for every fixed sample
of points `xs : Fin m → W` and every choice of shattering witnesses `cOf : (W → Bool) → α → Bool`
with `cOf b w = b w`, at least half of all Boolean labelings on `W` force error at least `1 / 4`
on `W`. -/
private theorem card_univ_le_two_mul_bad_labelings [DecidableEq α] {W : Finset α}
    (hW_ne : W.Nonempty) {m : ℕ} (hm : 2 * m ≤ W.card)
    (cOf : (↥W → Bool) → α → Bool) (hcOf : ∀ (b : ↥W → Bool) (w : ↥W), cOf b w.val = b w)
    (A : LabeledSample α Bool m → α → Bool) (xs : Fin m → ↥W) :
    2 ^ W.card ≤ 2 * (Finset.univ.filter fun b : ↥W → Bool =>
      W.card ≤ 4 * (W.filter fun x =>
        A (fun i => ((xs i).val, b (xs i))) x ≠ cOf b x).card).card := by
  have hW_pos : 0 < W.card := Finset.card_pos.mpr hW_ne
  let seen : Finset ↥W := Finset.univ.image xs
  let flip (b : ↥W → Bool) : ↥W → Bool := fun w => if w ∈ seen then b w else !b w
  let isBad (b : ↥W → Bool) : Prop :=
    W.card ≤ 4 * (W.filter fun x => A (fun i => ((xs i).val, b (xs i))) x ≠ cOf b x).card
  have hpair : ∀ b : ↥W → Bool, isBad b ∨ isBad (flip b) := fun b => by
    by_contra hboth
    push Not at hboth
    have hsame : (fun i => ((xs i).val, flip b (xs i))) = (fun i => ((xs i).val, b (xs i))) :=
      funext fun i => by
        have hi : xs i ∈ seen := Finset.mem_image_of_mem xs (Finset.mem_univ i)
        simp [flip, hi]
    obtain ⟨hb1, hb2⟩ := hboth
    dsimp only [isBad] at hb1 hb2
    rw [hsame] at hb2
    set h := A (fun i => ((xs i).val, b (xs i)))
    let U : Finset ↥W := Finset.univ \ seen
    have hU_card : W.card - m ≤ U.card := by
      have hseen : seen.card ≤ m := Finset.card_image_le.trans (by simp)
      have hcard : Fintype.card ↥W = W.card := Fintype.card_coe W
      have hpart : U.card + seen.card = W.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
          Nat.sub_add_cancel (hcard ▸ seen.card_le_univ)]
      omega
    have herr : ∀ (g : ↥W → Bool),
        (U.filter fun w => h w.val ≠ g w).card ≤ (W.filter fun x => h x ≠ cOf g x).card :=
      fun g => by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨-, hwg⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨w.property, by simpa [hcOf g w] using hwg⟩
    have hcovU : U.card ≤ (U.filter fun w => h w.val ≠ b w).card +
        (U.filter fun w => h w.val ≠ flip b w).card := by
      refine (Finset.card_le_card fun w hw => ?_).trans (Finset.card_union_le _ _)
      have hwn : w ∉ seen := (Finset.mem_sdiff.mp hw).right
      simp only [Finset.mem_union, Finset.mem_filter, hw, true_and, flip, hwn, ↓reduceIte]
      cases h w.val <;> cases b w <;> simp
    have h1 := herr b
    have h2 := herr (flip b)
    omega
  let Bad : Finset (↥W → Bool) := Finset.univ.filter isBad
  have hcov : (Finset.univ : Finset (↥W → Bool)) ⊆ Bad ∪ Bad.image flip := fun b _ => by
    rcases hpair b with hb | hfb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩, ?_⟩)
      funext w; dsimp only [flip]; split_ifs <;> simp
  calc 2 ^ W.card = (Finset.univ : Finset (↥W → Bool)).card := by simp
    _ ≤ (Bad ∪ Bad.image flip).card := Finset.card_le_card hcov
    _ ≤ Bad.card + (Bad.image flip).card := Finset.card_union_le _ _
    _ ≤ Bad.card + Bad.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Bad.card := (two_mul _).symm

/-- Combinatorial double-counting core of No-Free-Lunch: when `C` shatters a nonempty finite set
`W` with `2 * m ≤ W.card`, some concept `c ∈ C` incurs at least `W.card / 4` errors on `W` for
at least half of all `W.card ^ m` sample tuples `xs : Fin m → W`. -/
private theorem exists_concept_two_mul_bad_samples {C : ConceptClass α Bool}
    {W : Finset α} (hW_ne : W.Nonempty) (hW : SetShatters C (W : Set α))
    {m : ℕ} (hm : 2 * m ≤ W.card) (A : LabeledSample α Bool m → α → Bool) :
    ∃ c ∈ C, W.card ^ m ≤ 2 * (Finset.univ.filter fun xs : Fin m → ↥W =>
      W.card ≤ 4 * (W.filter fun x =>
        A (fun i => ((xs i).val, c (xs i).val)) x ≠ c x).card).card := by
  classical
  have hex_c : ∀ b : ↥W → Bool, ∃ c ∈ C, ∀ w : ↥W, c w.val = b w := fun b => by
    obtain ⟨c, hc, hcb⟩ :=
      hW {a ∈ (W : Set α) | ∃ w : ↥W, w.val = a ∧ b w = true} fun _ h => h.left
    refine ⟨c, hc, fun w => Bool.eq_iff_iff.mpr ?_⟩
    simpa [w.property, Subtype.ext_iff] using congrArg (w.val ∈ ·) hcb
  choose cOf hcOf_mem hcOf_eq using hex_c
  let bad (xs : Fin m → ↥W) (b : ↥W → Bool) : Prop :=
    W.card ≤ 4 * (W.filter fun x => A (fun i => ((xs i).val, b (xs i))) x ≠ cOf b x).card
  classical
  have hdouble : 2 ^ W.card * W.card ^ m ≤
      2 * ∑ b : ↥W → Bool, (Finset.univ.filter fun xs : Fin m → ↥W => bad xs b).card := by
    have hswap : (∑ b : ↥W → Bool, (Finset.univ.filter fun xs : Fin m → ↥W => bad xs b).card) =
        ∑ xs : Fin m → ↥W, (Finset.univ.filter fun b : ↥W → Bool => bad xs b).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc 2 ^ W.card * W.card ^ m
        = ∑ _xs : Fin m → ↥W, 2 ^ W.card := by simp [Fintype.card_coe, mul_comm]
      _ ≤ ∑ xs : Fin m → ↥W, 2 * (Finset.univ.filter fun b : ↥W → Bool => bad xs b).card :=
          Finset.sum_le_sum fun xs _ =>
            card_univ_le_two_mul_bad_labelings hW_ne hm cOf hcOf_eq A xs
  have hex_b : ∃ b : ↥W → Bool,
      W.card ^ m ≤ 2 * (Finset.univ.filter fun xs : Fin m → ↥W => bad xs b).card := by
    by_contra hall
    push Not at hall
    have hlt : 2 * ∑ b : ↥W → Bool,
        (Finset.univ.filter fun xs : Fin m → ↥W => bad xs b).card < 2 ^ W.card * W.card ^ m := by
      rw [Finset.mul_sum]
      exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hall b).trans_eq
        (by simp)
    omega
  obtain ⟨b, hb⟩ := hex_b
  refine ⟨cOf b, hcOf_mem b, hb.trans_eq ?_⟩
  congr 3
  ext xs
  simp only [bad, hcOf_eq b]

/-- Disagreement probability of arbitrary functions under `(PMF.uniformOfFinset W hW_ne).toMeasure`
equals the normalized disagreement count on `W` (without measurability assumptions). -/
private theorem uniformOfFinset_toMeasure_ne [MeasurableSpace α] [MeasurableSingletonClass α]
    {W : Finset α} (hW_ne : W.Nonempty) (f g : α → Bool) :
    (PMF.uniformOfFinset W hW_ne).toMeasure {x : α | f x ≠ g x} =
      open scoped Classical in ((W.filter fun x => f x ≠ g x).card : ℝ≥0∞) / W.card := by
  classical
  let μ : PMF α := PMF.uniformOfFinset W hW_ne
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply,
    tsum_eq_sum (s := W.filter fun x => f x ≠ g x)]
  · have hcongr : ∀ a ∈ W.filter (fun x => f x ≠ g x),
        Set.indicator {x : α | f x ≠ g x} μ a = (W.card : ℝ≥0∞)⁻¹ := fun a ha => by
      obtain ⟨haW, hfg⟩ := Finset.mem_filter.mp ha
      rw [Set.indicator_of_mem hfg]; simp [μ, PMF.uniformOfFinset_apply, haW]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro a ha
    by_cases haW : a ∈ W
    · exact Set.indicator_of_notMem (fun h => ha (Finset.mem_filter.mpr ⟨haW, h⟩)) μ
    · simp [Set.indicator_apply, PMF.uniformOfFinset_apply, haW]

/-- True 0-1 `error` of any (possibly non-measurable) hypothesis `h` under the graph pushforward
`((PMF.uniformOfFinset W hW_ne).map (fun x => (x, c x))).toMeasure` equals the normalized
disagreement count on `W`. -/
private theorem error_uniformOfFinset_map_graph [MeasurableSpace α] [MeasurableSingletonClass α]
    {W : Finset α} (hW_ne : W.Nonempty) (c h : α → Bool) :
    error ((PMF.uniformOfFinset W hW_ne).map fun x => (x, c x)).toMeasure h =
      open scoped Classical in ((W.filter fun x => h x ≠ c x).card : ℝ≥0∞) / W.card := by
  classical
  let μ : PMF α := PMF.uniformOfFinset W hW_ne
  simp only [error]
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  change μ.toOuterMeasure {x : α | h x ≠ c x} = _
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
  exact uniformOfFinset_toMeasure_ne hW_ne h c

/-- Lower-bound the `m`-fold product probability of an event containing the injective image of
`Good : Finset (Fin m → W)` when every point in the image has product mass `(W.card ^ m)⁻¹` and
`W.card ^ m ≤ 2 * Good.card`. -/
private theorem half_le_pi_of_two_mul_card {γ : Type*} [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {Q : Measure γ} [SigmaFinite Q] {W : Finset α}
    (hW_ne : W.Nonempty) {m : ℕ} (emb : ↥W → γ) (hemb : Function.Injective emb)
    (hsingle : ∀ w : ↥W, Q {emb w} = (W.card : ℝ≥0∞)⁻¹)
    {Good : Finset (Fin m → ↥W)} (hGood : W.card ^ m ≤ 2 * Good.card)
    {E : Set (Fin m → γ)} (hsub : ∀ xs ∈ Good, (fun i => emb (xs i)) ∈ E) :
    (1 / 2 : ℝ≥0∞) ≤ Measure.pi (fun _ : Fin m => Q) E := by
  classical
  have hW_pos : 0 < W.card := Finset.card_pos.mpr hW_ne
  let embPi : (Fin m → ↥W) → Fin m → γ := fun xs i => emb (xs i)
  have hinj : Function.Injective embPi :=
    fun _ _ h => funext fun i => hemb (congrFun h i)
  have hpi : ∀ xs : Fin m → ↥W,
      Measure.pi (fun _ : Fin m => Q) {embPi xs} = ((W.card : ℝ≥0∞) ^ m)⁻¹ := fun xs => by
    rw [show ({embPi xs} : Set (Fin m → γ)) = Set.univ.pi fun i => {emb (xs i)} by
      ext ys; simp [embPi, funext_iff], Measure.pi_pi]
    simp [hsingle, ENNReal.inv_pow]
  have hmeas : Measure.pi (fun _ : Fin m => Q) (Good.image embPi : Set (Fin m → γ)) =
      (Good.card : ℝ≥0∞) / (W.card : ℝ≥0∞) ^ m := by
    rw [show ((Good.image embPi : Finset (Fin m → γ)) : Set (Fin m → γ)) =
        ⋃ xs ∈ Good, ({embPi xs} : Set (Fin m → γ)) by ext ys; simp [eq_comm],
      measure_biUnion_finset (fun _ _ _ _ hab => Set.disjoint_singleton.mpr (hinj.ne hab))
        (fun _ _ => measurableSet_singleton _)]
    simp [hpi, div_eq_mul_inv]
  have hpow0 : ((W.card : ℝ≥0∞) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hW_pos.ne')
  have hpowT : ((W.card : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ (Good.card : ℝ≥0∞) / (W.card : ℝ≥0∞) ^ m := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpow0) (Or.inl hpowT), one_div,
      ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
    exact_mod_cast hGood
  refine (hhalf.trans_eq hmeas.symm).trans (measure_mono fun ys hys => ?_)
  obtain ⟨xs, hxs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hys)
  exact hsub xs hxs

/-- Convert the integer inequality `W.card ≤ 4 * k` (with `W.Nonempty`) to `1 / 4 ≤ k / W.card`
in `ℝ≥0∞`. -/
private theorem quarter_le_div_of_le_four_mul {N k : ℕ} (hN : 0 < N) (hk : N ≤ 4 * k) :
    (1 / 4 : ℝ≥0∞) ≤ (k : ℝ≥0∞) / N := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  exact_mod_cast hk

/-- **Uniform-distribution shattered-set lower bound.** If a Boolean concept class `C` shatters
a nonempty finite set `W` with `2 * m ≤ W.card`, then under the uniform probability measure
`P = (PMF.uniformOfFinset W hW_ne).toMeasure` on `W`, for every deterministic learning rule
`A : LabeledSample α Bool m → α → Bool` there exists `c ∈ C` such that
`P {x | A (fun i => (xs i, c (xs i))) x ≠ c x} ≥ 1 / 4` holds with `P^m`-probability at least
`1 / 2`. -/
theorem exists_concept_uniformOfFinset_prob_error_ge [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} {W : Finset α}
    (hW_ne : W.Nonempty) (hW : SetShatters C (W : Set α)) {m : ℕ} (hm : 2 * m ≤ W.card)
    (A : LabeledSample α Bool m → α → Bool) :
    let P : Measure α := (PMF.uniformOfFinset W hW_ne).toMeasure
    ∃ c ∈ C, (1 / 2 : ℝ≥0∞) ≤
      Measure.pi (fun _ : Fin m => P)
        {xs : Fin m → α |
          (1 / 4 : ℝ≥0∞) ≤ P {x : α | A (fun i => (xs i, c (xs i))) x ≠ c x}} := by
  classical
  intro P
  have : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  obtain ⟨c, hc, hGood⟩ := exists_concept_two_mul_bad_samples hW_ne hW hm A
  refine ⟨c, hc, half_le_pi_of_two_mul_card hW_ne Subtype.val Subtype.val_injective
    (fun w => ?_) hGood fun xs hxs => ?_⟩
  · change (PMF.uniformOfFinset W hW_ne).toMeasure {w.val} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFinset_apply, w.property]
  · simp only [Set.mem_ofPred_eq, P, uniformOfFinset_toMeasure_ne hW_ne]
    exact quarter_le_div_of_le_four_mul (Finset.card_pos.mpr hW_ne) (Finset.mem_filter.mp hxs).right

/-- **Joint realizable uniform-distribution lower bound on a shattered set.** If `C` shatters a
nonempty finite set `W` with `2 * m ≤ W.card`, then for every deterministic learner `A` there
exists `c ∈ C` such that the realizable joint probability measure
`D = ((PMF.uniformOfFinset W hW_ne).map (fun x => (x, c x))).toMeasure` satisfies `error D c = 0`,
`IsRealizableBy D C`, and `ℙ_{S ~ D^m}(error D (A S) ≥ 1 / 4) ≥ 1 / 2`. -/
theorem exists_realizable_uniformOfFinset_prob_error_ge [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} {W : Finset α}
    (hW_ne : W.Nonempty) (hW : SetShatters C (W : Set α)) {m : ℕ} (hm : 2 * m ≤ W.card)
    (A : LabeledSample α Bool m → α → Bool) :
    ∃ c ∈ C,
      let D : Measure (α × Bool) :=
        ((PMF.uniformOfFinset W hW_ne).map fun x => (x, c x)).toMeasure
      error D c = 0 ∧ IsRealizableBy D C ∧
        (1 / 2 : ℝ≥0∞) ≤
          Measure.pi (fun _ : Fin m => D) {S | (1 / 4 : ℝ≥0∞) ≤ error D (A S)} := by
  classical
  obtain ⟨c, hc, hGood⟩ := exists_concept_two_mul_bad_samples hW_ne hW hm A
  let μD : PMF (α × Bool) := (PMF.uniformOfFinset W hW_ne).map fun x => (x, c x)
  have herr0 : error μD.toMeasure c = 0 := by
    simp [μD, error_uniformOfFinset_map_graph hW_ne]
  refine ⟨c, hc, herr0, ⟨c, hc, herr0⟩,
    half_le_pi_of_two_mul_card hW_ne (fun w => (w.val, c w.val))
      (fun _ _ h => Subtype.ext (congrArg Prod.fst h)) (fun w => ?_) hGood fun xs hxs => ?_⟩
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
      tsum_eq_single w.val]
    · simp [PMF.uniformOfFinset_apply, w.property]
    · intro a ha
      simp [Prod.ext_iff, ha.symm]
  · simp only [Set.mem_ofPred_eq, error_uniformOfFinset_map_graph hW_ne]
    exact quarter_le_div_of_le_four_mul (Finset.card_pos.mpr hW_ne) (Finset.mem_filter.mp hxs).right

/-- **Shattered-set No-Free-Lunch corollary** [ShalevShwartzBenDavid2014, §6.2, Corollary 6.4].
If `C` shatters a nonempty finite set `W` with `2 * m ≤ W.card`, then for every deterministic
learner `A` from `m` examples there exists a probability distribution `D` on `α × Bool` realized
by some `c ∈ C` (specifically uniform on `{(x, c x) | x ∈ W}`) such that
`ℙ_{S ~ D^m}(error D (A S) ≥ 1 / 8) ≥ 1 / 7`. -/
theorem exists_realizable_prob_error_ge_eighth_ge_seventh [MeasurableSpace α]
    [MeasurableSingletonClass α] {C : ConceptClass α Bool} {W : Finset α}
    (hW_ne : W.Nonempty) (hW : SetShatters C (W : Set α)) {m : ℕ} (hm : 2 * m ≤ W.card)
    (A : LabeledSample α Bool m → α → Bool) :
    ∃ c ∈ C,
      let D : Measure (α × Bool) :=
        ((PMF.uniformOfFinset W hW_ne).map fun x => (x, c x)).toMeasure
      IsProbabilityMeasure D ∧ error D c = 0 ∧ IsRealizableBy D C ∧
        (1 / 7 : ℝ≥0∞) ≤
          Measure.pi (fun _ : Fin m => D) {S | (1 / 8 : ℝ≥0∞) ≤ error D (A S)} := by
  obtain ⟨c, hc, herr0, hreal, hprob⟩ :=
    exists_realizable_uniformOfFinset_prob_error_ge hW_ne hW hm A
  refine ⟨c, hc, PMF.toMeasure.isProbabilityMeasure _, herr0, hreal, ?_⟩
  have h17 : (1 / 7 : ℝ≥0∞) ≤ 1 / 2 := by norm_num
  have h18 : (1 / 8 : ℝ≥0∞) ≤ 1 / 4 := by norm_num
  exact (h17.trans hprob).trans (measure_mono fun _ hS => h18.trans hS)

/-- **No-Free-Lunch Theorem** [ShalevShwartzBenDavid2014, §5.1, Theorem 5.1]. On any finite
nonempty domain `α` with measurable singletons, if `2 * m ≤ Fintype.card α`, then for every
deterministic binary learner `A` from `m` examples there exist a labeling `f : α → Bool` and a
probability distribution `D` on `α × Bool` (uniform on the graph of `f`) with `error D f = 0`
and `ℙ_{S ~ D^m}(error D (A S) ≥ 1 / 8) ≥ 1 / 7`. -/
theorem no_free_lunch [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] [Nonempty α]
    {m : ℕ} (hm : 2 * m ≤ Fintype.card α) (A : LabeledSample α Bool m → α → Bool) :
    ∃ (f : α → Bool) (D : Measure (α × Bool)),
      IsProbabilityMeasure D ∧ error D f = 0 ∧
        (1 / 7 : ℝ≥0∞) ≤
          Measure.pi (fun _ : Fin m => D) {S | (1 / 8 : ℝ≥0∞) ≤ error D (A S)} := by
  classical
  have huniv : SetShatters (Set.univ : ConceptClass α Bool)
      ((Finset.univ : Finset α) : Set α) := fun U _ =>
    ⟨fun x => decide (x ∈ U), Set.mem_univ _, by ext x; simp⟩
  obtain ⟨f, -, hprob, herr0, -, hge⟩ :=
    exists_realizable_prob_error_ge_eighth_ge_seventh Finset.univ_nonempty huniv
      (by simpa using hm) A
  exact ⟨f, _, hprob, herr0, hge⟩

end Cslib.MachineLearning.PACLearning
