/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration for independent finite samples

The finite-PMF form of Hoeffding's inequality exposes ordinary sums and event probabilities.
Its proof specializes McDiarmid's bounded-differences inequality
(`CslibFrontier.Probability.BoundedDifferences`) to sums of bounded coordinate scores via linearity
of expectation (`sum_pi_mul_sum`). No measurable-space choices appear in the client-facing
statements.

## Main results

* `Cslib.Probability.PMF.pi_sum_le_mean_sub`: lower-tail concentration of bounded scores.
* `Cslib.Probability.PMF.pi_sum_ge_mean_add`: the corresponding upper-tail bound.
* `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`: the two-sided bound.
* `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`,
  `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` and
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`: the three bounds for `[0, 1]`-valued
  scores at deviation `card ι * γ`, with the exponent `-2 card ι γ²` already normalized.
* `Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le`: the two-sided bound for the
  empirical average of a `[-1, 1]`-valued function at independent samples of any distribution.
* `Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le`: its special case at independent
  uniform points.
* `Cslib.Probability.PMF.iid_bool_count_far_le`: two-sided finite Hoeffding bound for the count of
  `true` draws in `N` i.i.d. Boolean trials.
* `Cslib.Probability.PMF.pi_iid_freq_hoeffding_union`: simultaneous two-sided finite Hoeffding
  union bound for empirical frequencies across a finite family of independent i.i.d. trials.

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963].
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Section 3.3 and Proposition 1.
  These bounded-score estimates support repetition in entropy extraction; they do not assert
  the full smoothed conditional-entropy statement of that proposition.

Adapted from Probability/Concentration.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, reusing Mathlib's sub-Gaussian estimates.

-/

public section

namespace Cslib.Probability.PMF

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

omit [Fintype ι] [∀ i, Fintype (α i)] in
open Classical in
/-- Clamp each coordinate score to `0` outside the support of `p i`, so that it lies in
`[0, bound]` everywhere while preserving the score and its mean on the support of `pi p`. -/
private noncomputable def clampScore (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (i : ι) (a : α i) : ℝ :=
  if a ∈ (p i).support then score i a else 0

omit [∀ i, Fintype (α i)] in
open Classical in
private theorem hasBoundedDifferences_clampScore (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) :
    HasBoundedDifferences (fun outcome => ∑ i, clampScore p score i (outcome i))
      (fun _ => bound) := by
  have hmem (i : ι) (a : α i) : clampScore p score i a ∈ Set.Icc 0 bound := by
    dsimp only [clampScore]
    split_ifs with ha
    · exact hscore i a ha
    · exact ⟨le_rfl, hbound⟩
  exact hasBoundedDifferences_sum fun i a b =>
    abs_sub_le_iff.mpr ⟨by linarith [(hmem i a).2, (hmem i b).1],
      by linarith [(hmem i b).2, (hmem i a).1]⟩

omit [∀ i, Fintype (α i)] in
private theorem sum_clampScore_eq_of_mem_support [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {outcome : ∀ i, α i} (houtcome : outcome ∈ (pi p).support) :
    ∑ i, clampScore p score i (outcome i) = ∑ i, score i (outcome i) :=
  Finset.sum_congr rfl fun i _ => ite_eq_left ((mem_support_pi_iff p outcome).mp houtcome i)

private theorem sum_pi_mul_sum_clampScore_eq [DecidableEq ι]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ) :
    ∑ y, (pi p y).toReal * ∑ i, clampScore p score i (y i) =
      ∑ i, ∑ a, (p i a).toReal * score i a := by
  rw [sum_pi_mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    sum_toReal_mul_congr_support (p i) fun a ha => ite_eq_left ha

private theorem toOuterMeasure_pi_clampScore_eq [DecidableEq ι]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ) (P : ℝ → ℝ → Prop) :
    (pi p).toOuterMeasure
      {outcome | P (∑ i, score i (outcome i)) (∑ i, ∑ a, (p i a).toReal * score i a)} =
    (pi p).toOuterMeasure
      {x | P (∑ i, clampScore p score i (x i))
        (∑ y, (pi p y).toReal * ∑ i, clampScore p score i (y i))} :=
  toOuterMeasure_congr_on_support (pi p) fun outcome ho => by
    simp only [Set.mem_ofPred_eq, sum_clampScore_eq_of_mem_support p score ho,
      sum_pi_mul_sum_clampScore_eq]

omit [∀ i, Fintype (α i)] in
private theorem sum_const_sq_eq (bound : ℝ) :
    (∑ _i : ι, bound ^ 2) = Fintype.card ι * bound ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [∀ i, Fintype (α i)] in
private theorem sum_const_sq_pos [Nonempty ι] {bound : ℝ} (hbound : 0 < bound) :
    0 < ∑ _i : ι, bound ^ 2 := by
  rw [sum_const_sq_eq]
  positivity

/-- The sum of independent bounded scores over a nonempty index type falls below its mean only with
exponentially small probability. The scores and their means are finite sums; all probabilities are
ordinary PMFs, and `0 < bound` ensures the Hoeffding denominator is strictly positive. -/
theorem pi_sum_le_mean_sub [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {outcome |
      ∑ i, score i (outcome i) ≤ (∑ i, ∑ a, (p i a).toReal * score i a) - ε}).toReal ≤
        Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) := by
  classical
  rw [toOuterMeasure_pi_clampScore_eq p score (fun s m => s ≤ m - ε), ← sum_const_sq_eq]
  exact (hasBoundedDifferences_clampScore p score hbound.le hscore).pi_le_mean_sub p
    (sum_const_sq_pos hbound) hε

/-- The upper-tail counterpart of `pi_sum_le_mean_sub`, obtained by clamping scores outside the
support and applying `HasBoundedDifferences.pi_ge_mean_add`. -/
theorem pi_sum_ge_mean_add [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {outcome |
      (∑ i, ∑ a, (p i a).toReal * score i a) + ε ≤ ∑ i, score i (outcome i)}).toReal ≤
        Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) := by
  classical
  rw [toOuterMeasure_pi_clampScore_eq p score (fun s m => m + ε ≤ s), ← sum_const_sq_eq]
  exact (hasBoundedDifferences_clampScore p score hbound.le hscore).pi_ge_mean_add p
    (sum_const_sq_pos hbound) hε

/-- The two-sided finite Hoeffding bound, with an explicit factor of two for the two tails. -/
theorem pi_sum_abs_sub_mean_ge [Nonempty ι] (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    {bound ε : ℝ} (hbound : 0 < bound)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 bound) (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {outcome |
      ε ≤ |(∑ i, score i (outcome i)) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-2 * ε ^ 2 / (Fintype.card ι * bound ^ 2)) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (pi p)
    (fun outcome => ∑ i, score i (outcome i)) (∑ i, ∑ a, (p i a).toReal * score i a) ε,
    pi_sum_ge_mean_add p score hbound hscore hε, pi_sum_le_mean_sub p score hbound hscore hε]

omit [∀ i, Fintype (α i)] in
/-- The Hoeffding exponent at `bound = 1` and deviation `card ι * γ`, in normalized form. -/
private theorem hoeffding_exponent_card_mul [Nonempty ι] (γ : ℝ) :
    -2 * ((Fintype.card ι : ℝ) * γ) ^ 2 / (Fintype.card ι * 1 ^ 2) =
      -2 * Fintype.card ι * γ ^ 2 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- `pi_sum_le_mean_sub` for `[0, 1]`-valued scores and deviation `card ι * γ`, with the exponent
in normalized form: the sum falls `card ι * γ` below its mean with probability at most
`exp (-2 card ι γ²)`. -/
theorem pi_sum_le_mean_sub_card_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi p).toOuterMeasure {outcome | ∑ i, score i (outcome i) ≤
      (∑ i, ∑ a, (p i a).toReal * score i a) - Fintype.card ι * γ}).toReal ≤
        Real.exp (-2 * Fintype.card ι * γ ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans_eq
      ENNReal.toReal_one
  rw [← hoeffding_exponent_card_mul]
  exact pi_sum_le_mean_sub p score zero_lt_one hscore (by positivity)

/-- `pi_sum_ge_mean_add` for `[0, 1]`-valued scores and deviation `card ι * γ`, with the exponent
in normalized form. -/
theorem pi_sum_ge_mean_add_card_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi p).toOuterMeasure {outcome | (∑ i, ∑ a, (p i a).toReal * score i a) +
      Fintype.card ι * γ ≤ ∑ i, score i (outcome i)}).toReal ≤
        Real.exp (-2 * Fintype.card ι * γ ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans_eq
      ENNReal.toReal_one
  rw [← hoeffding_exponent_card_mul]
  exact pi_sum_ge_mean_add p score zero_lt_one hscore (by positivity)

/-- `pi_sum_abs_sub_mean_ge` for `[0, 1]`-valued scores and deviation `card ι * γ`, with the
exponent in normalized form: the sum is `card ι * γ` away from its mean with probability at most
`2 exp (-2 card ι γ²)`. -/
theorem pi_sum_abs_sub_mean_ge_card_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi p).toOuterMeasure {outcome | Fintype.card ι * γ ≤
      |(∑ i, score i (outcome i)) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-2 * Fintype.card ι * γ ^ 2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans (by norm_num)
  rw [← hoeffding_exponent_card_mul]
  exact pi_sum_abs_sub_mean_ge p score zero_lt_one hscore (by positivity)

section Average

open Finset
open scoped BigOperators

/-- **Hoeffding's inequality for an empirical average** under any distribution: the average of a
function with values in `[-1, 1]` at `m > 0` independent samples of `p` is off from its mean by at
least `γ` with probability at most `2 exp (-m γ² / 2)`. -/
theorem pi_abs_sum_div_sub_sum_mul_ge_le {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α] (p : PMF α)
    (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    (pi fun _ : Fin m => p).toOuterMeasure
      {ω | γ ≤ |(∑ j, s (ω j)) / m - ∑ a, (p a).toReal * s a|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)]
  set μ := ∑ a, (p a).toReal * s a
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have h := pi_sum_abs_sub_mean_ge (fun _ : Fin m => p)
    (fun _ a => 1 + s a) (bound := 2) (ε := m * γ) (by norm_num)
    (fun _ a _ => ⟨by linarith [(abs_le.1 (hs a)).1], by linarith [(abs_le.1 (hs a)).2]⟩)
    (by positivity)
  have hmean : ∑ a, (p a).toReal * (1 + s a) = 1 + μ := by
    simp only [mul_add, mul_one, sum_add_distrib, PMF.sum_toReal, μ]
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hevent : {ω : Fin m → α | γ ≤ |(∑ j, s (ω j)) / m - μ|} =
      {ω | m * γ ≤ |∑ j, (1 + s (ω j)) - m * (1 + μ)|} := by
    ext ω
    have hsum : ∑ j, (1 + s (ω j)) - m * (1 + μ) = m * ((∑ j, s (ω j)) / m - μ) := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    simp only [Set.mem_ofPred_eq, hsum, abs_mul, abs_of_pos hmR]
    exact (mul_le_mul_iff_right₀ hmR).symm
  rw [hevent]
  refine h.trans_eq ?_
  congr 2
  field_simp

/-- **Hoeffding's inequality for an empirical average**: the average of a function with values in
`[-1, 1]` at `m > 0` independent uniform points is off from its mean by at least `γ` with
probability at most `2 exp (-m γ² / 2)`. This is `pi_abs_sum_div_sub_sum_mul_ge_le` for the
uniform distribution. -/
theorem uniform_abs_sum_div_sub_expect_ge_le {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α]
    [Nonempty α] (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.uniformOfFintype (Fin m → α)).toOuterMeasure
      {ω | γ ≤ |(∑ j, s (ω j)) / m - 𝔼 a, s a|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  have h := pi_abs_sum_div_sub_sum_mul_ge_le (m := m) hm (PMF.uniformOfFintype α) s hs hγ
  rwa [pi_uniformOfFintype, sum_uniformOfFintype_toReal_mul] at h

/-- Two-sided finite Hoeffding bound on the `true` count under `N > 0` i.i.d. Boolean trials,
stated directly with `PMF.pi (fun _ : Fin N => μ)` (so this module does not import `PMF.iid`). -/
theorem iid_bool_count_far_le {N : ℕ} (hN : 0 < N) (μ : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi fun _ : Fin N => μ).toOuterMeasure
      {x | ε ≤
        |((Finset.univ.filter fun t => x t = true).card : ℝ) - N * (μ true).toReal|}).toReal ≤
        2 * Real.exp (-2 * ε ^ 2 / N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  simpa [Finset.sum_boole] using
    pi_sum_abs_sub_mean_ge (fun _ : Fin N => μ) (fun _ b => if b then (1 : ℝ) else 0)
      (bound := 1) zero_lt_one (fun _ b _ => by cases b <;> simp) hε

/-- Simultaneous two-sided finite Hoeffding bound for empirical frequencies across a finite family
of independent i.i.d. trials: if each coordinate `i : ι` draws `m` independent samples from `q i`,
the probability that any empirical frequency of `target i` deviates from `(q i (target i)).toReal`
by at least `γ` is at most `2 * card ι * exp (-2 * m * γ ^ 2)`. Holds for all `m : ℕ` (including
`m = 0`) and any finite-type family `[Fintype ι]` over `[Finite α]`. -/
theorem pi_iid_freq_hoeffding_union {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq α]
    {m : ℕ} (q : ι → PMF α) (target : ι → α) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((pi fun i : ι => pi fun _ : Fin m => q i).toOuterMeasure
      {ω | ∃ i : ι, γ ≤ |(∑ j : Fin m, if ω i j = target i then (1 : ℝ) else 0) / (m : ℝ) -
        (q i (target i)).toReal|}).toReal ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
  let P : PMF (ι → Fin m → α) := pi fun i : ι => pi fun _ : Fin m => q i
  let bad (i : ι) : Set (ι → Fin m → α) :=
    {ω | γ ≤ |(∑ j : Fin m, if ω i j = target i then (1 : ℝ) else 0) / (m : ℝ) -
      (q i (target i)).toReal|}
  have hcoord (i : ι) :
      (P.toOuterMeasure (bad i)).toReal ≤ 2 * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hle1 := ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one P (bad i))
      simp only [ENNReal.toReal_one, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
        mul_one] at hle1 ⊢
      linarith
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let μ : PMF Bool := (q i).map (fun a => decide (a = target i))
    have hμ_true : μ true = q i (target i) := by
      rw [PMF.map_apply, tsum_eq_single (target i)]
      · simp
      · intro a ha
        simp [ha]
    have hmarg : P.toOuterMeasure (bad i) =
        (pi fun _ : Fin m => μ).toOuterMeasure
          {x | (m : ℝ) * γ ≤
            |((Finset.univ.filter fun j => x j = true).card : ℝ) - (m : ℝ) * (μ true).toReal|} := by
      rw [pi_map (fun _ : Fin m => q i) (fun _ a => decide (a = target i)),
        PMF.toOuterMeasure_map_apply, ← pi_map_eval (fun i' : ι => pi fun _ : Fin m => q i') i,
        PMF.toOuterMeasure_map_apply]
      congr 1
      ext ω
      have hmul :
          ((Finset.univ.filter fun j => decide (ω i j = target i) = true).card : ℝ) -
              (m : ℝ) * (μ true).toReal =
            (m : ℝ) * ((∑ j : Fin m, if ω i j = target i then (1 : ℝ) else 0) / (m : ℝ) -
              (q i (target i)).toReal) := by
        rw [hμ_true, show (∑ j : Fin m, if ω i j = target i then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun j => decide (ω i j = target i) = true).card : ℝ) by
            simp [Finset.sum_boole]]
        field_simp [hmpos.ne']
      simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq, hmul, abs_mul, abs_of_pos hmpos]
      exact (mul_le_mul_iff_right₀ hmpos).symm
    rw [hmarg]
    refine (iid_bool_count_far_le hm μ (by positivity : 0 ≤ (m : ℝ) * γ)).trans_eq ?_
    congr 2
    field_simp [hmpos.ne']
  refine (toOuterMeasure_toReal_le_card_mul P Finset.univ bad (E := {ω | ∃ i : ι, ω ∈ bad i})
    (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩) fun i _ => hcoord i).trans_eq ?_
  rw [Finset.card_univ]
  ring

end Average

end Cslib.Probability.PMF
