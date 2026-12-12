/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Collision
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Sqrt

/-!
# Collisions of a function on uniform samples

For a function `f : M → β` whose values lie in a finite set `D`, and `s` independent uniform
samples `x : Fin s → M`, this module bounds from below the probability that two samples are
different points with the same value under `f`:

`1 - exp (-s (s - 1) / (2 |D|)) - C(s, 2) / |M| ≤ P(∃ i j, f (x i) = f (x j) ∧ x i ≠ x j)`.

This is the probabilistic content of [BonehShoup2023], §8.3, Lemma 8.2 (printed p. 294), with its
two error terms kept explicit. The first term is Theorem B.1(i) for the pushforward law of the
values, which is not uniform in general; the proof applies
`Cslib.Probability.PMF.one_sub_exp_neg_le_iid_not_injective`, which holds for every law. The second
term bounds the probability that two samples are the same point, by the union bound
`Cslib.Probability.PMF.iid_not_injective_le`.

## Differences from [BonehShoup2023]

* Lemma 8.2 is stated for a hash function `H : M → T` with `N = |T|`. Here `f` is any function
  with values in a finite set `D`, and `|D|` plays the part of `N`.
* The book bounds the probability that two samples are equal messages by Theorem B.1(ii), which
  gives at most `1/5` for its parameters. Here the union bound `C(s, 2) / |M|` is used. It needs no
  side condition, and for the book's parameters it is at most `0.06`.
* The book's constants are `3/4 - 1/5 > 1/2`. Here they are `1 - 1/4 - 1/8 ≥ 1/2`.

## Main results

* `Cslib.Probability.PMF.monotone_iid_exists_collision_toReal`: adding independent draws
  does not lower the collision probability.
* `Cslib.Probability.PMF.exists_birthdaySubsample_le`: a subsample size preserves the quadratic
  lower bound up to a constant even when the full pair count exceeds the range size.

* `Cslib.Probability.PMF.one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision`: the
  lower bound displayed above.
* `Cslib.Probability.PMF.half_le_one_sub_exp_neg_sub_choose_of_hundred_mul_le`: with the book's
  parameters `|M| ≥ 100 N` and `s = ⌈2 √N⌉ + 1`, the bound is at least `1/2`.

* `Cslib.Probability.PMF.one_eighth_le_iid_uniformOfFintype_exists_collision`: for a range bound
  of size `N ≥ 16` and `|M| ≥ N²`, the collision probability is at least `1/8` after
  `⌊√N⌋` draws.

* `Cslib.Probability.PMF.choose_div_four_le_iid_uniformOfFintype_exists_collision`:
  for at most `|D|` sample pairs and `|M| ≥ 4 |D|`, the probability is at least
  `C(s, 2) / (4 |D|)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], §8.3, Lemma 8.2 and Algorithm BirthdayAttack (printed
  pp. 294–295); Appendix B.1, Theorem B.1 (printed p. 1101).
-/

public section

namespace Cslib.Probability.PMF

/-- Additional independent samples cannot decrease the chance of a collision between
distinct inputs to a function. -/
theorem monotone_iid_exists_collision_toReal {M β : Type*} (μ : PMF M) (f : M → β) :
    Monotone (fun k : ℕ => ((iid μ k).toOuterMeasure
      {x | ∃ i j, f (x i) = f (x j) ∧ x i ≠ x j}).toReal) := by
  apply monotone_nat_of_le_succ
  intro k
  have hTail : (iid μ (k + 1)).map (fun x : Fin (k + 1) → M => Fin.tail x) = iid μ k := by
    simp only [iid, monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
      Fin.tail_cons, PMF.bind_const]
    exact PMF.map_id _
  change ((iid μ k).toOuterMeasure _).toReal ≤ ((iid μ (k + 1)).toOuterMeasure _).toReal
  rw [← hTail, PMF.toOuterMeasure_map_apply]
  exact toOuterMeasure_toReal_mono _ (fun x ⟨i, j, hij, hne⟩ => ⟨i.succ, j.succ, hij, hne⟩)

open scoped NNReal in
/-- A sample budget contains a subsample with at most D pairs that preserves the quadratic
birthday lower bound up to a constant saturation threshold. -/
theorem exists_birthdaySubsample_le (q D : ℕ) (hD : 0 < D) :
    ∃ s ≤ q, s.choose 2 ≤ D ∧
      min ((q.choose 2 : ℝ≥0) / (4 * D)) (1 / 32) ≤ (s.choose 2 : ℝ≥0) / (4 * D) := by
  let t := max 2 (Nat.sqrt D)
  have ht : t.choose 2 ≤ D := by
    rcases le_total 2 (Nat.sqrt D) with h | h
    · rw [show t = Nat.sqrt D from max_eq_right h]
      exact (Nat.choose_le_pow _ _).trans (Nat.sqrt_le' _)
    · rw [show t = 2 from max_eq_left h]
      exact Nat.succ_le_of_lt hD
  refine ⟨min q t, min_le_left _ _, (Nat.choose_le_choose 2 (min_le_right _ _)).trans ht, ?_⟩
  by_cases hq : q ≤ t
  · rw [min_eq_left hq]
    exact min_le_left _ _
  · rw [min_eq_right (le_of_lt (not_le.mp hq))]
    refine (min_le_right _ _).trans ?_
    have hRoot : Nat.sqrt D ≤ t := le_max_right _ _
    have hUpper : D ≤ t * t + t + t :=
      (Nat.sqrt_le_add _).trans
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hRoot hRoot) hRoot) hRoot)
    have hSquare : t * 2 ≤ t * t := Nat.mul_le_mul_left t (le_max_left _ _)
    have hPairs : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel]
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self t)
    have hNumeric : D ≤ 8 * t.choose 2 := by
      rw [show 8 * t.choose 2 = 4 * (2 * t.choose 2) by ring, hPairs,
        Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast Nat.mul_pos (by decide : 0 < 4) hD),
      one_mul]
    have hCast : (D : ℝ≥0) ≤ 8 * (t.choose 2 : ℝ≥0) := by exact_mod_cast hNumeric
    exact (mul_le_mul_of_nonneg_left hCast (by norm_num : (0 : ℝ≥0) ≤ 4)).trans_eq (by ring)

variable {M β : Type} [Fintype M] [Nonempty M]

/-- **Collisions of a function on uniform samples** (the probabilistic content of
[BonehShoup2023], §8.3, Lemma 8.2, printed p. 294, with explicit error terms): if every value of
`f` lies in the finite set `D`, then among `s` independent uniform samples two are different points
with the same value of `f` with probability at least
`1 - exp (-s (s - 1) / (2 |D|)) - C(s, 2) / |M|`. -/
theorem one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision (f : M → β)
    (D : Finset β) (hf : ∀ m, f m ∈ D) (s : ℕ) :
    1 - Real.exp (-(s * (s - 1) / (2 * D.card))) - s.choose 2 * (Fintype.card M : ℝ)⁻¹ ≤
      ((iid (uniformOfFintype M) s).toOuterMeasure
        {x | ∃ i j, f (x i) = f (x j) ∧ x i ≠ x j}).toReal := by
  classical
  set μ := iid (uniformOfFintype M) s
  let g : M → D := fun m => ⟨f m, hf m⟩
  have hvalues : 1 - Real.exp (-(s * (s - 1) / (2 * D.card))) ≤
      (μ.toOuterMeasure {x | ¬ Function.Injective fun i => g (x i)}).toReal := by
    have h := one_sub_exp_neg_le_iid_not_injective ((uniformOfFintype M).map g) s
    rwa [iid_map, PMF.toOuterMeasure_map_apply, Fintype.card_coe] at h
  have hpoints : (μ.toOuterMeasure {x | ¬ Function.Injective x}).toReal ≤
      s.choose 2 * (Fintype.card M : ℝ)⁻¹ :=
    collisionProbability_uniform (α := M) ▸ iid_not_injective_le (uniformOfFintype M) s
  have hsub : {x : Fin s → M | ¬ Function.Injective fun i => g (x i)} ⊆
      {x | ∃ i j, f (x i) = f (x j) ∧ x i ≠ x j} ∪ {x | ¬ Function.Injective x} := by
    intro x hx
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hx
    by_cases hm : x i = x j
    · exact Or.inr fun hinj => hne (hinj hm)
    · exact Or.inl ⟨i, j, congrArg Subtype.val hij, hm⟩
  have hunion : (μ.toOuterMeasure {x | ¬ Function.Injective fun i => g (x i)}).toReal ≤
      (μ.toOuterMeasure {x | ∃ i j, f (x i) = f (x j) ∧ x i ≠ x j}).toReal +
        (μ.toOuterMeasure {x | ¬ Function.Injective x}).toReal := by
    ennreal_to_real using (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
      (MeasureTheory.measure_union_le _ _)
  linarith

/-- The bound of `one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision` is at least
`1/2` once `s (s - 1) ≥ 4 N` and `K ≥ 4 s (s - 1)`: then `exp (-s (s - 1) / (2 N)) ≤ 1/4` and
`C(s, 2) / K ≤ 1/8`. -/
private theorem half_le_one_sub_exp_neg_sub_choose {N K s : ℕ} (hN : 0 < N)
    (hs : 4 * (N : ℝ) ≤ s * (s - 1)) (hK : 4 * ((s : ℝ) * (s - 1)) ≤ K) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-(s * (s - 1) / (2 * N))) - s.choose 2 * (K : ℝ)⁻¹ := by
  have hK' : (0 : ℝ) < K := by cast_linarith
  have hexp : Real.exp (-(s * (s - 1) / (2 * N))) ≤ 1 / 4 := by
    refine (Real.exp_le_half_pow 2 ?_).trans_eq (by norm_num)
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    cast_linarith
  have hch : (s.choose 2 : ℝ) * (K : ℝ)⁻¹ ≤ 1 / 8 := by
    rw [Nat.cast_choose_two, ← div_eq_mul_inv, div_le_iff₀ hK']
    linarith
  linarith

/-- **The parameters of Lemma 8.2** ([BonehShoup2023], §8.3, Algorithm BirthdayAttack, printed
p. 294): for `K ≥ 100 N` and `s = ⌈2 √N⌉ + 1`,
`1/2 ≤ 1 - exp (-s (s - 1) / (2 N)) - C(s, 2) / K`. With `r = ⌈2 √N⌉`, `4 N ≤ r (r + 1) ≤ 12 N`. -/
theorem half_le_one_sub_exp_neg_sub_choose_of_hundred_mul_le {N K : ℕ} (hN : 0 < N)
    (hK : 100 * N ≤ K) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-(((⌈2 * Real.sqrt N⌉₊ + 1 : ℕ) : ℝ) *
        (((⌈2 * Real.sqrt N⌉₊ + 1 : ℕ) : ℝ) - 1) / (2 * N))) -
      (⌈2 * Real.sqrt N⌉₊ + 1).choose 2 * (K : ℝ)⁻¹ := by
  set r := ⌈2 * Real.sqrt N⌉₊
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have hsq0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt N ≤ N := by cast_nlinarith
  have hr1 : 2 * Real.sqrt N ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) < 2 * Real.sqrt N + 1 := Nat.ceil_lt_add_one (by positivity)
  refine half_le_one_sub_exp_neg_sub_choose hN ?_ ?_ <;> cast_nlinarith

/-- If a function's values lie in a set `D` of size at least 16 and its domain has at least
`|D|²` points, `⌊√|D|⌋` independent uniform draws contain two distinct points with the same
value with probability at least `1/8`. -/
theorem one_eighth_le_iid_uniformOfFintype_exists_collision (f : M → β)
    (D : Finset β) (hf : ∀ m, f m ∈ D) (hcard : 16 ≤ D.card)
    (hdomain : D.card * D.card ≤ Fintype.card M) :
    (1 / 8 : ℝ) ≤
      ((iid (uniformOfFintype M) (Nat.sqrt D.card)).toOuterMeasure
        {x | ∃ i j, f (x i) = f (x j) ∧ x i ≠ x j}).toReal := by
  let N := D.card
  let s := Nat.sqrt N
  refine le_trans ?_ (one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision f D hf s)
  have hNpos : (0 : ℝ) < N := by cast_linarith
  have hMpos : (0 : ℝ) < Fintype.card M := by cast_nlinarith
  have hexponent : (1 / 5 : ℝ) ≤ s * (s - 1) / (2 * N) := by
    rw [le_div_iff₀ (by positivity)]
    cast_nlinarith [sq_nonneg ((s : ℝ) - 4), (Nat.le_sqrt' (m := 4)).mpr hcard, Nat.lt_succ_sqrt' N]
  have hexp : Real.exp (-(s * (s - 1) / (2 * N))) ≤ (5 / 6 : ℝ) := by
    calc
      _ ≤ Real.exp (-(1 / 5 : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hexponent)
      _ ≤ 5 / 6 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hrepeat : (s.choose 2 : ℝ) * (Fintype.card M : ℝ)⁻¹ ≤ 1 / 32 := by
    rw [Nat.cast_choose_two, ← div_eq_mul_inv, div_le_iff₀ hMpos]
    cast_nlinarith [Nat.sqrt_le N, mul_nonneg (by cast_linarith : (0 : ℝ) ≤ N - 16) hNpos.le]
  linarith

/-- If the number of sample pairs is at most the range bound size and the domain has at
least four times that size, independent uniform samples contain two distinct points
with the same value with probability at least `s.choose 2 / (4 * D.card)`. -/
theorem choose_div_four_le_iid_uniformOfFintype_exists_collision (f : M → β)
    (D : Finset β) (hf : ∀ m, f m ∈ D) {s : ℕ}
    (hDomain : 4 * D.card ≤ Fintype.card M) (hPairs : s.choose 2 ≤ D.card) :
    (s.choose 2 : ℝ) / (4 * D.card) ≤
      ((iid (uniformOfFintype M) s).toOuterMeasure
        {x | ∃ i j, f (x i) = f (x j) ∧ x i ≠ x j}).toReal := by
  have hD := Finset.card_pos.mpr ⟨_, hf (Classical.choice inferInstance)⟩
  refine le_trans ?_ (one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision f D hf s)
  let x := (s.choose 2 : ℝ) / D.card
  have hD' : (0 : ℝ) < D.card := by exact_mod_cast hD
  have hDomain' : (4 : ℝ) * D.card ≤ Fintype.card M := by exact_mod_cast hDomain
  have hX0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hD'.le
  have hX1 : x ≤ 1 := (div_le_one hD').mpr (by exact_mod_cast hPairs)
  have hRepetitions : (s.choose 2 : ℝ) * (Fintype.card M : ℝ)⁻¹ ≤ x / 4 := by
    calc
      _ ≤ (s.choose 2 : ℝ) * (4 * (D.card : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hDomain') (Nat.cast_nonneg _)
      _ = x / 4 := by dsimp [x]; ring
  have hExponent : (s : ℝ) * (s - 1) / (2 * D.card) = x := by
    dsimp only [x]
    rw [Nat.cast_choose_two]
    ring
  have hResult : (s.choose 2 : ℝ) / (4 * D.card) = x / 4 := by dsimp [x]; ring
  rw [hExponent, hResult]
  linarith [Real.exp_neg_le_one_sub_div_two hX0 hX1]

end Cslib.Probability.PMF
