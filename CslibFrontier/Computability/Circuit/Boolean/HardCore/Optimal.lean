/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.HardCore.Set
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Minimax.Value
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Full-cube optimal-density hard-core measure variant and conditional set corollary

Impagliazzo's hard-core lemma (`Cslib.Circuits.Boolean.exists_isHardCoreMeasure`) turns hardness
`δ` (every small circuit errs on at least a `δ` fraction of the inputs) into a hard-core measure of
density `δ`. Inspired by [Holenstein2005], Section 2.1, Lemma 2.1, this file establishes a
**full-cube, direct-input** optimal-density hard-core measure variant
(`exists_isHardCoreMeasure_optimal`): starting from hardness `δ / 2`, it produces a hard-core
measure of density `δ`. By combining this measure result with the related randomized rounding of
`CslibFrontier.Computability.Circuit.Boolean.HardCore.Set` (cf. [Holenstein2005], Section 2.1.1,
Lemma 2.2), it also derives a conditional set corollary (`exists_isHardCoreSet_optimal`).

Notice what this module proves vs. the source paper: this is **not** Holenstein's full Lemma 2.1
over a general subset `R_n` and arbitrary observation map `g` with the paper's parameter
translation, nor does `HardCore.Set` formalize Lemma 2.2's probabilistic concentration statement;
instead, all theorems operate over the full Boolean cube `BitString n` with direct input
observation, explicit size loss `s ↦ k s + 2 + 2 k (k + 2)` (`4 ε² δ² k ≥ 1`), and (for the set
corollary) the explicit counting hypothesis `hcount` and `+ 2 γ` rounding loss. This optimality is
tight up to the advantage: a hard-core measure of density `δ` and advantage `ε` certifies that
every circuit of the same size errs on at least `(1 / 2 - ε) δ 2 ^ n` inputs
(`IsHardCoreMeasure.mul_le_card_ne`).

The measure proof is a min-max argument (compare [Holenstein2005], Section 2.1). Suppose there is
no hard-core measure, and let `D = δ 2 ^ n`.

1. **Extreme measures.** For an ordering `σ` of the inputs, the measure `rankWeight D ∘ σ` gives
   weight `1` to the first `⌈D⌉ - 1` inputs, the remaining fraction to the next one and `0` to the
   others; it has mass exactly `D`. In the zero-sum game whose rows are the orderings and whose
   columns are the functions of complexity at most `s`, with the correlation of the column with
   `f` under the row's measure as payoff, an optimal row strategy mixes to a measure of mass `D`,
   which is not hard-core. So the value exceeds `2 ε D`, and an optimal column strategy `q`
   gains more than `2 ε D` against every extreme measure (`exists_weights_of_forall_exists`).
2. **The quantile.** Let `c x = 2 p x - 1` be the correlation of a function drawn from `q` with
   `f` on `x`. Sorting the inputs by `c` gives an extreme measure on the lowest scores, at a
   threshold `τ = c x₀` with `∑ x, max 0 (τ - c x) < (τ - 2 ε) D` (`exists_quantile`), so
   `2 ε < τ ≤ 1`.
3. **A clamped linear response.** A predictor that outputs `f x` with probability
   `min 1 (1 / 2 + c x / (2 τ))` errs with probability at most `max 0 (τ - c x) / (2 τ)`, less than
   `D / 2` inputs in total. It is approximated by `k` samples from `q`: if `a x` of them agree with
   `f`, output `f x` with probability `response τ (a x / k)`. The response is `1 / τ`-Lipschitz and
   the empirical frequency `a x / k` has variance at most `1 / (4 k)`, which costs at most
   `2 ε δ 2 ^ n / (2 τ)` errors in expectation (`exists_tuple_threshold_le`).
4. **Telescoping thresholds.** The randomized response is a mixture of the threshold functions
   "at least `t` of the `k` samples are true", with weights `thresholdWeight τ k t`, so one sampled
   tuple and one threshold `t` err on fewer than `D / 2` inputs (`exists_threshold_le`). That
   threshold function has complexity at most `k s + 2 + 2 k (k + 2)`
   (`Cslib.Circuits.Boolean.complexity_threshold_pi_le_of_le`), contradicting hardness `δ / 2`.

Everything is nonuniform: the circuits are arbitrary De Morgan circuits, sizes are counted as in
`Cslib.Circuits.complexity`, and nothing is claimed about constructing them.

## Scope

Advantage `ε` is meant in the convention of `Cslib.Circuits.Boolean.IsHardCoreMeasure`: agreement
on at most a `1 / 2 + ε` fraction of the mass. This module treats only the full-cube, direct-input
setting with our explicit size loss `s ↦ k s + 2 + 2 k (k + 2)` (`4 ε² δ² k ≥ 1`, independent of
`n`) and does not establish Holenstein's general `R_n` / observation-map `g` Lemma 2.1 or the
paper's parameter translation. The conditional set corollary inherits from
`Cslib.Circuits.Boolean.IsHardCoreMeasure.exists_isHardCoreSet` (related to, but not formalizing,
the concentration statement of [Holenstein2005], Section 2.1.1, Lemma 2.2) the extra advantage
`2 γ`, the restriction `δ < 1`, and the counting condition
`(C + 1) exp (-2 (γ δ (1 - δ))² 2 ^ n) < 1` on the number `C` of functions of complexity at most
`s`.

## Main results

* `Cslib.Circuits.Boolean.IsHardCoreMeasure.mul_le_card_ne`: a hard-core measure of density `δ`
  and advantage `ε` certifies hardness `(1 / 2 - ε) δ` for the same size.
* `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_optimal`: full-cube, direct-input optimal-density
  hard-core measure variant (density `δ` from hardness `δ / 2`), with size loss
  `s ↦ k s + 2 + 2 k (k + 2)` for any `k` with `4 ε² δ² k ≥ 1`.
* `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_optimal_of_le`: the same full-cube measure
  variant, from hardness for a given size `S`.
* `Cslib.Circuits.Boolean.exists_isHardCoreSet_optimal`,
  `Cslib.Circuits.Boolean.exists_isHardCoreSet_optimal_of_le`: conditional full-cube set corollaries
  adding `hcount` and `+ 2 γ` rounding loss.

## References

* [T. Holenstein, *Key agreement from weak bit agreement*][Holenstein2005], Sections 2.1 and 2.1.1
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {n : ℕ}

/-- **A hard-core measure certifies hardness.** If `M` is a hard-core measure of density `δ` for
`f` against circuits of size `s` with advantage `ε ≤ 1 / 2`, then every Boolean function of De
Morgan circuit complexity at most `s` disagrees with `f` on at least `(1 / 2 - ε) δ 2 ^ n` inputs.
So density `δ` needs hardness `(1 / 2 - ε) δ`, and the density `δ` obtained from hardness `δ / 2`
in `exists_isHardCoreMeasure_optimal` cannot be improved beyond the advantage `ε`. -/
theorem IsHardCoreMeasure.mul_le_card_ne {f : BooleanFunction n} {s : ℕ} {δ ε : ℝ}
    {M : BitString n → ℝ} (hM : IsHardCoreMeasure f s δ ε M) (hε : ε ≤ 1 / 2)
    {g : BooleanFunction n} (hg : complexity interpretation (single g) ≤ s) :
    (1 / 2 - ε) * δ * 2 ^ n ≤ #{x | g x ≠ f x} := by
  have hagree := hM.sum_agree_le g hg
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => g x = f x) M
  have hne : ∑ x with ¬g x = f x, M x ≤ #{x | g x ≠ f x} := by
    rw [natCast_card_filter, sum_filter]
    exact sum_le_sum fun x _ => by split_ifs <;> simp [(hM.mem_Icc x).2]
  have hδM := mul_le_mul_of_nonneg_left hM.mul_two_pow_le_sum (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)
  linarith

/-! ### Extreme measures and the quantile -/

/-- The weight of rank `k` in the extreme measure of mass `D`: `1` below rank `⌈D⌉ - 1`, the
fractional part at that rank, and `0` above it. -/
private noncomputable def rankWeight (D : ℝ) (k : ℕ) : ℝ := max 0 (min 1 (D - k))

private theorem rankWeight_mem_Icc (D : ℝ) (k : ℕ) : rankWeight D k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem sum_range_rankWeight {D : ℝ} (hD : 0 ≤ D) (N : ℕ) :
    ∑ k ∈ range N, rankWeight D k = min D N := by
  induction N with
  | zero => simp [min_eq_right hD]
  | succ N ih =>
    rw [sum_range_succ, ih, rankWeight]
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- An extreme measure of mass `0 ≤ D ≤ N` along an ordering of `N` points has mass `D`. -/
private theorem sum_rankWeight_equiv {X : Type*} [Fintype X] {N : ℕ} (σ : X ≃ Fin N) {D : ℝ}
    (hD : 0 ≤ D) (hDN : D ≤ N) : ∑ x, rankWeight D (σ x) = D := by
  rw [Equiv.sum_comp σ (fun k : Fin N => rankWeight D k),
    Fin.sum_univ_eq_sum_range (fun k => rankWeight D k), sum_range_rankWeight hD,
    min_eq_left hDN]

/-- **The quantile measure.** For scores `c` on `N` points and a mass `0 < D ≤ N`, sorting the
points by score gives an ordering `σ` whose extreme measure lies on the lowest scores: at the
threshold `τ = c x₀` of rank `⌈D⌉ - 1`,
`∑ x, max 0 (τ - c x) ≤ ∑ x, rankWeight D (σ x) (τ - c x)`. -/
private theorem exists_quantile {X : Type*} [Fintype X] {N : ℕ} (e : X ≃ Fin N) (c : X → ℝ)
    {D : ℝ} (hD : 0 < D) (hDN : D ≤ N) :
    ∃ σ : X ≃ Fin N, ∃ x₀, ∑ x, max 0 (c x₀ - c x) ≤ ∑ x, rankWeight D (σ x) * (c x₀ - c x) := by
  let π := Tuple.sort (c ∘ e.symm)
  have hmono : Monotone ((c ∘ e.symm) ∘ π) := Tuple.monotone_sort _
  have hceil : 1 ≤ ⌈D⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hD).ne'
  have hK1 : ((⌈D⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈D⌉₊ := by
    exact_mod_cast (show ⌈D⌉₊ - 1 + 1 = ⌈D⌉₊ by omega)
  have hKN : ⌈D⌉₊ - 1 < N := by have := Nat.ceil_le.mpr hDN; omega
  have hKD : ((⌈D⌉₊ - 1 : ℕ) : ℝ) < D := by linarith [Nat.ceil_lt_add_one hD.le]
  have hDK : D ≤ ((⌈D⌉₊ - 1 : ℕ) : ℝ) + 1 := by linarith [Nat.le_ceil D]
  refine ⟨e.trans π.symm, e.symm (π ⟨⌈D⌉₊ - 1, hKN⟩), sum_le_sum fun x _ => ?_⟩
  have hx : c x = ((c ∘ e.symm) ∘ π) (π.symm (e x)) := by simp
  have hτ : c (e.symm (π ⟨⌈D⌉₊ - 1, hKN⟩)) = ((c ∘ e.symm) ∘ π) ⟨⌈D⌉₊ - 1, hKN⟩ := rfl
  rw [Equiv.trans_apply, hx, hτ]
  generalize π.symm (e x) = j
  generalize (c ∘ e.symm) ∘ π = F at hmono
  rcases lt_trichotomy (j : ℕ) (⌈D⌉₊ - 1) with hj | hj | hj
  · have hw : rankWeight D j = 1 := by
      have : (j : ℝ) + 1 ≤ ((⌈D⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hj
      rw [rankWeight, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hle : F j ≤ F ⟨⌈D⌉₊ - 1, hKN⟩ := hmono (Fin.le_def.mpr hj.le)
    rw [hw, one_mul, max_eq_right (sub_nonneg.mpr hle)]
  · rw [show j = ⟨⌈D⌉₊ - 1, hKN⟩ from Fin.ext hj, sub_self, max_self, mul_zero]
  · have hw : rankWeight D j = 0 := by
      have : ((⌈D⌉₊ - 1 : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hj
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hle : F ⟨⌈D⌉₊ - 1, hKN⟩ ≤ F j := hmono (Fin.le_def.mpr hj.le)
    rw [hw, zero_mul, max_eq_left (sub_nonpos.mpr hle)]

/-! ### The min-max step -/

/-- Whether `g` agrees with `f` on `x`, as `1` or `0`. -/
private noncomputable def agreeInd (f g : BooleanFunction n) (x : BitString n) : ℝ :=
  if g x = f x then 1 else 0

private theorem agreeInd_le_one (f g : BooleanFunction n) (x : BitString n) :
    agreeInd f g x ≤ 1 := by
  unfold agreeInd; split_ifs <;> norm_num

/-- **The min-max step.** Let `0 < D ≤ 2 ^ n`, and suppose that on every measure of mass `D` some
predictor `ev j` agrees with `f` on more than a `1 / 2 + ε` fraction of the mass. Then a single
distribution `q` over the predictors gains more than `2 ε D` in correlation
`∑ x, w x (2 p x - 1)` on every extreme measure `w = rankWeight D ∘ σ`, where `p x` is the
probability that a predictor drawn from `q` agrees with `f` on `x`. -/
private theorem exists_weights_of_forall_exists {S : Type*} [Fintype S]
    (ev : S → BooleanFunction n) (f : BooleanFunction n) {D ε : ℝ} (hD : 0 < D)
    (hDN : D ≤ 2 ^ n)
    (h : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) → ∑ x, M x = D →
      ∃ j, (1 / 2 + ε) * ∑ x, M x < ∑ x with ev j x = f x, M x) :
    ∃ q : S → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ ∀ σ : BitString n ≃ Fin (2 ^ n),
      2 * ε * D < ∑ x, rankWeight D (σ x) * (2 * ∑ j, q j * agreeInd f (ev j) x - 1) := by
  classical
  have hmass (σ : BitString n ≃ Fin (2 ^ n)) : ∑ x, rankWeight D (σ x) = D :=
    sum_rankWeight_equiv σ hD.le (by push_cast; exact hDN)
  have : Nonempty S := by
    obtain ⟨j, -⟩ := h _ (fun x => rankWeight_mem_Icc D _) (hmass (BitString.equivFin n))
    exact ⟨j⟩
  have : Nonempty (BitString n ≃ Fin (2 ^ n)) := ⟨BitString.equivFin n⟩
  let A : (BitString n ≃ Fin (2 ^ n)) → S → ℝ := fun σ j =>
    ∑ x, rankWeight D (σ x) * (2 * agreeInd f (ev j) x - 1)
  obtain ⟨v, ⟨p, hp⟩, q, hq⟩ := Cslib.Probability.exists_isMinimaxValue A
  -- The mixed row strategy is a measure of mass `D`, which is not hard-core.
  have hv : 2 * ε * D < v := by
    by_contra! hv
    let M : BitString n → ℝ := fun x => ∑ σ, p.weights σ * rankWeight D (σ x)
    have hM (x : BitString n) : M x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sum_nonneg fun σ _ => mul_nonneg (p.weights_nonneg σ) (rankWeight_mem_Icc D _).1,
        (sum_le_sum fun σ _ => mul_le_of_le_one_right (p.weights_nonneg σ)
          (rankWeight_mem_Icc D _).2).trans_eq p.total_of_fintype⟩
    have hMD : ∑ x, M x = D := by
      simp only [M]
      rw [sum_comm]
      simp only [← mul_sum, hmass, ← sum_mul, p.total_of_fintype, one_mul]
    obtain ⟨j, hj⟩ := h M hM hMD
    have hcorr : ∑ σ, p.weights σ * A σ j = 2 * ∑ x with ev j x = f x, M x - D := by
      have h1 : ∑ σ, p.weights σ * A σ j = ∑ x, M x * (2 * agreeInd f (ev j) x - 1) := by
        simp only [A, M, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun σ _ => by ring
      rw [h1, sum_filter, ← hMD, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by unfold agreeInd; split_ifs <;> ring
    rw [hMD] at hj
    linarith [hp j]
  refine ⟨q.weights, q.weights_nonneg, q.total_of_fintype, fun σ => ?_⟩
  calc 2 * ε * D < v := hv
    _ ≤ ∑ j, q.weights j * A σ j := hq σ
    _ = ∑ x, rankWeight D (σ x) * ∑ j, q.weights j * (2 * agreeInd f (ev j) x - 1) := by
        simp only [A, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        congr 1
        simp only [mul_sub, mul_one, sum_sub_distrib, q.total_of_fintype]
        rw [mul_sum]
        exact congrArg (· - 1) (sum_congr rfl fun j _ => by ring)

/-! ### The clamped linear response -/

/-- The clamped linear response of slope `1 / τ` around `1 / 2`. -/
private noncomputable def response (τ v : ℝ) : ℝ := max 0 (min 1 (1 / 2 + (v - 1 / 2) / τ))

private theorem response_mem_Icc (τ v : ℝ) : response τ v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem response_monotone {τ : ℝ} (hτ : 0 < τ) : Monotone (response τ) :=
  fun u v huv => by unfold response; gcongr

private theorem response_one_sub (τ v : ℝ) : response τ (1 - v) = 1 - response τ v := by
  unfold response
  rw [show 1 / 2 + (1 - v - 1 / 2) / τ = 1 - (1 / 2 + (v - 1 / 2) / τ) by ring]
  generalize 1 / 2 + (v - 1 / 2) / τ = z
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem response_eq_one {τ v : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hv : 1 ≤ v) :
    response τ v = 1 := by
  have h : v - 1 / 2 ≤ (v - 1 / 2) / τ := le_div_self (by linarith) hτ hτ1
  rw [response, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Clamping to `[0, 1]` is `1`-Lipschitz. -/
private theorem clamp_le_clamp_add_abs (a b : ℝ) :
    max 0 (min 1 a) ≤ max 0 (min 1 b) + |a - b| := by
  refine max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
  rcases le_total 1 b with hb | hb
  · calc min 1 a ≤ 1 := min_le_left _ _
      _ = max 0 (min 1 b) := by rw [min_eq_left hb, max_eq_right zero_le_one]
      _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
  · calc min 1 a ≤ a := min_le_right _ _
      _ ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
      _ ≤ max 0 (min 1 b) + |a - b| := by
        rw [min_eq_right hb]; exact add_le_add_left (le_max_right _ _) _

/-- The response is `1 / τ`-Lipschitz. -/
private theorem response_le_add {τ : ℝ} (hτ : 0 < τ) (u v : ℝ) :
    response τ u ≤ response τ v + |u - v| / τ := by
  have h := clamp_le_clamp_add_abs (1 / 2 + (u - 1 / 2) / τ) (1 / 2 + (v - 1 / 2) / τ)
  rwa [show 1 / 2 + (u - 1 / 2) / τ - (1 / 2 + (v - 1 / 2) / τ) = (u - v) / τ by ring,
    abs_div, abs_of_pos hτ] at h

/-- At agreement probability `p`, the response errs with probability at most
`max 0 (τ - (2 p - 1)) / (2 τ)`. -/
private theorem two_mul_one_sub_response_le {τ : ℝ} (hτ : 0 < τ) (p : ℝ) :
    2 * τ * (1 - response τ p) ≤ max 0 (τ - (2 * p - 1)) := by
  unfold response
  rcases le_total 1 (1 / 2 + (p - 1 / 2) / τ) with h | h
  · rw [min_eq_left h, max_eq_right zero_le_one, sub_self, mul_zero]
    exact le_max_left _ _
  · rw [min_eq_right h]
    have hz : 2 * τ * (1 / 2 + (p - 1 / 2) / τ) = τ + (2 * p - 1) := by
      field_simp
    calc 2 * τ * (1 - max 0 (1 / 2 + (p - 1 / 2) / τ))
        ≤ 2 * τ * (1 - (1 / 2 + (p - 1 / 2) / τ)) := by
          gcongr
          exact le_max_right _ _
      _ = τ - (2 * p - 1) := by rw [mul_sub, hz]; ring
      _ ≤ _ := le_max_right _ _

private theorem two_mul_abs_le_sq_div_add {η : ℝ} (hη : 0 < η) (y : ℝ) :
    2 * |y| ≤ y ^ 2 / η + η := by
  rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  nlinarith [sq_nonneg (|y| - η), sq_abs y]

/-! ### Telescoping thresholds -/

/-- Some point does at most as well as a weighted average. -/
private theorem exists_le_sum_mul {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w F : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) : ∃ i ∈ s, F i ≤ ∑ i ∈ s, w i * F i := by
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image F hs
  refine ⟨i, hi, ?_⟩
  calc F i = ∑ j ∈ s, w j * F i := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ j ∈ s, w j * F j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hw j hj)

/-- The threshold weights: with threshold `t` drawn with probability `thresholdWeight τ k t`,
"at least `t` of `k` votes are true" holds with probability `response τ (m / k)` when `m` votes are
true (`sum_range_thresholdWeight`). -/
private noncomputable def thresholdWeight (τ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => response τ 0
  | t + 1 => response τ (((t + 1 : ℕ) : ℝ) / k) - response τ ((t : ℝ) / k)

private theorem sum_range_thresholdWeight (τ : ℝ) (k m : ℕ) :
    ∑ t ∈ range (m + 1), thresholdWeight τ k t = response τ ((m : ℝ) / k) := by
  induction m with
  | zero => simp [thresholdWeight]
  | succ m ih => rw [sum_range_succ, ih, thresholdWeight]; ring

private theorem thresholdWeight_nonneg {τ : ℝ} (hτ : 0 < τ) (k t : ℕ) :
    0 ≤ thresholdWeight τ k t := by
  cases t with
  | zero => exact (response_mem_Icc τ 0).1
  | succ t =>
    refine sub_nonneg.mpr (response_monotone hτ ?_)
    gcongr
    exact_mod_cast Nat.le_succ t

/-- **Telescoping thresholds.** For `k > 0` predictors `h 0, …, h (k - 1)` and `0 < τ ≤ 1`, some
threshold `t` makes "at least `t` of the `h i x` are true" err on at most
`∑ x, (1 - response τ (a x / k))` inputs, where `a x` is the number of the `h i` that agree with
`f` on `x`: the threshold weights average the errors to exactly this sum. -/
private theorem exists_threshold_le (f : BooleanFunction n) {k : ℕ} (hk : 0 < k) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h : Fin k → BooleanFunction n) :
    ∃ t, (#{x | threshold k t (fun i => h i x) ≠ f x} : ℝ) ≤
      ∑ x, (1 - response τ ((#{i | h i x = f x} : ℕ) / k)) := by
  classical
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have htot : ∑ t ∈ range (k + 2), thresholdWeight τ k t = 1 := by
    rw [sum_range_thresholdWeight]
    exact response_eq_one hτ hτ1 (by rw [le_div_iff₀ hk']; push_cast; linarith)
  have hle (m : ℕ) (hm : m ≤ k) :
      ∑ t ∈ range (k + 2), thresholdWeight τ k t * (if t ≤ m then 1 else 0) =
        response τ ((m : ℝ) / k) := by
    rw [← sum_range_thresholdWeight τ k m]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range]
    omega
  have hx (x : BitString n) :
      ∑ t ∈ range (k + 2), thresholdWeight τ k t *
          (if threshold k t (fun i => h i x) ≠ f x then 1 else 0) =
        1 - response τ ((#{i | h i x = f x} : ℕ) / k) := by
    have hm : BitString.weight (fun i => h i x) ≤ k := by
      unfold BitString.weight
      simpa using card_filter_le (univ : Finset (Fin k)) fun i => h i x = true
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      fun i => h i x = true
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
    have hind (t : ℕ) : (if threshold k t (fun i => h i x) ≠ f x then (1 : ℝ) else 0) =
        if f x then 1 - (if t ≤ BitString.weight (fun i => h i x) then 1 else 0)
        else (if t ≤ BitString.weight (fun i => h i x) then 1 else 0) := by
      rw [threshold_apply]
      by_cases ht : t ≤ BitString.weight (fun i => h i x) <;> cases f x <;> simp [ht]
    simp only [hind]
    cases hfx : f x
    · have hcount : #{i | h i x = false} = k - BitString.weight (fun i => h i x) := by
        rw [BitString.weight] at hm ⊢; omega
      simp only [Bool.false_eq_true, ite_false, hcount, hle _ hm]
      rw [← response_one_sub]
      congr 1
      rw [Nat.cast_sub hm]
      field_simp
      ring
    · simp only [ite_true, mul_sub, mul_one, sum_sub_distrib, htot, hle _ hm]
      rfl
  obtain ⟨t, -, ht⟩ := exists_le_sum_mul (s := range (k + 2)) ⟨0, by simp⟩
    (fun t _ => thresholdWeight_nonneg hτ k t) htot
    (F := fun t => (#{x | threshold k t (fun i => h i x) ≠ f x} : ℝ))
  have hF (t : ℕ) : (#{x | threshold k t (fun i => h i x) ≠ f x} : ℝ) =
      ∑ x, if threshold k t (fun i => h i x) ≠ f x then 1 else 0 := natCast_card_filter _ _
  refine ⟨t, ht.trans_eq ?_⟩
  simp only [hF, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => hx x

/-! ### Sampling predictors -/

open Cslib.Probability.PMF in
/-- **The expected error at one input.** Let `A` be an event of probability `r` under `μ`, and let
`0 < τ`, `0 < η` and `1 ≤ 4 k η²`. Over `k` i.i.d. samples from `μ`, the response to the empirical
frequency of `A` falls short of `1` by at most `(max 0 (τ - (2 r - 1)) + 2 η) / (2 τ)` in
expectation: the response is `1 / τ`-Lipschitz, the frequency has variance `r (1 - r) / k`, at most
`1 / (4 k)`, and `2 |y| ≤ y² / η + η`. -/
private theorem two_mul_sum_pi_one_sub_response_le {S : Type*} [Fintype S] (μ : PMF S)
    (A : Set S) [DecidablePred (· ∈ A)] {k : ℕ} (hk : 0 < k) {τ η : ℝ} (hτ : 0 < τ)
    (hη : 0 < η) (hkη : 1 ≤ 4 * k * η ^ 2) :
    2 * τ * ∑ g : Fin k → S, ((pi fun _ => μ) g).toReal *
        (1 - response τ (empiricalFrequency A g)) ≤
      max 0 (τ - (2 * (μ.toOuterMeasure A).toReal - 1)) + 2 * η := by
  set r := (μ.toOuterMeasure A).toReal with hr
  set Q := pi fun _ : Fin k => μ with hQ
  set F := fun g : Fin k → S => empiricalFrequency A g with hF
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmoment : ∑ g, (Q g).toReal * (F g - r) ^ 2 ≤ 1 / (4 * k) := by
    have hexp : ∑ g, (Q g).toReal * (F g - r) ^ 2 = ∑ g, (Q g).toReal * F g ^ 2 -
        2 * r * ∑ g, (Q g).toReal * F g + r ^ 2 * ∑ g, (Q g).toReal := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => by ring
    rw [hexp, sum_pi_mul_empiricalFrequency_sq μ A hk, sum_pi_mul_empiricalFrequency μ A hk,
      sum_toReal]
    calc r ^ 2 + r * (1 - r) / k - 2 * r * r + r ^ 2 * 1 = r * (1 - r) / k := by ring
      _ ≤ 1 / 4 / k := by gcongr; nlinarith [sq_nonneg (r - 1 / 2)]
      _ = 1 / (4 * k) := by rw [div_div]
  have hpt (g : Fin k → S) :
      2 * τ * (1 - response τ (F g)) ≤ max 0 (τ - (2 * r - 1)) + (F g - r) ^ 2 / η + η := by
    have h1 := response_le_add hτ r (F g)
    have h2 := two_mul_one_sub_response_le hτ r
    have h3 := two_mul_abs_le_sq_div_add hη (F g - r)
    rw [abs_sub_comm] at h3
    have h4 : 2 * τ * (response τ r - response τ (F g)) ≤ 2 * |r - F g| := by
      have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h1)
        (by positivity : (0 : ℝ) ≤ 2 * τ)
      rwa [show 2 * τ * (|r - F g| / τ) = 2 * |r - F g| by field_simp] at this
    nlinarith
  have hηk : 1 / (4 * k) / η ≤ η := by
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc 2 * τ * ∑ g, (Q g).toReal * (1 - response τ (F g))
      = ∑ g, (Q g).toReal * (2 * τ * (1 - response τ (F g))) := by
        rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    _ ≤ ∑ g, (Q g).toReal * (max 0 (τ - (2 * r - 1)) + (F g - r) ^ 2 / η + η) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) ENNReal.toReal_nonneg
    _ = (max 0 (τ - (2 * r - 1)) + η) * ∑ g, (Q g).toReal +
          (∑ g, (Q g).toReal * (F g - r) ^ 2) / η := by
        rw [sum_div, mul_sum (f := fun g => (Q g).toReal), ← sum_add_distrib]
        exact sum_congr rfl fun g _ => by ring
    _ ≤ (max 0 (τ - (2 * r - 1)) + η) * 1 + 1 / (4 * k) / η := by
        rw [sum_toReal]
        gcongr
    _ ≤ max 0 (τ - (2 * r - 1)) + 2 * η := by linarith

/-- **Thresholds of sampled predictors.** Let `q` be a distribution over predictors `ev j`, and let
`p x` be the probability that a predictor drawn from `q` agrees with `f` on `x`. For `0 < τ ≤ 1`,
`0 < η` and `1 ≤ 4 k η²`, some `k` predictors `ev (g 0), …, ev (g (k - 1))` and a threshold `t`
give the function "at least `t` of them are true", which errs on at most
`(∑ x, max 0 (τ - (2 p x - 1)) + 2 η 2 ^ n) / (2 τ)` inputs: a tuple drawn from `q` i.i.d. does
this well on average (`two_mul_sum_pi_one_sub_response_le`), and `exists_threshold_le` picks the
threshold. -/
private theorem exists_tuple_threshold_le {S : Type*} [Fintype S] (ev : S → BooleanFunction n)
    (f : BooleanFunction n) {q : S → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) {k : ℕ}
    {τ η : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hk : 1 ≤ 4 * k * η ^ 2) :
    ∃ g : Fin k → S, ∃ t : ℕ,
      2 * τ * (#{x | threshold k t (fun i => ev (g i) x) ≠ f x} : ℝ) ≤
        ∑ x, max 0 (τ - (2 * ∑ j, q j * agreeInd f (ev j) x - 1)) + 2 * η * 2 ^ n := by
  classical
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; norm_num at hk
  obtain ⟨j₀⟩ : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    simp at hq1
  -- The distribution `q` as a `PMF`, and `k` independent draws from it.
  let μ : PMF S := PMF.ofFintype (fun j => ENNReal.ofReal (q j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hq0 j, hq1, ENNReal.ofReal_one])
  have hμ (j : S) : (μ j).toReal = q j := ENNReal.toReal_ofReal (hq0 j)
  let P : PMF (Fin k → S) := Cslib.Probability.PMF.pi fun _ => μ
  have hx (x : BitString n) :
      2 * τ * ∑ g, (P g).toReal * (1 - response τ ((#{i | ev (g i) x = f x} : ℕ) / k)) ≤
        max 0 (τ - (2 * ∑ j, q j * agreeInd f (ev j) x - 1)) + 2 * η := by
    have h := two_mul_sum_pi_one_sub_response_le μ {j | ev j x = f x} hk0 hτ hη hk
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite] at h
    simpa only [hμ, Set.mem_ofPred_eq, agreeInd, Cslib.Probability.PMF.empiricalFrequency_eq,
      Finset.sum_boole] using h
  -- Some tuple does at most as well as the average, and some threshold as well as the mixture.
  obtain ⟨g, -, hg⟩ := exists_le_sum_mul (s := univ) ⟨fun _ => j₀, mem_univ _⟩
    (fun g _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal P)
    (F := fun g => ∑ x, (1 - response τ ((#{i | ev (g i) x = f x} : ℕ) / k)))
  obtain ⟨t, ht⟩ := exists_threshold_le f hk0 hτ hτ1 fun i => ev (g i)
  refine ⟨g, t, ?_⟩
  calc 2 * τ * (#{x | threshold k t (fun i => ev (g i) x) ≠ f x} : ℝ)
      ≤ 2 * τ * ∑ x, (1 - response τ ((#{i | ev (g i) x = f x} : ℕ) / k)) := by gcongr
    _ ≤ 2 * τ * ∑ g, (P g).toReal *
          ∑ x, (1 - response τ ((#{i | ev (g i) x = f x} : ℕ) / k)) := by gcongr
    _ = ∑ x, 2 * τ * ∑ g, (P g).toReal *
          (1 - response τ ((#{i | ev (g i) x = f x} : ℕ) / k)) := by
        simp only [mul_sum]
        rw [sum_comm]
    _ ≤ ∑ x, (max 0 (τ - (2 * ∑ j, q j * agreeInd f (ev j) x - 1)) + 2 * η) :=
        sum_le_sum fun x _ => hx x
    _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, BitString.card, nsmul_eq_mul]
        push_cast
        ring

/-! ### Holenstein's hard-core lemma -/

/-- **Full-cube, direct-input optimal-density hard-core measure variant** (inspired by
[Holenstein2005], Section 2.1, Lemma 2.1). This theorem operates over the full Boolean cube
`BitString n` with direct input observation and our explicit size loss, rather than Holenstein's
general subset `R_n` and observation map `g` with the paper's parameter translation. Let
`0 < δ ≤ 1`, `0 < ε`, and let `k` be a number of samples with `1 ≤ 4 ε² δ² k`. If every Boolean
function of De Morgan circuit complexity at most `k s + (2 + k (2 (k + 2)))` agrees with `f` on at
most a `1 - δ / 2` fraction of the inputs, then `f` has a hard-core measure of density `δ` against
circuits of size `s` with advantage `ε`: a measure `M` with weights in `[0, 1]` and mass at least
`δ 2 ^ n` on whose mass every function of complexity at most `s` agrees with `f` on at most a
`1 / 2 + ε` fraction. -/
theorem exists_isHardCoreMeasure_optimal {f : BooleanFunction n} {s k : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hk : 1 ≤ 4 * ε ^ 2 * δ ^ 2 * k)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ k * s + (2 + k * (2 * (k + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2) :
    ∃ M, IsHardCoreMeasure f s δ ε M := by
  classical
  by_contra hno
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  set D := δ * 2 ^ n with hD_def
  have hD : 0 < D := mul_pos hδ hN
  have hDN : D ≤ 2 ^ n := by nlinarith
  let S := {g : BooleanFunction n // complexity interpretation (single g) ≤ s}
  -- A distribution over small functions beats every extreme measure of mass `D`.
  obtain ⟨q, hq0, hq1, hq⟩ := exists_weights_of_forall_exists (S := S) Subtype.val f hD hDN
    (ε := ε) fun M hM hMD => by
      by_contra! hall
      exact hno ⟨M, hM, hMD.ge, fun g hg => hall ⟨g, hg⟩⟩
  set p : BitString n → ℝ := fun x => ∑ j, q j * agreeInd f j.val x with hp
  -- The quantile of its correlations.
  obtain ⟨σ, x₀, hquant⟩ := exists_quantile (BitString.equivFin n) (fun x => 2 * p x - 1) hD
    (by push_cast; exact hDN)
  set τ := 2 * p x₀ - 1 with hτ_def
  have hlow : ∑ x, max 0 (τ - (2 * p x - 1)) < (τ - 2 * ε) * D := by
    have hmass := sum_rankWeight_equiv σ hD.le (by push_cast; exact hDN)
    calc ∑ x, max 0 (τ - (2 * p x - 1)) ≤ ∑ x, rankWeight D (σ x) * (τ - (2 * p x - 1)) :=
          hquant
      _ = τ * D - ∑ x, rankWeight D (σ x) * (2 * p x - 1) := by
          rw [show τ * D = ∑ x, rankWeight D (σ x) * τ by rw [← sum_mul, hmass, mul_comm],
            ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by ring
      _ < (τ - 2 * ε) * D := by linarith [hq σ]
  have hτ1 : τ ≤ 1 := by
    have : p x₀ ≤ 1 := (sum_le_sum fun j _ =>
      mul_le_of_le_one_right (hq0 j) (agreeInd_le_one f j.val x₀)).trans_eq hq1
    linarith
  have hτ : 0 < τ := by
    have h0 : 0 ≤ ∑ x, max 0 (τ - (2 * p x - 1)) := sum_nonneg fun x _ => le_max_left _ _
    by_contra! h
    nlinarith
  -- A threshold of sampled small functions errs on fewer than `D / 2` inputs.
  obtain ⟨g, t, hgt⟩ := exists_tuple_threshold_le (S := S) Subtype.val f hq0 hq1 hτ hτ1
    (mul_pos hε hδ) (hk.trans_eq (by ring))
  have hcomp : complexity interpretation (single fun x => threshold k t fun i => (g i).val x) ≤
      k * s + (2 + k * (2 * (k + 2))) :=
    complexity_threshold_pi_le_of_le (fun i => (g i).val) fun i => (g i).property
  have hfew : (#{x | ¬threshold k t (fun i => (g i).val x) = f x} : ℝ) < D / 2 := by
    have h1 : 2 * τ * (#{x | ¬threshold k t (fun i => (g i).val x) = f x} : ℝ) <
        2 * τ * (D / 2) := by
      calc 2 * τ * (#{x | ¬threshold k t (fun i => (g i).val x) = f x} : ℝ)
          ≤ ∑ x, max 0 (τ - (2 * p x - 1)) + 2 * (ε * δ) * 2 ^ n := hgt
        _ < (τ - 2 * ε) * D + 2 * (ε * δ) * 2 ^ n := by linarith
        _ = 2 * τ * (D / 2) := by rw [hD_def]; ring
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hsplit := card_filter_add_card_filter_not (s := univ)
    fun x => threshold k t (fun i => (g i).val x) = f x
  simp only [card_univ, BitString.card] at hsplit
  have hsplit' : (#{x | threshold k t (fun i => (g i).val x) = f x} : ℝ) +
      #{x | ¬threshold k t (fun i => (g i).val x) = f x} = 2 ^ n := by exact_mod_cast hsplit
  have hbound := hf _ hcomp
  rw [div_le_iff₀ hN] at hbound
  have : (1 - δ / 2) * 2 ^ n = 2 ^ n - D / 2 := by rw [hD_def]; ring
  linarith

/-- **Full-cube, direct-input optimal-density hard-core measure variant** from hardness for a given
size `S` (inspired by [Holenstein2005], Section 2.1, Lemma 2.1; not the general-domain `R_n`/`g`
formulation or the paper's parameter translation). Let `0 < δ ≤ 1`, `0 < ε`, let `k` be a number of
samples with `1 ≤ 4 ε² δ² k`, and let `2 + k (2 (k + 2)) ≤ S`. If every Boolean function of De
Morgan circuit complexity at most `S` agrees with `f` on at most a `1 - δ / 2` fraction of the
inputs, then `f` has a hard-core measure of density `δ` against circuits of size
`(S - (2 + k (2 (k + 2)))) / k` with advantage `ε`. -/
theorem exists_isHardCoreMeasure_optimal_of_le {f : BooleanFunction n} {S k : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hk : 1 ≤ 4 * ε ^ 2 * δ ^ 2 * k)
    (hS : 2 + k * (2 * (k + 2)) ≤ S)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
      (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2) :
    ∃ M, IsHardCoreMeasure f ((S - (2 + k * (2 * (k + 2)))) / k) δ ε M :=
  exists_isHardCoreMeasure_optimal hδ hδ1 hε hk fun g hg => hf g <| by
    have h₁ := Nat.div_mul_le_self (S - (2 + k * (2 * (k + 2)))) k
    have h₂ := mul_comm k ((S - (2 + k * (2 * (k + 2)))) / k)
    omega

/-- **Conditional full-cube optimal-density hard-core set corollary** (combining
`exists_isHardCoreMeasure_optimal` with the randomized rounding of
`IsHardCoreMeasure.exists_isHardCoreSet`, related to [Holenstein2005], Section 2.1.1, Lemma 2.2;
not the general-domain Lemma 2.1 or Lemma 2.2's probabilistic concentration statement). Let
`0 < δ < 1`, `0 < ε`, `0 < γ ≤ 1`, and let `k` be a number of samples with `1 ≤ 4 ε² δ² k`. If
every Boolean function of De Morgan circuit complexity at most `k s + (2 + k (2 (k + 2)))` agrees
with `f` on at most a `1 - δ / 2` fraction of the inputs, and the counting hypothesis
`(C + 1) exp (-2 (γ δ (1 - δ))² 2 ^ n) < 1` holds where `C` is the number of functions of
complexity at most `s`, then some set `H` of at least `δ 2 ^ n` inputs is hard-core: every function
of complexity at most `s` agrees with `f` on at most a `1 / 2 + ε + 2 γ` fraction of `H`. -/
theorem exists_isHardCoreSet_optimal {f : BooleanFunction n} {s k : ℕ} {δ ε γ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hk : 1 ≤ 4 * ε ^ 2 * δ ^ 2 * k)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ k * s + (2 + k * (2 * (k + 2))) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2)
    (hcount : ((computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (γ * δ * (1 - δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s δ (ε + 2 * γ) H := by
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasure_optimal hδ hδ1.le hε hk hf
  exact hM.exists_isHardCoreSet hδ hδ1 hε.le hγ hγ1 hcount

/-- **Conditional full-cube optimal-density hard-core set corollary** from hardness for a given
size `S` (not Holenstein's general-domain Lemma 2.1 or Lemma 2.2's concentration statement). Let
`0 < δ < 1`, `0 < ε`, `0 < γ ≤ 1`, let `k` be a number of samples with `1 ≤ 4 ε² δ² k`, and let
`2 + k (2 (k + 2)) ≤ S`. If every Boolean function of De Morgan circuit complexity at most `S`
agrees with `f` on at most a `1 - δ / 2` fraction of the inputs, and the counting condition
`(C + 1) exp (-2 (γ δ (1 - δ))² 2 ^ n) < 1` holds for the number `C` of functions of complexity at
most `s = (S - (2 + k (2 (k + 2)))) / k`, then some set of at least `δ 2 ^ n` inputs is hard-core
against circuits of size `s` with advantage `ε + 2 γ`. -/
theorem exists_isHardCoreSet_optimal_of_le {f : BooleanFunction n} {S k : ℕ} {δ ε γ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hk : 1 ≤ 4 * ε ^ 2 * δ ^ 2 * k) (hS : 2 + k * (2 * (k + 2)) ≤ S)
    (hf : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ S →
      (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ / 2)
    (hcount : ((computableFunctions n ((S - (2 + k * (2 * (k + 2)))) / k)).ncard + 1) *
      Real.exp (-2 * (γ * δ * (1 - δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f ((S - (2 + k * (2 * (k + 2)))) / k) δ (ε + 2 * γ) H := by
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasure_optimal_of_le hδ hδ1.le hε hk hS hf
  exact hM.exists_isHardCoreSet hδ hδ1 hε.le hγ hγ1 hcount

end Cslib.Circuits.Boolean
