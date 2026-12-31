/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.ALPProjection
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Probability.PMF.RandomWalkLastNonneg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Utility bounds for the Approximate Laplace Projection (ALP) mechanism

This module proves the expected per-entry error, exponential tail bounds, high-probability quantile
bounds, and non-vacuous concrete parameter witnesses for the Approximate Laplace Projection (ALP)
mechanism defined in `CslibFrontier.Privacy.DifferentialPrivacy.ALPProjection`
[AumullerLebedaPagh2021, §4, Appendix A].

## Main results

* `Cslib.Privacy.alp1IntegerEstimate_expected_err_le`: expected integer estimation error
  `(4 α + 4) / α^2 + (4 γ + 4) / γ^2` [AumullerLebedaPagh2021, Lemma 4.7] (using the negatively
  drifted random-walk bounds in `CslibFrontier.Probability.PMF.RandomWalkLastNonneg`).
* `Cslib.Privacy.alp1Estimator_expected_err_le_add_integer`,
  `Cslib.Privacy.alp1Estimator_expected_err_le`, `Cslib.Privacy.alpEstimator_expected_err_le`:
  expected per-entry error `max 0 (x i - β) + (1/2 + (4 α + 4) / α^2 + (4 γ + 4) / γ^2) * α`
  (resp. `* (α / ε)`) [AumullerLebedaPagh2021, Lemmas 4.4, 4.8, and 4.14].
* `Cslib.Privacy.alp1IntegerEstimate_tail_lt`, `Cslib.Privacy.alp1IntegerEstimate_high_prob`,
  `Cslib.Privacy.alp1Estimator_tail_lt`, `Cslib.Privacy.alp1Estimator_high_prob`,
  `Cslib.Privacy.alpEstimator_tail_lt`, `Cslib.Privacy.alpEstimator_high_prob`: exponential per-
  entry error tail bounds and high-probability quantiles
  [AumullerLebedaPagh2021, Lemmas 4.9, 4.10, 4.11, and 4.15].

## Scope and model disclosures

Utility bounds are proved for arbitrary finite index types `ι`, explicit column count `m : ℕ`
satisfying `β ≤ m * α` (resp. `β * ε ≤ m * α`), and independent two-universal hash families
(`Cslib.Probability.IsTwoUniversal`), with no `[Fintype Seed]` assumption.

## References

* [M. Aumüller, C. J. Lebeda, and R. Pagh, *Differentially Private Sparse Vectors with Low Error,
  Optimal Space, and Fast Access*][AumullerLebedaPagh2021], §4, Appendix A (arXiv:2106.10068v2).
-/

open scoped ENNReal unitInterval BigOperators

public section

namespace Cslib.Privacy


/-! ### Section 4: Utility — expected error, tail bounds, and high-probability guarantees
(Lemmas 4.4, 4.7, 4.8, 4.9, 4.10, 4.11, 4.14, and 4.15) -/

section Utility

/-! #### Pure algebraic identities for ALP parameters -/

/-- Exact formula `4 p (1 - p) / (1 - 2 p)^2 = (4 c + 4) / c^2` for `p = 1 / (c + 2)` (`c > 0`). -/
private theorem alp_walk_expect_formula {c : ℝ} (hc : 0 < c) :
    let p : ℝ := 1 / (c + 2)
    4 * p * (1 - p) / (1 - 2 * p) ^ 2 = (4 * c + 4) / c ^ 2 := by
  intro p
  dsimp only [p]
  have hc2 : c + 2 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc2, hc0]
  ring

/-- Identity `1 / (alpGamma α k s + 2) = (1 + α * k / s) / (α + 2)` whenever `0 < α` and
`2 * k < s`. -/
private theorem alpGamma_inv_add_two {α : ℝ} (hα : 0 < α) {k s : ℕ} (hs : 2 * k < s) :
    1 / (alpGamma α k s + 2) = (1 + α * (k : ℝ) / (s : ℝ)) / (α + 2) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hden : 0 < 1 + α * (k : ℝ) / (s : ℝ) := by positivity
  have hα2 : 0 < α + 2 := by linarith
  rw [alpGamma, sub_add_cancel]
  field_simp [hden.ne', hα2.ne']

/-- For `p = 1 / (c + 2)` with `c > 0`, the constant `2 / (√π * (1 - 2 p))` strictly exceeds `1`. -/
private theorem alp_two_div_sqrt_pi_gt_one {c : ℝ} (hc : 0 < c) :
    let p : ℝ := 1 / (c + 2)
    1 < 2 / (Real.sqrt Real.pi * ((1 - p) - p)) := by
  intro p
  have hqp : (1 - p) - p = c / (c + 2) := by
    dsimp only [p]
    field_simp [(by linarith : c + 2 ≠ 0)]
    ring
  have hqp_pos : 0 < (1 - p) - p := by
    rw [hqp]
    positivity
  have hqp_lt : (1 - p) - p < 1 := by
    rw [hqp, div_lt_one (by linarith)]
    linarith
  have hsqrt_pi_lt : Real.sqrt Real.pi < 2 := by
    calc Real.sqrt Real.pi < Real.sqrt 4 := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hden_pos : 0 < Real.sqrt Real.pi * ((1 - p) - p) :=
    mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hqp_pos
  rw [one_lt_div hden_pos]
  nlinarith [Real.sqrt_pos.mpr Real.pi_pos]

/-- Exact substitution showing `2 * (4 p q)^(τ / 2) / (√π (q - p)) = ψ` at the Lemma 4.10 quantile
`τ = 2 * log (2 / (ψ * √π * (q - p))) / log (1 / (4 p q))`. -/
private theorem alp_quantile_eval {p ψ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hψ : 0 < ψ) :
    let q : ℝ := 1 - p
    let τ : ℝ := 2 * Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) /
      Real.log (1 / (4 * p * q))
    2 * (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p)) = ψ := by
  intro q τ
  have hqp : 0 < q - p := by
    dsimp only [q]
    linarith
  have h4pq0 : 0 < 4 * p * q := by
    dsimp only [q]
    nlinarith
  have h4pq1 : 4 * p * q < 1 := by
    dsimp only [q]
    nlinarith [sq_pos_of_pos hqp]
  have hlog_neg : Real.log (4 * p * q) < 0 := Real.log_neg h4pq0 h4pq1
  have hlog_inv : Real.log (1 / (4 * p * q)) = -Real.log (4 * p * q) := by
    rw [one_div, Real.log_inv]
  have harg : 0 < 2 / (ψ * Real.sqrt Real.pi * (q - p)) := by positivity
  have hexp : τ / 2 = -Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) / Real.log (4 * p * q) := by
    dsimp only [τ]
    rw [hlog_inv]
    field_simp [hlog_neg.ne]
  rw [Real.rpow_def_of_pos h4pq0, hexp, mul_div_cancel₀ _ hlog_neg.ne, Real.exp_neg,
    Real.exp_log harg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hψ.ne', hpi, hqp.ne']

/-! #### Deterministic prefix-sum mountain bound -/

/-- Prefix sum of a length-`m` queried bit string `w : Fin m → Bool`. -/
private def bitsPrefixSum {m : ℕ} (w : Fin m → Bool) (n : Fin (m + 1)) : ℤ :=
  ∑ a : Fin m, if a.val < n.val then (if w a then (1 : ℤ) else -1) else 0

/-- Maximizers of `bitsPrefixSum w` over `Fin (m + 1)`. -/
private def bitsMaximizers {m : ℕ} (w : Fin m → Bool) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun n => ∀ a : Fin (m + 1), bitsPrefixSum w a ≤ bitsPrefixSum w n

/-- Average of the maximizers of `bitsPrefixSum w`. -/
private noncomputable def bitsEstimate {m : ℕ} (w : Fin m → Bool) : ℝ :=
  (∑ n ∈ bitsMaximizers w, (n.val : ℝ)) / ((bitsMaximizers w).card : ℝ)

private theorem alp1IntegerEstimate_eq_bitsEstimate {ι : Type*} {s m : ℕ}
    (z : Fin s × Fin m → Bool) (h : Fin m → ι → Fin s) (i : ι) :
    alp1IntegerEstimate z h i = bitsEstimate (fun b => z (h b i, b)) :=
  rfl

private theorem bitsMaximizers_nonempty {m : ℕ} (w : Fin m → Bool) :
    (bitsMaximizers w).Nonempty := by
  obtain ⟨n, -, hn⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
    (bitsPrefixSum w) Finset.univ_nonempty
  exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, fun a => hn a (Finset.mem_univ a)⟩⟩

/-- Leftward reversed-and-negated walk starting from `y₀`. -/
private def leftWalk {m : ℕ} (w : Fin m → Bool) {y₀ : ℕ} (hy₀ : y₀ ≤ m) : Fin y₀ → Bool :=
  fun t => !(w ⟨y₀ - 1 - t.val, by omega⟩)

/-- Rightward walk starting from `y₀`. -/
private def rightWalk {m : ℕ} (w : Fin m → Bool) {y₀ : ℕ} (hy₀ : y₀ ≤ m) : Fin (m - y₀) → Bool :=
  fun t => w ⟨y₀ + t.val, by omega⟩

private theorem walkSum_slice_eq {m n : ℕ} (w : Fin m → Bool) (v : Fin n → Bool) (d : ℕ)
    (lo hi : ℕ) (f : Fin n → Fin m) (g : (a : Fin m) → lo ≤ a.val → a.val < hi → Fin n)
    (hmaps : ∀ t : Fin n, t.val < d → lo ≤ (f t).val ∧ (f t).val < hi)
    (hinj : ∀ t₁ t₂ : Fin n, t₁.val < d → t₂.val < d → f t₁ = f t₂ → t₁ = t₂)
    (hsurj : ∀ (a : Fin m) (hlo : lo ≤ a.val) (hhi : a.val < hi),
      (g a hlo hhi).val < d ∧ f (g a hlo hhi) = a)
    (hsgn : ℤ)
    (hsign_val : ∀ t : Fin n, t.val < d →
      (if v t then (1 : ℤ) else -1) = hsgn * (if w (f t) then (1 : ℤ) else -1)) :
    Probability.PMF.walkSum v d =
      hsgn * ∑ a ∈ Finset.univ.filter (fun a : Fin m => lo ≤ a.val ∧ a.val < hi),
        if w a then (1 : ℤ) else -1 := by
  rw [Probability.PMF.walkSum, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun t _ => f t)
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps t (Finset.mem_filter.mp ht).2⟩)
    (fun t₁ ht₁ t₂ ht₂ h =>
      hinj t₁ t₂ (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2 h)
    (fun a ha =>
      let ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp ha
      ⟨g a hlo hhi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsurj a hlo hhi).1⟩,
        (hsurj a hlo hhi).2⟩)
    (fun t ht => hsign_val t (Finset.mem_filter.mp ht).2)

private theorem walkSum_leftWalk_eq {m : ℕ} (w : Fin m → Bool) {y₀ d : ℕ}
    (hy₀ : y₀ ≤ m) (hd : d ≤ y₀) :
    Probability.PMF.walkSum (leftWalk w hy₀) d =
      bitsPrefixSum w ⟨y₀ - d, by omega⟩ - bitsPrefixSum w ⟨y₀, by omega⟩ := by
  have hsub :
      bitsPrefixSum w ⟨y₀ - d, by omega⟩ - bitsPrefixSum w ⟨y₀, by omega⟩ =
        (-1 : ℤ) * ∑ a ∈ Finset.univ.filter (fun a : Fin m => y₀ - d ≤ a.val ∧ a.val < y₀),
          if w a then (1 : ℤ) else -1 := by
    rw [bitsPrefixSum, bitsPrefixSum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : a.val < y₀ - d <;> by_cases h2 : a.val < y₀ <;>
      by_cases h3 : y₀ - d ≤ a.val ∧ a.val < y₀ <;> cases w a <;>
      simp [h1, h2, h3] <;> omega
  rw [hsub]
  refine walkSum_slice_eq w (leftWalk w hy₀) d (y₀ - d) y₀
    (fun t => ⟨y₀ - 1 - t.val, by omega⟩) (fun a _ hhi => ⟨y₀ - 1 - a.val, by omega⟩)
    (fun t ht => ⟨Nat.le_sub_of_add_le (by omega),
      (Nat.sub_le (y₀ - 1) t.val).trans_lt (Nat.sub_lt (by omega) Nat.one_pos)⟩)
    (fun t₁ t₂ _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega))
    (fun a hlo hhi => ⟨Nat.sub_lt_left_of_lt_add (by omega) (by omega),
      Fin.ext (Nat.sub_sub_self (by omega))⟩)
    (-1) (fun t _ => by
      simp only [leftWalk]
      by_cases h : w ⟨y₀ - 1 - t.val, by omega⟩ = true <;> simp [h])

private theorem walkSum_rightWalk_eq {m : ℕ} (w : Fin m → Bool) {y₀ d : ℕ}
    (hy₀ : y₀ ≤ m) (hd : d ≤ m - y₀) :
    Probability.PMF.walkSum (rightWalk w hy₀) d =
      bitsPrefixSum w ⟨y₀ + d, by omega⟩ - bitsPrefixSum w ⟨y₀, by omega⟩ := by
  have hsub :
      bitsPrefixSum w ⟨y₀ + d, by omega⟩ - bitsPrefixSum w ⟨y₀, by omega⟩ =
        (1 : ℤ) * ∑ a ∈ Finset.univ.filter (fun a : Fin m => y₀ ≤ a.val ∧ a.val < y₀ + d),
          if w a then (1 : ℤ) else -1 := by
    rw [bitsPrefixSum, bitsPrefixSum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : a.val < y₀ + d <;> by_cases h2 : a.val < y₀ <;>
      by_cases h3 : y₀ ≤ a.val ∧ a.val < y₀ + d <;> cases w a <;>
      simp [h1, h2, h3] <;> omega
  rw [hsub]
  refine walkSum_slice_eq w (rightWalk w hy₀) d y₀ (y₀ + d)
    (fun t => ⟨y₀ + t.val, by omega⟩) (fun a hlo hhi => ⟨a.val - y₀, by omega⟩)
    (fun t ht => ⟨Nat.le_add_right y₀ t.val, Nat.add_lt_add_left ht y₀⟩)
    (fun t₁ t₂ _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun a hlo hhi => ⟨by
      dsimp only
      omega, Fin.ext (Nat.add_sub_of_le hlo)⟩)
    1 (fun t _ => by
      simp only [rightWalk, one_mul]
      rfl)

/-- Deterministic mountain bound: the distance from `y₀ ≤ m` to `bitsEstimate w` is at most the
maximum of the last nonnegative steps of the leftward and rightward walks from `y₀`. -/
private theorem bitsEstimate_sub_abs_le_max_walks {m : ℕ} (w : Fin m → Bool)
    {y₀ : ℕ} (hy₀ : y₀ ≤ m) :
    |(y₀ : ℝ) - bitsEstimate w| ≤
      max (Probability.PMF.walkLastNonneg (leftWalk w hy₀) : ℝ)
        (Probability.PMF.walkLastNonneg (rightWalk w hy₀) : ℝ) := by
  set P := bitsMaximizers w
  set M : ℝ := max (Probability.PMF.walkLastNonneg (leftWalk w hy₀) : ℝ)
    (Probability.PMF.walkLastNonneg (rightWalk w hy₀) : ℝ)
  have hPne : P.Nonempty := bitsMaximizers_nonempty w
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
  have hpt : ∀ n ∈ P, |(y₀ : ℝ) - (n.val : ℝ)| ≤ M := fun n hn => by
    have hmax : bitsPrefixSum w ⟨y₀, by omega⟩ ≤ bitsPrefixSum w n :=
      (Finset.mem_filter.mp hn).2 ⟨y₀, by omega⟩
    by_cases hny : n.val ≤ y₀
    · have hnn : 0 ≤ Probability.PMF.walkSum (leftWalk w hy₀) (y₀ - n.val) := by
        rw [walkSum_leftWalk_eq w hy₀ (Nat.sub_le y₀ n.val)]
        have heq : (⟨y₀ - (y₀ - n.val), by omega⟩ : Fin (m + 1)) = n := Fin.ext <| by
          dsimp only
          omega
        rw [heq]
        omega
      have hle : y₀ - n.val ≤ Probability.PMF.walkLastNonneg (leftWalk w hy₀) :=
        Probability.PMF.le_walkLastNonneg (leftWalk w hy₀) (Nat.sub_le y₀ n.val) hnn
      have hreal : (y₀ : ℝ) - (n.val : ℝ) ≤
          (Probability.PMF.walkLastNonneg (leftWalk w hy₀) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hle
        rw [Nat.cast_sub hny] at this
        exact this
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hny))]
      exact hreal.trans (le_max_left _ _)
    · have hyn : y₀ ≤ n.val := by omega
      have hnn : 0 ≤ Probability.PMF.walkSum (rightWalk w hy₀) (n.val - y₀) := by
        rw [walkSum_rightWalk_eq w hy₀ (by omega)]
        have heq : (⟨y₀ + (n.val - y₀), by omega⟩ : Fin (m + 1)) = n := Fin.ext <| by
          dsimp only
          omega
        rw [heq]
        omega
      have hle : n.val - y₀ ≤ Probability.PMF.walkLastNonneg (rightWalk w hy₀) :=
        Probability.PMF.le_walkLastNonneg (rightWalk w hy₀) (by omega) hnn
      have hreal : (n.val : ℝ) - (y₀ : ℝ) ≤
          (Probability.PMF.walkLastNonneg (rightWalk w hy₀) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hle
        rw [Nat.cast_sub hyn] at this
        exact this
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hyn))]
      exact hreal.trans (le_max_right _ _)
  have hdiff : (y₀ : ℝ) - bitsEstimate w = (∑ n ∈ P, ((y₀ : ℝ) - (n.val : ℝ))) / (P.card : ℝ) := by
    rw [bitsEstimate, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hPpos.ne']
  rw [hdiff, abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
  calc |∑ n ∈ P, ((y₀ : ℝ) - (n.val : ℝ))|
      ≤ ∑ n ∈ P, |(y₀ : ℝ) - (n.val : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ P, M := Finset.sum_le_sum hpt
    _ = M * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! #### `PMF` marginalization, pushforward, and hash-collision helpers -/

/-- Pushing a product `PMF` along an injective coordinate extraction yields the product of the
extracted coordinate laws. -/
private theorem piFintype_map_comp_injective {A α : Type*} [Fintype A] {m : ℕ}
    (D : A → PMF α) {g : Fin m → A} (hg : Function.Injective g) :
    (Probability.PMF.piFintype D).map (fun z b => z (g b)) =
      Probability.PMF.piFin fun b => D (g b) := by
  classical
  ext w
  rw [PMF.map_apply, Probability.PMF.piFin_apply]
  let f : A → α → ℝ≥0∞ := fun a x =>
    if h : ∃ b : Fin m, g b = a then (if x = w h.choose then D a x else 0) else D a x
  have hprod : ∀ z : A → α,
      (if w = (fun b => z (g b)) then Probability.PMF.piFintype D z else 0) =
        ∏ a : A, f a (z a) := fun z => by
    rw [Probability.PMF.piFintype_apply]
    by_cases hw : w = fun b => z (g b)
    · rw [ite_eq_left hw]
      refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [f]
      split_ifs with h1 h2
      · rfl
      · exfalso
        exact h2 <| by
          rw [hw]
          dsimp only
          rw [h1.choose_spec]
      · rfl
    · rw [ite_eq_right hw]
      have hne : ∃ b : Fin m, z (g b) ≠ w b := by
        by_contra hall
        push Not at hall
        exact hw (funext fun b => (hall b).symm)
      obtain ⟨b, hb⟩ := hne
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (g b)) ?_
      dsimp only [f]
      have hex : ∃ b' : Fin m, g b' = g b := ⟨b, rfl⟩
      rw [dite_eq_left hex, hg hex.choose_spec, ite_eq_right hb]
  rw [tsum_congr fun z => by convert hprod z]
  rw [Probability.PMF.tsum_prod_fintype]
  have hterm : ∀ a : A,
      (∑' x : α, f a x) = if h : ∃ b : Fin m, g b = a then D (g h.choose) (w h.choose) else 1 := by
    intro a
    dsimp only [f]
    split_ifs with h
    · rw [tsum_eq_single (w h.choose) (fun x hx => ite_eq_right hx), ite_eq_left rfl, h.choose_spec]
    · exact (D a).tsum_coe
  simp_rw [hterm]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : A => ∃ b : Fin m, g b = a)]
  have hrest : ∏ a ∈ Finset.univ.filter (fun a : A => ¬∃ b : Fin m, g b = a),
      (if h : ∃ b : Fin m, g b = a then D (g h.choose) (w h.choose) else 1) = 1 :=
    Finset.prod_eq_one fun a ha => dite_eq_right (Finset.mem_filter.mp ha).2
  rw [hrest, mul_one]
  refine Finset.prod_bij (fun (a : A) ha => (Finset.mem_filter.mp ha).2.choose)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ hEq => by
      have h1 := (Finset.mem_filter.mp ha₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp ha₂).2.choose_spec
      rw [← h1, ← h2, hEq])
    (fun b _ => ⟨g b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, rfl⟩⟩,
      hg (Exists.choose_spec (⟨b, rfl⟩ : ∃ b' : Fin m, g b' = g b))⟩)
    (fun a ha => by rw [dite_eq_left (Finset.mem_filter.mp ha).2])

/-- Pushforward of `tsum` real expectation along a map into a finite codomain (works without
requiring finite support of the source `PMF`). -/
private theorem tsum_map_toReal_mul_of_fintype {α β : Type*} [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑' a, (p a).toReal * g (f a) = ∑ b : β, ((p.map f) b).toReal * g b := by
  classical
  have hsum_b : ∀ b : β,
      ((p.map f) b).toReal * g b = ∑' a, if b = f a then (p a).toReal * g b else 0 := fun b => by
    have hne : ∀ a : α, (if b = f a then p a else 0) ≠ ⊤ := fun a => by
      split_ifs
      · exact PMF.apply_ne_top p a
      · exact ENNReal.zero_ne_top
    have hsum_fin : (∑' a, if b = f a then p a else 0) ≠ ⊤ := by
      have hle : (∑' a, if b = f a then p a else 0) ≤ ∑' a, p a :=
        tsum_le_tsum fun a => by split_ifs <;> simp
      rw [p.tsum_coe] at hle
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq hne, ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    split_ifs <;> simp
  simp_rw [hsum_b]
  rw [← Summable.tsum_finsetSum (f := fun b a => if b = f a then (p a).toReal * g b else 0)
    (s := Finset.univ)]
  · refine tsum_congr fun a => ?_
    rw [Finset.sum_eq_single (f a) (fun b _ hb => ite_eq_right hb)
      (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  · intro b _
    refine Summable.of_norm_bounded (g := fun a => (p a).toReal * |g b|)
      ((Probability.PMF.summable_toReal p).mul_right |g b|) fun a => ?_
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    · simp only [norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

/-- Tower law for `tsum` real expectations when the first stage has finite support and the score is
uniformly bounded. -/
private theorem tsum_bind_toReal_mul_of_bounded {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (F : α → PMF β) {g : β → ℝ} {C : ℝ} (hg : ∀ b, |g b| ≤ C) :
    ∑' b, ((p.bind F) b).toReal * g b =
      ∑' a, (p a).toReal * ∑' b, (F a b).toReal * g b := by
  classical
  have htsum_p (φ : α → ℝ) : ∑' a, (p a).toReal * φ a = ∑ a ∈ hp.toFinset, (p a).toReal * φ a :=
    tsum_eq_sum fun a ha => by simp [(p.apply_eq_zero_iff a).mpr (mt hp.mem_toFinset.mpr ha)]
  rw [htsum_p]
  have hbind : ∀ b : β,
      ((p.bind F) b).toReal * g b = ∑ a ∈ hp.toFinset, (p a).toReal * ((F a b).toReal * g b) := by
    intro b
    rw [PMF.bind_apply, tsum_eq_sum (s := hp.toFinset) fun a ha => by
        simp [(p.apply_eq_zero_iff a).mpr (mt hp.mem_toFinset.mpr ha)],
      ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hbind]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => tsum_mul_left
  · intro a _
    exact (Probability.PMF.summable_toReal_mul_of_abs_le (F a) g fun b _ => hg b).mul_left _

/-- Strict averaging bound for `PMF.toOuterMeasure` under `PMF.bind` when the first stage has
finite support. -/
private theorem toOuterMeasure_bind_lt_of_forall_lt {α β : Type*} (p : PMF α)
    (hp : p.support.Finite) (F : α → PMF β) (E : Set β) {C : ℝ≥0∞}
    (hlt : ∀ a ∈ p.support, (F a).toOuterMeasure E < C) :
    (p.bind F).toOuterMeasure E < C := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_sum (s := hp.toFinset) fun a ha => by
    simp [(p.apply_eq_zero_iff a).mpr (mt hp.mem_toFinset.mpr ha)]]
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hmem₀ : a₀ ∈ hp.toFinset := hp.mem_toFinset.mpr ha₀
  have hstrict : p a₀ * (F a₀).toOuterMeasure E < p a₀ * C :=
    ENNReal.mul_lt_mul_right ((p.mem_support_iff a₀).mp ha₀) (PMF.apply_ne_top p a₀) (hlt a₀ ha₀)
  have hrest :
      ∑ a ∈ hp.toFinset.erase a₀, p a * (F a).toOuterMeasure E ≤
        ∑ a ∈ hp.toFinset.erase a₀, p a * C :=
    Finset.sum_le_sum fun a ha =>
      mul_le_mul_right (hlt a (hp.mem_toFinset.mp (Finset.mem_of_mem_erase ha))).le (p a)
  have hrest_top : ∑ a ∈ hp.toFinset.erase a₀, p a * (F a).toOuterMeasure E ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top p a) (Probability.PMF.toOuterMeasure_ne_top _ _)
  calc ∑ a ∈ hp.toFinset, p a * (F a).toOuterMeasure E
      = p a₀ * (F a₀).toOuterMeasure E +
          ∑ a ∈ hp.toFinset.erase a₀, p a * (F a).toOuterMeasure E :=
        (Finset.add_sum_erase _ _ hmem₀).symm
    _ < p a₀ * C + ∑ a ∈ hp.toFinset.erase a₀, p a * C :=
        ENNReal.add_lt_add_of_lt_of_le hrest_top hstrict hrest
    _ = ∑ a ∈ hp.toFinset, p a * C := Finset.add_sum_erase hp.toFinset (fun a => p a * C) hmem₀
    _ = (∑ a ∈ hp.toFinset, p a) * C := (Finset.sum_mul _ _ _).symm
    _ = (∑' a, p a) * C := by
        rw [tsum_eq_sum (s := hp.toFinset) fun a ha =>
          (p.apply_eq_zero_iff a).mpr (mt hp.mem_toFinset.mpr ha)]
    _ = C := by rw [p.tsum_coe, one_mul]

/-- Any `PMF Bool` equals `coin` at its `true`-probability. -/
private theorem pmf_bool_eq_coin (μ : PMF Bool) :
    μ = Probability.PMF.coin ⟨(μ true).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one μ true)⟩ := by
  ext b
  cases b
  · rw [Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true]
    have hadd : (μ true).toReal + (μ false).toReal = 1 := by
      have h := μ.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at h
      have htr := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (PMF.apply_ne_top μ true) (PMF.apply_ne_top μ false),
        ENNReal.toReal_one] at htr
      exact htr
    rw [show 1 - (μ true).toReal = (μ false).toReal by linarith,
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ false)]
  · rw [Probability.PMF.coin_apply, ite_eq_left rfl,
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ true)]

/-- Union-bound collision probability of a two-universal hash family against a finite set `S` not
containing `i`. -/
private theorem collision_toOuterMeasure_le {Seed ι : Type*} {s : ℕ}
    {sd : PMF Seed} {hash : Seed → ι → Fin s}
    (hhash : Probability.IsTwoUniversal sd hash) (S : Finset ι) (i : ι) (hi : i ∉ S) :
    sd.toOuterMeasure {r | ∃ j ∈ S, hash r j = hash r i} ≤ (S.card : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹ := by
  have hsub : {r : Seed | ∃ j ∈ S, hash r j = hash r i} ⊆ ⋃ j ∈ S, {r | hash r j = hash r i} :=
    fun r ⟨j, hj, hEq⟩ => Set.mem_biUnion hj hEq
  calc sd.toOuterMeasure {r | ∃ j ∈ S, hash r j = hash r i}
      ≤ sd.toOuterMeasure (⋃ j ∈ S, {r | hash r j = hash r i}) := sd.toOuterMeasure.mono hsub
    _ ≤ ∑ j ∈ S, sd.toOuterMeasure {r | hash r j = hash r i} :=
        MeasureTheory.measure_biUnion_finset_le S _
    _ ≤ ∑ _j ∈ S, (s : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j hj => ?_
        simpa [Fintype.card_fin] using hhash j i (fun h => hi (h ▸ hj))
    _ = (S.card : ℝ≥0∞) * (s : ℝ≥0∞)⁻¹ := by simp

/-- Pre-noise bit value at column `b` for query index `i` under hash seed `sd`. -/
private def alpCellBit {ι Seed : Type*} [Fintype ι] {s m : ℕ}
    (y : ι → ℤ) (hash : Seed → ι → Fin s) (i : ι) (b : Fin m) (sd : Seed) : Bool :=
  decide (∃ j : ι, (b.val + 1 : ℤ) ≤ y j ∧ hash sd j = hash sd i)

/-- Single-column marginal distribution of the queried bit under `alp1FromRounded`. -/
private noncomputable def alpColLaw {ι Seed : Type*} [Fintype ι] {s m : ℕ} {α : ℝ} (hα : 0 < α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) (y : ι → ℤ) (i : ι) (b : Fin m) :
    PMF Bool :=
  (seed b).bind fun sd =>
    randomizedResponseLaw (alpTruthProb hα) (alpCellBit y hash i b sd)

/-- Exact probability of `true` in `alpColLaw` as an affine function of the collision probability
`c = (seed b).toOuterMeasure {sd | alpCellBit y hash i b sd = true}`. -/
private theorem alpColLaw_true_toReal {ι Seed : Type*} [Fintype ι] {s m : ℕ} {α : ℝ}
    (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (y : ι → ℤ) (i : ι) (b : Fin m) :
    let c := ((seed b).toOuterMeasure {sd | alpCellBit y hash i b sd = true}).toReal
    (alpColLaw hα seed hash y i b true).toReal = (1 + α * c) / (α + 2) := by
  intro c
  set E : Set Seed := {sd | alpCellBit y hash i b sd = true}
  have htsum : alpColLaw hα seed hash y i b true =
      (seed b).toOuterMeasure E * ENNReal.ofReal ((α + 1) / (α + 2)) +
        (seed b).toOuterMeasure Eᶜ * ENNReal.ofReal (1 / (α + 2)) := by
    rw [alpColLaw, PMF.bind_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
      ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    refine tsum_congr fun sd => ?_
    by_cases hsd : alpCellBit y hash i b sd = true
    · have hmem : sd ∈ E := hsd
      have hnot : sd ∉ Eᶜ := fun h => h hmem
      simp [hsd, hmem, hnot, randomizedResponseLaw_apply, alpTruthProb]
    · have hfalse : alpCellBit y hash i b sd = false := Bool.eq_false_iff.mpr hsd
      have hnot : sd ∉ E := hsd
      have hmem : sd ∈ Eᶜ := hnot
      have h1sub : 1 - (α + 1) / (α + 2) = 1 / (α + 2) := by
        field_simp [(by linarith : α + 2 ≠ 0)]
        ring
      simp [hfalse, hnot, hmem, randomizedResponseLaw_apply, alpTruthProb, h1sub]
  have hc_compl : ((seed b).toOuterMeasure Eᶜ).toReal = 1 - c := by
    have h := Probability.PMF.toOuterMeasure_toReal_add_compl (seed b) E
    linarith
  rw [htsum, ENNReal.toReal_add
      (ENNReal.mul_ne_top (Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), hc_compl]
  dsimp only [c]
  field_simp [(by linarith : α + 2 ≠ 0)]
  ring

/-- Pushing `alp1FromRounded` forward to the `m` queried bits `b ↦ z (hash (seeds b) i, b)` gives
the independent product `piFin (alpColLaw hα seed hash y i)`. -/
private theorem alp1FromRounded_map_queriedBits {ι Seed : Type*} [Fintype ι] {s m : ℕ} {α : ℝ}
    (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) (y : ι → ℤ) (i : ι) :
    (alp1FromRounded hα seed hash y).map (fun p b => p.2 (hash (p.1 b) i, b)) =
      Probability.PMF.piFin (alpColLaw hα seed hash y i) := by
  rw [alp1FromRounded, PMF.map_bind]
  have hinner : ∀ seeds : Fin m → Seed,
      ((Probability.PMF.piFintype fun ab : Fin s × Fin m =>
          randomizedResponseLaw (alpTruthProb hα)
            (alpSketchBits (fun b => hash (seeds b)) y ab)).map (seeds, ·)).map
          (fun p b => p.2 (hash (p.1 b) i, b)) =
        Probability.PMF.piFin fun b =>
          randomizedResponseLaw (alpTruthProb hα) (alpCellBit y hash i b (seeds b)) := by
    intro seeds
    rw [PMF.map_comp]
    have hg : Function.Injective (fun b : Fin m => (hash (seeds b) i, b)) :=
      fun _ _ h => congrArg Prod.snd h
    exact piFintype_map_comp_injective _ hg
  simp_rw [hinner]
  exact Probability.PMF.piFin_bind seed (fun b sd =>
    randomizedResponseLaw (alpTruthProb hα) (alpCellBit y hash i b sd))

/-- Under `alp1FromRounded`, the leftward walk from `y₀ ≤ y i` has i.i.d. `coin (1 / (α + 2))`
distribution. -/
private theorem alp1FromRounded_map_leftWalk {ι Seed : Type*} [Fintype ι] {s m : ℕ} {α : ℝ}
    (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (y : ι → ℤ) (i : ι) {y₀ : ℕ} (hy₀ : y₀ ≤ m) (hyle : (y₀ : ℤ) ≤ y i) :
    let pL : I := ⟨1 / (α + 2), by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    ((alp1FromRounded hα seed hash y).map
        (fun p => leftWalk (fun b => p.2 (hash (p.1 b) i, b)) hy₀)) =
      Probability.PMF.iid (Probability.PMF.coin pL) y₀ := by
  intro pL
  have hcomp :
      (alp1FromRounded hα seed hash y).map
          (fun p => leftWalk (fun b => p.2 (hash (p.1 b) i, b)) hy₀) =
        ((alp1FromRounded hα seed hash y).map
            (fun p b => p.2 (hash (p.1 b) i, b))).map (fun w => leftWalk w hy₀) := by
    rw [PMF.map_comp]
    rfl
  rw [hcomp, alp1FromRounded_map_queriedBits]
  have hpi : Probability.PMF.piFin (alpColLaw hα seed hash y i) =
      Probability.PMF.piFintype (alpColLaw hα seed hash y i) := by
    ext w
    simp
  have hleft_comp : (fun w : Fin m → Bool => leftWalk w hy₀) =
      (fun u : Fin y₀ → Bool => fun t => !(u t)) ∘
        (fun w : Fin m → Bool => fun t : Fin y₀ => w ⟨y₀ - 1 - t.val, by omega⟩) := rfl
  rw [hleft_comp, ← PMF.map_comp, hpi,
    piFintype_map_comp_injective _ (fun t₁ t₂ h => Fin.ext <| by
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega),
    ← Probability.PMF.piFin_map, ← Probability.PMF.piFin_const]
  congr 1
  funext t
  have htl : t.val < y₀ := t.isLt
  set b₀ : Fin m := ⟨y₀ - 1 - t.val, by omega⟩
  have htrue : ∀ sd : Seed, alpCellBit y hash i b₀ sd = true := fun sd => by
    simp only [alpCellBit, decide_eq_true_eq]
    refine ⟨i, ?_, rfl⟩
    dsimp only [b₀]
    omega
  have hcol : alpColLaw hα seed hash y i b₀ =
      randomizedResponseLaw (alpTruthProb hα) true := by
    rw [alpColLaw]
    exact (congrArg (seed b₀).bind (funext fun sd => by rw [htrue sd])).trans (PMF.bind_const _ _)
  rw [hcol]
  ext b
  rw [PMF.map_apply]
  have h1sub : 1 - (α + 1) / (α + 2) = 1 / (α + 2) := by
    field_simp [(by linarith : α + 2 ≠ 0)]
    ring
  have h1sub' : 1 - (α + 2)⁻¹ = (α + 1) / (α + 2) := by
    field_simp [(by linarith : α + 2 ≠ 0)]
    ring
  cases b
  · rw [tsum_eq_single true fun a ha => by cases a <;> simp at ha ⊢]
    simp [randomizedResponseLaw_apply, alpTruthProb, Probability.PMF.coin_apply, pL, h1sub']
  · rw [tsum_eq_single false fun a ha => by cases a <;> simp at ha ⊢]
    simp [randomizedResponseLaw_apply, alpTruthProb, Probability.PMF.coin_apply, pL, h1sub]

/-- Under `alp1FromRounded`, the rightward walk from `y₀ ≥ y i` is an independent product of coins
whose `true`-probabilities are each at most `1 / (alpGamma α k s + 2)`. -/
private theorem alp1FromRounded_map_rightWalk {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {y : ι → ℤ} (hsparse : (Finset.univ.filter fun j => y j ≠ 0).card ≤ k)
    (i : ι) {y₀ : ℕ} (hy₀ : y₀ ≤ m) (hyle : y i ≤ (y₀ : ℤ)) :
    ∃ ps : Fin (m - y₀) → I,
      (∀ t, (ps t : ℝ) ≤ 1 / (alpGamma α k s + 2)) ∧
      ((alp1FromRounded hα seed hash y).map
          (fun p => rightWalk (fun b => p.2 (hash (p.1 b) i, b)) hy₀)) =
        Probability.PMF.piFin fun t => Probability.PMF.coin (ps t) := by
  let ps : Fin (m - y₀) → I := fun t =>
    let μ := alpColLaw hα seed hash y i ⟨y₀ + t.val, by omega⟩
    ⟨(μ true).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one μ true)⟩
  refine ⟨ps, fun t => ?_, ?_⟩
  · set b : Fin m := ⟨y₀ + t.val, by omega⟩
    have hval := alpColLaw_true_toReal hα seed hash y i b
    change (alpColLaw hα seed hash y i b true).toReal ≤ 1 / (alpGamma α k s + 2)
    rw [hval, alpGamma_inv_add_two hα hs]
    set S : Finset ι := Finset.univ.filter fun j => (b.val + 1 : ℤ) ≤ y j
    have hiS : i ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, b]
      omega
    have hScard : S.card ≤ k := by
      refine (Finset.card_le_card fun j hj => ?_).trans hsparse
      have hbj : (b.val + 1 : ℤ) ≤ y j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hset_eq : {sd : Seed | alpCellBit y hash i b sd = true} =
        {sd : Seed | ∃ j ∈ S, hash sd j = hash sd i} := by
      ext sd
      simp [alpCellBit, S]
    have hs0 : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcol_le := collision_toOuterMeasure_le (hhash b) S i hiS
    have hreal_le : ((seed b).toOuterMeasure {sd | alpCellBit y hash i b sd = true}).toReal ≤
        (k : ℝ) / (s : ℝ) := by
      rw [hset_eq]
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr hs0)) hcol_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← div_eq_mul_inv] at htr
      exact htr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hScard) (Nat.cast_nonneg s))
    have hmul_le : α * ((seed b).toOuterMeasure {sd | alpCellBit y hash i b sd = true}).toReal ≤
        α * (k : ℝ) / (s : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hreal_le hα.le
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · have hcomp :
        (alp1FromRounded hα seed hash y).map
            (fun p => rightWalk (fun b => p.2 (hash (p.1 b) i, b)) hy₀) =
          ((alp1FromRounded hα seed hash y).map
              (fun p b => p.2 (hash (p.1 b) i, b))).map (fun w => rightWalk w hy₀) := by
      rw [PMF.map_comp]
      rfl
    rw [hcomp, alp1FromRounded_map_queriedBits]
    have hpi : Probability.PMF.piFin (alpColLaw hα seed hash y i) =
        Probability.PMF.piFintype (alpColLaw hα seed hash y i) := by
      ext w
      simp
    rw [hpi]
    change (Probability.PMF.piFintype (alpColLaw hα seed hash y i)).map
        (fun w (t : Fin (m - y₀)) => w ⟨y₀ + t.val, by omega⟩) = _
    rw [piFintype_map_comp_injective _ (fun t₁ t₂ h => Fin.ext <| by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega)]
    congr 1
    funext t
    exact pmf_bool_eq_coin (alpColLaw hα seed hash y i ⟨y₀ + t.val, by omega⟩)

/-! #### Main ALP utility theorems (Lemmas 4.4, 4.7, 4.8, 4.9, 4.10, 4.11, 4.14, 4.15) -/

/-- **Expected integer estimation error** [AumullerLebedaPagh2021, Lemma 4.7]: for any `k`-sparse
integer vector `y` with `0 ≤ y i ≤ m`, `2 * k < s`, `0 < α`, and independent two-universal hash
seeds, the expected error of `alp1IntegerEstimate` satisfies
`E[|y i - ỹ i|] ≤ (4 α + 4) / α^2 + (4 γ + 4) / γ^2`, where `γ = alpGamma α k s`. -/
theorem alp1IntegerEstimate_expected_err_le {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {y : ι → ℤ} (hsparse : (Finset.univ.filter fun j => y j ≠ 0).card ≤ k)
    (i : ι) (hyi0 : 0 ≤ y i) (hyim : y i ≤ (m : ℤ)) :
    ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
        |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i| ≤
      (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2 := by
  set y₀ : ℕ := (y i).toNat
  have hy₀_eq : (y₀ : ℤ) = y i := Int.toNat_of_nonneg hyi0
  have hy₀_real : (y₀ : ℝ) = (y i : ℝ) := by exact_mod_cast hy₀_eq
  have hy₀m : y₀ ≤ m := by omega
  set μ := alp1FromRounded hα seed hash y
  set ν := μ.map fun p b => p.2 (hash (p.1 b) i, b)
  have hbits :
      ∑' p, (μ p).toReal * |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i| =
      ∑ w : Fin m → Bool, (ν w).toReal * |(y₀ : ℝ) - bitsEstimate w| := by
    simp_rw [alp1IntegerEstimate_eq_bitsEstimate, ← hy₀_real]
    exact tsum_map_toReal_mul_of_fintype μ _ (fun w => |(y₀ : ℝ) - bitsEstimate w|)
  have hpush {L : ℕ} (F : (Fin m → Bool) → (Fin L → Bool)) :
      ∑ w : Fin m → Bool, (ν w).toReal * (Probability.PMF.walkLastNonneg (F w) : ℝ) =
        ∑ u : Fin L → Bool,
          ((μ.map fun p => F (fun b => p.2 (hash (p.1 b) i, b))) u).toReal *
            (Probability.PMF.walkLastNonneg u : ℝ) := by
    calc ∑ w : Fin m → Bool, (ν w).toReal * (Probability.PMF.walkLastNonneg (F w) : ℝ)
        = ∑' w : Fin m → Bool, (ν w).toReal * (Probability.PMF.walkLastNonneg (F w) : ℝ) :=
          (tsum_fintype _).symm
      _ = ∑ u : Fin L → Bool, ((ν.map F) u).toReal * (Probability.PMF.walkLastNonneg u : ℝ) :=
          tsum_map_toReal_mul_of_fintype ν F (fun u => (Probability.PMF.walkLastNonneg u : ℝ))
      _ = _ := by
          rw [PMF.map_comp]
          rfl
  have hle_sum :
      ∑ w : Fin m → Bool, (ν w).toReal * |(y₀ : ℝ) - bitsEstimate w| ≤
        (∑ w : Fin m → Bool,
            (ν w).toReal * (Probability.PMF.walkLastNonneg (leftWalk w hy₀m) : ℝ)) +
          ∑ w : Fin m → Bool, (ν w).toReal *
            (Probability.PMF.walkLastNonneg (rightWalk w hy₀m) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((bitsEstimate_sub_abs_le_max_walks w hy₀m).trans
        (max_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
          (le_add_of_nonneg_left (Nat.cast_nonneg _)))) ENNReal.toReal_nonneg
  have hL_le :
      ∑ u : Fin y₀ → Bool,
          ((μ.map fun p => leftWalk (fun b => p.2 (hash (p.1 b) i, b)) hy₀m) u).toReal *
            (Probability.PMF.walkLastNonneg u : ℝ) ≤ (4 * α + 4) / α ^ 2 := by
    rw [alp1FromRounded_map_leftWalk hα seed hash y i hy₀m hy₀_eq.le]
    exact (Probability.PMF.iid_coin_lastNonneg_expect_le
      ((div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith)) y₀).trans_eq
      (alp_walk_expect_formula hα)
  have hR_le :
      ∑ u : Fin (m - y₀) → Bool,
          ((μ.map fun p => rightWalk (fun b => p.2 (hash (p.1 b) i, b)) hy₀m) u).toReal *
            (Probability.PMF.walkLastNonneg u : ℝ) ≤
        (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2 := by
    obtain ⟨ps, hps, hlaw⟩ :=
      alp1FromRounded_map_rightWalk hα hs seed hash hhash hsparse i hy₀m hy₀_eq.ge
    rw [hlaw]
    have hγ := alpGamma_pos hα hs
    exact (Probability.PMF.piFin_coin_lastNonneg_expect_le ps
      (p := ⟨1 / (alpGamma α k s + 2), by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)
      ((div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith)) hps).trans_eq
      (alp_walk_expect_formula hγ)
  rw [hbits]
  exact hle_sum.trans (add_le_add ((hpush _).trans_le hL_le) ((hpush _).trans_le hR_le))

/-- **Tail bound for `alp1IntegerEstimate`** [AumullerLebedaPagh2021, Lemma 4.9]: for `k`-sparse
`y` with `0 ≤ y i ≤ m`, `2 * k < s`, `0 < α`, two-universal seeds, and `0 < τ`, letting
`γ = alpGamma α k s`, `p = 1 / (γ + 2)`, and `q = 1 - p`,
`Pr[|y i - ỹ i| ≥ τ] < 2 * (4 p q)^(τ / 2) / (√π (q - p))`. -/
theorem alp1IntegerEstimate_tail_lt {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {y : ι → ℤ} (hsparse : (Finset.univ.filter fun j => y j ≠ 0).card ≤ k)
    (i : ι) (hyi0 : 0 ≤ y i) (hyim : y i ≤ (m : ℤ)) {τ : ℝ} (hτ : 0 < τ) :
    let p : ℝ := 1 / (alpGamma α k s + 2)
    let q : ℝ := 1 - p
    (alp1FromRounded hα seed hash y).toOuterMeasure
        {r | τ ≤ |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|} <
      ENNReal.ofReal (2 * (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p))) := by
  intro p q
  set y₀ : ℕ := (y i).toNat
  have hy₀_eq : (y₀ : ℤ) = y i := Int.toNat_of_nonneg hyi0
  have hy₀_real : (y₀ : ℝ) = (y i : ℝ) := by exact_mod_cast hy₀_eq
  have hy₀m : y₀ ≤ m := by omega
  have hγ : 0 < alpGamma α k s := alpGamma_pos hα hs
  let pγ : I := ⟨p, div_nonneg zero_le_one (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩
  have hpγ0 : 0 < (pγ : ℝ) := div_pos zero_lt_one (by linarith)
  have hpγ1 : (pγ : ℝ) < 1 / 2 := (div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith)
  have hqp : 1 - 2 * (pγ : ℝ) = q - p := by
    dsimp only [pγ, q]
    ring
  set μ := alp1FromRounded hα seed hash y
  have hsub :
      {r : (Fin m → Seed) × (Fin s × Fin m → Bool) |
        τ ≤ |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|} ⊆
        {r | τ ≤ (Probability.PMF.walkLastNonneg
            (leftWalk (fun b => r.2 (hash (r.1 b) i, b)) hy₀m) : ℝ)} ∪
          {r | τ ≤ (Probability.PMF.walkLastNonneg
            (rightWalk (fun b => r.2 (hash (r.1 b) i, b)) hy₀m) : ℝ)} := fun r hr => by
    have hle := bitsEstimate_sub_abs_le_max_walks (fun b => r.2 (hash (r.1 b) i, b)) hy₀m
    rw [← alp1IntegerEstimate_eq_bitsEstimate, hy₀_real] at hle
    exact le_max_iff.mp (hr.trans hle)
  have hunion :
      (μ.toOuterMeasure
        {r | τ ≤ |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|}).toReal ≤
      ((μ.map fun r => leftWalk (fun b => r.2 (hash (r.1 b) i, b)) hy₀m).toOuterMeasure
        {u | τ ≤ (Probability.PMF.walkLastNonneg u : ℝ)}).toReal +
      ((μ.map fun r => rightWalk (fun b => r.2 (hash (r.1 b) i, b)) hy₀m).toOuterMeasure
        {u | τ ≤ (Probability.PMF.walkLastNonneg u : ℝ)}).toReal := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_le_add ((μ.toOuterMeasure.mono hsub).trans
      (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _))
      (Probability.PMF.toOuterMeasure_ne_top _ _) (Probability.PMF.toOuterMeasure_ne_top _ _)
  have hL_lt :
      ((μ.map fun r => leftWalk (fun b => r.2 (hash (r.1 b) i, b)) hy₀m).toOuterMeasure
        {u | τ ≤ (Probability.PMF.walkLastNonneg u : ℝ)}).toReal <
      (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p)) := by
    rw [alp1FromRounded_map_leftWalk hα seed hash y i hy₀m hy₀_eq.le, ← Probability.PMF.piFin_const]
    simpa only [hqp] using Probability.PMF.piFin_coin_lastNonneg_tail_lt (fun _ : Fin y₀ => _) hpγ0
      hpγ1 (fun _ => div_le_div_of_nonneg_left zero_le_one (by linarith)
        (by linarith [alpGamma_le hα.le k s])) hτ
  have hR_lt :
      ((μ.map fun r => rightWalk (fun b => r.2 (hash (r.1 b) i, b)) hy₀m).toOuterMeasure
        {u | τ ≤ (Probability.PMF.walkLastNonneg u : ℝ)}).toReal <
      (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p)) := by
    obtain ⟨ps, hps, hlaw⟩ :=
      alp1FromRounded_map_rightWalk hα hs seed hash hhash hsparse i hy₀m hy₀_eq.ge
    rw [hlaw]
    simpa only [hqp] using Probability.PMF.piFin_coin_lastNonneg_tail_lt ps hpγ0 hpγ1 hps hτ
  have hreal_lt :
      (μ.toOuterMeasure
        {r | τ ≤ |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|}).toReal <
      2 * (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p)) := by
    have h2 : (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p)) * 2 =
      2 * (4 * p * q) ^ (τ / 2) / (Real.sqrt Real.pi * (q - p)) := by ring
    linarith [add_lt_add hL_lt hR_lt, hunion, h2]
  rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top μ _)]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hreal_lt)).mpr hreal_lt

/-- **High-probability error bound for `alp1IntegerEstimate`** [AumullerLebedaPagh2021, Lemma 4.10]:
for any `0 < ψ`, letting `γ = alpGamma α k s`, `p = 1 / (γ + 2)`, and `q = 1 - p`, the error
exceeds `2 * log (2 / (ψ * √π * (q - p))) / log (1 / (4 p q))` with probability strictly less than
`ψ`. -/
theorem alp1IntegerEstimate_high_prob {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {y : ι → ℤ} (hsparse : (Finset.univ.filter fun j => y j ≠ 0).card ≤ k)
    (i : ι) (hyi0 : 0 ≤ y i) (hyim : y i ≤ (m : ℤ)) {ψ : ℝ} (hψ : 0 < ψ) :
    let p : ℝ := 1 / (alpGamma α k s + 2)
    let q : ℝ := 1 - p
    (alp1FromRounded hα seed hash y).toOuterMeasure
        {r | 2 * Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) /
          Real.log (1 / (4 * p * q)) ≤
            |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|} <
      ENNReal.ofReal ψ := by
  intro p q
  have hγ : 0 < alpGamma α k s := alpGamma_pos hα hs
  have hp0 : 0 < p := div_pos zero_lt_one (by linarith)
  have hp1 : p < 1 / 2 := (div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith)
  have hqp : 0 < q - p := by
    dsimp only [q]
    linarith
  by_cases hbig : 1 < 2 / (ψ * Real.sqrt Real.pi * (q - p))
  · have h4pq0 : 0 < 4 * p * q := by
      dsimp only [q]
      nlinarith
    have h4pq1 : 4 * p * q < 1 := by
      dsimp only [q]
      nlinarith [sq_pos_of_pos hqp]
    have hτ : 0 < 2 * Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) /
        Real.log (1 / (4 * p * q)) :=
      div_pos (mul_pos two_pos (Real.log_pos hbig)) (Real.log_pos (one_lt_div h4pq0 |>.mpr h4pq1))
    have htail := alp1IntegerEstimate_tail_lt hα hs seed hash hhash hsparse i hyi0 hyim hτ
    have heval := alp_quantile_eval hp0 hp1 hψ
    dsimp only [p, q] at heval htail ⊢
    rwa [heval] at htail
  · have hgt1 : 1 < 2 / (Real.sqrt Real.pi * (q - p)) := alp_two_div_sqrt_pi_gt_one hγ
    have hψgt : 1 < ψ := by
      have hden : 0 < ψ * Real.sqrt Real.pi * (q - p) := by positivity
      have hle : 2 ≤ ψ * Real.sqrt Real.pi * (q - p) := by
        have := not_lt.mp hbig
        rwa [div_le_one hden] at this
      have h2 : Real.sqrt Real.pi * (q - p) < 2 :=
        (one_lt_div (by positivity : 0 < Real.sqrt Real.pi * (q - p))).mp hgt1
      nlinarith
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans_lt (ENNReal.one_lt_ofReal.mpr hψgt)

/-- Factorization of `alp1Projection` into independent random rounding followed by
`alp1FromRounded`. -/
theorem alp1Projection_eq_bind_fromRounded {ι Seed : Type*} [Fintype ι] {s m : ℕ} {α : ℝ}
    (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) (x : ι → ℝ) :
    alp1Projection hα seed hash x =
      (Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)).bind
        (alp1FromRounded hα seed hash) := by
  rw [alp1Projection]
  simp only [alp1Sketch, PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-- `stochasticRound r` has finite support (at most `{⌊r⌋, ⌊r⌋ + 1}`). -/
private theorem stochasticRound_support_finite (r : ℝ) : (stochasticRound r).support.Finite :=
  (Set.Finite.insert ⌊r⌋ (Set.finite_singleton (⌊r⌋ + 1))).subset fun _ hk =>
    stochasticRound_support_subset r hk

/-- Support of `piFintype (fun j => stochasticRound (x j / α))` is finite. -/
private theorem piFintype_stochasticRound_support_finite {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (α : ℝ) :
    (Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)).support.Finite := by
  have hsub : (Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)).support ⊆
      Set.pi Set.univ fun j : ι => (stochasticRound (x j / α)).support := fun y hy j _ =>
    (Probability.PMF.mem_support_piFintype_iff _ _).mp hy j
  exact (Set.Finite.pi fun j => stochasticRound_support_finite (x j / α)).subset hsub

/-- Every integer in the support of `stochasticRound r` is at least `m` whenever `m < r`. -/
private theorem le_of_mem_support_stochasticRound_of_lt {r : ℝ} {m : ℕ} (hr : (m : ℝ) < r)
    {k : ℤ} (hk : k ∈ (stochasticRound r).support) : (m : ℤ) ≤ k := by
  have hmfl : (m : ℤ) ≤ ⌊r⌋ := Int.le_floor.mpr (by exact_mod_cast hr.le)
  rcases stochasticRound_support_subset r hk with rfl | rfl <;> omega

/-- `alp1IntegerEstimate` always lies in `[0, m]`. -/
private theorem alp1IntegerEstimate_mem_Icc {ι : Type*} {s m : ℕ} (z : Fin s × Fin m → Bool)
    (h : Fin m → ι → Fin s) (i : ι) :
    0 ≤ alp1IntegerEstimate z h i ∧ alp1IntegerEstimate z h i ≤ (m : ℝ) := by
  set P := alpMaximizers z h i
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (alpMaximizers_nonempty z h i).card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ => Nat.cast_nonneg _) hPpos.le, ?_⟩
  rw [alp1IntegerEstimate, div_le_iff₀ hPpos]
  calc ∑ n ∈ P, (n.val : ℝ)
      ≤ ∑ _n ∈ P, (m : ℝ) :=
        Finset.sum_le_sum fun n _ => Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.isLt)
    _ = (m : ℝ) * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Clamping coordinate `i` of `y` at `m` leaves `alpSketchBits` unchanged. -/
private theorem alpSketchBits_update_min_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {s m : ℕ}
    (h : Fin m → ι → Fin s) (y : ι → ℤ) (i : ι) :
    alpSketchBits h (Function.update y i (min (y i) (m : ℤ))) = alpSketchBits h y := by
  funext ab
  simp only [alpSketchBits, decide_eq_decide]
  refine ⟨fun ⟨j, hj, hhj⟩ => ⟨j, ?_, hhj⟩, fun ⟨j, hj, hhj⟩ => ⟨j, ?_, hhj⟩⟩
  · rcases eq_or_ne j i with rfl | hji
    · exact le_trans (Function.update_self j _ y ▸ hj) (min_le_left _ _)
    · simpa [Function.update_of_ne hji] using hj
  · rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      have : (ab.2.val : ℤ) < (m : ℤ) := by exact_mod_cast ab.2.isLt
      omega
    · simpa [Function.update_of_ne hji] using hj

/-- Uniform error bound `|x i - alp1Estimator α z h i| ≤ |x i| + m * α` for `0 < α`. -/
private theorem alp1Estimator_sub_abs_le {ι : Type*} {s m : ℕ} {α : ℝ} (hα : 0 < α)
    (z : Fin s × Fin m → Bool) (h : Fin m → ι → Fin s) (x : ι → ℝ) (i : ι) :
    |(|x i - alp1Estimator α z h i|)| ≤ |x i| + (m : ℝ) * α := by
  have hm := alp1IntegerEstimate_mem_Icc z h i
  rw [abs_abs, alp1Estimator]
  have h1 : |alp1IntegerEstimate z h i * α| ≤ (m : ℝ) * α := by
    rw [abs_of_nonneg (mul_nonneg hm.1 hα.le)]
    exact mul_le_mul_of_nonneg_right hm.2 hα.le
  linarith [abs_sub (x i) (alp1IntegerEstimate z h i * α)]

/-- Rounding a `k`-sparse vector preserves `k`-sparsity on the support of `piFintype`. -/
private theorem mem_support_piFintype_stochasticRound_sparse {ι : Type*} [Fintype ι] {k : ℕ}
    {α : ℝ} {x : ι → ℝ} (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k)
    {y : ι → ℤ}
    (hy : y ∈ (Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)).support) :
    (Finset.univ.filter fun j => y j ≠ 0).card ≤ k := by
  classical
  have hmem := (Probability.PMF.mem_support_piFintype_iff _ _).mp hy
  refine (Finset.card_le_card fun j hj => ?_).trans hsparse
  have hjne : y j ≠ 0 := (Finset.mem_filter.mp hj).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hxzero => ?_⟩
  have h0 := hmem j
  rw [hxzero, zero_div, stochasticRound_zero] at h0
  exact hjne (by simpa using h0)

/-- **Error decomposition into rounding error and integer estimation error**
[AumullerLebedaPagh2021, Lemma 4.4]: for any `x : ι → ℝ` and `0 < α`,
`E[|x i - ALP1-estimator|] ≤ (1 / 2 + E[|y i - ỹ i|]) * α`. -/
theorem alp1Estimator_expected_err_le_add_integer {ι Seed : Type*} [Fintype ι] {s m : ℕ} {α : ℝ}
    (hα : 0 < α) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s) (x : ι → ℝ) (i : ι) :
    ∑' p, ((alp1Projection hα seed hash x) p).toReal *
        |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i| ≤
      (1 / 2 +
        ∑' y, ((Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)) y).toReal *
          ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
            |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|) * α := by
  set P := Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)
  have hPfin : P.support.Finite := piFintype_stochasticRound_support_finite x α
  have hbd : ∀ p : (Fin m → Seed) × (Fin s × Fin m → Bool),
      |(|x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i|)| ≤ |x i| + (m : ℝ) * α :=
    fun p => alp1Estimator_sub_abs_le hα p.2 (fun b => hash (p.1 b)) x i
  rw [alp1Projection_eq_bind_fromRounded,
    tsum_bind_toReal_mul_of_bounded P hPfin (alp1FromRounded hα seed hash) hbd]
  have hstep : ∀ y : ι → ℤ,
      ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
          |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i| ≤
        |x i / α - (y i : ℝ)| * α +
          (∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
            |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|) * α := fun y => by
    have h1 := Probability.PMF.summable_toReal_mul_of_abs_le (alp1FromRounded hα seed hash y)
      (fun p => |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i|) fun p _ => hbd p
    have h2 := Probability.PMF.summable_toReal_mul_of_abs_le (alp1FromRounded hα seed hash y)
      (fun p => |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|)
      (C := |(y i : ℝ)| + (m : ℝ)) fun p _ => by
        have hm := alp1IntegerEstimate_mem_Icc p.2 (fun b => hash (p.1 b)) i
        rw [abs_abs]
        linarith [abs_sub (y i : ℝ) (alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i),
          abs_of_nonneg hm.1]
    have haff := Probability.PMF.tsum_toReal_mul_le_affine_of_support
      (alp1FromRounded hα seed hash y) (a := |x i / α - (y i : ℝ)| * α) (b := α) h1 h2
      fun p _ => by
        have htri := abs_sub_le (x i) ((y i : ℝ) * α)
          (alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i * α)
        rw [show x i - (y i : ℝ) * α = (x i / α - (y i : ℝ)) * α by field_simp [hα.ne'],
          ← sub_mul, abs_mul, abs_mul, abs_of_pos hα] at htri
        rw [alp1Estimator]
        linarith
    linarith
  have hsum_fin (φ : (ι → ℤ) → ℝ) :
      ∑' y, (P y).toReal * φ y = ∑ y ∈ hPfin.toFinset, (P y).toReal * φ y :=
    tsum_eq_sum fun y hy => by simp [(P.apply_eq_zero_iff y).mpr (mt hPfin.mem_toFinset.mpr hy)]
  have hround_eq :
      ∑ y ∈ hPfin.toFinset, (P y).toReal * |x i / α - (y i : ℝ)| =
        ∑' k : ℤ, (stochasticRound (x i / α) k).toReal * |x i / α - (k : ℝ)| := by
    rw [← hsum_fin,
      ← Probability.PMF.tsum_map_toReal_mul P hPfin (fun y => y i) (fun k => |x i / α - (k : ℝ)|),
      Probability.PMF.piFintype_map_eval]
  rw [hsum_fin]
  calc ∑ y ∈ hPfin.toFinset, (P y).toReal * ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
          |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i|
      ≤ ∑ y ∈ hPfin.toFinset, (P y).toReal * (|x i / α - (y i : ℝ)| * α +
          (∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
            |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|) * α) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hstep y) ENNReal.toReal_nonneg
    _ = ((∑ y ∈ hPfin.toFinset, (P y).toReal * |x i / α - (y i : ℝ)|) +
          ∑ y ∈ hPfin.toFinset, (P y).toReal * ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
            |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|) * α := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, add_mul]
    _ ≤ (1 / 2 + ∑' y, (P y).toReal * ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
          |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|) * α := by
        rw [hround_eq, ← hsum_fin]
        exact mul_le_mul_of_nonneg_right
          (add_le_add_left (stochasticRound_expected_abs_err_le (x i / α)) _) hα.le

/-- Clamped expected-error bound for entries exceeding the grid ceiling `(m : ℝ) * α < x i`. -/
private theorem alp1Estimator_expected_err_le_of_gt {ι Seed : Type*} [Fintype ι] {s m k : ℕ}
    {α : ℝ} (hα : 0 < α) (hs : 2 * k < s) (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k)
    (i : ι) (hxm : (m : ℝ) * α < x i) :
    ∑' p, ((alp1Projection hα seed hash x) p).toReal *
        |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i| ≤
      (x i - (m : ℝ) * α) +
        ((4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) * α := by
  classical
  set P := Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)
  set C : ℝ := (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2
  have hbd : ∀ p : (Fin m → Seed) × (Fin s × Fin m → Bool),
      |(|x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i|)| ≤ |x i| + (m : ℝ) * α :=
    fun p => alp1Estimator_sub_abs_le hα p.2 (fun b => hash (p.1 b)) x i
  rw [alp1Projection_eq_bind_fromRounded,
    tsum_bind_toReal_mul_of_bounded P (piFintype_stochasticRound_support_finite x α)
      (alp1FromRounded hα seed hash) hbd]
  refine Probability.PMF.tsum_toReal_mul_le_of_support P
    (Probability.PMF.summable_toReal_mul_of_abs_le P _ (C := |x i| + (m : ℝ) * α) fun y _ => by
      rw [abs_of_nonneg (tsum_nonneg fun p => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
      exact Probability.PMF.tsum_toReal_mul_le_of_support _
        (Probability.PMF.summable_toReal_mul_of_abs_le _ _ fun p _ => hbd p)
        fun p _ => (le_abs_self _).trans (hbd p))
    fun y hy => ?_
  have hysp := mem_support_piFintype_stochasticRound_sparse hsparse hy
  have hmy : (m : ℤ) ≤ y i := le_of_mem_support_stochasticRound_of_lt
    ((lt_div_iff₀ hα).mpr hxm) ((Probability.PMF.mem_support_piFintype_iff _ _).mp hy i)
  let y' : ι → ℤ := Function.update y i (min (y i) (m : ℤ))
  have hy'i : y' i = (m : ℤ) := by simp [y', min_eq_right hmy]
  have hy'sp : (Finset.univ.filter fun j => y' j ≠ 0).card ≤ k :=
    (Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      have hjne := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i
      · subst hji
        omega
      · simpa [y', Function.update_of_ne hji] using hjne⟩).trans hysp
  have hy'_eq : alp1FromRounded hα seed hash y = alp1FromRounded hα seed hash y' := by
    simp only [alp1FromRounded, y', alpSketchBits_update_min_eq]
  have h1 := Probability.PMF.summable_toReal_mul_of_abs_le (alp1FromRounded hα seed hash y')
    (fun p => |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i|) fun p _ => hbd p
  have h2 := Probability.PMF.summable_toReal_mul_of_abs_le (alp1FromRounded hα seed hash y')
    (fun p => |(y' i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|)
    (C := (m : ℝ) + (m : ℝ)) fun p _ => by
      have hm := alp1IntegerEstimate_mem_Icc p.2 (fun b => hash (p.1 b)) i
      rw [abs_abs, hy'i, Int.cast_natCast]
      linarith [abs_sub (m : ℝ) (alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg hm.1]
  rw [hy'_eq]
  have haff := Probability.PMF.tsum_toReal_mul_le_affine_of_support
    (alp1FromRounded hα seed hash y') (a := x i - (m : ℝ) * α) (b := α) h1 h2 fun p _ => by
      have htri := abs_sub_le (x i) ((m : ℝ) * α)
        (alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i * α)
      rw [abs_of_pos (sub_pos.mpr hxm), ← sub_mul, abs_mul, abs_of_pos hα] at htri
      rw [alp1Estimator, hy'i, Int.cast_natCast]
      linarith
  have hlem := alp1IntegerEstimate_expected_err_le hα hs seed hash hhash hy'sp i
    (hy'i ▸ Nat.cast_nonneg m) hy'i.le
  linarith [mul_le_mul_of_nonneg_left hlem hα.le]

/-- **Expected per-entry error of `ALP1-estimator`** [AumullerLebedaPagh2021, Lemma 4.8]: for any
`k`-sparse nonnegative vector `x : ι → ℝ`, `0 < α`, `β ≤ m * α`, `2 * k < s`, and independent
two-universal hash seeds,
`E[|x i - ALP1-estimator|] ≤ max 0 (x i - β) + (1/2 + (4 α + 4)/α^2 + (4 γ + 4)/γ^2) * α`
(for `x i ≤ β`, `max 0 (x i - β) = 0`). -/
theorem alp1Estimator_expected_err_le {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α β : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (hβm : β ≤ (m : ℝ) * α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k) (i : ι) :
    ∑' p, ((alp1Projection hα seed hash x) p).toReal *
        |x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i| ≤
      max 0 (x i - β) +
        (1 / 2 + (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) * α := by
  classical
  set P := Probability.PMF.piFintype fun j : ι => stochasticRound (x j / α)
  set C : ℝ := (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2
  have hPfin : P.support.Finite := piFintype_stochasticRound_support_finite x α
  by_cases hxm : x i ≤ (m : ℝ) * α
  · refine (alp1Estimator_expected_err_le_add_integer hα seed hash x i).trans ?_
    have hint_le :
        ∑' y, (P y).toReal * ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
            |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i| ≤ C := by
      rw [tsum_eq_sum (s := hPfin.toFinset) fun y hy => by
        simp [(P.apply_eq_zero_iff y).mpr (mt hPfin.mem_toFinset.mpr hy)]]
      calc ∑ y ∈ hPfin.toFinset, (P y).toReal * ∑' p, ((alp1FromRounded hα seed hash y) p).toReal *
              |(y i : ℝ) - alp1IntegerEstimate p.2 (fun b => hash (p.1 b)) i|
          ≤ ∑ y ∈ hPfin.toFinset, (P y).toReal * C := by
            refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hys := hPfin.mem_toFinset.mp hy
            have hmem := (Probability.PMF.mem_support_piFintype_iff _ _).mp hys
            exact alp1IntegerEstimate_expected_err_le hα hs seed hash hhash
              (mem_support_piFintype_stochasticRound_sparse hsparse hys) i
              (nonneg_of_mem_support_stochasticRound (div_nonneg (hx0 i) hα.le) (hmem i))
              (le_of_mem_support_stochasticRound ((div_le_iff₀ hα).mpr hxm) (hmem i))
        _ = (∑' y, (P y).toReal) * C := by
            rw [← Finset.sum_mul, tsum_eq_sum (s := hPfin.toFinset) fun y hy => by
              simp [(P.apply_eq_zero_iff y).mpr (mt hPfin.mem_toFinset.mpr hy)]]
        _ = C := by rw [Probability.PMF.tsum_toReal, one_mul]
    have hmain : (1 / 2 + C) * α =
        (1 / 2 + (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) * α := by
      dsimp only [C]
      ring
    linarith [mul_le_mul_of_nonneg_right (add_le_add_left hint_le (1 / 2)) hα.le,
      le_max_left (0 : ℝ) (x i - β)]
  · push Not at hxm
    have hgt := alp1Estimator_expected_err_le_of_gt hα hs seed hash hhash hsparse i hxm
    have hmax : x i - (m : ℝ) * α ≤ max 0 (x i - β) :=
      (show x i - (m : ℝ) * α ≤ x i - β by linarith).trans (le_max_right _ _)
    have hmain : (1 / 2 + (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) *
        α = (1 / 2) * α + C * α := by
      dsimp only [C]
      ring
    linarith [hgt, hmax, hmain]

/-- **Tail bound for `ALP1-estimator`** [AumullerLebedaPagh2021, Lemma 4.11, Part 1]: for `k`-sparse
nonnegative `x` with `x i ≤ β`, `β ≤ m * α`, `2 * k < s`, `0 < α`, two-universal seeds, and
`α ≤ τ`, letting `γ = alpGamma α k s`, `p = 1 / (γ + 2)`, and `q = 1 - p`,
`Pr[|x i - ALP1-estimator| ≥ τ] < 2 * (4 p q)^(τ / (2 α) - 1 / 2) / (√π (q - p))`. -/
theorem alp1Estimator_tail_lt {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α β : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (hβm : β ≤ (m : ℝ) * α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k)
    (i : ι) (hxiβ : x i ≤ β) {τ : ℝ} (hτ : α ≤ τ) :
    let p : ℝ := 1 / (alpGamma α k s + 2)
    let q : ℝ := 1 - p
    (alp1Projection hα seed hash x).toOuterMeasure
        {r | τ ≤ |x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i|} <
      ENNReal.ofReal (2 * (4 * p * q) ^ (τ / (2 * α) - 1 / 2) / (Real.sqrt Real.pi * (q - p))) := by
  intro p q
  have hγ : 0 < alpGamma α k s := alpGamma_pos hα hs
  rcases hτ.eq_or_lt with rfl | hατ
  · have hexp : α / (2 * α) - 1 / 2 = 0 := by
      field_simp [hα.ne']
      ring
    rw [hexp, Real.rpow_zero, mul_one]
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans_lt
      (ENNReal.one_lt_ofReal.mpr (alp_two_div_sqrt_pi_gt_one hγ))
  · rw [alp1Projection_eq_bind_fromRounded]
    refine toOuterMeasure_bind_lt_of_forall_lt _ (piFintype_stochasticRound_support_finite x α)
      _ _ fun y hy => ?_
    have hmem := (Probability.PMF.mem_support_piFintype_iff _ _).mp hy
    have hyi0 : 0 ≤ y i := nonneg_of_mem_support_stochasticRound (div_nonneg (hx0 i) hα.le) (hmem i)
    have hyim : y i ≤ (m : ℤ) := le_of_mem_support_stochasticRound
      ((div_le_iff₀ hα).mpr (hxiβ.trans hβm)) (hmem i)
    have hysp := mem_support_piFintype_stochasticRound_sparse hsparse hy
    have hround : |x i - (y i : ℝ) * α| < α := by
      have h1 : |x i / α - (y i : ℝ)| < 1 := by
        rw [abs_sub_comm]
        exact abs_sub_lt_one_of_mem_support_stochasticRound (x i / α) (hmem i)
      rw [show x i - (y i : ℝ) * α = (x i / α - (y i : ℝ)) * α by field_simp [hα.ne'],
        abs_mul, abs_of_pos hα]
      nlinarith
    have hsub :
        {r : (Fin m → Seed) × (Fin s × Fin m → Bool) |
          τ ≤ |x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i|} ⊆
        {r | (τ - α) / α ≤ |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|} := by
      intro r hr
      change (τ - α) / α ≤ |(y i : ℝ) - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i|
      have htri := abs_sub_le (x i) ((y i : ℝ) * α)
        (alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i * α)
      rw [← sub_mul, abs_mul, abs_of_pos hα] at htri
      rw [div_le_iff₀ hα]
      have hr' : τ ≤ |x i - alp1IntegerEstimate r.2 (fun b => hash (r.1 b)) i * α| := hr
      linarith
    have hexp : (τ - α) / α / 2 = τ / (2 * α) - 1 / 2 := by field_simp [hα.ne']
    exact ((alp1FromRounded hα seed hash y).toOuterMeasure.mono hsub).trans_lt
      (hexp ▸ alp1IntegerEstimate_tail_lt hα hs seed hash hhash hysp i hyi0 hyim
        (div_pos (sub_pos.mpr hατ) hα))

/-- **High-probability error bound for `ALP1-estimator`** [AumullerLebedaPagh2021, Lemma 4.11,
Part 2]: for any `0 < ψ`, letting `γ = alpGamma α k s`, `p = 1 / (γ + 2)`, and `q = 1 - p`,
`|x i - ALP1-estimator| < (1 + 2 * log (2 / (ψ * √π * (q - p))) / log (1 / (4 p q))) * α` with
probability strictly greater than `1 - ψ`. -/
theorem alp1Estimator_high_prob {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α β : ℝ}
    (hα : 0 < α) (hs : 2 * k < s) (hβm : β ≤ (m : ℝ) * α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k)
    (i : ι) (hxiβ : x i ≤ β) {ψ : ℝ} (hψ : 0 < ψ) :
    let p : ℝ := 1 / (alpGamma α k s + 2)
    let q : ℝ := 1 - p
    (alp1Projection hα seed hash x).toOuterMeasure
        {r | (1 + 2 * Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) /
          Real.log (1 / (4 * p * q))) * α ≤
            |x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i|} <
      ENNReal.ofReal ψ := by
  intro p q
  have hγ : 0 < alpGamma α k s := alpGamma_pos hα hs
  have hp0 : 0 < p := div_pos zero_lt_one (by linarith)
  have hp1 : p < 1 / 2 := (div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith)
  have hqp : 0 < q - p := by
    dsimp only [q]
    linarith
  by_cases hbig : 1 < 2 / (ψ * Real.sqrt Real.pi * (q - p))
  · have h4pq0 : 0 < 4 * p * q := by
      dsimp only [q]
      nlinarith
    have h4pq1 : 4 * p * q < 1 := by
      dsimp only [q]
      nlinarith [sq_pos_of_pos hqp]
    set τ₀ : ℝ := 2 * Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) /
      Real.log (1 / (4 * p * q))
    have hτ₀ : 0 < τ₀ :=
      div_pos (mul_pos two_pos (Real.log_pos hbig)) (Real.log_pos (one_lt_div h4pq0 |>.mpr h4pq1))
    have hαle : α ≤ (1 + τ₀) * α := by nlinarith
    have hexp : (1 + τ₀) * α / (2 * α) - 1 / 2 = τ₀ / 2 := by
      field_simp [hα.ne']
      ring
    have htail := alp1Estimator_tail_lt hα hs hβm seed hash hhash hx0 hsparse i hxiβ hαle
    have heval := alp_quantile_eval hp0 hp1 hψ
    dsimp only [p, q, τ₀] at hexp heval htail ⊢
    rw [hexp, heval] at htail
    exact htail
  · have hgt1 : 1 < 2 / (Real.sqrt Real.pi * (q - p)) := alp_two_div_sqrt_pi_gt_one hγ
    have hψgt : 1 < ψ := by
      have hden : 0 < ψ * Real.sqrt Real.pi * (q - p) := by positivity
      have hle : 2 ≤ ψ * Real.sqrt Real.pi * (q - p) := by
        have := not_lt.mp hbig
        rwa [div_le_one hden] at this
      have h2 : Real.sqrt Real.pi * (q - p) < 2 :=
        (one_lt_div (by positivity : 0 < Real.sqrt Real.pi * (q - p))).mp hgt1
      nlinarith
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans_lt (ENNReal.one_lt_ofReal.mpr hψgt)

/-- **Expected per-entry error of `ALP-estimator`** [AumullerLebedaPagh2021, Lemma 4.14,
expected-error bound]: for `k`-sparse nonnegative `x`, `0 < α`, `0 < ε`, `β * ε ≤ m * α`,
`2 * k < s`, and independent two-universal seeds,
`E[|x i - ALP-estimator|] ≤ max 0 (x i - β) + (1/2 + (4 α + 4)/α^2 + (4 γ + 4)/γ^2) * (α / ε)`. -/
theorem alpEstimator_expected_err_le {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α β ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hs : 2 * k < s) (hβm : β * ε ≤ (m : ℝ) * α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k) (i : ι) :
    ∑' p, ((alpProjection hα ε seed hash x) p).toReal *
        |x i - alpEstimator α ε p.2 (fun b => hash (p.1 b)) i| ≤
      max 0 (x i - β) +
        (1 / 2 + (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) *
          (α / ε) := by
  have hxsp : (Finset.univ.filter fun j => ε * x j ≠ 0).card ≤ k := by
    refine (Finset.card_le_card fun j hj => ?_).trans hsparse
    have hne : ε * x j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hne (by simp [h])⟩
  have hscaled := alp1Estimator_expected_err_le hα hs (β := β * ε) hβm seed hash hhash
    (fun j => mul_nonneg hε.le (hx0 j)) hxsp i
  have htsum_eq :
      ∑' p, ((alpProjection hα ε seed hash x) p).toReal *
          |x i - alpEstimator α ε p.2 (fun b => hash (p.1 b)) i| =
        (∑' p, ((alp1Projection hα seed hash fun j => ε * x j) p).toReal *
          |ε * x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i|) / ε := by
    rw [alpProjection, ← tsum_div_const]
    refine tsum_congr fun p => ?_
    rw [alpEstimator, mul_div_assoc]
    congr 1
    rw [show x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i / ε =
        (ε * x i - alp1Estimator α p.2 (fun b => hash (p.1 b)) i) / ε by field_simp [hε.ne'],
      abs_div, abs_of_pos hε]
  rw [htsum_eq]
  have hdiv := div_le_div_of_nonneg_right hscaled hε.le
  have hrhs :
      (max 0 (ε * x i - β * ε) +
        (1 / 2 + (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) * α) / ε =
      max 0 (x i - β) +
        (1 / 2 + (4 * α + 4) / α ^ 2 + (4 * alpGamma α k s + 4) / (alpGamma α k s) ^ 2) *
          (α / ε) := by
    have hmax_eq : max 0 (ε * x i - β * ε) / ε = max 0 (x i - β) := by
      rw [show max (0 : ℝ) (ε * x i - β * ε) = max (ε * 0) (ε * (x i - β)) by
            rw [mul_zero, mul_sub, mul_comm β ε],
        ← mul_max_of_nonneg _ _ hε.le, mul_div_cancel_left₀ _ hε.ne']
    rw [add_div, hmax_eq, mul_div_assoc]
  exact hdiv.trans_eq hrhs

/-- **Tail bound for `ALP-estimator`** [AumullerLebedaPagh2021, Lemma 4.15, Part 1]: for `k`-sparse
nonnegative `x` with `x i ≤ β`, `0 < α`, `0 < ε`, `β * ε ≤ m * α`, `2 * k < s`, two-universal
seeds, and `α / ε ≤ τ`, letting `γ = alpGamma α k s`, `p = 1 / (γ + 2)`, and `q = 1 - p`,
`Pr[|x i - ALP-estimator| ≥ τ] < 2 * (4 p q)^(τ ε / (2 α) - 1 / 2) / (√π (q - p))`. -/
theorem alpEstimator_tail_lt {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α β ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hs : 2 * k < s) (hβm : β * ε ≤ (m : ℝ) * α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k)
    (i : ι) (hxiβ : x i ≤ β) {τ : ℝ} (hτ : α / ε ≤ τ) :
    let p : ℝ := 1 / (alpGamma α k s + 2)
    let q : ℝ := 1 - p
    (alpProjection hα ε seed hash x).toOuterMeasure
        {r | τ ≤ |x i - alpEstimator α ε r.2 (fun b => hash (r.1 b)) i|} <
      ENNReal.ofReal
        (2 * (4 * p * q) ^ (τ * ε / (2 * α) - 1 / 2) / (Real.sqrt Real.pi * (q - p))) := by
  have hxsp : (Finset.univ.filter fun j => ε * x j ≠ 0).card ≤ k := by
    refine (Finset.card_le_card fun j hj => ?_).trans hsparse
    have hne : ε * x j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hne (by simp [h])⟩
  have hset :
      {r : (Fin m → Seed) × (Fin s × Fin m → Bool) |
        τ ≤ |x i - alpEstimator α ε r.2 (fun b => hash (r.1 b)) i|} =
      {r | τ * ε ≤ |ε * x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i|} := by
    ext r
    simp only [Set.mem_ofPred_eq, alpEstimator]
    rw [show x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i / ε =
        (ε * x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i) / ε by field_simp [hε.ne'],
      abs_div, abs_of_pos hε, le_div_iff₀ hε]
  rw [alpProjection, hset]
  exact alp1Estimator_tail_lt hα hs (β := β * ε) hβm seed hash hhash
    (fun j => mul_nonneg hε.le (hx0 j)) hxsp i (by nlinarith) ((div_le_iff₀ hε).mp hτ)

/-- **High-probability error bound for `ALP-estimator`** [AumullerLebedaPagh2021, Lemma 4.15,
Part 2]: for any `0 < ψ`, letting `γ = alpGamma α k s`, `p = 1 / (γ + 2)`, and `q = 1 - p`,
`|x i - ALP-estimator| < (1 + 2 * log (2 / (ψ * √π * (q - p))) / log (1 / (4 p q))) * (α / ε)`
with probability strictly greater than `1 - ψ`. -/
theorem alpEstimator_high_prob {ι Seed : Type*} [Fintype ι] {s m k : ℕ} {α β ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hs : 2 * k < s) (hβm : β * ε ≤ (m : ℝ) * α)
    (seed : Fin m → PMF Seed) (hash : Seed → ι → Fin s)
    (hhash : ∀ b : Fin m, Probability.IsTwoUniversal (seed b) hash)
    {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hsparse : (Finset.univ.filter fun j => x j ≠ 0).card ≤ k)
    (i : ι) (hxiβ : x i ≤ β) {ψ : ℝ} (hψ : 0 < ψ) :
    let p : ℝ := 1 / (alpGamma α k s + 2)
    let q : ℝ := 1 - p
    (alpProjection hα ε seed hash x).toOuterMeasure
        {r | (1 + 2 * Real.log (2 / (ψ * Real.sqrt Real.pi * (q - p))) /
          Real.log (1 / (4 * p * q))) * (α / ε) ≤
            |x i - alpEstimator α ε r.2 (fun b => hash (r.1 b)) i|} <
      ENNReal.ofReal ψ := by
  have hxsp : (Finset.univ.filter fun j => ε * x j ≠ 0).card ≤ k := by
    refine (Finset.card_le_card fun j hj => ?_).trans hsparse
    have hne : ε * x j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => hne (by simp [h])⟩
  have hset :
      {r : (Fin m → Seed) × (Fin s × Fin m → Bool) |
        (1 + 2 * Real.log (2 / (ψ * Real.sqrt Real.pi *
          ((1 - 1 / (alpGamma α k s + 2)) - 1 / (alpGamma α k s + 2)))) /
          Real.log (1 / (4 * (1 / (alpGamma α k s + 2)) * (1 - 1 / (alpGamma α k s + 2))))) *
          (α / ε) ≤ |x i - alpEstimator α ε r.2 (fun b => hash (r.1 b)) i|} =
      {r | (1 + 2 * Real.log (2 / (ψ * Real.sqrt Real.pi *
          ((1 - 1 / (alpGamma α k s + 2)) - 1 / (alpGamma α k s + 2)))) /
          Real.log (1 / (4 * (1 / (alpGamma α k s + 2)) * (1 - 1 / (alpGamma α k s + 2))))) * α ≤
            |ε * x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i|} := by
    ext r
    simp only [Set.mem_ofPred_eq, alpEstimator]
    rw [show x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i / ε =
        (ε * x i - alp1Estimator α r.2 (fun b => hash (r.1 b)) i) / ε by field_simp [hε.ne'],
      abs_div, abs_of_pos hε, ← mul_div_assoc, div_le_div_iff_of_pos_right hε]
  intro p q
  dsimp only [p, q]
  rw [alpProjection, hset]
  exact alp1Estimator_high_prob hα hs (β := β * ε) hβm seed hash hhash
    (fun j => mul_nonneg hε.le (hx0 j)) hxsp i (by nlinarith) hψ

end Utility

/-! ### Section 5: Non-vacuous and boundary witnesses -/

section Witnesses

/-- The uniform family of all functions `ι → Fin s` is two-universal whenever `0 < s`. -/
private theorem isTwoUniversal_uniform_all_functions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} [NeZero s] :
    Probability.IsTwoUniversal (Probability.PMF.uniformOfFintype (ι → Fin s)) (fun f i => f i) := by
  rw [Probability.isTwoUniversal_uniformOfFintype_iff]
  intro x y hxy
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Finset.univ.filter fun f : ι → Fin s => f x = f y).card * s =
      Fintype.card (ι → Fin s) := by
    have hbij : (Finset.univ.filter fun f : ι → Fin s => f x = f y).card =
        Fintype.card ({j : ι // j ≠ y} → Fin s) := by
      refine Finset.card_bij (fun f _ j => f j.val) (fun _ _ => Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ hEq => funext fun j => by
          by_cases hj : j = y
          · subst hj
            rw [← (Finset.mem_filter.mp hf₁).2, ← (Finset.mem_filter.mp hf₂).2]
            exact congrFun hEq ⟨x, hxy⟩
          · exact congrFun hEq ⟨j, hj⟩)
        (fun g _ => ⟨fun j => if h : j = y then g ⟨x, hxy⟩ else g ⟨j, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxy]⟩,
          funext fun j => by simp [j.property]⟩)
    have hsub1 : Fintype.card {j : ι // j = y} = 1 := Fintype.card_unique
    rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      hsub1]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨y⟩
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hsum : (∑ f : ι → Fin s, if f x = f y then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun f : ι → Fin s => f x = f y).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hgoal_sum :
      ((Finset.univ.filter fun f : ι → Fin s => f x = f y).card : ℝ) /
          (Fintype.card (ι → Fin s) : ℝ) ≤ (Fintype.card (Fin s) : ℝ)⁻¹ := by
    rw [Fintype.card_fin]
    have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
    have hc0 : (0 : ℝ) < (Fintype.card (ι → Fin s) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hc0, inv_mul_eq_div, le_div_iff₀ hs0]
    exact_mod_cast hcard.le
  convert hgoal_sum using 2
  convert hsum using 2
  split_ifs <;> rfl

/-- Concrete non-vacuous witness: `ι = Fin 4`, `k = 1`, `s = 3`, `m = 4`, `α = 2`, `ε = 1 / 2`,
`β = 4`, uniform full function family as two-universal hash, checking pure DP, OpenDP
`alpHistogramMeasurement` and `alpQueryMeasurement`, expected error, a strictly non-trivial tail
bound (`τ = 200`), and the high-probability quantile bound (`ψ = 1 / 10`) simultaneously. -/
private example :
    let seed : Fin 4 → PMF (Fin 4 → Fin 3) :=
      fun _ => Probability.PMF.uniformOfFintype (Fin 4 → Fin 3)
    let hash : (Fin 4 → Fin 3) → Fin 4 → Fin 3 := fun f i => f i
    let x : Fin 4 → ℝ := fun j => if j = 0 then 3 else 0
    let hα : (0 : ℝ) < 2 := by norm_num
    let hε : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let p_γ : ℝ := 1 / (alpGamma 2 1 3 + 2)
    let q_γ : ℝ := 1 - p_γ
    DifferentiallyPrivate
        (fun a b : {v : Fin 4 → ℝ // ∀ j, 0 ≤ v j} => ∑ j, |a.val j - b.val j| ≤ 1)
        (fun a => alpProjection hα (1 / 2) seed hash a.val) (1 / 2) 0 ∧
      ((alpHistogramMeasurement hα hε seed hash).privacyMap 1 = (1 / 2 : ℝ)) ∧
      ((alpQueryMeasurement hα hε seed hash 0).privacyMap 1 = (1 / 2 : ℝ)) ∧
      (∑' p, ((alpProjection hα (1 / 2) seed hash x) p).toReal *
          |x 0 - alpEstimator 2 (1 / 2) p.2 (fun b => hash (p.1 b)) 0| ≤
        max 0 (x 0 - 4) +
          (1 / 2 + (4 * (2 : ℝ) + 4) / (2 : ℝ) ^ 2 +
            (4 * alpGamma 2 1 3 + 4) / (alpGamma 2 1 3) ^ 2) * (2 / (1 / 2))) ∧
      ((alpProjection hα (1 / 2) seed hash x).toOuterMeasure
          {r | 200 ≤ |x 0 - alpEstimator 2 (1 / 2) r.2 (fun b => hash (r.1 b)) 0|} <
        ENNReal.ofReal
          (2 * (4 * p_γ * q_γ) ^ (200 * (1 / 2) / (2 * (2 : ℝ)) - 1 / 2) /
            (Real.sqrt Real.pi * (q_γ - p_γ)))) ∧
      ((alpProjection hα (1 / 2) seed hash x).toOuterMeasure
          {r | (1 + 2 * Real.log (2 / ((1 / 10 : ℝ) * Real.sqrt Real.pi * (q_γ - p_γ))) /
              Real.log (1 / (4 * p_γ * q_γ))) * (2 / (1 / 2)) ≤
            |x 0 - alpEstimator 2 (1 / 2) r.2 (fun b => hash (r.1 b)) 0|} <
        ENNReal.ofReal (1 / 10 : ℝ)) := by
  intro seed hash x hα hε p_γ q_γ
  have hεp : (0 : ℝ) < 1 / 2 := by norm_num
  have hhash : ∀ b : Fin 4, Probability.IsTwoUniversal (seed b) hash :=
    fun _ => isTwoUniversal_uniform_all_functions
  have hx0 : ∀ j : Fin 4, 0 ≤ x j := fun j => by
    dsimp only [x]
    split_ifs <;> norm_num
  have hsp : (Finset.univ.filter fun j : Fin 4 => x j ≠ 0).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun j : Fin 4 => x j ≠ 0) ⊆ {0} := by
      intro j hj
      have hne : x j ≠ 0 := (Finset.mem_filter.mp hj).2
      dsimp only [x] at hne
      split_ifs at hne with h
      · exact Finset.mem_singleton.mpr h
      · exact (hne rfl).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  have hx0_le : x 0 ≤ 4 := by
    dsimp only [x]
    norm_num
  exact ⟨differentiallyPrivate_alpProjection hα hε seed hash,
    by simp [alpHistogramMeasurement, alpProjectionMeasurement, Measurement.compTransformation],
    by simp [alpQueryMeasurement, alpProjectionMeasurement, Measurement.postProcess],
    alpEstimator_expected_err_le hα hεp (by omega : 2 * 1 < 3) (β := 4) (by norm_num)
      seed hash hhash hx0 hsp 0,
    alpEstimator_tail_lt hα hεp (by omega : 2 * 1 < 3) (β := 4) (by norm_num)
      seed hash hhash hx0 hsp 0 hx0_le (by norm_num),
    alpEstimator_high_prob hα hεp (by omega : 2 * 1 < 3) (β := 4) (by norm_num)
      seed hash hhash hx0 hsp 0 hx0_le (by norm_num)⟩

/-- Boundary witness: exact rounding error `1 / 2` at `r = 1 / 2` and `0` at integer `r = 3`,
together with an empty-column (`s = 1, m = 0`) `alpProjection` privacy instance. -/
private example :
    (∑' k : ℤ, (stochasticRound (1 / 2 : ℝ) k).toReal * |(1 / 2 : ℝ) - (k : ℝ)| = 1 / 2) ∧
    (∑' k : ℤ, (stochasticRound (3 : ℝ) k).toReal * |(3 : ℝ) - (k : ℝ)| = 0) ∧
    DifferentiallyPrivate
      (fun a b : {v : Fin 2 → ℝ // ∀ j, 0 ≤ v j} => ∑ j, |a.val j - b.val j| ≤ 1)
      (fun a => alpProjection (s := 1) (m := 0) (by norm_num : (0 : ℝ) < 1) 1
        (fun b => b.elim0) (fun (f : Fin 2 → Fin 1) i => f i) a.val) 1 0 := by
  refine ⟨?_, ?_, differentiallyPrivate_alpProjection (by norm_num) zero_le_one _ _⟩
  · rw [stochasticRound_expected_abs_err]
    have h : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [h]
    norm_num
  · rw [stochasticRound_expected_abs_err]
    have h : Int.fract (3 : ℝ) = 0 := by exact_mod_cast Int.fract_natCast (R := ℝ) 3
    rw [h]
    norm_num

end Witnesses

end Cslib.Privacy
