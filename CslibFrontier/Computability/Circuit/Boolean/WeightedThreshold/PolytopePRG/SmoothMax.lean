/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Calculus.LipschitzSmoothing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CCK13 Smooth-Max, Dimension-Free Third-Derivative Tensor, and `C³` Step Smoothing

Formalizes the Chernozhukov–Chetverikov–Kato smooth-max function
`smax β u = β⁻¹ * log (∑ j, exp (β * u j))` ([ChernozhukovChetverikovKato2013, Lemma A.2]), its
exact third partial derivative tensor `d3Smax` (`hasDerivAt_smax_line_d3Smax`) with dimension-free
`ℓ¹` bound `∑ j, ∑ k, ∑ l, |d3Smax β u j k l| ≤ 6 * β ^ 2` (`sum_abs_d3Smax_le`), and its
composition with a `C³` 3-fold moving-average step smoothing `smoothStep3`
(`abs_stepSmoothing_smax_add_sub_taylor_le`).

## References

* [V. Chernozhukov, D. Chetverikov, K. Kato, *Gaussian Approximations and Multiplier Bootstrap for
  Maxima of Sums of High-Dimensional Random Vectors*][ChernozhukovChetverikovKato2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset Real
open scoped BigOperators

section SmoothMax

/-- The CCK13 smooth-max `smax β u = β⁻¹ * log (∑ j, exp (β * u j))` on `Fin m → ℝ`. -/
@[expose] noncomputable def smax {m : ℕ} (β : ℝ) (u : Fin m → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j : Fin m, Real.exp (β * u j))

/-- The softmax probability distribution `p_j = exp (β * u j) / ∑ k, exp (β * u k)`. -/
@[expose] noncomputable def softmax {m : ℕ} (β : ℝ) (u : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (β * u j) / ∑ k : Fin m, Real.exp (β * u k)

/-- Exact third partial derivative tensor `∂_j ∂_k ∂_l smax β u`
([ChernozhukovChetverikovKato2013, Lemma A.2]). -/
@[expose] noncomputable def d3Smax {m : ℕ} (β : ℝ) (u : Fin m → ℝ) (j k l : Fin m) : ℝ :=
  let p := softmax β u
  let δ (a b : Fin m) : ℝ := if a = b then 1 else 0
  β ^ 2 * (p j * δ j k * δ j l - p j * p l * δ j k - p j * p k * δ j l -
    p j * p k * δ k l + 2 * p j * p k * p l)

private theorem sum_exp_pos {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) :
    0 < ∑ j : Fin m, Real.exp (β * u j) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, mem_univ _⟩

/-- Continuity of `smax β` on `Fin m → ℝ` for `m > 0`. -/
theorem continuous_smax {m : ℕ} (hm : 0 < m) (β : ℝ) :
    Continuous (smax β : (Fin m → ℝ) → ℝ) := by
  unfold smax
  exact continuous_const.mul (Continuous.log (by fun_prop) fun x => (sum_exp_pos hm β x).ne')

theorem softmax_pos {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) (j : Fin m) :
    0 < softmax β u j :=
  div_pos (Real.exp_pos _) (sum_exp_pos hm β u)

theorem softmax_nonneg {m : ℕ} (β : ℝ) (u : Fin m → ℝ) (j : Fin m) :
    0 ≤ softmax β u j :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem sum_softmax {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) :
    ∑ j : Fin m, softmax β u j = 1 := by
  unfold softmax
  rw [← sum_div, div_self (sum_exp_pos hm β u).ne']

/-- Lower sandwich of `smax`: every coordinate `u j` is at most `smax β u` when `β > 0`. -/
theorem le_smax {m : ℕ} {β : ℝ} (hβ : 0 < β) (u : Fin m → ℝ) (j : Fin m) :
    u j ≤ smax β u := by
  unfold smax
  rw [← div_eq_inv_mul, le_div_iff₀ hβ]
  have hle : Real.exp (β * u j) ≤ ∑ k : Fin m, Real.exp (β * u k) :=
    single_le_sum (f := fun k : Fin m => Real.exp (β * u k))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ j)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  linarith

/-- Upper sandwich of `smax`: `smax β u ≤ sup' u + log m / β` when `m > 0` and `β > 0`. -/
theorem smax_le_sup'_add {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β) (u : Fin m → ℝ) :
    smax β u ≤ univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ u + Real.log m / β := by
  set M := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ u
  have hsum_le : ∑ j : Fin m, Real.exp (β * u j) ≤ (m : ℝ) * Real.exp (β * M) := by
    calc ∑ j : Fin m, Real.exp (β * u j)
        ≤ ∑ _j : Fin m, Real.exp (β * M) := sum_le_sum fun j _ => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_sup' u (mem_univ j)) hβ.le)
      _ = (m : ℝ) * Real.exp (β * M) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog := Real.log_le_log (sum_exp_pos hm β u) hsum_le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Real.log_mul hm_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold smax
  rw [← div_eq_inv_mul, div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
  linarith

/-- **Dimension-free CCK13 `ℓ¹` bound on the third-derivative tensor of smooth-max**
([ChernozhukovChetverikovKato2013, Lemma A.2]): for every `m > 0`, `β : ℝ`, and `u : Fin m → ℝ`,
`∑ j, ∑ k, ∑ l, |d3Smax β u j k l| ≤ 6 * β ^ 2`, completely independent of the dimension `m`. -/
theorem sum_abs_d3Smax_le {m : ℕ} (hm : 0 < m) (β : ℝ) (u : Fin m → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, |d3Smax β u j k l| ≤ 6 * β ^ 2 := by
  set p := softmax β u
  have hp_nn : ∀ j, 0 ≤ p j := softmax_nonneg β u
  have hp_sum : ∑ j : Fin m, p j = 1 := sum_softmax hm β u
  let δ (a b : Fin m) : ℝ := if a = b then 1 else 0
  have hδ_nn (a b : Fin m) : 0 ≤ δ a b := by dsimp only [δ]; split_ifs <;> norm_num
  have hpt (j k l : Fin m) :
      |d3Smax β u j k l| ≤ β ^ 2 * (p j * δ j k * δ j l + p j * p l * δ j k +
        p j * p k * δ j l + p j * p k * δ k l + 2 * p j * p k * p l) := by
    unfold d3Smax
    dsimp only
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    have ht1 : 0 ≤ p j * δ j k * δ j l := mul_nonneg (mul_nonneg (hp_nn j) (hδ_nn j k)) (hδ_nn j l)
    have ht2 : 0 ≤ p j * p l * δ j k := mul_nonneg (mul_nonneg (hp_nn j) (hp_nn l)) (hδ_nn j k)
    have ht3 : 0 ≤ p j * p k * δ j l := mul_nonneg (mul_nonneg (hp_nn j) (hp_nn k)) (hδ_nn j l)
    have ht4 : 0 ≤ p j * p k * δ k l := mul_nonneg (mul_nonneg (hp_nn j) (hp_nn k)) (hδ_nn k l)
    have ht5 : 0 ≤ 2 * p j * p k * p l := by
      have := hp_nn j; have := hp_nn k; have := hp_nn l; positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_δ1 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, p j * δ j k * δ j l = 1 := by
    have h1 (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m, p j * δ j k * δ j l = p j := by
      have h2 (k : Fin m) : ∑ l : Fin m, p j * δ j k * δ j l = p j * δ j k := by
        simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [h2]
      simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [h1, hp_sum]
  have hsum_δ2 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, p j * p l * δ j k = 1 := by
    have h1 (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m, p j * p l * δ j k = p j := by
      rw [sum_comm]
      have h2 (l : Fin m) : ∑ k : Fin m, p j * p l * δ j k = p j * p l := by
        simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [h2, ← mul_sum, hp_sum, mul_one]
    simp only [h1, hp_sum]
  have hsum_δ3 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, p j * p k * δ j l = 1 := by
    have h1 (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m, p j * p k * δ j l = p j := by
      have h2 (k : Fin m) : ∑ l : Fin m, p j * p k * δ j l = p j * p k := by
        simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [h2, ← mul_sum, hp_sum, mul_one]
    simp only [h1, hp_sum]
  have hsum_δ4 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, p j * p k * δ k l = 1 := by
    have h1 (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m, p j * p k * δ k l = p j := by
      have h2 (k : Fin m) : ∑ l : Fin m, p j * p k * δ k l = p j * p k := by
        simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [h2, ← mul_sum, hp_sum, mul_one]
    simp only [h1, hp_sum]
  have hsum_δ5 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, 2 * p j * p k * p l = 2 := by
    simp only [← mul_sum, hp_sum, mul_one]
  calc ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, |d3Smax β u j k l|
      ≤ ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, β ^ 2 * (p j * δ j k * δ j l + p j * p l * δ j k +
          p j * p k * δ j l + p j * p k * δ k l + 2 * p j * p k * p l) :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => hpt j k l
    _ = β ^ 2 * ((∑ j, ∑ k, ∑ l, p j * δ j k * δ j l) + (∑ j, ∑ k, ∑ l, p j * p l * δ j k) +
          (∑ j, ∑ k, ∑ l, p j * p k * δ j l) + (∑ j, ∑ k, ∑ l, p j * p k * δ k l) +
          (∑ j, ∑ k, ∑ l, 2 * p j * p k * p l)) := by
        simp only [← mul_sum, sum_add_distrib]
    _ = 6 * β ^ 2 := by rw [hsum_δ1, hsum_δ2, hsum_δ3, hsum_δ4, hsum_δ5]; ring

/-- Contraction identity: contracting `d3Smax β u` with `(v, v, v)` equals the third central
softmax moment `β ^ 2 * ∑ j, p j * (v j - ∑ k, p k * v k) ^ 3`. -/
theorem sum_d3Smax_mul_eq {m : ℕ} (hm : 0 < m) (β : ℝ) (u v : Fin m → ℝ) :
    ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, d3Smax β u j k l * v j * v k * v l =
      β ^ 2 * ∑ j : Fin m, softmax β u j * (v j - ∑ k : Fin m, softmax β u k * v k) ^ 3 := by
  set p := softmax β u
  have hp_sum : ∑ j : Fin m, p j = 1 := sum_softmax hm β u
  set μ₁ := ∑ k : Fin m, p k * v k
  set μ₂ := ∑ k : Fin m, p k * v k ^ 2
  set μ₃ := ∑ k : Fin m, p k * v k ^ 3
  let δ (a b : Fin m) : ℝ := if a = b then 1 else 0
  have h1 :
      ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (p j * δ j k * δ j l) * v j * v k * v l = μ₃ := by
    have ha (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m,
        (p j * δ j k * δ j l) * v j * v k * v l = p j * v j ^ 3 := by
      have hb (k : Fin m) : ∑ l : Fin m, (p j * δ j k * δ j l) * v j * v k * v l =
          p j * δ j k * v j * v k * v j := by
        have hrew (l : Fin m) : (p j * δ j k * δ j l) * v j * v k * v l =
            if j = l then p j * δ j k * v j * v k * v l else 0 := by
          dsimp only [δ]; split_ifs <;> ring
        simp only [hrew, sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [hb]
      have hrew2 (k : Fin m) : p j * δ j k * v j * v k * v j =
          if j = k then p j * v j * v k * v j else 0 := by
        dsimp only [δ]; split_ifs <;> ring
      simp only [hrew2, sum_ite_eq, mem_univ, ↓reduceIte]; ring
    simp only [ha, μ₃]
  have h2 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (p j * p l * δ j k) * v j * v k * v l =
      μ₂ * μ₁ := by
    have ha (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m,
        (p j * p l * δ j k) * v j * v k * v l = p j * v j ^ 2 * μ₁ := by
      rw [sum_comm]
      have hb (l : Fin m) : ∑ k : Fin m, (p j * p l * δ j k) * v j * v k * v l =
          p j * v j ^ 2 * (p l * v l) := by
        have hrew (k : Fin m) : (p j * p l * δ j k) * v j * v k * v l =
            if j = k then p j * p l * v j * v k * v l else 0 := by
          dsimp only [δ]; split_ifs <;> ring
        simp only [hrew, sum_ite_eq, mem_univ, ↓reduceIte]; ring
      simp only [hb, ← mul_sum, μ₁]
    simp only [ha, ← sum_mul, μ₂]
  have h3 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (p j * p k * δ j l) * v j * v k * v l =
      μ₂ * μ₁ := by
    refine (sum_congr rfl fun j _ => ?_).trans h2
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h4 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (p j * p k * δ k l) * v j * v k * v l =
      μ₁ * μ₂ := by
    rw [sum_comm]
    have hsw : ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m, (p j * p k * δ k l) * v j * v k * v l =
        ∑ k : Fin m, ∑ l : Fin m, ∑ j : Fin m, (p k * p j * δ k l) * v k * v l * v j :=
      sum_congr rfl fun k _ => by
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    rw [hsw, h2, mul_comm]
  have h5 : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, (2 * p j * p k * p l) * v j * v k * v l =
      2 * μ₁ ^ 3 := by
    have ha (j : Fin m) : ∑ k : Fin m, ∑ l : Fin m,
        (2 * p j * p k * p l) * v j * v k * v l = 2 * (p j * v j) * μ₁ * μ₁ := by
      have hb (k : Fin m) : ∑ l : Fin m, (2 * p j * p k * p l) * v j * v k * v l =
          2 * (p j * v j) * (p k * v k) * μ₁ := by
        have hrew (l : Fin m) : (2 * p j * p k * p l) * v j * v k * v l =
            (2 * (p j * v j) * (p k * v k)) * (p l * v l) := by ring
        simp only [hrew, ← mul_sum, μ₁]
      simp only [hb, ← sum_mul, ← mul_sum, μ₁]
    simp only [ha, ← sum_mul]
    have hrew : ∑ j : Fin m, 2 * (p j * v j) = 2 * μ₁ := by rw [← mul_sum]
    rw [hrew]; ring
  have hrew_all (j k l : Fin m) :
      d3Smax β u j k l * v j * v k * v l =
        β ^ 2 * ((p j * δ j k * δ j l) * v j * v k * v l -
          (p j * p l * δ j k) * v j * v k * v l -
          (p j * p k * δ j l) * v j * v k * v l -
          (p j * p k * δ k l) * v j * v k * v l +
          (2 * p j * p k * p l) * v j * v k * v l) := by
    unfold d3Smax; dsimp only [p, δ]; ring
  have hlhs : ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, d3Smax β u j k l * v j * v k * v l =
      β ^ 2 * (μ₃ - 3 * μ₂ * μ₁ + 2 * μ₁ ^ 3) := by
    simp only [hrew_all, ← mul_sum, sum_add_distrib, sum_sub_distrib, h1, h2, h3, h4, h5]
    ring
  have hrhs : ∑ j : Fin m, p j * (v j - μ₁) ^ 3 = μ₃ - 3 * μ₂ * μ₁ + 2 * μ₁ ^ 3 := by
    have hcube (j : Fin m) :
        p j * (v j - μ₁) ^ 3 =
          p j * v j ^ 3 - 3 * μ₁ * (p j * v j ^ 2) + 3 * μ₁ ^ 2 * (p j * v j) -
            μ₁ ^ 3 * p j := by ring
    simp only [hcube, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp_sum, μ₁, μ₂, μ₃]
    ring
  rw [hlhs, hrhs]

/-- Variance identity for a probability weight `p`: `∑ p_j (v_j - μ₁)² = (∑ p_j v_j²) - μ₁²`. -/
private theorem weighted_var_eq {m : ℕ} (p v : Fin m → ℝ) (hp : ∑ j : Fin m, p j = 1) :
    ∑ j : Fin m, p j * (v j - ∑ k : Fin m, p k * v k) ^ 2 =
      (∑ j : Fin m, p j * v j ^ 2) - (∑ k : Fin m, p k * v k) ^ 2 := by
  set μ₁ := ∑ k : Fin m, p k * v k
  have hrew (j : Fin m) : p j * (v j - μ₁) ^ 2 =
      p j * v j ^ 2 - 2 * μ₁ * (p j * v j) + μ₁ ^ 2 * p j := by ring
  simp only [hrew, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp]
  dsimp only [μ₁]; ring

/-- First directional derivatives of `smax β (u + t • v)` and `softmax β (u + t • v) j`. -/
private theorem hasDerivAt_smax_and_softmax_line {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) :
    let g (t : ℝ) : ℝ := smax β (fun j => u j + t * v j)
    let p (t : ℝ) (j : Fin m) : ℝ := softmax β (fun k => u k + t * v k) j
    let g₁ (t : ℝ) : ℝ := ∑ j : Fin m, p t j * v j
    (∀ t, HasDerivAt g (g₁ t) t) ∧
    (∀ j t, HasDerivAt (fun s => p s j) (β * p t j * (v j - g₁ t)) t) := by
  intro g p g₁
  have hS_pos (t : ℝ) : 0 < ∑ j : Fin m, Real.exp (β * (u j + t * v j)) :=
    sum_exp_pos hm β _
  have hexp_d (j : Fin m) (t : ℝ) :
      HasDerivAt (fun s => Real.exp (β * (u j + s * v j)))
        (Real.exp (β * (u j + t * v j)) * (β * v j)) t := by
    have h1 : HasDerivAt (fun s => u j + s * v j) (v j) t := by
      simpa using (hasDerivAt_id t).mul_const (v j) |>.const_add (u j)
    exact (h1.const_mul β).exp
  have hS_d (t : ℝ) :
      HasDerivAt (fun s => ∑ j : Fin m, Real.exp (β * (u j + s * v j)))
        (β * ∑ j : Fin m, Real.exp (β * (u j + t * v j)) * v j) t := by
    have hs := HasDerivAt.fun_sum (u := univ) fun j _ => hexp_d j t
    convert hs using 1
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hg₁_div (t : ℝ) : g₁ t =
      (∑ k : Fin m, Real.exp (β * (u k + t * v k)) * v k) /
        ∑ k : Fin m, Real.exp (β * (u k + t * v k)) := by
    dsimp only [g₁, p, softmax]
    have hrew (k : Fin m) :
        Real.exp (β * (u k + t * v k)) / (∑ l : Fin m, Real.exp (β * (u l + t * v l))) * v k =
        (Real.exp (β * (u k + t * v k)) * v k) / ∑ l : Fin m, Real.exp (β * (u l + t * v l)) := by
      ring
    simp only [hrew, ← sum_div]
  refine ⟨fun t => ?_, fun j t => ?_⟩
  · refine (((hS_d t).log (hS_pos t).ne').const_mul β⁻¹).congr_deriv ?_
    rw [hg₁_div t]
    field_simp [hβ.ne', (hS_pos t).ne']
  · refine ((hexp_d j t).div (hS_d t) (hS_pos t).ne').congr_deriv ?_
    set S := ∑ k : Fin m, Real.exp (β * (u k + t * v k))
    have hS : S ≠ 0 := (hS_pos t).ne'
    have hg₁_eq : g₁ t = (∑ k : Fin m, Real.exp (β * (u k + t * v k)) * v k) / S := hg₁_div t
    have hp_eq : p t j = Real.exp (β * (u j + t * v j)) / S := rfl
    rw [hp_eq, hg₁_eq]
    change (Real.exp (β * (u j + t * v j)) * (β * v j) * S -
        Real.exp (β * (u j + t * v j)) * (β * ∑ k : Fin m, Real.exp (β * (u k + t * v k)) * v k)) /
        S ^ 2 = _
    field_simp [hS]

/-- 1D directional derivatives of `g(t) = smax β (u + t • v)` up to order 3, together with
`ContDiff ℝ 3 g` and uniform bounds in terms of `M = sup_j |v j|`. -/
private theorem hasDerivAt_smax_line {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) :
    let g (t : ℝ) : ℝ := smax β (fun j => u j + t * v j)
    let p (t : ℝ) (j : Fin m) : ℝ := softmax β (fun k => u k + t * v k) j
    let g₁ (t : ℝ) : ℝ := ∑ j : Fin m, p t j * v j
    let g₂ (t : ℝ) : ℝ := β * ∑ j : Fin m, p t j * (v j - g₁ t) ^ 2
    let g₃ (t : ℝ) : ℝ := β ^ 2 * ∑ j : Fin m, p t j * (v j - g₁ t) ^ 3
    (∀ t, HasDerivAt g (g₁ t) t) ∧
    (∀ t, HasDerivAt g₁ (g₂ t) t) ∧
    (∀ t, HasDerivAt g₂ (g₃ t) t) ∧
    ContDiff ℝ 3 g := by
  intro g p g₁ g₂ g₃
  obtain ⟨hg₁, hp_d⟩ := hasDerivAt_smax_and_softmax_line hm hβ u v
  have hg₂ : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t => by
    have hs := HasDerivAt.fun_sum (u := univ) fun j _ => (hp_d j t).mul_const (v j)
    refine hs.congr_deriv ?_
    have hdiff : ∑ j : Fin m, β * p t j * (v j - g₁ t) * v j =
        β * (∑ j : Fin m, p t j * v j ^ 2 - (g₁ t) ^ 2) := by
      have hrew (j : Fin m) : β * p t j * (v j - g₁ t) * v j =
          β * (p t j * v j ^ 2 - g₁ t * (p t j * v j)) := by ring
      simp only [hrew, ← mul_sum, sum_sub_distrib, ← mul_sum]
      dsimp only [g₁]; ring
    dsimp only [g₂]
    rw [hdiff, weighted_var_eq (p t) v (sum_softmax hm β _)]
  have hg₃ : ∀ t, HasDerivAt g₂ (g₃ t) t := fun t => by
    have hterm (j : Fin m) :
        HasDerivAt (fun s => p s j * (v j - g₁ s) ^ 2)
          (β * p t j * (v j - g₁ t) ^ 3 - 2 * p t j * (v j - g₁ t) * g₂ t) t := by
      have hd2 : HasDerivAt (fun s => (v j - g₁ s) ^ 2)
          (2 * (v j - g₁ t) ^ 1 * (-(g₂ t))) t := by
        simpa using ((hg₂ t).const_sub (v j)).fun_pow 2
      exact ((hp_d j t).mul hd2).congr_deriv (by ring)
    refine ((HasDerivAt.fun_sum (u := univ) fun j _ => hterm j).const_mul β).congr_deriv ?_
    have hzero : ∑ j : Fin m, p t j * (v j - g₁ t) = 0 := by
      have hp_sum : ∑ j : Fin m, p t j = 1 := sum_softmax hm β _
      have hrew (j : Fin m) : p t j * (v j - g₁ t) = p t j * v j - g₁ t * p t j := by ring
      simp only [hrew, sum_sub_distrib, ← mul_sum, hp_sum]
      dsimp only [g₁]; ring
    have hsum_zero : ∑ j : Fin m, 2 * p t j * (v j - g₁ t) * g₂ t = 0 := by
      have hrew (j : Fin m) : 2 * p t j * (v j - g₁ t) * g₂ t =
          (2 * g₂ t) * (p t j * (v j - g₁ t)) := by ring
      simp only [hrew, ← mul_sum, hzero, mul_zero]
    dsimp only [g₃]
    rw [sum_sub_distrib, hsum_zero, sub_zero]
    have hrew2 (j : Fin m) :
        β * p t j * (v j - g₁ t) ^ 3 = β * (p t j * (v j - g₁ t) ^ 3) := by ring
    simp only [hrew2, ← mul_sum]; ring
  have hcont3 : ContDiff ℝ 3 g := by
    have hS_pos (t : ℝ) : 0 < ∑ j : Fin m, Real.exp (β * (u j + t * v j)) := sum_exp_pos hm β _
    have hp_cont (j : Fin m) : Continuous (fun s => p s j) := by
      dsimp only [p, softmax]; fun_prop (disch := intro s; exact (hS_pos s).ne')
    have hg₁_cont : Continuous g₁ := by dsimp only [g₁]; fun_prop
    have hg₃_cont : Continuous g₃ := by dsimp only [g₃]; fun_prop
    have hderiv1 : deriv g = g₁ := funext fun t => (hg₁ t).deriv
    have hderiv2 : deriv g₁ = g₂ := funext fun t => (hg₂ t).deriv
    have hderiv3 : deriv g₂ = g₃ := funext fun t => (hg₃ t).deriv
    have hg₂_c : ContDiff ℝ 1 g₂ :=
      contDiff_one_iff_deriv.2 ⟨fun t => (hg₃ t).differentiableAt, hderiv3.symm ▸ hg₃_cont⟩
    have hg₁_c : ContDiff ℝ (1 + 1 : ℕ) g₁ :=
      (contDiff_succ_iff_deriv (n := (1 : ℕ))).2
        ⟨fun t => (hg₂ t).differentiableAt, by simp, hderiv2.symm ▸ hg₂_c⟩
    exact (contDiff_succ_iff_deriv (n := (2 : ℕ))).2
      ⟨fun t => (hg₁ t).differentiableAt, by simp, hderiv1.symm ▸ hg₁_c⟩
  exact ⟨hg₁, hg₂, hg₃, hcont3⟩

/-- Directional derivatives of `g(t) = smax β (u + t • v)` up to order 3, linking the third
directional derivative directly to the contracted tensor `d3Smax`
([ChernozhukovChetverikovKato2013, Lemma A.2]). -/
theorem hasDerivAt_smax_line_d3Smax {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) :
    let g (t : ℝ) : ℝ := smax β (fun j => u j + t * v j)
    let p (t : ℝ) (j : Fin m) : ℝ := softmax β (fun k => u k + t * v k) j
    let g₁ (t : ℝ) : ℝ := ∑ j : Fin m, p t j * v j
    let g₂ (t : ℝ) : ℝ := β * ∑ j : Fin m, p t j * (v j - g₁ t) ^ 2
    let g₃ (t : ℝ) : ℝ :=
      ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        d3Smax β (fun r => u r + t * v r) j k l * v j * v k * v l
    (∀ t, HasDerivAt g (g₁ t) t) ∧
    (∀ t, HasDerivAt g₁ (g₂ t) t) ∧
    (∀ t, HasDerivAt g₂ (g₃ t) t) ∧
    ContDiff ℝ 3 g := by
  intro g p g₁ g₂ g₃
  obtain ⟨h1, h2, h3, hc3⟩ := hasDerivAt_smax_line hm hβ u v
  refine ⟨h1, h2, fun t => (h3 t).congr_deriv ?_, hc3⟩
  exact (sum_d3Smax_mul_eq hm β (fun r => u r + t * v r) v).symm

/-- Local `C³` 3-fold moving-average step smoothing built from `Real.movingAverage`, giving
explicit `k = 1, 2, 3` derivative bounds directly via
`LipschitzWith.abs_iteratedDeriv_iterate_movingAverage_le`. -/
@[expose] noncomputable def smoothStep3 (u₀ h : ℝ) : ℝ → ℝ :=
  (Real.movingAverage h)^[3] fun s => max 0 (min 1 ((u₀ + 4 * h - s) / h))

private theorem lipschitzWith_ramp3 (u₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    LipschitzWith h⁻¹.toNNReal fun s => max 0 (min 1 ((u₀ + 4 * h - s) / h)) := by
  have haff : LipschitzWith h⁻¹.toNNReal fun s => (u₀ + 4 * h - s) / h :=
    LipschitzWith.of_dist_le_mul fun s s' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hh).le, div_sub_div_same,
        abs_div, abs_of_pos hh, show u₀ + 4 * h - s - (u₀ + 4 * h - s') = -(s - s') by ring,
        abs_neg, div_eq_inv_mul]
  exact (haff.const_min 1).const_max 0

/-- `smoothStep3 u₀ h` takes values in `[0, 1]`. -/
theorem smoothStep3_mem_Icc (u₀ : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    smoothStep3 u₀ h s ∈ Set.Icc (0 : ℝ) 1 :=
  Real.iterate_movingAverage_mem_Icc (lipschitzWith_ramp3 u₀ hh).continuous hh 3
    fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `smoothStep3 u₀ h s = 1` for `s ≤ u₀`. -/
theorem smoothStep3_eq_one_of_le (u₀ : ℝ) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ≤ u₀) :
    smoothStep3 u₀ h s = 1 := by
  refine le_antisymm (smoothStep3_mem_Icc u₀ hh s).2
    (Real.iterate_movingAverage_mem_Icc (a := 1) (b := 1) (lipschitzWith_ramp3 u₀ hh).continuous
      hh 3 fun t ht => ?_).1
  have h1 : 1 ≤ (u₀ + 4 * h - t) / h := by
    rw [le_div_iff₀ hh]
    have ht2 := ht.2
    push_cast at ht2
    nlinarith
  simp [min_eq_left h1]

/-- `smoothStep3 u₀ h s = 0` for `u₀ + 4 * h ≤ s`. -/
theorem smoothStep3_eq_zero_of_le (u₀ : ℝ) {h : ℝ} (hh : 0 < h) {s : ℝ}
    (hs : u₀ + 4 * h ≤ s) : smoothStep3 u₀ h s = 0 := by
  refine le_antisymm (Real.iterate_movingAverage_mem_Icc (a := 0) (b := 0)
    (lipschitzWith_ramp3 u₀ hh).continuous hh 3 fun t ht => ?_).2 (smoothStep3_mem_Icc u₀ hh s).1
  have h0 : (u₀ + 4 * h - t) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) hh.le
  simp [min_eq_right (h0.trans zero_le_one), h0]

/-- `smoothStep3 u₀ h` is `C³`. -/
theorem contDiff_smoothStep3 (u₀ h : ℝ) : ContDiff ℝ 3 (smoothStep3 u₀ h) :=
  Real.contDiff_iterate_movingAverage (by fun_prop) 3

/-- Explicit `k = 1, 2, 3` derivative bounds for `smoothStep3 u₀ h`. -/
private theorem abs_iteratedDeriv_smoothStep3_le (u₀ : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    |iteratedDeriv 1 (smoothStep3 u₀ h) s| ≤ 1 / h ∧
    |iteratedDeriv 2 (smoothStep3 u₀ h) s| ≤ 2 / h ^ 2 ∧
    |iteratedDeriv 3 (smoothStep3 u₀ h) s| ≤ 4 / h ^ 3 := by
  have hlip := lipschitzWith_ramp3 u₀ hh
  have h1 := hlip.abs_iteratedDeriv_iterate_movingAverage_le hh (k := 0) (m := 3) (by decide) s
  have h2 := hlip.abs_iteratedDeriv_iterate_movingAverage_le hh (k := 1) (m := 3) (by decide) s
  have h3 := hlip.abs_iteratedDeriv_iterate_movingAverage_le hh (k := 2) (m := 3) (by decide) s
  rw [Real.coe_toNNReal _ (inv_pos.2 hh).le] at h1 h2 h3
  refine ⟨h1.trans_eq (by field_simp), h2.trans_eq (by field_simp),
    h3.trans_eq (by field_simp; ring)⟩

/-- Chain-rule identities for the first three iterated derivatives of `ψ ∘ g`. -/
private theorem iteratedDeriv_comp_three {ψ g g₁ g₂ g₃ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (hg₁ : ∀ t, HasDerivAt g (g₁ t) t)
    (hg₂ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (hg₃ : ∀ t, HasDerivAt g₂ (g₃ t) t) :
    iteratedDeriv 1 (fun t => ψ (g t)) = (fun t => iteratedDeriv 1 ψ (g t) * g₁ t) ∧
    iteratedDeriv 2 (fun t => ψ (g t)) =
      (fun t => iteratedDeriv 2 ψ (g t) * g₁ t ^ 2 + iteratedDeriv 1 ψ (g t) * g₂ t) ∧
    iteratedDeriv 3 (fun t => ψ (g t)) =
      (fun t => iteratedDeriv 3 ψ (g t) * g₁ t ^ 3 +
        3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t +
        iteratedDeriv 1 ψ (g t) * g₃ t) := by
  have hψd0 (s : ℝ) : HasDerivAt ψ (iteratedDeriv 1 ψ s) s := by
    rw [iteratedDeriv_one]
    exact (hψ.differentiable (by decide) s).hasDerivAt
  have hψd1 (s : ℝ) : HasDerivAt (iteratedDeriv 1 ψ) (iteratedDeriv 2 ψ s) s := by
    rw [show iteratedDeriv 2 ψ s = deriv (iteratedDeriv 1 ψ) s from
      congrFun (iteratedDeriv_succ (n := 1) (f := ψ)) s]
    exact (hψ.differentiable_iteratedDeriv 1 (by norm_cast) s).hasDerivAt
  have hψd2 (s : ℝ) : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ s) s := by
    rw [show iteratedDeriv 3 ψ s = deriv (iteratedDeriv 2 ψ) s from
      congrFun (iteratedDeriv_succ (n := 2) (f := ψ)) s]
    exact (hψ.differentiable_iteratedDeriv 2 (by norm_cast) s).hasDerivAt
  have hF1 : iteratedDeriv 1 (fun t => ψ (g t)) = fun t => iteratedDeriv 1 ψ (g t) * g₁ t := by
    rw [iteratedDeriv_one]
    exact funext fun t => ((hψd0 (g t)).comp t (hg₁ t)).deriv
  have hFd2 (t : ℝ) :
      HasDerivAt (iteratedDeriv 1 (fun t => ψ (g t)))
        (iteratedDeriv 2 ψ (g t) * g₁ t ^ 2 + iteratedDeriv 1 ψ (g t) * g₂ t) t := by
    rw [hF1]
    have h1 := ((hψd1 (g t)).comp t (hg₁ t)).mul (hg₂ t)
    refine h1.congr_deriv ?_; dsimp only [Function.comp_apply]; ring
  have hF2 : iteratedDeriv 2 (fun t => ψ (g t)) =
      fun t => iteratedDeriv 2 ψ (g t) * g₁ t ^ 2 + iteratedDeriv 1 ψ (g t) * g₂ t := by
    rw [iteratedDeriv_succ]; exact funext fun t => (hFd2 t).deriv
  have hFd3 (t : ℝ) :
      HasDerivAt (iteratedDeriv 2 (fun t => ψ (g t)))
        (iteratedDeriv 3 ψ (g t) * g₁ t ^ 3 +
          3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t +
          iteratedDeriv 1 ψ (g t) * g₃ t) t := by
    rw [hF2]
    have ha := ((hψd2 (g t)).comp t (hg₁ t)).mul ((hg₂ t).fun_pow 2)
    have hb := ((hψd1 (g t)).comp t (hg₁ t)).mul (hg₃ t)
    refine (ha.add hb).congr_deriv ?_; dsimp only [Function.comp_apply]; ring
  have hF3 : iteratedDeriv 3 (fun t => ψ (g t)) =
      fun t => iteratedDeriv 3 ψ (g t) * g₁ t ^ 3 +
        3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t +
        iteratedDeriv 1 ψ (g t) * g₃ t := by
    rw [iteratedDeriv_succ]; exact funext fun t => (hFd3 t).deriv
  exact ⟨hF1, hF2, hF3⟩

/-- Uniform `ℓ^∞` bounds on the first three directional derivatives of `smax β (u + t • v)`. -/
private theorem abs_smax_line_derivs_le {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (u v : Fin m → ℝ) (t : ℝ) :
    let p := softmax β (fun k => u k + t * v k)
    let g₁ := ∑ j : Fin m, p j * v j
    let g₂ := β * ∑ j : Fin m, p j * (v j - g₁) ^ 2
    let g₃ := β ^ 2 * ∑ j : Fin m, p j * (v j - g₁) ^ 3
    let M := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => |v j|
    |g₁| ≤ M ∧ |g₂| ≤ β * M ^ 2 ∧ |g₃| ≤ 6 * β ^ 2 * M ^ 3 := by
  intro p g₁ g₂ g₃ M
  have hM_nn : 0 ≤ M := (abs_nonneg (v ⟨0, hm⟩)).trans (le_sup' (fun j => |v j|) (mem_univ _))
  have hp_nn (j : Fin m) : 0 ≤ p j := softmax_nonneg β _ j
  have hp_sum : ∑ j : Fin m, p j = 1 := sum_softmax hm β _
  have hv_le (j : Fin m) : |v j| ≤ M := le_sup' (fun k => |v k|) (mem_univ j)
  have hg1_bd : |g₁| ≤ M := by
    calc |g₁| ≤ ∑ j : Fin m, |p j * v j| := abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, p j * |v j| := sum_congr rfl fun j _ => by
          rw [abs_mul, abs_of_nonneg (hp_nn j)]
      _ ≤ ∑ j : Fin m, p j * M := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hv_le j) (hp_nn j)
      _ = M := by rw [← sum_mul, hp_sum, one_mul]
  have hg2_bd : |g₂| ≤ β * M ^ 2 := by
    have hnn : 0 ≤ g₂ := mul_nonneg hβ.le (sum_nonneg fun j _ =>
      mul_nonneg (hp_nn j) (sq_nonneg _))
    rw [abs_of_nonneg hnn]
    dsimp only [g₂]
    rw [weighted_var_eq p v hp_sum]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have hsub : (∑ j : Fin m, p j * v j ^ 2) - g₁ ^ 2 ≤
        ∑ j : Fin m, p j * v j ^ 2 := by linarith [sq_nonneg g₁]
    refine hsub.trans ?_
    have hvsq (j : Fin m) : v j ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (v j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_le j) 2
    calc ∑ j : Fin m, p j * v j ^ 2
        ≤ ∑ j : Fin m, p j * M ^ 2 := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hvsq j) (hp_nn j)
      _ = M ^ 2 := by rw [← sum_mul, hp_sum, one_mul]
  have hg3_bd : |g₃| ≤ 6 * β ^ 2 * M ^ 3 := by
    have hg3_eq : g₃ = ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        d3Smax β (fun j => u j + t * v j) j k l * v j * v k * v l :=
      (sum_d3Smax_mul_eq hm β (fun j => u j + t * v j) v).symm
    rw [hg3_eq]
    calc |∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            d3Smax β (fun j => u j + t * v j) j k l * v j * v k * v l|
        ≤ ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            |d3Smax β (fun j => u j + t * v j) j k l * v j * v k * v l| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _))
      _ ≤ ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            |d3Smax β (fun j => u j + t * v j) j k l| * M ^ 3 :=
          sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => by
            rw [abs_mul, abs_mul, abs_mul, mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hjk : |v j| * |v k| ≤ M * M :=
              mul_le_mul (hv_le j) (hv_le k) (abs_nonneg _) hM_nn
            calc |v j| * (|v k| * |v l|) = (|v j| * |v k|) * |v l| := by ring
              _ ≤ (M * M) * M := mul_le_mul hjk (hv_le l) (abs_nonneg _) (by positivity)
              _ = M ^ 3 := by ring
      _ = (∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            |d3Smax β (fun j => u j + t * v j) j k l|) * M ^ 3 := by
          simp only [← sum_mul]
      _ ≤ (6 * β ^ 2) * M ^ 3 :=
          mul_le_mul_of_nonneg_right (sum_abs_d3Smax_le hm β _) (by positivity)
  exact ⟨hg1_bd, hg2_bd, hg3_bd⟩

/-- **CCK13 directional third-order Taylor remainder for `ψ ∘ smax β`**:
for `ψ = smoothStep3 u₀ h` (`h > 0`), `β > 0`, `m > 0`, and any `u, v : Fin m → ℝ` with
`M = univ.sup' _ (fun j => |v j|)`, the composition `F(t) = ψ (smax β (u + t • v))` satisfies
`|ψ (smax β (u + v)) - (ψ (smax β u) + L₁ u v + Q₂ u v)| ≤
  (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) / 6 * M ^ 3`,
where `L₁ u v` is linear in `v` and `Q₂ u v` is quadratic in `v`! -/
theorem abs_stepSmoothing_smax_add_sub_taylor_le {m : ℕ} (hm : 0 < m)
    (u₀ : ℝ) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) (u v : Fin m → ℝ) :
    let ψ := smoothStep3 u₀ h
    let p := softmax β u
    let μ₁ := ∑ j : Fin m, p j * v j
    let L₁ := iteratedDeriv 1 ψ (smax β u) * μ₁
    let Q₂ := (iteratedDeriv 2 ψ (smax β u) * μ₁ ^ 2 +
      iteratedDeriv 1 ψ (smax β u) * β * (∑ j : Fin m, p j * v j ^ 2 - μ₁ ^ 2)) / 2
    let M := univ.sup' ⟨⟨0, hm⟩, mem_univ _⟩ fun j => |v j|
    |ψ (smax β (fun j => u j + v j)) - (ψ (smax β u) + L₁ + Q₂)| ≤
      (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) / 6 * M ^ 3 := by
  intro ψ p μ₁ L₁ Q₂ M
  have hM_nn : 0 ≤ M := (abs_nonneg (v ⟨0, hm⟩)).trans (le_sup' (fun j => |v j|) (mem_univ _))
  obtain ⟨hg₁, hg₂, hg₃, hg_c3⟩ := hasDerivAt_smax_line hm hβ u v
  set g : ℝ → ℝ := fun t => smax β (fun j => u j + t * v j)
  set pLine : ℝ → Fin m → ℝ := fun t j => softmax β (fun k => u k + t * v k) j
  set g₁ : ℝ → ℝ := fun t => ∑ j : Fin m, pLine t j * v j
  set g₂ : ℝ → ℝ := fun t => β * ∑ j : Fin m, pLine t j * (v j - g₁ t) ^ 2
  set g₃ : ℝ → ℝ := fun t => β ^ 2 * ∑ j : Fin m, pLine t j * (v j - g₁ t) ^ 3
  set F : ℝ → ℝ := fun t => ψ (g t)
  have hψ_c3 : ContDiff ℝ 3 ψ := contDiff_smoothStep3 u₀ h
  have hF_c3 : ContDiff ℝ 3 F := hψ_c3.comp hg_c3
  obtain ⟨hF1_eq, hF2_eq, hF3_eq⟩ := iteratedDeriv_comp_three hψ_c3 hg₁ hg₂ hg₃
  have hF3_bd (t : ℝ) :
      |iteratedDeriv 3 F t| ≤ (4 / h ^ 3 + 6 * β / h ^ 2 + 6 * β ^ 2 / h) * M ^ 3 := by
    rw [hF3_eq]
    obtain ⟨hg1_bd, hg2_bd, hg3_bd⟩ := abs_smax_line_derivs_le hm hβ u v t
    obtain ⟨hψ1, hψ2, hψ3⟩ := abs_iteratedDeriv_smoothStep3_le u₀ hh (g t)
    have ht1 : |iteratedDeriv 3 ψ (g t) * g₁ t ^ 3| ≤ (4 / h ^ 3) * M ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hψ3 (pow_le_pow_left₀ (abs_nonneg _) hg1_bd 3)
        (by positivity) (by positivity)
    have ht2 : |3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t| ≤ (6 * β / h ^ 2) * M ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |iteratedDeriv 2 ψ (g t)| * |g₁ t| * |g₂ t|
          ≤ 3 * (2 / h ^ 2) * M * (β * M ^ 2) := by gcongr
        _ = (6 * β / h ^ 2) * M ^ 3 := by ring
    have ht3 : |iteratedDeriv 1 ψ (g t) * g₃ t| ≤ (6 * β ^ 2 / h) * M ^ 3 := by
      rw [abs_mul]
      calc |iteratedDeriv 1 ψ (g t)| * |g₃ t|
          ≤ (1 / h) * (6 * β ^ 2 * M ^ 3) := by gcongr
        _ = (6 * β ^ 2 / h) * M ^ 3 := by ring
    have htri := abs_add_le
      (iteratedDeriv 3 ψ (g t) * g₁ t ^ 3 + 3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t)
      (iteratedDeriv 1 ψ (g t) * g₃ t)
    have htri2 := abs_add_le
      (iteratedDeriv 3 ψ (g t) * g₁ t ^ 3)
      (3 * iteratedDeriv 2 ψ (g t) * g₁ t * g₂ t)
    linarith
  have htay := abs_sub_sum_iteratedDeriv_le (n := 2) hF_c3 hF3_bd 0 1
  have hF0 : F 0 = ψ (smax β u) := by dsimp only [F, g]; congr 1; congr 1; funext j; ring
  have hF1 : F (0 + 1) = ψ (smax β (fun j => u j + v j)) := by
    dsimp only [F, g]; congr 1; congr 1; funext j; ring
  have hg0 : g 0 = smax β u := by dsimp only [g]; congr 1; funext j; ring
  have hp0 : pLine 0 = p := funext fun j => by
    dsimp only [pLine, p]; congr 1; funext k; ring
  have hg1_0 : g₁ 0 = μ₁ := by dsimp only [g₁, μ₁]; rw [hp0]
  have hg2_0 : g₂ 0 = β * (∑ j : Fin m, p j * v j ^ 2 - μ₁ ^ 2) := by
    dsimp only [g₂]; rw [hp0, hg1_0, weighted_var_eq p v (sum_softmax hm β u)]
  have hsum_eq : ∑ j ∈ range 3, iteratedDeriv j F 0 * (1 : ℝ) ^ j / (j.factorial : ℝ) =
      ψ (smax β u) + L₁ + Q₂ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [iteratedDeriv_zero, hF1_eq, hF2_eq, hF0]
    dsimp only [L₁, Q₂]
    rw [hg0, hg1_0, hg2_0]
    norm_num [Nat.factorial]
    ring
  rw [hF1, hsum_eq] at htay
  refine htay.trans_eq ?_
  norm_num [Nat.factorial]
  ring

end SmoothMax

end Cslib.Circuits.Boolean.WeightedThreshold
