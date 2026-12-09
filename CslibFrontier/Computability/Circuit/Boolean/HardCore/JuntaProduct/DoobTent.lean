/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.JuntaProduct.MinimaxRamp
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.JuntaProduct.Variance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doob coordinate-exposure martingale and tent cancellation

Proves the suffix conditional expectation bound (`suffix_clip_expect_le`) needed for the suffix
conditioning step of `exists_isExactJuntaHardCoreMeasure_of_convJuntaThreshold_hard` in
`CslibFrontier.Computability.Circuit.Boolean.HardCore.JuntaProduct`:

For any mixture `P z = ∑ k, w k * g k z` of `[-1, 1]`-valued functions on a finite product space
`PMF.pi ν` whose light coordinate probabilities satisfy `∑ k with j ∈ S k, w k < γ ^ 2`
(`0 < γ < 1 / 2`), and any `t₁ > 0` (`t* = t₁ + 2 γ`, `H = 𝔼[P]`):
`𝔼_ν[|clip t* (P z) - clip t₁ H| - 2 γ] ≤ 0`.

The proof splits at `|H| ≤ t₁` (direct Cauchy–Schwarz from
`variance_juntaMixture_Icc_neg_one_one_le`) and `|H| > t₁` (reduction via sign symmetry to the
Doob coordinate-exposure martingale `M k = condExpect ν Y (pref k)`, stopping time
`T = inf {k : M k ≥ d - γ²}`, and the pointwise tent cancellation bound).

## Main results

* `Cslib.Circuits.Boolean.suffix_clip_expect_le`: unconditional nonpositivity of the expected
  clipped residual gap across light coordinates.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.Probability.PMF
open scoped BigOperators

section TentHelpers

/-- Cauchy–Schwarz inequality bounding `𝔼[|Z|]` by `√τ` whenever `𝔼[Z²] ≤ τ`. -/
private theorem abs_expect_le_sqrt_expect_sq {Ω : Type*} [Fintype Ω] (q : PMF Ω) (Z : Ω → ℝ)
    {τ : ℝ} (hZ2 : ∑ x, (q x).toReal * Z x ^ 2 ≤ τ) :
    ∑ x, (q x).toReal * |Z x| ≤ Real.sqrt τ := by
  have hsq : (∑ x, (q x).toReal * |Z x|) ^ 2 ≤ τ := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (q x).toReal)
      (fun x => Real.sqrt (q x).toReal * |Z x|)
    have hleft :
        ∑ x, Real.sqrt (q x).toReal * (Real.sqrt (q x).toReal * |Z x|) =
          ∑ x, (q x).toReal * |Z x| :=
      sum_congr rfl fun x _ => by
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hq1 : ∑ x, Real.sqrt (q x).toReal ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
      exact sum_toReal q
    have hqZ : ∑ x, (Real.sqrt (q x).toReal * |Z x|) ^ 2 = ∑ x, (q x).toReal * Z x ^ 2 :=
      sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
    rw [hleft, hq1, hqZ, one_mul] at hcs
    exact hcs.trans hZ2
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))

/-- Elementary quadratic upper bound `(u - a)_+ ≤ u ^ 2 / (4 * a)` for `a > 0`. -/
private theorem max_zero_sub_le_sq_div {u a : ℝ} (ha : 0 < a) :
    max 0 (u - a) ≤ u ^ 2 / (4 * a) :=
  max_le (by positivity) (by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (u - 2 * a)])

/-- Pointwise tent upper bound on the clipped gap:
`|clip (t₁ + 2γ) (t₁ + d - y) - t₁| - 2γ ≤ (y - d - 2γ)_+ - (2γ - |y - d|)_+`. -/
private theorem abs_clip_sub_le_tent {t₁ γ d y : ℝ} (ht₁ : 0 < t₁) (hγ : 0 < γ) :
    |clip (t₁ + 2 * γ) (t₁ + d - y) - t₁| - 2 * γ ≤
      max 0 (y - d - 2 * γ) - max 0 (2 * γ - |y - d|) := by
  let u : ℝ := d - y
  have hyu : y - d = -u := by dsimp only [u]; ring
  have htu : t₁ + d - y = t₁ + u := by dsimp only [u]; ring
  rw [htu, hyu, abs_neg]
  dsimp only [clip]
  rcases le_or_gt (2 * γ) u with h1 | h1
  · have habs : |u| = u := abs_of_nonneg (by linarith)
    have hmax : max (-(t₁ + 2 * γ)) (t₁ + u) = t₁ + u := max_eq_right (by linarith)
    have hmin : min (t₁ + 2 * γ) (t₁ + u) = t₁ + 2 * γ := min_eq_left (by linarith)
    have h1' : max 0 (-u - 2 * γ) = 0 := max_eq_left (by linarith)
    have h2' : max 0 (2 * γ - |u|) = 0 := max_eq_left (by rw [habs]; linarith)
    rw [hmax, hmin, h1', h2']
    simp [abs_of_pos hγ]
  · rcases le_or_gt 0 u with h2 | h2
    · have habs : |u| = u := abs_of_nonneg h2
      have hmax : max (-(t₁ + 2 * γ)) (t₁ + u) = t₁ + u := max_eq_right (by linarith)
      have hmin : min (t₁ + 2 * γ) (t₁ + u) = t₁ + u := min_eq_right (by linarith)
      have h1' : max 0 (-u - 2 * γ) = 0 := max_eq_left (by linarith)
      have h2' : max 0 (2 * γ - |u|) = 2 * γ - u := by
        rw [habs]
        exact max_eq_right (by linarith)
      rw [hmax, hmin, h1', h2', show t₁ + u - t₁ = u by ring, habs]
      linarith
    · rcases le_or_gt (-2 * γ) u with h3 | h3
      · have habs : |u| = -u := abs_of_neg h2
        have hmax : max (-(t₁ + 2 * γ)) (t₁ + u) = t₁ + u := max_eq_right (by linarith)
        have hmin : min (t₁ + 2 * γ) (t₁ + u) = t₁ + u := min_eq_right (by linarith)
        have h1' : max 0 (-u - 2 * γ) = 0 := max_eq_left (by linarith)
        have h2' : max 0 (2 * γ - |u|) = 2 * γ + u := by
          rw [habs, sub_neg_eq_add]
          exact max_eq_right (by linarith)
        rw [hmax, hmin, h1', h2', show t₁ + u - t₁ = u by ring, habs]
        linarith
      · have habs : |u| = -u := abs_of_neg h2
        have hmin_le : min (t₁ + 2 * γ) (max (-(t₁ + 2 * γ)) (t₁ + u)) ≤ t₁ :=
          min_le_of_right_le (max_le (by linarith) (by linarith))
        have hmin_ge : t₁ + u ≤ min (t₁ + 2 * γ) (max (-(t₁ + 2 * γ)) (t₁ + u)) :=
          le_min (by linarith) (le_max_right _ _)
        have hclip_abs : |min (t₁ + 2 * γ) (max (-(t₁ + 2 * γ)) (t₁ + u)) - t₁| ≤ -u := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have h1' : max 0 (-u - 2 * γ) = -u - 2 * γ := max_eq_right (by linarith)
        have h2' : max 0 (2 * γ - |u|) = 0 := max_eq_left (by rw [habs]; linarith)
        rw [h1', h2']
        linarith

end TentHelpers

section DoobMartingale

variable {r m : ℕ} {β : Fin r → Type*} [∀ j, Fintype (β j)]

/-- First `k` coordinates of `Fin r`. -/
private def pref (r k : ℕ) : Finset (Fin r) :=
  univ.filter fun j => j.val < k

private theorem pref_zero (r : ℕ) : pref r 0 = ∅ := by
  ext j
  simp [pref]

private theorem pref_self (r : ℕ) : pref r r = univ := by
  ext j
  simp [pref]

private theorem pref_mono {r k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : pref r k₁ ⊆ pref r k₂ := fun j hj => by
  simp only [pref, mem_filter, mem_univ, true_and] at hj ⊢
  omega

/-- Property `(P1)`: bounded Doob increments `< 2 * τ` on `pref k`. -/
private theorem doob_step_abs_lt (ν : ∀ j, PMF (β j)) {w : Fin m → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    {g : Fin m → (∀ j, β j) → ℝ} {S : Fin m → Finset (Fin r)}
    (hg : ∀ i z, g i z ∈ Set.Icc (-1 : ℝ) 1) (hdep : ∀ i, DependsOn (g i) (S i : Set (Fin r)))
    {τ : ℝ} (hτ : ∀ j : Fin r, ∑ i with j ∈ S i, w i < τ)
    {k : ℕ} (hk : k < r) (z : ∀ j, β j) :
    let P : (∀ j, β j) → ℝ := fun y => ∑ i, w i * g i y
    let Y : (∀ j, β j) → ℝ := fun y => P y - ∑ y', (pi ν y').toReal * P y'
    |condExpect ν Y (pref r (k + 1)) z - condExpect ν Y (pref r k) z| < 2 * τ := by
  intro P Y
  let j₀ : Fin r := ⟨k, hk⟩
  have hdiff : condExpect ν Y (pref r (k + 1)) z - condExpect ν Y (pref r k) z =
      ∑ i, w i * (condExpect ν (g i) (pref r (k + 1)) z - condExpect ν (g i) (pref r k) z) := by
    simp only [Y, P, condExpect_sub, condExpect_const, sub_sub_sub_cancel_right,
      condExpect_sum_mul, mul_sub, sum_sub_distrib]
  have hterm (i : Fin m) :
      |w i * (condExpect ν (g i) (pref r (k + 1)) z - condExpect ν (g i) (pref r k) z)| ≤
        if j₀ ∈ S i then 2 * w i else 0 := by
    by_cases hi : j₀ ∈ S i
    · rw [ite_eq_left_iff.mpr fun h => absurd hi h, abs_mul, abs_of_nonneg (hw0 i)]
      have h1 := condExpect_mem_Icc ν (hg i) (pref r (k + 1)) z
      have h2 := condExpect_mem_Icc ν (hg i) (pref r k) z
      have habs :
          |condExpect ν (g i) (pref r (k + 1)) z - condExpect ν (g i) (pref r k) z| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      linarith [mul_le_mul_of_nonneg_left habs (hw0 i)]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hi]
      have hinter : pref r (k + 1) ∩ S i = pref r k ∩ S i := by
        ext j
        simp only [mem_inter, pref, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hj1, hjS⟩
          refine ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj1) fun heq => ?_, hjS⟩
          exact hi ((Fin.ext heq : j = j₀) ▸ hjS)
        · rintro ⟨hjk, hjS⟩
          exact ⟨Nat.lt_succ_of_lt hjk, hjS⟩
      rw [condExpect_eq_inter_of_dependsOn ν (hdep i),
        condExpect_eq_inter_of_dependsOn ν (hdep i) (pref r k), hinter, sub_self, mul_zero,
        abs_zero]
  calc |condExpect ν Y (pref r (k + 1)) z - condExpect ν Y (pref r k) z|
      ≤ ∑ i, |w i * (condExpect ν (g i) (pref r (k + 1)) z - condExpect ν (g i) (pref r k) z)| := by
          rw [hdiff]
          exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (if j₀ ∈ S i then 2 * w i else 0) := sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i with j₀ ∈ S i, w i := by
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun i _ => by split_ifs <;> ring
    _ < 2 * τ := mul_lt_mul_of_pos_left (hτ j₀) zero_lt_two

/-- Property `(P2)`: conditional variance of `Y` given `pref r k` is at most `τ`. -/
private theorem doob_cond_var_le (ν : ∀ j, PMF (β j)) {w : Fin m → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {g : Fin m → (∀ j, β j) → ℝ} {S : Fin m → Finset (Fin r)}
    (hg : ∀ i z, g i z ∈ Set.Icc (-1 : ℝ) 1) (hdep : ∀ i, DependsOn (g i) (S i : Set (Fin r)))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ j : Fin r, ∑ i with j ∈ S i, w i ≤ τ)
    (k : ℕ) (z : ∀ j, β j) :
    let P : (∀ j, β j) → ℝ := fun y => ∑ i, w i * g i y
    let Y : (∀ j, β j) → ℝ := fun y => P y - ∑ y', (pi ν y').toReal * P y'
    ∑ y, (fixedPi ν (pref r k) z y).toReal * (Y y - condExpect ν Y (pref r k) z) ^ 2 ≤ τ := by
  intro P Y
  let νk : ∀ j : Fin r, PMF (β j) := fun j => if j ∈ pref r k then PMF.pure (z j) else ν j
  have hvar := variance_juntaMixture_Icc_neg_one_one_le νk hw0 hw1 hτ0 hg hdep hτ
  have hid (y : ∀ j, β j) :
      Y y - condExpect ν Y (pref r k) z = P y - ∑ y', (pi νk y').toReal * P y' := by
    have hce : condExpect ν Y (pref r k) z = (∑ y', (pi νk y').toReal * P y') -
        ∑ y', (pi ν y').toReal * P y' := by
      rw [condExpect_sub, condExpect_const]
      rfl
    dsimp only [Y]
    linarith
  simp_rw [hid]
  exact hvar

/-- On `stopEvent k z`, the stopped martingale `M k z` lies within `τ` of `d`. -/
private theorem abs_stop_sub_le (ν : ∀ j, PMF (β j)) {w : Fin m → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    {g : Fin m → (∀ j, β j) → ℝ} {S : Fin m → Finset (Fin r)}
    (hg : ∀ i z, g i z ∈ Set.Icc (-1 : ℝ) 1) (hdep : ∀ i, DependsOn (g i) (S i : Set (Fin r)))
    {τ d : ℝ} (hd : 0 < d) (hτ : ∀ j : Fin r, ∑ i with j ∈ S i, w i < τ)
    {k : ℕ} (hk : k ≤ r) {z : ∀ j, β j}
    (hstop : let P := fun y => ∑ i, w i * g i y
      let Y := fun y => P y - ∑ y', (pi ν y').toReal * P y'
      d - τ ≤ condExpect ν Y (pref r k) z ∧ ∀ i < k, condExpect ν Y (pref r i) z < d - τ) :
    let P := fun y => ∑ i, w i * g i y
    let Y := fun y => P y - ∑ y', (pi ν y').toReal * P y'
    |condExpect ν Y (pref r k) z - d| ≤ τ := by
  intro P Y
  obtain ⟨hge, hprev⟩ := hstop
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hM0 : condExpect ν Y (pref r 0) z = 0 := by
      rw [pref_zero, condExpect_empty]
      simp only [Y, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul, sub_self]
    rw [hM0]
    linarith
  · have hlt := hprev (k - 1) (by omega)
    have hstep := doob_step_abs_lt ν hw0 hg hdep hτ (by omega : k - 1 < r) z
    rw [show k - 1 + 1 = k by omega] at hstep
    rw [abs_lt] at hstep
    linarith [hstep.2]

/-- Conditional expectation of the tent gap on `stopEvent k z` is negative. -/
private theorem condExpect_tent_neg_of_stop (ν : ∀ j, PMF (β j)) {w : Fin m → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {g : Fin m → (∀ j, β j) → ℝ}
    {S : Fin m → Finset (Fin r)} (hg : ∀ i z, g i z ∈ Set.Icc (-1 : ℝ) 1)
    (hdep : ∀ i, DependsOn (g i) (S i : Set (Fin r))) {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hτ : ∀ j : Fin r, ∑ i with j ∈ S i, w i < γ ^ 2) {k : ℕ} {z : ∀ j, β j}
    (hclose : let P := fun y => ∑ i, w i * g i y
      let Y := fun y => P y - ∑ y', (pi ν y').toReal * P y'
      |condExpect ν Y (pref r k) z - d| ≤ γ ^ 2) :
    let P := fun y => ∑ i, w i * g i y
    let Y := fun y => P y - ∑ y', (pi ν y').toReal * P y'
    condExpect ν (fun y => max 0 (Y y - d - 2 * γ) - max 0 (2 * γ - |Y y - d|)) (pref r k) z ≤
      0 := by
  intro P Y
  let q := fixedPi ν (pref r k) z
  let Mk := condExpect ν Y (pref r k) z
  let Z : (∀ j, β j) → ℝ := fun y => Y y - Mk
  have hZ2 : ∑ y, (q y).toReal * Z y ^ 2 ≤ γ ^ 2 :=
    doob_cond_var_le ν hw0 hw1 hg hdep (sq_nonneg γ) (fun j => (hτ j).le) k z
  have hZ1 : ∑ y, (q y).toReal * |Z y| ≤ γ := by
    have h := abs_expect_le_sqrt_expect_sq q Z hZ2
    rwa [Real.sqrt_sq hγ0.le] at h
  have hMk_le : |Mk - d| ≤ γ ^ 2 := hclose
  rw [abs_le] at hMk_le
  let a : ℝ := 2 * γ - γ ^ 2
  have ha : (3 / 2 : ℝ) * γ < a := by nlinarith
  have ha_pos : 0 < a := by linarith
  have hupper_pt (y : ∀ j, β j) : max 0 (Y y - d - 2 * γ) ≤ Z y ^ 2 / (4 * a) := by
    have h1 : Y y - d - 2 * γ ≤ Z y - a := by
      dsimp only [Z, a]
      linarith [hMk_le.2]
    exact (max_le_max_left 0 h1).trans (max_zero_sub_le_sq_div ha_pos)
  have hupper : condExpect ν (fun y => max 0 (Y y - d - 2 * γ)) (pref r k) z ≤ γ / 6 := by
    calc condExpect ν (fun y => max 0 (Y y - d - 2 * γ)) (pref r k) z
        ≤ ∑ y, (q y).toReal * (Z y ^ 2 / (4 * a)) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hupper_pt y) ENNReal.toReal_nonneg
      _ = (∑ y, (q y).toReal * Z y ^ 2) / (4 * a) := by
            simp_rw [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
      _ ≤ γ ^ 2 / (4 * a) := div_le_div_of_nonneg_right hZ2 (by positivity)
      _ ≤ γ ^ 2 / (4 * ((3 / 2 : ℝ) * γ)) :=
            div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity) (by linarith)
      _ = γ / 6 := by field_simp [hγ0.ne']; ring
  have hlower_pt (y : ∀ j, β j) : 2 * γ - γ ^ 2 - |Z y| ≤ max 0 (2 * γ - |Y y - d|) := by
    have htri : |Y y - d| ≤ |Mk - d| + |Z y| := by
      rw [show Y y - d = (Mk - d) + Z y by dsimp only [Z]; ring]
      exact abs_add_le _ _
    refine le_max_of_le_right ?_
    linarith [hclose]
  have hlower : γ / 2 < condExpect ν (fun y => max 0 (2 * γ - |Y y - d|)) (pref r k) z := by
    have h1 : 2 * γ - γ ^ 2 - ∑ y, (q y).toReal * |Z y| ≤
        condExpect ν (fun y => max 0 (2 * γ - |Y y - d|)) (pref r k) z := by
      calc 2 * γ - γ ^ 2 - ∑ y, (q y).toReal * |Z y|
          = ∑ y, (q y).toReal * (2 * γ - γ ^ 2 - |Z y|) := by
              simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
        _ ≤ condExpect ν (fun y => max 0 (2 * γ - |Y y - d|)) (pref r k) z :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hlower_pt y) ENNReal.toReal_nonneg
    nlinarith
  rw [condExpect_sub]
  linarith

omit [∀ j, Fintype (β j)] in
/-- Partition of `univ` by the first hitting time of `d - τ` along `M k`. -/
private theorem stopping_partition_sum (M : ℕ → (∀ j, β j) → ℝ) (r : ℕ) (c : ℝ)
    (z : ∀ j, β j) :
    (if ∀ k ≤ r, M k z < c then (1 : ℝ) else 0) +
        ∑ k ∈ range (r + 1),
          (if c ≤ M k z ∧ ∀ i < k, M i z < c then (1 : ℝ) else 0) = 1 := by
  classical
  let neverStopped := ∀ k ≤ r, M k z < c
  let stopEvent (k : ℕ) := c ≤ M k z ∧ ∀ i < k, M i z < c
  by_cases hnev : neverStopped
  · rw [ite_eq_left_iff.mpr fun h => absurd hnev h, sum_eq_zero fun k hk => ?_, add_zero]
    exact ite_eq_right_iff.mpr fun ⟨hge, _⟩ =>
      absurd hge (hnev k (Nat.lt_succ_iff.mp (mem_range.mp hk))).not_ge
  · rw [ite_eq_right_iff.mpr fun h => absurd h hnev, zero_add]
    have hex : ∃ k, k ≤ r ∧ c ≤ M k z := by
      by_contra! hall
      exact hnev fun k hk => hall k hk
    let k₀ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    have hk₀_stop : stopEvent k₀ := ⟨hk₀_spec.2, fun i hi => by
      by_contra! hge
      exact Nat.find_min hex hi ⟨hi.le.trans hk₀_spec.1, hge⟩⟩
    rw [sum_eq_single k₀ (fun k _ hne => ite_eq_right_iff.mpr fun hk => ?_)
      (fun h => absurd (mem_range.mpr (Nat.lt_succ_of_le hk₀_spec.1)) h),
      ite_eq_left_iff.mpr fun h => absurd hk₀_stop h]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hk.1 (hk₀_stop.2 k hlt).not_ge
    · exact absurd hk₀_spec.2 (hk.2 k₀ hlt).not_ge

/-- Centered Case 2 Doob stopping-time bound for `0 < d`. -/
private theorem doob_tent_expect_le (ν : ∀ j, PMF (β j)) {w : Fin m → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {g : Fin m → (∀ j, β j) → ℝ} {S : Fin m → Finset (Fin r)}
    (hg : ∀ i z, g i z ∈ Set.Icc (-1 : ℝ) 1) (hdep : ∀ i, DependsOn (g i) (S i : Set (Fin r)))
    {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hd : 0 < d)
    (hτ : ∀ j : Fin r, ∑ i with j ∈ S i, w i < γ ^ 2) :
    let P : (∀ j, β j) → ℝ := fun z => ∑ i, w i * g i z
    let Y : (∀ j, β j) → ℝ := fun z => P z - ∑ z', (pi ν z').toReal * P z'
    ∑ z, (pi ν z).toReal * (max 0 (Y z - d - 2 * γ) - max 0 (2 * γ - |Y z - d|)) ≤ 0 := by
  classical
  intro P Y
  let M : ℕ → (∀ j, β j) → ℝ := fun k z => condExpect ν Y (pref r k) z
  let stopEvent (k : ℕ) (z : ∀ j, β j) : Prop :=
    d - γ ^ 2 ≤ M k z ∧ ∀ i < k, M i z < d - γ ^ 2
  let neverStopped (z : ∀ j, β j) : Prop := ∀ k ≤ r, M k z < d - γ ^ 2
  let rhs : (∀ j, β j) → ℝ := fun z => max 0 (Y z - d - 2 * γ) - max 0 (2 * γ - |Y z - d|)
  have hsplit : ∑ z, (pi ν z).toReal * rhs z =
      (∑ z, (pi ν z).toReal * (if neverStopped z then (1 : ℝ) else 0) * rhs z) +
        ∑ k ∈ range (r + 1),
          ∑ z, (pi ν z).toReal * (if stopEvent k z then (1 : ℝ) else 0) * rhs z := by
    have h1 (z : ∀ j, β j) : (pi ν z).toReal * rhs z =
        (pi ν z).toReal * (if neverStopped z then (1 : ℝ) else 0) * rhs z +
          ∑ k ∈ range (r + 1),
            (pi ν z).toReal * (if stopEvent k z then (1 : ℝ) else 0) * rhs z := by
      have hp := congrArg (· * ((pi ν z).toReal * rhs z))
        (stopping_partition_sum M r (d - γ ^ 2) z)
      rw [one_mul, add_mul, sum_mul] at hp
      rw [← hp]
      congr 1
      · ring
      · exact sum_congr rfl fun k _ => by ring
    simp_rw [h1, sum_add_distrib]
    exact congrArg (_ + ·) sum_comm
  have hnever_le : ∑ z, (pi ν z).toReal * (if neverStopped z then (1 : ℝ) else 0) * rhs z ≤ 0 := by
    refine sum_nonpos fun z _ => ?_
    by_cases hnev : neverStopped z
    · rw [ite_eq_left_iff.mpr fun h => absurd hnev h, mul_one]
      refine mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
      have hMr : M r z = Y z := by dsimp only [M]; rw [pref_self, condExpect_univ]
      have hY_lt : Y z < d - γ ^ 2 := hMr ▸ hnev r le_rfl
      have hmax1 : max 0 (Y z - d - 2 * γ) = 0 := max_eq_left (by linarith [sq_nonneg γ, hγ0])
      dsimp only [rhs]
      rw [hmax1, zero_sub, neg_nonpos]
      exact le_max_left _ _
    · simp [hnev]
  have hstop_le (k : ℕ) (hk : k ∈ range (r + 1)) :
      ∑ z, (pi ν z).toReal * (if stopEvent k z then (1 : ℝ) else 0) * rhs z ≤ 0 := by
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hdep_stop : DependsOn (fun z => if stopEvent k z then (1 : ℝ) else 0)
        (pref r k : Set (Fin r)) := by
      intro z₁ z₂ hz
      have hMeq : ∀ i ≤ k, M i z₁ = M i z₂ := fun i hi =>
        condExpect_congr ν Y (pref r i) fun j hj => hz j (mem_coe.mpr (pref_mono hi hj))
      have heqv : stopEvent k z₁ ↔ stopEvent k z₂ := by
        dsimp only [stopEvent]
        rw [hMeq k le_rfl]
        exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [hMeq i hi.le]
      simp [heqv]
    rw [sum_pi_mul_condExpect_of_dependsOn ν hdep_stop rhs]
    refine sum_nonpos fun z _ => ?_
    by_cases hst : stopEvent k z
    · rw [ite_eq_left_iff.mpr fun h => absurd hst h, mul_one]
      have hclose := abs_stop_sub_le ν hw0 hg hdep hd hτ hk_le hst
      exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (condExpect_tent_neg_of_stop ν hw0 hw1 hg hdep hγ0 hγ1 hτ hclose)
    · simp [hst]
  rw [hsplit]
  exact add_nonpos hnever_le (sum_nonpos hstop_le)

end DoobMartingale

section SuffixClipExpect

/-- **Step 3 (Suffix conditional expectation bound)**: for any convex mixture `P` of
`[-1, 1]`-valued juntas on a finite product space `PMF.pi ν` whose coordinates each have total
weight strictly less than `γ ^ 2` (`0 < γ < 1 / 2`), and any `t₁ > 0` (`t* = t₁ + 2 γ`,
`H = 𝔼[P]`): `𝔼_ν[|clip t* (P z) - clip t₁ H| - 2 γ] ≤ 0`. -/
theorem suffix_clip_expect_le {r m : ℕ} {β : Fin r → Type*} [∀ j, Fintype (β j)]
    (ν : ∀ j, PMF (β j)) {w : Fin m → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {g : Fin m → (∀ j, β j) → ℝ} {S : Fin m → Finset (Fin r)}
    (hg : ∀ i z, g i z ∈ Set.Icc (-1 : ℝ) 1)
    (hdep : ∀ i, DependsOn (g i) (S i : Set (Fin r)))
    {γ t₁ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (ht₁ : 0 < t₁)
    (hτ : ∀ j : Fin r, ∑ i with j ∈ S i, w i < γ ^ 2) :
    let P : (∀ j, β j) → ℝ := fun z => ∑ i, w i * g i z
    let H : ℝ := ∑ z, (pi ν z).toReal * P z
    ∑ z, (pi ν z).toReal * (|clip (t₁ + 2 * γ) (P z) - clip t₁ H| - 2 * γ) ≤ 0 := by
  intro P H
  by_cases hH : |H| ≤ t₁
  · have hclipH : clip t₁ H = H := clip_eq_self_of_abs_le hH
    have hclipH' : clip (t₁ + 2 * γ) H = H := clip_eq_self_of_abs_le (by linarith)
    have hvar : ∑ z, (pi ν z).toReal * (P z - H) ^ 2 ≤ γ ^ 2 :=
      variance_juntaMixture_Icc_neg_one_one_le ν hw0 hw1 (sq_nonneg γ) hg hdep fun j =>
        (hτ j).le
    have hL1 : ∑ z, (pi ν z).toReal * |P z - H| ≤ γ := by
      have h := abs_expect_le_sqrt_expect_sq (pi ν) (fun z => P z - H) hvar
      rwa [Real.sqrt_sq hγ0.le] at h
    calc ∑ z, (pi ν z).toReal * (|clip (t₁ + 2 * γ) (P z) - clip t₁ H| - 2 * γ)
        ≤ ∑ z, (pi ν z).toReal * (|P z - H| - 2 * γ) := by
          refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hcl : |clip (t₁ + 2 * γ) (P z) - clip t₁ H| ≤ |P z - H| := by
            calc |clip (t₁ + 2 * γ) (P z) - clip t₁ H|
                = |clip (t₁ + 2 * γ) (P z) - clip (t₁ + 2 * γ) H| := by rw [hclipH, hclipH']
              _ ≤ |P z - H| := abs_clip_sub_clip_le
          exact sub_le_sub_right hcl _
      _ = (∑ z, (pi ν z).toReal * |P z - H|) - 2 * γ := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
      _ ≤ 0 := by linarith
  · push Not at hH
    let sgn : ℝ := if 0 ≤ H then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_H : sgn * H = |H| := by
      dsimp only [sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hsgn_clip : sgn * clip t₁ H = t₁ := by
      dsimp only [sgn]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hH
        rw [one_mul]
        dsimp only [clip]
        rw [max_eq_right (by linarith), min_eq_left hH.le]
      · have hHn : H < 0 := not_le.mp h0
        rw [abs_of_neg hHn] at hH
        dsimp only [clip]
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        ring
    have hclip_sgn (u : ℝ) : clip (t₁ + 2 * γ) (sgn * u) = sgn * clip (t₁ + 2 * γ) u := by
      dsimp only [sgn]
      split_ifs
      · simp
      · simpa using clip_neg (by positivity : 0 ≤ t₁ + 2 * γ) u
    let d : ℝ := |H| - t₁
    have hd : 0 < d := sub_pos.mpr hH
    let g' : Fin m → (∀ j, β j) → ℝ := fun i z => (-sgn) * g i z
    have hg' : ∀ i z, g' i z ∈ Set.Icc (-1 : ℝ) 1 := fun i z => by
      obtain ⟨h1, h2⟩ := hg i z
      dsimp only [g', sgn]
      split_ifs <;> constructor <;> linarith
    have hdep' : ∀ i, DependsOn (g' i) (S i : Set (Fin r)) := fun i z₁ z₂ hz => by
      dsimp only [g']
      rw [hdep i hz]
    let P' : (∀ j, β j) → ℝ := fun z => ∑ i, w i * g' i z
    let H' : ℝ := ∑ z, (pi ν z).toReal * P' z
    let Y : (∀ j, β j) → ℝ := fun z => P' z - H'
    have hP'_eq (z : ∀ j, β j) : P' z = -sgn * P z := by
      simp only [P', g', P, mul_left_comm _ (-sgn), ← mul_sum]
    have hH'_eq : H' = -sgn * H := by
      simp only [H', hP'_eq, mul_left_comm _ (-sgn), ← mul_sum]
      rfl
    have hY_shift (z : ∀ j, β j) : t₁ + d - Y z = sgn * P z := by
      dsimp only [Y, d]
      rw [hP'_eq, hH'_eq, ← hsgn_H]
      ring
    have hpt (z : ∀ j, β j) :
        |clip (t₁ + 2 * γ) (P z) - clip t₁ H| = |clip (t₁ + 2 * γ) (t₁ + d - Y z) - t₁| := by
      calc |clip (t₁ + 2 * γ) (P z) - clip t₁ H|
          = |sgn * clip (t₁ + 2 * γ) (P z) - sgn * clip t₁ H| := by
              rw [← mul_sub, abs_mul, hsgn_abs, one_mul]
        _ = |clip (t₁ + 2 * γ) (t₁ + d - Y z) - t₁| := by
              rw [← hclip_sgn, hsgn_clip, hY_shift]
    have htent := doob_tent_expect_le ν hw0 hw1 hg' hdep' hγ0 hγ1 hd hτ
    calc ∑ z, (pi ν z).toReal * (|clip (t₁ + 2 * γ) (P z) - clip t₁ H| - 2 * γ)
        = ∑ z, (pi ν z).toReal * (|clip (t₁ + 2 * γ) (t₁ + d - Y z) - t₁| - 2 * γ) := by
            simp_rw [hpt]
      _ ≤ ∑ z, (pi ν z).toReal * (max 0 (Y z - d - 2 * γ) - max 0 (2 * γ - |Y z - d|)) :=
            sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (abs_clip_sub_le_tent ht₁ hγ0) ENNReal.toReal_nonneg
      _ ≤ 0 := htent

end SuffixClipExpect

end Cslib.Circuits.Boolean
