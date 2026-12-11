/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Superquadratic sensitivity separation: profile arithmetic

Arithmetic reducing the four raw recurrences for the side sensitivities `s₀, s₁` and the joint
sensitivities `j₀, j₁` of consecutive recursive levels to two coupled scalar recurrences, solving
those scalar recurrences under the budget `ε * 3 ^ (d + 1) ≤ 2`, and deducing explicit quantitative
bounds for natural-number profiles `S, J`. Each pair is normalized by `normalizedMax`, which
divides the zero-side value by `M ^ n` and the one-side value by `M ^ (n + 1)`; under the budget,
the zero-side profile grows at most like `2 * L * M ^ n` and the one-side profile at most like
`2 * L * M ^ (n + 1)`.

## Main definitions

* `normalizedMax`: the maximum `max (s₀ / M ^ n) (s₁ / M ^ (n + 1))`.

## Main results

* `normalizedMax_zero_zero`: `normalizedMax M n 0 0 = 0`.
* `normalizedMax_le`: `normalizedMax M n s₀ s₁ ≤ u` whenever `s₀ ≤ u * M ^ n` and
  `s₁ ≤ u * M ^ (n + 1)`.
* `raw_profiles_step`: the one-step bound for the four raw recurrences in unnormalized form.
* `normalized_profiles_step`: the four raw recurrences imply the two normalized scalar recurrences.
* `coupled_profiles_bound`: solutions of the coupled recurrences satisfy `u n ≤ 2 * L` and
  `v n ≤ ε * L * (3 ^ n - 1)` for `n ≤ d`.
* `quantitative_profile_bounds`: under the budget `max r 16 / M * 3 ^ (d + 1) ≤ 2`, profiles
  satisfying the four recurrences obey `S n false ≤ 2 * L * M ^ n` and
  `S n true ≤ 2 * L * M ^ (n + 1)` for `n ≤ d`.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (files
  lean/OAI/Combinatorics/Sensitivity/{ProfileArithmetic,ScalarBounds,QuantitativeProfiles}.lean),
  via the complexitylib port [Schlesinger2026Sensitivity] at revision
  add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation

noncomputable section

namespace Internal

/-- Maximum of the two sensitivity bounds after their level-dependent normalization. -/
def normalizedMax (M : ℝ) (n : ℕ) (s₀ s₁ : ℝ) : ℝ :=
  max (s₀ / M ^ n) (s₁ / M ^ (n + 1))

/-- At zero inputs, the normalized maximum is `0`. -/
@[simp] theorem normalizedMax_zero_zero (M : ℝ) (n : ℕ) :
    normalizedMax M n 0 0 = 0 := by
  simp [normalizedMax]

/-- For `0 < M` and `0 ≤ s₀`, the normalized maximum is nonnegative. -/
private theorem normalizedMax_nonneg {M s₀ s₁ : ℝ} {n : ℕ}
    (hM : 0 < M) (hs₀ : 0 ≤ s₀) : 0 ≤ normalizedMax M n s₀ s₁ :=
  (div_nonneg hs₀ (pow_pos hM n).le).trans (le_max_left _ _)

/-- For `0 < M`, `s₀ ≤ normalizedMax M n s₀ s₁ * M ^ n`. -/
theorem le_normalizedMax_zero {M s₀ s₁ : ℝ} {n : ℕ} (hM : 0 < M) :
    s₀ ≤ normalizedMax M n s₀ s₁ * M ^ n := by
  exact (div_le_iff₀ (pow_pos hM n)).mp (le_max_left _ _)

/-- For `0 < M`, `s₁ ≤ normalizedMax M n s₀ s₁ * M ^ (n + 1)`. -/
theorem le_normalizedMax_one {M s₀ s₁ : ℝ} {n : ℕ} (hM : 0 < M) :
    s₁ ≤ normalizedMax M n s₀ s₁ * M ^ (n + 1) := by
  exact (div_le_iff₀ (pow_pos hM (n + 1))).mp (le_max_right _ _)

/-- For `0 < M`, if `s₀ ≤ u * M ^ n` and `s₁ ≤ u * M ^ (n + 1)`, then
`normalizedMax M n s₀ s₁ ≤ u`. -/
theorem normalizedMax_le {M s₀ s₁ u : ℝ} {n : ℕ} (hM : 0 < M)
    (h₀ : s₀ ≤ u * M ^ n) (h₁ : s₁ ≤ u * M ^ (n + 1)) :
    normalizedMax M n s₀ s₁ ≤ u := by
  exact max_le ((div_le_iff₀ (pow_pos hM n)).mpr h₀)
    ((div_le_iff₀ (pow_pos hM (n + 1))).mpr h₁)

/-- Unnormalized one-step bound: suppose `s₀ ≤ u * p`, `s₁ ≤ u * (p * M)`, `j₀ ≤ v * p`,
`j₁ ≤ v * (p * M)`, `r ≤ ε * M` and `16 ≤ ε * M`, and that the primed quantities satisfy the four
raw recurrences. Then `s₀'` and `s₁'` are at most `((1 + ε) * u + 3 * v)` times `p * M` and
`p * M * M` respectively, and `j₀'` and `j₁'` are at most `(ε * u + 3 * v)` times `p * M` and
`p * M * M` respectively. -/
theorem raw_profiles_step {M r ε u v p : ℝ}
    (hM : 0 < M) (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hεr : r ≤ ε * M) (hεt : 16 ≤ ε * M)
    {s₀ s₁ j₀ j₁ s₀' s₁' j₀' j₁' : ℝ}
    (hs₀ : s₀ ≤ u * p) (hs₁ : s₁ ≤ u * (p * M))
    (hj₀ : j₀ ≤ v * p) (hj₁ : j₁ ≤ v * (p * M))
    (hS₀ : s₀' ≤ 16 * s₀ + s₁ + 3 * j₁)
    (hS₁ : s₁' ≤ M ^ 2 * s₀ + r * s₁)
    (hJ₀ : j₀' ≤ 16 * s₀ + 3 * j₁)
    (hJ₁ : j₁' ≤ M ^ 2 * j₀ + r * s₁) :
    s₀' ≤ ((1 + ε) * u + 3 * v) * (p * M) ∧
    s₁' ≤ ((1 + ε) * u + 3 * v) * (p * M * M) ∧
    j₀' ≤ (ε * u + 3 * v) * (p * M) ∧
    j₁' ≤ (ε * u + 3 * v) * (p * M * M) := by
  have hvpMM : 0 ≤ v * (p * M * M) := by positivity
  have ht := mul_le_mul_of_nonneg_right hεt (mul_nonneg hu hp)
  have hr' := mul_le_mul_of_nonneg_right hεr (mul_nonneg hu (mul_nonneg hp hM.le))
  have a₁ := mul_le_mul_of_nonneg_left hs₀ (sq_nonneg M)
  have b₀ := mul_le_mul_of_nonneg_left hj₀ (sq_nonneg M)
  have c₁ := mul_le_mul_of_nonneg_left hs₁ hr
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- If `r / M ≤ ε`, `16 / M ≤ ε`, `s₀, j₀ ≥ 0` and the primed quantities satisfy the four raw
recurrences, then the normalized side maximum at level `n + 1` is at most `(1 + ε) * u + 3 * v` and
the normalized joint maximum at most `ε * u + 3 * v`, where `u = normalizedMax M n s₀ s₁` and
`v = normalizedMax M n j₀ j₁`. -/
theorem normalized_profiles_step {M r ε : ℝ} {n : ℕ}
    (hM : 0 < M) (hr : 0 ≤ r) (hεr : r / M ≤ ε) (hεt : 16 / M ≤ ε)
    {s₀ s₁ j₀ j₁ s₀' s₁' j₀' j₁' : ℝ} (hs₀ : 0 ≤ s₀) (hj₀ : 0 ≤ j₀)
    (hS₀ : s₀' ≤ 16 * s₀ + s₁ + 3 * j₁)
    (hS₁ : s₁' ≤ M ^ 2 * s₀ + r * s₁)
    (hJ₀ : j₀' ≤ 16 * s₀ + 3 * j₁)
    (hJ₁ : j₁' ≤ M ^ 2 * j₀ + r * s₁) :
    normalizedMax M (n + 1) s₀' s₁' ≤
      (1 + ε) * normalizedMax M n s₀ s₁ + 3 * normalizedMax M n j₀ j₁ ∧
    normalizedMax M (n + 1) j₀' j₁' ≤
      ε * normalizedMax M n s₀ s₁ + 3 * normalizedMax M n j₀ j₁ := by
  have hs₁b := le_normalizedMax_one (s₀ := s₀) (s₁ := s₁) (n := n) hM
  have hj₁b := le_normalizedMax_one (s₀ := j₀) (s₁ := j₁) (n := n) hM
  rw [pow_succ] at hs₁b hj₁b
  obtain ⟨a, b, c, d⟩ := raw_profiles_step hM (pow_pos hM n).le
    (normalizedMax_nonneg hM hs₀) (normalizedMax_nonneg hM hj₀) hr
    ((div_le_iff₀ hM).mp hεr) ((div_le_iff₀ hM).mp hεt)
    (le_normalizedMax_zero hM) hs₁b (le_normalizedMax_zero hM) hj₁b
    hS₀ hS₁ hJ₀ hJ₁
  constructor
  · apply normalizedMax_le hM <;> simpa only [pow_succ] using (by assumption)
  · apply normalizedMax_le hM <;> simpa only [pow_succ] using (by assumption)

/-- If `n ≤ d`, `0 ≤ ε`, `0 ≤ L` and `ε * 3 ^ (d + 1) ≤ 2`, then
`(3 / 2) * ε * L * (3 ^ n - 1) ≤ L`. -/
private theorem geometric_error_le {d n : ℕ} (hn : n ≤ d) {ε L : ℝ}
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hbudget : ε * 3 ^ (d + 1) ≤ 2) :
    (3 / 2 : ℝ) * ε * L * (3 ^ n - 1) ≤ L := by
  have hm := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hn) : (3 : ℝ) ^ (n + 1) ≤ 3 ^ (d + 1))
    hε).trans hbudget) hL
  rw [pow_succ] at hm; nlinarith [mul_nonneg hε hL]

/-- If `0 ≤ ε`, `0 ≤ L`, `ε * 3 ^ (d + 1) ≤ 2`, `u 0 ≤ L`, `v 0 ≤ 0`, and for all `n < d` both
`u (n + 1) ≤ (1 + ε) * u n + 3 * v n` and `v (n + 1) ≤ ε * u n + 3 * v n`, then `u n ≤ 2 * L` and
`v n ≤ ε * L * (3 ^ n - 1)` for all `n ≤ d`. -/
theorem coupled_profiles_bound (d : ℕ) (u v : ℕ → ℝ) (ε L : ℝ)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (hbudget : ε * 3 ^ (d + 1) ≤ 2)
    (hu0 : u 0 ≤ L) (hv0 : v 0 ≤ 0)
    (hu : ∀ n < d, u (n + 1) ≤ (1 + ε) * u n + 3 * v n)
    (hv : ∀ n < d, v (n + 1) ≤ ε * u n + 3 * v n) :
    ∀ n ≤ d, u n ≤ 2 * L ∧ v n ≤ ε * L * (3 ^ n - 1) := by
  have strong : ∀ n ≤ d,
      u n ≤ L + (3 / 2 : ℝ) * ε * L * (3 ^ n - 1) ∧
        v n ≤ ε * L * (3 ^ n - 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa using ⟨hu0, hv0⟩
    | succ n ih =>
      intro hn
      obtain ⟨hun, hvn⟩ := ih (by omega)
      have he := geometric_error_le (by omega : n ≤ d) hε hL hbudget
      have heu : ε * u n ≤ ε * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hε
      have hnu := hu n (by omega)
      have hnv := hv n (by omega)
      rw [pow_succ]
      constructor
      · nlinarith [mul_nonneg hε hL]
      · nlinarith
  intro n hn
  obtain ⟨hun, hvn⟩ := strong n hn
  exact ⟨by linarith [geometric_error_le hn hε hL hbudget], hvn⟩

/-- Suppose `0 < M`, `max r 16 / M * 3 ^ (d + 1) ≤ 2`, `S 0 false ≤ L`, `S 0 true ≤ L * M`,
`J 0 false = J 0 true = 0`, and for all `n < d` the profiles satisfy the four raw recurrences. Then
`S n false ≤ 2 * L * M ^ n` and `S n true ≤ 2 * L * M ^ (n + 1)` for all `n ≤ d`. -/
theorem quantitative_profile_bounds (d L M r : ℕ) (hM : 0 < M)
    (hbudget : ((max r 16 : ℕ) : ℝ) / M * 3 ^ (d + 1) ≤ 2)
    (S J : ℕ → Bool → ℕ)
    (hS₀ : S 0 false ≤ L) (hS₁ : S 0 true ≤ L * M)
    (hJ₀ : J 0 false = 0) (hJ₁ : J 0 true = 0)
    (hstepS₀ : ∀ n < d, S (n + 1) false ≤ 16 * S n false + S n true + 3 * J n true)
    (hstepS₁ : ∀ n < d, S (n + 1) true ≤ M ^ 2 * S n false + r * S n true)
    (hstepJ₀ : ∀ n < d, J (n + 1) false ≤ 16 * S n false + 3 * J n true)
    (hstepJ₁ : ∀ n < d, J (n + 1) true ≤ M ^ 2 * J n false + r * S n true) :
    ∀ n ≤ d, S n false ≤ 2 * L * M ^ n ∧ S n true ≤ 2 * L * M ^ (n + 1) := by
  let ε : ℝ := ((max r 16 : ℕ) : ℝ) / M
  let u : ℕ → ℝ := fun n => normalizedMax M n (S n false) (S n true)
  let v : ℕ → ℝ := fun n => normalizedMax M n (J n false) (J n true)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hε : 0 ≤ ε := by positivity
  have hεr : (r : ℝ) / M ≤ ε :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left r 16) hMr.le
  have hεt : (16 : ℝ) / M ≤ ε :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_right r 16) hMr.le
  have hu0 : u 0 ≤ L := normalizedMax_le hMr
    (by simpa using (Nat.cast_le (α := ℝ)).mpr hS₀)
    (by simpa [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hS₁)
  have hv0 : v 0 ≤ 0 := by simp [v, hJ₀, hJ₁]
  have hstep (n : ℕ) (hn : n < d) :
      u (n + 1) ≤ (1 + ε) * u n + 3 * v n ∧
      v (n + 1) ≤ ε * u n + 3 * v n := by
    apply normalized_profiles_step hMr (by positivity) hεr hεt (by positivity) (by positivity)
    · exact_mod_cast hstepS₀ n hn
    · exact_mod_cast hstepS₁ n hn
    · exact_mod_cast hstepJ₀ n hn
    · exact_mod_cast hstepJ₁ n hn
  have hb := coupled_profiles_bound d u v ε L hε (by positivity) hbudget hu0 hv0
    (fun n hn => (hstep n hn).1) (fun n hn => (hstep n hn).2)
  intro n hn
  have hu := (hb n hn).1
  have hzero := (le_normalizedMax_zero hMr).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  have hone := (le_normalizedMax_one hMr).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  exact ⟨by exact_mod_cast hzero, by exact_mod_cast hone⟩

end Internal

end

end Cslib.QueryComplexity.SensitivitySeparation
