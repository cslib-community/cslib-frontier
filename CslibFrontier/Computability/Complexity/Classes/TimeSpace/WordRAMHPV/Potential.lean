/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential and linear bit-space budget for Hopcroft–Paul–Valiant Word-RAM simulation

Elementary envelope `hpvGTilde`, recursive frame-unit potential `hpvPhi`, and computable integer
bound `hpvBudgetMax` giving the unconditional linear bit-space envelope for all `t` with `n ≤ t n`.

## Main definitions

* `Cslib.WordRAM.HPV.hpvGTilde`: envelope (`x / 8` on `(-∞, 256]`, `x / log₂ x` on `[256, ∞)`).
* `Cslib.WordRAM.HPV.hpvPhi`: exact recursive frame-unit potential `Φ(E)`.
* `Cslib.WordRAM.HPV.hpvBudgetMax`: computable integer upper bound on `hpvPhi`.

## Main results

* `Cslib.WordRAM.HPV.hpvPhi_mono`, `Cslib.WordRAM.HPV.hpvPhi_split`: monotonicity and Case 1 /
  Case 2 recurrence dichotomy for `hpvPhi`.
* `Cslib.WordRAM.HPV.hpvPhi_le_hpvBudgetMax`, `Cslib.WordRAM.HPV.div_log2_succ_mul_log2_le`,
  `Cslib.WordRAM.HPV.hpvBudgetMax_mul_unit_le`: linear bit-space collapse for all `n ≤ t n`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
-/

@[expose] public section

namespace Cslib.WordRAM.HPV

/-- Piecewise increasing envelope (`x / 8` on `(-∞, 256]`, `x / log₂ x` on `[256, ∞)`). -/
noncomputable def hpvGTilde (x : ℝ) : ℝ := if x ≤ 256 then x / 8 else x / Real.logb 2 x
private lemma hpvGTilde_of_le {x : ℝ} (hx : x ≤ 256) : hpvGTilde x = x / 8 := by
  simp only [hpvGTilde, hx, ↓reduceIte]
private lemma hpvGTilde_of_ge {x : ℝ} (hx : 256 ≤ x) : hpvGTilde x = x / Real.logb 2 x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · have h256 : Real.logb 2 256 = 8 := by
      simpa [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num] using Real.logb_two_pow 8
    simp only [hpvGTilde, le_refl, ↓reduceIte, h256]
  · simp only [hpvGTilde, not_le.mpr hlt, ↓reduceIte]
private lemma hpvGTilde_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hpvGTilde x := by
  rcases le_or_gt x 256 with h | h
  · rw [hpvGTilde_of_le h]
    linarith
  · rw [hpvGTilde_of_ge h.le]
    exact div_nonneg hx (Real.logb_pos one_lt_two (by linarith)).le
/-- `hpvGTilde` is monotone on `ℝ`. -/
theorem hpvGTilde_mono {x y : ℝ} (hxy : x ≤ y) : hpvGTilde x ≤ hpvGTilde y := by
  have hmono {a b : ℝ} (ha : 256 ≤ a) (hab : a ≤ b) : a / Real.logb 2 a ≤ b / Real.logb 2 b :=
    Real.div_logb_monoOn one_lt_two (Real.exp_one_lt_three.le.trans (by linarith))
      (Real.exp_one_lt_three.le.trans (by linarith)) hab
  rcases le_or_gt x 256 with hx | hx
  · rcases le_or_gt y 256 with hy | hy
    · rw [hpvGTilde_of_le hx, hpvGTilde_of_le hy]
      linarith
    · rw [hpvGTilde_of_le hx, hpvGTilde_of_ge hy.le]
      have h256 : x / 8 ≤ 256 / Real.logb 2 256 := by
        rw [← hpvGTilde_of_ge le_rfl, hpvGTilde_of_le le_rfl]
        linarith
      exact h256.trans (hmono le_rfl hy.le)
  · rw [hpvGTilde_of_ge hx.le, hpvGTilde_of_ge (by linarith)]
    exact hmono hx.le hxy

/-! ### Exact recursive budget potential `hpvPhi` and computable bound `hpvBudgetMax` -/

/-- Exact Hopcroft–Paul–Valiant Word-RAM frame-unit potential `Φ(E)` (`2, 1, 2`). -/
noncomputable def hpvPhi : ℕ → ℕ
  | 0 => 2
  | E + 1 => Nat.floor (96 * hpvGTilde (E + 1 : ℕ)) - 3
/-- Formula for `hpvPhi E` when `1 ≤ E`. -/
theorem hpvPhi_pos {E : ℕ} (hE : 1 ≤ E) : hpvPhi E = Nat.floor (96 * hpvGTilde E) - 3 := by
  rcases E with _ | E <;> [omega; rfl]
private lemma hpvPhi_one : hpvPhi 1 = 9 := by
  rw [hpvPhi_pos le_rfl, Nat.cast_one, hpvGTilde_of_le (by norm_num)]
  norm_num

/-- `hpvPhi` is monotone in `E`. -/
theorem hpvPhi_mono {E₁ E₂ : ℕ} (h : E₁ ≤ E₂) : hpvPhi E₁ ≤ hpvPhi E₂ := by
  rcases Nat.eq_zero_or_pos E₁ with rfl | h1
  · rcases Nat.eq_zero_or_pos E₂ with rfl | h2
    · exact le_rfl
    · exact (hpvPhi_one.symm ▸ (by decide : 2 ≤ 9)).trans (hpvPhi_mono h2)
  · rw [hpvPhi_pos h1, hpvPhi_pos (Nat.le_trans h1 h)]
    gcongr
    exact hpvGTilde_mono (by exact_mod_cast h)

private lemma hpvPhi_real_bounds {E : ℕ} (hE : 1 ≤ E) :
    96 * hpvGTilde E - 4 < (hpvPhi E : ℝ) ∧ (hpvPhi E : ℝ) ≤ 96 * hpvGTilde E - 3 := by
  have hA1 : 3 ≤ Nat.floor (96 * hpvGTilde E) := by
    have h1E := hpvPhi_mono hE
    rw [hpvPhi_one, hpvPhi_pos hE] at h1E
    omega
  rw [hpvPhi_pos hE, Nat.cast_sub hA1]
  have := Nat.sub_one_lt_floor (96 * hpvGTilde E)
  have := Nat.floor_le (a := 96 * hpvGTilde E) (by linarith [hpvGTilde_nonneg (Nat.cast_nonneg E)])
  exact ⟨by cast_linarith, by cast_linarith⟩

private lemma hpvPhi_half_step {E d : ℕ} (hE2 : 2 ≤ E)
    (h : (d : ℝ) < 96 * (hpvGTilde E - hpvGTilde (E / 2 : ℕ))) :
    d + hpvPhi (E / 2) ≤ hpvPhi E := by
  have := (hpvPhi_real_bounds (by omega : 1 ≤ E)).1
  have := (hpvPhi_real_bounds (by omega : 1 ≤ E / 2)).2
  exact Nat.lt_succ_iff.mp (by
    exact_mod_cast (by cast_linarith : ((d + hpvPhi (E / 2) : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ)))

private lemma hpvPhi_split_small {E M : ℕ} (hE1 : 1 ≤ E) (hE511 : E ≤ 511) (hM : M ≤ E) :
    M + hpvPhi (E / 2) + 2 ≤ hpvPhi E := by
  rcases eq_or_lt_of_le hE1 with rfl | hE2
  · have := hpvPhi_one
    change M + 2 + 2 ≤ hpvPhi 1
    omega
  have hghalf : hpvGTilde (E / 2 : ℕ) ≤ (E : ℝ) / 16 := by
    rw [hpvGTilde_of_le (by exact_mod_cast (by omega : E / 2 ≤ 256))]
    cast_linarith [Nat.mul_div_le E 2]
  have hgE : (E : ℝ) / 9 ≤ hpvGTilde E := by
    rcases le_or_gt E 256 with h256 | h256
    · rw [hpvGTilde_of_le (by exact_mod_cast h256)]
      cast_linarith
    · rw [hpvGTilde_of_ge (by exact_mod_cast h256.le)]
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.logb_pos one_lt_two (by cast_linarith))
        ((by simpa [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num] using Real.logb_two_pow 9 :
          Real.logb 2 512 = 9) ▸
            Real.logb_le_logb_of_le one_lt_two (by positivity) (by cast_linarith))
  have := hpvPhi_half_step hE2 (d := M + 2) (by cast_linarith)
  omega

private lemma hpvGTilde_le_div_sub_one_add {E : ℕ} (hE512 : 512 ≤ E) :
    let x := Real.logb 2 E
    9 ≤ x ∧ x * (x - 1) ≤ (E : ℝ) ∧
      ∀ y : ℝ, 0 ≤ y → hpvGTilde y ≤ (E : ℝ) / (x * (x - 1)) + y / (x - 1) := by
  intro x
  have hx9 : 9 ≤ x :=
    (by simpa [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num] using Real.logb_two_pow 9 :
      Real.logb 2 512 = 9) ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) (by cast_linarith)
  have hpow : ∀ u : ℝ, 0 ≤ u → (1 + 2 * u / 9) ^ 3 ≤ (2 : ℝ) ^ u := fun u hu => by
    have h3 := pow_le_pow_left₀ (by linarith) (show 1 + 2 * u / 9 ≤ Real.exp (u * Real.log 2 / 3) by
      nlinarith [Real.add_one_le_exp (u * Real.log 2 / 3), Real.log_two_gt_d9]) 3
    rw [← Real.exp_natCast_mul] at h3
    rw [Real.rpow_def_of_pos zero_lt_two]
    simpa [show (3 : ℝ) * (u * Real.log 2 / 3) = Real.log 2 * u by ring] using h3
  have hE_eq : (E : ℝ) = (2 : ℝ) ^ x :=
    (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
  have hge (y : ℝ) (hy : 256 ≤ y) : hpvGTilde y ≤ (E : ℝ) / (x * (x - 1)) + y / (x - 1) := by
    rw [hpvGTilde_of_ge hy]
    set z := Real.logb 2 y
    have hz8 : 8 ≤ z :=
      (by simpa [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num] using Real.logb_two_pow 8 :
        Real.logb 2 256 = 8) ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hy
    rcases le_or_gt (x - 1) z with hxz | hxz
    · linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ y) (by linarith) hxz,
        div_nonneg (Nat.cast_nonneg E) (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 1))]
    · set d := x - z
      have hyE : y * (2 : ℝ) ^ d = (E : ℝ) := by
        rw [hE_eq, show x = z + d by ring, Real.rpow_add zero_lt_two,
          Real.rpow_logb zero_lt_two (by norm_num) (by linarith)]
      have hmul : x * (d - 1) ≤ z * (2 : ℝ) ^ d := by
        have := hpow d (by linarith)
        have hpos : 0 ≤ (2 : ℝ) ^ d - d + 1 := by
          nlinarith [sq_nonneg (d - 9 / 8), pow_nonneg (by linarith : 0 ≤ d) 3]
        nlinarith [sq_nonneg (d - 9 / 2), pow_nonneg (by linarith : 0 ≤ d) 3,
          mul_nonneg (by linarith : 0 ≤ z - 8) hpos]
      suffices y / z - y / (x - 1) ≤ (E : ℝ) / (x * (x - 1)) by linarith
      rw [div_sub_div _ _ (by linarith) (by linarith), ← hyE,
        div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
      linarith [mul_le_mul_of_nonneg_left hmul
        (mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ x - 1))]
  refine ⟨hx9, ?_, fun y hy0 => ?_⟩
  · have : (E : ℝ) = 512 * (2 : ℝ) ^ (x - 9) := by
      rw [hE_eq, show x = (9 : ℝ) + (x - 9) by ring, Real.rpow_add zero_lt_two]
      norm_num
    nlinarith [hpow (x - 9) (by linarith), pow_nonneg (by linarith : 0 ≤ x - 9) 3]
  · rcases le_or_gt y 256 with hy256 | hy256
    · have h256 := hpvGTilde_of_le le_rfl ▸ hge 256 le_rfl
      have hle := mul_le_mul_of_nonneg_right hy256
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) (by linarith : (8 : ℝ) ≤ x - 1)))
      rw [hpvGTilde_of_le hy256]
      simp only [mul_sub, mul_one_div] at hle
      linarith
    · exact hge y hy256.le

/-- **Case 1 / Case 2 recurrence dichotomy for `hpvPhi`:** for any 3-way split
`E₁ + E₂ + M ≤ E` with `1 ≤ E`, either Case 1 fits
(`M + hpvPhi (E / 2) + 2 ≤ hpvPhi E`) or Case 2 fits (`hpvPhi E₁ + hpvPhi E₂ + 2 ≤ hpvPhi E`). -/
theorem hpvPhi_split {E E₁ E₂ M : ℕ} (hE1 : 1 ≤ E) (hsum : E₁ + E₂ + M ≤ E) :
    M + hpvPhi (E / 2) + 2 ≤ hpvPhi E ∨ hpvPhi E₁ + hpvPhi E₂ + 2 ≤ hpvPhi E := by
  rcases le_or_gt E 511 with hE511 | hE512
  · exact Or.inl (hpvPhi_split_small hE1 hE511 (by omega))
  set x : ℝ := Real.logb 2 E
  obtain ⟨hx9, hxE, hlin⟩ := hpvGTilde_le_div_sub_one_add (by omega : 512 ≤ E)
  have hgE : hpvGTilde E = (E : ℝ) / x := hpvGTilde_of_ge (by cast_linarith)
  by_cases hM : (M : ℝ) ≤ 3 * (E : ℝ) / x
  · left
    have h1 := hpvGTilde_mono (show ((E / 2 : ℕ) : ℝ) ≤ (E : ℝ) / 2 by
      cast_linarith [Nat.mul_div_le E 2])
    rw [hpvGTilde_of_ge (by cast_linarith : (256 : ℝ) ≤ (E : ℝ) / 2),
      Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two] at h1
    have h2 := (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ E / 2) (by positivity)
      (by linarith : 8 / 9 * x ≤ x - 1)).trans_eq
        (by ring : (E : ℝ) / 2 / (8 / 9 * x) = 9 / 16 * ((E : ℝ) / x))
    have h8 : 8 ≤ (E : ℝ) / x := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    rw [mul_div_assoc] at hM
    have := hpvPhi_half_step (by omega : 2 ≤ E) (d := M + 2) (by cast_linarith)
    omega
  right
  have h1E : 1 ≤ (E : ℝ) / (x * (x - 1)) :=
    (one_le_div (mul_pos (by linarith) (by linarith))).mpr hxE
  have hphi_le : ∀ a : ℕ, (hpvPhi a : ℝ) ≤ 96 * ((E : ℝ) / (x * (x - 1)) + (a : ℝ) / (x - 1)) - 3 :=
    fun a => by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · change (2 : ℝ) ≤ _
        simp only [Nat.cast_zero, zero_div, add_zero]
        linarith
      · linarith [(hpvPhi_real_bounds ha).2, hlin a (Nat.cast_nonneg a)]
  have hsum_le : (E₁ : ℝ) / (x - 1) + (E₂ : ℝ) / (x - 1) ≤ ((E : ℝ) - 3 * E / x) / (x - 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by cast_linarith) (by linarith)
  have hexact : 2 * ((E : ℝ) / (x * (x - 1))) + ((E : ℝ) - 3 * E / x) / (x - 1) = E / x := by
    field_simp [(show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
    ring
  have hlt : hpvPhi E₁ + hpvPhi E₂ + 2 < hpvPhi E + 1 := by
    have := hphi_le E₁
    have := hphi_le E₂
    have := (hpvPhi_real_bounds (by omega : 1 ≤ E)).1
    exact_mod_cast (by cast_linarith :
      ((hpvPhi E₁ + hpvPhi E₂ + 2 : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ))
  omega

/-- Pure integer upper bound on `hpvPhi T`, computable in `O(log T)` space. -/
def hpvBudgetMax (T : ℕ) : ℕ := 192 * (T / (Nat.log2 T + 1)) + 3074

/-- `hpvPhi E` is bounded above by `hpvBudgetMax T` for `E ≤ T`. -/
theorem hpvPhi_le_hpvBudgetMax {E T : ℕ} (hET : E ≤ T) : hpvPhi E ≤ hpvBudgetMax T := by
  refine (hpvPhi_mono hET).trans ?_
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [hpvPhi, hpvBudgetMax]
  have hub := (hpvPhi_real_bounds hTpos).2
  unfold hpvBudgetMax
  rcases le_or_gt T 256 with hT256 | hT256
  · rw [hpvGTilde_of_le (by exact_mod_cast hT256)] at hub
    have : hpvPhi T ≤ 3072 := by
      exact_mod_cast (by cast_linarith : (hpvPhi T : ℝ) ≤ ((3072 : ℕ) : ℝ))
    omega
  · rw [hpvGTilde_of_ge (by exact_mod_cast hT256.le)] at hub
    set L := Nat.log2 T
    set q := T / (L + 1)
    have hlog_ge : (L : ℝ) ≤ Real.logb 2 T := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.log2_self_le (by omega)
    have hlog_pos : 1 ≤ L := by
      dsimp only [L]
      rw [Nat.log2_eq_log_two]
      exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
    have hT_le : T ≤ (2 * q + 1) * L := by
      have : (L + 1) * q + T % (L + 1) = T := Nat.div_add_mod T (L + 1)
      nlinarith [Nat.mod_lt T (by omega : 0 < L + 1)]
    have hdiv_r : (T : ℝ) / Real.logb 2 T ≤ ((2 * q + 1 : ℕ) : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hlog_pos) hlog_ge).trans
        ((div_le_iff₀ (by exact_mod_cast hlog_pos)).mpr (by exact_mod_cast hT_le))
    have : hpvPhi T ≤ 96 * (2 * q + 1) := by
      exact_mod_cast (by cast_linarith : (hpvPhi T : ℝ) ≤ ((96 * (2 * q + 1) : ℕ) : ℝ))
    omega

/-- Pure-`ℕ` early-halt absorption: `(T / (log₂ T + 1)) * (log₂ n + 1) ≤ 3 * T + n`. -/
theorem div_log2_succ_mul_log2_le (T n : ℕ) :
    (T / (Nat.log2 T + 1)) * (Nat.log2 n + 1) ≤ 3 * T + n := by
  rcases le_or_gt (Nat.log2 n) (2 * (Nat.log2 T + 1)) with hle | hgt
  · nlinarith [Nat.div_mul_le_self T (Nat.log2 T + 1)]
  set m := Nat.log2 n
  have hn_ne : n ≠ 0 := fun h => by simp [m, h] at hgt
  have hm_le : m + 1 ≤ 2 ^ (m - (Nat.log2 T + 1)) := by
    have h1 : m + 1 ≤ 2 ^ (m / 2 + 1) := by
      have := Nat.lt_two_pow_self (n := m / 2)
      rw [pow_succ]
      omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : T * (m + 1) ≤ 2 ^ m :=
    (Nat.mul_le_mul Nat.lt_log2_self.le hm_le).trans_eq (by
      rw [← pow_add]
      congr 1
      omega)
  exact ((Nat.mul_le_mul_right _ (Nat.div_le_self T _)).trans
    (hprod.trans (Nat.log2_self_le hn_ne))).trans (Nat.le_add_left _ _)

/-- **Linear bit-space collapse:** for `n ≤ t n` and `T ≤ 2 * (c * t n + c) + 2`,
`hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) ≤ K * t n + K`. -/
theorem hpvBudgetMax_mul_unit_le (k c C : ℕ) :
    ∃ K : ℕ, ∀ (t : ℕ → ℕ) (n T : ℕ), n ≤ t n → T ≤ 2 * (c * t n + c) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) ≤ K * t n + K := by
  set U := k + 3 + C
  refine ⟨3266 * U * (6 * c + 7), fun t n T hnt hT => ?_⟩
  have hlogW : logWidth k n = k * (Nat.log2 n + 1) := by rw [logWidth, Nat.log2_eq_log_two]
  have hlogT2 : Nat.log2 (T + 2) ≤ Nat.log2 T + 2 :=
    Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr (by
      have := Nat.lt_log2_self (n := T)
      have := Nat.one_le_two_pow (n := Nat.log2 T + 1)
      rw [Nat.succ_eq_add_one, show Nat.log2 T + 2 + 1 = (Nat.log2 T + 1) + 2 by omega, pow_add]
      omega))
  set q := T / (Nat.log2 T + 1)
  have h1 : q * (logWidth k n + Nat.log2 (T + 2) + C) ≤ U * (3 * T + n) := by
    rw [hlogW]
    dsimp only [U, q]
    nlinarith [Nat.mul_le_mul_left k (div_log2_succ_mul_log2_le T n),
      Nat.div_mul_le_self T (Nat.log2 T + 1),
      Nat.mul_le_mul_left (1 + C) (Nat.div_le_self T (Nat.log2 T + 1)),
      Nat.mul_le_mul_left (T / (Nat.log2 T + 1))
        (by omega : Nat.log2 (T + 2) + C ≤ (Nat.log2 T + 1) + (1 + C))]
  have h2 : logWidth k n + Nat.log2 (T + 2) + C ≤ U * (3 * T + n + 1) := by
    rw [hlogW]
    dsimp only [U]
    nlinarith [Nat.log2_le_self n, Nat.log2_le_self T]
  unfold hpvBudgetMax
  change (192 * q + 3074) * (logWidth k n + Nat.log2 (T + 2) + C) ≤ _
  nlinarith [Nat.mul_le_mul_left (3266 * U) (by nlinarith :
    3 * T + n + 1 ≤ (6 * c + 7) * t n + (6 * c + 7))]

end Cslib.WordRAM.HPV
