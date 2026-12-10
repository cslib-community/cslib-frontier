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
import Mathlib.Data.Nat.Log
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
private lemma logb_two_256 : Real.logb 2 256 = 8 := by
  simpa [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num] using Real.logb_two_pow 8
private lemma logb_two_512 : Real.logb 2 512 = 9 := by
  simpa [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num] using Real.logb_two_pow 9
private lemma hpvGTilde_of_le {x : ℝ} (hx : x ≤ 256) : hpvGTilde x = x / 8 := by
  simp only [hpvGTilde, hx, ↓reduceIte]
private lemma hpvGTilde_of_ge {x : ℝ} (hx : 256 ≤ x) : hpvGTilde x = x / Real.logb 2 x := by
  rcases eq_or_lt_of_le hx with rfl | hlt; · simp [hpvGTilde, logb_two_256]
  simp [hpvGTilde, not_le.mpr hlt]
private lemma hpvGTilde_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hpvGTilde x := by
  rcases le_or_gt x 256 with h | h; · rw [hpvGTilde_of_le h]; linarith
  rw [hpvGTilde_of_ge h.le]; exact div_nonneg hx (Real.logb_pos one_lt_two (by linarith)).le
private lemma div_logb_two_mono {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    x / Real.logb 2 x ≤ y / Real.logb 2 y := by
  have hx0 : 0 < x := (by linarith); have hy0 : 0 < y := by linarith
  have hlogx1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_three]
  have hlogy : 0 < Real.log y := by linarith [Real.log_le_log hx0 hxy]
  have hsub : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have hmul : x * (Real.log y - Real.log x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left hsub hx0.le
    have : x * (y / x - 1) = y - x := (by field_simp [hx0.ne']); linarith
  have hdiv : x / Real.log x ≤ y / Real.log y :=
    (div_le_div_iff₀ (by linarith) hlogy).2 (by nlinarith)
  rw [Real.logb, Real.logb, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm x, mul_comm y,
    mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv (Real.log_pos one_lt_two).le
/-- `hpvGTilde` is monotone on `ℝ`. -/
theorem hpvGTilde_mono {x y : ℝ} (hxy : x ≤ y) : hpvGTilde x ≤ hpvGTilde y := by
  rcases le_or_gt x 256 with hx256 | hx256
  · rcases le_or_gt y 256 with hy256 | hy256
    · rw [hpvGTilde_of_le hx256, hpvGTilde_of_le hy256]
      linarith
    · rw [hpvGTilde_of_le hx256, hpvGTilde_of_ge hy256.le]
      exact (show x / 8 ≤ 256 / Real.logb 2 256 by rw [logb_two_256]; linarith).trans
        (div_logb_two_mono (by norm_num) hy256.le)
  · rw [hpvGTilde_of_ge hx256.le, hpvGTilde_of_ge (by linarith)]
    exact div_logb_two_mono (by linarith) hxy

private lemma hpvGTilde_half_gap {E : ℕ} (hE512 : 512 ≤ E) :
    (7 / 16 : ℝ) * ((E : ℝ) / Real.logb 2 E) ≤ hpvGTilde E - hpvGTilde (E / 2 : ℕ) ∧
      56 ≤ (E : ℝ) / Real.logb 2 E := by
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hghalf : hpvGTilde (E / 2 : ℕ) ≤ ((E : ℝ) / 2) / (x - 1) := by
    have h1 := hpvGTilde_mono (show ((E / 2 : ℕ) : ℝ) ≤ (E : ℝ) / 2 by
      have : (2 : ℝ) * ((E / 2 : ℕ) : ℝ) ≤ E := by exact_mod_cast Nat.mul_div_le E 2
      linarith)
    rwa [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ (E : ℝ) / 2),
      Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two] at h1
  have hgE : hpvGTilde E = (E : ℝ) / x := hpvGTilde_of_ge (by linarith)
  have hfrac : 7 / (16 * x) ≤ 1 / x - 1 / (2 * (x - 1)) := by
    have hsub : 1 / x - 1 / (2 * (x - 1)) - 7 / (16 * x) = (x - 9) / (16 * x * (x - 1)) := by
      field_simp [(show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
      ring
    have : 0 ≤ (x - 9) / (16 * x * (x - 1)) :=
      div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  have hgap : (7 / 16 : ℝ) * ((E : ℝ) / x) ≤ hpvGTilde E - hpvGTilde (E / 2 : ℕ) := by
    have h1 : (E : ℝ) / x - ((E : ℝ) / 2) / (x - 1) = (E : ℝ) * (1 / x - 1 / (2 * (x - 1))) := by
      field_simp [(show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
    have h3 : (E : ℝ) * (7 / (16 * x)) = (7 / 16 : ℝ) * ((E : ℝ) / x) := by ring
    linarith [mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ E)]
  have hm := div_logb_two_mono (by norm_num : (4 : ℝ) ≤ 512) hEr
  rw [logb_two_512] at hm
  exact ⟨hgap, by linarith⟩

/-! ### Exact recursive budget potential `hpvPhi` and computable bound `hpvBudgetMax` -/

/-- Exact Hopcroft–Paul–Valiant Word-RAM frame-unit potential `Φ(E)` (`2, 1, 2`). -/
noncomputable def hpvPhi : ℕ → ℕ
  | 0 => 2
  | E + 1 => Nat.floor (96 * hpvGTilde (E + 1 : ℕ)) - 3
private theorem hpvPhi_zero : hpvPhi 0 = 2 := rfl
/-- Formula for `hpvPhi E` when `1 ≤ E`. -/
theorem hpvPhi_pos {E : ℕ} (hE : 1 ≤ E) : hpvPhi E = Nat.floor (96 * hpvGTilde E) - 3 := by
  rcases E with _ | E <;> [omega; rfl]
private lemma hpvPhi_one : hpvPhi 1 = 9 := by
  rw [hpvPhi_pos le_rfl, Nat.cast_one, hpvGTilde_of_le (by norm_num)]
  norm_num

/-- `hpvPhi` is monotone in `E`. -/
theorem hpvPhi_mono {E₁ E₂ : ℕ} (h : E₁ ≤ E₂) : hpvPhi E₁ ≤ hpvPhi E₂ := by
  have hpos : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → hpvPhi a ≤ hpvPhi b := fun ha hab => by
    rw [hpvPhi_pos ha, hpvPhi_pos (ha.trans hab)]
    exact Nat.sub_le_sub_right (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (hpvGTilde_mono (by exact_mod_cast hab)) (by norm_num))) _
  rcases Nat.eq_zero_or_pos E₁ with rfl | h1
  · rcases Nat.eq_zero_or_pos E₂ with rfl | h2
    · exact le_rfl
    · have := hpvPhi_one
      have := hpos le_rfl h2
      rw [hpvPhi_zero]
      omega
  · exact hpos h1 h

private lemma hpvPhi_real_bounds {E : ℕ} (hE : 1 ≤ E) :
    96 * hpvGTilde E - 4 < (hpvPhi E : ℝ) ∧ (hpvPhi E : ℝ) ≤ 96 * hpvGTilde E - 3 := by
  have hA1 : 3 ≤ Nat.floor (96 * hpvGTilde E) := by
    have h1 := hpvPhi_one
    have h1E := hpvPhi_mono hE
    rw [hpvPhi_pos hE] at h1E
    omega
  rw [hpvPhi_pos hE, Nat.cast_sub hA1]
  have hnn : 0 ≤ (96 : ℝ) * hpvGTilde E :=
    mul_nonneg (by norm_num) (hpvGTilde_nonneg (by positivity))
  have hlt := Nat.sub_one_lt_floor (96 * hpvGTilde E)
  have hle := Nat.floor_le hnn
  exact ⟨by cast_linarith, by cast_linarith⟩

private lemma hpvPhi_half_step {E d : ℕ} (hE2 : 2 ≤ E)
    (h : (d : ℝ) < 96 * (hpvGTilde E - hpvGTilde (E / 2 : ℕ))) :
    d + hpvPhi (E / 2) ≤ hpvPhi E := by
  have hlb := (hpvPhi_real_bounds (by omega : 1 ≤ E)).1
  have hub := (hpvPhi_real_bounds (by omega : 1 ≤ E / 2)).2
  have hba := hpvPhi_mono (Nat.div_le_self E 2)
  have hcast : ((hpvPhi E - hpvPhi (E / 2) + 1 : ℕ) : ℝ) =
      (hpvPhi E : ℝ) - (hpvPhi (E / 2) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hba]
  have hlt : d < hpvPhi E - hpvPhi (E / 2) + 1 := by
    exact_mod_cast (by linarith : (d : ℝ) < ((hpvPhi E - hpvPhi (E / 2) + 1 : ℕ) : ℝ))
  omega

private lemma hpvPhi_split_small {E M : ℕ} (hE1 : 1 ≤ E) (hE511 : E ≤ 511) (hM : M ≤ E) :
    M + hpvPhi (E / 2) + 2 ≤ hpvPhi E := by
  rcases eq_or_lt_of_le hE1 with rfl | hE2
  · have := hpvPhi_one
    rw [show (1 : ℕ) / 2 = 0 by decide, hpvPhi_zero]
    omega
  have hghalf : hpvGTilde (E / 2 : ℕ) ≤ (E : ℝ) / 16 := by
    rw [hpvGTilde_of_le (by exact_mod_cast (by omega : E / 2 ≤ 256))]
    have : (2 : ℝ) * ((E / 2 : ℕ) : ℝ) ≤ E := by exact_mod_cast Nat.mul_div_le E 2
    linarith
  have hgE : (E : ℝ) / 9 ≤ hpvGTilde E := by
    rcases le_or_gt E 256 with h256 | h256
    · rw [hpvGTilde_of_le (by exact_mod_cast h256)]
      linarith [(by positivity : (0 : ℝ) ≤ E)]
    · rw [hpvGTilde_of_ge (by exact_mod_cast h256.le)]
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < E)))
        (logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by exact_mod_cast (by omega : E ≤ 512)))
  have hstep := hpvPhi_half_step hE2 (d := M + 2) (by cast_linarith)
  omega

private lemma two_pow_lower_quad (k : ℕ) {a : ℝ} (ha : (k : ℝ) ≤ a) :
    ((2 : ℝ) ^ k) * (1 + (a - k) * (2 / 3) + ((a - k) * (2 / 3)) ^ 2 / 4) ≤ (2 : ℝ) ^ a := by
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : (a - k) * (2 / 3) ≤ (a - k) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have h1 : 1 + (a - k) * (2 / 3) / 2 ≤ Real.exp ((a - k) * Real.log 2 / 2) := by
    linarith [Real.add_one_le_exp ((a - k) * Real.log 2 / 2)]
  have hsq : (1 + (a - k) * (2 / 3) / 2) ^ 2 ≤ (Real.exp ((a - k) * Real.log 2 / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * ((a - k) * Real.log 2 / 2) =
      (a - k) * Real.log 2 by push_cast; ring] at hsq
  have hpow : ((2 : ℝ) ^ k) * Real.exp ((a - k) * Real.log 2) = (2 : ℝ) ^ a := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) a,
      show a * Real.log 2 = (k : ℝ) * Real.log 2 + (a - k) * Real.log 2 by ring,
      Real.exp_add, Real.exp_natCast_mul, Real.exp_log zero_lt_two]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

private lemma hpvGTilde_le_div_sub_one_of_gt_half {E : ℕ} (hE512 : 512 ≤ E) {y : ℝ}
    (hy : (E : ℝ) / 2 < y) :
    hpvGTilde y ≤ y / (Real.logb 2 E - 1) := by
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ Real.logb 2 E :=
    logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  rw [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ y)]
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (E : ℝ) / 2) hy.le
  rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two] at hlog
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) hlog

private lemma hpvGTilde_le_div_sub_one_add {E : ℕ} (hE512 : 512 ≤ E) {y : ℝ}
    (hy0 : 0 ≤ y) (hy8 : y ≤ (E : ℝ) / 8) :
    hpvGTilde y ≤ 2 * (E : ℝ) / (Real.logb 2 E * (Real.logb 2 E - 1)) +
      y / (Real.logb 2 E - 1) := by
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hle8 : hpvGTilde y ≤ y / 8 := by
    rcases le_or_gt y 256 with h | h
    · rw [hpvGTilde_of_le h]
    · rw [hpvGTilde_of_ge h.le]
      exact div_le_div_of_nonneg_left hy0 (by norm_num)
        (logb_two_256 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) h.le)
  rcases le_or_gt y (16 * (E : ℝ) / (x * (x - 1))) with hy_lo | hy_hi
  · have hdiv8 : 16 * (E : ℝ) / (x * (x - 1)) / 8 = 2 * (E : ℝ) / (x * (x - 1)) := by ring
    have : 0 ≤ y / (x - 1) := div_nonneg hy0 (by linarith)
    linarith
  have hx11 : 11 < x := by
    have hmul : 16 * (E : ℝ) < (E : ℝ) / 8 * (x * (x - 1)) :=
      (div_lt_iff₀ (mul_pos (by linarith) (by linarith))).mp (hy_hi.trans_le hy8)
    have h128 : 128 < x * (x - 1) := by nlinarith
    nlinarith
  have hE_eq : (E : ℝ) = (2 : ℝ) ^ x :=
    (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
  have h256 : 256 < y := by
    have hq := two_pow_lower_quad 11 hx11.le
    rw [← hE_eq] at hq
    norm_num at hq
    have h256_lt : (256 : ℝ) < 16 * (E : ℝ) / (x * (x - 1)) :=
      (lt_div_iff₀ (mul_pos (by linarith) (by linarith))).mpr (by nlinarith)
    linarith
  rw [hpvGTilde_of_ge h256.le]
  set t : ℝ := (E : ℝ) / y
  have ht8 : 8 ≤ t := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have ht_hi : t < x * (x - 1) / 16 := by
    have hmul : 16 * (E : ℝ) < y * (x * (x - 1)) :=
      (div_lt_iff₀ (mul_pos (by linarith) (by linarith))).mp hy_hi
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  have hlogt_half : Real.logb 2 t ≤ x / 2 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    have hq := two_pow_lower_quad 5 (by linarith : ((5 : ℕ) : ℝ) ≤ x / 2)
    norm_num at hq
    nlinarith
  have hlogt_sub : Real.logb 2 t - 1 ≤ t := by
    have h1 : Real.logb 2 t - 1 = Real.log (t / 2) / Real.log 2 := by
      rw [← Real.logb_self_eq_one one_lt_two, ← Real.logb_div (by linarith) (by norm_num),
        Real.logb]
    have h2 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h3 : Real.log (t / 2) / Real.log 2 ≤ (t / 2 - 1) / (1 / 2) :=
      div_le_div₀ (by linarith) h2 (by norm_num) (by linarith [Real.log_two_gt_d9])
    linarith
  have hlogy : Real.logb 2 y = x - Real.logb 2 t := by
    have hy_eq : y = (E : ℝ) / t := by dsimp only [t]; field_simp [(show y ≠ 0 by linarith)]
    rw [hy_eq, Real.logb_div (by positivity) (by linarith)]
  have hdiff : y / Real.logb 2 y - y / (x - 1) =
      y * (Real.logb 2 t - 1) / (Real.logb 2 y * (x - 1)) := by
    field_simp [(show Real.logb 2 y ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
    linarith
  have hnum : y * (Real.logb 2 t - 1) ≤ (E : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogt_sub hy0).trans_eq (mul_div_cancel₀ (E : ℝ) (by linarith))
  have hdiv := div_le_div₀ (by positivity) hnum
    (mul_pos (by linarith : (0 : ℝ) < x / 2) (by linarith : (0 : ℝ) < x - 1))
    (mul_le_mul_of_nonneg_right (by linarith : x / 2 ≤ Real.logb 2 y) (by linarith : 0 ≤ x - 1))
  have heq : (E : ℝ) / ((x / 2) * (x - 1)) = 2 * (E : ℝ) / (x * (x - 1)) := by
    field_simp [(show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
  linarith

private lemma hpvGTilde_add_le_of_large {E E₁ E₂ : ℕ} (hE512 : 512 ≤ E)
    (hsum_lt : ((E₁ + E₂ : ℕ) : ℝ) < (E : ℝ) * (1 - 3 / Real.logb 2 E)) :
    hpvGTilde E₁ + hpvGTilde E₂ ≤ hpvGTilde E := by
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hlog8 : Real.logb 2 ((E : ℝ) / 8) = x - 3 := by
    have h8 : Real.logb 2 8 = 3 := by
      simpa [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num] using Real.logb_two_pow 3
    rw [Real.logb_div (by positivity) (by norm_num), h8]
  have hgt_div : ∀ {y : ℝ}, (E : ℝ) / 8 ≤ y → hpvGTilde y ≤ y / (x - 3) := fun {y} hy => by
    rcases le_or_gt y 256 with h256 | h256
    · rw [hpvGTilde_of_le h256]
      have h2048 : Real.logb 2 2048 = 11 := by
        simpa [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num] using Real.logb_two_pow 11
      have hx11 : x ≤ 11 := h2048 ▸ Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by linarith : (E : ℝ) ≤ 2048)
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · rw [hpvGTilde_of_ge h256.le]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith)
        (hlog8 ▸ Real.logb_le_logb_of_le one_lt_two (by linarith) hy)
  rw [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ E)]
  have hasym : ∀ {a b : ℕ}, ((a + b : ℕ) : ℝ) < (E : ℝ) * (1 - 3 / x) → (b : ℝ) ≤ (E : ℝ) / 8 →
      hpvGTilde a + hpvGTilde b ≤ (E : ℝ) / x := fun {a b} hab hb => by
    rcases le_or_gt (a : ℝ) ((E : ℝ) / 2) with ha_le | ha_gt
    · have ha' := hpvGTilde_mono ha_le
      rw [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ (E : ℝ) / 2),
        Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two] at ha'
      have hb' := (hpvGTilde_mono hb).trans (hgt_div le_rfl)
      have h1d : (E : ℝ) / 2 / (x - 1) ≤ (E : ℝ) / 2 / (x - 3) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      have hsub : (E : ℝ) / x - ((E : ℝ) / 2 / (x - 3) + (E : ℝ) / 8 / (x - 3)) =
          (E : ℝ) * (3 * x - 24) / (8 * x * (x - 3)) := by
        field_simp [(show x ≠ 0 by linarith), (show x - 3 ≠ 0 by linarith)]
        ring
      have : 0 ≤ (E : ℝ) * (3 * x - 24) / (8 * x * (x - 3)) :=
        div_nonneg (mul_nonneg (by positivity) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      linarith
    · have ha' := hpvGTilde_le_div_sub_one_of_gt_half hE512 ha_gt
      have hb' := hpvGTilde_le_div_sub_one_add hE512 (Nat.cast_nonneg b) hb
      have hsum_ab : (a : ℝ) / (x - 1) + (b : ℝ) / (x - 1) ≤ (E : ℝ) * (1 - 3 / x) / (x - 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_add] using hab.le) (by linarith)
      have hexact : (E : ℝ) * (1 - 3 / x) / (x - 1) + 2 * (E : ℝ) / (x * (x - 1)) =
          (E : ℝ) / x := by
        field_simp [(show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
        ring
      linarith
  rcases le_or_gt (E₁ : ℝ) ((E : ℝ) / 8) with h1s | h1l
  · rw [add_comm]
    exact hasym (by rwa [add_comm]) h1s
  rcases le_or_gt (E₂ : ℝ) ((E : ℝ) / 8) with h2s | h2l
  · exact hasym hsum_lt h2s
  have h1g := hgt_div h1l.le
  have h2g := hgt_div h2l.le
  have hnum : ((E₁ : ℝ) + (E₂ : ℝ)) / (x - 3) ≤ (E : ℝ) * (1 - 3 / x) / (x - 3) :=
    div_le_div_of_nonneg_right (by simpa only [Nat.cast_add] using hsum_lt.le) (by linarith)
  have hexact : (E : ℝ) * (1 - 3 / x) / (x - 3) = (E : ℝ) / x := by
    field_simp [(show x ≠ 0 by linarith), (show x - 3 ≠ 0 by linarith)]
  have hadd : (E₁ : ℝ) / (x - 3) + (E₂ : ℝ) / (x - 3) = ((E₁ : ℝ) + (E₂ : ℝ)) / (x - 3) := by ring
  linarith

private lemma hpvPhi_add_four_le_of_large {E E' : ℕ} (hE512 : 512 ≤ E)
    (hE'_lt : (E' : ℝ) < (E : ℝ) * (1 - 3 / Real.logb 2 E)) :
    hpvPhi E' + 4 ≤ hpvPhi E := by
  rcases Nat.eq_zero_or_pos E' with rfl | hE'
  · have := hpvPhi_one
    have := hpvPhi_mono (by omega : 1 ≤ E)
    rw [hpvPhi_zero]
    omega
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hgap : hpvGTilde E' + 1 ≤ hpvGTilde E := by
    rcases le_or_gt (E' : ℝ) ((E : ℝ) / 2) with hle | hgt
    · have hle' : E' ≤ E / 2 := by
        have : 2 * E' ≤ E := by exact_mod_cast (by linarith : (2 : ℝ) * (E' : ℝ) ≤ (E : ℝ))
        omega
      have := hpvGTilde_mono (by exact_mod_cast hle' : (E' : ℝ) ≤ ((E / 2 : ℕ) : ℝ))
      obtain ⟨hg, hEx⟩ := hpvGTilde_half_gap hE512
      linarith
    · have hE'_le := hpvGTilde_le_div_sub_one_of_gt_half hE512 hgt
      have hq := two_pow_lower_quad 9 hx9
      rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)] at hq
      norm_num at hq
      have h2E : 1 ≤ 2 * (E : ℝ) / (x * (x - 1)) :=
        (one_le_div (mul_pos (by linarith) (by linarith))).mpr (by nlinarith)
      have hdiv : (E' : ℝ) / (x - 1) ≤ (E : ℝ) * (1 - 3 / x) / (x - 1) :=
        div_le_div_of_nonneg_right hE'_lt.le (by linarith)
      have hexact : (E : ℝ) / x - (E : ℝ) * (1 - 3 / x) / (x - 1) =
          2 * (E : ℝ) / (x * (x - 1)) := by
        field_simp [(show x ≠ 0 by linarith), (show x - 1 ≠ 0 by linarith)]
        ring
      rw [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ E)]
      linarith
  have hub := (hpvPhi_real_bounds hE').2
  have hlb := (hpvPhi_real_bounds (by omega : 1 ≤ E)).1
  have hlt : hpvPhi E' + 4 < hpvPhi E + 1 := by
    exact_mod_cast (by cast_linarith :
      ((hpvPhi E' + 4 : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ))
  omega

/-- **Case 1 / Case 2 recurrence dichotomy for `hpvPhi`:** for any 3-way split
`E₁ + E₂ + M ≤ E` with `1 ≤ E`, either Case 1 fits
(`M + hpvPhi (E / 2) + 2 ≤ hpvPhi E`) or Case 2 fits (`hpvPhi E₁ + hpvPhi E₂ + 2 ≤ hpvPhi E`). -/
theorem hpvPhi_split {E E₁ E₂ M : ℕ} (hE1 : 1 ≤ E) (hsum : E₁ + E₂ + M ≤ E) :
    M + hpvPhi (E / 2) + 2 ≤ hpvPhi E ∨ hpvPhi E₁ + hpvPhi E₂ + 2 ≤ hpvPhi E := by
  rcases le_or_gt E 511 with hE511 | hE512
  · exact Or.inl (hpvPhi_split_small hE1 hE511 (by omega))
  set x : ℝ := Real.logb 2 E
  obtain ⟨hgap, hEx⟩ := hpvGTilde_half_gap (by omega : 512 ≤ E)
  by_cases hM : (M : ℝ) ≤ 3 * (E : ℝ) / x
  · left
    have hstep := hpvPhi_half_step (by omega : 2 ≤ E) (d := M + 2) (by
      dsimp only [x] at hM
      rw [mul_div_assoc] at hM
      cast_linarith)
    omega
  right
  have hsum_lt : ((E₁ + E₂ : ℕ) : ℝ) < (E : ℝ) * (1 - 3 / x) := by
    push Not at hM
    have hring : (E : ℝ) * (1 - 3 / x) = (E : ℝ) - 3 * (E : ℝ) / x := by ring
    cast_linarith
  rcases Nat.eq_zero_or_pos E₁ with rfl | hE₁
  · rw [hpvPhi_zero]
    have := hpvPhi_add_four_le_of_large (E := E) (by omega) (by simpa only [zero_add] using hsum_lt)
    omega
  rcases Nat.eq_zero_or_pos E₂ with rfl | hE₂
  · rw [hpvPhi_zero]
    have := hpvPhi_add_four_le_of_large (E := E) (by omega) (by simpa only [add_zero] using hsum_lt)
    omega
  have hg_sum := hpvGTilde_add_le_of_large (by omega) hsum_lt
  have hub1 := (hpvPhi_real_bounds hE₁).2
  have hub2 := (hpvPhi_real_bounds hE₂).2
  have hlbE := (hpvPhi_real_bounds (by omega : 1 ≤ E)).1
  have hlt : hpvPhi E₁ + hpvPhi E₂ + 2 < hpvPhi E + 1 := by
    exact_mod_cast (by cast_linarith :
      ((hpvPhi E₁ + hpvPhi E₂ + 2 : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ))
  omega

/-- Pure integer upper bound on `hpvPhi T`, computable in `O(log T)` space. -/
def hpvBudgetMax (T : ℕ) : ℕ := 192 * (T / (Nat.log2 T + 1)) + 3074

/-- `hpvPhi E` is bounded above by `hpvBudgetMax T` for `E ≤ T`. -/
theorem hpvPhi_le_hpvBudgetMax {E T : ℕ} (hET : E ≤ T) : hpvPhi E ≤ hpvBudgetMax T := by
  refine (hpvPhi_mono hET).trans ?_
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [hpvPhi_zero, hpvBudgetMax]
  have hub := (hpvPhi_real_bounds hTpos).2
  rcases le_or_gt T 256 with hT256 | hT256
  · rw [hpvGTilde_of_le (by exact_mod_cast hT256)] at hub
    have hnat : hpvPhi T ≤ 3072 := by
      exact_mod_cast (by cast_linarith : (hpvPhi T : ℝ) ≤ ((3072 : ℕ) : ℝ))
    unfold hpvBudgetMax
    omega
  · rw [hpvGTilde_of_ge (by exact_mod_cast hT256.le)] at hub
    have hlog_ge : (Nat.log2 T : ℝ) ≤ Real.logb 2 T := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.log2_self_le (by omega)
    have hlog_pos : 1 ≤ Nat.log2 T := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
    set L := Nat.log2 T
    set q := T / (L + 1)
    have hT_le : T ≤ (2 * q + 1) * L := by
      have hdecomp : T = (L + 1) * q + T % (L + 1) := (Nat.div_add_mod T (L + 1)).symm
      have := Nat.mod_lt T (by omega : 0 < L + 1)
      have := Nat.mul_le_mul_right q (by omega : L + 1 ≤ 2 * L)
      nlinarith
    have hdiv_r : (T : ℝ) / Real.logb 2 T ≤ ((2 * q + 1 : ℕ) : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hlog_pos) hlog_ge).trans
        ((div_le_iff₀ (by exact_mod_cast hlog_pos)).mpr (by exact_mod_cast hT_le))
    have hnat : hpvPhi T ≤ 96 * (2 * q + 1) := by
      exact_mod_cast (by cast_linarith : (hpvPhi T : ℝ) ≤ ((96 * (2 * q + 1) : ℕ) : ℝ))
    unfold hpvBudgetMax
    dsimp only [q, L] at hnat
    omega

private lemma add_one_le_two_pow_half_succ (m : ℕ) : m + 1 ≤ 2 ^ (m / 2 + 1) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  rcases m with _ | _ | _ | _ | m <;> try decide
  have := ih (m + 2) (by omega)
  rw [show (m + 4) / 2 + 1 = ((m + 2) / 2 + 1) + 1 by omega, pow_succ]
  omega

/-- Pure-`ℕ` early-halt absorption: `(T / (log₂ T + 1)) * (log₂ n + 1) ≤ 3 * T + n`. -/
theorem div_log2_succ_mul_log2_le (T n : ℕ) :
    (T / (Nat.log2 T + 1)) * (Nat.log2 n + 1) ≤ 3 * T + n := by
  rcases le_or_gt (Nat.log2 n) (2 * (Nat.log2 T + 1)) with hle | hgt
  · calc (T / (Nat.log2 T + 1)) * (Nat.log2 n + 1)
        ≤ (T / (Nat.log2 T + 1)) * (3 * (Nat.log2 T + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * ((T / (Nat.log2 T + 1)) * (Nat.log2 T + 1)) := by ring
      _ ≤ 3 * T + n :=
        (Nat.mul_le_mul_left 3 (Nat.div_mul_le_self T _)).trans (Nat.le_add_right _ _)
  set m := Nat.log2 n
  have hn_ne : n ≠ 0 := fun h0 => by
    subst h0
    simp [m] at hgt
  have hm_le := (add_one_le_two_pow_half_succ m).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : m / 2 + 1 ≤ m - (Nat.log2 T + 1)))
  have hprod : T * (m + 1) ≤ 2 ^ m :=
    (Nat.mul_le_mul Nat.lt_log2_self.le hm_le).trans_eq (by rw [← pow_add]; congr 1; omega)
  exact ((Nat.mul_le_mul_right _ (Nat.div_le_self T _)).trans
    (hprod.trans (Nat.log2_self_le hn_ne))).trans (Nat.le_add_left _ _)

/-- **Linear bit-space collapse:** for `n ≤ t n` and `T ≤ 2 * (c * t n + c) + 2`,
`hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) ≤ K * t n + K`. -/
theorem hpvBudgetMax_mul_unit_le (k c C : ℕ) :
    ∃ K : ℕ, ∀ (t : ℕ → ℕ) (n T : ℕ), n ≤ t n → T ≤ 2 * (c * t n + c) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) ≤ K * t n + K := by
  set U := k + 3 + C
  refine ⟨3266 * U * (6 * c + 7), fun t n T hnt hT => ?_⟩
  have hlogW : logWidth k n = k * (Nat.log2 n + 1) := by
    rw [logWidth, Nat.log2_eq_log_two]
  have hlogT2 : Nat.log2 (T + 2) ≤ Nat.log2 T + 2 := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · decide
    have h1 : T + 2 < 2 ^ (Nat.log2 T + 3) := by
      have hlt : T < 2 ^ (Nat.log2 T + 1) := Nat.lt_log2_self
      have hp : 2 ≤ 2 ^ (Nat.log2 T + 1) :=
        (show 2 = 2 ^ 1 by norm_num).symm ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, pow_succ]
      omega
    rw [Nat.log2_eq_log_two]
    have := Nat.log_lt_of_lt_pow (by omega : T + 2 ≠ 0) h1
    omega
  have hq_logn := div_log2_succ_mul_log2_le T n
  have hq_logT := Nat.div_mul_le_self T (Nat.log2 T + 1)
  have hq_le_T := Nat.div_le_self T (Nat.log2 T + 1)
  have hpart1 : (T / (Nat.log2 T + 1)) * (logWidth k n + Nat.log2 (T + 2) + C) ≤
      U * (3 * T + n) := by
    rw [hlogW]
    have := Nat.mul_le_mul_left k hq_logn
    have := Nat.mul_le_mul_left (T / (Nat.log2 T + 1))
      (by omega : Nat.log2 (T + 2) + C ≤ (Nat.log2 T + 1) + (1 + C))
    have := Nat.mul_le_mul_left (1 + C) hq_le_T
    dsimp only [U]
    nlinarith
  have hpart2 : logWidth k n + Nat.log2 (T + 2) + C ≤ U * (3 * T + n + 1) := by
    rw [hlogW]
    dsimp only [U]
    nlinarith [Nat.log2_le_self n, Nat.log2_le_self T]
  have hexp : hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) =
      192 * ((T / (Nat.log2 T + 1)) * (logWidth k n + Nat.log2 (T + 2) + C)) +
        3074 * (logWidth k n + Nat.log2 (T + 2) + C) := by
    unfold hpvBudgetMax
    ring
  rw [hexp]
  nlinarith [Nat.mul_le_mul_left (3266 * U) (by nlinarith :
    3 * T + n + 1 ≤ (6 * c + 7) * t n + (6 * c + 7))]

end Cslib.WordRAM.HPV
