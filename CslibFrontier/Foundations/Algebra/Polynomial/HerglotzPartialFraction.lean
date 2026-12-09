/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Herglotz Partial-Fraction Representation for Rational Pick Functions

Implements the rational Herglotz partial-fraction representation theorem for quotients
`R / A` with split real roots `≤ -B_lo`, nonnegativity on `[0, ∞)`, and `Im ≤ 0` on `ℋ`.

## Main results

* `Cslib.RealStable.rational_herglotz_partial_fraction`: Herglotz representation
  `R(w) / A(w) = c₀ + ∑ α_l / (w + b_l)` with `c₀ ≥ 0`, `α_l > 0`, `b_l ≥ B_lo`, and exact
  derivative on `[-Δ, ∞)`.
-/

public section

namespace Cslib.RealStable

open Finset Filter Topology Polynomial Complex
open scoped BigOperators

section HerglotzPartialFraction

private theorem hev_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  push_cast; rfl

private theorem poly_eval_div_pow_tendsto (P : Polynomial ℂ) (u : ℂ) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    Tendsto (fun r : ℝ => P.eval ((r : ℂ) * u) / (r : ℂ) ^ d) atTop (𝓝 (P.coeff d * u ^ d)) := by
  have heq : ∀ᶠ r : ℝ in atTop, P.eval ((r : ℂ) * u) / (r : ℂ) ^ d =
      ∑ i ∈ range (d + 1), P.coeff i * u ^ i * ((r : ℂ) ^ (d - i))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    conv_lhs => rw [mul_pow, show (r : ℂ) ^ d = (r : ℂ) ^ i * (r : ℂ) ^ (d - i) by
      rw [← pow_add, Nat.add_sub_cancel' hid]]
    field_simp [hr0]
  rw [tendsto_congr' heq]
  have hsum : ∑ i ∈ range (d + 1), (if i = d then P.coeff d * u ^ d else 0) =
      P.coeff d * u ^ d := by simp
  rw [← hsum]
  refine tendsto_finsetSum _ fun i hi => ?_
  by_cases hid : i = d
  · subst hid; simp
  · have hlt : 0 < d - i := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hi)) hid)
    have hinv := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hlt.ne').comp tendsto_id))
    simpa [hid, Function.comp_def] using tendsto_const_nhds.mul hinv

private theorem inv_pow_tendsto_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun r : ℝ => ((r : ℂ) ^ d)⁻¹) atTop (𝓝 0) := by
  have hinv := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_id))
  simpa [Function.comp_def] using hinv

private theorem poly_div_tendsto_zero {R₀ A : Polynomial ℂ} (hA : A.Monic)
    (hdeg : R₀ = 0 ∨ R₀.natDegree < A.natDegree) {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => R₀.eval ((r : ℂ) * u) / A.eval ((r : ℂ) * u)) atTop (𝓝 0) := by
  rcases hdeg with rfl | hlt
  · simp
  · have hR := poly_eval_div_pow_tendsto R₀ u hlt.le
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul] at hR
    have hA_lim := poly_eval_div_pow_tendsto A u le_rfl
    rw [hA.coeff_natDegree, one_mul] at hA_lim
    have hdiv := hR.div hA_lim (pow_ne_zero A.natDegree hu)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpow : (r : ℂ) ^ A.natDegree ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
    simp only [Pi.div_apply]
    field_simp [hpow]

private noncomputable def sectorAngle (n : ℕ) (upper : Bool) : ℝ :=
  if upper then Real.pi / (2 * n) else 3 * Real.pi / (2 * n)

private theorem sectorAngle_bounds {n : ℕ} (hn : 2 ≤ n) (upper : Bool) :
    0 < sectorAngle n upper ∧ sectorAngle n upper < Real.pi := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  cases upper
  · exact ⟨div_pos (by linarith [Real.pi_pos]) (by positivity),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  · exact ⟨div_pos Real.pi_pos (by positivity), div_lt_self Real.pi_pos (by linarith)⟩

private theorem exp_sectorAngle_im {n : ℕ} (hn : 1 ≤ n) (upper : Bool) (c : ℝ) :
    let u := Complex.exp ((sectorAngle n upper : ℂ) * Complex.I)
    (c * u ^ n).im = (if upper then c else -c) ∧
      (c * u⁻¹ ^ n).im = (if upper then -c else c) := by
  intro u
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hp : u ^ n = Complex.exp ((((n : ℝ) * sectorAngle n upper : ℝ) : ℂ) * Complex.I) := by
    dsimp only [u]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hm : u⁻¹ ^ n = Complex.exp (((-((n : ℝ) * sectorAngle n upper) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [u]; rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hp, hm]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  cases upper <;> simp only [sectorAngle, Bool.false_eq_true, ↓reduceIte]
  · rw [show (n : ℝ) * (3 * Real.pi / (2 * n)) = Real.pi / 2 + Real.pi by field_simp; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    simp
  · rw [show (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
    simp

private theorem exp_theta_im_pos {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    0 < (Complex.exp ((θ : ℂ) * Complex.I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

private theorem herglotz_quot_deg_one_pos {Q R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hR0 : R₀ = 0 ∨ R₀.natDegree < A.natDegree) (hd1 : Q.natDegree = 1)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x + R₀.eval x / A.eval x) :
    0 < Q.leadingCoeff := by
  let QC := Q.map (algebraMap ℝ ℂ); let R₀C := R₀.map (algebraMap ℝ ℂ)
  let AC := A.map (algebraMap ℝ ℂ)
  have hdegC : R₀C = 0 ∨ R₀C.natDegree < AC.natDegree := hR0.imp (fun h => by simp [R₀C, h])
    fun h => by rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hql := poly_eval_div_pow_tendsto QC 1
    (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hd1])
  have hrl := (poly_div_tendsto_zero (hA.map _) hdegC one_ne_zero).mul (inv_pow_tendsto_zero le_rfl)
  have hcomb : Tendsto (fun r : ℝ => (QC.eval (r : ℂ) + R₀C.eval (r : ℂ) / AC.eval (r : ℂ)) /
      (r : ℂ)) atTop (𝓝 (Q.leadingCoeff : ℂ)) := by
    have hadd : Tendsto (fun r : ℝ => (QC.eval (r : ℂ) + R₀C.eval (r : ℂ) / AC.eval (r : ℂ)) /
        (r : ℂ)) atTop (𝓝 (QC.coeff 1 * (1 : ℂ) ^ 1 + 0 * 0)) := by
      refine (hql.add hrl).congr fun r => ?_
      simp only [AC, Polynomial.eval_map]; rw [mul_one, pow_one]; ring
    have hlim_eq : QC.coeff 1 * (1 : ℂ) ^ 1 + 0 * 0 = (Q.leadingCoeff : ℂ) := by
      dsimp only [QC]; rw [Polynomial.coeff_map, Complex.coe_algebraMap, ← hd1]
      simp [Polynomial.coeff_natDegree]
    rwa [hlim_eq] at hadd
  have hl : Tendsto (fun r : ℝ => (Q.eval r + R₀.eval r / A.eval r) / r) atTop
      (𝓝 Q.leadingCoeff) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hcomb).congr'
      (eventually_ge_atTop (1 : ℝ) |>.mono fun r _ => ?_)
    simp only [Function.comp_apply, QC, R₀C, AC, hev_ofReal, ← Complex.ofReal_div,
      ← Complex.ofReal_add, Complex.ofReal_re]
  have hnn : 0 ≤ Q.leadingCoeff := ge_of_tendsto hl (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr =>
    div_nonneg (hpos r (by linarith)) (by linarith))
  exact lt_of_le_of_ne hnn (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
    simp [h0] at hd1)).symm

private theorem herglotz_quot_deg_zero {Q R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hR0 : R₀ = 0 ∨ R₀.natDegree < A.natDegree)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x + R₀.eval x / A.eval x)
    (him : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((Q.map (algebraMap ℝ ℂ)).eval z +
        (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    Q.natDegree = 0 ∧ 0 ≤ Q.coeff 0 := by
  let QC := Q.map (algebraMap ℝ ℂ); let R₀C := R₀.map (algebraMap ℝ ℂ)
  let AC := A.map (algebraMap ℝ ℂ)
  have hdegC : R₀C = 0 ∨ R₀C.natDegree < AC.natDegree := hR0.imp (fun h => by simp [R₀C, h])
    fun h => by rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  have hQ0 : Q.natDegree = 0 := by
    by_contra hd0; have hd1 : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hd0
    let c := Q.leadingCoeff
    have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hd0
    let θ := if Q.natDegree = 1 then Real.pi / 2 else sectorAngle Q.natDegree (decide (0 < c))
    have hθ : 0 < θ ∧ θ < Real.pi := by
      dsimp only [θ]; split_ifs with h1
      · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      · exact sectorAngle_bounds (by omega) _
    let u := Complex.exp ((θ : ℂ) * Complex.I)
    have hpow_im : 0 < ((c : ℂ) * u ^ Q.natDegree).im := by
      dsimp only [θ, u]; split_ifs with h1
      · rw [h1, pow_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, mul_one]
        exact herglotz_quot_deg_one_pos hA hR0 h1 hpos
      · rw [(exp_sectorAngle_im hd1 (decide (0 < c)) c).1]
        cases hdec : decide (0 < c)
        · have := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hdec)) hc_ne; simp; linarith
        · simp [of_decide_eq_true hdec]
    have hlim0 : Tendsto (fun r : ℝ => (QC.eval ((r : ℂ) * u) +
        R₀C.eval ((r : ℂ) * u) / AC.eval ((r : ℂ) * u)) / (r : ℂ) ^ Q.natDegree)
        atTop (𝓝 (QC.coeff Q.natDegree * u ^ Q.natDegree + 0 * 0)) := by
      refine ((poly_eval_div_pow_tendsto QC u (by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective])).add
        ((poly_div_tendsto_zero (hA.map _) hdegC (Complex.exp_ne_zero ((θ : ℂ) * Complex.I))).mul
          (inv_pow_tendsto_zero hd1))).congr fun r => ?_
      dsimp only [u]; simp only [AC, Polynomial.eval_map]; ring
    have hlim := Complex.continuous_im.continuousAt.tendsto.comp hlim0
    have hnonpos : ∀ᶠ r : ℝ in atTop, ((QC.eval ((r : ℂ) * u) +
        R₀C.eval ((r : ℂ) * u) / AC.eval ((r : ℂ) * u)) / (r : ℂ) ^ Q.natDegree).im ≤ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hzim : 0 < ((r : ℂ) * u).im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hr (exp_theta_im_pos hθ.1 hθ.2)
      rw [← Complex.ofReal_pow, Complex.div_ofReal_im]
      exact div_nonpos_of_nonpos_of_nonneg (him _ hzim).2 (pow_pos hr _).le
    have hc_eq : (QC.coeff Q.natDegree * u ^ Q.natDegree + 0 * 0).im =
        ((c : ℂ) * u ^ Q.natDegree).im := by
      have hc0 : QC.coeff Q.natDegree = (c : ℂ) := by
        dsimp only [QC, c]; rw [Polynomial.coeff_map, Complex.coe_algebraMap]; rfl
      rw [hc0, zero_mul, add_zero]
    dsimp only [Function.comp_def] at hlim
    rw [hc_eq] at hlim
    linarith [le_of_tendsto hlim hnonpos]
  refine ⟨hQ0, ?_⟩
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
  have hlim : Tendsto (fun x : ℝ => Q.coeff 0 + R₀.eval x / A.eval x) atTop (𝓝 (Q.coeff 0)) := by
    have h1 := (tendsto_const_nhds (x := (Q.coeff 0 : ℂ))).add
      ((poly_div_tendsto_zero (hA.map _) hdegC one_ne_zero).congr fun r => by rw [mul_one])
    simpa only [R₀C, AC, hev_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_add,
      Complex.ofReal_re, Function.comp_def, Complex.add_re, Complex.zero_re, add_zero] using
      Complex.continuous_re.continuousAt.tendsto.comp h1
  exact ge_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx => by
    have hp := hpos x hx; rw [hQ_eq, Polynomial.eval_C] at hp; exact hp)

private theorem factor_root_multiplicity {A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (r₀ : ℝ) :
    ∃ B : Polynomial ℝ, A = (Polynomial.X - Polynomial.C r₀) ^ (A.roots.count r₀) * B ∧
      B.Monic ∧ B.eval r₀ ≠ 0 := by
  have hprod : A = (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    simpa [hA.leadingCoeff] using ((Polynomial.splits_iff_card_roots).mpr hsplit).eq_prod_roots
  let m := A.roots.count r₀
  let rest := A.roots.filter (· ≠ r₀)
  have hdecomp : A.roots = Multiset.replicate m r₀ + rest := by
    ext x; simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter, m, rest]
    by_cases hxr : x = r₀
    · subst hxr; simp
    · simp [hxr, Ne.symm hxr]
  let B := (rest.map fun r => Polynomial.X - Polynomial.C r).prod
  refine ⟨B, ?_, Polynomial.monic_multisetProd_X_sub_C rest, ?_⟩
  · conv_lhs => rw [hprod, hdecomp, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
  · intro h0; rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at h0
    obtain ⟨f, hf, hf0⟩ := Multiset.mem_map.mp h0; obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hf
    exact ((Multiset.mem_filter.mp hr).2) (sub_eq_zero.mp (by simpa using hf0)).symm

private theorem herglotz_pole_limit {c₀ : ℝ} {R₀ A R₁ B : Polynomial ℝ} {r₀ : ℝ} {j m : ℕ}
    (hR0 : R₀ = (Polynomial.X - Polynomial.C r₀) ^ j * R₁)
    (hA : A = (Polynomial.X - Polynomial.C r₀) ^ m * B) (hjm : j < m)
    (hB0 : B.eval r₀ ≠ 0) (u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) ^ (m - j) * (c₀ +
      (R₀.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u) /
      (A.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u)))
      (𝓝[>] (0 : ℝ)) (𝓝 (((R₁.eval r₀ / B.eval r₀ : ℝ) : ℂ) * u⁻¹ ^ (m - j))) := by
  let R₁C := R₁.map (algebraMap ℝ ℂ); let BC := B.map (algebraMap ℝ ℂ)
  have hofReal : ContinuousWithinAt Complex.ofReal (Set.Ioi (0 : ℝ)) (0 : ℝ) :=
    Complex.continuous_ofReal.continuousWithinAt
  have hz_lim : Tendsto (fun ε : ℝ => (r₀ : ℂ) + (ε : ℂ) * u) (𝓝[>] 0) (𝓝 (r₀ : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      (tendsto_const_nhds (x := (r₀ : ℂ))).add (hofReal.tendsto.mul tendsto_const_nhds)
  have hR₁ : Tendsto (fun ε : ℝ => R₁C.eval ((r₀ : ℂ) + (ε : ℂ) * u)) (𝓝[>] 0)
      (𝓝 ((R₁.eval r₀ : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, R₁C, hev_ofReal] using
      R₁C.continuous.continuousAt.tendsto.comp hz_lim
  have hB : Tendsto (fun ε : ℝ => BC.eval ((r₀ : ℂ) + (ε : ℂ) * u)) (𝓝[>] 0)
      (𝓝 ((B.eval r₀ : ℝ) : ℂ)) := by
    simpa only [Function.comp_def, BC, hev_ofReal] using
      BC.continuous.continuousAt.tendsto.comp hz_lim
  have hc₀ : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (m - j) * (c₀ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, zero_pow (by omega : m - j ≠ 0), zero_mul] using
      (hofReal.tendsto.pow (m - j)).mul_const (c₀ : ℂ)
  have hlim := by
    simpa only [Pi.div_apply, ← Complex.ofReal_div, zero_add] using hc₀.add
      ((hR₁.div hB (Complex.ofReal_ne_zero.mpr hB0)).mul_const (u⁻¹ ^ (m - j)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [hR0, hA, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Complex.coe_algebraMap, add_sub_cancel_left, mul_pow]
  have hpowε : (ε : ℂ) ^ m = (ε : ℂ) ^ (m - j) * (ε : ℂ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm.le]
  have hpowu : u ^ m = u ^ (m - j) * u ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm.le]
  rw [hpowε, hpowu]
  change _ = (ε : ℂ) ^ (m - j) * (↑c₀ + ((ε : ℂ) ^ j * u ^ j * R₁C.eval _) /
    ((ε : ℂ) ^ (m - j) * (ε : ℂ) ^ j * (u ^ (m - j) * u ^ j) * BC.eval _))
  rw [mul_add, ← mul_assoc, div_eq_mul_inv, inv_pow]
  by_cases hBc : BC.eval ((r₀ : ℂ) + (ε : ℂ) * u) = 0
  · simp [hBc]
  · field_simp [pow_ne_zero (m - j) hε0, pow_ne_zero (m - j) hu, hBc]

private theorem herglotz_pole_order_le_one {c₀ : ℝ} {R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hR0 : R₀ ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ A.roots) :
    let m := A.roots.count r₀
    m - 1 ≤ R₀.rootMultiplicity r₀ ∧
    ∀ B R₁ : Polynomial ℝ, A = (Polynomial.X - Polynomial.C r₀) ^ m * B → B.eval r₀ ≠ 0 →
      R₀ = (Polynomial.X - Polynomial.C r₀) ^ (m - 1) * R₁ → 0 ≤ R₁.eval r₀ / B.eval r₀ := by
  intro m
  have hm1 : 1 ≤ m := Multiset.count_pos.mpr hr₀
  obtain ⟨B₀, hAB₀, -, hB₀0⟩ := factor_root_multiplicity hA hsplit r₀
  let j := R₀.rootMultiplicity r₀
  obtain ⟨R₁₀, hR₁₀_eq, hR₁₀_nd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd R₀ hR0 r₀
  have hR₁₀_ev : R₁₀.eval r₀ ≠ 0 := fun h => hR₁₀_nd (Polynomial.dvd_iff_isRoot.mpr h)
  have hjm : m - 1 ≤ j := by
    by_contra hlt; push Not at hlt
    have hn2 : 2 ≤ m - j := by omega
    let α := R₁₀.eval r₀ / B₀.eval r₀
    have hα : α ≠ 0 := div_ne_zero hR₁₀_ev hB₀0
    let u := Complex.exp ((sectorAngle (m - j) (decide (α < 0)) : ℂ) * Complex.I)
    have hθ := sectorAngle_bounds hn2 (decide (α < 0))
    have hlim := Complex.continuous_im.continuousAt.tendsto.comp
      (herglotz_pole_limit (c₀ := c₀) hR₁₀_eq hAB₀ (by omega) hB₀0 u (Complex.exp_ne_zero _))
    have hpos_lim : 0 < ((α : ℂ) * u⁻¹ ^ (m - j)).im := by
      rw [(exp_sectorAngle_im (by omega : 1 ≤ m - j) (decide (α < 0)) α).2]
      cases hdec : decide (α < 0)
      · have := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hdec)) hα.symm; simp; linarith
      · have := of_decide_eq_true hdec; simp; linarith
    have hnonpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((ε : ℂ) ^ (m - j) * (c₀ +
        (R₀.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u) /
        (A.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u))).im ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hzim : 0 < ((r₀ : ℂ) + (ε : ℂ) * u).im := by
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hε (exp_theta_im_pos hθ.1 hθ.2)
      rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hε _).le (him _ hzim).2
    dsimp only [Function.comp_def] at hlim
    linarith [le_of_tendsto hlim hnonpos]
  refine ⟨hjm, fun B R₁ hAB hB0 hR₁ => ?_⟩
  have hlim := Complex.continuous_im.continuousAt.tendsto.comp
    (herglotz_pole_limit (c₀ := c₀) hR₁ hAB (by omega : m - 1 < m) hB0 Complex.I Complex.I_ne_zero)
  rw [show m - (m - 1) = 1 by omega, pow_one, inv_I, Complex.mul_im, Complex.neg_im,
    Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hlim
  simp only [Function.comp_def, mul_neg, mul_one, mul_zero, neg_zero, add_zero] at hlim
  have hnonpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((ε : ℂ) ^ 1 * (c₀ +
      (R₀.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * Complex.I) /
      (A.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * Complex.I))).im ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hε _).le (him _ (by simp [hε])).2
  linarith [le_of_tendsto hlim hnonpos]

private theorem lagrange_interp_finset (S : Finset ℝ) {R₂ : Polynomial ℝ}
    (hdeg : R₂ = 0 ∨ R₂.natDegree < S.card) :
    R₂ = ∑ r ∈ S, Polynomial.C (R₂.eval r / ∏ r' ∈ S.erase r, (r - r')) *
      ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') := by
  by_cases hS : S.Nonempty
  · let L (r : ℝ) := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')
    let P := ∑ r ∈ S, Polynomial.C (R₂.eval r / (L r).eval r) * L r
    have hL_ev (r : ℝ) : (L r).eval r = ∏ r' ∈ S.erase r, (r - r') := by
      simp [L, Polynomial.eval_prod]
    rw [show (∑ r ∈ S, Polynomial.C (R₂.eval r / ∏ r' ∈ S.erase r, (r - r')) * L r) = P from
      sum_congr rfl fun r _ => by rw [hL_ev r]]
    by_contra hne
    have hD0 : R₂ - P ≠ 0 := sub_ne_zero.mpr hne
    have hPdeg : P.natDegree < S.card := (Polynomial.natDegree_sum_le S _).trans_lt <|
      (Finset.sup_lt_iff hS.card_pos).mpr fun r hr => ((Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_prod_le _ _).trans_eq (by
          simp [Finset.card_erase_of_mem hr]))).trans_lt (Nat.sub_lt hS.card_pos one_pos)
    have hlt : (R₂ - P).natDegree < S.card := (Polynomial.natDegree_sub_le _ _).trans_lt
      (hdeg.elim (fun h0 => by simpa [h0] using hPdeg) (fun hr => max_lt hr hPdeg))
    have hsub : S.val ⊆ (R₂ - P).roots := fun r hr => by
      have hrS : r ∈ S := Finset.mem_def.mpr hr
      rw [Polynomial.mem_roots hD0, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      have hLr0 : (L r).eval r ≠ 0 := by
        rw [hL_ev r, Finset.prod_ne_zero_iff]
        exact fun r' hr' h0 => (Finset.ne_of_mem_erase hr').symm (sub_eq_zero.mp h0)
      change _ = (Polynomial.evalRingHom r) P
      dsimp only [P]; rw [map_sum, Finset.sum_eq_single r _ (fun h => absurd hrS h)]
      · simp [div_mul_cancel₀ _ hLr0]
      · intro r' _ hne'; have h0 : (L r').eval r = 0 := by
          dsimp only [L]; rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne'.symm, hrS⟩) (by simp)
        change Polynomial.eval r _ = 0; simp [h0]
    have hcard : S.card ≤ (R₂ - P).roots.card := Multiset.card_le_card
      (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    have hroots := Polynomial.card_roots' (R₂ - P)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS] at hdeg ⊢
    rcases hdeg with rfl | hlt <;> simp_all

private theorem prod_roots_toFinset_count (A : Polynomial ℝ) (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) :
    let S := A.roots.toFinset
    let A₁ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
    let D₀ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)
    A = A₁ * D₀ ∧ A₁.natDegree = S.card ∧
      ∀ r ∈ S, A = (Polynomial.X - Polynomial.C r) ^ A.roots.count r *
        ((∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')) *
          ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') ^ (A.roots.count r' - 1)) := by
  intro S A₁ D₀
  have hprod : A = (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    simpa [hA.leadingCoeff] using ((Polynomial.splits_iff_card_roots).mpr hsplit).eq_prod_roots
  have hmul : A₁ * D₀ = ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ A.roots.count r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have h1 : 1 ≤ A.roots.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have hcount : (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
      ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ A.roots.count r := by
    simpa [S] using (Finset.prod_multiset_map_count A.roots fun r => Polynomial.X - Polynomial.C r)
  have hAeq : A = A₁ * D₀ := hprod.trans (hcount.trans hmul.symm)
  have hA1deg : A₁.natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ fun r _ => Polynomial.X_sub_C_ne_zero r]; simp
  refine ⟨hAeq, hA1deg, fun r hr => ?_⟩
  have hm : 1 ≤ A.roots.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
  conv_lhs => rw [hAeq]; dsimp only [A₁, D₀]
  rw [← Finset.mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hr,
    ← Finset.mul_prod_erase S (fun x => (Polynomial.X - Polynomial.C x) ^ (A.roots.count x - 1)) hr,
    mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel hm]

private theorem herglotz_res_nonneg {c₀ : ℝ} {R₀ A D₀ R₂ : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hR0 : R₀ ≠ 0) (hR0eq : R₀ = D₀ * R₂)
    (him₀ : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    (hAfac : ∀ r ∈ A.roots.toFinset, A = (Polynomial.X - Polynomial.C r) ^ A.roots.count r *
      ((∏ r' ∈ A.roots.toFinset.erase r, (Polynomial.X - Polynomial.C r')) *
        ∏ r' ∈ A.roots.toFinset.erase r, (Polynomial.X - Polynomial.C r') ^ (A.roots.count r' - 1)))
    (hD0 : D₀ = ∏ r ∈ A.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)) :
    ∀ r ∈ A.roots.toFinset, 0 ≤ R₂.eval r / ∏ r' ∈ A.roots.toFinset.erase r, (r - r') := by
  intro r hr
  let S := A.roots.toFinset
  let P_r := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')
  let Q_r := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') ^ (A.roots.count r' - 1)
  have hQr0 : Q_r.eval r ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro r' hr' hpow
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpow
    exact absurd hpow (pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr').symm))
  have hPr0 : P_r.eval r ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    exact fun r' hr' h0 => (Finset.ne_of_mem_erase hr').symm (sub_eq_zero.mp (by simpa using h0))
  have hR1 : R₀ = (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1) * (Q_r * R₂) := by
    rw [hR0eq, hD0, show ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ^ (A.roots.count x - 1) =
      (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1) * Q_r from
        (Finset.mul_prod_erase S _ hr).symm]; ring
  simpa only [P_r, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_comm (Q_r.eval r),
    mul_div_mul_right _ _ hQr0] using
      (herglotz_pole_order_le_one hA hsplit hR0 him₀ (Multiset.mem_toFinset.mp hr)).2
        (P_r * Q_r) (Q_r * R₂) (hAfac r hr) (by simp [hPr0, hQr0]) hR1

private theorem eval_div_of_herglotz_ne_zero {c₀ : ℝ} {R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hR0 : R₀ ≠ 0) (hdeg : R₀.natDegree < A.natDegree)
    {B_lo : ℝ} (hroots : ∀ r ∈ A.roots, r ≤ -B_lo)
    (him₀ : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    ∃ S_pos : Finset ℝ, ∃ res : ℝ → ℝ,
      (∀ r ∈ S_pos, 0 < res r ∧ r ≤ -B_lo) ∧
      ∀ w : ℝ, (∀ r ∈ A.roots, w ≠ r) →
        R₀.eval w / A.eval w = ∑ r ∈ S_pos, res r / (w - r) := by
  let S := A.roots.toFinset; let A₁ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let D₀ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)
  obtain ⟨hAeq, hA1deg, hAfac⟩ := prod_roots_toFinset_count A hA hsplit
  have hD0_dvd : D₀ ∣ R₀ := Finset.prod_dvd_of_coprime
    (fun r₁ _ r₂ _ hne =>
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow)
    fun r hr => (pow_dvd_pow _ (herglotz_pole_order_le_one hA hsplit hR0 him₀
      (Multiset.mem_toFinset.mp hr)).1).trans (Polynomial.pow_rootMultiplicity_dvd R₀ r)
  obtain ⟨R₂, hR0eq⟩ := hD0_dvd
  have hD0m : D₀.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ =>
    (Polynomial.monic_X_sub_C r).pow _
  have hA1m : A₁.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
  have hR2_ne : R₂ ≠ 0 := fun h => hR0 (by simp [hR0eq, h])
  have hdeg_lt : R₂.natDegree < S.card := by
    have hR0d := Polynomial.natDegree_mul' (p := D₀) (q := R₂)
      (by simp [hD0m.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hR2_ne])
    have hAd := Polynomial.natDegree_mul' (p := A₁) (q := D₀)
      (by simp [hA1m.leadingCoeff, hD0m.leadingCoeff])
    rw [← hR0eq] at hR0d; rw [← hAeq] at hAd; change _ = S.card at hA1deg; rw [hA1deg] at hAd
    omega
  let res : ℝ → ℝ := fun r => R₂.eval r / ∏ r' ∈ S.erase r, (r - r')
  have hres_nn : ∀ r ∈ S, 0 ≤ res r :=
    herglotz_res_nonneg hA hsplit hR0 hR0eq him₀ hAfac rfl
  have hR2_interp := lagrange_interp_finset S (Or.inr hdeg_lt)
  refine ⟨S.filter (fun r => 0 < res r), res, fun r hr =>
    ⟨(Finset.mem_filter.mp hr).2, hroots r (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)⟩,
    fun w hw => ?_⟩
  have hA1w : A₁.eval w ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    exact fun r hr h0 => hw r (Multiset.mem_toFinset.mp hr) (sub_eq_zero.mp (by simpa using h0))
  have hD0w : D₀.eval w ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro r hr h0
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    exact absurd h0 (pow_ne_zero _ (sub_ne_zero.mpr (hw r (Multiset.mem_toFinset.mp hr))))
  calc R₀.eval w / A.eval w
      = R₂.eval w / A₁.eval w := by
        rw [hR0eq, hAeq, Polynomial.eval_mul, Polynomial.eval_mul]
        dsimp only [D₀, A₁] at hD0w ⊢
        rw [mul_comm (eval w _), mul_div_mul_right _ _ hD0w]
    _ = ∑ r ∈ S, (res r * ∏ r' ∈ S.erase r, (w - r')) / A₁.eval w := by
        conv_lhs => rw [hR2_interp]
        change (Polynomial.evalRingHom w) _ / _ = _
        rw [map_sum, Finset.sum_div]
        exact sum_congr rfl fun r _ => by
          change Polynomial.eval w _ / _ = _; simp [res, Polynomial.eval_prod]
    _ = ∑ r ∈ S, res r / (w - r) := sum_congr rfl fun r hr => by
        have hfac : A₁.eval w = (w - r) * ∏ r' ∈ S.erase r, (w - r') := by
          conv_lhs => rw [show A₁ = (Polynomial.X - Polynomial.C r) *
            ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') from
              (Finset.mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hr).symm]
          simp [Polynomial.eval_prod]
        have hwr : w - r ≠ 0 := sub_ne_zero.mpr (hw r (Multiset.mem_toFinset.mp hr))
        have hPer : (∏ r' ∈ S.erase r, (w - r')) ≠ 0 := by
          rw [hfac] at hA1w; exact right_ne_zero_of_mul hA1w
        rw [hfac]; field_simp [hwr, hPer]
    _ = ∑ r ∈ S.filter (fun r => 0 < res r), res r / (w - r) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnf => ?_
        rw [le_antisymm (not_lt.mp fun h => hnf (Finset.mem_filter.mpr ⟨hr, h⟩)) (hres_nn r hr),
          zero_div]

private theorem rational_herglotz_quot_const {A R : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree)
    (hroots : ∀ r ∈ A.roots, r < 0)
    (hpos_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x)
    (him_uh : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    let R₀ := R %ₘ A; let c₀ := (R /ₘ A).coeff 0
    0 ≤ c₀ ∧ (R₀ = 0 ∨ R₀.natDegree < A.natDegree) ∧
      (∀ x : ℝ, (∀ r ∈ A.roots, r < x) → R.eval x / A.eval x = c₀ + R₀.eval x / A.eval x) ∧
      (∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
        ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z /
          (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) := by
  let Q := R /ₘ A; let R₀ := R %ₘ A
  have hQR : R₀ + A * Q = R := Polynomial.modByMonic_add_div R A
  have hR0_deg : R₀ = 0 ∨ R₀.natDegree < A.natDegree := by
    by_cases hA0 : A.natDegree = 0
    · left; simp [R₀, Polynomial.eq_one_of_monic_natDegree_zero hA hA0]
    · right; exact Polynomial.natDegree_modByMonic_lt R hA (fun h1 => hA0 (by simp [h1]))
  have hA_pos (x : ℝ) (hx : ∀ r ∈ A.roots, r < x) : 0 < A.eval x := by
    have hprod : A = (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      simpa [hA.leadingCoeff] using ((Polynomial.splits_iff_card_roots).mpr hsplit).eq_prod_roots
    rw [hprod, Polynomial.eval_multiset_prod]
    exact Multiset.prod_pos fun f hf => by
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hf
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hg
      simp; linarith [hx r hr]
  have heq_sum (z : ℂ) (hz : (A.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
      (R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z =
      (Q.map (algebraMap ℝ ℂ)).eval z +
        (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z := by
    rw [← hQR, add_comm R₀, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
      Polynomial.eval_mul]; field_simp [hz]
  have heq_real (x : ℝ) (hx : ∀ r ∈ A.roots, r < x) :
      R.eval x / A.eval x = Q.eval x + R₀.eval x / A.eval x := by
    rw [← hQR, add_comm R₀, Polynomial.eval_add, Polynomial.eval_mul]
    field_simp [(hA_pos x hx).ne']
  obtain ⟨hQ0, hc₀⟩ := herglotz_quot_deg_zero hA hR0_deg
    (fun x hx => by rw [← heq_real x (fun r hr => by linarith [hroots r hr])]; exact hpos_ge0 x hx)
    (fun z hz => ⟨(him_uh z hz).1, by rw [← heq_sum z (him_uh z hz).1]; exact (him_uh z hz).2⟩)
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
  refine ⟨hc₀, hR0_deg, fun x hx => ?_, fun z hz => ⟨(him_uh z hz).1, ?_⟩⟩
  · rw [heq_real x hx]; nth_rw 1 [hQ_eq]; simp [Q, R₀]
  · have h := (him_uh z hz).2
    rwa [heq_sum z (him_uh z hz).1, hQ_eq, Polynomial.map_C, Polynomial.eval_C,
      Complex.coe_algebraMap] at h

private theorem map_eval_ne_zero_of_split {A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) {z : ℂ} (hz : 0 < z.im) :
    (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  have hprod : A = (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    simpa [hA.leadingCoeff] using (Polynomial.splits_iff_card_roots.mpr hsplit).eq_prod_roots
  rw [hprod, Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_multiset_prod,
    Multiset.map_map]
  intro h0
  obtain ⟨r, -, hfz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  have him := congrArg Complex.im hfz
  simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap,
    Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
  linarith

/-- **Herglotz partial-fraction representation** for rational Pick functions with split negative
denominator roots. -/
theorem rational_herglotz_partial_fraction {A R : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) {B_lo Δ : ℝ} (hB_lo : Δ < B_lo)
    (hroots : ∀ r ∈ A.roots, r ≤ -B_lo) (hB_pos : 0 < B_lo)
    (hpos_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x)
    (him_uh : ∀ z : ℂ, 0 < z.im →
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    ∃ (c₀ : ℝ) (k : ℕ) (α b : Fin k → ℝ), 0 ≤ c₀ ∧
      (∀ l : Fin k, 0 < α l ∧ B_lo ≤ b l) ∧
      (∀ w : ℝ, -Δ ≤ w →
        R.eval w / A.eval w = c₀ + ∑ l : Fin k, α l / (w + b l) ∧
        HasDerivAt (fun x => R.eval x / A.eval x) (-∑ l : Fin k, α l / (w + b l) ^ 2) w) := by
  let R₀ := R %ₘ A; let c₀ := (R /ₘ A).coeff 0
  have him_pair : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := fun z hz =>
    ⟨map_eval_ne_zero_of_split hA hsplit hz, him_uh z hz⟩
  obtain ⟨hc₀, hR0_deg, heq_real, him₀⟩ :=
    rational_herglotz_quot_const hA hsplit (fun r hr => by linarith [hroots r hr]) hpos_ge0 him_pair
  by_cases hR0_zero : R₀ = 0
  · refine ⟨c₀, 0, Fin.elim0, Fin.elim0, hc₀, fun l => l.elim0, fun w hw => ?_⟩
    have hfun : (fun x : ℝ => R.eval x / A.eval x) =ᶠ[𝓝 w] fun _ => c₀ := by
      filter_upwards [Ioi_mem_nhds (by linarith : -B_lo < w)] with x hx
      rw [heq_real x (fun r hr => by linarith [hroots r hr, Set.mem_Ioi.mp hx])]
      dsimp only [R₀, c₀] at hR0_zero ⊢
      rw [hR0_zero, Polynomial.eval_zero, zero_div, add_zero]
    exact ⟨by simp [hfun.eq_of_nhds], by
      simpa using (hasDerivAt_const w c₀).congr_of_eventuallyEq hfun⟩
  · obtain ⟨S_pos, res, hres, hR0_sum⟩ := eval_div_of_herglotz_ne_zero hA hsplit hR0_zero
      (hR0_deg.resolve_left hR0_zero) hroots him₀
    let e := S_pos.equivFin.symm
    let α : Fin S_pos.card → ℝ := fun l => res (e l)
    let b : Fin S_pos.card → ℝ := fun l => -(e l : ℝ)
    refine ⟨c₀, S_pos.card, α, b, hc₀, fun l =>
      ⟨(hres _ (e l).property).1, by linarith [(hres _ (e l).property).2]⟩, fun w hw => ?_⟩
    have hsum_eq (x : ℝ) (hx : -B_lo < x) :
        R.eval x / A.eval x = c₀ + ∑ l : Fin S_pos.card, α l / (x + b l) := by
      rw [heq_real x (fun r hr => by linarith [hroots r hr]),
        hR0_sum x fun r hr heq => by linarith [hroots r hr],
        ← Finset.sum_coe_sort S_pos, ← Equiv.sum_comp e]
      simp only [c₀, α, b, sub_eq_add_neg]
    refine ⟨hsum_eq w (by linarith), ?_⟩
    have hfun : (fun x : ℝ => R.eval x / A.eval x) =ᶠ[𝓝 w]
        fun x => c₀ + ∑ l : Fin S_pos.card, α l / (x + b l) := by
      filter_upwards [Ioi_mem_nhds (by linarith : -B_lo < w)] with x hx
      exact hsum_eq x (Set.mem_Ioi.mp hx)
    have hderiv_each (l : Fin S_pos.card) :
        HasDerivAt (fun x : ℝ => α l / (x + b l)) (-(α l / (w + b l) ^ 2)) w := by
      have hne : w + b l ≠ 0 := by dsimp only [b]; linarith [(hres _ (e l).property).2]
      have hd := ((hasDerivAt_id w).add_const (b l)).inv hne
      convert (hasDerivAt_const w (α l)).mul hd using 1 <;> [ext x; skip]
      · rw [div_eq_mul_inv]; rfl
      · simp only [id, zero_mul, zero_add]; ring
    simpa [Finset.sum_neg_distrib] using ((hasDerivAt_const w c₀).add
      (HasDerivAt.fun_sum fun l _ => hderiv_each l)).congr_of_eventuallyEq hfun

end HerglotzPartialFraction

end Cslib.RealStable
