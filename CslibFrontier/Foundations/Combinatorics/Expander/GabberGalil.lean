/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Shear
public import CslibFrontier.Foundations.Combinatorics.Expander.Perm
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Analysis.Fourier.ZModProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The unit-shear Gabber–Galil `8`-regular expander on `ZMod n × ZMod n`

The four affine unit-shear moves `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x + y + 1, y)`,
`(x, y) ↦ (x, y + x)`, and `(x, y) ↦ (x, y + x + 1)` of `ZMod n × ZMod n` and their inverses form
the `8`-regular undirected multigraph `gabberGalil n`. This graph is the undirected symmetrization
of the unit-shear bipartite affine generators of [Gabber and Galil][GabberGalil1981] (building on
[Margulis][Margulis1973]; note that [Hoory, Linial, and Wigderson, Section 8, Construction 8.1,
p. 503][HooryLinialWigderson2006] instead presents the factor-`2` shear variant
`(x + 2 y, y)` and `(x, 2 x + y)` with translations, analyzed via [Jimbo and
Maruoka][JimboMaruoka1987]).

Unlike `Cslib.RotationMap.shearTranslation` (which separates the unit translations from the shears
and proves a one-sided bound `λ₂ ≤ 1 - 1 / 4096`), combining each shear with its translated copy
yields an explicit **two-sided** spectral bound directly on the `8`-regular non-lazy graph,
uniformly for every `n ≥ 1`: every nontrivial eigenvalue has absolute value at most `23 / 24`
(`spectralExpansion_gabberGalil_le`, spectral gap at least `1 / 24`).

The explicit `23 / 24` bound and its five-value continuous torus edge-weight proof below are
original to this module (distinct from the sharper `(5 √2) / 8` bound in Theorem 8.2 and
Section 8.2 of [Hoory, Linial, and Wigderson][HooryLinialWigderson2006]—citing
[Gabber and Galil][GabberGalil1981] and [Jimbo and Maruoka][JimboMaruoka1987]—which applies to the
factor-`2` shear variant, while [Gabber and Galil][GabberGalil1981] analyzed unit-shear bipartite
expanders):

1. For each frequency `ξ`, pairing `(x + y, y)` with `(x + y + 1, y)` multiplies `dftProd f` at the
   dual-sheared frequency `(ξ.1, ξ.2 - ξ.1)` by `1 + stdAddChar ξ.1`, of modulus
   `2 cos (π · torusDist (ξ.1 / n))`, and symmetrically for the other direction and inverses.
2. Applying weighted AM–GM `2 a b ≤ w a² + w⁻¹ b²` with a five-value rational weight
   `edgeWeight ∈ {2/3, 5/6, 1, 6/5, 3/2}` satisfying `edgeWeight u v = (edgeWeight v u)⁻¹` bounds
   every nonzero frequency's total coefficient `torusWeight` by `23 / 3`:
   * on the wrap-around region `2 x + y ≥ 1` (`0 ≤ y ≤ x ≤ 1 / 2`),
     `cos (π x) + cos (π y) ≤ cos (π x) + 1 - 2 cos² (π x) ≤ 9 / 8` and `w ≤ 3 / 2` give
     `6 · (9 / 8) = 27 / 4 < 23 / 3`;
   * on the interior `2 x + y < 1`, the maximum coordinate increases along `x + y`, giving at most
     `2 (5 / 6 + 5 / 6) + 2 (1 + 1) = 22 / 3` when `y = 0`,
     `2 (1 + 2 / 3) + 2 (3 / 2 + 2 / 3) = 23 / 3` when `0 < y < x`, and
     `4 (6 / 5 + 2 / 3) = 112 / 15 < 23 / 3` when `0 < y = x`.
3. Complex Plancherel (`ZMod.sum_conj_mul_dftProd`) gives
   `‖∑ v, conj (f v) · A f v‖ ≤ (23 / 3) ∑ v, ‖f v‖²` for every complex mean-zero `f`
   (`norm_sum_conj_mul_gabberGalil_le`), whence `(gabberGalil n).spectralExpansion ≤ 23 / 24` by
   `spectralExpansion_le_of_abs_expect_mul_walk_le` and a uniform Poincaré inequality with constant
   `3` (`sum_norm_sq_le_gabberGalil`).

## Main definitions

* `Cslib.RotationMap.gabberGalilMove`: the four unit-shear affine generators on `ZMod n × ZMod n`.
* `Cslib.RotationMap.gabberGalil`: the `8`-regular unit-shear Gabber–Galil multigraph on
  `ZMod n × ZMod n`.

## Main results

* `Cslib.RotationMap.norm_sum_conj_mul_gabberGalil_le`: original explicit complex quadratic-form
  bound `‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤ (23 / 3) * ∑ v, ‖f v‖ ^ 2`
  for mean-zero `f`.
* `Cslib.RotationMap.spectralExpansion_gabberGalil_le`: original explicit two-sided non-lazy
  spectral expansion bound `(gabberGalil n).spectralExpansion ≤ 23 / 24` for every `n ≥ 1`.
* `Cslib.RotationMap.sum_norm_sq_le_gabberGalil`: uniform Poincaré inequality
  `∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2` for mean-zero `f`.

## References

* [G. A. Margulis, *Explicit constructions of concentrators*][Margulis1973]
* [O. Gabber, Z. Galil, *Explicit constructions of linear-sized
  superconcentrators*][GabberGalil1981]
* [S. Jimbo, A. Maruoka, *Expanders obtained from affine transformations*][JimboMaruoka1987]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006], Section 8, Construction 8.1 & Theorem 8.2, pp. 503–508
  (factor-`2` shear variant)
-/

public section

namespace Cslib.RotationMap

open Finset ComplexConjugate

/-! ### The unit-shear Gabber–Galil generators and `8`-regular rotation map -/

/-- The four unit-shear affine generators `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x + y + 1, y)`,
`(x, y) ↦ (x, y + x)`, and `(x, y) ↦ (x, y + x + 1)` on `ZMod n × ZMod n`, forming the undirected
symmetrization of the unit-shear bipartite generators of [Gabber and Galil][GabberGalil1981]
(cf. the factor-`2` shear variant in [Hoory, Linial, and Wigderson, Section 8, Construction 8.1,
p. 503][HooryLinialWigderson2006]). -/
@[expose]
def gabberGalilMove (n : ℕ) : Fin 4 → Equiv.Perm (ZMod n × ZMod n) :=
  ![shearFst 1, (shearFst 1).trans (Equiv.addRight (1, 0)),
    shearSnd 1, (shearSnd 1).trans (Equiv.addRight (0, 1))]

/-- The `8`-regular undirected unit-shear Gabber–Galil multigraph on `ZMod n × ZMod n`, formed by
the four moves of `gabberGalilMove n` and their inverses. -/
@[expose]
def gabberGalil (n : ℕ) : RotationMap (ZMod n × ZMod n) (Fin 4 × Bool) :=
  ofPerms (gabberGalilMove n)

/-! ### Continuous torus distance and the `23 / 3` torus weight bound -/

section Torus

/-- Distance from `t : ℝ` to the nearest integer, taking values in `[0, 1 / 2]`. -/
private noncomputable def torusDist (t : ℝ) : ℝ := |t - round t|

private theorem torusDist_nonneg (t : ℝ) : 0 ≤ torusDist t := abs_nonneg _

private theorem torusDist_le_half (t : ℝ) : torusDist t ≤ 1 / 2 := abs_sub_round t

private theorem torusDist_add_int (t : ℝ) (k : ℤ) : torusDist (t + k) = torusDist t := by
  simp only [torusDist, round_add_intCast, Int.cast_add]
  ring_nf

private theorem torusDist_neg (t : ℝ) : torusDist (-t) = torusDist t := by
  have hle (s : ℝ) : torusDist (-s) ≤ torusDist s :=
    (round_le (-s) (-round s)).trans_eq <| by
      rw [Int.cast_neg, show -s - -(round s : ℝ) = -(s - round s) by ring, abs_neg, torusDist]
  exact le_antisymm (hle t) (by simpa only [neg_neg] using hle (-t))

private theorem torusDist_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : torusDist t = t := by
  rcases ht1.eq_or_lt with rfl | ht1
  · norm_num [torusDist]
  · simp [torusDist, round_eq_zero_iff.mpr ⟨by linarith, ht1⟩, abs_of_nonneg ht0]

private theorem torusDist_eq_one_sub {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    torusDist t = 1 - t := by
  rw [← torusDist_neg, ← torusDist_add_int (-t) 1, Int.cast_one, show -t + 1 = 1 - t by ring]
  exact torusDist_eq_self (by linarith) (by linarith)

/-- Modulus identity `‖1 + exp (2 π i t)‖ = 2 cos (π · torusDist t)`. -/
private theorem norm_one_add_exp_two_pi_I (t : ℝ) :
    ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * t)‖ =
      2 * Real.cos (Real.pi * torusDist t) := by
  have hneg : (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * t) =
      -(Complex.exp (Complex.I * ((2 * Real.pi * t + Real.pi : ℝ) : ℂ)) - 1) := by
    rw [show Complex.I * ((2 * Real.pi * t + Real.pi : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * t + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hcos : |Real.cos (Real.pi * t)| = Real.cos (Real.pi * torusDist t) := by
    rw [show Real.pi * t = Real.pi * (t - round t) + (round t : ℤ) * Real.pi by ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos, ← torusDist,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [torusDist_nonneg t, Real.pi_pos],
         by nlinarith [torusDist_le_half t, Real.pi_pos]⟩)]
  rw [hneg, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * t + Real.pi) / 2 = Real.pi * t + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.norm_eq_abs, abs_mul, abs_two, hcos]

/-- Reciprocal-symmetric rational edge weight for weighted AM–GM on Fourier shear edges. -/
private noncomputable def edgeWeight (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  let M₁ := max (torusDist x₁) (torusDist y₁)
  let M₂ := max (torusDist x₂) (torusDist y₂)
  let m₁ := min (torusDist x₁) (torusDist y₁)
  let m₂ := min (torusDist x₂) (torusDist y₂)
  if M₁ < M₂ then 2 / 3
  else if M₂ < M₁ then 3 / 2
  else if m₁ = 0 ∧ 0 < m₂ then 5 / 6
  else if 0 < m₁ ∧ m₂ = 0 then 6 / 5
  else 1

private theorem edgeWeight_pos (x₁ y₁ x₂ y₂ : ℝ) : 0 < edgeWeight x₁ y₁ x₂ y₂ := by
  dsimp only [edgeWeight]; split_ifs <;> norm_num

private theorem edgeWeight_le (x₁ y₁ x₂ y₂ : ℝ) : edgeWeight x₁ y₁ x₂ y₂ ≤ 3 / 2 := by
  dsimp only [edgeWeight]; split_ifs <;> norm_num

private theorem edgeWeight_swap_endpoints (x₁ y₁ x₂ y₂ : ℝ) :
    edgeWeight x₂ y₂ x₁ y₁ = (edgeWeight x₁ y₁ x₂ y₂)⁻¹ := by
  dsimp only [edgeWeight]
  rcases lt_trichotomy (max (torusDist x₁) (torusDist y₁))
      (max (torusDist x₂) (torusDist y₂)) with hlt | heq | hgt
  · simp only [hlt, lt_asymm hlt, ↓reduceIte]; norm_num
  · simp only [heq, lt_irrefl, ↓reduceIte]
    rcases eq_or_lt_of_le (le_min (torusDist_nonneg x₁) (torusDist_nonneg y₁)) with hm1 | hm1 <;>
      rcases eq_or_lt_of_le (le_min (torusDist_nonneg x₂) (torusDist_nonneg y₂)) with hm2 | hm2
    · simp only [← hm1, ← hm2, lt_irrefl, and_false, ↓reduceIte]; norm_num
    · simp only [← hm1, hm2, ne_of_gt hm2, lt_irrefl, false_and, and_true, ↓reduceIte]; norm_num
    · simp only [← hm2, hm1, ne_of_gt hm1, lt_irrefl, false_and, and_true, ↓reduceIte]; norm_num
    · simp only [ne_of_gt hm1, ne_of_gt hm2, false_and, and_false, ↓reduceIte]; norm_num
  · simp only [hgt, lt_asymm hgt, ↓reduceIte]; norm_num

private theorem edgeWeight_swap_coords (x₁ y₁ x₂ y₂ : ℝ) :
    edgeWeight y₁ x₁ y₂ x₂ = edgeWeight x₁ y₁ x₂ y₂ := by
  simp only [edgeWeight, max_comm (torusDist y₁), max_comm (torusDist y₂),
    min_comm (torusDist y₁), min_comm (torusDist y₂)]

private theorem edgeWeight_congr {x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : ℝ}
    (hx₁ : torusDist x₁ = torusDist x₁') (hy₁ : torusDist y₁ = torusDist y₁')
    (hx₂ : torusDist x₂ = torusDist x₂') (hy₂ : torusDist y₂ = torusDist y₂') :
    edgeWeight x₁ y₁ x₂ y₂ = edgeWeight x₁' y₁' x₂' y₂' := by
  simp only [edgeWeight, hx₁, hy₁, hx₂, hy₂]

/-- Total weighted AM–GM coefficient at `(x, y) ∈ (ℝ / ℤ)²`. -/
private noncomputable def torusWeight (x y : ℝ) : ℝ :=
  2 * Real.cos (Real.pi * torusDist x) * (edgeWeight x y x (y - x) + edgeWeight x y x (y + x)) +
  2 * Real.cos (Real.pi * torusDist y) * (edgeWeight x y (x - y) y + edgeWeight x y (x + y) y)

private theorem torusWeight_swap (x y : ℝ) : torusWeight y x = torusWeight x y := by
  unfold torusWeight
  rw [edgeWeight_swap_coords x y (x - y) y, edgeWeight_swap_coords x y (x + y) y,
    edgeWeight_swap_coords x y x (y - x), edgeWeight_swap_coords x y x (y + x), add_comm]

private theorem torusWeight_add_int (x y : ℝ) (k l : ℤ) :
    torusWeight (x + k) (y + l) = torusWeight x y := by
  have hx := torusDist_add_int x k
  have hy := torusDist_add_int y l
  have hsub (a b : ℝ) (p q : ℤ) : torusDist (a + p - (b + q)) = torusDist (a - b) := by
    rw [show a + p - (b + q) = a - b + ((p - q : ℤ) : ℝ) by push_cast; ring, torusDist_add_int]
  have hadd (a b : ℝ) (p q : ℤ) : torusDist (a + p + (b + q)) = torusDist (a + b) := by
    rw [show a + p + (b + q) = a + b + ((p + q : ℤ) : ℝ) by push_cast; ring, torusDist_add_int]
  unfold torusWeight
  rw [hx, hy, edgeWeight_congr hx hy hx (hsub y x l k), edgeWeight_congr hx hy hx (hadd y x l k),
    edgeWeight_congr hx hy (hsub x y k l) hy, edgeWeight_congr hx hy (hadd x y k l) hy]

private theorem torusWeight_neg_left (x y : ℝ) : torusWeight (-x) y = torusWeight x y := by
  have hx := torusDist_neg x
  have h1 : torusDist (y - -x) = torusDist (y + x) := by rw [sub_neg_eq_add]
  have h2 : torusDist (y + -x) = torusDist (y - x) := by rw [← sub_eq_add_neg]
  have h3 : torusDist (-x - y) = torusDist (x + y) := by
    rw [show -x - y = -(x + y) by ring, torusDist_neg]
  have h4 : torusDist (-x + y) = torusDist (x - y) := by
    rw [show -x + y = -(x - y) by ring, torusDist_neg]
  unfold torusWeight
  rw [edgeWeight_congr hx rfl hx h1, edgeWeight_congr hx rfl hx h2,
    edgeWeight_congr hx rfl h3 rfl, edgeWeight_congr hx rfl h4 rfl, hx]
  ring

private theorem torusWeight_reduce (x y : ℝ) :
    torusWeight x y = torusWeight (torusDist x) (torusDist y) := by
  have hneg_r (a b : ℝ) : torusWeight a (-b) = torusWeight a b := by
    rw [← torusWeight_swap, torusWeight_neg_left, torusWeight_swap]
  have hshift : torusWeight x y = torusWeight (x - round x) (y - round y) := by
    simpa only [sub_add_cancel] using torusWeight_add_int (x - round x) (y - round y)
      (round x) (round y)
  rw [hshift, torusDist, torusDist]
  rcases abs_cases (x - round x) with ⟨hx, -⟩ | ⟨hx, -⟩ <;>
    rcases abs_cases (y - round y) with ⟨hy, -⟩ | ⟨hy, -⟩ <;>
    simp only [hx, hy, torusWeight_neg_left, hneg_r]

/-- Strict growth `x < torusDist (x + y)` in the interior triangle `2 x + y < 1`. -/
private theorem lt_torusDist_add {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (h : 2 * x + y < 1) :
    x < torusDist (x + y) := by
  rcases le_or_gt (x + y) (1 / 2) with hxy | hxy
  · rw [torusDist_eq_self (by linarith) hxy]; linarith
  · rw [torusDist_eq_one_sub hxy.le (by linarith)]; linarith

/-- **Continuous torus inequality**: `torusWeight x y ≤ 23 / 3` whenever `(x, y) ∉ ℤ²`. -/
private theorem torusWeight_le_twenty_three_thirds {x y : ℝ}
    (hne : torusDist x ≠ 0 ∨ torusDist y ≠ 0) :
    torusWeight x y ≤ 23 / 3 := by
  rw [torusWeight_reduce]
  wlog hyx : torusDist y ≤ torusDist x generalizing x y
  · exact torusWeight_swap _ _ ▸ this hne.symm (le_of_not_ge hyx)
  set a := torusDist x
  set b := torusDist y
  have ha1 : a ≤ 1 / 2 := torusDist_le_half x
  have hb0 : 0 ≤ b := torusDist_nonneg y
  have ha0 : 0 < a := (hb0.trans hyx).lt_of_ne' fun h =>
    hne.elim (· h) (· (le_antisymm (hyx.trans h.le) hb0))
  have hda : torusDist a = a := torusDist_eq_self ha0.le ha1
  have hdb : torusDist b = b := torusDist_eq_self hb0 (hyx.trans ha1)
  rcases le_or_gt 1 (2 * a + b) with hlarge | hsmall
  · -- Wrap-around region `2 a + b ≥ 1`: `cos (π a) + cos (π b) ≤ 9 / 8` and each weight `≤ 3 / 2`.
    have hcos_le : Real.cos (Real.pi * b) ≤ 1 - 2 * Real.cos (Real.pi * a) ^ 2 := by
      calc Real.cos (Real.pi * b)
          ≤ Real.cos (Real.pi - 2 * (Real.pi * a)) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        _ = 1 - 2 * Real.cos (Real.pi * a) ^ 2 := by rw [Real.cos_pi_sub, Real.cos_two_mul]; ring
    have hsum : Real.cos (Real.pi * a) + Real.cos (Real.pi * b) ≤ 9 / 8 := by
      nlinarith [sq_nonneg (Real.cos (Real.pi * a) - 1 / 4)]
    have hca : 0 ≤ Real.cos (Real.pi * a) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hcb : 0 ≤ Real.cos (Real.pi * b) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [torusWeight, hda, hdb]
    nlinarith [edgeWeight_le a b a (b - a), edgeWeight_le a b a (b + a),
      edgeWeight_le a b (a - b) b, edgeWeight_le a b (a + b) b]
  · -- Interior `2 a + b < 1`: bound `cos ≤ 1` and evaluate the four edge weights by subcase.
    have hd0 : torusDist 0 = 0 := torusDist_eq_self le_rfl (by norm_num)
    refine (show torusWeight a b ≤ 2 * (edgeWeight a b a (b - a) + edgeWeight a b a (b + a)) +
        2 * (edgeWeight a b (a - b) b + edgeWeight a b (a + b) b) by
      unfold torusWeight
      nlinarith [Real.cos_le_one (Real.pi * torusDist a), Real.cos_le_one (Real.pi * torusDist b),
        edgeWeight_pos a b a (b - a), edgeWeight_pos a b a (b + a),
        edgeWeight_pos a b (a - b) b, edgeWeight_pos a b (a + b) b]).trans ?_
    rcases hb0.eq_or_lt with hb_eq | hb_pos
    · rw [← hb_eq]
      simp only [sub_zero, add_zero, zero_sub, zero_add, edgeWeight, hda, hd0, torusDist_neg,
        max_eq_left ha0.le, min_eq_right ha0.le, max_self, min_self, lt_irrefl, ha0,
        and_true, and_false, ↓reduceIte]
      norm_num
    · rcases hyx.eq_or_lt with hba | hba
      · rw [hba, sub_self, edgeWeight_swap_coords a a a 0, edgeWeight_swap_coords a a a (a + a)]
        have hadd : a < torusDist (a + a) := lt_torusDist_add ha0 le_rfl (by linarith)
        simp only [edgeWeight, hda, hd0, max_eq_left ha0.le, min_eq_right ha0.le,
          max_eq_right hadd.le, max_self, min_self, lt_irrefl, ha0, hadd,
          and_true, and_false, ↓reduceIte]
        norm_num
      · have hdab : torusDist (a - b) = a - b := torusDist_eq_self (by linarith) (by linarith)
        have hdba : torusDist (b - a) = a - b := by rw [← neg_sub, torusDist_neg, hdab]
        have hadd : a < torusDist (a + b) := lt_torusDist_add hb_pos hba.le hsmall
        have hlt : max (a - b) b < a := max_lt (by linarith) hba
        have hsub : a - b ≤ a := by linarith
        simp only [edgeWeight, hda, hdb, hdab, hdba, add_comm b a, max_eq_left hba.le,
          min_eq_right hba.le, max_eq_left hsub, min_eq_right hsub, lt_irrefl,
          lt_max_of_lt_right hadd, lt_max_of_lt_left hadd, hlt, hlt.not_gt, hb_pos.ne',
          (sub_pos.mpr hba).ne', false_and, and_false, ↓reduceIte]
        norm_num

end Torus

/-! ### Discrete Fourier bound on `ZMod n × ZMod n` and spectral expansion -/

section Spectral

variable {n : ℕ} [NeZero n]

/-- Embedding `a : ZMod n` into `ℝ / ℤ` as `a.val / n`. -/
private noncomputable def toTorus (a : ZMod n) : ℝ := (a.val : ℝ) / n

private theorem toTorus_add (a b : ZMod n) :
    ∃ q : ℤ, toTorus (a + b) = toTorus a + toTorus b + q := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : (((a.val + b.val) % n : ℕ) : ℝ) + n * (((a.val + b.val) / n : ℕ) : ℝ) =
      a.val + b.val := by exact_mod_cast Nat.mod_add_div (a.val + b.val) n
  refine ⟨-((a.val + b.val) / n : ℕ), ?_⟩
  simp only [toTorus, ZMod.val_add, Int.cast_neg, Int.cast_natCast]
  field_simp
  linarith

private theorem torusDist_toTorus_add (a b : ZMod n) :
    torusDist (toTorus (a + b)) = torusDist (toTorus a + toTorus b) := by
  obtain ⟨q, hq⟩ := toTorus_add a b
  rw [hq, torusDist_add_int]

private theorem torusDist_toTorus_sub (a b : ZMod n) :
    torusDist (toTorus (a - b)) = torusDist (toTorus a - toTorus b) := by
  obtain ⟨q, hq⟩ := toTorus_add (a - b) b
  rw [sub_add_cancel] at hq
  rw [show toTorus a - toTorus b = toTorus (a - b) + q by linarith, torusDist_add_int]

private theorem torusDist_toTorus_ne_zero {a : ZMod n} (ha : a ≠ 0) :
    torusDist (toTorus a) ≠ 0 := by
  have hlt : a.val < n := ZMod.val_lt a
  have hpos : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha)
  rw [torusDist, toTorus, abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt hlt]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (NeZero.ne n))

private theorem norm_one_add_stdAddChar (a : ZMod n) :
    ‖(1 : ℂ) + ZMod.stdAddChar a‖ = 2 * Real.cos (Real.pi * torusDist (toTorus a)) := by
  have hexp : ZMod.stdAddChar a =
      Complex.exp (2 * Real.pi * Complex.I * (toTorus a : ℂ)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast, ZMod.stdAddChar_coe]
    exact congrArg Complex.exp (by simp only [toTorus]; push_cast; ring)
  rw [hexp, norm_one_add_exp_two_pi_I]

private theorem norm_one_add_stdAddChar_neg (a : ZMod n) :
    ‖(1 : ℂ) + ZMod.stdAddChar (-a)‖ = ‖(1 : ℂ) + ZMod.stdAddChar a‖ := by
  have h : (1 : ℂ) + ZMod.stdAddChar (-a) = conj ((1 : ℂ) + ZMod.stdAddChar a) := by
    rw [map_add, map_one, AddChar.map_neg_eq_conj]
  rw [h, Complex.norm_conj]

/-- Unnormalized adjacency sum `A f v = ∑ e, f ((gabberGalil n).neighbor v e)`. -/
private def adjSum (f : ZMod n × ZMod n → ℂ) (v : ZMod n × ZMod n) : ℂ :=
  ∑ e, f ((gabberGalil n).neighbor v e)

/-- Action of `ZMod.dftProd` on the unnormalized Gabber–Galil adjacency sum. -/
private theorem dftProd_adjSum_apply (f : ZMod n × ZMod n → ℂ) (ξ : ZMod n × ZMod n) :
    ZMod.dftProd (adjSum f) ξ =
      (1 + ZMod.stdAddChar ξ.1) * ZMod.dftProd f (ξ.1, ξ.2 - ξ.1) +
      (1 + ZMod.stdAddChar (-ξ.1)) * ZMod.dftProd f (ξ.1, ξ.2 + ξ.1) +
      (1 + ZMod.stdAddChar ξ.2) * ZMod.dftProd f (ξ.1 - ξ.2, ξ.2) +
      (1 + ZMod.stdAddChar (-ξ.2)) * ZMod.dftProd f (ξ.1 + ξ.2, ξ.2) := by
  let t₁ : ZMod n × ZMod n → ℂ := fun u => f (u + (1, 0))
  let t₂ : ZMod n × ZMod n → ℂ := fun u => f (u + (0, 1))
  let s₁ : ZMod n × ZMod n → ℂ := fun u => f (u.1 + (-1) * u.2, u.2)
  let s₂ : ZMod n × ZMod n → ℂ := fun u => f (u.1, u.2 + (-1) * u.1)
  have hsum : adjSum f =
      (fun v => f (v.1 + 1 * v.2, v.2)) + s₁ +
      (fun v => t₁ (v.1 + 1 * v.2, v.2)) + (fun v => s₁ (v + (-1, 0))) +
      (fun v => f (v.1, v.2 + 1 * v.1)) + s₂ +
      (fun v => t₂ (v.1, v.2 + 1 * v.1)) + (fun v => s₂ (v + (0, -1))) := by
    ext ⟨x, y⟩
    simp [adjSum, gabberGalil, Fintype.sum_prod_type, Fin.sum_univ_four, gabberGalilMove,
      shearFst_symm, shearSnd_symm, t₁, t₂, s₁, s₂, add_assoc, add_comm, add_left_comm]
  rw [hsum]
  simp only [ZMod.dftProd_add, Pi.add_apply, ZMod.dftProd_comp_shearFst, ZMod.dftProd_comp_shearSnd,
    ZMod.dftProd_comp_add]
  simp only [t₁, t₂, s₁, s₂, ZMod.dftProd_comp_add, ZMod.dftProd_comp_shearFst,
    ZMod.dftProd_comp_shearSnd]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, one_mul, neg_one_mul, sub_neg_eq_add]
  ring

/-- Weighted AM–GM along one dual shear `τ` and its inverse `τ.symm`. -/
private theorem sum_shear_add_symm_le (c w : ZMod n × ZMod n → ℝ) (g : ZMod n × ZMod n → ℝ)
    (τ : Equiv.Perm (ZMod n × ZMod n)) (hc : ∀ ξ, 0 ≤ c ξ) (hw : ∀ ξ, 0 < w ξ)
    (hcτ : ∀ ξ, c (τ ξ) = c ξ) :
    ∑ ξ, c ξ * g ξ * (g (τ ξ) + g (τ.symm ξ)) ≤
      ∑ ξ, c ξ * (w ξ + (w (τ.symm ξ))⁻¹) * g ξ ^ 2 := by
  have hinv : ∑ ξ, c ξ * g ξ * g (τ.symm ξ) = ∑ ξ, c ξ * g ξ * g (τ ξ) := by
    rw [← Equiv.sum_comp τ]
    exact sum_congr rfl fun ξ _ => by rw [Equiv.symm_apply_apply, hcτ]; ring
  have hstep : 2 * ∑ ξ, c ξ * g ξ * g (τ ξ) ≤
      ∑ ξ, c ξ * w ξ * g ξ ^ 2 + ∑ ξ, c ξ * (w ξ)⁻¹ * g (τ ξ) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    have hpos := hw ξ
    have hamgm : 2 * g ξ * g (τ ξ) ≤ w ξ * g ξ ^ 2 + (w ξ)⁻¹ * g (τ ξ) ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hpos]
      have : w ξ * (w ξ * g ξ ^ 2 + (w ξ)⁻¹ * g (τ ξ) ^ 2) =
          w ξ ^ 2 * g ξ ^ 2 + g (τ ξ) ^ 2 := by field_simp
      nlinarith [sq_nonneg (w ξ * g ξ - g (τ ξ))]
    linarith [mul_le_mul_of_nonneg_left hamgm (hc ξ)]
  have hreindex : ∑ ξ, c ξ * (w ξ)⁻¹ * g (τ ξ) ^ 2 = ∑ ξ, c ξ * (w (τ.symm ξ))⁻¹ * g ξ ^ 2 :=
    Fintype.sum_equiv τ _ _ fun ξ => by simp only [Equiv.symm_apply_apply, hcτ]
  rw [hreindex, ← sum_add_distrib] at hstep
  calc ∑ ξ, c ξ * g ξ * (g (τ ξ) + g (τ.symm ξ))
      = 2 * ∑ ξ, c ξ * g ξ * g (τ ξ) := by simp only [mul_add, sum_add_distrib, hinv, two_mul]
    _ ≤ _ := hstep.trans_eq (sum_congr rfl fun ξ _ => by ring)

/-- Explicit complex quadratic-form bound for `gabberGalil n`: for every `n ≥ 1` and every
mean-zero function `f : ZMod n × ZMod n → ℂ`,
`‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤ (23 / 3) * ∑ v, ‖f v‖ ^ 2`.
This is an original elementary bound on the unit-shear graph (background: [Gabber and
Galil][GabberGalil1981], [Jimbo and Maruoka][JimboMaruoka1987], [Hoory, Linial, and
Wigderson][HooryLinialWigderson2006]). -/
theorem norm_sum_conj_mul_gabberGalil_le {f : ZMod n × ZMod n → ℂ} (hf : ∑ v, f v = 0) :
    ‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤
      23 / 3 * ∑ v, ‖f v‖ ^ 2 := by
  set F := ZMod.dftProd f
  set g : ZMod n × ZMod n → ℝ := fun ξ => ‖F ξ‖
  let c (a : ZMod n) : ℝ := ‖(1 : ℂ) + ZMod.stdAddChar a‖
  let τ₁ : Equiv.Perm (ZMod n × ZMod n) := shearSnd (-1)
  let τ₂ : Equiv.Perm (ZMod n × ZMod n) := shearFst (-1)
  let w (τ : Equiv.Perm (ZMod n × ZMod n)) (ξ : ZMod n × ZMod n) : ℝ :=
    edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus (τ ξ).1) (toTorus (τ ξ).2)
  have hw_step (a b : ZMod n) :
      edgeWeight (toTorus a) (toTorus b) (toTorus a) (toTorus (b - a)) +
        (edgeWeight (toTorus a) (toTorus (b + a)) (toTorus a) (toTorus b))⁻¹ =
      edgeWeight (toTorus a) (toTorus b) (toTorus a) (toTorus b - toTorus a) +
        edgeWeight (toTorus a) (toTorus b) (toTorus a) (toTorus b + toTorus a) := by
    rw [← edgeWeight_swap_endpoints, edgeWeight_congr rfl rfl rfl (torusDist_toTorus_sub b a),
      edgeWeight_congr rfl rfl rfl (torusDist_toTorus_add b a)]
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)))
  have hpl := congrArg norm (ZMod.sum_conj_mul_dftProd f (adjSum f)).symm
  simp only [norm_mul, norm_pow, Complex.norm_natCast] at hpl
  calc (n : ℝ) ^ 2 * ‖∑ v, conj (f v) * adjSum f v‖
      = ‖∑ ξ, conj (F ξ) * ZMod.dftProd (adjSum f) ξ‖ := hpl
    _ ≤ ∑ ξ, (c ξ.1 * g ξ * (g (τ₁ ξ) + g (τ₁.symm ξ)) +
          c ξ.2 * g ξ * (g (τ₂ ξ) + g (τ₂.symm ξ))) :=
        (norm_sum_le _ _).trans <| sum_le_sum fun ξ _ => by
          rw [norm_mul, Complex.norm_conj, dftProd_adjSum_apply]
          refine (mul_le_mul_of_nonneg_left norm_add₄_le (norm_nonneg _)).trans_eq ?_
          simp only [norm_mul, norm_one_add_stdAddChar_neg, c, g, τ₁, τ₂, shearSnd_apply,
            shearFst_apply, shearSnd_symm, shearFst_symm, neg_neg, one_mul, neg_one_mul,
            ← sub_eq_add_neg]
          ring
    _ ≤ ∑ ξ, (c ξ.1 * (w τ₁ ξ + (w τ₁ (τ₁.symm ξ))⁻¹) * g ξ ^ 2 +
          c ξ.2 * (w τ₂ ξ + (w τ₂ (τ₂.symm ξ))⁻¹) * g ξ ^ 2) := by
        rw [sum_add_distrib, sum_add_distrib]
        exact add_le_add
          (sum_shear_add_symm_le (fun ξ => c ξ.1) (w τ₁) g τ₁
            (fun _ => norm_nonneg _) (fun _ => edgeWeight_pos ..) (fun _ => rfl))
          (sum_shear_add_symm_le (fun ξ => c ξ.2) (w τ₂) g τ₂
            (fun _ => norm_nonneg _) (fun _ => edgeWeight_pos ..) (fun _ => rfl))
    _ ≤ 23 / 3 * ∑ ξ, ‖F ξ‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun ξ _ => ?_
        rcases eq_or_ne ξ 0 with rfl | hξ
        · simp [g, F, hf]
        · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
            (torusWeight_le_twenty_three_thirds
              ((not_and_or.mp (Prod.ext_iff.not.mp hξ)).imp torusDist_toTorus_ne_zero
                torusDist_toTorus_ne_zero))
            (sq_nonneg ‖F ξ‖))
          simp only [c, w, τ₁, τ₂, shearSnd_apply, shearFst_apply, shearSnd_symm, shearFst_symm,
            neg_neg, one_mul, neg_one_mul, ← sub_eq_add_neg, add_sub_cancel_right,
            norm_one_add_stdAddChar, torusWeight, g]
          rw [hw_step ξ.1 ξ.2,
            ← edgeWeight_swap_coords (toTorus ξ.1) (toTorus ξ.2) (toTorus (ξ.1 - ξ.2)),
            ← edgeWeight_swap_coords (toTorus (ξ.1 + ξ.2)) (toTorus ξ.2), hw_step ξ.2 ξ.1,
            edgeWeight_swap_coords (toTorus ξ.1) (toTorus ξ.2),
            edgeWeight_swap_coords (toTorus ξ.1) (toTorus ξ.2)]
          ring
    _ = (n : ℝ) ^ 2 * (23 / 3 * ∑ v, ‖f v‖ ^ 2) := by
        rw [ZMod.sum_norm_sq_dftProd f]; ring

/-- Explicit two-sided spectral expansion bound for `gabberGalil n`: uniformly for every `n ≥ 1`,
the `8`-regular non-lazy unit-shear graph satisfies `(gabberGalil n).spectralExpansion ≤ 23 / 24`
(spectral gap at least `1 / 24`). This is an original elementary bound on the unit-shear
symmetrization of [Gabber and Galil][GabberGalil1981]. -/
theorem spectralExpansion_gabberGalil_le (n : ℕ) [NeZero n] :
    (gabberGalil n).spectralExpansion ≤ 23 / 24 := by
  refine (gabberGalil n).spectralExpansion_le_of_abs_expect_mul_walk_le (by norm_num) fun f hf => ?_
  have hsum0 : ∑ v, (f v : ℂ) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hf
    exact_mod_cast hf.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hq := norm_sum_conj_mul_gabberGalil_le hsum0
  have hreal : ‖∑ v, conj (f v : ℂ) * ∑ e, (f ((gabberGalil n).neighbor v e) : ℂ)‖ =
      |∑ v, f v * ∑ e, f ((gabberGalil n).neighbor v e)| := by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs]
  simp only [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hq
  have hcard : (0 : ℝ) < Fintype.card (ZMod n × ZMod n) := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : (univ.expect fun v => f v * (gabberGalil n).walk f v) =
      (∑ v, f v * ∑ e, f ((gabberGalil n).neighbor v e)) / 8 /
        Fintype.card (ZMod n × ZMod n) := by
    simp only [walk_apply, Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, ← sum_div]
    norm_num
  rw [hexp, abs_div, abs_div, abs_of_pos hcard, show |(8 : ℝ)| = 8 by norm_num,
    Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hcard.le

/-- Uniform Poincaré inequality for `gabberGalil n`: every mean-zero complex function on
`ZMod n × ZMod n` (`n ≥ 1`) satisfies
`∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2` (constant `3`, versus `512`
for `sum_norm_sq_le_shearTranslation`). -/
theorem sum_norm_sq_le_gabberGalil (f : ZMod n × ZMod n → ℂ) (hf : ∑ v, f v = 0) :
    ∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2 := by
  have hreal (g : ZMod n × ZMod n → ℝ) (hg : ∑ v, g v = 0) :
      ∑ v, g v ^ 2 ≤ 3 * ∑ k, ∑ v, (g (gabberGalilMove n k v) - g v) ^ 2 := by
    have hmean : univ.expect g = 0 := by rw [Fintype.expect_eq_sum_div_card, hg, zero_div]
    have hwalk := (le_abs_self _).trans ((gabberGalil n).abs_expect_mul_walk_le hmean)
    rw [gabberGalil] at hwalk
    have hlam := mul_le_mul_of_nonneg_right (spectralExpansion_gabberGalil_le n)
      (expect_nonneg (s := univ) fun v _ => sq_nonneg (g v))
    rw [gabberGalil] at hlam
    have hdir := expect_mul_walk_ofPerms (gabberGalilMove n) g
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hdir
    have hexp : (univ.expect fun v => g v ^ 2) ≤
        3 * ∑ k, univ.expect fun v => (g (gabberGalilMove n k v) - g v) ^ 2 := by
      linarith
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div, ← mul_div_assoc] at hexp
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp hexp
  have hre := hreal (fun v => (f v).re)
    (by simpa only [← Complex.re_sum, Complex.zero_re] using congrArg Complex.re hf)
  have him := hreal (fun v => (f v).im)
    (by simpa only [← Complex.im_sum, Complex.zero_im] using congrArg Complex.im hf)
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, Complex.sub_re, Complex.sub_im,
    sum_add_distrib]
  linarith

/-- Concrete regime check: the bound `23 / 24` is strictly below `1` on the nontrivial `n = 2`
instance. -/
private example : (gabberGalil 2).spectralExpansion < 1 :=
  (spectralExpansion_gabberGalil_le 2).trans_lt (by norm_num)

end Spectral

end Cslib.RotationMap
