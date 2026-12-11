/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Shear
public import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
public import CslibFrontier.Foundations.Combinatorics.Expander.Perm
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Analysis.Fourier.ZModProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Gabber–Galil `8`-regular expander on `ZMod n × ZMod n`

The four affine shears `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x + y + 1, y)`, `(x, y) ↦ (x, y + x)`,
and `(x, y) ↦ (x, y + x + 1)` of `ZMod n × ZMod n` and their inverses form the `8`-regular
multigraph `gabberGalil n` of [Gabber and Galil][GabberGalil1981], analyzed by discrete Fourier
analysis in [Jimbo and Maruoka][JimboMaruoka1987] and [Hoory, Linial, and Wigderson,
Section 8][HooryLinialWigderson2006] (building on [Margulis][Margulis1973]).

Unlike `Cslib.RotationMap.shearTranslation` (which separates the unit translations from the shears
and proves a one-sided bound `λ₂ ≤ 1 - 1 / 4096`), combining each shear with its translated copy
yields an explicit **two-sided** spectral bound directly on the `8`-regular non-lazy graph,
uniformly for every `n ≥ 1`: every nontrivial eigenvalue has absolute value at most `23 / 24`
(`spectralExpansion_gabberGalil_le`, gap `1 / 24`).

The proof uses `ZMod.dftProd` and an elementary reciprocal-symmetric rational edge weight on the
continuous torus `(ℝ / ℤ)²`:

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
3. Plancherel's identity gives `‖∑ v, conj (f v) · A f v‖ ≤ (23 / 3) ∑ v, ‖f v‖²` for every complex
   mean-zero `f` (`norm_sum_conj_mul_gabberGalil_le`), whence `(gabberGalil n).spectralExpansion ≤
   23 / 24` by polarization (`spectralExpansion_le_of_abs_expect_mul_walk_le`), a uniform Poincaré
   inequality with constant `3` (`sum_norm_sq_le_gabberGalil`), and lazy expansion at most `47 / 48`
   (`spectralExpansion_lazy_gabberGalil_le`).

## Main definitions

* `Cslib.RotationMap.gabberGalilMove`: the four affine-shear generators of the Gabber–Galil graph.
* `Cslib.RotationMap.gabberGalil`: the `8`-regular Gabber–Galil multigraph on `ZMod n × ZMod n`.

## Main results

* `Cslib.RotationMap.norm_sum_conj_mul_gabberGalil_le`: complex quadratic-form bound
  `‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤ (23 / 3) * ∑ v, ‖f v‖ ^ 2` for
  mean-zero `f`.
* `Cslib.RotationMap.spectralExpansion_gabberGalil_le`: two-sided non-lazy spectral expansion
  `(gabberGalil n).spectralExpansion ≤ 23 / 24` for every `n ≥ 1`.
* `Cslib.RotationMap.secondEigenvalue_gabberGalil_le`:
  `(gabberGalil n).secondEigenvalue ≤ 23 / 24` for every `n ≥ 1`.
* `Cslib.RotationMap.spectralExpansion_lazy_gabberGalil_le`:
  `(gabberGalil n).lazy.spectralExpansion ≤ 47 / 48` for every `n ≥ 1`.
* `Cslib.RotationMap.sum_norm_sq_le_gabberGalil`: uniform Poincaré inequality
  `∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2` for mean-zero `f`.

## References

* [G. A. Margulis, *Explicit constructions of concentrators*][Margulis1973]
* [O. Gabber, Z. Galil, *Explicit constructions of linear-sized
  superconcentrators*][GabberGalil1981]
* [S. Jimbo, A. Maruoka, *Expanders obtained from affine transformations*][JimboMaruoka1987]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

public section

namespace Cslib.RotationMap

open Finset ComplexConjugate

/-! ### The Gabber–Galil generators and `8`-regular rotation map -/

/-- The four affine-shear generators of the Gabber–Galil graph on `ZMod n × ZMod n`
[Gabber and Galil][GabberGalil1981], [Hoory, Linial, and Wigderson,
Section 8.1][HooryLinialWigderson2006]: `(x, y) ↦ (x + y, y)`, `(x, y) ↦ (x + y + 1, y)`,
`(x, y) ↦ (x, y + x)`, and `(x, y) ↦ (x, y + x + 1)`. -/
@[expose]
def gabberGalilMove (n : ℕ) : Fin 4 → Equiv.Perm (ZMod n × ZMod n) :=
  ![shearFst 1, (shearFst 1).trans (Equiv.addRight (1, 0)),
    shearSnd 1, (shearSnd 1).trans (Equiv.addRight (0, 1))]

/-- The `8`-regular undirected Gabber–Galil multigraph on `ZMod n × ZMod n`, formed by the four
moves of `gabberGalilMove n` and their inverses. -/
@[expose]
def gabberGalil (n : ℕ) : RotationMap (ZMod n × ZMod n) (Fin 4 × Bool) :=
  ofPerms (gabberGalilMove n)

/-- Forward edges of `gabberGalil n` apply `gabberGalilMove n k`. -/
@[simp]
theorem neighbor_gabberGalil_false (n : ℕ) (v : ZMod n × ZMod n) (k : Fin 4) :
    (gabberGalil n).neighbor v (k, false) = gabberGalilMove n k v :=
  rfl

/-- Backward edges of `gabberGalil n` apply `(gabberGalilMove n k).symm`. -/
@[simp]
theorem neighbor_gabberGalil_true (n : ℕ) (v : ZMod n × ZMod n) (k : Fin 4) :
    (gabberGalil n).neighbor v (k, true) = (gabberGalilMove n k).symm v :=
  rfl

/-! ### Continuous torus distance and the `23 / 3` torus weight bound -/

section Torus

/-- Distance from `t : ℝ` to the nearest integer, taking values in `[0, 1 / 2]`. -/
private noncomputable def torusDist (t : ℝ) : ℝ := |t - round t|

private theorem torusDist_nonneg (t : ℝ) : 0 ≤ torusDist t := abs_nonneg _

private theorem torusDist_le_half (t : ℝ) : torusDist t ≤ 1 / 2 := abs_sub_round t

private theorem torusDist_le_abs_sub_int (t : ℝ) (k : ℤ) : torusDist t ≤ |t - k| := by
  unfold torusDist
  rcases eq_or_ne k (round t) with rfl | h
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - round t| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
    have h2 : |(k : ℝ) - round t| ≤ |t - round t| + |t - k| := by
      simpa only [show (k : ℝ) - round t = (t - round t) - (t - k) by ring] using
        abs_sub (t - round t) (t - k)
    linarith [abs_sub_round t]

private theorem torusDist_add_int (t : ℝ) (k : ℤ) : torusDist (t + k) = torusDist t := by
  simp only [torusDist, round_add_intCast, Int.cast_add]
  ring_nf

private theorem torusDist_neg (t : ℝ) : torusDist (-t) = torusDist t := by
  have hle (s : ℝ) : torusDist (-s) ≤ torusDist s :=
    (torusDist_le_abs_sub_int (-s) (-round s)).trans_eq <| by
      rw [Int.cast_neg, show -s - -(round s : ℝ) = -(s - round s) by ring, abs_neg, torusDist]
  exact le_antisymm (hle t) (by simpa only [neg_neg] using hle (-t))

private theorem torusDist_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : torusDist t = t := by
  refine le_antisymm (by simpa [abs_of_nonneg ht0] using torusDist_le_abs_sub_int t 0) ?_
  unfold torusDist
  rcases lt_trichotomy (round t) 0 with hlt | h0 | hgt
  · have hle : (round t : ℝ) ≤ -1 := by exact_mod_cast (show round t ≤ -1 by omega)
    exact (show t ≤ t - round t by linarith).trans (le_abs_self _)
  · simp [h0, abs_of_nonneg ht0]
  · have hge : (1 : ℝ) ≤ round t := by exact_mod_cast (show (1 : ℤ) ≤ round t by omega)
    exact (show t ≤ round t - t by linarith).trans (abs_sub_comm t _ ▸ le_abs_self _)

private theorem torusDist_eq_one_sub {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    torusDist t = 1 - t := by
  rw [← torusDist_neg, ← torusDist_add_int (-t) 1, Int.cast_one, show -t + 1 = 1 - t by ring]
  exact torusDist_eq_self (by linarith) (by linarith)

/-- Modulus identity `‖1 + exp (2 π i t)‖ = 2 cos (π · torusDist t)`. -/
private theorem norm_one_add_exp_two_pi_I (t : ℝ) :
    ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * t)‖ =
      2 * Real.cos (Real.pi * torusDist t) := by
  set s : ℝ := t - round t
  set θ : ℝ := Real.pi * s
  have hexp : Complex.exp (2 * Real.pi * Complex.I * t) =
      Complex.exp (2 * Real.pi * Complex.I * s) := by
    rw [show (t : ℂ) = s + (round t : ℤ) by simp [s], mul_add, Complex.exp_add,
      show 2 * ↑Real.pi * Complex.I * ((round t : ℤ) : ℂ) =
        ((round t : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfac : (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * s) =
      Complex.exp (↑θ * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
    push_cast
    rw [Complex.cos]
    have hmul : Complex.exp (↑θ * Complex.I) *
        (Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I))) =
        Complex.exp (2 * Real.pi * Complex.I * s) + 1 := by
      rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        show (θ : ℂ) * Complex.I + ↑θ * Complex.I = 2 * ↑Real.pi * Complex.I * ↑s by
          simp only [θ, Complex.ofReal_mul]; ring]
    rw [← neg_mul] at hmul
    linear_combination hmul.symm
  have hcos_eq : Real.cos θ = Real.cos (Real.pi * torusDist t) := by
    rw [← Real.cos_abs θ]
    simp only [θ, torusDist, s, abs_mul, abs_of_pos Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (Real.pi * torusDist t) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [torusDist_nonneg t, Real.pi_pos],
       by nlinarith [torusDist_le_half t, Real.pi_pos]⟩
  rw [hexp, hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, hcos_eq, abs_of_nonneg (by linarith)]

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
  have ha0 : 0 < a := by_contra fun h => by
    have ha : a = 0 := le_antisymm (le_of_not_gt h) (hb0.trans hyx)
    exact hne.elim (· ha) (· (le_antisymm (hyx.trans ha.le) hb0))
  have hda : torusDist a = a := torusDist_eq_self ha0.le ha1
  have hdb : torusDist b = b := torusDist_eq_self hb0 (hyx.trans ha1)
  rcases le_or_gt 1 (2 * a + b) with hlarge | hsmall
  · -- Wrap-around region `2 a + b ≥ 1`: `cos (π a) + cos (π b) ≤ 9 / 8` and each weight `≤ 3 / 2`.
    have hcos_le : Real.cos (Real.pi * b) ≤ Real.cos (Real.pi * (1 - 2 * a)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have hcos_eq : Real.cos (Real.pi * (1 - 2 * a)) = 1 - 2 * Real.cos (Real.pi * a) ^ 2 := by
      rw [show Real.pi * (1 - 2 * a) = Real.pi - 2 * (Real.pi * a) by ring, Real.cos_pi_sub,
        Real.cos_two_mul]
      ring
    have hsum : Real.cos (Real.pi * a) + Real.cos (Real.pi * b) ≤ 9 / 8 := by
      nlinarith [sq_nonneg (Real.cos (Real.pi * a) - 1 / 4)]
    have hca : 0 ≤ Real.cos (Real.pi * a) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hcb : 0 ≤ Real.cos (Real.pi * b) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    unfold torusWeight
    rw [hda, hdb]
    nlinarith [edgeWeight_le a b a (b - a), edgeWeight_le a b a (b + a),
      edgeWeight_le a b (a - b) b, edgeWeight_le a b (a + b) b]
  · -- Interior `2 a + b < 1`: split into `b = 0`, `b = a`, and `0 < b < a`.
    have hd0 : torusDist 0 = 0 := torusDist_eq_self le_rfl (by norm_num)
    have hca : Real.cos (Real.pi * torusDist a) ≤ 1 := Real.cos_le_one _
    have hcb : Real.cos (Real.pi * torusDist b) ≤ 1 := Real.cos_le_one _
    rcases hb0.eq_or_lt with hb_eq | hb_pos
    · rw [← hb_eq] at hcb ⊢
      have hna : torusDist (-a) = a := (torusDist_neg a).trans hda
      have hw1 : edgeWeight a 0 a (0 - a) = 5 / 6 := by
        simp [edgeWeight, hda, hd0, hna, max_eq_left ha0.le, min_eq_right ha0.le, ha0]
      have hw2 : edgeWeight a 0 a (0 + a) = 5 / 6 := by
        simp [edgeWeight, hda, hd0, max_eq_left ha0.le, min_eq_right ha0.le, ha0]
      have hw3 : edgeWeight a 0 a 0 = 1 := by
        simp [edgeWeight, hda, hd0, max_eq_left ha0.le, min_eq_right ha0.le]
      unfold torusWeight
      rw [hw1, hw2, sub_zero, add_zero, hw3]
      linarith
    · rcases hyx.eq_or_lt with hba | hba
      · rw [hba]
        have hadd : a < torusDist (a + a) := lt_torusDist_add ha0 le_rfl (by linarith)
        have hw0 : edgeWeight a a a 0 = 6 / 5 := by
          simp [edgeWeight, hda, hd0, max_eq_left ha0.le, min_eq_right ha0.le, ha0]
        have hw1 : edgeWeight a a a (a + a) = 2 / 3 := by
          simp [edgeWeight, hda, max_eq_right hadd.le, hadd]
        unfold torusWeight
        rw [sub_self, edgeWeight_swap_coords a a a 0, edgeWeight_swap_coords a a a (a + a),
          hw0, hw1]
        linarith
      · have hdab : torusDist (a - b) = a - b :=
          torusDist_eq_self (by linarith) (by linarith)
        have hdba : torusDist (b - a) = a - b := by
          rw [← neg_sub a b, torusDist_neg, hdab]
        have hadd : a < torusDist (a + b) := lt_torusDist_add hb_pos hba.le hsmall
        have hsub_le : a - b ≤ a := by linarith
        have hw1 : edgeWeight a b a (b - a) = 1 := by
          simp only [edgeWeight, hda, hdb, hdba, max_eq_left hba.le, min_eq_right hba.le,
            max_eq_left hsub_le, min_eq_right hsub_le]
          split_ifs <;> linarith
        have hw2 : edgeWeight a b a (b + a) = 2 / 3 := by
          simp only [edgeWeight, hda, hdb, max_eq_left hba.le, add_comm b a,
            ite_eq_left (lt_max_of_lt_right hadd)]
        have hw3 : edgeWeight a b (a - b) b = 3 / 2 := by
          have hlt : max (a - b) b < a := max_lt (by linarith) hba
          simp only [edgeWeight, hda, hdb, hdab, max_eq_left hba.le, ite_eq_right hlt.le.not_gt,
            ite_eq_left hlt]
        have hw4 : edgeWeight a b (a + b) b = 2 / 3 := by
          simp only [edgeWeight, hda, hdb, max_eq_left hba.le,
            ite_eq_left (lt_max_of_lt_left hadd)]
        unfold torusWeight
        rw [hw1, hw2, hw3, hw4]
        linarith

end Torus

/-! ### Discrete Fourier bound on `ZMod n × ZMod n` and spectral expansion -/

section Spectral

variable {n : ℕ} [NeZero n]

/-- Embedding `a : ZMod n` into `ℝ / ℤ` as `a.val / n`. -/
private noncomputable def toTorus (a : ZMod n) : ℝ := (a.val : ℝ) / n

private theorem torusDist_toTorus_add (a b : ZMod n) :
    torusDist (toTorus (a + b)) = torusDist (toTorus a + toTorus b) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : (((a.val + b.val) % n : ℕ) : ℝ) + n * (((a.val + b.val) / n : ℕ) : ℝ) =
      a.val + b.val := by exact_mod_cast Nat.mod_add_div (a.val + b.val) n
  set q : ℤ := ↑((a.val + b.val) / n)
  have h : toTorus (a + b) = toTorus a + toTorus b + (-q : ℤ) := by
    simp only [toTorus, ZMod.val_add, q, Int.cast_neg, Int.cast_natCast]
    field_simp
    linarith
  rw [h, torusDist_add_int]

private theorem torusDist_toTorus_sub (a b : ZMod n) :
    torusDist (toTorus (a - b)) = torusDist (toTorus a - toTorus b) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmod : ((a - b).val + b.val) % n = a.val := by rw [← ZMod.val_add, sub_add_cancel]
  set q : ℕ := ((a - b).val + b.val) / n
  have hnat : ((a - b).val : ℝ) + b.val = a.val + n * q := by
    have := Nat.mod_add_div ((a - b).val + b.val) n
    rw [hmod] at this
    exact_mod_cast this.symm
  have hq : toTorus (a - b) = toTorus a - toTorus b + (q : ℤ) := by
    simp only [toTorus, Int.cast_natCast]; field_simp; linarith
  rw [hq, torusDist_add_int]

private theorem torusDist_toTorus_ne_zero {a : ZMod n} (ha : a ≠ 0) :
    torusDist (toTorus a) ≠ 0 := fun h0 => ha <| by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ht : toTorus a = (round (toTorus a) : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp h0)
  have h0' : (0 : ℤ) ≤ round (toTorus a) := by
    have : ((0 : ℤ) : ℝ) ≤ ((round (toTorus a) : ℤ) : ℝ) := by
      rw [← ht, Int.cast_zero]
      exact div_nonneg a.val.cast_nonneg hn.le
    exact_mod_cast this
  have h1' : round (toTorus a) < 1 := by
    have : ((round (toTorus a) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [← ht, Int.cast_one]
      exact (div_lt_one hn).mpr (Nat.cast_lt.mpr (ZMod.val_lt a))
    exact_mod_cast this
  have hr0 : round (toTorus a) = 0 := by omega
  rw [hr0, Int.cast_zero, toTorus, div_eq_zero_iff] at ht
  exact (ZMod.val_eq_zero a).mp (Nat.cast_eq_zero.mp (ht.resolve_right hn.ne'))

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
    have hmv :
        gabberGalilMove n 0 (x, y) = (x + y, y) ∧
        (gabberGalilMove n 0).symm (x, y) = (x - y, y) ∧
        gabberGalilMove n 1 (x, y) = (x + y + 1, y) ∧
        (gabberGalilMove n 1).symm (x, y) = (x - y - 1, y) ∧
        gabberGalilMove n 2 (x, y) = (x, y + x) ∧
        (gabberGalilMove n 2).symm (x, y) = (x, y - x) ∧
        gabberGalilMove n 3 (x, y) = (x, y + x + 1) ∧
        (gabberGalilMove n 3).symm (x, y) = (x, y - x - 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ext <;> simp [gabberGalilMove, Equiv.addRight, shearFst_symm, shearSnd_symm] <;> ring
    rcases hmv with ⟨h0, h0s, h1, h1s, h2, h2s, h3, h3s⟩
    simp only [adjSum, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      neighbor_gabberGalil_false, neighbor_gabberGalil_true, h0, h0s, h1, h1s, h2, h2s, h3, h3s,
      Pi.add_apply, t₁, t₂, s₁, s₂, Prod.mk_add_mk, add_zero, one_mul, neg_one_mul]
    rw [show x + -1 + -y = x - y - 1 by ring, show y + -1 + -x = y - x - 1 by ring,
      ← sub_eq_add_neg x y, ← sub_eq_add_neg y x]
    ring
  rw [hsum]
  simp only [ZMod.dftProd_add, Pi.add_apply]
  rw [ZMod.dftProd_comp_shearFst f 1, ZMod.dftProd_comp_shearFst f (-1),
    ZMod.dftProd_comp_shearFst t₁ 1, ZMod.dftProd_comp_add f (1, 0),
    ZMod.dftProd_comp_add s₁ (-1, 0), ZMod.dftProd_comp_shearFst f (-1),
    ZMod.dftProd_comp_shearSnd f 1, ZMod.dftProd_comp_shearSnd f (-1),
    ZMod.dftProd_comp_shearSnd t₂ 1, ZMod.dftProd_comp_add f (0, 1),
    ZMod.dftProd_comp_add s₂ (0, -1), ZMod.dftProd_comp_shearSnd f (-1)]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, one_mul, neg_one_mul, sub_neg_eq_add]
  ring

/-- Weighted AM–GM along one dual shear `τ : Equiv.Perm (ZMod n × ZMod n)`. -/
private theorem two_mul_sum_shear_le (c w : ZMod n × ZMod n → ℝ) (g : ZMod n × ZMod n → ℝ)
    (τ : Equiv.Perm (ZMod n × ZMod n)) (hc : ∀ ξ, 0 ≤ c ξ) (hw : ∀ ξ, 0 < w ξ)
    (hcτ : ∀ ξ, c (τ.symm ξ) = c ξ) :
    2 * ∑ ξ, c ξ * g ξ * g (τ ξ) ≤ ∑ ξ, c ξ * (w ξ + (w (τ.symm ξ))⁻¹) * g ξ ^ 2 := by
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
  have hreindex : ∑ ξ, c ξ * (w ξ)⁻¹ * g (τ ξ) ^ 2 = ∑ ξ, c ξ * (w (τ.symm ξ))⁻¹ * g ξ ^ 2 := by
    refine Fintype.sum_equiv τ _ _ fun ξ => ?_
    simp only [Equiv.symm_apply_apply, ← hcτ (τ ξ)]
  rw [hreindex, ← sum_add_distrib] at hstep
  exact hstep.trans_eq (sum_congr rfl fun ξ _ => by ring)

/-- Real-part Plancherel identity from polarizing `ZMod.sum_norm_sq_dftProd`. -/
private theorem mul_re_sum_conj_mul_eq (f g : ZMod n × ZMod n → ℂ) :
    (n : ℝ) ^ 2 * (∑ v, conj (f v) * g v).re =
      (∑ ξ, conj (ZMod.dftProd f ξ) * ZMod.dftProd g ξ).re := by
  have hpol (p q : ZMod n × ZMod n → ℂ) :
      ∑ a, ‖p a + q a‖ ^ 2 - ∑ a, ‖p a - q a‖ ^ 2 = 4 * (∑ a, conj (p a) * q a).re := by
    rw [← sum_sub_distrib, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hadd : ∑ ξ, ‖ZMod.dftProd (f + g) ξ‖ ^ 2 = (n : ℝ) ^ 2 * ∑ v, ‖(f + g) v‖ ^ 2 :=
    ZMod.sum_norm_sq_dftProd (f + g)
  have hsub : ∑ ξ, ‖ZMod.dftProd (f - g) ξ‖ ^ 2 = (n : ℝ) ^ 2 * ∑ v, ‖(f - g) v‖ ^ 2 :=
    ZMod.sum_norm_sq_dftProd (f - g)
  rw [ZMod.dftProd_add] at hadd
  rw [ZMod.dftProd_sub] at hsub
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  linear_combination
    (hpol (ZMod.dftProd f) (ZMod.dftProd g) - hadd + hsub - (n : ℝ) ^ 2 * hpol f g) / 4

/-- Full complex Plancherel identity `n ^ 2 * ∑ v, conj (f v) * g v = ∑ ξ, conj (F ξ) * G ξ`. -/
private theorem mul_sum_conj_mul_dftProd (f g : ZMod n × ZMod n → ℂ) :
    ((n : ℂ) ^ 2) * ∑ v, conj (f v) * g v =
      ∑ ξ, conj (ZMod.dftProd f ξ) * ZMod.dftProd g ξ := by
  have hn_cast : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  apply Complex.ext
  · rw [hn_cast, Complex.re_ofReal_mul]
    exact mul_re_sum_conj_mul_eq f g
  · have him := mul_re_sum_conj_mul_eq f (Complex.I • g)
    rw [ZMod.dftProd_smul] at him
    have hre (p q : ZMod n × ZMod n → ℂ) :
        (∑ a, conj (p a) * (Complex.I * q a)).re = -(∑ a, conj (p a) * q a).im := by
      simp only [Complex.re_sum, Complex.im_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, hre] at him
    rw [hn_cast, Complex.im_ofReal_mul]
    linarith

/-- **Complex quadratic-form bound for the Gabber–Galil graph**
[Gabber and Galil][GabberGalil1981], [Jimbo and Maruoka][JimboMaruoka1987],
[Hoory, Linial, and Wigderson, Section 8][HooryLinialWigderson2006]: for every `n ≥ 1` and every
mean-zero function `f : ZMod n × ZMod n → ℂ`,
`‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤ (23 / 3) * ∑ v, ‖f v‖ ^ 2`. -/
theorem norm_sum_conj_mul_gabberGalil_le {f : ZMod n × ZMod n → ℂ} (hf : ∑ v, f v = 0) :
    ‖∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)‖ ≤
      23 / 3 * ∑ v, ‖f v‖ ^ 2 := by
  set F := ZMod.dftProd f
  set g : ZMod n × ZMod n → ℝ := fun ξ => ‖F ξ‖
  have hg0 : g 0 = 0 := by simp [g, F, hf]
  let τ₁ : Equiv.Perm (ZMod n × ZMod n) := shearSnd (-1)
  let τ₂ : Equiv.Perm (ZMod n × ZMod n) := shearFst (-1)
  have hτ₁ (ξ : ZMod n × ZMod n) : τ₁ ξ = (ξ.1, ξ.2 - ξ.1) :=
    Prod.ext rfl (by simp [τ₁, sub_eq_add_neg])
  have hτ₁s (ξ : ZMod n × ZMod n) : τ₁.symm ξ = (ξ.1, ξ.2 + ξ.1) :=
    Prod.ext rfl (by simp [τ₁, shearSnd_symm])
  have hτ₂ (ξ : ZMod n × ZMod n) : τ₂ ξ = (ξ.1 - ξ.2, ξ.2) :=
    Prod.ext (by simp [τ₂, sub_eq_add_neg]) rfl
  have hτ₂s (ξ : ZMod n × ZMod n) : τ₂.symm ξ = (ξ.1 + ξ.2, ξ.2) :=
    Prod.ext (by simp [τ₂, shearFst_symm]) rfl
  -- Step 1: triangle inequality + inverse-shear reindexing on Fourier inner product
  have hsym {τ : Equiv.Perm (ZMod n × ZMod n)} {c : ZMod n × ZMod n → ℝ}
      (hc : ∀ ξ, c (τ ξ) = c ξ) :
      ∑ ξ, c ξ * g ξ * g (τ.symm ξ) = ∑ ξ, c ξ * g ξ * g (τ ξ) := by
    rw [← Equiv.sum_comp τ]
    exact sum_congr rfl fun ξ _ => by rw [Equiv.symm_apply_apply, hc]; ring
  have htri : ‖∑ ξ, conj (F ξ) * ZMod.dftProd (adjSum f) ξ‖ ≤
      2 * ∑ ξ, ‖(1 : ℂ) + ZMod.stdAddChar ξ.1‖ * g ξ * g (τ₁ ξ) +
      2 * ∑ ξ, ‖(1 : ℂ) + ZMod.stdAddChar ξ.2‖ * g ξ * g (τ₂ ξ) := by
    have hpt : ‖∑ ξ, conj (F ξ) * ZMod.dftProd (adjSum f) ξ‖ ≤
        ∑ ξ, (‖(1 : ℂ) + ZMod.stdAddChar ξ.1‖ * g ξ * g (τ₁ ξ) +
              ‖(1 : ℂ) + ZMod.stdAddChar ξ.1‖ * g ξ * g (τ₁.symm ξ) +
              ‖(1 : ℂ) + ZMod.stdAddChar ξ.2‖ * g ξ * g (τ₂ ξ) +
              ‖(1 : ℂ) + ZMod.stdAddChar ξ.2‖ * g ξ * g (τ₂.symm ξ)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun ξ _ => by
        rw [norm_mul, Complex.norm_conj, dftProd_adjSum_apply, ← hτ₁, ← hτ₁s, ← hτ₂, ← hτ₂s]
        have h4 : ‖(1 + ZMod.stdAddChar ξ.1) * F (τ₁ ξ) +
            (1 + ZMod.stdAddChar (-ξ.1)) * F (τ₁.symm ξ) +
            (1 + ZMod.stdAddChar ξ.2) * F (τ₂ ξ) +
            (1 + ZMod.stdAddChar (-ξ.2)) * F (τ₂.symm ξ)‖ ≤ _ := norm_add₄_le
        simp only [norm_mul, norm_one_add_stdAddChar_neg] at h4
        exact (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans_eq (by simp only [g]; ring)
    simp only [sum_add_distrib] at hpt
    rw [hsym (τ := τ₁) (fun _ => rfl), hsym (τ := τ₂) (fun _ => rfl)] at hpt
    linarith
  -- Step 2: weighted AM-GM along `τ₁` and `τ₂` + continuous torus inequality
  let w₁ (ξ : ZMod n × ZMod n) : ℝ :=
    edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus (τ₁ ξ).1) (toTorus (τ₁ ξ).2)
  let w₂ (ξ : ZMod n × ZMod n) : ℝ :=
    edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus (τ₂ ξ).1) (toTorus (τ₂ ξ).2)
  have hw₁ := two_mul_sum_shear_le (fun ξ => ‖(1 : ℂ) + ZMod.stdAddChar ξ.1‖) w₁ g τ₁
    (fun _ => norm_nonneg _) (fun _ => edgeWeight_pos ..) (fun _ => rfl)
  have hw₂ := two_mul_sum_shear_le (fun ξ => ‖(1 : ℂ) + ZMod.stdAddChar ξ.2‖) w₂ g τ₂
    (fun _ => norm_nonneg _) (fun _ => edgeWeight_pos ..) (fun _ => rfl)
  have hw₁_eq (ξ : ZMod n × ZMod n) : w₁ ξ + (w₁ (τ₁.symm ξ))⁻¹ =
      edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1) (toTorus ξ.2 - toTorus ξ.1) +
      edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1) (toTorus ξ.2 + toTorus ξ.1) := by
    have ha : w₁ ξ =
        edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1) (toTorus ξ.2 - toTorus ξ.1) := by
      simp only [w₁, hτ₁]
      exact edgeWeight_congr rfl rfl rfl (torusDist_toTorus_sub ξ.2 ξ.1)
    have hb : (w₁ (τ₁.symm ξ))⁻¹ =
        edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1) (toTorus ξ.2 + toTorus ξ.1) := by
      dsimp only [w₁]
      rw [Equiv.apply_symm_apply, hτ₁s, ← edgeWeight_swap_endpoints]
      exact edgeWeight_congr rfl rfl rfl (torusDist_toTorus_add ξ.2 ξ.1)
    rw [ha, hb]
  have hw₂_eq (ξ : ZMod n × ZMod n) : w₂ ξ + (w₂ (τ₂.symm ξ))⁻¹ =
      edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1 - toTorus ξ.2) (toTorus ξ.2) +
      edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1 + toTorus ξ.2) (toTorus ξ.2) := by
    have ha : w₂ ξ =
        edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1 - toTorus ξ.2) (toTorus ξ.2) := by
      simp only [w₂, hτ₂]
      exact edgeWeight_congr rfl rfl (torusDist_toTorus_sub ξ.1 ξ.2) rfl
    have hb : (w₂ (τ₂.symm ξ))⁻¹ =
        edgeWeight (toTorus ξ.1) (toTorus ξ.2) (toTorus ξ.1 + toTorus ξ.2) (toTorus ξ.2) := by
      dsimp only [w₂]
      rw [Equiv.apply_symm_apply, hτ₂s, ← edgeWeight_swap_endpoints]
      exact edgeWeight_congr rfl rfl (torusDist_toTorus_add ξ.1 ξ.2) rfl
    rw [ha, hb]
  have hfour : ‖∑ ξ, conj (F ξ) * ZMod.dftProd (adjSum f) ξ‖ ≤ 23 / 3 * ∑ ξ, ‖F ξ‖ ^ 2 := by
    refine (htri.trans (add_le_add hw₁ hw₂)).trans ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun ξ _ => ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [g, hg0]
    · have htw : ‖(1 : ℂ) + ZMod.stdAddChar ξ.1‖ * (w₁ ξ + (w₁ (τ₁.symm ξ))⁻¹) * g ξ ^ 2 +
          ‖(1 : ℂ) + ZMod.stdAddChar ξ.2‖ * (w₂ ξ + (w₂ (τ₂.symm ξ))⁻¹) * g ξ ^ 2 =
          torusWeight (toTorus ξ.1) (toTorus ξ.2) * ‖F ξ‖ ^ 2 := by
        rw [hw₁_eq, hw₂_eq, norm_one_add_stdAddChar, norm_one_add_stdAddChar, torusWeight]
        simp only [g]; ring
      have hne : torusDist (toTorus ξ.1) ≠ 0 ∨ torusDist (toTorus ξ.2) ≠ 0 := by
        rcases not_and_or.mp (mt (fun h : ξ.1 = 0 ∧ ξ.2 = 0 => Prod.ext h.1 h.2) hξ) with h1 | h2
        · exact Or.inl (torusDist_toTorus_ne_zero h1)
        · exact Or.inr (torusDist_toTorus_ne_zero h2)
      rw [htw]
      exact mul_le_mul_of_nonneg_right (torusWeight_le_twenty_three_thirds hne) (sq_nonneg _)
  -- Step 3: pull back to vertex space via Plancherel and `sum_norm_sq_dftProd`
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n))
  refine le_of_mul_le_mul_left ?_ hn
  have hpl := congrArg norm (mul_sum_conj_mul_dftProd f (adjSum f))
  simp only [norm_mul, norm_pow, Complex.norm_natCast] at hpl
  calc (n : ℝ) ^ 2 * ‖∑ v, conj (f v) * adjSum f v‖
      ≤ 23 / 3 * ∑ ξ, ‖F ξ‖ ^ 2 := hpl.trans_le hfour
    _ = (n : ℝ) ^ 2 * (23 / 3 * ∑ v, ‖f v‖ ^ 2) := by
        rw [ZMod.sum_norm_sq_dftProd f]; ring

/-- **Two-sided spectral expansion of the Gabber–Galil graph**
[Gabber and Galil][GabberGalil1981], [Jimbo and Maruoka][JimboMaruoka1987],
[Hoory, Linial, and Wigderson, Section 8][HooryLinialWigderson2006]: uniformly for every `n ≥ 1`,
the `8`-regular non-lazy graph `gabberGalil n` has `(gabberGalil n).spectralExpansion ≤ 23 / 24`
(spectral gap at least `1 / 24`). -/
theorem spectralExpansion_gabberGalil_le (n : ℕ) [NeZero n] :
    (gabberGalil n).spectralExpansion ≤ 23 / 24 := by
  refine (gabberGalil n).spectralExpansion_le_of_abs_expect_mul_walk_le (by norm_num) fun f hf => ?_
  have hsum0 : ∑ v, (f v : ℂ) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hf
    exact_mod_cast hf.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hq := norm_sum_conj_mul_gabberGalil_le hsum0
  have hreal : ‖∑ v, conj (f v : ℂ) * ∑ e, (f ((gabberGalil n).neighbor v e) : ℂ)‖ =
      |∑ v, f v * ∑ e, f ((gabberGalil n).neighbor v e)| := by
    push_cast [← Complex.ofReal_sum, ← Complex.ofReal_mul]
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

/-- **Second eigenvalue of the Gabber–Galil graph**: `(gabberGalil n).secondEigenvalue ≤ 23 / 24`
uniformly for every `n ≥ 1`. -/
theorem secondEigenvalue_gabberGalil_le (n : ℕ) [NeZero n] :
    (gabberGalil n).secondEigenvalue ≤ 23 / 24 :=
  (gabberGalil n).secondEigenvalue_le_spectralExpansion.trans (spectralExpansion_gabberGalil_le n)

/-- **Lazy spectral expansion of the Gabber–Galil graph**:
`(gabberGalil n).lazy.spectralExpansion ≤ 47 / 48` uniformly for every `n ≥ 1`. -/
theorem spectralExpansion_lazy_gabberGalil_le (n : ℕ) [NeZero n] :
    (gabberGalil n).lazy.spectralExpansion ≤ 47 / 48 := by
  linarith [(gabberGalil n).spectralExpansion_lazy_le_one_add_secondEigenvalue_div_two,
    secondEigenvalue_gabberGalil_le n]

/-- **Uniform Poincaré inequality for the Gabber–Galil graph**: every mean-zero complex function
on `ZMod n × ZMod n` (`n ≥ 1`) satisfies
`∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2` (constant `3`, versus `512`
for `sum_norm_sq_le_shearTranslation`). -/
theorem sum_norm_sq_le_gabberGalil (f : ZMod n × ZMod n → ℂ) (hf : ∑ v, f v = 0) :
    ∑ v, ‖f v‖ ^ 2 ≤ 3 * ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2 := by
  have hre : (∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)).re ≤
      23 / 3 * ∑ v, ‖f v‖ ^ 2 :=
    (Complex.re_le_norm _).trans (norm_sum_conj_mul_gabberGalil_le hf)
  have hdir : ∑ k, ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2 =
      8 * ∑ v, ‖f v‖ ^ 2 - (∑ v, conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)).re := by
    have hmove (k : Fin 4) : ∑ v, ‖f (gabberGalilMove n k v) - f v‖ ^ 2 =
        2 * ∑ v, ‖f v‖ ^ 2 -
          ((∑ v, conj (f v) * f (gabberGalilMove n k v)).re +
           (∑ v, conj (f v) * f ((gabberGalilMove n k).symm v)).re) := by
      have hnorm : ∑ v, ‖f (gabberGalilMove n k v)‖ ^ 2 = ∑ v, ‖f v‖ ^ 2 :=
        Equiv.sum_comp (gabberGalilMove n k) fun v => ‖f v‖ ^ 2
      have hinv : (∑ v, conj (f v) * f ((gabberGalilMove n k).symm v)).re =
          (∑ v, conj (f v) * f (gabberGalilMove n k v)).re := by
        rw [← Equiv.sum_comp (gabberGalilMove n k)]
        simp only [Equiv.symm_apply_apply, Complex.re_sum]
        refine sum_congr rfl fun v _ => ?_
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have hexp (v : ZMod n × ZMod n) : ‖f (gabberGalilMove n k v) - f v‖ ^ 2 =
          ‖f (gabberGalilMove n k v)‖ ^ 2 + ‖f v‖ ^ 2 -
            2 * (conj (f v) * f (gabberGalilMove n k v)).re := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp only [hexp, sum_sub_distrib, sum_add_distrib, hnorm, hinv, ← mul_sum, ← Complex.re_sum]
      ring
    have hsum_e (v : ZMod n × ZMod n) :
        (conj (f v) * ∑ e, f ((gabberGalil n).neighbor v e)).re =
          ∑ k : Fin 4, (conj (f v) * f (gabberGalilMove n k v)).re +
          ∑ k : Fin 4, (conj (f v) * f ((gabberGalilMove n k).symm v)).re := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, neighbor_gabberGalil_false, neighbor_gabberGalil_true,
        mul_add, sum_add_distrib, mul_sum, Complex.add_re, Complex.re_sum]
      ring
    simp only [hmove, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, Complex.re_sum, hsum_e]
    rw [sum_comm (f := fun k v => (conj (f v) * f (gabberGalilMove n k v)).re),
      sum_comm (f := fun k v => (conj (f v) * f ((gabberGalilMove n k).symm v)).re)]
    ring
  linarith

end Spectral

end Cslib.RotationMap
