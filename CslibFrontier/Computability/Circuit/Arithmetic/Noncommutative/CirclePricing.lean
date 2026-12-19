/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Hubs
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circle placement, auxiliary-hub geometry, and Euclidean pricing for non-commutative tensors

This module formalizes the geometric and tensor-pricing core of Ran Raz's exponential lower-bound
argument for non-commutative arithmetic circuits ([Raz2026NonCommutative], §§5.1 and 5.3, pp.
12–16), unified directly with the canonical `noncommWordTensor`, `BalancedInterval`, `doubled`,
`PartyTensor.push_le_prod_wire_hubs`, and `PartyTensor.SpectralSpace` APIs:

1. **Circle placement (`circleSite`) and balanced-interval auxiliary hubs (`intervalCentroidSum`,
   `auxSiteLeft`, `auxSiteRight`)** ([Raz2026NonCommutative], §§5.1 and 5.3, pp. 12 and 15–16):
   `circleSite d j` places position `j : Fin d` at `(cos (2π j / d), sin (2π j / d)) ∈ ℝ²`.
   For even `d = 2k`, antipodal slots `firstSlot r` and `secondSlot r` sit at distance `2`
   (`dist_circleSite_antipodal`), and consecutive sites lie at chord distance `2 sin(π / d)`
   (`dist_circleSite_step`). For every balanced interval `I : BalancedInterval d` (`d ≥ 3`), the
   centroid sum `A = ∑_{j ∈ I} circleSite d j` satisfies `‖A‖ = sin(π |I| / d) / sin(π / d) ≥ d / 4`
   (`norm_intervalCentroidSum`, `quarter_mul_le_norm_intervalCentroidSum`), so placing
   `u = A / (3 ‖A‖)` and `v = -u` yields hub distance `2 / 3` (`dist_auxSiteLeft_auxSiteRight`) and
   total star-wire length at most `8 d / 9` (`sum_dist_circleSite_aux_le`).
2. **Universal path-wire diagonal-rate bound (`unit_le_prod_path_wire`,
   `delta_image_le_sum_path_dist`, `delta_circleSite_le_two_pi`)**:
   over any commutative semiring `K`, the `d`-party diagonal `unit K (Fin d) q` is a restriction of
   a path of `d - 1` wires connecting consecutive parties. Consequently, in every `SpectralSpace`
   over any field `K` (finite or infinite, without assuming a mean-width patch formula), the
   diagonal rate of any `Fin d`-indexed placement is bounded by the total path length, giving
   `S.delta (Finset.univ.image (circleSite d)) ≤ 2 * π` for all `d ≥ 2`.
3. **Exact price of `doubled`, summand price bound, and balanced-cover rank lower bound**
   ([Raz2026NonCommutative], eq. (7), p. 12; Lemma 5.2, p. 13; §5.4, pp. 16–17):
   in any `SpectralSpace K (EuclideanSpace ℝ (Fin 2))`:
   * `price_noncommWordTensor_doubled`: the `2k`-party word tensor of `doubled K (Fin n) k` has
     exact price `2k · log n` (and `2k · log₂ n` bits in `priceBits_noncommWordTensor_doubled`).
   * `price_le_of_balancedInterval_rank`: every nonzero `d`-party tensor (`d ≥ 3`) with leg sizes
     `q ≥ 1` and flattening rank `≤ r` (`r ≥ 1`) across a balanced interval `I` has price at most
     `(8 d / 9) log q + (2 / 3) log r`.
   * `rank_lower_bound_of_balancedCover` and `rank_lower_bound_of_balancedCover_delta_le_pi`: any
     balanced-interval rank-`r` cover of `noncommWordTensor K (doubled K (Fin n) k) (2 * k)`
     (`k ≥ 2`, `n ≥ 1`, `r ≥ 1`) satisfies `n ^ (k / 3) / (k ^ 2) ^ (3 * π) ≤ r` unconditionally
     from `S` alone, and `n ^ (k / 3) / k ^ (3 * π) ≤ r` when the circle rate satisfies `≤ π`.

## Main definitions

* `Cslib.Circuits.Arithmetic.circleSite`: unit-circle placement `Fin d → EuclideanSpace ℝ (Fin 2)`.
* `Cslib.Circuits.Arithmetic.intervalCentroidSum`: sum of circle sites over a balanced interval.
* `Cslib.Circuits.Arithmetic.auxSiteLeft`, `Cslib.Circuits.Arithmetic.auxSiteRight`: auxiliary hub
  sites `±A / (3 ‖A‖)`.

## Main results

* `Cslib.Circuits.Arithmetic.norm_circleSite`,
  `Cslib.Circuits.Arithmetic.dist_circleSite_antipodal`,
  `Cslib.Circuits.Arithmetic.dist_circleSite_step`,
  `Cslib.Circuits.Arithmetic.sum_circleSite`.
* `Cslib.Circuits.Arithmetic.norm_intervalCentroidSum`,
  `Cslib.Circuits.Arithmetic.quarter_mul_le_norm_intervalCentroidSum`,
  `Cslib.Circuits.Arithmetic.dist_auxSiteLeft_auxSiteRight`,
  `Cslib.Circuits.Arithmetic.sum_dist_circleSite_aux_le`.
* `Cslib.Circuits.Arithmetic.unit_le_prod_path_wire`,
  `Cslib.Circuits.Arithmetic.delta_image_le_sum_path_dist`,
  `Cslib.Circuits.Arithmetic.delta_circleSite_le_two_pi`.
* `Cslib.Circuits.Arithmetic.price_noncommWordTensor_doubled`,
  `Cslib.Circuits.Arithmetic.priceBits_noncommWordTensor_doubled`,
  `Cslib.Circuits.Arithmetic.price_le_of_balancedInterval_rank`,
  `Cslib.Circuits.Arithmetic.rank_lower_bound_of_balancedCover`,
  `Cslib.Circuits.Arithmetic.rank_lower_bound_of_balancedCover_delta_le_pi`.

## References

* [R. Raz, *Exponential Lower Bounds for Non-Commutative Circuits*][Raz2026NonCommutative],
  arXiv:2612.06725v2 (Dec 2026), §§5.1 and 5.3–5.4, pp. 12–17.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset Cslib.PartyTensor
open scoped RealInnerProductSpace

/-! ### Unit-circle placement and balanced-interval auxiliary hubs -/

section CircleGeometry

/-- Equally spaced points on the unit circle in `ℝ²`:
`circleSite d j = (cos (2π j / d), sin (2π j / d))` ([Raz2026NonCommutative], §5.1, p. 12). -/
@[expose] noncomputable def circleSite (d : ℕ) (j : Fin d) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (j.val : ℝ) / d),
    Real.sin (2 * Real.pi * (j.val : ℝ) / d)]

/-- First coordinate of `circleSite d j`. -/
@[simp, scoped grind =]
theorem circleSite_apply_zero (d : ℕ) (j : Fin d) :
    circleSite d j 0 = Real.cos (2 * Real.pi * (j.val : ℝ) / d) := rfl

/-- Second coordinate of `circleSite d j`. -/
@[simp, scoped grind =]
theorem circleSite_apply_one (d : ℕ) (j : Fin d) :
    circleSite d j 1 = Real.sin (2 * Real.pi * (j.val : ℝ) / d) := rfl

/-- Every circle site lies on the unit circle. -/
@[simp, scoped grind =]
theorem norm_circleSite (d : ℕ) (j : Fin d) : ‖circleSite d j‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circleSite_apply_zero, circleSite_apply_one, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Antipodal slots `firstSlot r` and `secondSlot r` sit at opposite points of the unit circle. -/
@[scoped grind =]
theorem circleSite_antipodal {k : ℕ} (r : Fin k) :
    circleSite (2 * k) (secondSlot r) = -circleSite (2 * k) (firstSlot r) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (Fin.pos r).ne').ne'
  have hang :
      2 * Real.pi * ((r.val + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
        2 * Real.pi * (r.val : ℝ) / ((2 * k : ℕ) : ℝ) + Real.pi := by
    push_cast
    field_simp [hk]
  ext i
  fin_cases i
  · change Real.cos (2 * Real.pi * ((r.val + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
      -Real.cos (2 * Real.pi * (r.val : ℝ) / ((2 * k : ℕ) : ℝ))
    rw [hang, Real.cos_add_pi]
  · change Real.sin (2 * Real.pi * ((r.val + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) =
      -Real.sin (2 * Real.pi * (r.val : ℝ) / ((2 * k : ℕ) : ℝ))
    rw [hang, Real.sin_add_pi]

/-- Antipodal circle sites are at distance `2` ([Raz2026NonCommutative], §5.1, p. 12). -/
@[simp, scoped grind =]
theorem dist_circleSite_antipodal {k : ℕ} (r : Fin k) :
    dist (circleSite (2 * k) (firstSlot r)) (circleSite (2 * k) (secondSlot r)) = 2 := by
  rw [circleSite_antipodal, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
    Real.norm_ofNat, norm_circleSite, mul_one]

/-- Identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
private def toComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v 0, v 1⟩

private theorem toComplex_zero : toComplex 0 = 0 := by
  apply Complex.ext <;> simp [toComplex]

private theorem toComplex_add (u v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (u + v) = toComplex u + toComplex v := by
  apply Complex.ext <;> simp [toComplex]

private theorem toComplex_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (u - v) = toComplex u - toComplex v := by
  apply Complex.ext <;> simp [toComplex]

private theorem toComplex_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2)) :
    toComplex (∑ i ∈ s, f i) = ∑ i ∈ s, toComplex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toComplex_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, toComplex_add, ih]

private theorem toComplex_injective : Function.Injective toComplex := by
  intro u v h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private theorem norm_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ‖toComplex v‖ = ‖v‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.normSq_apply]
  simp only [toComplex, Real.norm_eq_abs, sq, abs_mul_abs_self]

private theorem toComplex_circleSite (d : ℕ) (j : Fin d) :
    toComplex (circleSite d j) =
      Complex.exp (((2 * Real.pi * (j.val : ℝ) / d : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.exp_ofReal_mul_I_im]; rfl

private theorem norm_exp_two_mul_I_sub_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * Real.sin θ := by
  have hfac :
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero]
  have hsin :
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = (-θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ)]

private theorem exp_two_pi_div_pow (d n : ℕ) :
    Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp (((2 * Real.pi * (n : ℝ) / d : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem exp_two_pi_div_ne_one {d : ℕ} (hd : 2 ≤ d) :
    Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlt : Real.pi / d < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < d))
  have hnorm := norm_exp_two_mul_I_sub_one (θ := Real.pi / d) (by positivity) hlt.le
  rw [show 2 * (Real.pi / (d : ℝ)) = 2 * Real.pi / d by ring, h, sub_self, norm_zero] at hnorm
  have hsin : 0 < Real.sin (Real.pi / d) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  linarith

/-- Consecutive circle sites lie at chord distance `2 sin(π / d)`
([Raz2026NonCommutative], §5.1, p. 12). -/
theorem dist_circleSite_step {d : ℕ} (j j' : Fin d) (hstep : j'.val = j.val + 1) :
    dist (circleSite d j) (circleSite d j') = 2 * Real.sin (Real.pi / d) := by
  have hd : 0 < d := Fin.pos j'
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [dist_comm, dist_eq_norm, ← norm_toComplex, toComplex_sub, toComplex_circleSite,
    toComplex_circleSite, ← exp_two_pi_div_pow, ← exp_two_pi_div_pow, hstep, pow_succ,
    show ∀ a b : ℂ, a * b - a = a * (b - 1) from fun a b => by ring, norm_mul,
    exp_two_pi_div_pow, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hle : Real.pi / (d : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast hd)
  simpa only [show 2 * (Real.pi / (d : ℝ)) = 2 * Real.pi / d by ring] using
    norm_exp_two_mul_I_sub_one (θ := Real.pi / d) (by positivity) hle

/-- The `d` equally spaced points on the unit circle sum to `0` for `d ≥ 2`
([Raz2026NonCommutative], §5.3, p. 15). -/
theorem sum_circleSite {d : ℕ} (hd : 2 ≤ d) : ∑ j : Fin d, circleSite d j = 0 := by
  apply toComplex_injective
  rw [toComplex_sum, toComplex_zero]
  set ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
  have hsum : (∑ j : Fin d, toComplex (circleSite d j)) = ∑ j ∈ range d, ω ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ω ^ j)]
    refine sum_congr rfl fun j _ => ?_
    rw [toComplex_circleSite, exp_two_pi_div_pow]
  rw [hsum, geom_sum_eq (exp_two_pi_div_ne_one hd), exp_two_pi_div_pow]
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : 2 * Real.pi * (d : ℝ) / (d : ℝ) = 2 * Real.pi := by field_simp [hdne]
  rw [hmul]
  simp [Complex.exp_two_pi_mul_I]

/-- Sum `A = ∑_{j ∈ I} circleSite d j` of the circle sites in a balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
@[expose] noncomputable def intervalCentroidSum {d : ℕ} (I : BalancedInterval d) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ j : Fin d with I.mem j, circleSite d j

/-- Exact Euclidean norm of `intervalCentroidSum I`:
`‖A‖ = sin(π |I| / d) / sin(π / d)` ([Raz2026NonCommutative], §5.3, p. 15). -/
theorem norm_intervalCentroidSum {d : ℕ} (hd : 3 ≤ d) (I : BalancedInterval d) :
    ‖intervalCentroidSum I‖ =
      Real.sin (Real.pi * ((I.stop - I.start : ℕ) : ℝ) / d) / Real.sin (Real.pi / d) := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set h : ℕ := I.stop - I.start
  set ω : ℂ := Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I)
  have hstart_le : I.start ≤ I.stop := by have := I.lt_len; omega
  have hstop_le : I.stop ≤ d := I.stop_le
  let e : Fin h ↪ Fin d :=
    ⟨fun ℓ => ⟨I.start + ℓ.val, by omega⟩, fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab; dsimp only at this; omega)⟩
  have hfilter : (univ.filter fun j : Fin d => I.mem j) = univ.map e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j.val - I.start, by omega⟩,
        Fin.ext (by change I.start + (j.val - I.start) = j.val; omega)⟩
    · rintro ⟨ℓ, rfl⟩
      exact ⟨Nat.le_add_right _ _, by change I.start + ℓ.val < I.stop; omega⟩
  have hC : toComplex (intervalCentroidSum I) = ω ^ I.start * ∑ ℓ ∈ range h, ω ^ ℓ := by
    rw [intervalCentroidSum, hfilter, toComplex_sum, sum_map, mul_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [toComplex_circleSite, ← exp_two_pi_div_pow, ← pow_add]
    rfl
  rw [← norm_toComplex, hC, norm_mul, exp_two_pi_div_pow, Complex.norm_exp_ofReal_mul_I, one_mul,
    geom_sum_eq (exp_two_pi_div_ne_one hd2), norm_div, exp_two_pi_div_pow]
  have hh_le : (h : ℝ) ≤ d := by exact_mod_cast (by omega : h ≤ d)
  have hnum_le : Real.pi * (h : ℝ) / (d : ℝ) ≤ Real.pi := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right Real.pi_pos.le ((div_le_one hd0).mpr hh_le)
  have hden_le : Real.pi / (d : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ d))
  have hnum := norm_exp_two_mul_I_sub_one (θ := Real.pi * (h : ℝ) / d) (by positivity) hnum_le
  have hden := norm_exp_two_mul_I_sub_one (θ := Real.pi / d) (by positivity) hden_le
  rw [show 2 * (Real.pi * (h : ℝ) / (d : ℝ)) = 2 * Real.pi * (h : ℝ) / d by ring] at hnum
  rw [show 2 * (Real.pi / (d : ℝ)) = 2 * Real.pi / d by ring] at hden
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

private theorem sqrt_three_div_two_le_sin {x : ℝ}
    (hx1 : Real.pi / 3 ≤ x) (hx2 : x ≤ 2 * Real.pi / 3) :
    √3 / 2 ≤ Real.sin x := by
  by_cases hmid : x ≤ Real.pi / 2
  · rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hx1
  · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

/-- Lower bound `‖A‖ ≥ √3 · d / (2π) ≥ d / 4` for every balanced interval `I` (`d ≥ 3`)
([Raz2026NonCommutative], §5.3, p. 15). -/
theorem quarter_mul_le_norm_intervalCentroidSum {d : ℕ} (hd : 3 ≤ d) (I : BalancedInterval d) :
    (d : ℝ) / 4 ≤ ‖intervalCentroidSum I‖ := by
  rw [norm_intervalCentroidSum hd I]
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlt := I.lt_len
  have hle := I.len_le
  set h : ℕ := I.stop - I.start
  have hlo : (d : ℝ) / 3 ≤ (h : ℝ) := by
    have : d ≤ 3 * h := by omega
    cast_linarith
  have hhi : (h : ℝ) ≤ 2 * (d : ℝ) / 3 := by
    have : 3 * h ≤ 2 * d := by omega
    cast_linarith
  have hx1 : Real.pi / 3 ≤ Real.pi * (h : ℝ) / d := by
    rw [div_le_div_iff₀ (by norm_num) hd0]
    nlinarith [Real.pi_pos]
  have hx2 : Real.pi * (h : ℝ) / d ≤ 2 * Real.pi / 3 := by
    rw [div_le_div_iff₀ hd0 (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_num : √3 / 2 ≤ Real.sin (Real.pi * (h : ℝ) / d) := sqrt_three_div_two_le_sin hx1 hx2
  have hsin_den_pos : 0 < Real.sin (Real.pi / d) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < d)))
  have hsin_den_le : Real.sin (Real.pi / d) ≤ Real.pi / d := Real.sin_le (by positivity)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hratio : (1 : ℝ) / 4 ≤ √3 / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hsq : (2 * Real.pi) ^ 2 ≤ (4 * √3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.pi_pos]
    nlinarith [Real.sqrt_nonneg 3, Real.pi_pos]
  calc (d : ℝ) / 4 = (1 / 4) * d := by ring
    _ ≤ (√3 / (2 * Real.pi)) * d := mul_le_mul_of_nonneg_right hratio hd0.le
    _ = (√3 / 2) / (Real.pi / d) := by field_simp [hd0.ne', Real.pi_pos.ne']
    _ ≤ Real.sin (Real.pi * (h : ℝ) / d) / Real.sin (Real.pi / d) :=
        div_le_div₀ ((by positivity : (0 : ℝ) ≤ √3 / 2).trans hsin_num) hsin_num hsin_den_pos
          hsin_den_le

/-- Left auxiliary hub `u = A / (3 ‖A‖)` inside the unit disk for a balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
@[expose] noncomputable def auxSiteLeft {d : ℕ} (I : BalancedInterval d) :
    EuclideanSpace ℝ (Fin 2) :=
  (3 * ‖intervalCentroidSum I‖)⁻¹ • intervalCentroidSum I

/-- Right auxiliary hub `v = -u` inside the unit disk for a balanced interval `I`
([Raz2026NonCommutative], §5.3, p. 15). -/
@[expose] noncomputable def auxSiteRight {d : ℕ} (I : BalancedInterval d) :
    EuclideanSpace ℝ (Fin 2) :=
  -auxSiteLeft I

/-- The left auxiliary hub sits at distance `1 / 3` from the origin (`d ≥ 3`). -/
theorem norm_auxSiteLeft {d : ℕ} (hd : 3 ≤ d) (I : BalancedInterval d) :
    ‖auxSiteLeft I‖ = 1 / 3 := by
  have hpos : 0 < ‖intervalCentroidSum I‖ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (d : ℝ) / 4)
      (quarter_mul_le_norm_intervalCentroidSum hd I)
  rw [auxSiteLeft, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp [hpos.ne']

/-- The right auxiliary hub sits at distance `1 / 3` from the origin (`d ≥ 3`). -/
theorem norm_auxSiteRight {d : ℕ} (hd : 3 ≤ d) (I : BalancedInterval d) :
    ‖auxSiteRight I‖ = 1 / 3 := by
  rw [auxSiteRight, norm_neg, norm_auxSiteLeft hd I]

/-- The wire between the two auxiliary hubs `u` and `v = -u` has exact length `2 / 3`
([Raz2026NonCommutative], §5.3, p. 15). -/
theorem dist_auxSiteLeft_auxSiteRight {d : ℕ} (hd : 3 ≤ d) (I : BalancedInterval d) :
    dist (auxSiteLeft I) (auxSiteRight I) = 2 / 3 := by
  rw [auxSiteRight, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat,
    norm_auxSiteLeft hd I]
  norm_num

private theorem dist_le_one_sub_inner_add_half_norm_sq {y z : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ = 1) : dist y z ≤ 1 - ⟪y, z⟫ + ‖z‖ ^ 2 / 2 := by
  have hsq : dist y z ^ 2 = 1 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hy, one_pow]
  have hlin : dist y z ≤ (1 + dist y z ^ 2) / 2 := by nlinarith [sq_nonneg (dist y z - 1)]
  linarith

/-- Total wire length from the `d` circle sites to their assigned auxiliary hubs is at most
`8 d / 9` ([Raz2026NonCommutative], §5.3, p. 16). -/
theorem sum_dist_circleSite_aux_le {d : ℕ} (hd : 3 ≤ d) (I : BalancedInterval d) :
    ∑ j : Fin d, dist (circleSite d j) (if I.mem j then auxSiteLeft I else auxSiteRight I) ≤
      8 * (d : ℝ) / 9 := by
  set u := auxSiteLeft I
  have hu : ‖u‖ = 1 / 3 := norm_auxSiteLeft hd I
  have hbound : ∀ j : Fin d,
      dist (circleSite d j) (if I.mem j then u else -u) ≤
        (1 + (1 / 3 : ℝ) ^ 2 / 2) -
          (if I.mem j then ⟪circleSite d j, u⟫ else -⟪circleSite d j, u⟫) := by
    intro j
    split_ifs
    · have h := dist_le_one_sub_inner_add_half_norm_sq (z := u) (norm_circleSite d j)
      rw [hu] at h
      linarith
    · have h := dist_le_one_sub_inner_add_half_norm_sq (z := -u) (norm_circleSite d j)
      rw [norm_neg, hu, inner_neg_right] at h
      linarith
  have hcomp :
      (∑ j : Fin d with ¬ I.mem j, circleSite d j) = -intervalCentroidSum I := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin d)))
      (p := fun j => I.mem j) (f := circleSite d)
    rw [sum_circleSite (by omega)] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hinner_sum :
      ∑ j : Fin d, (if I.mem j then ⟪circleSite d j, u⟫ else -⟪circleSite d j, u⟫) =
        2 * ⟪intervalCentroidSum I, u⟫ := by
    rw [sum_ite, sum_neg_distrib, ← sum_inner, ← sum_inner, hcomp, inner_neg_left]
    change ⟪intervalCentroidSum I, u⟫ + - -⟪intervalCentroidSum I, u⟫ = _
    ring
  have hinner_val : ⟪intervalCentroidSum I, u⟫ = ‖intervalCentroidSum I‖ / 3 := by
    have hpos : 0 < ‖intervalCentroidSum I‖ :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (d : ℝ) / 4)
        (quarter_mul_le_norm_intervalCentroidSum hd I)
    simp only [u, auxSiteLeft, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']
  have hA := quarter_mul_le_norm_intervalCentroidSum hd I
  calc ∑ j : Fin d, dist (circleSite d j) (if I.mem j then u else -u)
      ≤ ∑ j : Fin d, ((1 + (1 / 3 : ℝ) ^ 2 / 2) -
          (if I.mem j then ⟪circleSite d j, u⟫ else -⟪circleSite d j, u⟫)) :=
        sum_le_sum fun j _ => hbound j
    _ = (d : ℝ) * (1 + (1 / 3 : ℝ) ^ 2 / 2) - 2 * (‖intervalCentroidSum I‖ / 3) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hinner_sum,
          hinner_val]
    _ ≤ 8 * (d : ℝ) / 9 := by linarith

end CircleGeometry

/-! ### Path-wire diagonal bound in any spectral space -/

section PathWireBound

/-- Step-wire endpoint `j` inside `Fin d` for `j : Fin (d - 1)`. -/
@[expose] def pathLeft {d : ℕ} (j : Fin (d - 1)) : Fin d :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩

/-- Step-wire endpoint `j + 1` inside `Fin d` for `j : Fin (d - 1)`. -/
@[expose] def pathRight {d : ℕ} (j : Fin (d - 1)) : Fin d :=
  ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

@[simp, scoped grind =]
theorem pathLeft_val {d : ℕ} (j : Fin (d - 1)) : (pathLeft j).val = j.val := rfl

@[simp, scoped grind =]
theorem pathRight_val {d : ℕ} (j : Fin (d - 1)) : (pathRight j).val = j.val + 1 := rfl

open scoped Classical in
private theorem wire_entry_path {K : Type*} [CommSemiring K] {d q : ℕ} (j : Fin (d - 1))
    (x : ∀ p, (wire K q (pathLeft j) (pathRight j)).Index p) :
    (wire K q (pathLeft j) (pathRight j)).entry x =
      if x (pathLeft j) ⟨0, rfl⟩ = x (pathRight j) ⟨1, rfl⟩ then (1 : K) else 0 := by
  dsimp only [wire, push, unit_entry]
  by_cases h : x (pathLeft j) ⟨0, rfl⟩ = x (pathRight j) ⟨1, rfl⟩
  · rw [ite_eq_left h]
    refine ite_eq_left fun a b => ?_
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b
    · rfl
    · exact h
    · exact h.symm
    · rfl
  · rw [ite_eq_right h]
    exact ite_eq_right fun hall => h (hall 0 1)

private theorem prod_ite_one_zero {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] :
    (∏ i : ι, if P i then (1 : K) else 0) = if ∀ i : ι, P i then 1 else 0 := by
  by_cases hall : ∀ i : ι, P i
  · rw [ite_eq_left hall]
    exact prod_eq_one fun i _ => ite_eq_left (hall i)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)

private theorem all_eq_iff_step_eq {α : Type*} {d : ℕ} (w : Fin d → α) :
    (∀ a b : Fin d, w a = w b) ↔ ∀ j : Fin (d - 1), w (pathLeft j) = w (pathRight j) := by
  constructor
  · intro hall j
    exact hall (pathLeft j) (pathRight j)
  · intro hstep
    have h0 : ∀ n (hn : n < d), w ⟨n, hn⟩ = w ⟨0, by omega⟩ := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        exact (hstep ⟨n, by omega⟩).symm.trans (ih (by omega))
    intro a b
    exact (h0 a.val a.isLt).trans (h0 b.val b.isLt).symm

/-- Over any commutative semiring `K`, the `d`-party diagonal `unit K (Fin d) q` is a restriction of
the path of `d - 1` wires connecting consecutive parties `0 — 1 — ⋯ — (d - 1)`. -/
theorem unit_le_prod_path_wire (K : Type*) [CommSemiring K] (d q : ℕ) :
    unit K (Fin d) q ≤
      PartyTensor.prod fun j : Fin (d - 1) => wire K q (pathLeft j) (pathRight j) := by
  let fromWires : ∀ p : Fin d, Fin q →
      (PartyTensor.prod fun j : Fin (d - 1) => wire K q (pathLeft j) (pathRight j)).Index p :=
    fun _ val _ _ => val
  refine le_of_entry_eq fromWires fun (w : Fin d → Fin q) => ?_
  rw [PartyTensor.unit_entry, PartyTensor.prod_entry]
  simp_rw [wire_entry_path, prod_ite_one_zero]
  by_cases h : ∀ a b : Fin d, w a = w b
  · rw [ite_eq_left h]
    exact (ite_eq_left ((all_eq_iff_step_eq w).mp h)).symm
  · rw [ite_eq_right h]
    exact (ite_eq_right (mt (all_eq_iff_step_eq w).mpr h)).symm

/-- In any spectral space, the diagonal rate `S.delta` of a `Fin d`-indexed placement is bounded
above by the sum of distances along the path `z 0 — z 1 — ⋯ — z (d - 1)`. -/
theorem delta_image_le_sum_path_dist {K X : Type*} [Field K] [PseudoMetricSpace X] [DecidableEq X]
    (S : SpectralSpace K X) {d : ℕ} (z : Fin d → X) :
    S.delta (univ.image z) ≤ ∑ j : Fin (d - 1), dist (z (pathLeft j)) (z (pathRight j)) := by
  have hne : (unit K (Fin d) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [unit_entry]
  have hle := S.toPricedSpace.price_le_of_le z (unit_le_prod_path_wire K d 2) hne
  have hwire_ne (j : Fin (d - 1)) :
      ∃ y, (wire K 2 (pathLeft j) (pathRight j)).entry y ≠ 0 :=
    ⟨fun _ _ => (0 : Fin 2), by simp [wire, push, unit_entry]⟩
  rw [S.price_unit_two z, S.toPricedSpace.price_prod z _ hwire_ne] at hle
  simp_rw [S.toPricedSpace_hasExactWirePrices.price_wire z _ _ two_pos] at hle
  rw [← sum_mul] at hle
  exact le_of_mul_le_mul_right hle (Real.log_pos one_lt_two)

/-- In any spectral space on `ℝ²`, the diagonal rate of the `d` unit-circle sites (`d ≥ 2`) is at
most `2π` (via the `(d - 1)`-chord path around the unit circle). -/
theorem delta_circleSite_le_two_pi {K : Type*} [Field K]
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {d : ℕ} (hd : 2 ≤ d) :
    S.delta (univ.image (circleSite d)) ≤ 2 * Real.pi := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  calc S.delta (univ.image (circleSite d))
      ≤ ∑ j : Fin (d - 1), dist (circleSite d (pathLeft j)) (circleSite d (pathRight j)) :=
        delta_image_le_sum_path_dist S (circleSite d)
    _ = ((d - 1 : ℕ) : ℝ) * (2 * Real.sin (Real.pi / d)) := by
        rw [sum_congr rfl fun j _ => dist_circleSite_step (pathLeft j) (pathRight j) rfl,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (2 * (Real.pi / d)) := by
        have hdm : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        have hsin : Real.sin (Real.pi / d) ≤ Real.pi / d := Real.sin_le (by positivity)
        have hsin0 : 0 ≤ Real.sin (Real.pi / d) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ d)))
        nlinarith
    _ = 2 * Real.pi := by field_simp [hd0.ne']

end PathWireBound

/-! ### Exact price of `doubled`, summand price bound, and balanced-cover lower bound -/

section TensorPricing

variable {K : Type} [Field K]

/-- **Exact Euclidean price of `doubled`** ([Raz2026NonCommutative], §5.1, eq. (7), p. 12): in any
spectral space on `ℝ²`, placing `noncommWordTensor K (doubled K (Fin n) k) (2 * k)` at
`circleSite (2 * k)` yields exact price `2k · log n`. -/
theorem price_noncommWordTensor_doubled
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    S.toPricedSpace.price (circleSite (2 * k))
      (noncommWordTensor K (doubled K (Fin n) k) (2 * k)) = (2 * k : ℝ) * Real.log n := by
  have hne (r : Fin k) : ∃ y, (wire K n (firstSlot r) (secondSlot r)).entry y ≠ 0 :=
    ⟨fun _ _ => ⟨0, hn⟩, by simp [wire, push, unit_entry]⟩
  rw [S.toPricedSpace.price_congr _ (antisymmRel_noncommWordTensor_doubled K k n),
    S.toPricedSpace.price_prod _ _ hne]
  simp_rw [S.toPricedSpace_hasExactWirePrices.price_wire _ _ _ hn, dist_circleSite_antipodal]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem doubled_entry_zero_ne_zero (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).entry (fun _ => ⟨0, hn⟩) ≠ 0 := by
  have hsplit :
      FreeMonoid.ofFn (fun _ : Fin (2 * k) => (⟨0, hn⟩ : Fin n)) =
        FreeMonoid.ofFn (fun _ : Fin k => (⟨0, hn⟩ : Fin n)) *
          FreeMonoid.ofFn (fun _ : Fin k => (⟨0, hn⟩ : Fin n)) := by
    simp only [FreeMonoid.ofFn, ← FreeMonoid.ofList_append]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i hi₁ _ => ?_
    simp only [List.length_ofFn] at hi₁
    by_cases him : i < k
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [him]), List.getElem_ofFn]
    · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
  rw [noncommWordTensor_entry, hsplit, coeff_doubled]
  simp

/-- Base-2 bit-price form of `price_noncommWordTensor_doubled`:
`H_2(T; y) = 2k · log₂ n` ([Raz2026NonCommutative], eq. (7), p. 12). -/
theorem priceBits_noncommWordTensor_doubled
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    S.toPricedSpace.priceBits (circleSite (2 * k))
      (noncommWordTensor K (doubled K (Fin n) k) (2 * k)) =
        ↑((2 * k : ℝ) * Real.logb 2 n) := by
  classical
  rw [PricedSpace.priceBits, ite_eq_left ⟨_, doubled_entry_zero_ne_zero k hn⟩,
    price_noncommWordTensor_doubled S k hn, Real.logb, mul_div_assoc]

/-- **Price of a balanced-interval summand** ([Raz2026NonCommutative], Lemma 5.2, p. 13): in any
spectral space on `ℝ²`, every nonzero `d`-party tensor (`d ≥ 3`) with leg cardinalities `q ≥ 1`
and flattening rank `≤ r` (`r ≥ 1`) across a balanced interval `I` satisfies
`H(t; circleSite d) ≤ (8 d / 9) log q + (2 / 3) log r`. -/
theorem price_le_of_balancedInterval_rank
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {d q r : ℕ} (hd : 3 ≤ d) (hq : 0 < q)
    (hr : 0 < r) (I : BalancedInterval d) (t : PartyTensor K (Fin d))
    (hcard : ∀ j, Fintype.card (t.Index j) = q)
    (α β : Fin r → (∀ j, t.Index j) → K)
    (hα : ∀ c x x', (∀ j, I.mem j → x j = x' j) → α c x = α c x')
    (hβ : ∀ c x x', (∀ j, ¬ I.mem j → x j = x' j) → β c x = β c x')
    (ht : ∀ x, t.entry x = ∑ c, α c x * β c x)
    {y : ∀ j, t.Index j} (hy : t.entry y ≠ 0) :
    S.toPricedSpace.price (circleSite d) t ≤
      (8 * (d : ℝ) / 9) * Real.log q + (2 / 3 : ℝ) * Real.log r := by
  let z : Fin d ⊕ Bool → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (circleSite d) fun b => if b then auxSiteLeft I else auxSiteRight I
  have hpush_le := push_le_prod_wire_hubs (Sum.inl : Fin d → Fin d ⊕ Bool) t I.mem α β hα hβ ht
    (Sum.inr true) (Sum.inr false)
  have hne_wire (j : Fin d) :
      ∃ x, (wire K (Fintype.card (t.Index j)) (Sum.inl j)
        (if I.mem j then Sum.inr true else Sum.inr false)).entry x ≠ 0 := by
    rw [hcard j]
    exact ⟨fun _ _ => ⟨0, hq⟩, by simp [wire, push, unit_entry]⟩
  have hne_prod : ∃ x, (PartyTensor.prod fun j : Fin d =>
      wire K (Fintype.card (t.Index j)) (Sum.inl j)
        (if I.mem j then Sum.inr true else Sum.inr false)).entry x ≠ 0 := by
    choose x hx using hne_wire
    refine ⟨fun p j => x j p, ?_⟩
    change (∏ j : Fin d, (wire K (Fintype.card (t.Index j)) (Sum.inl j)
      (if I.mem j then Sum.inr true else Sum.inr false)).entry (x j)) ≠ 0
    exact prod_ne_zero_iff.mpr fun j _ => hx j
  have hne_hub : ∃ x, (wire K r (Sum.inr true : Fin d ⊕ Bool) (Sum.inr false)).entry x ≠ 0 :=
    ⟨fun _ _ => ⟨0, hr⟩, by simp [wire, push, unit_entry]⟩
  obtain ⟨x₁, hx₁⟩ := hne_prod
  obtain ⟨x₂, hx₂⟩ := hne_hub
  have hle := S.toPricedSpace.price_le_of_le z hpush_le (push_entry_ne_zero Sum.inl hy)
  rw [S.toPricedSpace.price_push z Sum.inl t, S.toPricedSpace.price_mul z hx₁ hx₂,
    S.toPricedSpace.price_prod z _ hne_wire] at hle
  have hstep :
      (∑ j : Fin d, S.toPricedSpace.price z
        (wire K (Fintype.card (t.Index j)) (Sum.inl j)
          (if I.mem j then Sum.inr true else Sum.inr false))) =
      (∑ j : Fin d, dist (circleSite d j) (if I.mem j then auxSiteLeft I else auxSiteRight I)) *
        Real.log q := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have hpos : 0 < Fintype.card (t.Index j) := by rw [hcard j]; exact hq
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z _ _ hpos, hcard j]
    split_ifs <;> rfl
  have hhub :
      S.toPricedSpace.price z (wire K r (Sum.inr true) (Sum.inr false)) =
        (2 / 3 : ℝ) * Real.log r := by
    rw [S.toPricedSpace_hasExactWirePrices.price_wire z _ _ hr]
    simpa [z] using congrArg (· * Real.log r) (dist_auxSiteLeft_auxSiteRight hd I)
  rw [hstep, hhub] at hle
  change S.toPricedSpace.price (circleSite d) t ≤ _ at hle
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hmul := mul_le_mul_of_nonneg_right (sum_dist_circleSite_aux_le hd I) hlogq
  linarith

/-- **Logarithmic cover inequality for `doubled`** ([Raz2026NonCommutative], §5.4, pp. 16–17):
if `noncommWordTensor K (doubled K (Fin n) k) (2 * k)` (`k ≥ 2`, `n ≥ 1`) is covered by a family
`T : BalancedInterval (2 * k) → PartyTensor K (Fin (2 * k))` with leg cardinalities `n` and
per-interval flattening rank at most `r` (`r ≥ 1`), then in every `SpectralSpace` on `ℝ²`,
`2k · log n ≤ (16k / 9) · log n + (2 / 3) · log r + δ(circleSite (2k)) · log L`. -/
theorem log_lower_bound_of_balancedCover
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {k n r : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hr : 0 < r) (T : BalancedInterval (2 * k) → PartyTensor K (Fin (2 * k)))
    (hcard : ∀ I j, Fintype.card ((T I).Index j) = n)
    (hcov : (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).CoveredBy T)
    (hrank : ∀ I : BalancedInterval (2 * k),
      ∃ α β : Fin r → (∀ j, (T I).Index j) → K,
        (∀ c x x', (∀ j, I.mem j → x j = x' j) → α c x = α c x') ∧
        (∀ c x x', (∀ j, ¬ I.mem j → x j = x' j) → β c x = β c x') ∧
        ∀ x, (T I).entry x = ∑ c, α c x * β c x) :
    (2 * k : ℝ) * Real.log n ≤
      (8 * (2 * k : ℝ) / 9) * Real.log n + (2 / 3 : ℝ) * Real.log r +
        S.delta (univ.image (circleSite (2 * k))) *
          Real.log (Fintype.card (BalancedInterval (2 * k))) := by
  classical
  let e : Fin (Fintype.card (BalancedInterval (2 * k))) ≃ BalancedInterval (2 * k) :=
    (Fintype.equivFin (BalancedInterval (2 * k))).symm
  have hcov' : (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).CoveredBy (T ∘ e) :=
    hcov.reindex e
  have hbound := S.toPricedSpace.price_le_of_coveredBy (circleSite (2 * k)) hcov'
    (doubled_entry_zero_ne_zero k hn)
    (c := (8 * (2 * k : ℝ) / 9) * Real.log n + (2 / 3 : ℝ) * Real.log r) fun idx => by
      dsimp only [Function.comp_apply]
      by_cases hzero : ∀ x, (T (e idx)).entry x = 0
      · exact Or.inl hzero
      · push Not at hzero
        obtain ⟨x, hx⟩ := hzero
        obtain ⟨α, β, hα, hβ, ht⟩ := hrank (e idx)
        exact Or.inr <|
          by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
            price_le_of_balancedInterval_rank S (by omega) hn hr (e idx) (T (e idx))
              (hcard (e idx)) α β hα hβ ht hx
  rwa [price_noncommWordTensor_doubled S k hn] at hbound

private theorem rank_lower_bound_of_log_ineq {k n r : ℕ} {δ L : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hL : 1 ≤ L)
    (hineq : (2 * k : ℝ) * Real.log n ≤
      (8 * (2 * k : ℝ) / 9) * Real.log n + (2 / 3 : ℝ) * Real.log r + δ * Real.log L) :
    (n : ℝ) ^ ((k : ℝ) / 3) / L ^ (3 * δ / 2) ≤ (r : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hlog : ((k : ℝ) / 3) * Real.log n - (3 * δ / 2) * Real.log L ≤ Real.log r := by linarith
  have hexp : Real.exp (((k : ℝ) / 3) * Real.log n - (3 * δ / 2) * Real.log L) ≤ (r : ℝ) := by
    calc Real.exp (((k : ℝ) / 3) * Real.log n - (3 * δ / 2) * Real.log L)
        ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr hlog
      _ = (r : ℝ) := Real.exp_log hr0
  rwa [Real.exp_sub, mul_comm ((k : ℝ) / 3), mul_comm (3 * δ / 2),
    ← Real.rpow_def_of_pos hn0, ← Real.rpow_def_of_pos hL0] at hexp

private theorem balancedInterval_two_mul_card_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ Fintype.card (BalancedInterval (2 * k)) ∧
      Fintype.card (BalancedInterval (2 * k)) ≤ k ^ 2 := by
  refine ⟨Fintype.card_pos_iff.mpr (BalancedInterval.nonempty_of_three_le (by omega)), ?_⟩
  have h4 : 2 * k = 4 ∨ 6 ≤ 2 * k := by omega
  have h := BalancedInterval.card_balancedInterval_le h4
  have hdiv : (2 * k) ^ 2 / 4 = k ^ 2 := by
    rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by decide)]
  exact h.trans_eq hdiv

/-- **Unconditional-rate balanced-cover rank lower bound** ([Raz2026NonCommutative], §5.4):
using only the universal path-wire rate bound `δ ≤ 2π` and `#(BalancedInterval (2k)) ≤ k²`, any
balanced-interval rank-`r` cover of `noncommWordTensor K (doubled K (Fin n) k) (2 * k)` (`k ≥ 2`,
`n ≥ 1`, `r ≥ 1`) in any `SpectralSpace K (EuclideanSpace ℝ (Fin 2))` satisfies
`n ^ (k / 3) / (k ^ 2) ^ (3 * π) ≤ r`. -/
theorem rank_lower_bound_of_balancedCover
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {k n r : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hr : 0 < r) (T : BalancedInterval (2 * k) → PartyTensor K (Fin (2 * k)))
    (hcard : ∀ I j, Fintype.card ((T I).Index j) = n)
    (hcov : (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).CoveredBy T)
    (hrank : ∀ I : BalancedInterval (2 * k),
      ∃ α β : Fin r → (∀ j, (T I).Index j) → K,
        (∀ c x x', (∀ j, I.mem j → x j = x' j) → α c x = α c x') ∧
        (∀ c x x', (∀ j, ¬ I.mem j → x j = x' j) → β c x = β c x') ∧
        ∀ x, (T I).entry x = ∑ c, α c x * β c x) :
    (n : ℝ) ^ ((k : ℝ) / 3) / ((k : ℝ) ^ 2) ^ (3 * Real.pi) ≤ (r : ℝ) := by
  have hineq := log_lower_bound_of_balancedCover S hk hn hr T hcard hcov hrank
  obtain ⟨hcard_pos, hcard_le⟩ := balancedInterval_two_mul_card_bounds hk
  have hlog_le :
      S.delta (univ.image (circleSite (2 * k))) *
          Real.log (Fintype.card (BalancedInterval (2 * k))) ≤
        (2 * Real.pi) * Real.log ((k : ℝ) ^ 2) :=
    mul_le_mul (delta_circleSite_le_two_pi S (by omega))
      (Real.log_le_log (by exact_mod_cast hcard_pos) (by exact_mod_cast hcard_le))
      (Real.log_nonneg (by exact_mod_cast hcard_pos)) (by positivity)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk_one : 1 ≤ k := by omega
    cast_nlinarith
  have hres := rank_lower_bound_of_log_ineq (k := k) (L := (k : ℝ) ^ 2) (δ := 2 * Real.pi) hn hr hk1
    (by linarith)
  simpa only [show 3 * (2 * Real.pi) / 2 = 3 * Real.pi by ring] using hres

/-- **Sharp-rate balanced-cover rank lower bound** ([Raz2026NonCommutative], §5.4, p. 17):
when the circle diagonal rate satisfies `S.delta (univ.image (circleSite (2 * k))) ≤ π` (as for
normalized Gaussian mean width `d sin(π / d) < π`), the exponent on the polynomial denominator
halves to `n ^ (k / 3) / k ^ (3 * π) ≤ r`. -/
theorem rank_lower_bound_of_balancedCover_delta_le_pi
    (S : SpectralSpace K (EuclideanSpace ℝ (Fin 2))) {k n r : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hr : 0 < r) (hdelta : S.delta (univ.image (circleSite (2 * k))) ≤ Real.pi)
    (T : BalancedInterval (2 * k) → PartyTensor K (Fin (2 * k)))
    (hcard : ∀ I j, Fintype.card ((T I).Index j) = n)
    (hcov : (noncommWordTensor K (doubled K (Fin n) k) (2 * k)).CoveredBy T)
    (hrank : ∀ I : BalancedInterval (2 * k),
      ∃ α β : Fin r → (∀ j, (T I).Index j) → K,
        (∀ c x x', (∀ j, I.mem j → x j = x' j) → α c x = α c x') ∧
        (∀ c x x', (∀ j, ¬ I.mem j → x j = x' j) → β c x = β c x') ∧
        ∀ x, (T I).entry x = ∑ c, α c x * β c x) :
    (n : ℝ) ^ ((k : ℝ) / 3) / (k : ℝ) ^ (3 * Real.pi) ≤ (r : ℝ) := by
  have hineq := log_lower_bound_of_balancedCover S hk hn hr T hcard hcov hrank
  obtain ⟨hcard_pos, hcard_le⟩ := balancedInterval_two_mul_card_bounds hk
  have hlog_le :
      S.delta (univ.image (circleSite (2 * k))) *
          Real.log (Fintype.card (BalancedInterval (2 * k))) ≤
        (2 * Real.pi) * Real.log (k : ℝ) := by
    calc S.delta (univ.image (circleSite (2 * k))) *
            Real.log (Fintype.card (BalancedInterval (2 * k)))
        ≤ Real.pi * Real.log ((k : ℝ) ^ 2) :=
          mul_le_mul hdelta
            (Real.log_le_log (by exact_mod_cast hcard_pos) (by exact_mod_cast hcard_le))
            (Real.log_nonneg (by exact_mod_cast hcard_pos)) Real.pi_pos.le
      _ = (2 * Real.pi) * Real.log (k : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hres := rank_lower_bound_of_log_ineq (k := k) (L := (k : ℝ)) (δ := 2 * Real.pi) hn hr hk1
    (by linarith)
  simpa only [show 3 * (2 * Real.pi) / 2 = 3 * Real.pi by ring] using hres

end TensorPricing

end Cslib.Circuits.Arithmetic
