/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise bounds, single-coordinate noise operators, and `L^p` contraction

This file develops basic monotonicity, pointwise, coordinatewise, and `L^p` contraction properties
of the noise operator `T_ρ` on the discrete cube [O'Donnell, Exercises 2.33–2.35][ODonnell2014]:

* For `|ρ| ≤ 1`, `T_ρ` is monotone (`BitString.noiseOp_mono`) and satisfies `|T_ρ f| ≤ T_ρ |f|`
  pointwise (`BitString.abs_noiseOp_le`); when `-1 < ρ < 1`, equality at any point holds iff `f`
  has constant sign (`BitString.abs_noiseOp_eq_iff`) [O'Donnell, Exercise 2.34][ODonnell2014].
* For `i : ι` and `ρ : ℝ`, the single-coordinate noise operator
  `T_ρ^i f = ρ f + (1 - ρ) E_i f = E_i f + ρ L_i f` (`BitString.coordNoiseOp`) equals
  `(1 + ρ) / 2 · f(x) + (1 - ρ) / 2 · f(x^{⊕i})` (`BitString.coordNoiseOp_eq_flip_average`),
  which for `ρ ∈ [-1, 1]` averages `f` over a `ρ`-correlated bit in coordinate `i`. For all real
  parameters it satisfies `T_{ρ₁}^i ∘ T_{ρ₂}^i = T_{ρ₁ ρ₂}^i` (`BitString.coordNoiseOp_comp`) and
  commutes across coordinates (`BitString.coordNoiseOp_comm`). Composing `T_{ρ_i}^i` over all
  coordinates gives the multi-parameter noise operator (`BitString.multiNoiseOp`), specializing to
  `T_ρ` at a constant vector (`BitString.multiNoiseOp_const`) and to `T_ρ^i` when all other entries
  are `1` (`BitString.multiNoiseOp_update_one`) [O'Donnell, Exercise 2.35(a)–(c)][ODonnell2014].
* For `1 ≤ p` and correlation parameters in `[-1, 1]`, each `T_ρ^i`, hence the multi-parameter
  noise operator `multiNoiseOp`, and in particular `T_ρ`, is a contraction on `L^p`
  (`BitString.lpNorm_coordNoiseOp_le`, `BitString.lpNorm_multiNoiseOp_le`,
  `BitString.lpNorm_noiseOp_le`) [O'Donnell, Exercises 2.33 and 2.35(d)][ODonnell2014].

## Main definitions

* `Cslib.BitString.coordNoiseOp`: the single-coordinate noise operator `T_ρ^i`.
* `Cslib.BitString.multiNoiseOp`: the multi-parameter noise operator `∏_i T_{ρ_i}^i`.

## Main results

* `Cslib.BitString.noiseOp_mono`, `Cslib.BitString.abs_noiseOp_le`,
  `Cslib.BitString.abs_noiseOp_eq_iff`: pointwise monotonicity, triangle inequality, and
  constant-sign equality case (for `|ρ| < 1`, everywhere nonnegative or everywhere nonpositive)
  for `T_ρ` (Exercise 2.34).
* `Cslib.BitString.coordNoiseOp_eq_coordExpect_add_coordLaplacian`,
  `Cslib.BitString.coordNoiseOp_eq_flip_average`, `Cslib.BitString.coordNoiseOp_comp`,
  `Cslib.BitString.coordNoiseOp_comm`, `Cslib.BitString.fourierCoeff_coordNoiseOp`:
  single-coordinate noise operator identities (Exercise 2.35(a)–(b)).
* `Cslib.BitString.fourierCoeff_multiNoiseOp`, `Cslib.BitString.multiNoiseOp_const`,
  `Cslib.BitString.multiNoiseOp_update_one`, `Cslib.BitString.multiNoiseOp_comp`:
  multi-parameter noise operator factorization (Exercise 2.35(c)).
* `Cslib.BitString.lpNorm_coordNoiseOp_le`, `Cslib.BitString.lpNorm_multiNoiseOp_le`,
  `Cslib.BitString.lpNorm_noiseOp_le`: `L^p` contraction for `p ≥ 1` (Exercises 2.33 and 2.35(d)).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monotonicity of `T_ρ` for `|ρ| ≤ 1`: if `f ≤ g` pointwise, then `T_ρ f ≤ T_ρ g` pointwise. -/
theorem noiseOp_mono {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : ι → Bool) : noiseOp ρ f x ≤ noiseOp ρ g x :=
  bernoulliAverage_mono (by linarith) (by linarith) fun _ => hfg _

/-- **Exercise 2.34 (inequality)**: `|T_ρ f x| ≤ T_ρ |f| x` pointwise for `|ρ| ≤ 1`
[O'Donnell, Exercise 2.34][ODonnell2014]. -/
theorem abs_noiseOp_le {ρ : ℝ} (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : |noiseOp ρ f x| ≤ noiseOp ρ (fun y => |f y|) x := by
  refine abs_le.mpr ⟨?_, noiseOp_mono hρ0 hρ1 (fun y => le_abs_self (f y)) x⟩
  have h := noiseOp_mono hρ0 hρ1 (fun y => neg_abs_le (f y)) x
  rw [show (fun y => -|f y|) = fun y => (-1 : ℝ) * |f y| from
      funext fun y => neg_eq_neg_one_mul _, noiseOp_const_mul] at h
  linarith

/-- **Exercise 2.34 (equality case)**: for `-1 < ρ < 1`, `|T_ρ f x| = T_ρ |f| x` holds at a point
`x` if and only if `f` is everywhere nonnegative or everywhere nonpositive
[O'Donnell, Exercise 2.34][ODonnell2014]. -/
theorem abs_noiseOp_eq_iff {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    |noiseOp ρ f x| = noiseOp ρ (fun y => |f y|) x ↔ (∀ y, 0 ≤ f y) ∨ (∀ y, f y ≤ 0) := by
  constructor
  · intro heq
    rcases le_or_gt 0 (noiseOp ρ f x) with hpos | hneg
    · left
      intro y
      by_contra hy
      push Not at hy
      have hlt : 0 < noiseOp ρ (fun z => |f z| - f z) x :=
        noiseOp_pos_of_nonneg hρ0 hρ1 (fun z => sub_nonneg.2 (le_abs_self (f z)))
          (by rw [abs_of_neg hy]; linarith) x
      rw [noiseOp_sub] at hlt
      rw [abs_of_nonneg hpos] at heq
      linarith
    · right
      intro y
      by_contra hy
      push Not at hy
      have hlt : 0 < noiseOp ρ (fun z => |f z| + f z) x :=
        noiseOp_pos_of_nonneg hρ0 hρ1 (fun z => by linarith [neg_abs_le (f z)])
          (by rw [abs_of_pos hy]; linarith) x
      rw [noiseOp_add] at hlt
      rw [abs_of_neg hneg] at heq
      linarith
  · rintro (hf | hf)
    · have habs : (fun y => |f y|) = f := funext fun y => abs_of_nonneg (hf y)
      rw [habs, abs_of_nonneg (noiseOp_nonneg hρ0.le hρ1.le hf x)]
    · have habs : (fun y => |f y|) = fun y => (-1 : ℝ) * f y :=
        funext fun y => by rw [abs_of_nonpos (hf y)]; ring
      have hnonpos : noiseOp ρ f x ≤ 0 :=
        (noiseOp_mono hρ0.le hρ1.le hf x).trans_eq (noiseOp_const ρ 0 x)
      rw [habs, noiseOp_const_mul, abs_of_nonpos hnonpos]
      ring

end Pointwise

section SingleCoordinate

variable {ι : Type*} [DecidableEq ι]

/-- The **single-coordinate noise operator** `T_ρ^i f = ρ f + (1 - ρ) E_i f`
[O'Donnell, Exercise 2.35][ODonnell2014]. -/
noncomputable def coordNoiseOp (i : ι) (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ρ * f x + (1 - ρ) * coordExpect i f x

/-- Defining formula for `coordNoiseOp`. -/
theorem coordNoiseOp_apply (i : ι) (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordNoiseOp i ρ f x = ρ * f x + (1 - ρ) * coordExpect i f x := by
  rfl

/-- Equivalent Laplacian form `T_ρ^i f = E_i f + ρ L_i f`
[O'Donnell, Exercise 2.35][ODonnell2014]. -/
theorem coordNoiseOp_eq_coordExpect_add_coordLaplacian (i : ι) (ρ : ℝ) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    coordNoiseOp i ρ f x = coordExpect i f x + ρ * coordLaplacian i f x := by
  simp only [coordNoiseOp, coordLaplacian]
  ring

/-- **Exercise 2.35(a)**: `T_ρ^i f(x)` averages `f(x)` with weight `(1 + ρ) / 2` and
`f(x^{⊕i})` with weight `(1 - ρ) / 2`; for `ρ ∈ [-1, 1]` this is the expectation over a
`ρ`-correlated replacement `y_i ∼ N_ρ(x_i)` of coordinate `i`
[O'Donnell, Exercise 2.35(a)][ODonnell2014]. -/
theorem coordNoiseOp_eq_flip_average (i : ι) (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordNoiseOp i ρ f x =
      (1 + ρ) / 2 * f x + (1 - ρ) / 2 * f (update x i (!x i)) := by
  rw [coordNoiseOp_eq_coordExpect_add_coordLaplacian]
  have h1 : coordExpect i f x = f x - coordLaplacian i f x := by
    linarith [coordExpect_add_coordLaplacian i f x]
  rw [h1, coordLaplacian_eq_flip]
  ring

/-- At `ρ = 1`, `T_1^i` is the identity. -/
@[simp] theorem coordNoiseOp_one (i : ι) (f : (ι → Bool) → ℝ) :
    coordNoiseOp i 1 f = f := by
  funext x
  simp [coordNoiseOp]

/-- **Exercise 2.35(b) (semigroup)**: `T_{ρ₁}^i (T_{ρ₂}^i f) = T_{ρ₁ ρ₂}^i f`
[O'Donnell, Exercise 2.35(b)][ODonnell2014]. -/
theorem coordNoiseOp_comp (i : ι) (ρ₁ ρ₂ : ℝ) (f : (ι → Bool) → ℝ) :
    coordNoiseOp i ρ₁ (coordNoiseOp i ρ₂ f) = coordNoiseOp i (ρ₁ * ρ₂) f := by
  funext x
  simp only [coordNoiseOp_eq_flip_average, update_self, update_idem, Bool.not_not, update_eq_self]
  ring

/-- **Exercise 2.35(b) (commutativity)**: single-coordinate noise operators commute,
`T_{ρ₁}^i (T_{ρ₂}^j f) = T_{ρ₂}^j (T_{ρ₁}^i f)` [O'Donnell, Exercise 2.35(b)][ODonnell2014]. -/
theorem coordNoiseOp_comm (i j : ι) (ρ₁ ρ₂ : ℝ) (f : (ι → Bool) → ℝ) :
    coordNoiseOp i ρ₁ (coordNoiseOp j ρ₂ f) = coordNoiseOp j ρ₂ (coordNoiseOp i ρ₁ f) := by
  by_cases hij : i = j
  · subst hij
    rw [coordNoiseOp_comp, coordNoiseOp_comp, mul_comm]
  · funext x
    simp only [coordNoiseOp_eq_flip_average, update_of_ne hij, update_of_ne (Ne.symm hij),
      update_comm hij]
    ring

private noncomputable def coordNoiseOpₗ (i : ι) (ρ : ℝ) :
    Module.End ℝ ((ι → Bool) → ℝ) where
  toFun := coordNoiseOp i ρ
  map_add' f g := funext fun x => by simp only [coordNoiseOp_eq_flip_average, Pi.add_apply]; ring
  map_smul' c f := funext fun x => by
    simp only [coordNoiseOp_eq_flip_average, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem coordNoiseOpₗ_comm (i j : ι) (ρ₁ ρ₂ : ℝ) :
    Commute (coordNoiseOpₗ i ρ₁) (coordNoiseOpₗ j ρ₂) := by
  ext f x
  exact congrFun (coordNoiseOp_comm i j ρ₁ ρ₂ f) x

private noncomputable def multiNoiseOpOn (s : Finset ι) (ρ : ι → ℝ) :
    Module.End ℝ ((ι → Bool) → ℝ) :=
  s.noncommProd (fun i => coordNoiseOpₗ i (ρ i)) fun i _ j _ _ =>
    coordNoiseOpₗ_comm i j (ρ i) (ρ j)

private theorem multiNoiseOpOn_empty (ρ : ι → ℝ) (f : (ι → Bool) → ℝ) :
    multiNoiseOpOn (∅ : Finset ι) ρ f = f := by
  exact congrFun (congrArg DFunLike.coe
    (Finset.noncommProd_empty (fun i => coordNoiseOpₗ i (ρ i)) _)) f

private theorem multiNoiseOpOn_insert {a : ι} {t : Finset ι} (ha : a ∉ t) (ρ : ι → ℝ)
    (f : (ι → Bool) → ℝ) :
    multiNoiseOpOn (insert a t) ρ f = coordNoiseOp a (ρ a) (multiNoiseOpOn t ρ f) := by
  exact congrFun (congrArg DFunLike.coe
    (Finset.noncommProd_insert_of_notMem t a (fun i => coordNoiseOpₗ i (ρ i)) _ ha)) f

end SingleCoordinate

section MultiParameter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier coefficients of `T_ρ^i f`: coordinate `i` is damped by `ρ` on sets containing `i`. -/
theorem fourierCoeff_coordNoiseOp (i : ι) (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (coordNoiseOp i ρ f) S = (if i ∈ S then ρ else 1) * fourierCoeff f S := by
  have h : coordNoiseOp i ρ f =
      fun x => ρ * f x + (1 - ρ) * coordExpect i f x := funext (coordNoiseOp_apply i ρ f)
  rw [h, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul,
    fourierCoeff_coordExpect]
  split_ifs <;> ring

private theorem fourierCoeff_multiNoiseOpOn (s : Finset ι) (ρ : ι → ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (multiNoiseOpOn s ρ f) S =
      (∏ i ∈ s, if i ∈ S then ρ i else 1) * fourierCoeff f S := by
  induction s using Finset.induction_on with
  | empty =>
    rw [multiNoiseOpOn_empty, prod_empty, one_mul]
  | @insert a t ha ih =>
    rw [multiNoiseOpOn_insert ha, fourierCoeff_coordNoiseOp, ih, prod_insert ha, mul_assoc]

/-- The **multi-parameter noise operator** `∏_i T_{ρ_i}^i`, composing the commuting
single-coordinate noise operators over all coordinates `i : ι`
[O'Donnell, Exercise 2.35(c)][ODonnell2014]. -/
noncomputable def multiNoiseOp (ρ : ι → ℝ) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  multiNoiseOpOn univ ρ f

/-- Fourier coefficients of `multiNoiseOp ρ f`: each set `S` is multiplied by `∏_{i ∈ S} ρ_i`. -/
theorem fourierCoeff_multiNoiseOp (ρ : ι → ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (multiNoiseOp ρ f) S = (∏ i ∈ S, ρ i) * fourierCoeff f S := by
  rw [multiNoiseOp, fourierCoeff_multiNoiseOpOn, prod_ite_mem, univ_inter]

/-- **Exercise 2.35(c) (constant vector)**: `T_{(ρ, …, ρ)} = T_ρ`
[O'Donnell, Exercise 2.35(c)][ODonnell2014]. -/
theorem multiNoiseOp_const (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    multiNoiseOp (fun _ => ρ) f = noiseOp ρ f := by
  apply fourierCoeff_injective
  funext S
  rw [fourierCoeff_multiNoiseOp, prod_const, fourierCoeff_noiseOp]

/-- **Exercise 2.35(c) (single coordinate)**: `T_{(1, …, 1, ρ, 1, …, 1)} = T_ρ^i`
[O'Donnell, Exercise 2.35(c)][ODonnell2014]. -/
theorem multiNoiseOp_update_one (i : ι) (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    multiNoiseOp (update (fun _ => 1) i ρ) f = coordNoiseOp i ρ f := by
  apply fourierCoeff_injective
  funext S
  rw [fourierCoeff_multiNoiseOp, fourierCoeff_coordNoiseOp]
  congr 1
  by_cases hi : i ∈ S
  · simp only [hi, ite_true]
    rw [prod_eq_single i (fun j _ hji => update_of_ne hji _ _) (fun h => absurd hi h), update_self]
  · simp only [hi, ite_false]
    exact prod_eq_one fun j hj => update_of_ne (fun h => hi (by rwa [← h])) _ _

/-- Semigroup law for multi-parameter noise operators: `T_{ρ₁} (T_{ρ₂} f) = T_{ρ₁ · ρ₂} f`. -/
theorem multiNoiseOp_comp (ρ₁ ρ₂ : ι → ℝ) (f : (ι → Bool) → ℝ) :
    multiNoiseOp ρ₁ (multiNoiseOp ρ₂ f) = multiNoiseOp (fun i => ρ₁ i * ρ₂ i) f := by
  apply fourierCoeff_injective
  funext S
  rw [fourierCoeff_multiNoiseOp, fourierCoeff_multiNoiseOp, fourierCoeff_multiNoiseOp,
    prod_mul_distrib, mul_assoc]

/-! ### `L^p` contraction for `p ≥ 1` -/

/-- Each single-coordinate noise operator `T_ρ^i` (`|ρ| ≤ 1`) is a contraction on `L^p` for
`p ≥ 1`. -/
theorem lpNorm_coordNoiseOp_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : ι) (f : (ι → Bool) → ℝ) :
    lpNorm p (coordNoiseOp i ρ f) ≤ lpNorm p f := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ (1 + ρ) / 2 := by linarith
  have hb : 0 ≤ (1 - ρ) / 2 := by linarith
  have hab : (1 + ρ) / 2 + (1 - ρ) / 2 = 1 := by ring
  have hpt (x : ι → Bool) :
      |coordNoiseOp i ρ f x| ^ p ≤
        (1 + ρ) / 2 * |f x| ^ p + (1 - ρ) / 2 * |f (update x i (!x i))| ^ p := by
    have htri : |coordNoiseOp i ρ f x| ≤
        (1 + ρ) / 2 * |f x| + (1 - ρ) / 2 * |f (update x i (!x i))| := by
      rw [coordNoiseOp_eq_flip_average]
      calc |(1 + ρ) / 2 * f x + (1 - ρ) / 2 * f (update x i (!x i))|
          _ ≤ |(1 + ρ) / 2 * f x| + |(1 - ρ) / 2 * f (update x i (!x i))| := abs_add_le _ _
          _ = (1 + ρ) / 2 * |f x| + (1 - ρ) / 2 * |f (update x i (!x i))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.2 (abs_nonneg (f x)))
      (Set.mem_Ici.2 (abs_nonneg (f (update x i (!x i))))) ha hb hab
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans hconv
  have hflip : 𝔼 x : ι → Bool, |f (update x i (!x i))| ^ p = 𝔼 x : ι → Bool, |f x| ^ p := by
    simp only [Fintype.expect_eq_sum_div_card]
    congr 1
    exact sum_update_not i (fun x => |f x| ^ p)
  have hexp : 𝔼 x, |coordNoiseOp i ρ f x| ^ p ≤ 𝔼 x, |f x| ^ p := by
    calc 𝔼 x, |coordNoiseOp i ρ f x| ^ p
        _ ≤ 𝔼 x, ((1 + ρ) / 2 * |f x| ^ p + (1 - ρ) / 2 * |f (update x i (!x i))| ^ p) :=
          expect_le_expect fun x _ => hpt x
        _ = (1 + ρ) / 2 * (𝔼 x, |f x| ^ p) + (1 - ρ) / 2 * (𝔼 x, |f (update x i (!x i))| ^ p) := by
          rw [expect_add_distrib, ← mul_expect, ← mul_expect]
        _ = 𝔼 x, |f x| ^ p := by rw [hflip]; ring
  exact Real.rpow_le_rpow (expect_abs_rpow_nonneg p _) hexp (inv_nonneg.2 hp0.le)

private theorem lpNorm_multiNoiseOpOn_le {p : ℝ} (hp : 1 ≤ p) (s : Finset ι) {ρ : ι → ℝ}
    (hρ : ∀ i ∈ s, -1 ≤ ρ i ∧ ρ i ≤ 1) (f : (ι → Bool) → ℝ) :
    lpNorm p (multiNoiseOpOn s ρ f) ≤ lpNorm p f := by
  induction s using Finset.induction_on with
  | empty =>
    rw [multiNoiseOpOn_empty]
  | @insert a t ha ih =>
    have ha' := hρ a (mem_insert_self a t)
    rw [multiNoiseOpOn_insert ha]
    exact (lpNorm_coordNoiseOp_le hp ha'.1 ha'.2 a _).trans
      (ih fun j hj => hρ j (mem_insert_of_mem hj))

/-- **Exercise 2.35(d)**: the multi-parameter noise operator `multiNoiseOp ρ` with `ρ_i ∈ [-1, 1]`
is a contraction on `L^p` for all `p ≥ 1` [O'Donnell, Exercise 2.35(d)][ODonnell2014]. -/
theorem lpNorm_multiNoiseOp_le {p : ℝ} (hp : 1 ≤ p) {ρ : ι → ℝ}
    (hρ : ∀ i, -1 ≤ ρ i ∧ ρ i ≤ 1) (f : (ι → Bool) → ℝ) :
    lpNorm p (multiNoiseOp ρ f) ≤ lpNorm p f :=
  lpNorm_multiNoiseOpOn_le hp univ (fun i _ => hρ i) f

/-- **Exercise 2.33**: for `ρ ∈ [-1, 1]` and `p ≥ 1`, the noise operator `T_ρ` is a contraction on
`L^p`: `‖T_ρ f‖_p ≤ ‖f‖_p` [O'Donnell, Exercise 2.33][ODonnell2014]. -/
theorem lpNorm_noiseOp_le {p ρ : ℝ} (hp : 1 ≤ p) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (ι → Bool) → ℝ) :
    lpNorm p (noiseOp ρ f) ≤ lpNorm p f := by
  rw [← multiNoiseOp_const]
  exact lpNorm_multiNoiseOp_le hp (fun _ => ⟨hρ0, hρ1⟩) f

end MultiParameter

end Cslib.BitString
