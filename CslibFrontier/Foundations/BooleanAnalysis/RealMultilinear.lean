/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real multilinear extension on `[-1, 1]^ι` in the `±1` Fourier basis

This module provides the canonical real multilinear extension
`multilinearExt f z = ∑ S, fourierCoeff f S * ∏ i ∈ S, z i` of a function `f : (ι → Bool) → ℝ`
on the solid hypercube `[-1, 1]^ι` in `±1` Fourier coordinates, together with its Bernoulli
expectation representation, affine bridge to the `0/1`-coordinate polynomial
`Cslib.BitString.multilinearExtension`, `L^∞` and `L^1`-Lipschitz bounds on `[-1, 1]^ι`, and
behavior under coordinate restrictions (`PartialAssignment.fill`).

## Main definitions

* `Cslib.BitString.multilinearExt`: the real multilinear extension of `f : (ι → Bool) → ℝ` on
  `ι → ℝ` in the `±1` Fourier basis.
* `Cslib.BitString.bitProb`: single-bit Bernoulli weight `(1 + signVal b * u) / 2` matching mean
  `u ∈ [-1, 1]` under `signVal`.

## Main results

* `Cslib.BitString.multilinearExt_signVal`: `multilinearExt f` agrees with `f` at `±1` sign points.
* `Cslib.BitString.multilinearExt_zero`: `multilinearExt f 0 = 𝔼 x, f x`.
* `Cslib.BitString.sum_prod_bitProb_mul`: independent Bernoulli rounding expectation equals
  `multilinearExt f z`.
* `Cslib.BitString.multilinearExt_eq_eval_multilinearExtension`: affine coordinate bridge
  `z ↦ (1 - z) / 2` to `Cslib.BitString.multilinearExtension`.
* `Cslib.BitString.abs_multilinearExt_le`, `Cslib.BitString.abs_multilinearExt_le_one`:
  boundedness on `[-1, 1]^ι`.
* `Cslib.BitString.abs_multilinearExt_update_sub_le`, `Cslib.BitString.abs_multilinearExt_sub_le`:
  single-coordinate and `ℓ₁` Lipschitz bounds on `[-1, 1]^ι`.
* `Cslib.BitString.multilinearExt_comp_fill`: multilinear extension of a restricted function
  `f ∘ ρ.fill`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real multilinear extension of `f : (ι → Bool) → ℝ` on `ι → ℝ` in the `±1` Fourier basis:
`multilinearExt f z = ∑ S, fourierCoeff f S * ∏ i ∈ S, z i`.

Related to the `0/1`-coordinate polynomial `Cslib.BitString.multilinearExtension` by the affine
change of variables `z i ↦ (1 - z i) / 2`; see `multilinearExt_eq_eval_multilinearExtension`. -/
@[expose] noncomputable def multilinearExt (f : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, z i

/-- At `±1` sign inputs, the multilinear extension agrees with `f`. -/
theorem multilinearExt_signVal (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    multilinearExt f (fun i => signVal (x i)) = f x := by
  simp only [multilinearExt, ← chi_eq_prod_signVal, sum_fourierCoeff_mul_chi]

/-- At `0`, the multilinear extension is the uniform expectation `𝔼 x, f x`. -/
theorem multilinearExt_zero (f : (ι → Bool) → ℝ) :
    multilinearExt f 0 = 𝔼 x, f x := by
  rw [multilinearExt, sum_eq_single ∅]
  · simp only [prod_empty, mul_one, fourierCoeff_empty]
  · intro S _ hSne
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hSne
    rw [prod_eq_zero hi (rfl : (0 : ι → ℝ) i = 0), mul_zero]
  · intro h
    exact absurd (mem_univ ∅) h

/-- Single-bit Bernoulli weight matching mean `u ∈ [-1, 1]` under `signVal`:
`bitProb u false = (1 + u) / 2` and `bitProb u true = (1 - u) / 2`. -/
@[expose] noncomputable def bitProb (u : ℝ) (b : Bool) : ℝ :=
  (1 + signVal b * u) / 2

theorem bitProb_nonneg {u : ℝ} (hu : |u| ≤ 1) (b : Bool) : 0 ≤ bitProb u b := by
  have h1 : -1 ≤ u := neg_le_of_abs_le hu
  have h2 : u ≤ 1 := le_of_abs_le hu
  cases b <;> simp only [bitProb, signVal_false, signVal_true] <;> linarith

theorem sum_bitProb (u : ℝ) : ∑ b : Bool, bitProb u b = 1 := by
  rw [Fintype.sum_bool]
  simp only [bitProb, signVal_false, signVal_true]
  ring

theorem sum_bitProb_mul_signVal (u : ℝ) : ∑ b : Bool, bitProb u b * signVal b = u := by
  rw [Fintype.sum_bool]
  simp only [bitProb, signVal_false, signVal_true]
  ring

theorem sum_prod_bitProb (z : ι → ℝ) :
    ∑ x : ι → Bool, ∏ i : ι, bitProb (z i) (x i) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => sum_bitProb (z i)

/-- **Independent Bernoulli rounding expectation**: averaging `f x` under the product distribution
`∏ i, bitProb (z i) (x i)` equals `multilinearExt f z`. -/
theorem sum_prod_bitProb_mul (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    ∑ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * f x = multilinearExt f z := by
  have hstep : ∀ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * f x =
      ∑ S : Finset ι, fourierCoeff f S *
        ∏ i : ι, (bitProb (z i) (x i) * if i ∈ S then signVal (x i) else 1) := by
    intro x
    conv_lhs => rw [← sum_fourierCoeff_mul_chi f x]
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    have hchi : chi ℝ S x = ∏ i : ι, if i ∈ S then signVal (x i) else 1 := by
      rw [chi_eq_prod_signVal, prod_ite_mem, univ_inter]
    rw [hchi, mul_left_comm, ← prod_mul_distrib]
  simp_rw [hstep]
  rw [sum_comm, multilinearExt]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  have hps : (∑ x : ι → Bool,
        ∏ i : ι, (bitProb (z i) (x i) * if i ∈ S then signVal (x i) else 1)) =
      ∏ i : ι, ∑ b : Bool, (bitProb (z i) b * if i ∈ S then signVal b else 1) :=
    (Fintype.prod_sum (fun i b => bitProb (z i) b * if i ∈ S then signVal b else 1)).symm
  rw [hps]
  congr 1
  have hzprod : (∏ i ∈ S, z i) = ∏ i : ι, if i ∈ S then z i else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [hzprod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sum_bitProb_mul_signVal]
  · simp only [hi, ↓reduceIte, mul_one, sum_bitProb]

/-- Affine coordinate bridge between the `±1` Fourier multilinear extension `multilinearExt` on
`[-1, 1]^ι` and `Cslib.BitString.multilinearExtension` in `0/1` coordinates: evaluating
`multilinearExt f` at `z` equals evaluating `multilinearExtension f` at
`i ↦ (1 - z i) / 2` (matching `false ↦ 1 ↔ 0` and `true ↦ -1 ↔ 1`). -/
theorem multilinearExt_eq_eval_multilinearExtension (f : (ι → Bool) → ℝ) (z : ι → ℝ) :
    multilinearExt f z =
      MvPolynomial.eval (fun i => (1 - z i) / 2) (multilinearExtension f) := by
  rw [← sum_prod_bitProb_mul, eval_multilinearExtension_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [eval_indicatorPoly_apply, mul_comm]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  cases x i <;>
    simp only [bitProb, signVal_false, signVal_true, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Boundedness of `multilinearExt` on `[-1, 1]^ι`: if `|f x| ≤ M` on the cube, then
`|multilinearExt f z| ≤ M` for every `z ∈ [-1, 1]^ι`. -/
theorem abs_multilinearExt_le {f : (ι → Bool) → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |multilinearExt f z| ≤ M := by
  rw [← sum_prod_bitProb_mul]
  calc |∑ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * f x|
      ≤ ∑ x : ι → Bool, |(∏ i : ι, bitProb (z i) (x i)) * f x| := abs_sum_le_sum_abs _ _
    _ = ∑ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * |f x| := by
        refine sum_congr rfl fun x _ => ?_
        have hp : 0 ≤ ∏ i : ι, bitProb (z i) (x i) :=
          prod_nonneg fun i _ => bitProb_nonneg (hz i) (x i)
        rw [abs_mul, abs_of_nonneg hp]
    _ ≤ ∑ x : ι → Bool, (∏ i : ι, bitProb (z i) (x i)) * M :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x)
          (prod_nonneg fun i _ => bitProb_nonneg (hz i) (x i))
    _ = M := by
        rw [← sum_mul, sum_prod_bitProb, one_mul]

/-- If `|f x| ≤ 1` for all `x` and `|z i| ≤ 1` for all `i`, then `|multilinearExt f z| ≤ 1`. -/
theorem abs_multilinearExt_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) : |multilinearExt f z| ≤ 1 :=
  abs_multilinearExt_le hf hz

/-- Changing a single coordinate `i₀` of `y ∈ [-1, 1]^ι` changes `multilinearExt f y` by at most
`M * |t - y i₀|` whenever `|f| ≤ M`. -/
theorem abs_multilinearExt_update_sub_le {f : (ι → Bool) → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) (i₀ : ι) (t : ℝ) :
    |multilinearExt f (Function.update y i₀ t) - multilinearExt f y| ≤ M * |t - y i₀| := by
  let A : ℝ := ∑ S : Finset ι with i₀ ∉ S, fourierCoeff f S * ∏ i ∈ S, y i
  let B : ℝ := ∑ S : Finset ι with i₀ ∈ S, fourierCoeff f S * ∏ i ∈ S.erase i₀, y i
  have hval (s : ℝ) : multilinearExt f (Function.update y i₀ s) = A + s * B := by
    unfold multilinearExt
    rw [← sum_filter_add_sum_filter_not univ (fun S : Finset ι => i₀ ∉ S)]
    congr 1
    · refine sum_congr rfl fun S hS => ?_
      have hi₀ : i₀ ∉ S := (mem_filter.1 hS).2
      congr 1
      exact prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀) s y
    · simp only [not_not, B, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hi₀ : i₀ ∈ S := (mem_filter.1 hS).2
      rw [← mul_prod_erase S _ hi₀, Function.update_self]
      have hrest : ∏ i ∈ S.erase i₀, Function.update y i₀ s i = ∏ i ∈ S.erase i₀, y i :=
        prod_congr rfl fun i hi => Function.update_of_ne (mem_erase.1 hi).1 s y
      rw [hrest]
      ring
  have hy_eq : multilinearExt f y = A + y i₀ * B := by
    simpa only [Function.update_eq_self] using hval (y i₀)
  have hB_eq : B = (multilinearExt f (Function.update y i₀ 1) -
      multilinearExt f (Function.update y i₀ (-1))) / 2 := by
    rw [hval 1, hval (-1)]
    ring
  have hupd_le (s : ℝ) (hs : |s| ≤ 1) : ∀ i, |Function.update y i₀ s i| ≤ 1 := fun i => by
    by_cases hi : i = i₀
    · subst hi
      simpa only [Function.update_self] using hs
    · simpa only [Function.update_of_ne hi] using hy i
  have hB_le : |B| ≤ M := by
    rw [hB_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have h1 := abs_multilinearExt_le hf (hupd_le 1 (by norm_num))
    have h2 := abs_multilinearExt_le hf (hupd_le (-1) (by norm_num))
    have htri := abs_sub (multilinearExt f (Function.update y i₀ 1))
      (multilinearExt f (Function.update y i₀ (-1)))
    linarith
  rw [hval t, hy_eq, show (A + t * B) - (A + y i₀ * B) = (t - y i₀) * B by ring, abs_mul,
    mul_comm]
  exact mul_le_mul_of_nonneg_right hB_le (abs_nonneg _)

/-- Coordinatewise `ℓ₁` Lipschitz bound for `multilinearExt f` on `[-1, 1]^ι`:
if `|f| ≤ M` and `y, z ∈ [-1, 1]^ι`, then
`|multilinearExt f z - multilinearExt f y| ≤ M * ∑ i, |z i - y i|`. -/
theorem abs_multilinearExt_sub_le {f : (ι → Bool) → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) {y z : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) (hz : ∀ i, |z i| ≤ 1) :
    |multilinearExt f z - multilinearExt f y| ≤ M * ∑ i : ι, |z i - y i| := by
  have hstep : ∀ s : Finset ι,
      |multilinearExt f (fun i => if i ∈ s then z i else y i) - multilinearExt f y| ≤
        M * ∑ i ∈ s, |z i - y i| := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [notMem_empty, ↓reduceIte, sub_self, abs_zero, sum_empty, mul_zero, le_rfl]
    | @insert i₀ s hi₀ ih =>
      let prev : ι → ℝ := fun i => if i ∈ s then z i else y i
      have hupd : (fun i => if i ∈ insert i₀ s then z i else y i) =
          Function.update prev i₀ (z i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [mem_insert_self, ↓reduceIte, Function.update_self]
        · simp only [mem_insert, hi, false_or, Function.update_of_ne hi, prev]
      have hprev_bd : ∀ i, |prev i| ≤ 1 := fun i => by
        dsimp only [prev]
        split_ifs
        · exact hz i
        · exact hy i
      have hprev_i0 : prev i₀ = y i₀ := by simp only [prev, hi₀, ↓reduceIte]
      have hone := abs_multilinearExt_update_sub_le hf hprev_bd i₀ (z i₀)
      rw [← hupd, hprev_i0] at hone
      have htri := abs_sub_le (multilinearExt f (fun i => if i ∈ insert i₀ s then z i else y i))
        (multilinearExt f prev) (multilinearExt f y)
      rw [sum_insert hi₀, mul_add]
      linarith
  simpa only [mem_univ, ↓reduceIte] using hstep univ

/-- Restricting `f` by a partial assignment `ρ` (`f ∘ ρ.fill`) and evaluating `multilinearExt`
at `v` equals evaluating `multilinearExt f` at the coordinatewise point
`i ↦ (ρ i).elim (v i) signVal`. -/
theorem multilinearExt_comp_fill (f : (ι → Bool) → ℝ)
    (ρ : PartialAssignment ι) (v : ι → ℝ) :
    multilinearExt (f ∘ ρ.fill) v =
      multilinearExt f (fun i => (ρ i).elim (v i) signVal) := by
  let J : Finset ι := ρ.free
  let z : ι → Bool := fun i => (ρ i).getD false
  have hfun : f ∘ ρ.fill = fun x => f (J.piecewise x z) := by
    funext x
    apply congrArg f
    funext i
    simp only [PartialAssignment.fill, Finset.piecewise, J, z, PartialAssignment.mem_free]
    cases ρ i <;> simp
  unfold multilinearExt
  rw [hfun]
  simp_rw [fourierCoeff_piecewise, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := (univ : Finset (Finset ι))) (g := fun U => U ∩ J)
    (f := fun U => fourierCoeff f U * ∏ i ∈ U, (ρ i).elim (v i) signVal)]
  refine sum_congr rfl fun S _ => sum_congr rfl fun U hU => ?_
  have hUJ : U ∩ J = S := (mem_filter.1 hU).2
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_inter_mul_prod_sdiff U J (fun i => (ρ i).elim (v i) signVal), hUJ, mul_comm]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hiJ : i ∈ J := by
      have : i ∈ U ∩ J := hUJ ▸ hi
      exact (mem_inter.1 this).2
    simp only [J, PartialAssignment.mem_free] at hiJ
    simp [hiJ]
  · rw [chi_eq_prod_signVal]
    refine prod_congr rfl fun i hi => ?_
    have hnotJ : i ∉ J := (mem_sdiff.1 hi).2
    simp only [J, PartialAssignment.mem_free] at hnotJ
    cases hρ : ρ i with
    | none => exact absurd hρ hnotJ
    | some b => simp [z, hρ]

end Cslib.BitString
