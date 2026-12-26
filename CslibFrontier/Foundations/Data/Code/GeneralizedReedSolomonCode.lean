/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon

/-!
# Generalized Reed–Solomon codes in evaluation form

A generalized Reed–Solomon (GRS) code has code locators `α₁, …, αₙ` and column multipliers
`v₁, …, vₙ`. In evaluation form it is the set of words `i ↦ v i · p (α i)` with `deg p < k`, the
image of the Reed–Solomon code `Cslib.Code.reedSolomon α k` under coordinatewise scaling by `v`
[Roth2006], §5.1. With nonzero multipliers the scaling preserves dimension and minimum distance.
Roth's parity-check form and Propositions 5.1–5.2 are in
`CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS`.

## Main definitions

* `Cslib.Code.generalizedReedSolomon`: the GRS code in evaluation form.

## Main results

* `Cslib.Code.mem_generalizedReedSolomon`: membership is `v` times a Reed–Solomon codeword.
* `Cslib.Code.finrank_generalizedReedSolomon`, `Cslib.Code.minDist_generalizedReedSolomon`:
  nonzero multipliers preserve dimension and minimum distance.
* `Cslib.Code.generalizedReedSolomon_systematic_row_eq_prod`:
  the product formula for a systematic generator row.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.1][Roth2006]
-/

public section

namespace Cslib.Code

variable {F ι : Type*} [Field F]

/-- The *generalized Reed–Solomon code* with code locators `α`, column multipliers `v` and
degree bound `k`: the words `i ↦ v i · p (α i)` for the polynomials `p` of degree less than `k`.
This is the evaluation form. Roth's canonical parity-check form (5.1) is identified with it by
`Cslib.Code.parityCheckCode_grsParityCheck`. Roth requires distinct locators and nonzero
multipliers; the definition does not, and the theorems that need them assume them. -/
@[expose] noncomputable def generalizedReedSolomon (α v : ι → F) (k : ℕ) :
    Submodule F (ι → F) :=
  (reedSolomon α k).map (LinearMap.pi fun i => v i • LinearMap.proj i)

variable {α v : ι → F} {k : ℕ} {c : ι → F}

/-- A word is in `generalizedReedSolomon α v k` exactly when it is `v` times a Reed–Solomon
codeword. -/
theorem mem_generalizedReedSolomon :
    c ∈ generalizedReedSolomon α v k ↔ ∃ x ∈ reedSolomon α k, (fun i => v i * x i) = c := by
  simp only [generalizedReedSolomon, Submodule.mem_map]
  exact exists_congr fun x => and_congr_right fun _ => by
    rw [funext_iff, funext_iff]; simp [smul_eq_mul]

/-- With nonzero column multipliers, `c ∈ generalizedReedSolomon α v k` exactly when `c / v` is a
Reed–Solomon codeword. -/
theorem mem_generalizedReedSolomon_iff_div_mem_reedSolomon (hv : ∀ i, v i ≠ 0) :
    c ∈ generalizedReedSolomon α v k ↔ (fun i => c i / v i) ∈ reedSolomon α k := by
  rw [mem_generalizedReedSolomon]
  constructor
  · rintro ⟨x, hx, rfl⟩
    convert hx using 1
    funext i
    field_simp [hv i]
  · intro h
    exact ⟨_, h, funext fun i => mul_div_cancel₀ _ (hv i)⟩

section Systematic

open Finset Polynomial

variable {e : Fin k ↪ ι} {i : Fin k} {w : ι → F}
variable (hα : Function.Injective (α ∘ e)) (hv : ∀ t, v (e t) ≠ 0)

include hα hv in
private theorem polynomial_systematic_row_eq_scaled_basis {p : F[X]} (hp : p.degree < k)
    (hRow : ∀ t, v (e t) * p.eval (α (e t)) = if t = i then 1 else 0) :
    p = C (v (e i))⁻¹ * Lagrange.basis univ (α ∘ e) i := by
  let q := C (v (e i))⁻¹ * Lagrange.basis univ (α ∘ e) i
  have hq : q.degree < (univ : Finset (Fin k)).card := by
    dsimp only [q]
    rw [degree_C_mul (inv_ne_zero (hv i)), Lagrange.degree_basis hα.injOn (mem_univ i),
      card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_lt (Fin.pos i) Nat.one_pos
  have hp' : p.degree < (univ : Finset (Fin k)).card := by simpa using hp
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hα.injOn hp' hq ?_
  intro t ht
  have h : p.eval (α (e t)) = (if t = i then 1 else 0) / v (e t) := by
    apply (eq_div_iff (hv t)).2
    simpa only [mul_comm] using hRow t
  change p.eval (α (e t)) = _
  rw [h]
  rw [eval_mul, eval_C]
  rcases eq_or_ne t i with rfl | hti
  · rw [ite_eq_left (by rfl), Lagrange.eval_basis_self hα.injOn ht, mul_one, one_div]
  · rw [ite_eq_right hti, Lagrange.eval_basis_of_ne hti.symm ht, mul_zero, zero_div]

section FiniteRow

variable (hw : w ∈ generalizedReedSolomon α v k)
variable (hRow : ∀ t, w (e t) = if t = i then 1 else 0)

include hα hv hw hRow

private theorem generalizedReedSolomon_systematic_row_eq_basis (j : ι) :
    w j = (v j / v (e i)) * (Lagrange.basis univ (α ∘ e) i).eval (α j) := by
  obtain ⟨u, hu, rfl⟩ := mem_generalizedReedSolomon.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hu
  change v j * p.eval (α j) = _
  rw [polynomial_systematic_row_eq_scaled_basis hα hv hp hRow]
  rw [eval_mul, eval_C, div_eq_mul_inv, mul_assoc]

/-- The systematic row with information symbols `δᵢₜ` has the product of linear factors
from [Roth2006], Problem 5.8(1). An embedding designates the information coordinates. -/
theorem generalizedReedSolomon_systematic_row_eq_prod (j : ι) :
    w j = (v j / v (e i)) *
      ∏ t ∈ univ.erase i, (α j - α (e t)) / (α (e i) - α (e t)) := by
  rw [generalizedReedSolomon_systematic_row_eq_basis hα hv hw hRow,
    Lagrange.basis, eval_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
    Function.comp_apply, div_eq_mul_inv]
  congr 1
  exact prod_congr rfl fun _ _ => mul_comm _ _

/-- Away from the information node, the systematic entry is a scaled Cauchy entry,
with the numerator and denominator factors from [Roth2006], Problem 5.8(2). -/
theorem generalizedReedSolomon_systematic_row_eq_cauchy {j : ι}
    (hj : α j ≠ α (e i)) :
    w j = (v j * ∏ t : Fin k, (α j - α (e t))) /
      ((v (e i) * ∏ t ∈ univ.erase i, (α (e i) - α (e t))) * (α j - α (e i))) := by
  rw [generalizedReedSolomon_systematic_row_eq_basis hα hv hw hRow,
    Lagrange.eval_basis_not_at_node (mem_univ i) hj, Lagrange.eval_nodal, Lagrange.nodalWeight]
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev, prod_inv_distrib]
  ac_rfl

end FiniteRow

include hα hv in
/-- The extra generator entry at infinity is the multiplier times the coefficient of
`X^(k - 1)`. For a systematic row this gives the reciprocal pivot factor of
[Roth2006], Problem 5.8(3). -/
theorem generalizedReedSolomon_systematic_row_infinity {p : F[X]} (hp : p.degree < k)
    (hRow : ∀ t, v (e t) * p.eval (α (e t)) = if t = i then 1 else 0) (η : F) :
    η * p.coeff (k - 1) =
      η / (v (e i) * ∏ t ∈ univ.erase i, (α (e i) - α (e t))) := by
  have hDegree := Lagrange.natDegree_basis hα.injOn (mem_univ i)
  rw [card_univ, Fintype.card_fin] at hDegree
  rw [polynomial_systematic_row_eq_scaled_basis hα hv hp hRow, coeff_C_mul, ← hDegree,
    ← leadingCoeff, Lagrange.leadingCoeff_basis hα.injOn (mem_univ i)]
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

end Systematic

-- The first systematic row at nodes 0 and 1 extends with the value −1 at node 2.
open Polynomial in
private example :
    ∃ w ∈ generalizedReedSolomon (fun i : Fin 3 => (i.val : ℚ)) 1 2,
      w 0 = 1 ∧ w 1 = 0 ∧ w 2 = -1 ∧ (1 - X : ℚ[X]).coeff 1 = -1 := by
  let α : Fin 3 → ℚ := fun i => i.val
  let e : Fin 2 ↪ Fin 3 := Fin.castSuccEmb
  let w : Fin 3 → ℚ := fun j => (1 - X : ℚ[X]).eval (α j)
  have hp : (1 - X : ℚ[X]).degree < 2 := by
    have hDegree := degree_sub_le (1 : ℚ[X]) X
    rw [degree_one, degree_X] at hDegree
    exact hDegree.trans_lt (by decide)
  have hw : w ∈ generalizedReedSolomon α 1 2 := by
    refine mem_generalizedReedSolomon.mpr ⟨w, ?_, funext fun j => ?_⟩
    · exact mem_reedSolomon.mpr ⟨1 - X, hp, rfl⟩
    · simp only [Pi.one_apply, one_mul]
  have hα : Function.Injective (α ∘ e) := by decide
  have hRow (t : Fin 2) : w (e t) = if t = 0 then 1 else 0 := by
    simp only [w, eval_sub, eval_one, eval_X]
    fin_cases t
    · change (1 : ℚ) - 0 = 1
      norm_num
    · change (1 : ℚ) - 1 = 0
      norm_num
  have hErase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨w, hw, ?_, ?_, ?_, ?_⟩
  · exact hRow 0
  · exact hRow 1
  · rw [generalizedReedSolomon_systematic_row_eq_prod hα (fun _ => one_ne_zero) hw hRow (2 : Fin 3)]
    rw [hErase, Finset.prod_singleton]
    change (1 : ℚ) / 1 * ((2 - 1) / (0 - 1)) = -1
    norm_num
  · have hInfinity := generalizedReedSolomon_systematic_row_infinity
      (v := 1) hα (fun _ => one_ne_zero) hp (fun t => by
        simpa only [Pi.one_apply, one_mul] using hRow t) (1 : ℚ)
    rw [hErase, Finset.prod_singleton, one_mul] at hInfinity
    change (1 - X : ℚ[X]).coeff 1 = 1 / (1 * (0 - 1)) at hInfinity
    rw [show (1 : ℚ) / (1 * (0 - 1)) = -1 by norm_num] at hInfinity
    exact hInfinity

/-- Scaling by nonzero column multipliers preserves the dimension. -/
theorem finrank_generalizedReedSolomon (hv : ∀ i, v i ≠ 0) :
    Module.finrank F (generalizedReedSolomon α v k) = Module.finrank F (reedSolomon α k) := by
  have hinj : Function.Injective (LinearMap.pi fun i => v i • LinearMap.proj i :
      (ι → F) →ₗ[F] ι → F) := fun x y h => funext fun i => by
    have := congrFun h i
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (hv i) this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

/-- Scaling by nonzero column multipliers preserves the minimum distance. -/
theorem minDist_generalizedReedSolomon [Fintype ι] [DecidableEq F] (hv : ∀ i, v i ≠ 0) :
    minDist (generalizedReedSolomon α v k : Set (ι → F)) =
      minDist (reedSolomon α k : Set (ι → F)) := by
  have hset : (generalizedReedSolomon α v k : Set (ι → F)) =
      Pi.map (fun i a => v i * a) '' (reedSolomon α k : Set (ι → F)) := by
    ext c
    simp only [SetLike.mem_coe, mem_generalizedReedSolomon, Set.mem_image]
    rfl
  rw [hset]
  exact minDist_image_piMap (fun i => mul_right_injective₀ (hv i)) _

end Cslib.Code
