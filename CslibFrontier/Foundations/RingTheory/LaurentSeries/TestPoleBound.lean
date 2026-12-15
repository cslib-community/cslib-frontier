/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.PolynomialBranch
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HyperplaneFiltration
import CslibFrontier.Foundations.RingTheory.LaurentSeries.CurvePole
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchApproximation
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryPin
import Mathlib.FieldTheory.Finite.Basic

/-!
# A common pole bound for the Cartier test box

An affine Hilbert bound of slope `D` controls all test poles in the box of height `H`.
The bound also depends on the number of coordinates and the degrees of the equations.
The parameter differential is regular whenever the parameter has nonnegative order.

## Main definitions

* `hilbertFunction` counts the dimension of the evaluated polynomial filtration.

## Main results

* `exists_polynomial_fraction` represents branch functions as quotients.
* `poleBound_tests_le` controls all test differentials using a common Hilbert bound.
-/

public section

namespace Cslib.CartierRow.BranchEvaluation

open scoped LaurentSeries
open Finset MvPolynomial
variable {k κ ι : Type*} [Field k] [Field κ] [Fintype ι] (e : BranchEvaluation k κ⸨X⸩ ι)

/-- Every function of the branch is a quotient of ordinary polynomials in
its coordinates. Inverting the time variable introduces no further generators. -/
theorem exists_polynomial_fraction {z : κ⸨X⸩} (hz : z ∈ e.functionField) :
    ∃ P Q : MvPolynomial (Option ι) k,
      eval₂Hom e.constants e.values Q ≠ 0 ∧
        eval₂Hom e.constants e.values P / eval₂Hom e.constants e.values Q = z := by
  classical
  by_cases hnz : z = 0
  · exact ⟨0, 1, by simp, by simp [hnz]⟩
  let ev := eval₂Hom e.constants e.values
  let L := Subfield.closure (ev.range : Set κ⸨X⸩)
  have hmem (P : MvPolynomial (Option ι) k) : ev P ∈ L := Subfield.subset_closure ⟨P, rfl⟩
  have hC (b : k) : e.constants b ∈ L := by simpa [ev] using hmem (C b)
  have ht : (e.parameter : κ⸨X⸩) ∈ L := by simpa [ev, values] using hmem (X none)
  have hx (i : ι) : e.coordinates i ∈ L := by simpa [ev, values] using hmem (X (some i))
  have hle : e.functionField ≤ L := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨F, _, rfl⟩
    rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum, map_sum]
    apply L.sum_mem
    intro m _
    rw [evaluate_single, monomial, Units.val_zpow_eq_zpow_val]
    exact L.mul_mem (hC _) (L.mul_mem (L.zpow_mem ht _) (L.prod_mem fun i _ => L.pow_mem (hx i) _))
  have h := Subfield.mem_closure_iff.mp (hle hz)
  rw [Subring.closure_eq] at h
  obtain ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, he⟩ := h
  refine ⟨P, Q, ?_, he⟩
  change ev Q ≠ 0
  intro hQ
  change ev P / ev Q = z at he
  exact hnz (by simpa [hQ] using he.symm)

private theorem derivative_regular (t : κ⸨X⸩) (ht : 0 ≤ t.order) :
    0 ≤ (LaurentSeries.derivative κ t).order := by
  by_contra! h
  let dt := LaurentSeries.derivative κ t
  change dt.order < 0 at h
  have he : dt.coeff dt.order ≠ 0 := fun hz => (by
    have hh := HahnSeries.coeff_order_eq_zero.mp hz
    simp [hh] at h)
  apply he
  change (LaurentSeries.hasseDeriv κ 1 t).coeff dt.order = 0
  rw [LaurentSeries.hasseDeriv_coeff]
  by_cases hm : dt.order = -1
  · simp [hm]
  rw [HahnSeries.coeff_eq_zero_of_lt_order
    (by omega : dt.order + (↑(1 : ℕ) : ℤ) < t.order)]
  simp

/-- The dimension of the degree-`N` filtration piece for the chosen constant field embedding. -/
@[expose] noncomputable def hilbertFunction (N : ℕ) : ℕ :=
  letI := e.constants.toAlgebra
  Module.finrank k (evalFiltration k e.values N)

omit [Fintype ι] in
private theorem order_constant [Finite k] (b : k) : (e.constants b).order = 0 := by
  let := Fintype.ofFinite k
  have h := congrArg (fun t : κ⸨X⸩ => t.order) (congrArg e.constants (FiniteField.pow_card b))
  simp only [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h
  have hq : (1 : ℤ) < Fintype.card k := by exact_mod_cast (Fintype.one_lt_card (α := k))
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hq) hneg]
  · nlinarith [mul_pos (sub_pos.mpr hq) hpos]

/-- On a normalized branch with Hilbert slope at most `D` and `h = Fintype.card ι`,
the common test pole bound is at most the maximum of one and `D` times the sum
of `(h + 2) * H` and the equation degrees. -/
theorem poleBound_tests_le [DecidableEq ι] [Finite k] {β : Type*} [Fintype β]
    {p : ℕ} [Algebra (ZMod p) k] (B : Module.Basis β (ZMod p) k)
    (g : ι → MvPolynomial (Option ι) k) (hJ : e.jacobian (polynomialAmbient ∘ g) ≠ 0)
    (ht : 0 ≤ (e.parameter : κ⸨X⸩).order) (hs : ∃ s ∈ e.functionField, s.order = 1)
    {D C : ℕ} (hHilb : ∀ N, e.hilbertFunction N ≤ D * N + C) (H : ℕ) :
    poleBound (fun i : Index ι β H => e.evaluate (testMonomial B i) *
      (LaurentSeries.derivative κ e.parameter / e.jacobian (polynomialAmbient ∘ g))) ≤
        max 1 (D * ((Fintype.card ι + 2) * H + ∑ j, (g j).totalDegree)) := by
  classical
  let := e.constants.toAlgebra
  obtain ⟨s, hsK, hord⟩ := hs
  have hsn : s ≠ 0 := by rintro rfl; simp at hord
  obtain ⟨U, V, hv, he⟩ := e.exists_polynomial_fraction hsK
  change aeval e.values U / aeval e.values V = s at he
  change aeval e.values V ≠ 0 at hv
  have hu : aeval e.values U ≠ 0 := fun hz => hsn (by simpa [hz] using he.symm)
  have hop := HahnSeries.order_mul hsn hv
  rw [← (div_eq_iff hv).mp he, hord] at hop
  apply max_le (le_max_left ..)
  apply Finset.sup_le
  intro i _
  obtain ⟨P, Q, hP, hQ, hQnz, hval⟩ := exists_test_quotient e g hJ H i.1.val
    (mem_testBox.mp i.1.property) (B i.2)
  have hpole := LaurentSeries.pole_order_le_of_hilbert_bound (k := k) e.values hHilb
    (fun a _ => e.order_constant a) U V hu hv (by omega) P Q hP hQ hQnz
  change _ ≤ (eval₂Hom e.constants e.values P / eval₂Hom e.constants e.values Q).order at hpole
  rw [← hval] at hpole
  let f := e.evaluate (AddMonoidAlgebra.single i.1.val (B i.2)) / e.jacobian (polynomialAmbient ∘ g)
  let dt := LaurentSeries.derivative κ (e.parameter : κ⸨X⸩)
  have hl : e.evaluate (testMonomial B i) * (dt / e.jacobian (polynomialAmbient ∘ g)) = f * dt := by
    change e.evaluate (AddMonoidAlgebra.single i.1.val (B i.2)) * _ = _
    dsimp [f]; ring
  change (-(e.evaluate (testMonomial B i) *
    (dt / e.jacobian (polynomialAmbient ∘ g))).order).toNat ≤ _
  rw [hl]
  by_cases hn : f * dt = 0
  · simp [hn]
  rw [HahnSeries.order_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  change _ ≤ f.order at hpole
  have hdt := derivative_regular _ ht
  change 0 ≤ dt.order at hdt
  omega

end Cslib.CartierRow.BranchEvaluation
