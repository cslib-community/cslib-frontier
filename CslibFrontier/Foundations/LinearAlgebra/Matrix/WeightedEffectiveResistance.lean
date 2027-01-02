/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, effective resistance of a weight matrix)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LaplacianEnergy
public import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Effective resistance of a weight matrix

A symmetric nonnegative matrix gives the conductances between vertices. Its Laplacian maps
potentials to net currents. If every pair of vertices can be joined by positive-weight edges,
every zero-sum injection has a potential. Any two potentials for the same injection have equal
voltage drops between vertices joined by positive-weight edges, even if the support is not
connected. Diagonal weights are allowed; loops carry no current.

## Main definitions

* `Cslib.ForMathlib.Matrix.weightedEffectiveResistance`: the voltage drop for unit current.

## Main results

* `Cslib.ForMathlib.Matrix.weightedEffectiveResistance_eq_voltage`: any unit-current solution
  computes the effective resistance.
* `Cslib.ForMathlib.Matrix.weightedEffectiveResistance_le_inv_of_pos`: a positive edge weight
  bounds the effective resistance between its endpoints by the reciprocal of that weight.
-/

public section

open Finset Matrix

namespace Cslib.ForMathlib.Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

private theorem eq_of_laplacian_mulVec_eq_zero (hA : A.IsSymm)
    (h_nonneg : ∀ x y, 0 ≤ A x y) {φ : V → ℝ} (hφ : A.laplacian *ᵥ φ = 0)
    {u v : V} (huv : Relation.ReflTransGen (fun x y ↦ 0 < A x y) u v) : φ u = φ v := by
  simpa only [Relation.reflTransGen_eq_self] using
    huv.lift φ (p := Eq) ((laplacian_mulVec_eq_zero_iff_forall_pos hA h_nonneg φ).mp hφ)

/-- Two potentials giving the same injection have the same voltage drop between vertices
connected by a chain of positive weights. No global connectedness is needed. -/
private theorem sub_eq_sub_of_laplacian_mulVec_eq (hA : A.IsSymm) (h_nonneg : ∀ x y, 0 ≤ A x y)
    {u v : V} (huv : Relation.ReflTransGen (fun x y ↦ 0 < A x y) u v) {ψ φ : V → ℝ}
    (h : A.laplacian *ᵥ ψ = A.laplacian *ᵥ φ) : ψ u - ψ v = φ u - φ v := by
  have hzero : A.laplacian *ᵥ (ψ - φ) = 0 := by rw [mulVec_sub, h, sub_self]
  have hconst := eq_of_laplacian_mulVec_eq_zero hA h_nonneg hzero huv
  change ψ u - φ u = ψ v - φ v at hconst
  linarith only [hconst]

/-- Every zero-sum injection admits a potential for a symmetric nonnegative weight matrix
with connected positive support. -/
private theorem exists_laplacian_mulVec_eq_of_sum_eq_zero (hA : A.IsSymm)
    (h_nonneg : ∀ x y, 0 ≤ A x y)
    (h_conn : ∀ x y, Relation.ReflTransGen (fun u v ↦ 0 < A u v) x y)
    {b : V → ℝ} (hb : ∑ x, b x = 0) : ∃ φ : V → ℝ, A.laplacian *ᵥ φ = b := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨ground⟩⟩
  · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
  -- Adding the ground potential at every coordinate removes the constant kernel.
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    A.laplacian.mulVecLin + LinearMap.const.comp (LinearMap.proj ground)
  have hT (φ : V → ℝ) (x : V) : T φ x = (A.laplacian *ᵥ φ) x + φ ground := rfl
  have hTsum (φ : V → ℝ) : ∑ x, T φ x = (Fintype.card V : ℝ) * φ ground := by
    simp only [hT, sum_add_distrib, sum_laplacian_mulVec_eq_zero hA, sum_const, card_univ,
      nsmul_eq_mul, zero_add]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    let : Nonempty V := ⟨ground⟩
    exact_mod_cast Fintype.card_ne_zero
  have hground (φ : V → ℝ) (hφ : ∑ x, T φ x = 0) : φ ground = 0 :=
    (mul_eq_zero.mp ((hTsum φ).symm.trans hφ)).resolve_left hcard
  have hremove (φ : V → ℝ) {g : V → ℝ} (hφ : T φ = g) (hg : φ ground = 0) :
      A.laplacian *ᵥ φ = g := by
    exact funext fun x ↦ by simpa only [hT, hg, add_zero] using congrFun hφ x
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    have hg := hground φ (by simp only [hφ, Pi.zero_apply, sum_const_zero])
    have hL := hremove φ hφ hg
    exact funext fun x ↦
      (eq_of_laplacian_mulVec_eq_zero hA h_nonneg hL (h_conn x ground)).trans hg
  obtain ⟨φ, hφ⟩ := LinearMap.injective_iff_surjective.mp hinj b
  exact ⟨φ, hremove φ hφ (hground φ (by rwa [hφ]))⟩

variable (hA : A.IsSymm) (h_nonneg : ∀ x y, 0 ≤ A x y)
  (h_conn : ∀ x y, Relation.ReflTransGen (fun u v ↦ 0 < A u v) x y)

include hA h_nonneg h_conn in
private theorem exists_unitCurrent_voltage (u v : V) :
    ∃ φ : V → ℝ, A.laplacian *ᵥ φ = Pi.single u 1 - Pi.single v 1 :=
  exists_laplacian_mulVec_eq_of_sum_eq_zero hA h_nonneg h_conn
    (by simp only [Pi.sub_apply, sum_sub_distrib, Fintype.sum_pi_single', sub_self])

/-- The effective resistance from `u` to `v` is the voltage drop for net current `+1` at `u`
and `-1` at `v`, for a symmetric nonnegative weight matrix with connected positive support. -/
noncomputable def weightedEffectiveResistance (u v : V) : ℝ :=
  let φ := (exists_unitCurrent_voltage hA h_nonneg h_conn u v).choose
  φ u - φ v

/-- Any solution of the unit-current equation gives the effective resistance. -/
theorem weightedEffectiveResistance_eq_voltage {u v : V} {φ : V → ℝ}
    (hφ : A.laplacian *ᵥ φ = Pi.single u 1 - Pi.single v 1) :
    weightedEffectiveResistance hA h_nonneg h_conn u v = φ u - φ v :=
  sub_eq_sub_of_laplacian_mulVec_eq hA h_nonneg (h_conn u v)
    ((exists_unitCurrent_voltage hA h_nonneg h_conn u v).choose_spec.trans hφ.symm)

/-- The effective resistance between a vertex and itself is zero. -/
@[simp] theorem weightedEffectiveResistance_self (u : V) :
    weightedEffectiveResistance hA h_nonneg h_conn u u = 0 := by
  simp only [weightedEffectiveResistance, sub_self]

private theorem weightedEffectiveResistance_eq_energy {u v : V} {φ : V → ℝ}
    (hφ : A.laplacian *ᵥ φ = Pi.single u 1 - Pi.single v 1) :
    weightedEffectiveResistance hA h_nonneg h_conn u v =
      (∑ x, ∑ y, A x y * (φ x - φ y) ^ 2) / 2 := by
  rw [weightedEffectiveResistance_eq_voltage hA h_nonneg h_conn hφ]
  have henergy := dotProduct_mulVec_laplacian hA φ
  simpa only [hφ, dotProduct_sub, dotProduct_single_one] using henergy

/-- Effective resistance is nonnegative: it is the dissipated power at unit current. -/
theorem weightedEffectiveResistance_nonneg (u v : V) :
    0 ≤ weightedEffectiveResistance hA h_nonneg h_conn u v := by
  obtain ⟨φ, hφ⟩ := exists_unitCurrent_voltage hA h_nonneg h_conn u v
  rw [weightedEffectiveResistance_eq_energy hA h_nonneg h_conn hφ]
  exact div_nonneg
    (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (h_nonneg x y) (sq_nonneg _))
    (by norm_num)

/-- The effective resistance between the endpoints of a positive-weight edge is at most
the reciprocal of its weight. This also holds for a positive loop. -/
theorem weightedEffectiveResistance_le_inv_of_pos {u v : V} (hp : 0 < A u v) :
    weightedEffectiveResistance hA h_nonneg h_conn u v ≤ (A u v)⁻¹ := by
  by_cases huv : u = v
  · subst v
    rw [weightedEffectiveResistance_self]
    exact inv_nonneg.mpr hp.le
  obtain ⟨φ, hφ⟩ := exists_unitCurrent_voltage hA h_nonneg h_conn u v
  let R := weightedEffectiveResistance hA h_nonneg h_conn u v
  let e (x y : V) := A x y * (φ x - φ y) ^ 2
  change R ≤ (A u v)⁻¹
  have hnn (x y : V) : 0 ≤ e x y := mul_nonneg (h_nonneg x y) (sq_nonneg _)
  have hkeep : e u v + e v u ≤ ∑ x, ∑ y, e x y := calc
    _ ≤ (∑ y, e u y) + ∑ y, e v y :=
      add_le_add (single_le_sum (fun y _ ↦ hnn u y) (mem_univ v))
        (single_le_sum (fun y _ ↦ hnn v y) (mem_univ u))
    _ = ∑ x ∈ ({u, v} : Finset V), ∑ y, e x y := by rw [sum_pair huv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦
      sum_nonneg fun y _ ↦ hnn x y
  have hswap : e v u = e u v := by
    dsimp only [e]
    rw [hA.apply v u, ← neg_sub (φ u) (φ v), neg_sq]
  have henergy : R = (∑ x, ∑ y, e x y) / 2 :=
    weightedEffectiveResistance_eq_energy hA h_nonneg h_conn hφ
  have hdrop : R = φ u - φ v := weightedEffectiveResistance_eq_voltage hA h_nonneg h_conn hφ
  have hterm : e u v = A u v * R ^ 2 := by
    dsimp only [e]
    rw [hdrop]
  have hsq : A u v * R ^ 2 ≤ R := by
    rw [hswap, hterm] at hkeep
    linarith only [hkeep, henergy]
  have hR_nn : 0 ≤ R := weightedEffectiveResistance_nonneg hA h_nonneg h_conn u v
  rcases eq_or_lt_of_le hR_nn with hR | hR
  · rw [← hR]
    exact inv_nonneg.mpr hp.le
  · have hmul : A u v * R ≤ 1 :=
      (mul_le_mul_iff_left₀ hR).mp
        (by simpa only [mul_assoc, ← pow_two, one_mul] using hsq)
    rw [← one_div]
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hmul)

private example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![7, 2; 2, 11]
    ∃ (hA : A.IsSymm) (h_nonneg : ∀ x y, 0 ≤ A x y)
      (h_conn : ∀ x y, Relation.ReflTransGen (fun u v ↦ 0 < A u v) x y),
      weightedEffectiveResistance hA h_nonneg h_conn 0 1 = 1 / 2 ∧
      weightedEffectiveResistance hA h_nonneg h_conn 0 1 ≤ (A 0 1)⁻¹ ∧
      weightedEffectiveResistance hA h_nonneg h_conn 0 0 ≤ (A 0 0)⁻¹ := by
  intro A
  have hA : A.IsSymm := by
    refine Matrix.IsSymm.ext fun x y ↦ ?_
    fin_cases x <;> fin_cases y <;> rfl
  have hpos (x y : Fin 2) : 0 < A x y := by
    fin_cases x <;> fin_cases y <;> norm_num [A]
  let φ : Fin 2 → ℝ := ![1 / 2, 0]
  have hφ : A.laplacian *ᵥ φ = Pi.single 0 1 - Pi.single 1 1 := by
    funext x
    fin_cases x <;>
      norm_num [laplacian_mulVec_apply_eq_sum, A, φ, Fin.sum_univ_two,
        Pi.sub_apply, Pi.single_apply]
  refine ⟨hA, fun x y ↦ (hpos x y).le, fun x y ↦ .single (hpos x y), ?_, ?_, ?_⟩
  · rw [weightedEffectiveResistance_eq_voltage _ _ _ hφ]
    norm_num [φ]
  · exact weightedEffectiveResistance_le_inv_of_pos _ _ _ (hpos 0 1)
  · exact weightedEffectiveResistance_le_inv_of_pos _ _ _ (hpos 0 0)

end Cslib.ForMathlib.Matrix
