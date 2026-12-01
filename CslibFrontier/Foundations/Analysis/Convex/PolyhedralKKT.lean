/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# KKT multipliers on polyhedra

A polyhedron is written `{z | A z ≤ b}` for a linear map `A : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)`, one
coordinate of `A z` per constraint. If a linear functional `g ⬝ᵥ ·` is nonpositive along every
direction that stays in the polyhedron for small times, then `g` is a nonnegative combination of
the constraints that are tight at `z`: some `μ ≥ 0` with complementary slackness has
`μ ⬝ᵥ A d = g ⬝ᵥ d` for all `d`. These are the Karush–Kuhn–Tucker conditions for linear
constraints, which need no constraint qualification; the proof is Farkas' lemma
(`Matrix.exists_nonneg_mulVec_eq_iff`, [Schrijver1986], Corollary 7.1d) applied to the tight rows.

Clients state the constraint families of a concrete problem as one linear map and read the
multipliers off by testing the identity on chosen directions `d`, never on matrix entries.

## Main results

* `LinearMap.exists_nonneg_dual_of_forall_active_le`: Farkas' lemma restricted to the constraints
  in a set `s`.
* `LinearMap.exists_kkt_of_forall_eventually_le`: KKT multipliers at a point of a polyhedron.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace LinearMap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Farkas' lemma for active constraints**: if `g ⬝ᵥ d ≤ 0` whenever `(A d) i ≤ 0` for all
`i ∈ s`, then some `μ ≥ 0` supported on `s` has `μ ⬝ᵥ A d = g ⬝ᵥ d` for every `d`. -/
theorem exists_nonneg_dual_of_forall_active_le (A : (κ → ℝ) →ₗ[ℝ] ι → ℝ) (s : Set ι)
    (g : κ → ℝ) (h : ∀ d, (∀ i ∈ s, A d i ≤ 0) → g ⬝ᵥ d ≤ 0) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ (∀ i ∉ s, μ i = 0) ∧ ∀ d, μ ⬝ᵥ A d = g ⬝ᵥ d := by
  classical
  -- the rows of `A` in `s`, with the other rows replaced by zero
  let N : Matrix ι κ ℝ := Matrix.of fun i j => if i ∈ s then toMatrix' A i j else 0
  have hN : ∀ y i, i ∈ s → (N *ᵥ y) i = A y i := fun y i hi => by
    rw [← toMatrix'_mulVec]
    simp [N, hi, mulVec, dotProduct]
  obtain ⟨μ, hμ0, hμ⟩ := (exists_nonneg_mulVec_eq_iff Nᵀ g).2 fun y hy => by
    have h' := h (-y) fun i hi => by
      have := hy i
      rw [vecMul_transpose, hN y i hi] at this
      simpa using this
    rw [dotProduct_neg] at h'
    rw [dotProduct_comm]
    linarith
  refine ⟨fun i => if i ∈ s then μ i else 0, fun i => ?_, fun i hi => by simp [hi], fun d => ?_⟩
  · dsimp only
    split_ifs
    exacts [hμ0 i, le_rfl]
  · rw [← toMatrix'_mulVec, dotProduct_mulVec, ← hμ, mulVec_transpose]
    congr 1
    ext j
    simp [N, vecMul, dotProduct, ite_mul, mul_ite]

/-- **KKT multipliers on a polyhedron**: if `z ∈ {A z ≤ b}` and `g ⬝ᵥ d ≤ 0` along every direction
`d` with `A (z + t • d) ≤ b` for all small `t ≥ 0`, then some `μ ≥ 0` satisfies complementary
slackness `μ i * (A z i - b i) = 0` and `μ ⬝ᵥ A d = g ⬝ᵥ d` for every `d`. -/
theorem exists_kkt_of_forall_eventually_le (A : (κ → ℝ) →ₗ[ℝ] ι → ℝ) {b : ι → ℝ} {z g : κ → ℝ}
    (hz : A z ≤ b) (h : ∀ d, (∀ᶠ t in 𝓝[≥] (0 : ℝ), A (z + t • d) ≤ b) → g ⬝ᵥ d ≤ 0) :
    ∃ μ : ι → ℝ, 0 ≤ μ ∧ (∀ i, μ i * (A z i - b i) = 0) ∧ ∀ d, μ ⬝ᵥ A d = g ⬝ᵥ d := by
  obtain ⟨μ, hμ0, hμs, hμ⟩ := A.exists_nonneg_dual_of_forall_active_le {i | A z i = b i} g
    fun d hd => h d <| (eventually_all.2 fun i => eventually_add_mul_le_nhdsGE (hz i) (hd i)).mono
      fun t ht => Pi.le_def.2 fun i => by
        simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht i
  refine ⟨μ, hμ0, fun i => ?_, hμ⟩
  by_cases hi : A z i = b i
  · rw [hi, sub_self, mul_zero]
  · rw [hμs i hi, zero_mul]

end LinearMap
