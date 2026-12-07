/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Quantum.DetectabilityLemma
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Client Witnesses for `DetectabilityLemma`

Concrete finite-dimensional witness on `ℂ³` (`EuclideanSpace ℂ (Fin 3)`) with two non-commuting
rank-1 orthogonal projectors `Q₀ = |0⟩⟨0|` and `Q₁ = |+⟩⟨+|` on the first two coordinates and a
non-trivial ground state `|2⟩`: exercises `conflictNeighbors`,
`exists_layerColoring_of_conflictDegree_lt`, `LayeredProjectorHamiltonian`,
`detectability_lemma_aav16_norm`, `detectability_lemma_aav16_pow_norm`,
`detectability_lemma_converse`, and `norm_sq_sub_norm_sq_dlOp_le_linear`.
-/

public section

namespace CslibFrontierTests.Foundations.Quantum.DetectabilityLemma

open Cslib.Quantum

/-- Three-dimensional complex Hilbert space `ℂ³` for the non-commuting projector witness. -/
abbrev H3 := EuclideanSpace ℂ (Fin 3)

private noncomputable def proj0 : H3 →L[ℂ] H3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 => if i = 0 then v.ofLp 0 else 0
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }

private noncomputable def projPlus : H3 →L[ℂ] H3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 3 =>
        if i = 2 then 0 else (1 / 2 : ℂ) * (v.ofLp 0 + v.ofLp 1)
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp <;> ring }

private lemma proj0_idemp : proj0 * proj0 = proj0 := by
  ext v i
  fin_cases i <;> simp [proj0]

private lemma projPlus_idemp : projPlus * projPlus = projPlus := by
  ext v i
  fin_cases i <;> simp [projPlus] <;> ring

private lemma proj0_selfAdjoint : IsSelfAdjoint proj0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp [PiLp.inner_apply, Fin.sum_univ_three, proj0]

private lemma projPlus_selfAdjoint : IsSelfAdjoint projPlus := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp [PiLp.inner_apply, Fin.sum_univ_three, projPlus, map_ofNat]
  ring

/-- Layered 2-projector Hamiltonian on `ℂ³` with non-commuting `|0⟩⟨0|` and `|+⟩⟨+|` and ground
state `|2⟩`. -/
noncomputable def twoNonCommHam : LayeredProjectorHamiltonian H3 2 2 where
  Q := fun i => if i = 0 then proj0 else projPlus
  isIdemp := fun i => by
    fin_cases i
    · exact proj0_idemp
    · exact projPlus_idemp
  isSelfAdjoint := fun i => by
    fin_cases i
    · exact proj0_selfAdjoint
    · exact projPlus_selfAdjoint
  layer := id
  comm_same_layer := fun i j hij => by
    have : i = j := hij
    subst this
    rfl

private lemma proj0_projPlus_ne : proj0 * projPlus ≠ projPlus * proj0 := by
  intro h
  let e1 : H3 := WithLp.toLp 2 ![0, 1, 0]
  have h0 := congrArg (fun f : H3 →L[ℂ] H3 => (f e1).ofLp 0) h
  simp [proj0, projPlus, e1] at h0

private lemma conflictDegree_le_one (i : Fin 2) :
    (conflictNeighbors twoNonCommHam.Q i).card ≤ 1 := by
  have hsub : conflictNeighbors twoNonCommHam.Q i ⊆ Finset.univ.erase i := fun j hj =>
    Finset.mem_erase.mpr ⟨(mem_conflictNeighbors_iff _ _ _).mp hj |>.1, Finset.mem_univ j⟩
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hle
  exact hle

private lemma e2_mem_groundSubspace :
    (WithLp.toLp 2 ![0, 0, (1 : ℂ)] : H3) ∈ twoNonCommHam.groundSubspace := by
  rw [twoNonCommHam.mem_groundSubspace_iff]
  intro i
  fin_cases i <;>
  · ext k
    fin_cases k <;> simp [twoNonCommHam, proj0, projPlus]

private lemma twoNonCommHam_spectral_gap (φ : H3) (hφ : φ ∈ twoNonCommHam.groundSubspaceᗮ) :
    (1 / 4 : ℝ) * ‖φ‖ ^ 2 ≤ twoNonCommHam.energy φ := by
  have hφ2 : φ.ofLp 2 = 0 := by
    have h0 := (Submodule.mem_orthogonal _ _).mp hφ _ e2_mem_groundSubspace
    simpa [PiLp.inner_apply, Fin.sum_univ_three] using h0
  have hnorm_sq : ‖φ‖ ^ 2 = ‖φ.ofLp 0‖ ^ 2 + ‖φ.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hφ2, norm_zero, zero_pow two_ne_zero,
      add_zero]
  have hQ0 : ‖twoNonCommHam.Q 0 φ‖ ^ 2 = ‖φ.ofLp 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [twoNonCommHam, proj0]
  have hQ1 : ‖twoNonCommHam.Q 1 φ‖ ^ 2 = (1 / 2 : ℝ) * ‖φ.ofLp 0 + φ.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [twoNonCommHam, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, projPlus,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Fin.reduceEq, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul, norm_div, norm_one,
      Complex.norm_ofNat]
    ring
  have henergy : twoNonCommHam.energy φ =
      ‖φ.ofLp 0‖ ^ 2 + (1 / 2 : ℝ) * ‖φ.ofLp 0 + φ.ofLp 1‖ ^ 2 := by
    rw [twoNonCommHam.energy_eq_sum_norm_sq, Fin.sum_univ_two, hQ0, hQ1]
  have htri : (‖φ.ofLp 0‖ - ‖φ.ofLp 1‖) ^ 2 ≤ ‖φ.ofLp 0 + φ.ofLp 1‖ ^ 2 := by
    have h1 : ‖φ.ofLp 0‖ - ‖φ.ofLp 1‖ ≤ ‖φ.ofLp 0 + φ.ofLp 1‖ := by
      have := norm_sub_norm_le (φ.ofLp 0) (-(φ.ofLp 1))
      simpa only [norm_neg, sub_neg_eq_add] using this
    have h2 : ‖φ.ofLp 1‖ - ‖φ.ofLp 0‖ ≤ ‖φ.ofLp 0 + φ.ofLp 1‖ := by
      have := norm_sub_norm_le (φ.ofLp 1) (-(φ.ofLp 0))
      simpa only [norm_neg, sub_neg_eq_add, add_comm] using this
    nlinarith [norm_nonneg (φ.ofLp 0 + φ.ofLp 1)]
  rw [hnorm_sq, henergy]
  nlinarith [sq_nonneg (2 * ‖φ.ofLp 0‖ - ‖φ.ofLp 1‖)]

/-- Non-commuting frustration-free 3D witness exercising greedy coloring, AAV16 spectral-norm
contraction (`1 / √(5 / 4) < 1`), iterated contraction, and both converse bounds. -/
theorem noncommuting_detectability_witness :
    twoNonCommHam.Q 0 * twoNonCommHam.Q 1 ≠ twoNonCommHam.Q 1 * twoNonCommHam.Q 0 ∧
      (∃ v ∈ twoNonCommHam.groundSubspace, v ≠ 0) ∧
      (∃ layer : Fin 2 → Fin 2, ∀ i j, layer i = layer j →
        twoNonCommHam.Q i * twoNonCommHam.Q j = twoNonCommHam.Q j * twoNonCommHam.Q i) ∧
      ‖twoNonCommHam.dlOp - twoNonCommHam.gsProj‖ ≤
        1 / Real.sqrt ((1 / 4 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 + 1) ∧
      ‖twoNonCommHam.dlOp ^ 3 - twoNonCommHam.gsProj‖ ≤
        (1 / Real.sqrt ((1 / 4 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 + 1)) ^ 3 ∧
      ∀ ψ : H3,
        ‖(1 - twoNonCommHam.dlOp) ψ‖ ^ 2 ≤ twoNonCommHam.energy ψ ∧
        ‖ψ‖ ^ 2 - ‖twoNonCommHam.dlOp ψ‖ ^ 2 ≤ 4 * twoNonCommHam.energy ψ := by
  refine ⟨proj0_projPlus_ne,
    ⟨WithLp.toLp 2 ![0, 0, (1 : ℂ)], e2_mem_groundSubspace, fun h => by
      have h2 := congrArg (fun v : H3 => v.ofLp 2) h
      simp at h2⟩,
    exists_layerColoring_of_conflictDegree_lt (by omega) twoNonCommHam.Q
      (fun i => Nat.lt_succ_of_le (conflictDegree_le_one i)),
    twoNonCommHam.detectability_lemma_aav16_norm (d := 1) zero_lt_one conflictDegree_le_one
      (by norm_num) twoNonCommHam_spectral_gap,
    twoNonCommHam.detectability_lemma_aav16_pow_norm (d := 1) zero_lt_one conflictDegree_le_one
      (by norm_num) twoNonCommHam_spectral_gap 3,
    fun ψ => ⟨twoNonCommHam.detectability_lemma_converse ψ, ?_⟩⟩
  have hlin := twoNonCommHam.norm_sq_sub_norm_sq_dlOp_le_linear ψ
  have hcoef : ((2 : ℝ) * ((2 : ℝ) + 1) / 2) * twoNonCommHam.energy ψ =
      3 * twoNonCommHam.energy ψ := by ring
  have henn := twoNonCommHam.energy_nonneg ψ
  linarith

end CslibFrontierTests.Foundations.Quantum.DetectabilityLemma
