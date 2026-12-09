/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BipartiteExpanderRankCeiling
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# `(2 → (2, ∞))` Norm Multiplicativity and Parallel Repetition for Projection Games

This module formalizes Dinur–Steurer-style analytical parallel repetition via the
`2 → (2, ∞)` norm for bi-regular 2-query projection games.

## Main definitions

* `Cslib.PCP.ProjectionGame`: a finite 2-query projection game `(U, V, E, src, dst, AU, AV, proj)`
  allowing parallel edges.
* `Cslib.PCP.ProjectionGame.BiRegular`: `(D_L, D_R)`-bi-regularity (`D_L, D_R ≥ 1`).
* `Cslib.PCP.ProjectionGame.winFrac`, `ProjectionGame.val`: winning fraction and game value.
* `Cslib.PCP.ProjectionGame.toTwoProverGame`: bridge to `Cslib.PCP.TwoProverGame` for simple
  projection games.
* `Cslib.PCP.ProjectionGame.tensor`, `ProjectionGame.pow`: tensor product `G₁ ⊗ G₂` and
  `r`-fold parallel repetition `G^{\otimes r}`.
* `Cslib.PCP.ProjectionGame.projOp`, `norm22`, `norm2Inf`, `twoToTwoInfNorm`:
  the projection averaging operator `T_G`, the `(2, 2)` and `(2, ∞)` norms, and `‖G‖_{2 → (2, ∞)}`.
* `Cslib.PCP.ProjectionGame.bipartiteOp`, `secondSingularValue`: normalized bipartite averaging
  operator `B_G : L₂(V) → L₂(U)` and second singular value `σ₂(B_G)`.
* `Cslib.PCP.ProjectionGame.assignMatrix`, `maxEigenvalue`: assignment matrix `T_σ` and largest
  eigenvalue of a real symmetric matrix.

## Main results

* `Cslib.PCP.ProjectionGame.val_le_twoToTwoInfNorm`, `twoToTwoInfNorm_le_one`,
  `twoToTwoInfNorm_sq_eq_max_eigenvalue`:
  `val(G) ≤ ‖G‖_{2 → (2, ∞)} ≤ 1`, and
  `‖G‖_{2 → (2, ∞)}² = max_{σ : U → AU} (|V| / |U|) · λ_max(T_σ T_σᵀ)`.
* `Cslib.PCP.ProjectionGame.twoToTwoInfNorm_tensor`:
  exact multiplicativity `‖G₁ ⊗ G₂‖_{2 → (2, ∞)} = ‖G₁‖_{2 → (2, ∞)} · ‖G₂‖_{2 → (2, ∞)}`.
* `Cslib.PCP.ProjectionGame.twoToTwoInfNorm_pow`:
  `‖G^{\otimes r}‖_{2 → (2, ∞)} = ‖G‖_{2 → (2, ∞)} ^ r`.
* `Cslib.PCP.ProjectionGame.twoToTwoInfNorm_le_of_val_le`,
  `val_pow_le_of_val_le`:
  if `val(G) ≤ 1 - δ` and `σ₂(B_G) ≤ λ`, then
  `‖G‖_{2 → (2, ∞)} ≤ 1 - (1 - λ²) δ² / 256` and
  `val(G^{\otimes r}) ≤ (1 - (1 - λ²) δ² / 256) ^ r`.
-/

@[expose] public section

namespace Cslib.PCP

open Finset BigOperators Matrix

/-! ### Largest eigenvalue and Rayleigh quotient of real symmetric matrices -/

section SpectralAux

/-- Largest eigenvalue of a real symmetric (`Matrix.IsHermitian`) matrix on a finite nonempty
index type. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  univ.sup' univ_nonempty hA.eigenvalues

private theorem dotProduct_mulVec_eq_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem dotProduct_mulVec_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ maxEigenvalue hA * (x ⬝ᵥ x) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary.val
  have hU_ortho : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ at hs
    simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hs
  let y : ι → ℝ := Uᵀ *ᵥ x
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_ortho
  have hnorm : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := rfl
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := by
          rw [dotProduct_comm, dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose,
            dotProduct_comm]
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
  have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i : ι, hA.eigenvalues i * y i ^ 2 := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose]
    change y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad, ← hnorm, show y ⬝ᵥ y = ∑ i : ι, y i ^ 2 from by
    simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' (f := hA.eigenvalues) (mem_univ i))
    (sq_nonneg (y i))

private theorem exists_unit_eigenvector_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = maxEigenvalue hA • v := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty hA.eigenvalues
  let v : ι → ℝ := (hA.eigenvectorBasis i₀).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hA.eigenvectorBasis i₀‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
    have hsq := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i₀)
    rw [h1, one_pow] at hsq
    simpa only [v, dotProduct, Real.norm_eq_abs, sq_abs, ← sq] using hsq.symm
  refine ⟨v, hv_norm, ?_⟩
  have hme : maxEigenvalue hA = hA.eigenvalues i₀ := hi₀
  rw [hme]
  exact hA.mulVec_eigenvectorBasis i₀

/-- `Tᵀ * T` is real symmetric (`IsHermitian`). -/
theorem transpose_mul_isHermitian {ι κ : Type*} [Fintype ι]
    (T : Matrix ι κ ℝ) : (Tᵀ * T).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `T * Tᵀ` is real symmetric (`IsHermitian`). -/
theorem mul_transpose_isHermitian {ι κ : Type*} [Fintype κ]
    (T : Matrix ι κ ℝ) : (T * Tᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private theorem dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dotProduct_mulVec_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ⬝ᵥ ((Tᵀ * T) *ᵥ x) = (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose, Matrix.transpose_transpose]

private theorem maxEigenvalue_transpose_mul_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (T : Matrix ι κ ℝ) :
    0 ≤ maxEigenvalue (transpose_mul_isHermitian T) := by
  obtain ⟨v, hv1, hve⟩ := exists_unit_eigenvector_maxEigenvalue (transpose_mul_isHermitian T)
  have h1 : v ⬝ᵥ ((Tᵀ * T) *ᵥ v) = maxEigenvalue (transpose_mul_isHermitian T) := by
    rw [hve, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  rw [← h1, dotProduct_mulVec_transpose_mul]
  exact dotProduct_self_nonneg _

private theorem maxEigenvalue_mul_transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] (T : Matrix ι κ ℝ) :
    maxEigenvalue (transpose_mul_isHermitian T) ≤
      maxEigenvalue (mul_transpose_isHermitian T) := by
  set μ := maxEigenvalue (transpose_mul_isHermitian T)
  have hμ0 : 0 ≤ μ := maxEigenvalue_transpose_mul_nonneg T
  by_cases hμz : μ = 0
  · rw [hμz]
    have := maxEigenvalue_transpose_mul_nonneg Tᵀ
    simpa only [Matrix.transpose_transpose] using this
  · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    obtain ⟨v, hv1, hve⟩ := exists_unit_eigenvector_maxEigenvalue (transpose_mul_isHermitian T)
    set u : ι → ℝ := T *ᵥ v
    have hu_norm : u ⬝ᵥ u = μ := by
      rw [← dotProduct_mulVec_transpose_mul, hve, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    have hu_eig : (T * Tᵀ) *ᵥ u = μ • u := by
      calc (T * Tᵀ) *ᵥ (T *ᵥ v) = T *ᵥ ((Tᵀ * T) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = T *ᵥ (μ • v) := by rw [hve]
        _ = μ • (T *ᵥ v) := Matrix.mulVec_smul T μ v
    have hle := dotProduct_mulVec_le_maxEigenvalue (mul_transpose_isHermitian T) u
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm] at hle
    exact le_of_mul_le_mul_right hle hμpos

/-- For every real matrix `T : Matrix ι κ ℝ` on nonempty finite index types,
`λ_max(Tᵀ T) = λ_max(T Tᵀ)`. -/
theorem maxEigenvalue_transpose_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ] (T : Matrix ι κ ℝ) :
    maxEigenvalue (transpose_mul_isHermitian T) =
      maxEigenvalue (mul_transpose_isHermitian T) := by
  refine le_antisymm (maxEigenvalue_mul_transpose_le T) ?_
  have h := maxEigenvalue_mul_transpose_le Tᵀ
  simpa only [Matrix.transpose_transpose] using h

end SpectralAux

/-! ### 2-query projection games and bi-regularity -/

/-- A 2-query projection game `(U, V, E, src, dst, AU, AV, proj)` allowing parallel edges. -/
structure ProjectionGame (U V E AU AV : Type*) where
  /-- Left endpoint map `src : E → U`. -/
  src : E → U
  /-- Right endpoint map `dst : E → V`. -/
  dst : E → V
  /-- Projection constraint `π_e : AU → AV` for each edge `e ∈ E`. -/
  proj : E → AU → AV

namespace ProjectionGame

section Basic

variable {U V E AU AV : Type*}

/-- `(D_L, D_R)`-bi-regularity of a projection game: `D_L, D_R ≥ 1`, every left vertex has
degree `D_L`, and every right vertex has degree `D_R`. -/
structure BiRegular [Fintype E] [DecidableEq U] [DecidableEq V]
    (G : ProjectionGame U V E AU AV) (D_L D_R : ℕ) : Prop where
  /-- `D_L ≥ 1`. -/
  leftDeg_pos : 0 < D_L
  /-- `D_R ≥ 1`. -/
  rightDeg_pos : 0 < D_R
  /-- Every left vertex `u ∈ U` is incident to exactly `D_L` edges. -/
  left_regular : ∀ u : U, (univ.filter fun e : E => G.src e = u).card = D_L
  /-- Every right vertex `v ∈ V` is incident to exactly `D_R` edges. -/
  right_regular : ∀ v : V, (univ.filter fun e : E => G.dst e = v).card = D_R

private theorem card_domain_eq_mul_of_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (d : ℕ) (hreg : ∀ b : β, (univ.filter fun a : α => f a = b).card = d) :
    Fintype.card α = Fintype.card β * d := by
  calc Fintype.card α
      = ∑ b : β, (univ.filter fun a : α => f a = b).card := by
        rw [← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise fun a _ => mem_univ (f a)
    _ = ∑ _ : β, d := Finset.sum_congr rfl fun b _ => hreg b
    _ = Fintype.card β * d := by rw [Finset.sum_const, card_univ, smul_eq_mul]

theorem BiRegular.card_edges_left [Fintype U] [Fintype E] [DecidableEq U] [DecidableEq V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (h : G.BiRegular D_L D_R) :
    Fintype.card E = Fintype.card U * D_L :=
  card_domain_eq_mul_of_fiber G.src D_L h.left_regular

theorem BiRegular.card_edges_right [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (h : G.BiRegular D_L D_R) :
    Fintype.card E = Fintype.card V * D_R :=
  card_domain_eq_mul_of_fiber G.dst D_R h.right_regular

/-- Winning fraction of strategies `f : U → AU` and `g₀ : V → AV`. -/
noncomputable def winFrac [Fintype E] [DecidableEq AV] (G : ProjectionGame U V E AU AV)
    (f : U → AU) (g₀ : V → AV) : ℝ :=
  ((univ.filter fun e : E => G.proj e (f (G.src e)) = g₀ (G.dst e)).card : ℝ) /
    (Fintype.card E : ℝ)

/-- Optimal value `val(G) = max_{f, g₀} winFrac(G, f, g₀)`. -/
noncomputable def val [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [DecidableEq AV] [Nonempty AU] [Nonempty AV]
    (G : ProjectionGame U V E AU AV) : ℝ :=
  (univ.sup' univ_nonempty fun fg : (U → AU) × (V → AV) => G.winFrac fg.1 fg.2)

theorem winFrac_nonneg [Fintype E] [DecidableEq AV] (G : ProjectionGame U V E AU AV)
    (f : U → AU) (g₀ : V → AV) : 0 ≤ G.winFrac f g₀ := by
  unfold winFrac; positivity

theorem winFrac_le_one [Fintype E] [Nonempty E] [DecidableEq AV]
    (G : ProjectionGame U V E AU AV) (f : U → AU) (g₀ : V → AV) : G.winFrac f g₀ ≤ 1 := by
  unfold winFrac
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le _ _

theorem winFrac_le_val [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [DecidableEq AV] [Nonempty AU] [Nonempty AV]
    (G : ProjectionGame U V E AU AV) (f : U → AU) (g₀ : V → AV) : G.winFrac f g₀ ≤ G.val :=
  Finset.le_sup' (f := fun fg : (U → AU) × (V → AV) => G.winFrac fg.1 fg.2) (mem_univ (f, g₀))

theorem exists_winFrac_eq_val [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [DecidableEq AV] [Nonempty AU] [Nonempty AV]
    (G : ProjectionGame U V E AU AV) :
    ∃ (f : U → AU) (g₀ : V → AV), G.winFrac f g₀ = G.val := by
  obtain ⟨⟨f, g₀⟩, _, h⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := (U → AU) × (V → AV)))
    (fun fg : (U → AU) × (V → AV) => G.winFrac fg.1 fg.2)
  exact ⟨f, g₀, h.symm⟩

theorem val_le_one [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [Nonempty E] [DecidableEq U] [DecidableEq V] [DecidableEq AV] [Nonempty AU] [Nonempty AV]
    (G : ProjectionGame U V E AU AV) : G.val ≤ 1 := by
  obtain ⟨f, g₀, h⟩ := G.exists_winFrac_eq_val
  rw [← h]; exact G.winFrac_le_one f g₀

/-- Associated canonical `Cslib.PCP.TwoProverGame` for a simple projection game (uniform edge
distribution `(src e, dst e)`). -/
noncomputable def toTwoProverGame [Fintype E] [Nonempty E]
    (G : ProjectionGame U V E AU AV) : TwoProverGame U V AU AV where
  questions := (Cslib.Probability.PMF.uniformOfFinset (univ : Finset E) univ_nonempty).map fun e =>
    (G.src e, G.dst e)
  accepts u v a b := ∃ e : E, G.src e = u ∧ G.dst e = v ∧ G.proj e a = b

theorem toTwoProverGame_winProb_eq [Fintype E] [Nonempty E] [DecidableEq AV]
    (G : ProjectionGame U V E AU AV)
    (hsimple : Function.Injective fun e : E => (G.src e, G.dst e))
    (f : U → AU) (g₀ : V → AV) :
    G.toTwoProverGame.winProb f g₀ = G.winFrac f g₀ := by
  classical
  unfold TwoProverGame.winProb toTwoProverGame winFrac
  rw [PMF.toOuterMeasure_map_apply]
  have hto := Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal
    (univ : Finset E) univ_nonempty
    ((fun e : E => (G.src e, G.dst e)) ⁻¹'
      {q : U × V | ∃ e : E, G.src e = q.1 ∧ G.dst e = q.2 ∧ G.proj e (f q.1) = g₀ q.2})
  have hflt : (univ.filter fun e : E => e ∈ (fun e : E => (G.src e, G.dst e)) ⁻¹'
      {q : U × V | ∃ e : E, G.src e = q.1 ∧ G.dst e = q.2 ∧ G.proj e (f q.1) = g₀ q.2}) =
      univ.filter fun e : E => G.proj e (f (G.src e)) = g₀ (G.dst e) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨e', h1, h2, h3⟩ => (hsimple (Prod.ext h1 h2)) ▸ h3,
      fun h => ⟨e, rfl, rfl, h⟩⟩
  rw [hto, hflt, Finset.card_univ]

theorem toTwoProverGame_value_eq [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [Nonempty E] [DecidableEq U] [DecidableEq V] [DecidableEq AV] [Nonempty AU] [Nonempty AV]
    (G : ProjectionGame U V E AU AV)
    (hsimple : Function.Injective fun e : E => (G.src e, G.dst e)) :
    G.toTwoProverGame.value = G.val := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, g₀, h⟩ := G.toTwoProverGame.exists_winProb_eq_value
    rw [← h, G.toTwoProverGame_winProb_eq hsimple]
    exact G.winFrac_le_val f g₀
  · obtain ⟨f, g₀, h⟩ := G.exists_winFrac_eq_val
    rw [← h, ← G.toTwoProverGame_winProb_eq hsimple]
    exact G.toTwoProverGame.winProb_le_value f g₀

/-- Tensor product `G₁ ⊗ G₂` of two 2-query projection games. -/
def tensor {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    (G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁)
    (G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂) :
    ProjectionGame (U₁ × U₂) (V₁ × V₂) (E₁ × E₂) (AU₁ × AU₂) (AV₁ × AV₂) where
  src e := (G₁.src e.1, G₂.src e.2)
  dst e := (G₁.dst e.1, G₂.dst e.2)
  proj e a := (G₁.proj e.1 a.1, G₂.proj e.2 a.2)

theorem BiRegular.tensor {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype E₁] [Fintype E₂] [DecidableEq U₁] [DecidableEq V₁]
    [DecidableEq U₂] [DecidableEq V₂]
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    {DL₁ DR₁ DL₂ DR₂ : ℕ}
    (h₁ : G₁.BiRegular DL₁ DR₁) (h₂ : G₂.BiRegular DL₂ DR₂) :
    (G₁.tensor G₂).BiRegular (DL₁ * DL₂) (DR₁ * DR₂) where
  leftDeg_pos := Nat.mul_pos h₁.leftDeg_pos h₂.leftDeg_pos
  rightDeg_pos := Nat.mul_pos h₁.rightDeg_pos h₂.rightDeg_pos
  left_regular u := by
    have hfilt : (univ.filter fun e : E₁ × E₂ => (G₁.tensor G₂).src e = u) =
        (univ.filter fun e₁ : E₁ => G₁.src e₁ = u.1) ×ˢ
          (univ.filter fun e₂ : E₂ => G₂.src e₂ = u.2) := by
      ext ⟨e₁, e₂⟩
      simp only [ProjectionGame.tensor, mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
    rw [hfilt, Finset.card_product, h₁.left_regular u.1, h₂.left_regular u.2]
  right_regular v := by
    have hfilt : (univ.filter fun e : E₁ × E₂ => (G₁.tensor G₂).dst e = v) =
        (univ.filter fun e₁ : E₁ => G₁.dst e₁ = v.1) ×ˢ
          (univ.filter fun e₂ : E₂ => G₂.dst e₂ = v.2) := by
      ext ⟨e₁, e₂⟩
      simp only [ProjectionGame.tensor, mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
    rw [hfilt, Finset.card_product, h₁.right_regular v.1, h₂.right_regular v.2]

/-- The `r`-fold parallel repetition `G^{\otimes r}` indexed by `Fin r`. -/
def pow (G : ProjectionGame U V E AU AV) (r : ℕ) :
    ProjectionGame (Fin r → U) (Fin r → V) (Fin r → E) (Fin r → AU) (Fin r → AV) where
  src e i := G.src (e i)
  dst e i := G.dst (e i)
  proj e a i := G.proj (e i) (a i)

theorem BiRegular.pow [Fintype E] [DecidableEq U] [DecidableEq V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (h : G.BiRegular D_L D_R) (r : ℕ) :
    (G.pow r).BiRegular (D_L ^ r) (D_R ^ r) where
  leftDeg_pos := Nat.pow_pos h.leftDeg_pos
  rightDeg_pos := Nat.pow_pos h.rightDeg_pos
  left_regular u := by
    have hbi : (univ.filter fun e : Fin r → E => (G.pow r).src e = u) =
        (Fintype.piFinset fun i : Fin r => univ.filter fun e : E => G.src e = u i) := by
      ext e
      simp only [ProjectionGame.pow, mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
        funext_iff]
    rw [hbi, Fintype.card_piFinset]
    simp only [h.left_regular, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  right_regular v := by
    have hbi : (univ.filter fun e : Fin r → E => (G.pow r).dst e = v) =
        (Fintype.piFinset fun i : Fin r => univ.filter fun e : E => G.dst e = v i) := by
      ext e
      simp only [ProjectionGame.pow, mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
        funext_iff]
    rw [hbi, Fintype.card_piFinset]
    simp only [h.right_regular, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Basic

/-! ### Operators `B_G` and `T_G`, norms `(2, 2)`, `(2, ∞)`, and `‖G‖_{2 → (2, ∞)}` -/

section Norms

variable {U V E AU AV : Type*}

/-- Normalized bipartite averaging operator `(B_G h)(u) = (1 / D_L) ∑_{e : src e = u} h (dst e)`. -/
noncomputable def bipartiteOp [Fintype E] [DecidableEq U] (G : ProjectionGame U V E AU AV)
    (D_L : ℕ) (h : V → ℝ) (u : U) : ℝ :=
  (∑ e ∈ univ.filter (fun e : E => G.src e = u), h (G.dst e)) / (D_L : ℝ)

/-- Projection operator `(T_G g)(u, a) = (1 / D_L) ∑_{e : src e = u} g (dst e, proj e a)`. -/
noncomputable def projOp [Fintype E] [DecidableEq U] (G : ProjectionGame U V E AU AV)
    (D_L : ℕ) (g : V × AV → ℝ) (u : U) (a : AU) : ℝ :=
  (∑ e ∈ univ.filter (fun e : E => G.src e = u), g (G.dst e, G.proj e a)) / (D_L : ℝ)

/-- Squared `(2, 2)` norm `‖g‖²_{2,2} = (1 / |V|) ∑_{v ∈ V} ∑_{b ∈ AV} g(v, b)²`. -/
noncomputable def norm22Sq [Fintype V] [Fintype AV] (g : V × AV → ℝ) : ℝ :=
  (∑ v : V, ∑ b : AV, g (v, b) ^ 2) / (Fintype.card V : ℝ)

/-- The `(2, 2)` norm `‖g‖_{2,2} = √(‖g‖²_{2,2})`. -/
noncomputable def norm22 [Fintype V] [Fintype AV] (g : V × AV → ℝ) : ℝ :=
  Real.sqrt (norm22Sq g)

/-- Squared `(2, ∞)` norm `‖φ‖²_{2,∞} = (1 / |U|) ∑_{u ∈ U} max_{a ∈ AU} (φ u a)²`. -/
noncomputable def norm2InfSq [Fintype U] [Fintype AU] [Nonempty AU] (φ : U → AU → ℝ) : ℝ :=
  (∑ u : U, univ.sup' univ_nonempty fun a : AU => φ u a ^ 2) / (Fintype.card U : ℝ)

/-- The `(2, ∞)` norm `‖φ‖_{2,∞} = √(‖φ‖²_{2,∞})`. -/
noncomputable def norm2Inf [Fintype U] [Fintype AU] [Nonempty AU] (φ : U → AU → ℝ) : ℝ :=
  Real.sqrt (norm2InfSq φ)

/-- The `2 → (2, ∞)` game norm
`‖G‖_{2 → (2, ∞)} = sup {‖T_G g‖_{2, ∞} : g ≥ 0, ‖g‖_{2, 2} = 1}`. -/
noncomputable def twoToTwoInfNorm [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [Nonempty AU] (G : ProjectionGame U V E AU AV) (D_L : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ g : V × AV → ℝ,
    (∀ p, 0 ≤ g p) ∧ norm22 g = 1 ∧ r = norm2Inf (G.projOp D_L g)}

/-- Second singular value `σ₂(B_G) = sup {‖B_G h‖_{L₂(U)} : ⟨h, 1_V⟩ = 0, ‖h‖_{L₂(V)} ≤ 1}`. -/
noncomputable def secondSingularValue [Fintype U] [Fintype V] [Fintype E] [DecidableEq U]
    (G : ProjectionGame U V E AU AV) (D_L : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ h : V → ℝ,
    normInner h (fun _ => 1) = 0 ∧ normL2 h ≤ 1 ∧ r = normL2 (G.bipartiteOp D_L h)}

theorem norm22Sq_nonneg [Fintype V] [Fintype AV] (g : V × AV → ℝ) : 0 ≤ norm22Sq g := by
  unfold norm22Sq; positivity

theorem norm22_nonneg [Fintype V] [Fintype AV] (g : V × AV → ℝ) : 0 ≤ norm22 g :=
  Real.sqrt_nonneg _

theorem norm22_sq [Fintype V] [Fintype AV] (g : V × AV → ℝ) : norm22 g ^ 2 = norm22Sq g :=
  Real.sq_sqrt (norm22Sq_nonneg g)

theorem norm22Sq_eq_dot [Fintype V] [Fintype AV] (g : V × AV → ℝ) :
    norm22Sq g = (g ⬝ᵥ g) / (Fintype.card V : ℝ) := by
  unfold norm22Sq dotProduct
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => sq (g (v, b))

theorem norm2InfSq_nonneg [Fintype U] [Fintype AU] [Nonempty AU] (φ : U → AU → ℝ) :
    0 ≤ norm2InfSq φ := by
  unfold norm2InfSq
  refine div_nonneg (Finset.sum_nonneg fun u _ => ?_) (Nat.cast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty AU›
  exact (sq_nonneg (φ u a₀)).trans (Finset.le_sup' (fun a => φ u a ^ 2) (mem_univ a₀))

theorem norm2Inf_nonneg [Fintype U] [Fintype AU] [Nonempty AU] (φ : U → AU → ℝ) :
    0 ≤ norm2Inf φ :=
  Real.sqrt_nonneg _

theorem norm2Inf_sq [Fintype U] [Fintype AU] [Nonempty AU] (φ : U → AU → ℝ) :
    norm2Inf φ ^ 2 = norm2InfSq φ :=
  Real.sq_sqrt (norm2InfSq_nonneg φ)

theorem sup'_sq_eq_sq_sup' {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) :
    (univ.sup' univ_nonempty fun a => f a ^ 2) = (univ.sup' univ_nonempty f) ^ 2 := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty f
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ =>
      pow_le_pow_left₀ (hf a) (Finset.le_sup' f (mem_univ a)) 2
  · rw [ha₀]
    exact Finset.le_sup' (fun a => f a ^ 2) (mem_univ a₀)

theorem projOp_nonneg [Fintype E] [DecidableEq U] (G : ProjectionGame U V E AU AV)
    (D_L : ℕ) {g : V × AV → ℝ} (hg : ∀ p, 0 ≤ g p) (u : U) (a : AU) :
    0 ≤ G.projOp D_L g u a := by
  unfold projOp
  exact div_nonneg (Finset.sum_nonneg fun e _ => hg _) (Nat.cast_nonneg _)

theorem projOp_smul [Fintype E] [DecidableEq U] (G : ProjectionGame U V E AU AV)
    (D_L : ℕ) (c : ℝ) (g : V × AV → ℝ) (u : U) (a : AU) :
    G.projOp D_L (fun p => c * g p) u a = c * G.projOp D_L g u a := by
  unfold projOp
  rw [← Finset.mul_sum, mul_div_assoc]

theorem norm22Sq_smul [Fintype V] [Fintype AV] (c : ℝ) (g : V × AV → ℝ) :
    norm22Sq (fun p => c * g p) = c ^ 2 * norm22Sq g := by
  unfold norm22Sq
  have h : ∑ v : V, ∑ b : AV, (c * g (v, b)) ^ 2 =
      c ^ 2 * ∑ v : V, ∑ b : AV, g (v, b) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => mul_pow c (g (v, b)) 2
  rw [h, mul_div_assoc]

theorem norm22_smul [Fintype V] [Fintype AV] (c : ℝ) (g : V × AV → ℝ) :
    norm22 (fun p => c * g p) = |c| * norm22 g := by
  unfold norm22
  rw [norm22Sq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem norm2InfSq_smul [Fintype U] [Fintype AU] [Nonempty AU] {c : ℝ}
    (φ : U → AU → ℝ) :
    norm2InfSq (fun u a => c * φ u a) = c ^ 2 * norm2InfSq φ := by
  unfold norm2InfSq
  have h : ∀ u : U,
      (univ.sup' univ_nonempty fun a : AU => (c * φ u a) ^ 2) =
        c ^ 2 * (univ.sup' univ_nonempty fun a : AU => φ u a ^ 2) := fun u => by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun a _ => by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun a => φ u a ^ 2) (mem_univ a))
          (sq_nonneg c)
    · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun a : AU => φ u a ^ 2)
      rw [ha₀, ← mul_pow]
      exact Finset.le_sup' (fun a => (c * φ u a) ^ 2) (mem_univ a₀)
  rw [Finset.sum_congr rfl fun u _ => h u, ← Finset.mul_sum, mul_div_assoc]

theorem norm2Inf_smul [Fintype U] [Fintype AU] [Nonempty AU] (c : ℝ) (φ : U → AU → ℝ) :
    norm2Inf (fun u a => c * φ u a) = |c| * norm2Inf φ := by
  unfold norm2Inf
  rw [norm2InfSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem sum_bipartiteOp_eq [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R)
    (h : V → ℝ) :
    normInner (G.bipartiteOp D_L h) (fun _ => 1) = normInner h (fun _ => 1) := by
  unfold normInner bipartiteOp
  simp only [mul_one]
  have hU : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : (D_L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hreg.leftDeg_pos.ne'
  have hR : (D_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hreg.rightDeg_pos.ne'
  have hE1 : (Fintype.card E : ℝ) = Fintype.card U * D_L := by exact_mod_cast hreg.card_edges_left
  have hE2 : (Fintype.card E : ℝ) = Fintype.card V * D_R := by exact_mod_cast hreg.card_edges_right
  have hsumL : ∑ u : U, ∑ e ∈ univ.filter (fun e : E => G.src e = u), h (G.dst e) =
      ∑ e : E, h (G.dst e) :=
    Finset.sum_fiberwise_of_maps_to (fun e _ => mem_univ (G.src e)) (fun e => h (G.dst e))
  have hsumR : ∑ e : E, h (G.dst e) = (D_R : ℝ) * ∑ v : V, h v := by
    calc ∑ e : E, h (G.dst e)
        = ∑ v : V, ∑ e ∈ univ.filter (fun e : E => G.dst e = v), h (G.dst e) :=
          (Finset.sum_fiberwise_of_maps_to (fun e _ => mem_univ (G.dst e)) _).symm
      _ = ∑ v : V, (D_R : ℝ) * h v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hc : ∑ e ∈ univ.filter (fun e : E => G.dst e = v), h (G.dst e) =
              ∑ _ ∈ univ.filter (fun e : E => G.dst e = v), h v :=
            Finset.sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
          rw [hc, Finset.sum_const, hreg.right_regular v, nsmul_eq_mul]
      _ = (D_R : ℝ) * ∑ v : V, h v := (Finset.mul_sum _ _ _).symm
  rw [← Finset.sum_div, div_div, mul_comm (D_L : ℝ), hsumL, hsumR, ← hE1, hE2]
  field_simp [hV, hR]

theorem bipartiteOp_const [Fintype E] [DecidableEq U] [DecidableEq V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R)
    (c : ℝ) (u : U) : G.bipartiteOp D_L (fun _ => c) u = c := by
  unfold bipartiteOp
  have hL : (D_L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hreg.leftDeg_pos.ne'
  rw [Finset.sum_const, hreg.left_regular u, nsmul_eq_mul, mul_div_cancel_left₀ _ hL]

theorem bipartiteOp_add [Fintype E] [DecidableEq U] (G : ProjectionGame U V E AU AV)
    (D_L : ℕ) (h₁ h₂ : V → ℝ) (u : U) :
    G.bipartiteOp D_L (fun v => h₁ v + h₂ v) u =
      G.bipartiteOp D_L h₁ u + G.bipartiteOp D_L h₂ u := by
  unfold bipartiteOp
  rw [Finset.sum_add_distrib, add_div]

theorem bipartiteOp_smul [Fintype E] [DecidableEq U] (G : ProjectionGame U V E AU AV)
    (D_L : ℕ) (c : ℝ) (h : V → ℝ) (u : U) :
    G.bipartiteOp D_L (fun v => c * h v) u = c * G.bipartiteOp D_L h u := by
  unfold bipartiteOp
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Contraction of the bipartite averaging operator: `‖B_G h‖²_{L₂(U)} ≤ ‖h‖²_{L₂(V)}`. -/
theorem normL2Sq_bipartiteOp_le [Fintype U] [Fintype V] [Fintype E]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R)
    (h : V → ℝ) : normL2Sq (G.bipartiteOp D_L h) ≤ normL2Sq h := by
  have hL : (0 : ℝ) < D_L := Nat.cast_pos.mpr hreg.leftDeg_pos
  have hpt : ∀ u : U, G.bipartiteOp D_L h u ^ 2 ≤ G.bipartiteOp D_L (fun v => h v ^ 2) u := by
    intro u
    unfold bipartiteOp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ.filter fun e : E => G.src e = u)
      (fun _ => (1 : ℝ)) (fun e => h (G.dst e))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      hreg.left_regular u] at hcs
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hL) hL]
    nlinarith
  calc normL2Sq (G.bipartiteOp D_L h)
      ≤ (∑ u : U, G.bipartiteOp D_L (fun v => h v ^ 2) u) / Fintype.card U :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hpt u) (Nat.cast_nonneg _)
    _ = normInner (G.bipartiteOp D_L (fun v => h v ^ 2)) (fun _ => 1) := by
        unfold normInner; simp only [mul_one]
    _ = normInner (fun v => h v ^ 2) (fun _ => 1) := sum_bipartiteOp_eq hreg _
    _ = normL2Sq h := by unfold normInner normL2Sq; simp only [mul_one]

theorem norm2Inf_projOp_le_norm22 [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty AU]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R)
    {g : V × AV → ℝ} (hg : ∀ p, 0 ≤ g p) :
    norm2Inf (G.projOp D_L g) ≤ norm22 g := by
  let w : V → ℝ := fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)
  have hw_ge : ∀ v b, g (v, b) ≤ w v := fun v b => by
    have hsq : g (v, b) ^ 2 ≤ ∑ b' : AV, g (v, b') ^ 2 :=
      Finset.single_le_sum (f := fun b' : AV => g (v, b') ^ 2)
        (fun b' _ => sq_nonneg _) (mem_univ b)
    exact (Real.sqrt_sq (hg (v, b))).symm.le.trans (Real.sqrt_le_sqrt hsq)
  have hw_norm : normL2Sq w = norm22Sq g := by
    unfold normL2Sq norm22Sq w
    congr 1
    refine Finset.sum_congr rfl fun v _ => Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
  have hpt : ∀ u : U, ∀ a : AU, G.projOp D_L g u a ^ 2 ≤ G.bipartiteOp D_L w u ^ 2 := fun u a => by
    refine pow_le_pow_left₀ (G.projOp_nonneg D_L hg u a) ?_ 2
    unfold projOp bipartiteOp
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun e _ => hw_ge (G.dst e) (G.proj e a)) (Nat.cast_nonneg _)
  have hsq : norm2InfSq (G.projOp D_L g) ≤ normL2Sq (G.bipartiteOp D_L w) := by
    unfold norm2InfSq normL2Sq
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
    exact Finset.sup'_le _ _ fun a _ => hpt u a
  exact Real.sqrt_le_sqrt (hsq.trans ((normL2Sq_bipartiteOp_le hreg w).trans hw_norm.le))

private theorem twoToTwoInfNorm_set_nonempty [Fintype U] [Fintype V] [Fintype E]
    [Fintype AU] [Fintype AV] [DecidableEq U]
    [Nonempty V] [Nonempty AU] [Nonempty AV] (G : ProjectionGame U V E AU AV) (D_L : ℕ) :
    {r : ℝ | ∃ g : V × AV → ℝ,
      (∀ p, 0 ≤ g p) ∧ norm22 g = 1 ∧ r = norm2Inf (G.projOp D_L g)}.Nonempty := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty AV›
  let g : V × AV → ℝ := fun p => if p.2 = b₀ then 1 else 0
  have hg0 : ∀ p, 0 ≤ g p := fun p => by
    by_cases h : p.2 = b₀ <;> simp only [g, h, ↓reduceIte] <;> norm_num
  have hg1 : norm22 g = 1 := by
    unfold norm22 norm22Sq g
    have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ v : V, ∑ b : AV, (if b = b₀ then (1 : ℝ) else 0) ^ 2 = Fintype.card V := by
      have hi : ∀ v : V, ∑ b : AV, (if b = b₀ then (1 : ℝ) else 0) ^ 2 = 1 := fun _ => by
        calc ∑ b : AV, (if b = b₀ then (1 : ℝ) else 0) ^ 2
            = ∑ b : AV, (if b = b₀ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun b _ => by split_ifs <;> norm_num
          _ = 1 := by simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      calc ∑ v : V, ∑ b : AV, (if b = b₀ then (1 : ℝ) else 0) ^ 2
          = ∑ _ : V, (1 : ℝ) := Finset.sum_congr rfl fun v _ => hi v
        _ = Fintype.card V := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [hsum, div_self hV, Real.sqrt_one]
  exact ⟨norm2Inf (G.projOp D_L g), g, hg0, hg1, rfl⟩

private theorem twoToTwoInfNorm_set_bddAbove [Fintype U] [Fintype V] [Fintype E]
    [Fintype AU] [Fintype AV] [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] [Nonempty AU]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    BddAbove {r : ℝ | ∃ g : V × AV → ℝ,
      (∀ p, 0 ≤ g p) ∧ norm22 g = 1 ∧ r = norm2Inf (G.projOp D_L g)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨g, hg0, hg1, rfl⟩
  exact (norm2Inf_projOp_le_norm22 hreg hg0).trans hg1.le

theorem twoToTwoInfNorm_nonneg [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    0 ≤ G.twoToTwoInfNorm D_L := by
  obtain ⟨r, g, hg0, hg1, rfl⟩ := G.twoToTwoInfNorm_set_nonempty D_L
  exact (norm2Inf_nonneg _).trans (le_csSup (twoToTwoInfNorm_set_bddAbove hreg) ⟨g, hg0, hg1, rfl⟩)

/-- Upper bound `‖G‖_{2 → (2, ∞)} ≤ 1`. -/
theorem twoToTwoInfNorm_le_one [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    G.twoToTwoInfNorm D_L ≤ 1 := by
  refine csSup_le (G.twoToTwoInfNorm_set_nonempty D_L) ?_
  rintro r ⟨g, hg0, hg1, rfl⟩
  exact (norm2Inf_projOp_le_norm22 hreg hg0).trans hg1.le

/-- Positive homogeneity: `‖T_G g‖_{2, ∞} ≤ ‖G‖_{2 → (2, ∞)} · ‖g‖_{2, 2}` for all `g ≥ 0`. -/
theorem norm2Inf_projOp_le [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] [Nonempty AU]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R)
    {g : V × AV → ℝ} (hg : ∀ p, 0 ≤ g p) :
    norm2Inf (G.projOp D_L g) ≤ G.twoToTwoInfNorm D_L * norm22 g := by
  by_cases h0 : norm22 g = 0
  · have hle : norm2Inf (G.projOp D_L g) ≤ 0 :=
      (norm2Inf_projOp_le_norm22 hreg hg).trans h0.le
    rw [h0, mul_zero]; exact hle
  · have hpos : 0 < norm22 g := lt_of_le_of_ne (norm22_nonneg g) (Ne.symm h0)
    set c := (norm22 g)⁻¹
    let g' : V × AV → ℝ := fun p => c * g p
    have hg'0 : ∀ p, 0 ≤ g' p := fun p => mul_nonneg (inv_nonneg.mpr hpos.le) (hg p)
    have hg'1 : norm22 g' = 1 := by
      change norm22 (fun p => c * g p) = 1
      rw [norm22_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hmem : norm2Inf (G.projOp D_L g') ≤ G.twoToTwoInfNorm D_L :=
      le_csSup (twoToTwoInfNorm_set_bddAbove hreg) ⟨g', hg'0, hg'1, rfl⟩
    have hscale : G.projOp D_L g' = fun u a => c * G.projOp D_L g u a :=
      funext₂ fun u a => G.projOp_smul D_L c g u a
    rw [hscale, norm2Inf_smul, abs_of_pos (inv_pos.mpr hpos)] at hmem
    have := mul_le_mul_of_nonneg_right hmem hpos.le
    rwa [mul_comm c, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this

/-- Lower bound `val(G) ≤ ‖G‖_{2 → (2, ∞)}`. -/
theorem val_le_twoToTwoInfNorm [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    G.val ≤ G.twoToTwoInfNorm D_L := by
  obtain ⟨f, g₀, hval⟩ := G.exists_winFrac_eq_val
  rw [← hval]
  let g : V × AV → ℝ := fun p => if p.2 = g₀ p.1 then 1 else 0
  have hg0 : ∀ p, 0 ≤ g p := fun p => by
    by_cases h : p.2 = g₀ p.1 <;> simp only [g, h, ↓reduceIte] <;> norm_num
  have hg1 : norm22 g = 1 := by
    unfold norm22 norm22Sq g
    have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ v : V, ∑ b : AV, (if b = g₀ v then (1 : ℝ) else 0) ^ 2 = Fintype.card V := by
      have hi : ∀ v : V, ∑ b : AV, (if b = g₀ v then (1 : ℝ) else 0) ^ 2 = 1 := fun v => by
        calc ∑ b : AV, (if b = g₀ v then (1 : ℝ) else 0) ^ 2
            = ∑ b : AV, (if b = g₀ v then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun b _ => by split_ifs <;> norm_num
          _ = 1 := by simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      simp only [hi, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [hsum, div_self hV, Real.sqrt_one]
  have hwf : G.winFrac f g₀ = (∑ u : U, G.projOp D_L g u (f u)) / Fintype.card U := by
    unfold winFrac projOp g
    have hE : (Fintype.card E : ℝ) = Fintype.card U * D_L := by exact_mod_cast hreg.card_edges_left
    have hsum : ∑ u : U, ∑ e ∈ univ.filter (fun e : E => G.src e = u),
        (if G.proj e (f u) = g₀ (G.dst e) then (1 : ℝ) else 0) =
        ((univ.filter fun e : E => G.proj e (f (G.src e)) = g₀ (G.dst e)).card : ℝ) := by
      rw [← Finset.sum_boole]
      trans ∑ u : U, ∑ e ∈ univ.filter (fun e : E => G.src e = u),
          (if G.proj e (f (G.src e)) = g₀ (G.dst e) then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e he => ?_
        rw [(mem_filter.mp he).2]
      · exact Finset.sum_fiberwise_of_maps_to (fun e _ => mem_univ (G.src e)) _
    rw [← Finset.sum_div, div_div, mul_comm (D_L : ℝ), hsum, hE]
  have hU : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset U) (fun _ => (1 : ℝ))
    (fun u => G.projOp D_L g u (f u))
  simp only [one_mul, one_pow, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : G.winFrac f g₀ ^ 2 ≤ norm2InfSq (G.projOp D_L g) := by
    rw [hwf, div_pow, norm2InfSq]
    have hle : ∑ u : U, G.projOp D_L g u (f u) ^ 2 ≤
        ∑ u : U, univ.sup' univ_nonempty fun a : AU => G.projOp D_L g u a ^ 2 :=
      Finset.sum_le_sum fun u _ => Finset.le_sup' (fun a => G.projOp D_L g u a ^ 2) (mem_univ (f u))
    rw [div_le_div_iff₀ (sq_pos_of_pos hU) hU]
    nlinarith [hcs, hle]
  have hnorm : G.winFrac f g₀ ≤ norm2Inf (G.projOp D_L g) := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (G.winFrac_nonneg f g₀)] at this
  exact hnorm.trans (le_csSup (twoToTwoInfNorm_set_bddAbove hreg) ⟨g, hg0, hg1, rfl⟩)

private theorem isCompact_nonneg_unit_norm22 [Fintype V] [Fintype AV] [Nonempty V] :
    IsCompact {g : V × AV → ℝ | (∀ p, 0 ≤ g p) ∧ norm22Sq g = 1} := by
  have hcont_n22 : Continuous (norm22Sq : (V × AV → ℝ) → ℝ) := by unfold norm22Sq; fun_prop
  have h1 : IsClosed {g : V × AV → ℝ | ∀ p, 0 ≤ g p} := by
    have : {g : V × AV → ℝ | ∀ p, 0 ≤ g p} = ⋂ p : V × AV, {g | 0 ≤ g p} := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]; exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V × AV =>
      isCompact_Icc (a := (0 : ℝ)) (b := Real.sqrt (Fintype.card V)))
    (h1.inter (isClosed_eq hcont_n22 continuous_const)) ?_
  intro g ⟨hg0, hg1⟩ p _
  refine ⟨hg0 p, ?_⟩
  have hsq : g p ^ 2 ≤ Fintype.card V := by
    have h1 := Finset.single_le_sum (f := fun b => g (p.1, b) ^ 2)
      (fun b _ => sq_nonneg _) (mem_univ p.2)
    have h2 := Finset.single_le_sum (f := fun v : V => ∑ b : AV, g (v, b) ^ 2)
      (fun v _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (mem_univ p.1)
    have hsum : ∑ v : V, ∑ b : AV, g (v, b) ^ 2 = Fintype.card V :=
      (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hg1
    exact h1.trans (h2.trans hsum.le)
  rw [← Real.sqrt_sq (hg0 p)]; exact Real.sqrt_le_sqrt hsq

private theorem continuous_norm2Inf_projOp [Fintype U] [Fintype E]
    [Fintype AU] [DecidableEq U] [Nonempty AU]
    (G : ProjectionGame U V E AU AV) (D_L : ℕ) :
    Continuous (fun g : V × AV → ℝ => norm2Inf (G.projOp D_L g)) := by
  have hrow : ∀ (u : U) (s : Finset AU) (hs : s.Nonempty),
      Continuous (fun g : V × AV → ℝ => s.sup' hs fun a : AU => G.projOp D_L g u a ^ 2) :=
    fun u s hs => hs.cons_induction
      (fun a => by
        have heq : (fun g : V × AV → ℝ =>
            ({a} : Finset AU).sup' (Finset.singleton_nonempty a)
              fun b => G.projOp D_L g u b ^ 2) = fun g => G.projOp D_L g u a ^ 2 :=
          funext fun g => Finset.sup'_singleton (f := fun b => G.projOp D_L g u b ^ 2)
        rw [heq]; unfold projOp; fun_prop)
      (fun a s ha hs' ih => by
        have heq : (fun g : V × AV → ℝ =>
            (s.cons a ha).sup' (Finset.cons_nonempty ha)
              fun b => G.projOp D_L g u b ^ 2) =
            fun g => max (G.projOp D_L g u a ^ 2)
              (s.sup' hs' fun b => G.projOp D_L g u b ^ 2) :=
          funext fun g => Finset.sup'_cons (H := hs') fun b => G.projOp D_L g u b ^ 2
        rw [heq]
        exact (by unfold projOp; fun_prop : Continuous fun g : V × AV → ℝ =>
          G.projOp D_L g u a ^ 2).max ih)
  have hsum : ∀ s : Finset U, Continuous (fun g : V × AV → ℝ =>
      ∑ u ∈ s, univ.sup' univ_nonempty fun a : AU => G.projOp D_L g u a ^ 2) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert u s hu ih =>
      have heq : (fun g : V × AV → ℝ =>
          ∑ u' ∈ insert u s, univ.sup' univ_nonempty fun a : AU => G.projOp D_L g u' a ^ 2) =
          fun g => (univ.sup' univ_nonempty fun a : AU => G.projOp D_L g u a ^ 2) +
            ∑ u' ∈ s, univ.sup' univ_nonempty fun a : AU => G.projOp D_L g u' a ^ 2 :=
        funext fun g => Finset.sum_insert hu
      rw [heq]; exact (hrow u univ univ_nonempty).add ih
  unfold norm2Inf norm2InfSq
  exact Continuous.sqrt (Continuous.div_const (hsum univ) _)

/-- Compactness attainment: `‖G‖_{2 → (2, ∞)}` is attained by some `g ≥ 0` with `‖g‖_{2,2} = 1`. -/
theorem exists_maximizer_twoToTwoInfNorm [Fintype U] [Fintype V] [Fintype E]
    [Fintype AU] [Fintype AV] [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    ∃ g : V × AV → ℝ, (∀ p, 0 ≤ g p) ∧ norm22 g = 1 ∧
      norm2Inf (G.projOp D_L g) = G.twoToTwoInfNorm D_L := by
  let S : Set (V × AV → ℝ) := {g | (∀ p, 0 ≤ g p) ∧ norm22Sq g = 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨_, g, hg0, hg1, _⟩ := G.twoToTwoInfNorm_set_nonempty D_L
    exact ⟨g, hg0, by rw [← norm22_sq, hg1, one_pow]⟩
  obtain ⟨g, hgS, hgmax⟩ := (isCompact_nonneg_unit_norm22 (V := V) (AV := AV)).exists_isMaxOn
    hS_ne (G.continuous_norm2Inf_projOp D_L).continuousOn
  have hg1 : norm22 g = 1 := by unfold norm22; rw [hgS.2, Real.sqrt_one]
  refine ⟨g, hgS.1, hg1, le_antisymm ?_ ?_⟩
  · exact le_csSup (twoToTwoInfNorm_set_bddAbove hreg) ⟨g, hgS.1, hg1, rfl⟩
  · refine csSup_le (G.twoToTwoInfNorm_set_nonempty D_L) ?_
    rintro r ⟨g', hg'0, hg'1, rfl⟩
    exact hgmax ⟨hg'0, by rw [← norm22_sq, hg'1, one_pow]⟩

/-- Assignment matrix `T_σ ∈ ℝ^{U × (V × AV)}` for `σ : U → AU`. -/
noncomputable def assignMatrix [Fintype E] [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    (G : ProjectionGame U V E AU AV) (D_L : ℕ) (σ : U → AU) : Matrix U (V × AV) ℝ :=
  fun u p =>
    ((univ.filter fun e : E => G.src e = u ∧ G.dst e = p.1 ∧ G.proj e (σ u) = p.2).card : ℝ) /
      (D_L : ℝ)

theorem assignMatrix_nonneg [Fintype E] [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    (G : ProjectionGame U V E AU AV) (D_L : ℕ) (σ : U → AU) (u : U) (p : V × AV) :
    0 ≤ G.assignMatrix D_L σ u p := by
  unfold assignMatrix; positivity

theorem assignMatrix_mulVec [Fintype V] [Fintype E] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    (G : ProjectionGame U V E AU AV) (D_L : ℕ) (σ : U → AU) (g : V × AV → ℝ) (u : U) :
    (G.assignMatrix D_L σ *ᵥ g) u = G.projOp D_L g u (σ u) := by
  unfold assignMatrix projOp Matrix.mulVec dotProduct
  have hswap : ∑ p : V × AV,
      ((univ.filter fun e : E => G.src e = u ∧ G.dst e = p.1 ∧ G.proj e (σ u) = p.2).card : ℝ) *
        g p =
      ∑ e ∈ univ.filter (fun e : E => G.src e = u), g (G.dst e, G.proj e (σ u)) := by
    calc ∑ p : V × AV,
          ((univ.filter fun e : E => G.src e = u ∧ G.dst e = p.1 ∧ G.proj e (σ u) = p.2).card : ℝ)
            * g p
        = ∑ p : V × AV, ∑ e ∈ (univ.filter fun e : E => G.src e = u).filter
            (fun e => (G.dst e, G.proj e (σ u)) = p), g p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 3; ext e
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, Prod.ext h2 h3⟩,
            fun ⟨h1, hp⟩ => ⟨h1, congrArg Prod.fst hp, congrArg Prod.snd hp⟩⟩
      _ = ∑ p : V × AV, ∑ e ∈ (univ.filter fun e : E => G.src e = u).filter
            (fun e => (G.dst e, G.proj e (σ u)) = p), g (G.dst e, G.proj e (σ u)) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e he => ?_
          rw [(mem_filter.mp he).2]
      _ = ∑ e ∈ univ.filter (fun e : E => G.src e = u), g (G.dst e, G.proj e (σ u)) :=
          Finset.sum_fiberwise_of_maps_to (fun e _ => mem_univ _) _
  have hdiv : ∑ p : V × AV,
      ((univ.filter fun e : E => G.src e = u ∧ G.dst e = p.1 ∧ G.proj e (σ u) = p.2).card : ℝ) /
        D_L * g p =
      (∑ p : V × AV,
        ((univ.filter fun e : E => G.src e = u ∧ G.dst e = p.1 ∧ G.proj e (σ u) = p.2).card : ℝ) *
          g p) / D_L := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => div_mul_eq_mul_div _ _ _
  rw [hdiv, hswap]

private theorem mulVec_abs_le_abs_mulVec {ι κ : Type*} [Fintype κ]
    {T : Matrix ι κ ℝ} (hT : ∀ i j, 0 ≤ T i j) (g : κ → ℝ) (i : ι) :
    |(T *ᵥ g) i| ≤ (T *ᵥ (fun j => |g j|)) i := by
  unfold Matrix.mulVec dotProduct
  calc |∑ j : κ, T i j * g j|
      ≤ ∑ j : κ, |T i j * g j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : κ, T i j * |g j| := Finset.sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_nonneg (hT i j)]

private theorem maxEigenvalue_assignMatrix_le_norm_sq [Fintype U] [Fintype V] [Fintype E]
    [Fintype AU] [Fintype AV] [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R)
    (σ : U → AU) :
    ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) *
      maxEigenvalue (mul_transpose_isHermitian (G.assignMatrix D_L σ)) ≤
      G.twoToTwoInfNorm D_L ^ 2 := by
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [← maxEigenvalue_transpose_mul_eq]
  obtain ⟨v, hv1, hve⟩ := exists_unit_eigenvector_maxEigenvalue
    (transpose_mul_isHermitian (G.assignMatrix D_L σ))
  let g : V × AV → ℝ := fun p => Real.sqrt (Fintype.card V) * |v p|
  have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hg1 : norm22 g = 1 := by
    have hgd : g ⬝ᵥ g = (Fintype.card V : ℝ) * (v ⬝ᵥ v) := by
      unfold dotProduct g; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by
        have hs := Real.mul_self_sqrt hVpos.le
        calc Real.sqrt (Fintype.card V) * |v p| * (Real.sqrt (Fintype.card V) * |v p|)
            = (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) * |v p| ^ 2 := by ring
          _ = (Fintype.card V : ℝ) * (v p * v p) := by rw [hs, sq_abs, sq]
    unfold norm22; rw [norm22Sq_eq_dot, hgd, hv1, mul_one, div_self hVpos.ne', Real.sqrt_one]
  have heig : maxEigenvalue (transpose_mul_isHermitian (G.assignMatrix D_L σ)) =
      (G.assignMatrix D_L σ *ᵥ v) ⬝ᵥ (G.assignMatrix D_L σ *ᵥ v) := by
    rw [← dotProduct_mulVec_transpose_mul, hve, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hnum : (Fintype.card V : ℝ) *
      ((G.assignMatrix D_L σ *ᵥ v) ⬝ᵥ (G.assignMatrix D_L σ *ᵥ v)) ≤
      ∑ u : U, univ.sup' univ_nonempty fun a : AU => G.projOp D_L g u a ^ 2 := by
    unfold dotProduct; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hpt : (G.assignMatrix D_L σ *ᵥ v) u ^ 2 ≤
        (G.assignMatrix D_L σ *ᵥ fun p => |v p|) u ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _)
        (mulVec_abs_le_abs_mulVec (G.assignMatrix_nonneg D_L σ) v u) 2
      rwa [sq_abs] at this
    have hscale : G.projOp D_L g u (σ u) ^ 2 =
        (Fintype.card V : ℝ) * (G.assignMatrix D_L σ *ᵥ fun p => |v p|) u ^ 2 := by
      rw [G.projOp_smul D_L (Real.sqrt (Fintype.card V)) (fun p => |v p|) u (σ u),
        ← G.assignMatrix_mulVec D_L σ (fun p => |v p|) u, mul_pow, Real.sq_sqrt hVpos.le]
    have hst : (Fintype.card V : ℝ) * ((G.assignMatrix D_L σ *ᵥ v) u *
        (G.assignMatrix D_L σ *ᵥ v) u) ≤ G.projOp D_L g u (σ u) ^ 2 := by
      rw [← sq, hscale]; exact mul_le_mul_of_nonneg_left hpt hVpos.le
    exact hst.trans (Finset.le_sup' (fun a => G.projOp D_L g u a ^ 2) (mem_univ (σ u)))
  have hsum_le : ((Fintype.card V : ℝ) / Fintype.card U) *
      maxEigenvalue (transpose_mul_isHermitian (G.assignMatrix D_L σ)) ≤
      norm2InfSq (G.projOp D_L g) := by
    rw [heig, norm2InfSq, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum hUpos.le
  have hnorm := le_csSup (twoToTwoInfNorm_set_bddAbove hreg) ⟨g, hg0, hg1, rfl⟩
  have hsq := pow_le_pow_left₀ (norm2Inf_nonneg _) hnorm 2
  rw [norm2Inf_sq] at hsq; exact hsum_le.trans hsq

/-- Exact spectral characterization of `‖G‖²_{2 → (2, ∞)}`:
`‖G‖²_{2 → (2, ∞)} = max_{σ : U → AU} (|V| / |U|) · λ_max(T_σ T_σᵀ)`. -/
theorem twoToTwoInfNorm_sq_eq_max_eigenvalue [Fintype U] [Fintype V] [Fintype E]
    [Fintype AU] [Fintype AV] [DecidableEq U] [DecidableEq V] [DecidableEq AV]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    G.twoToTwoInfNorm D_L ^ 2 =
      univ.sup' univ_nonempty fun σ : U → AU =>
        ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) *
          maxEigenvalue (mul_transpose_isHermitian (G.assignMatrix D_L σ)) := by
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun σ _ => maxEigenvalue_assignMatrix_le_norm_sq hreg σ)
  obtain ⟨g, _, hg1, hgn⟩ := G.exists_maximizer_twoToTwoInfNorm hreg
  have hdot : g ⬝ᵥ g = Fintype.card V := by
    have : norm22Sq g = 1 := by rw [← norm22_sq, hg1, one_pow]
    rw [norm22Sq_eq_dot] at this
    exact (div_eq_one_iff_eq hVpos.ne').mp this
  have hσ_ex : ∀ u : U, ∃ a : AU,
      G.projOp D_L g u a ^ 2 = univ.sup' univ_nonempty fun a' : AU => G.projOp D_L g u a' ^ 2 :=
    fun u => by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty
        (fun a' : AU => G.projOp D_L g u a' ^ 2)
      exact ⟨a, ha.symm⟩
  choose σ hσ using hσ_ex
  rw [← hgn, norm2Inf_sq, norm2InfSq]
  have hsum_eq : ∑ u : U, univ.sup' univ_nonempty (fun a' => G.projOp D_L g u a' ^ 2) =
      (G.assignMatrix D_L σ *ᵥ g) ⬝ᵥ (G.assignMatrix D_L σ *ᵥ g) := by
    unfold dotProduct; refine Finset.sum_congr rfl fun u _ => by
      rw [← hσ u, G.assignMatrix_mulVec D_L σ g u, sq]
  rw [hsum_eq, ← dotProduct_mulVec_transpose_mul]
  have hray := dotProduct_mulVec_le_maxEigenvalue
    (transpose_mul_isHermitian (G.assignMatrix D_L σ)) g
  rw [hdot, maxEigenvalue_transpose_mul_eq] at hray
  calc (g ⬝ᵥ (((G.assignMatrix D_L σ)ᵀ * G.assignMatrix D_L σ) *ᵥ g)) / Fintype.card U
      ≤ maxEigenvalue (mul_transpose_isHermitian (G.assignMatrix D_L σ)) *
          Fintype.card V / Fintype.card U :=
        div_le_div_of_nonneg_right hray hUpos.le
    _ = ((Fintype.card V : ℝ) / Fintype.card U) *
          maxEigenvalue (mul_transpose_isHermitian (G.assignMatrix D_L σ)) := by ring
    _ ≤ _ := Finset.le_sup' (f := fun τ : U → AU =>
        ((Fintype.card V : ℝ) / (Fintype.card U : ℝ)) *
          maxEigenvalue (mul_transpose_isHermitian (G.assignMatrix D_L τ))) (mem_univ σ)

end Norms

/-! ### Exact tensor-product multiplicativity -/

section Multiplicativity

private theorem projOp_tensor_apply
    {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype E₁] [Fintype E₂] [DecidableEq U₁] [DecidableEq U₂]
    (G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁) (G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂)
    (DL₁ DL₂ : ℕ) (g : (V₁ × V₂) × (AV₁ × AV₂) → ℝ)
    (u₁ : U₁) (u₂ : U₂) (a₁ : AU₁) (a₂ : AU₂) :
    (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) (a₁, a₂) =
      (∑ e₂ ∈ univ.filter (fun e₂ : E₂ => G₂.src e₂ = u₂),
        (∑ e₁ ∈ univ.filter (fun e₁ : E₁ => G₁.src e₁ = u₁),
          g ((G₁.dst e₁, G₂.dst e₂), (G₁.proj e₁ a₁, G₂.proj e₂ a₂))) / (DL₁ : ℝ)) /
        (DL₂ : ℝ) := by
  unfold projOp
  have hfilt : (univ.filter fun e : E₁ × E₂ => (G₁.tensor G₂).src e = (u₁, u₂)) =
      (univ.filter fun e₁ : E₁ => G₁.src e₁ = u₁) ×ˢ
        (univ.filter fun e₂ : E₂ => G₂.src e₂ = u₂) := by
    ext ⟨e₁, e₂⟩
    simp only [ProjectionGame.tensor, mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
  rw [hfilt, Finset.sum_product_right, ← Finset.sum_div, div_div, Nat.cast_mul, mul_comm (DL₁ : ℝ)]
  rfl

private theorem sum_norm22Sq_slices {V₁ AV₁ V₂ AV₂ : Type*}
    [Fintype V₁] [Fintype AV₁] [Fintype V₂] [Fintype AV₂] [Nonempty V₁] [Nonempty V₂]
    (g : (V₁ × V₂) × (AV₁ × AV₂) → ℝ) :
    ∑ v₂ : V₂, ∑ b₂ : AV₂, norm22Sq (fun p : V₁ × AV₁ => g ((p.1, v₂), (p.2, b₂))) =
      (Fintype.card V₂ : ℝ) * norm22Sq g := by
  have hV₁ : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV₂ : (Fintype.card V₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold norm22Sq
  rw [Fintype.card_prod, Nat.cast_mul]
  have hre : ∑ v₂ : V₂, ∑ b₂ : AV₂, ∑ v₁ : V₁, ∑ b₁ : AV₁, g ((v₁, v₂), (b₁, b₂)) ^ 2 =
      ∑ v : V₁ × V₂, ∑ b : AV₁ × AV₂, g (v, b) ^ 2 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    calc ∑ v₂ : V₂, ∑ b₂ : AV₂, ∑ v₁ : V₁, ∑ b₁ : AV₁, g ((v₁, v₂), (b₁, b₂)) ^ 2
        = ∑ v₂ : V₂, ∑ v₁ : V₁, ∑ b₂ : AV₂, ∑ b₁ : AV₁, g ((v₁, v₂), (b₁, b₂)) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v₁ : V₁, ∑ v₂ : V₂, ∑ b₂ : AV₂, ∑ b₁ : AV₁, g ((v₁, v₂), (b₁, b₂)) ^ 2 :=
          Finset.sum_comm
      _ = ∑ v₁ : V₁, ∑ v₂ : V₂, ∑ b₁ : AV₁, ∑ b₂ : AV₂, g ((v₁, v₂), (b₁, b₂)) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hdiv : ∑ v₂ : V₂, ∑ b₂ : AV₂,
      (∑ v₁ : V₁, ∑ b₁ : AV₁, g ((v₁, v₂), (b₁, b₂)) ^ 2) / (Fintype.card V₁ : ℝ) =
      (∑ v₂ : V₂, ∑ b₂ : AV₂, ∑ v₁ : V₁, ∑ b₁ : AV₁, g ((v₁, v₂), (b₁, b₂)) ^ 2) /
        (Fintype.card V₁ : ℝ) := by simp_rw [← Finset.sum_div]
  rw [hdiv, hre]; field_simp [hV₁, hV₂]

private theorem norm2InfSq_tensor_interleave
    {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype U₁] [Fintype E₁] [Fintype AU₁]
    [Fintype U₂] [Fintype V₂] [Fintype E₂] [Fintype AU₂] [Fintype AV₂]
    [DecidableEq U₁] [DecidableEq U₂] [DecidableEq V₂]
    [Nonempty U₁] [Nonempty U₂] [Nonempty V₂] [Nonempty AU₁] [Nonempty AU₂]
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    {DL₁ DL₂ DR₂ : ℕ} (h₂ : G₂.BiRegular DL₂ DR₂)
    {g : (V₁ × V₂) × (AV₁ × AV₂) → ℝ} (hg0 : ∀ p, 0 ≤ g p) :
    let H : U₁ → V₂ × AV₂ → ℝ := fun u₁ q =>
      univ.sup' univ_nonempty fun a₁ : AU₁ =>
        G₁.projOp DL₁ (fun p => g ((p.1, q.1), (p.2, q.2))) u₁ a₁
    norm2InfSq ((G₁.tensor G₂).projOp (DL₁ * DL₂) g) ≤
      G₂.twoToTwoInfNorm DL₂ ^ 2 *
        ((∑ v₂ : V₂, ∑ b₂ : AV₂,
          (∑ u₁ : U₁, H u₁ (v₂, b₂) ^ 2) / Fintype.card U₁) / Fintype.card V₂) := by
  intro H
  have hU₁ : (0 : ℝ) < Fintype.card U₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hU₂ : (0 : ℝ) < Fintype.card U₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hH0 : ∀ u₁ q, 0 ≤ H u₁ q := fun u₁ q => by
    obtain ⟨a₁⟩ := ‹Nonempty AU₁›
    exact (G₁.projOp_nonneg DL₁ (fun _ => hg0 _) u₁ a₁).trans (Finset.le_sup' _ (mem_univ a₁))
  have hpt : ∀ u₁ u₂ a₁ a₂,
      (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) (a₁, a₂) ≤ G₂.projOp DL₂ (H u₁) u₂ a₂ :=
    fun u₁ u₂ a₁ a₂ => by
      rw [projOp_tensor_apply]; unfold projOp
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun e₂ _ =>
        Finset.le_sup' (f := fun a₁' =>
          G₁.projOp DL₁ (fun p => g ((p.1, G₂.dst e₂), (p.2, G₂.proj e₂ a₂))) u₁ a₁')
          (mem_univ a₁)) (Nat.cast_nonneg _)
  have hinner : ∀ u₁ : U₁,
      (∑ u₂ : U₂, univ.sup' univ_nonempty fun a : AU₁ × AU₂ =>
        (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) a ^ 2) / Fintype.card U₂ ≤
        G₂.twoToTwoInfNorm DL₂ ^ 2 * norm22Sq (H u₁) := fun u₁ => by
    have hs1 : (∑ u₂ : U₂, univ.sup' univ_nonempty fun a : AU₁ × AU₂ =>
          (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) a ^ 2) / Fintype.card U₂ ≤
        norm2InfSq (G₂.projOp DL₂ (H u₁)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun u₂ _ =>
        Finset.sup'_le _ _ fun ⟨a₁, a₂⟩ _ =>
          (pow_le_pow_left₀ ((G₁.tensor G₂).projOp_nonneg (DL₁ * DL₂) hg0 _ _)
            (hpt u₁ u₂ a₁ a₂) 2).trans
            (Finset.le_sup' (fun a => G₂.projOp DL₂ (H u₁) u₂ a ^ 2) (mem_univ a₂))) hU₂.le
    have hs2 := pow_le_pow_left₀ (norm2Inf_nonneg _) (G₂.norm2Inf_projOp_le h₂ (hH0 u₁)) 2
    rw [norm2Inf_sq, mul_pow, norm22_sq] at hs2
    exact hs1.trans hs2
  unfold norm2InfSq
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← div_div]
  calc (∑ u₁ : U₁, ∑ u₂ : U₂, univ.sup' univ_nonempty fun a =>
          (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) a ^ 2) /
        (Fintype.card U₁ : ℝ) / (Fintype.card U₂ : ℝ)
      = (∑ u₁ : U₁, (∑ u₂ : U₂, univ.sup' univ_nonempty fun a =>
          (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) a ^ 2) / Fintype.card U₂) /
          Fintype.card U₁ := by rw [← Finset.sum_div, div_right_comm]
    _ ≤ (∑ u₁ : U₁, G₂.twoToTwoInfNorm DL₂ ^ 2 * norm22Sq (H u₁)) / Fintype.card U₁ :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun u₁ _ => hinner u₁) hU₁.le
    _ = G₂.twoToTwoInfNorm DL₂ ^ 2 *
        ((∑ u₁ : U₁, ∑ v₂ : V₂, ∑ b₂ : AV₂, H u₁ (v₂, b₂) ^ 2) /
          (Fintype.card V₂ : ℝ) / (Fintype.card U₁ : ℝ)) := by
        unfold norm22Sq; rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
    _ = _ := by
        congr 1; rw [Finset.sum_comm]
        have hswap : ∀ v₂ : V₂, ∑ u₁ : U₁, ∑ b₂ : AV₂, H u₁ (v₂, b₂) ^ 2 =
            ∑ b₂ : AV₂, ∑ u₁ : U₁, H u₁ (v₂, b₂) ^ 2 := fun _ => Finset.sum_comm
        simp_rw [hswap, div_right_comm, ← Finset.sum_div]

/-- Upper bound `‖G₁ ⊗ G₂‖_{2 → (2, ∞)} ≤ ‖G₁‖_{2 → (2, ∞)} · ‖G₂‖_{2 → (2, ∞)}`. -/
theorem twoToTwoInfNorm_tensor_le
    {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype U₁] [Fintype V₁] [Fintype E₁] [Fintype AU₁] [Fintype AV₁]
    [Fintype U₂] [Fintype V₂] [Fintype E₂] [Fintype AU₂] [Fintype AV₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    [Nonempty U₁] [Nonempty V₁] [Nonempty AU₁] [Nonempty AV₁]
    [Nonempty U₂] [Nonempty V₂] [Nonempty AU₂] [Nonempty AV₂]
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    {DL₁ DR₁ DL₂ DR₂ : ℕ} (h₁ : G₁.BiRegular DL₁ DR₁) (h₂ : G₂.BiRegular DL₂ DR₂) :
    (G₁.tensor G₂).twoToTwoInfNorm (DL₁ * DL₂) ≤
      G₁.twoToTwoInfNorm DL₁ * G₂.twoToTwoInfNorm DL₂ := by
  have hV₂ : (0 : ℝ) < Fintype.card V₂ := Nat.cast_pos.mpr Fintype.card_pos
  refine csSup_le ((G₁.tensor G₂).twoToTwoInfNorm_set_nonempty (DL₁ * DL₂)) ?_
  rintro r ⟨g, hg0, hg1, rfl⟩
  let gslice : V₂ × AV₂ → V₁ × AV₁ → ℝ := fun q p => g ((p.1, q.1), (p.2, q.2))
  let H : U₁ → V₂ × AV₂ → ℝ := fun u₁ q =>
    univ.sup' univ_nonempty fun a₁ : AU₁ => G₁.projOp DL₁ (gslice q) u₁ a₁
  have houter := norm2InfSq_tensor_interleave (G₁ := G₁) (DL₁ := DL₁) h₂ hg0
  have hslice_le : ∀ v₂ b₂,
      (∑ u₁ : U₁, H u₁ (v₂, b₂) ^ 2) / Fintype.card U₁ ≤
        G₁.twoToTwoInfNorm DL₁ ^ 2 * norm22Sq (gslice (v₂, b₂)) := fun v₂ b₂ => by
    have heq : (∑ u₁ : U₁, H u₁ (v₂, b₂) ^ 2) / Fintype.card U₁ =
        norm2InfSq (G₁.projOp DL₁ (gslice (v₂, b₂))) := by
      unfold norm2InfSq H; congr 1
      exact Finset.sum_congr rfl fun u₁ _ =>
        (sup'_sq_eq_sq_sup' fun a₁ => G₁.projOp_nonneg DL₁ (fun _ => hg0 _) u₁ a₁).symm
    rw [heq]
    have h1 := pow_le_pow_left₀ (norm2Inf_nonneg (G₁.projOp DL₁ (gslice (v₂, b₂))))
      (norm2Inf_projOp_le h₁ (g := gslice (v₂, b₂)) fun _ => hg0 _) 2
    rwa [norm2Inf_sq, mul_pow, norm22_sq] at h1
  have hsum_slice : (∑ v₂ : V₂, ∑ b₂ : AV₂, (∑ u₁ : U₁, H u₁ (v₂, b₂) ^ 2) /
      Fintype.card U₁) / Fintype.card V₂ ≤ G₁.twoToTwoInfNorm DL₁ ^ 2 * norm22Sq g := by
    rw [div_le_iff₀ hV₂, show G₁.twoToTwoInfNorm DL₁ ^ 2 * norm22Sq g * (Fintype.card V₂ : ℝ) =
      G₁.twoToTwoInfNorm DL₁ ^ 2 * ((Fintype.card V₂ : ℝ) * norm22Sq g) by ring,
      ← sum_norm22Sq_slices g, Finset.mul_sum]
    exact Finset.sum_le_sum fun v₂ _ => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b₂ _ => hslice_le v₂ b₂
  have hsq : norm2InfSq ((G₁.tensor G₂).projOp (DL₁ * DL₂) g) ≤
      (G₁.twoToTwoInfNorm DL₁ * G₂.twoToTwoInfNorm DL₂) ^ 2 := by
    have hg1sq : norm22Sq g = 1 := by rw [← norm22_sq, hg1, one_pow]
    have hprod := houter.trans (mul_le_mul_of_nonneg_left hsum_slice (sq_nonneg _))
    rw [hg1sq, mul_one] at hprod
    linarith [show G₂.twoToTwoInfNorm DL₂ ^ 2 * G₁.twoToTwoInfNorm DL₁ ^ 2 =
      (G₁.twoToTwoInfNorm DL₁ * G₂.twoToTwoInfNorm DL₂) ^ 2 by ring]
  have hnn := mul_nonneg (twoToTwoInfNorm_nonneg h₁) (twoToTwoInfNorm_nonneg h₂)
  exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hnn])

private theorem norm22Sq_prod_fun {V₁ AV₁ V₂ AV₂ : Type*}
    [Fintype V₁] [Fintype AV₁] [Fintype V₂] [Fintype AV₂]
    (g₁ : V₁ × AV₁ → ℝ) (g₂ : V₂ × AV₂ → ℝ) :
    norm22Sq (fun p : (V₁ × V₂) × (AV₁ × AV₂) => g₁ (p.1.1, p.2.1) * g₂ (p.1.2, p.2.2)) =
      norm22Sq g₁ * norm22Sq g₂ := by
  unfold norm22Sq
  rw [Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  congr 1; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_pow]
  calc ∑ v₁ : V₁, ∑ v₂ : V₂, ∑ b₁ : AV₁, ∑ b₂ : AV₂, g₁ (v₁, b₁) ^ 2 * g₂ (v₂, b₂) ^ 2
      = ∑ v₁ : V₁, ∑ v₂ : V₂,
          (∑ b₁ : AV₁, g₁ (v₁, b₁) ^ 2) * (∑ b₂ : AV₂, g₂ (v₂, b₂) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          (Finset.sum_mul_sum _ _ _ _).symm
    _ = (∑ v₁ : V₁, ∑ b₁ : AV₁, g₁ (v₁, b₁) ^ 2) *
          (∑ v₂ : V₂, ∑ b₂ : AV₂, g₂ (v₂, b₂) ^ 2) := (Finset.sum_mul_sum _ _ _ _).symm

/-- Exact multiplicativity of the `2 → (2, ∞)` norm under tensor product. -/
theorem twoToTwoInfNorm_tensor
    {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype U₁] [Fintype V₁] [Fintype E₁] [Fintype AU₁] [Fintype AV₁]
    [Fintype U₂] [Fintype V₂] [Fintype E₂] [Fintype AU₂] [Fintype AV₂]
    [DecidableEq U₁] [DecidableEq V₁] [DecidableEq U₂] [DecidableEq V₂]
    [Nonempty U₁] [Nonempty V₁] [Nonempty AU₁] [Nonempty AV₁]
    [Nonempty U₂] [Nonempty V₂] [Nonempty AU₂] [Nonempty AV₂]
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    {DL₁ DR₁ DL₂ DR₂ : ℕ} (h₁ : G₁.BiRegular DL₁ DR₁) (h₂ : G₂.BiRegular DL₂ DR₂) :
    (G₁.tensor G₂).twoToTwoInfNorm (DL₁ * DL₂) =
      G₁.twoToTwoInfNorm DL₁ * G₂.twoToTwoInfNorm DL₂ := by
  refine le_antisymm (twoToTwoInfNorm_tensor_le h₁ h₂) ?_
  obtain ⟨g₁, hg₁0, hg₁1, hg₁n⟩ := G₁.exists_maximizer_twoToTwoInfNorm h₁
  obtain ⟨g₂, hg₂0, hg₂1, hg₂n⟩ := G₂.exists_maximizer_twoToTwoInfNorm h₂
  let g : (V₁ × V₂) × (AV₁ × AV₂) → ℝ := fun p => g₁ (p.1.1, p.2.1) * g₂ (p.1.2, p.2.2)
  have hg1 : norm22 g = 1 := by
    unfold norm22
    rw [norm22Sq_prod_fun, ← norm22_sq g₁, ← norm22_sq g₂, hg₁1, hg₂1, one_pow, mul_one,
      Real.sqrt_one]
  have hfac : ∀ u₁ u₂ a₁ a₂,
      (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) (a₁, a₂) =
        G₁.projOp DL₁ g₁ u₁ a₁ * G₂.projOp DL₂ g₂ u₂ a₂ := fun u₁ u₂ a₁ a₂ => by
    rw [projOp_tensor_apply]; unfold projOp g
    have hin : ∀ e₂ : E₂,
        (∑ e₁ ∈ univ.filter (fun e₁ : E₁ => G₁.src e₁ = u₁),
          g₁ (G₁.dst e₁, G₁.proj e₁ a₁) * g₂ (G₂.dst e₂, G₂.proj e₂ a₂)) / DL₁ =
          ((∑ e₁ ∈ univ.filter (fun e₁ : E₁ => G₁.src e₁ = u₁),
            g₁ (G₁.dst e₁, G₁.proj e₁ a₁)) / DL₁) * g₂ (G₂.dst e₂, G₂.proj e₂ a₂) := fun _ => by
      rw [← Finset.sum_mul, div_mul_eq_mul_div]
    rw [Finset.sum_congr rfl fun e₂ _ => hin e₂, ← Finset.mul_sum, mul_div_assoc]
  have hnorm_eq : norm2Inf ((G₁.tensor G₂).projOp (DL₁ * DL₂) g) =
      norm2Inf (G₁.projOp DL₁ g₁) * norm2Inf (G₂.projOp DL₂ g₂) := by
    unfold norm2Inf; rw [← Real.sqrt_mul (norm2InfSq_nonneg _)]; congr 1
    unfold norm2InfSq; rw [Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]; congr 1
    rw [Fintype.sum_prod_type]
    have hsup : ∀ u₁ u₂,
        (univ.sup' univ_nonempty fun a : AU₁ × AU₂ =>
          (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) a ^ 2) =
          (univ.sup' univ_nonempty fun a₁ : AU₁ => G₁.projOp DL₁ g₁ u₁ a₁ ^ 2) *
            (univ.sup' univ_nonempty fun a₂ : AU₂ => G₂.projOp DL₂ g₂ u₂ a₂ ^ 2) :=
      fun u₁ u₂ => le_antisymm
        (Finset.sup'_le _ _ fun ⟨a₁, a₂⟩ _ => by
          rw [hfac u₁ u₂ a₁ a₂, mul_pow]
          exact mul_le_mul
            (Finset.le_sup' (fun a₁ => G₁.projOp DL₁ g₁ u₁ a₁ ^ 2) (mem_univ a₁))
            (Finset.le_sup' (fun a₂ => G₂.projOp DL₂ g₂ u₂ a₂ ^ 2) (mem_univ a₂))
            (sq_nonneg _)
            ((sq_nonneg _).trans
              (Finset.le_sup' (fun a₁ => G₁.projOp DL₁ g₁ u₁ a₁ ^ 2) (mem_univ a₁))))
        (by
          obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_sup' univ_nonempty
            (fun a₁ : AU₁ => G₁.projOp DL₁ g₁ u₁ a₁ ^ 2)
          obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_sup' univ_nonempty
            (fun a₂ : AU₂ => G₂.projOp DL₂ g₂ u₂ a₂ ^ 2)
          rw [ha₁, ha₂, ← mul_pow, ← hfac u₁ u₂ a₁ a₂]
          exact Finset.le_sup'
            (fun a : AU₁ × AU₂ => (G₁.tensor G₂).projOp (DL₁ * DL₂) g (u₁, u₂) a ^ 2)
            (mem_univ (a₁, a₂)))
    rw [Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => hsup u₁ u₂]
    exact (Finset.sum_mul_sum _ _ _ _).symm
  rw [← hg₁n, ← hg₂n, ← hnorm_eq]
  exact le_csSup (twoToTwoInfNorm_set_bddAbove (h₁.tensor h₂))
    ⟨g, fun p => mul_nonneg (hg₁0 _) (hg₂0 _), hg1, rfl⟩

/-- Isomorphism between projection games (bijections commuting with `src`, `dst`, `proj`). -/
structure Iso {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    (G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁)
    (G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂) where
  /-- Left vertex equivalence. -/
  equivU : U₁ ≃ U₂
  /-- Right vertex equivalence. -/
  equivV : V₁ ≃ V₂
  /-- Edge equivalence. -/
  equivE : E₁ ≃ E₂
  /-- Left alphabet equivalence. -/
  equivAU : AU₁ ≃ AU₂
  /-- Right alphabet equivalence. -/
  equivAV : AV₁ ≃ AV₂
  /-- Preservation of `src`. -/
  map_src : ∀ e, G₂.src (equivE e) = equivU (G₁.src e)
  /-- Preservation of `dst`. -/
  map_dst : ∀ e, G₂.dst (equivE e) = equivV (G₁.dst e)
  /-- Preservation of `proj`. -/
  map_proj : ∀ e a, G₂.proj (equivE e) (equivAU a) = equivAV (G₁.proj e a)

/-- Inverse of a projection-game isomorphism. -/
def Iso.symm {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    (φ : Iso G₁ G₂) : Iso G₂ G₁ where
  equivU := φ.equivU.symm
  equivV := φ.equivV.symm
  equivE := φ.equivE.symm
  equivAU := φ.equivAU.symm
  equivAV := φ.equivAV.symm
  map_src e := by
    have h := φ.map_src (φ.equivE.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact (φ.equivU.eq_symm_apply).mpr h.symm
  map_dst e := by
    have h := φ.map_dst (φ.equivE.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact (φ.equivV.eq_symm_apply).mpr h.symm
  map_proj e a := by
    have h := φ.map_proj (φ.equivE.symm e) (φ.equivAU.symm a)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact (φ.equivAV.eq_symm_apply).mpr h.symm

private theorem twoToTwoInfNorm_set_subset_of_iso
    {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype U₁] [Fintype V₁] [Fintype E₁] [Fintype AU₁] [Fintype AV₁]
    [Fintype U₂] [Fintype V₂] [Fintype E₂] [Fintype AU₂] [Fintype AV₂]
    [DecidableEq U₁] [DecidableEq U₂] [Nonempty AU₁] [Nonempty AU₂]
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    (φ : Iso G₁ G₂) (D_L : ℕ) {r : ℝ}
    (hr : ∃ g : V₂ × AV₂ → ℝ, (∀ p, 0 ≤ g p) ∧ norm22 g = 1 ∧
      r = norm2Inf (G₂.projOp D_L g)) :
    ∃ g' : V₁ × AV₁ → ℝ, (∀ p, 0 ≤ g' p) ∧ norm22 g' = 1 ∧
      r = norm2Inf (G₁.projOp D_L g') := by
  obtain ⟨g, hg0, hg1, rfl⟩ := hr
  let g' : V₁ × AV₁ → ℝ := fun p => g (φ.equivV p.1, φ.equivAV p.2)
  have h22 : norm22Sq g' = norm22Sq g := by
    unfold norm22Sq g'
    rw [Fintype.card_congr φ.equivV]; congr 1
    exact Fintype.sum_equiv φ.equivV _ _ fun _ =>
      Fintype.sum_equiv φ.equivAV _ _ fun _ => rfl
  have hop : ∀ u₁ a₁, G₁.projOp D_L g' u₁ a₁ =
      G₂.projOp D_L g (φ.equivU u₁) (φ.equivAU a₁) := fun u₁ a₁ => by
    unfold projOp g'; congr 1
    refine Finset.sum_bij (fun e₁ _ => φ.equivE e₁) ?_ (fun _ _ _ _ h => φ.equivE.injective h)
      ?_ (fun e₁ _ => by rw [φ.map_dst, φ.map_proj])
    · intro e₁ he₁; exact mem_filter.mpr ⟨mem_univ _, by rw [φ.map_src, (mem_filter.mp he₁).2]⟩
    · intro e₂ he₂
      refine ⟨φ.equivE.symm e₂, mem_filter.mpr ⟨mem_univ _, ?_⟩, φ.equivE.apply_symm_apply e₂⟩
      have h := φ.map_src (φ.equivE.symm e₂)
      rw [Equiv.apply_symm_apply, (mem_filter.mp he₂).2] at h
      exact φ.equivU.injective h.symm
  have hinf : norm2InfSq (G₁.projOp D_L g') = norm2InfSq (G₂.projOp D_L g) := by
    unfold norm2InfSq; rw [Fintype.card_congr φ.equivU]; congr 1
    refine Fintype.sum_equiv φ.equivU _ _ fun u₁ => le_antisymm
      (Finset.sup'_le _ _ fun a₁ _ => by
        rw [hop u₁ a₁]
        exact Finset.le_sup' (f := fun a₂ => G₂.projOp D_L g (φ.equivU u₁) a₂ ^ 2)
          (mem_univ (φ.equivAU a₁)))
      (Finset.sup'_le _ _ fun a₂ _ => by
        have h := hop u₁ (φ.equivAU.symm a₂)
        rw [Equiv.apply_symm_apply] at h; rw [← h]
        exact Finset.le_sup' (f := fun a₁ => G₁.projOp D_L g' u₁ a₁ ^ 2)
          (mem_univ (φ.equivAU.symm a₂)))
  exact ⟨g', fun _ => hg0 _, by unfold norm22 at hg1 ⊢; rwa [h22],
    by unfold norm2Inf; rw [hinf]⟩

private theorem twoToTwoInfNorm_congr
    {U₁ V₁ E₁ AU₁ AV₁ U₂ V₂ E₂ AU₂ AV₂ : Type*}
    [Fintype U₁] [Fintype V₁] [Fintype E₁] [Fintype AU₁] [Fintype AV₁]
    [Fintype U₂] [Fintype V₂] [Fintype E₂] [Fintype AU₂] [Fintype AV₂]
    [DecidableEq U₁] [DecidableEq U₂] [Nonempty AU₁] [Nonempty AU₂]
    {G₁ : ProjectionGame U₁ V₁ E₁ AU₁ AV₁} {G₂ : ProjectionGame U₂ V₂ E₂ AU₂ AV₂}
    (φ : Iso G₁ G₂) (D_L : ℕ) :
    G₁.twoToTwoInfNorm D_L = G₂.twoToTwoInfNorm D_L := by
  unfold twoToTwoInfNorm
  congr 1; ext r
  exact ⟨twoToTwoInfNorm_set_subset_of_iso φ.symm D_L,
    twoToTwoInfNorm_set_subset_of_iso φ D_L⟩

private def powSuccIso {U V E AU AV : Type*} (G : ProjectionGame U V E AU AV) (r : ℕ) :
    Iso (G.pow (r + 1)) (G.tensor (G.pow r)) where
  equivU := Fin.consEquiv (fun _ : Fin (r + 1) => U) |>.symm
  equivV := Fin.consEquiv (fun _ : Fin (r + 1) => V) |>.symm
  equivE := Fin.consEquiv (fun _ : Fin (r + 1) => E) |>.symm
  equivAU := Fin.consEquiv (fun _ : Fin (r + 1) => AU) |>.symm
  equivAV := Fin.consEquiv (fun _ : Fin (r + 1) => AV) |>.symm
  map_src e := by ext <;> rfl
  map_dst e := by ext <;> rfl
  map_proj e a := by ext <;> rfl

/-- Exact power law `‖G^{\otimes r}‖_{2 → (2, ∞)} = ‖G‖_{2 → (2, ∞)} ^ r` for all `r : ℕ`. -/
theorem twoToTwoInfNorm_pow {U V E AU AV : Type*}
    [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V]
    [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) (r : ℕ) :
    (G.pow r).twoToTwoInfNorm (D_L ^ r) = G.twoToTwoInfNorm D_L ^ r := by
  classical
  induction r with
  | zero =>
    rw [pow_zero, pow_zero]
    have heq : (G.pow 0).twoToTwoInfNorm 1 = 1 := by
      refine le_antisymm (twoToTwoInfNorm_le_one (hreg.pow 0)) ?_
      have hval1 : (G.pow 0).val = 1 := by
        refine le_antisymm ((G.pow 0).val_le_one) ?_
        have h1 : (G.pow 0).winFrac (fun _ => Fin.elim0) (fun _ => Fin.elim0) = 1 := by
          unfold winFrac
          have hcard : Fintype.card (Fin 0 → E) = 1 := by
            rw [Fintype.card_fun, Fintype.card_fin, pow_zero]
          have hfilt : (univ.filter fun e : Fin 0 → E =>
              (G.pow 0).proj e (Fin.elim0) = Fin.elim0) = univ := by
            ext e
            refine ⟨fun _ => mem_univ e,
              fun _ => mem_filter.mpr ⟨mem_univ e, funext fun i => i.elim0⟩⟩
          rw [hfilt, card_univ, hcard, Nat.cast_one, div_one]
        rw [← h1]; exact (G.pow 0).winFrac_le_val _ _
      rw [← hval1]
      exact val_le_twoToTwoInfNorm (hreg.pow 0)
    exact heq
  | succ r ih =>
    rw [pow_succ', pow_succ', twoToTwoInfNorm_congr (powSuccIso G r) (D_L * D_L ^ r),
      twoToTwoInfNorm_tensor hreg (hreg.pow r), ih]

end Multiplicativity

/-! ### Parallel repetition via spectral-gap decay -/

section ParallelRepetition

theorem secondSingularValue_set_nonempty {U V E AU AV : Type*}
    [Fintype U] [Fintype V] [Fintype E] [DecidableEq U]
    (G : ProjectionGame U V E AU AV) (D_L : ℕ) :
    {r : ℝ | ∃ h : V → ℝ,
      normInner h (fun _ => 1) = 0 ∧ normL2 h ≤ 1 ∧ r = normL2 (G.bipartiteOp D_L h)}.Nonempty := by
  refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
  · unfold normInner; simp only [zero_mul, Finset.sum_const_zero, zero_div]
  · unfold normL2 normL2Sq; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_div, Real.sqrt_zero, zero_le_one]
  · unfold normL2 normL2Sq bipartiteOp
    simp only [Finset.sum_const_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Real.sqrt_zero]

private theorem secondSingularValue_set_bddAbove {U V E AU AV : Type*}
    [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) :
    BddAbove {r : ℝ | ∃ h : V → ℝ,
      normInner h (fun _ => 1) = 0 ∧ normL2 h ≤ 1 ∧ r = normL2 (G.bipartiteOp D_L h)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨h, _, hh, rfl⟩
  exact (Real.sqrt_le_sqrt (normL2Sq_bipartiteOp_le hreg h)).trans hh

private theorem normL2Sq_bipartiteOp_le_mul {U V E AU AV : Type*}
    [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ} (hreg : G.BiRegular D_L D_R) {lam : ℝ}
    (hlam : G.secondSingularValue D_L ≤ lam)
    (h : V → ℝ) (horth : normInner h (fun _ => 1) = 0) :
    normL2Sq (G.bipartiteOp D_L h) ≤ lam ^ 2 * normL2Sq h := by
  have hmul : normL2 (G.bipartiteOp D_L h) ≤ lam * normL2 h :=
    normL2_op_le_of_orth_bound (G.bipartiteOp D_L)
      (fun c f => funext fun u => G.bipartiteOp_smul D_L c f u)
      (fun f hf0 => by
        have hsq : normL2Sq f = 0 := by rw [← normL2_sq, hf0, zero_pow two_ne_zero]
        exact (Real.sqrt_eq_zero_of_nonpos ((normL2Sq_bipartiteOp_le hreg f).trans hsq.le)).le)
      (fun f hfo hfn =>
        (le_csSup (secondSingularValue_set_bddAbove hreg) ⟨f, hfo, hfn.le, rfl⟩).trans hlam)
      h horth
  have hsq := pow_le_pow_left₀ (normL2_nonneg _) hmul 2
  rwa [normL2_sq, mul_pow, normL2_sq] at hsq

private theorem sqrt_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  have hpos : 0 ≤ 1 - x / 2 := by linarith
  rw [← Real.sqrt_sq hpos]
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem normL2_add_le {X : Type*} [Fintype X] [Nonempty X] (f g : X → ℝ) :
    normL2 (fun x => f x + g x) ≤ normL2 f + normL2 g := by
  have hsq : normL2Sq (fun x => f x + g x) ≤ (normL2 f + normL2 g) ^ 2 := by
    have hexp : normL2Sq (fun x => f x + g x) =
        normL2Sq f + 2 * normInner f g + normL2Sq g := by
      rw [← normInner_self, normInner_add_left, normInner_add_right, normInner_add_right,
        normInner_self, normInner_self, normInner_comm g f]
      ring
    rw [hexp, add_sq, normL2_sq, normL2_sq]
    linarith [normInner_le_mul_normL2 f g]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (normL2_nonneg f) (normL2_nonneg g))] at this

private theorem normL2Sq_rowNorm_eq_one {V AV : Type*} [Fintype V] [Fintype AV]
    {g : V × AV → ℝ} (hg1 : norm22 g = 1) :
    normL2Sq (fun v : V => Real.sqrt (∑ b : AV, g (v, b) ^ 2)) = 1 := by
  have heq : normL2Sq (fun v : V => Real.sqrt (∑ b : AV, g (v, b) ^ 2)) = norm22Sq g := by
    unfold normL2Sq norm22Sq
    congr 1; refine Finset.sum_congr rfl fun v _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)
  rw [heq, ← norm22_sq, hg1, one_pow]

private theorem normL2Sq_const_add_orth {X : Type*} [Fintype X] [Nonempty X]
    (μ : ℝ) (f : X → ℝ) (horth : normInner f (fun _ => 1) = 0) :
    normL2Sq (fun x => μ + f x) = μ ^ 2 + normL2Sq f := by
  have ha : normInner (fun _ : X => μ) (fun _ : X => μ) = μ ^ 2 := by
    rw [normInner_self, normL2Sq_const]
  have hb : normInner (fun _ : X => μ) f = 0 := by
    rw [show (fun _ : X => μ) = fun x => μ * (1 : ℝ) by ext; ring,
      normInner_smul_left, normInner_comm, horth, mul_zero]
  have hcomm : normInner f (fun _ : X => μ) = 0 := by rwa [normInner_comm]
  rw [← normInner_self, normInner_add_left, normInner_add_right, normInner_add_right,
    ha, hb, hcomm, normInner_self]; ring

private theorem norm2Inf_case_flat {U V E AU AV : Type*}
    [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
    [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty AU]
    {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ}
    (hreg : G.BiRegular D_L D_R) {g : V × AV → ℝ} (hg0 : ∀ p, 0 ≤ g p) (hg1 : norm22 g = 1)
    {δ lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlam : G.secondSingularValue D_L ≤ lam)
    (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hflat : normInner (fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)) (fun _ => 1) ≤
      1 - δ ^ 2 / 128) :
    norm2Inf (G.projOp D_L g) ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  let w : V → ℝ := fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)
  set μ : ℝ := normInner w (fun _ => 1)
  have hμ0 : 0 ≤ μ := div_nonneg
    (Finset.sum_nonneg fun v _ => mul_nonneg (Real.sqrt_nonneg _) zero_le_one) (Nat.cast_nonneg _)
  have hw_sq : normL2Sq w = 1 := normL2Sq_rowNorm_eq_one hg1
  have hμ1 : μ ≤ 1 := by
    have hcs := normInner_sq_le_mul_normL2Sq w (fun _ => 1)
    rw [hw_sq, normL2Sq_const, one_pow, mul_one] at hcs; nlinarith
  let wPerp : V → ℝ := fun v => w v - μ
  have horth : normInner wPerp (fun _ => 1) = 0 := by
    change normInner (fun v => w v + (-μ)) (fun _ => 1) = 0
    rw [normInner_add_left]
    have h2 : normInner (fun _ : V => -μ) (fun _ => 1) = -μ := by
      unfold normInner
      rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    linarith [h2]
  have hw_decomp : w = fun v => μ + wPerp v := funext fun v => by simp only [wPerp]; ring
  have hwPerp_sq : normL2Sq wPerp = 1 - μ ^ 2 := by
    have h := normL2Sq_const_add_orth μ wPerp horth
    rw [← hw_decomp, hw_sq] at h; linarith
  have hBw_pyth : normL2Sq (G.bipartiteOp D_L w) = μ ^ 2 + normL2Sq (G.bipartiteOp D_L wPerp) := by
    have h1 : G.bipartiteOp D_L w = fun u => μ + G.bipartiteOp D_L wPerp u := funext fun u => by
      rw [hw_decomp, G.bipartiteOp_add, G.bipartiteOp_const hreg]
    rw [h1]
    exact normL2Sq_const_add_orth μ (G.bipartiteOp D_L wPerp)
      (by rw [sum_bipartiteOp_eq hreg, horth])
  have hTg_le : norm2InfSq (G.projOp D_L g) ≤ normL2Sq (G.bipartiteOp D_L w) := by
    unfold norm2InfSq normL2Sq
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ =>
      Finset.sup'_le _ _ fun a _ => pow_le_pow_left₀ (G.projOp_nonneg D_L hg0 u a) ?_ 2)
      (Nat.cast_nonneg _)
    unfold projOp bipartiteOp
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ =>
      (Real.sqrt_sq (hg0 _)).symm.le.trans (Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun b' : AV => g (G.dst e, b') ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ _)))) (Nat.cast_nonneg _)
  have hspec := normL2Sq_bipartiteOp_le_mul hreg hlam wPerp horth
  rw [hwPerp_sq] at hspec
  have hdrop : (1 - lam ^ 2) * (δ ^ 2 / 128) ≤ (1 - lam ^ 2) * (1 - μ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith [hlam0, hlam1])
  have hsq_bound : norm2InfSq (G.projOp D_L g) ≤ 1 - (1 - lam ^ 2) * (δ ^ 2 / 128) := by
    have hlam_id : μ ^ 2 + lam ^ 2 * (1 - μ ^ 2) = 1 - (1 - lam ^ 2) * (1 - μ ^ 2) := by ring
    linarith [hTg_le, hBw_pyth, hspec, hdrop, hlam_id]
  have hx0 : 0 ≤ (1 - lam ^ 2) * (δ ^ 2 / 128) :=
    mul_nonneg (by nlinarith [hlam0, hlam1]) (by positivity)
  have hx1 : (1 - lam ^ 2) * (δ ^ 2 / 128) ≤ 1 :=
    (mul_le_mul (by linarith [sq_nonneg lam]) (by nlinarith [_hδ0, _hδ1])
      (by positivity) zero_le_one).trans_eq (mul_one 1)
  exact (Real.sqrt_le_sqrt hsq_bound).trans ((sqrt_one_sub_le hx0 hx1).trans_eq (by ring))

section ParallelRepMain

variable {U V E AU AV : Type*}
  [Fintype U] [Fintype V] [Fintype E] [Fintype AU] [Fintype AV]
  [DecidableEq U] [DecidableEq V] [DecidableEq AV]
  [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV]

private theorem exists_argmax_indicator_bound {V AV : Type*} [Fintype AV] [DecidableEq AV]
    [Nonempty AV] {p : V × AV → ℝ} (hp0 : ∀ q, 0 ≤ p q)
    (hpnorm : ∀ v : V, ∑ b : AV, p (v, b) ^ 2 ≤ 1) :
    ∃ bstar : V → AV, ∀ v b,
      p (v, b) ≤ 1 / Real.sqrt 2 +
        (1 - 1 / Real.sqrt 2) * (if b = bstar v then (1 : ℝ) else 0) := by
  have hb_ex : ∀ v : V, ∃ b0 : AV, ∀ b : AV, p (v, b) ≤ p (v, b0) := fun v => by
    obtain ⟨b0, _, hb0⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun b : AV => p (v, b))
    exact ⟨b0, fun b => (Finset.le_sup' (fun b => p (v, b)) (mem_univ b)).trans hb0.le⟩
  choose bstar hbstar using hb_ex
  set θ : ℝ := 1 / Real.sqrt 2
  have hθsq : θ ^ 2 = 1 / 2 := by
    simp only [θ, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨bstar, fun v b => ?_⟩
  by_cases h : b = bstar v
  · simp only [h, ↓reduceIte, mul_one, add_sub_cancel]
    have hsq : p (v, bstar v) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun b' : AV => p (v, b') ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ (bstar v))).trans (hpnorm v)
    nlinarith [hp0 (v, bstar v)]
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    have hpair : p (v, b) ^ 2 + p (v, bstar v) ^ 2 ≤ ∑ b' : AV, p (v, b') ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b' : AV => p (v, b') ^ 2)
        (show ({b, bstar v} : Finset AV) ⊆ univ from subset_univ _) fun _ _ _ => sq_nonneg _
      rwa [Finset.sum_pair h] at hsum
    have h2sq : 2 * p (v, b) ^ 2 ≤ 1 := by
      have hle := pow_le_pow_left₀ (hp0 (v, b)) (hbstar v b) 2
      linarith [hpnorm v]
    exact le_of_sq_le_sq (by rw [hθsq]; linarith) (by positivity)

omit [Fintype V] [Fintype AU] [Fintype AV] [Nonempty U] [Nonempty V] [Nonempty AU] [Nonempty AV] in
private theorem avg_projOp_indicator_eq_winFrac {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ}
    (hreg : G.BiRegular D_L D_R) (astar : U → AU) (bstar : V → AV) :
    (∑ u : U, G.projOp D_L (fun q => if q.2 = bstar q.1 then 1 else 0) u (astar u)) /
      (Fintype.card U : ℝ) = G.winFrac astar bstar := by
  have hE : (Fintype.card E : ℝ) = Fintype.card U * D_L := by exact_mod_cast hreg.card_edges_left
  unfold winFrac projOp
  rw [hE, ← Finset.sum_div, div_div, mul_comm (D_L : ℝ)]; congr 1
  trans ∑ u : U, ∑ e ∈ univ.filter (fun e : E => G.src e = u),
      (if G.proj e (astar (G.src e)) = bstar (G.dst e) then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ he => by
      rw [(mem_filter.mp he).2]
  · rw [Finset.sum_fiberwise_of_maps_to (fun e _ => mem_univ (G.src e)), Finset.sum_boole]

omit [Nonempty V] in
private theorem norm2Inf_normalized_unit_le {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ}
    (hreg : G.BiRegular D_L D_R) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hval : G.val ≤ 1 - δ) {p : V × AV → ℝ} (hp0 : ∀ q, 0 ≤ p q)
    (hpnorm : ∀ v : V, ∑ b : AV, p (v, b) ^ 2 ≤ 1) :
    norm2Inf (G.projOp D_L p) ≤ 1 - δ / 4 := by
  obtain ⟨bstar, hple⟩ := exists_argmax_indicator_bound hp0 hpnorm
  set θ : ℝ := 1 / Real.sqrt 2
  have hθsq : θ ^ 2 = 1 / 2 := by simp [θ]
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]; exact Real.one_le_sqrt.mpr (by norm_num)
  let ind : V × AV → ℝ := fun q => if q.2 = bstar q.1 then 1 else 0
  let X : U → ℝ := fun u => univ.sup' univ_nonempty fun a : AU => G.projOp D_L ind u a
  have hX_mem : ∀ u : U, ∃ a0 : AU, G.projOp D_L ind u a0 = X u := fun u => by
    obtain ⟨a0, _, h⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun a => G.projOp D_L ind u a)
    exact ⟨a0, h.symm⟩
  choose astar hastar using hX_mem
  have hL : (0 : ℝ) < D_L := Nat.cast_pos.mpr hreg.leftDeg_pos
  have hX_range : ∀ u : U, 0 ≤ X u ∧ X u ≤ 1 := fun u => by
    rw [← hastar u]; unfold projOp ind
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hL.le,
      (div_le_one hL).mpr ?_⟩
    exact (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq
      (by rw [Finset.sum_const, hreg.left_regular u, nsmul_eq_mul, mul_one])
  have hrowsq : ∀ u : U, (univ.sup' univ_nonempty fun a => G.projOp D_L p u a ^ 2) ≤
      1 / 2 + 1 / 2 * X u := fun u => Finset.sup'_le _ _ fun a _ => by
    have hrow : G.projOp D_L p u a ≤ θ + (1 - θ) * X u := by
      unfold projOp
      calc (∑ e ∈ univ.filter (fun e : E => G.src e = u), p (G.dst e, G.proj e a)) / D_L
          ≤ (∑ e ∈ univ.filter (fun e : E => G.src e = u),
              (θ + (1 - θ) * (if G.proj e a = bstar (G.dst e) then (1 : ℝ) else 0))) / D_L :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hple _ _) hL.le
        _ = θ + (1 - θ) * G.projOp D_L ind u a := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hreg.left_regular u, nsmul_eq_mul,
              ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hL.ne', mul_div_assoc]; rfl
        _ ≤ θ + (1 - θ) * X u := by
            nlinarith [hθ1, Finset.le_sup' (f := fun a' => G.projOp D_L ind u a') (mem_univ a)]
    have h1 := pow_le_pow_left₀ (G.projOp_nonneg D_L hp0 u a) hrow 2
    have hX2 : X u ^ 2 ≤ X u := by nlinarith [hX_range u]
    nlinarith [sq_nonneg (1 - θ), hθsq]
  have hwf_le : (∑ u : U, X u) / Fintype.card U ≤ 1 - δ := by
    rw [Finset.sum_congr rfl fun u _ => (hastar u).symm,
      avg_projOp_indicator_eq_winFrac hreg astar bstar]
    exact (G.winFrac_le_val astar bstar).trans hval
  have hU : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hnsq : norm2InfSq (G.projOp D_L p) ≤ 1 - δ / 2 := by
    unfold norm2InfSq
    calc (∑ u : U, univ.sup' univ_nonempty fun a => G.projOp D_L p u a ^ 2) / Fintype.card U
        ≤ (∑ u : U, (1 / 2 + 1 / 2 * X u)) / Fintype.card U :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hrowsq u) hU.le
      _ = 1 / 2 + 1 / 2 * ((∑ u : U, X u) / Fintype.card U) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hU.ne', mul_div_assoc]
      _ ≤ 1 - δ / 2 := by linarith
  exact (Real.sqrt_le_sqrt hnsq).trans ((sqrt_one_sub_le (by linarith) (by linarith)).trans_eq
    (by ring))

private theorem rowNormalize_spec {V AV : Type*} [Fintype AV]
    {g : V × AV → ℝ} (hg0 : ∀ q, 0 ≤ g q) :
    let w : V → ℝ := fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)
    let p : V × AV → ℝ := fun q => if w q.1 = 0 then 0 else g q / w q.1
    (∀ q, 0 ≤ p q) ∧ (∀ q, g q = w q.1 * p q) ∧
      (∀ v : V, ∑ b : AV, p (v, b) ^ 2 ≤ 1) ∧ (∀ q, p q ≤ 1) := by
  intro w p
  have hp0 : ∀ q, 0 ≤ p q := fun q => by
    by_cases hw : w q.1 = 0
    · simp only [p, hw, ↓reduceIte, le_refl]
    · simp only [p, hw, ↓reduceIte]; exact div_nonneg (hg0 q) (Real.sqrt_nonneg _)
  have hpg : ∀ q, g q = w q.1 * p q := fun q => by
    by_cases hw : w q.1 = 0
    · have hsum0 : ∑ b : AV, g (q.1, b) ^ 2 = 0 := by
        have hsq : w q.1 ^ 2 = ∑ b : AV, g (q.1, b) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg (g (q.1, b)))
        rw [hw, zero_pow two_ne_zero] at hsq; exact hsq.symm
      have hterm0 : g q ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (f := fun b : AV => g (q.1, b) ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ q.2)).trans hsum0.le) (sq_nonneg _)
      simp only [p, hw, ↓reduceIte, mul_zero, sq_eq_zero_iff.mp hterm0]
    · simp only [p, hw, ↓reduceIte, mul_div_cancel₀ _ hw]
  have hpnorm : ∀ v : V, ∑ b : AV, p (v, b) ^ 2 ≤ 1 := fun v => by
    by_cases hw : w v = 0
    · simp only [p, hw, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_le_one]
    · simp only [p, hw, ↓reduceIte, div_pow, ← Finset.sum_div]
      rw [← show w v ^ 2 = ∑ b : AV, g (v, b) ^ 2 from
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_self (pow_ne_zero 2 hw)]
  have hp_le1 : ∀ q, p q ≤ 1 := fun q => by
    have := (Finset.single_le_sum (f := fun b : AV => p (q.1, b) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ q.2)).trans (hpnorm q.1)
    nlinarith [hp0 q]
  exact ⟨hp0, hpg, hpnorm, hp_le1⟩

private theorem norm2Inf_case_near_const {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ}
    (hreg : G.BiRegular D_L D_R) {g : V × AV → ℝ}
    (hg0 : ∀ q, 0 ≤ g q) (hg1 : norm22 g = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hval : G.val ≤ 1 - δ)
    (hnear : 1 - δ ^ 2 / 128 <
      normInner (fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)) (fun _ => 1)) :
    norm2Inf (G.projOp D_L g) ≤ 1 - δ / 8 := by
  let w : V → ℝ := fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)
  let p : V × AV → ℝ := fun q => if w q.1 = 0 then 0 else g q / w q.1
  obtain ⟨hp0, hpg, hpnorm, hp_le1⟩ := rowNormalize_spec hg0
  let err : V → ℝ := fun v => |w v - 1|
  have hpt : ∀ u a, G.projOp D_L g u a ≤ G.projOp D_L p u a + G.bipartiteOp D_L err u :=
    fun u a => by
      unfold projOp bipartiteOp
      rw [← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => ?_) (Nat.cast_nonneg _)
      have hdiff : g (G.dst e, G.proj e a) - p (G.dst e, G.proj e a) =
          (w (G.dst e) - 1) * p (G.dst e, G.proj e a) := by
        rw [hpg (G.dst e, G.proj e a)]; ring
      have habs : (w (G.dst e) - 1) * p (G.dst e, G.proj e a) ≤ err (G.dst e) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hp0 _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (hp_le1 _))
      linarith
  let fg : U → ℝ := fun u => univ.sup' univ_nonempty fun a => G.projOp D_L g u a
  let fp : U → ℝ := fun u => univ.sup' univ_nonempty fun a => G.projOp D_L p u a
  have hfg_eq : normL2 fg = norm2Inf (G.projOp D_L g) := by
    unfold normL2 norm2Inf normL2Sq norm2InfSq fg
    congr 2; exact Finset.sum_congr rfl fun u _ =>
      (sup'_sq_eq_sq_sup' fun a => G.projOp_nonneg D_L hg0 u a).symm
  have hfp_eq : normL2 fp = norm2Inf (G.projOp D_L p) := by
    unfold normL2 norm2Inf normL2Sq norm2InfSq fp
    congr 2; exact Finset.sum_congr rfl fun u _ =>
      (sup'_sq_eq_sq_sup' fun a => G.projOp_nonneg D_L hp0 u a).symm
  have htri : norm2Inf (G.projOp D_L g) ≤
      norm2Inf (G.projOp D_L p) + normL2 (G.bipartiteOp D_L err) := by
    rw [← hfg_eq, ← hfp_eq]
    have hmono : normL2 fg ≤ normL2 (fun u => fp u + G.bipartiteOp D_L err u) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ =>
        pow_le_pow_left₀
          (by obtain ⟨a₀⟩ := ‹Nonempty AU›
              exact (G.projOp_nonneg D_L hg0 u a₀).trans (Finset.le_sup' _ (mem_univ a₀)))
          (Finset.sup'_le _ _ fun a _ => (hpt u a).trans (add_le_add
            (Finset.le_sup' (f := fun a' => G.projOp D_L p u a') (mem_univ a)) le_rfl)) 2)
        (Nat.cast_nonneg _))
    exact hmono.trans (normL2_add_le fp (G.bipartiteOp D_L err))
  have herr_sq : normL2Sq err = 2 * (1 - normInner w (fun _ => 1)) := by
    have hdiff : normL2Sq err = normL2Sq (fun v => w v + (-1 : ℝ)) := by
      unfold normL2Sq err; congr 1
      exact Finset.sum_congr rfl fun v _ => by rw [sq_abs]; ring
    rw [hdiff, ← normInner_self, normInner_add_left, normInner_add_right, normInner_add_right,
      normInner_self, normInner_self, normL2Sq_const, normL2Sq_rowNorm_eq_one hg1,
      normInner_comm (fun _ => -1)]
    have hcross : normInner w (fun _ : V => -1) = -normInner w (fun _ => 1) := by
      rw [normInner_comm, show (fun _ : V => (-1 : ℝ)) = fun _ => (-1) * (1 : ℝ) by ext; ring,
        normInner_smul_left, normInner_comm]; ring
    rw [hcross]; ring
  have herr_le : normL2 (G.bipartiteOp D_L err) ≤ δ / 8 :=
    (Real.sqrt_le_sqrt (normL2Sq_bipartiteOp_le hreg err)).trans
      ((Real.sqrt_le_sqrt (by rw [herr_sq]; linarith : normL2Sq err ≤ (δ / 8) ^ 2)).trans
        (by rw [Real.sqrt_sq (by linarith)]))
  linarith [norm2Inf_normalized_unit_le hreg hδ0 hδ1 hval hp0 hpnorm]

/-- **Analytical decay of `‖G‖_{2 → (2, ∞)}`:**
for a `(D_L, D_R)`-bi-regular projection game `G` with `val(G) ≤ 1 - δ` (`δ ∈ [0, 1]`) and
second singular value `σ₂(B_G) ≤ λ` (`λ ∈ [0, 1]`),
`‖G‖_{2 → (2, ∞)} ≤ 1 - (1 - λ²) δ² / 256`. -/
theorem twoToTwoInfNorm_le_of_val_le {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ}
    (hreg : G.BiRegular D_L D_R) {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hval : G.val ≤ 1 - δ) (hlam : G.secondSingularValue D_L ≤ lam) :
    G.twoToTwoInfNorm D_L ≤ 1 - (1 - lam ^ 2) * δ ^ 2 / 256 := by
  refine csSup_le (G.twoToTwoInfNorm_set_nonempty D_L) ?_
  rintro r ⟨g, hg0, hg1, rfl⟩
  by_cases hflat :
      normInner (fun v => Real.sqrt (∑ b : AV, g (v, b) ^ 2)) (fun _ => 1) ≤ 1 - δ ^ 2 / 128
  · exact norm2Inf_case_flat hreg hg0 hg1 hlam0 hlam1 hlam hδ0 hδ1 hflat
  · have hnear := norm2Inf_case_near_const hreg hg0 hg1 hδ0 hδ1 hval (not_le.mp hflat)
    have hcmp : (1 - lam ^ 2) * δ ^ 2 / 256 ≤ δ / 8 := by
      have h1 : 1 - lam ^ 2 ≤ 1 := by linarith [sq_nonneg lam]
      have h2 : δ ^ 2 ≤ δ := by nlinarith
      nlinarith [sq_nonneg δ, sq_nonneg lam]
    linarith

/-- **Parallel repetition for bi-regular projection games:**
if `val(G) ≤ 1 - δ` (`δ ∈ [0, 1]`) and `σ₂(B_G) ≤ λ` (`λ ∈ [0, 1]`), then for every `r : ℕ`,
`val(G^{\otimes r}) ≤ (1 - (1 - λ²) δ² / 256) ^ r`. -/
theorem val_pow_le_of_val_le {G : ProjectionGame U V E AU AV} {D_L D_R : ℕ}
    (hreg : G.BiRegular D_L D_R) {δ lam : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hval : G.val ≤ 1 - δ) (hlam : G.secondSingularValue D_L ≤ lam) (r : ℕ) :
    (G.pow r).val ≤ (1 - (1 - lam ^ 2) * δ ^ 2 / 256) ^ r := by
  have h1 := val_le_twoToTwoInfNorm (hreg.pow r)
  rw [twoToTwoInfNorm_pow hreg r] at h1
  have hbase := twoToTwoInfNorm_le_of_val_le hreg hδ0 hδ1 hlam0 hlam1 hval hlam
  exact h1.trans (pow_le_pow_left₀ (twoToTwoInfNorm_nonneg hreg) hbase r)

end ParallelRepMain

end ParallelRepetition

end ProjectionGame

end Cslib.PCP
