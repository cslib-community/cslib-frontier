/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/AcyclicStability.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Hurwitz
public import CslibFrontier.Foundations.Analysis.ODE.Interconnection
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Foundations.Analysis.ODE.VariationOfConstants
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Instances.Matrix

/-!
# Acyclic interconnections preserve stability

When stage 1 drives stage 2 and stage 2 cannot act back on stage 1, the state matrix of the
combination is block lower triangular, `[[A₁, 0], [C, A₂]]`, whatever the coupling `C`. Its
characteristic polynomial is the product of those of the blocks
(`Matrix.charpoly_fromBlocks_zero₁₂`), so its spectrum is the union of the blocks' spectra
(`Matrix.spectrum_fromBlocks_zero₁₂`). With
`Matrix.isHurwitz_iff_isExponentiallyStable`, a cascade (`LTISystem.series`) or a parallel
connection (`LTISystem.parallel`) is exponentially stable exactly when both parts are
(`LTISystem.isHurwitz_series_A_iff`, `LTISystem.isExponentiallyStable_series`, and the parallel
forms), for every coupling: each stage is certified once, and no certificate for the composite is
needed.

## Finite acyclic networks

A finite acyclic network of stages is described by its state matrix `A` on the combined state `ι`
and a **stage map** `b : ι → α` into a linear order, a topological order of the network: a state
of stage `b j` may drive a state of stage `b i` only if `b j ≤ b i`. This is exactly
`Matrix.BlockTriangular Aᵀ b`, or `Matrix.BlockTriangular A (toDual ∘ b)` (signals flow down the
order); since the order is arbitrary we state the results for `A.BlockTriangular b` and any linear
order. The linear coupling between stages (the matrices `Bⱼ Kⱼᵢ Cᵢ`, including the paths through
direct feedthroughs) only fills the off-diagonal blocks, and the diagonal blocks
`A.toSquareBlock b a` are the stages' own state matrices. The network is Hurwitz iff every stage
is (`Matrix.BlockTriangular.isHurwitz_iff`): the characteristic polynomial is the product of the
blocks' (`Matrix.BlockTriangular.charpoly`, proved in Mathlib by induction on the stages in the
topological order, splitting off the last stage).

This representation needs no new data structure: every realization of a network of stages with
linear couplings, however it was assembled, has this form, and the hypothesis is a decidable
property of `A` and `b`. Cascades and parallel connections, and their nestings, are the special
case of two blocks.

## Decay rates

If every eigenvalue of `A` has real part below `-α`, then `ẋ = A x` decays at the rate `α`:
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` for some `M` and all trajectories
(`Matrix.exists_norm_le_of_forall_re_lt`), by stability of the shifted matrix `A + α • 1`
(`Matrix.isHurwitz_sub_smul_one_iff`). For a cascade of stages decaying at the rates `α₁` and
`α₂`, every eigenvalue of `Aᵢ` has `re μ ≤ -αᵢ` (`Matrix.re_le_of_forall_norm_le`), so the
cascade decays at **every rate `α < min α₁ α₂`** (`Matrix.BlockTriangular.exists_norm_le` for
networks; for two blocks `LTISystem.exists_norm_le_series` follows from the explicit constant
below).

## Explicit constants

For two blocks the constant is explicit. Write `β = min α₁ α₂` and bound the coupling `K` of the
cascade (`B₂ C₁`) by its Frobenius norm, `∑ i j, K i j ^ 2 ≤ k ^ 2`, which bounds its Euclidean
operator norm and is checked entrywise. By variation of constants
(`ContinuousLinearMap.eqOn_exp_smul_apply_add_integral_Ici`),
`x₂ t = exp (t A₂) x₂ 0 + ∫ s in 0..t, exp ((t - s) A₂) (K x₁ s)`, so

`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k t) exp (-β t) ‖x 0‖`  (`LTISystem.norm_le_series`),

and with `t exp (-β t) ≤ exp (-α t) / (e (β - α))`, for every `α < β`,

`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`
(`LTISystem.norm_le_series_of_lt`).

The rate `β` itself holds only with the factor `t`: for two equal stages the cascade may have a
Jordan block and the trajectory `t exp (-β t)`, which no bound `M exp (-β t)` covers (see the
tests). A parallel connection has no coupling and loses nothing:
`‖x t‖ ≤ max M₁ M₂ exp (-β t) ‖x 0‖` (`LTISystem.norm_le_parallel`,
`LTISystem.exists_norm_le_parallel`).

## Main results

* `Matrix.spectrum_fromBlocks_zero₁₂`, `Matrix.spectrum_fromBlocks_zero₂₁`,
  `Matrix.BlockTriangular.mem_spectrum_iff`: the spectrum of a block triangular matrix.
* `Matrix.isHurwitz_fromBlocks_zero₁₂_iff`, `Matrix.isHurwitz_fromBlocks_zero₂₁_iff`,
  `Matrix.BlockTriangular.isHurwitz_iff`, `Matrix.isHurwitz_submatrix_equiv_iff`.
* `Matrix.isHurwitz_sub_smul_one_iff`, `Matrix.exists_norm_le_of_forall_re_lt`.
* `LTISystem.isHurwitz_series_A_iff`, `LTISystem.isHurwitz_parallel_A_iff`,
  `LTISystem.isHurwitz_reindexState_A_iff`.
* `LTISystem.isExponentiallyStable_series`, `LTISystem.isExponentiallyStable_parallel`.
* `LTISystem.exists_norm_le_series`, `LTISystem.exists_norm_le_parallel`,
  `Matrix.BlockTriangular.exists_norm_le`: the decay rates.
* `Matrix.norm_le_of_fromBlocks_zero₁₂`, `Matrix.norm_le_of_fromBlocks_zero₁₂_of_lt`,
  `Matrix.norm_le_of_fromBlocks_diagonal`, `LTISystem.norm_le_series`,
  `LTISystem.norm_le_series_of_lt`, `LTISystem.norm_le_parallel`: explicit constants, with
  `Matrix.norm_toLp_mulVec_le_of_sum_sq_le` for the coupling.
-/

public section

open Set Matrix

namespace Matrix

/-! ### Spectra of block triangular matrices -/

section Spectrum

variable {K : Type*} [Field K] {m n ι α : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- The spectrum of a block lower triangular matrix is the union of the spectra of its diagonal
blocks. -/
theorem spectrum_fromBlocks_zero₁₂ (A : Matrix m m K) (C : Matrix n m K) (D : Matrix n n K) :
    spectrum K (fromBlocks A 0 C D) = spectrum K A ∪ spectrum K D := by
  ext μ
  simp only [Set.mem_union, mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₁₂,
    Polynomial.root_mul]

/-- The spectrum of a block upper triangular matrix is the union of the spectra of its diagonal
blocks. -/
theorem spectrum_fromBlocks_zero₂₁ (A : Matrix m m K) (B : Matrix m n K) (D : Matrix n n K) :
    spectrum K (fromBlocks A B 0 D) = spectrum K A ∪ spectrum K D := by
  ext μ
  simp only [Set.mem_union, mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₂₁,
    Polynomial.root_mul]

/-- **The spectrum of a block triangular matrix** is the union of the spectra of its diagonal
blocks `A.toSquareBlock b a`. -/
theorem BlockTriangular.mem_spectrum_iff [LinearOrder α] {b : ι → α} {A : Matrix ι ι K}
    (h : A.BlockTriangular b) {μ : K} :
    μ ∈ spectrum K A ↔ ∃ a, μ ∈ spectrum K (A.toSquareBlock b a) := by
  simp only [mem_spectrum_iff_isRoot_charpoly, h.charpoly, Polynomial.isRoot_prod]
  refine ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ?_, ha⟩⟩
  by_contra hmem
  have : IsEmpty {i // b i = a} :=
    ⟨fun i => hmem <| Finset.mem_image.2 ⟨i, Finset.mem_univ _, i.property⟩⟩
  simp [charpoly_isEmpty] at ha

/-- Relabelling the rows and columns of a matrix by the same equivalence preserves the
spectrum. -/
theorem spectrum_submatrix_equiv (A : Matrix m m K) (e : n ≃ m) :
    spectrum K (A.submatrix e e) = spectrum K A := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    show A.submatrix e e = reindex e.symm e.symm A from rfl, charpoly_reindex]

end Spectrum

/-! ### Hurwitz matrices -/

section Hurwitz

variable {m n ι α : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

/-- `μ` is an eigenvalue over `ℂ` of the real block matrix `[[A, 0], [C, D]]` iff it is one of
`A` or of `D`. -/
theorem mem_spectrum_map_fromBlocks_zero₁₂_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) {μ : ℂ} :
    μ ∈ spectrum ℂ ((fromBlocks A 0 C D).map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), spectrum_fromBlocks_zero₁₂, Set.mem_union]

/-- `μ` is an eigenvalue over `ℂ` of the real block matrix `[[A, B], [0, D]]` iff it is one of
`A` or of `D`. -/
theorem mem_spectrum_map_fromBlocks_zero₂₁_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) {μ : ℂ} :
    μ ∈ spectrum ℂ ((fromBlocks A B 0 D).map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), spectrum_fromBlocks_zero₂₁, Set.mem_union]

/-- **A block lower triangular matrix is Hurwitz iff its diagonal blocks are**, whatever the
off-diagonal block. -/
theorem isHurwitz_fromBlocks_zero₁₂_iff {A : Matrix m m ℝ} {C : Matrix n m ℝ}
    {D : Matrix n n ℝ} : (fromBlocks A 0 C D).IsHurwitz ↔ A.IsHurwitz ∧ D.IsHurwitz := by
  simp only [IsHurwitz, mem_spectrum_map_fromBlocks_zero₁₂_iff, or_imp, forall_and]

/-- **A block upper triangular matrix is Hurwitz iff its diagonal blocks are**, whatever the
off-diagonal block. -/
theorem isHurwitz_fromBlocks_zero₂₁_iff {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} : (fromBlocks A B 0 D).IsHurwitz ↔ A.IsHurwitz ∧ D.IsHurwitz := by
  simp only [IsHurwitz, mem_spectrum_map_fromBlocks_zero₂₁_iff, or_imp, forall_and]

/-- Relabelling the state of `ẋ = A x` by an equivalence preserves the Hurwitz property. -/
theorem isHurwitz_submatrix_equiv_iff {A : Matrix m m ℝ} (e : n ≃ m) :
    (A.submatrix e e).IsHurwitz ↔ A.IsHurwitz := by
  simp only [IsHurwitz, ← submatrix_map, spectrum_submatrix_equiv]

/-- `μ` is an eigenvalue over `ℂ` of a real block triangular matrix iff it is one of a diagonal
block. -/
theorem BlockTriangular.mem_spectrum_map_iff [LinearOrder α] {b : ι → α} {A : Matrix ι ι ℝ}
    (h : A.BlockTriangular b) {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      ∃ a, μ ∈ spectrum ℂ ((A.toSquareBlock b a).map (algebraMap ℝ ℂ)) :=
  (h.map (algebraMap ℝ ℂ)).mem_spectrum_iff

/-- **A finite acyclic network is Hurwitz iff every stage is.** If the state matrix is block
triangular for the stage map `b`, a topological order of the stages, it is Hurwitz iff every
diagonal block, the state matrix of one stage, is Hurwitz; the coupling between stages does not
matter. -/
theorem BlockTriangular.isHurwitz_iff [LinearOrder α] {b : ι → α} {A : Matrix ι ι ℝ}
    (h : A.BlockTriangular b) : A.IsHurwitz ↔ ∀ a, (A.toSquareBlock b a).IsHurwitz := by
  simp only [IsHurwitz, h.mem_spectrum_map_iff]
  exact ⟨fun H a μ hμ => H μ ⟨a, hμ⟩, fun H μ ⟨a, hμ⟩ => H a μ hμ⟩

/-- **Shifting the spectrum.** `A - σ • 1` is Hurwitz iff every eigenvalue of `A` over `ℂ` has
real part less than `σ`. -/
theorem isHurwitz_sub_smul_one_iff {A : Matrix n n ℝ} {σ : ℝ} :
    (A - σ • 1).IsHurwitz ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < σ := by
  refine ⟨IsHurwitz.re_lt_of_sub, fun h μ hμ => ?_⟩
  have hA : (A - σ • 1).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + algebraMap ℂ _ (-(σ : ℂ)) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [algebraMap_eq_diagonal, sub_eq_add_neg]
    · simp [algebraMap_eq_diagonal, one_apply_ne hij, hij]
  rw [hA, ← spectrum.add_singleton_eq, Set.add_singleton] at hμ
  obtain ⟨ν, hν, rfl⟩ := hμ
  have := h ν hν
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  linarith

/-- **A spectral bound gives a decay rate.** If every eigenvalue of `A` over `ℂ` has real part
less than `-α`, then `ẋ = A x` decays at the rate `α` in the Euclidean norm: some `M` has
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` for every trajectory on `[0, ∞)` and every `t ≥ 0`. The rate `α`
may have any sign. -/
theorem exists_norm_le_of_forall_re_lt {A : Matrix n n ℝ} {α : ℝ}
    (h : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < -α) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ n,
      (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ := by
  obtain ⟨M, β, hβ, hM⟩ := (isHurwitz_sub_smul_one_iff.2 h).isExponentiallyStable
  refine ⟨|M|, fun x hx t ht => ?_⟩
  have hB : toEuclideanCLM (𝕜 := ℝ) (A - (-α) • 1) =
      toEuclideanCLM (𝕜 := ℝ) A + α • ContinuousLinearMap.id ℝ _ := by
    rw [map_sub, map_smul, map_one]
    ext y : 1
    simp [sub_eq_add_neg]
  -- `y t = exp (α t) x t` is a trajectory of the shifted system.
  have hy : (toEuclideanCLM (𝕜 := ℝ) (A - (-α) • 1)).IsTrajectoryOn
      (fun τ => Real.exp (α * τ) • x τ) (Ici 0) := by
    intro τ hτ
    have he : HasDerivWithinAt (fun τ => Real.exp (α * τ)) (Real.exp (α * τ) * α) (Ici 0) τ := by
      simpa [mul_comm] using
        ((hasDerivAt_id τ).const_mul α).exp.hasDerivWithinAt (s := Ici (0 : ℝ))
    convert he.smul (hx τ hτ) using 1
    rw [hB]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_id', id_eq, map_smul]
    rw [mul_smul, smul_add]
  have h1 := hM _ hy t ht
  simp only [mul_zero, Real.exp_zero, one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at h1
  have hexp : Real.exp (-(β * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : Real.exp (α * t) * ‖x t‖ ≤ |M| * ‖x 0‖ :=
    h1.trans (by
      calc M * Real.exp (-(β * t)) * ‖x 0‖ ≤ |M| * Real.exp (-(β * t)) * ‖x 0‖ := by
            gcongr; exact le_abs_self M
        _ ≤ |M| * 1 * ‖x 0‖ := by gcongr
        _ = |M| * ‖x 0‖ := by ring)
  calc ‖x t‖ = Real.exp (-(α * t)) * (Real.exp (α * t) * ‖x t‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(α * t)) * (|M| * ‖x 0‖) := by gcongr
    _ = |M| * Real.exp (-(α * t)) * ‖x 0‖ := by ring

/-- **The decay rate of a finite acyclic network.** If the state matrix is block triangular for
the stage map `b` and every eigenvalue of every stage has real part less than `-α`, the network
decays at the rate `α`. -/
theorem BlockTriangular.exists_norm_le [LinearOrder α] {b : ι → α} {A : Matrix ι ι ℝ}
    (h : A.BlockTriangular b) {r : ℝ}
    (hr : ∀ a, ∀ μ ∈ spectrum ℂ ((A.toSquareBlock b a).map (algebraMap ℝ ℂ)), μ.re < -r) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ ι,
      (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(r * t)) * ‖x 0‖ :=
  exists_norm_le_of_forall_re_lt fun μ hμ =>
    let ⟨a, ha⟩ := h.mem_spectrum_map_iff.1 hμ
    hr a μ ha

end Hurwitz

/-! ### Explicit decay bounds for two blocks -/

section Explicit

variable {m n n₁ n₂ : Type*} [Fintype m] [Fintype n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
  [DecidableEq n₂]

/-- **A Frobenius bound is a Euclidean gain bound.** If `∑ i j, K i j ^ 2 ≤ k ^ 2` with `0 ≤ k`,
then `‖K v‖ ≤ k ‖v‖` in the Euclidean norms. -/
theorem norm_toLp_mulVec_le_of_sum_sq_le (K : Matrix m n ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ k ^ 2) (v : n → ℝ) :
    ‖WithLp.toLp 2 (K *ᵥ v)‖ ≤ k * ‖WithLp.toLp 2 v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, (K *ᵥ v) i ^ 2 ≤ ∑ i, (∑ j, K i j ^ 2) * ∑ j, v j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, K i j ^ 2) * ∑ j, v j ^ 2 := by rw [Finset.sum_mul]
    _ ≤ k ^ 2 * ∑ j, v j ^ 2 := by gcongr

omit [DecidableEq n₁] [DecidableEq n₂] in
/-- The squared Euclidean norm of a state on `n₁ ⊕ n₂` is the sum of those of its two parts. -/
private theorem norm_toLp_sq_sum (y : n₁ ⊕ n₂ → ℝ) :
    ‖WithLp.toLp 2 y‖ ^ 2 =
      ‖WithLp.toLp 2 (y ∘ Sum.inl)‖ ^ 2 + ‖WithLp.toLp 2 (y ∘ Sum.inr)‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]

omit [DecidableEq n₁] [DecidableEq n₂] in
/-- The two parts of a solution of `ẏ = [[A₁, 0], [K, A₂]] y`: `ẏ₁ = A₁ y₁` and
`ẏ₂ = A₂ y₂ + K y₁`. -/
private theorem hasDerivWithinAt_fromBlocks_zero₁₂ {A₁ : Matrix n₁ n₁ ℝ}
    {K : Matrix n₂ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {y : ℝ → n₁ ⊕ n₂ → ℝ}
    (hy : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt y (fromBlocks A₁ 0 K A₂ *ᵥ y τ) (Ici 0) τ) :
    (∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => y τ ∘ Sum.inl) (A₁ *ᵥ (y τ ∘ Sum.inl))
      (Ici 0) τ) ∧
    ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => y τ ∘ Sum.inr)
      (A₂ *ᵥ (y τ ∘ Sum.inr) + K *ᵥ (y τ ∘ Sum.inl)) (Ici 0) τ :=
  ⟨fun τ hτ => hasDerivWithinAt_pi.2 fun i => by
      simpa [fromBlocks_mulVec] using hasDerivWithinAt_pi.1 (hy τ hτ) (Sum.inl i),
    fun τ hτ => hasDerivWithinAt_pi.2 fun i => by
      simpa [fromBlocks_mulVec, add_comm] using hasDerivWithinAt_pi.1 (hy τ hτ) (Sum.inr i)⟩

/-- `t exp (-β t) ≤ exp (-α t) / (e (β - α))` for `α < β`: from `u ≤ exp (u - 1)` at
`u = (β - α) t`. -/
private theorem mul_exp_neg_le {α β : ℝ} (h : α < β) (t : ℝ) :
    t * Real.exp (-(β * t)) ≤ Real.exp (-(α * t)) / (Real.exp 1 * (β - α)) := by
  rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) (sub_pos.2 h))]
  have h1 := Real.add_one_le_exp ((β - α) * t - 1)
  have h2 : Real.exp ((β - α) * t - 1) * (Real.exp 1 * Real.exp (-(β * t))) =
      Real.exp (-(α * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc t * Real.exp (-(β * t)) * (Real.exp 1 * (β - α)) =
        ((β - α) * t - 1 + 1) * (Real.exp 1 * Real.exp (-(β * t))) := by ring
    _ ≤ Real.exp ((β - α) * t - 1) * (Real.exp 1 * Real.exp (-(β * t))) := by gcongr
    _ = Real.exp (-(α * t)) := h2

/-- **An explicit decay bound for a block lower triangular system.** If `ẋ₁ = A₁ x₁` and
`ẋ₂ = A₂ x₂` decay as `‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, and the coupling `K` has Frobenius norm
at most `k` (`∑ i j, K i j ^ 2 ≤ k ^ 2`), then every trajectory of `[[A₁, 0], [K, A₂]]` has
`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k t) exp (-β t) ‖x 0‖` with `β = min α₁ α₂`.

By variation of constants, `x₂ t = exp (t A₂) x₂ 0 + ∫ s in 0..t, exp ((t - s) A₂) (K x₁ s)`,
and the integrand is at most `M₁ M₂ k exp (-β t) ‖x₁ 0‖`. The factor `t` is needed when
`α₁ = α₂`. -/
theorem norm_le_of_fromBlocks_zero₁₂ {A₁ : Matrix n₁ n₁ ℝ} {K : Matrix n₂ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {M₁ M₂ α₁ α₂ k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    {x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (hx : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := by
  set β := min α₁ α₂
  obtain ⟨y, rfl⟩ : ∃ y : ℝ → n₁ ⊕ n₂ → ℝ, x = fun τ => WithLp.toLp 2 (y τ) :=
    ⟨fun τ => (x τ).ofLp, by funext τ; simp⟩
  have hy := isTrajectoryOn_toEuclideanCLM_iff.1 hx
  obtain ⟨hy₁, hy₂⟩ := hasDerivWithinAt_fromBlocks_zero₁₂ hy
  dsimp only
  set u₀ := ‖WithLp.toLp 2 (y 0 ∘ Sum.inl)‖
  have hd₁ (τ : ℝ) (hτ : 0 ≤ τ) :
      ‖WithLp.toLp 2 (y τ ∘ Sum.inl)‖ ≤ M₁ * Real.exp (-(α₁ * τ)) * u₀ :=
    h₁ (fun τ => WithLp.toLp 2 (y τ ∘ Sum.inl)) (isTrajectoryOn_toEuclideanCLM_iff.2 hy₁) τ hτ
  -- The flow of the second stage.
  set A := toEuclideanCLM (𝕜 := ℝ) A₂
  have hE (τ : ℝ) (hτ : 0 ≤ τ) (v : EuclideanSpace ℝ n₂) :
      ‖NormedSpace.exp (τ • A) v‖ ≤ M₂ * Real.exp (-(α₂ * τ)) * ‖v‖ := by
    simpa using h₂ _ (ContinuousLinearMap.isTrajectoryOn_exp_smul_apply A v _) τ hτ
  -- The second stage is forced by `f = K x₁`.
  set f : ℝ → EuclideanSpace ℝ n₂ := fun τ => WithLp.toLp 2 (K *ᵥ (y τ ∘ Sum.inl))
  have hc : Continuous fun w : n₁ ⊕ n₂ → ℝ => WithLp.toLp 2 (K *ᵥ (w ∘ Sum.inl)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec
      (continuous_pi fun i => continuous_apply (Sum.inl i)))
  have hf : ContinuousOn f (Ici 0) :=
    hc.comp_continuousOn fun τ hτ => (hy τ hτ).continuousWithinAt
  have hx₂ : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => WithLp.toLp 2 (y τ ∘ Sum.inr))
      (A (WithLp.toLp 2 (y τ ∘ Sum.inr)) + f τ) (Ici 0) τ := fun τ hτ => by
    have := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (E := fun _ : n₂ => ℝ) _).comp_hasDerivWithinAt τ
      (hy₂ τ hτ)
    simpa [A, f, toEuclideanCLM_toLp, Function.comp_def] using this
  have hvc := ContinuousLinearMap.eqOn_exp_smul_apply_add_integral_Ici hf hx₂
    (show t ∈ Ici 0 from ht)
  simp only at hvc
  have hint : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (f s)‖ ≤
      M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le ht] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hfs : ‖f s‖ ≤ k * (M₁ * Real.exp (-(α₁ * s)) * u₀) :=
      (norm_toLp_mulVec_le_of_sum_sq_le K hk hK _).trans (by gcongr; exact hd₁ s hs0)
    have hexp : Real.exp (-(α₂ * (t - s))) * Real.exp (-(α₁ * s)) ≤ Real.exp (-(β * t)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.2 (min_le_right α₁ α₂)) hts,
        mul_nonneg (sub_nonneg.2 (min_le_left α₁ α₂)) hs0]
    calc ‖NormedSpace.exp ((t - s) • A) (f s)‖ ≤ M₂ * Real.exp (-(α₂ * (t - s))) * ‖f s‖ :=
          hE _ hts _
      _ ≤ M₂ * Real.exp (-(α₂ * (t - s))) * (k * (M₁ * Real.exp (-(α₁ * s)) * u₀)) := by
          gcongr
      _ = M₁ * M₂ * k * u₀ * (Real.exp (-(α₂ * (t - s))) * Real.exp (-(α₁ * s))) := by ring
      _ ≤ M₁ * M₂ * k * u₀ * Real.exp (-(β * t)) := by gcongr
      _ = M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ := by ring
  rw [sub_zero, abs_of_nonneg ht] at hint
  have hd₂ : ‖WithLp.toLp 2 (y t ∘ Sum.inr)‖ ≤
      M₂ * Real.exp (-(α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ +
        M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ * t := by
    rw [hvc]
    exact (norm_add_le _ _).trans (add_le_add (hE t ht _) hint)
  -- Combine the two parts.
  have hsq := norm_toLp_sq_sum (y t)
  have hsq₀ := norm_toLp_sq_sum (y 0)
  have hn₁ : u₀ ≤ ‖WithLp.toLp 2 (y 0)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      nlinarith [sq_nonneg ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖])
  have hn₂ : ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ ≤ ‖WithLp.toLp 2 (y 0)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg u₀])
  have hsplit : ‖WithLp.toLp 2 (y t)‖ ≤
      ‖WithLp.toLp 2 (y t ∘ Sum.inl)‖ + ‖WithLp.toLp 2 (y t ∘ Sum.inr)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
      nlinarith [mul_nonneg (norm_nonneg (WithLp.toLp 2 (y t ∘ Sum.inl)))
        (norm_nonneg (WithLp.toLp 2 (y t ∘ Sum.inr)))])
  have he₁ : Real.exp (-(α₁ * t)) ≤ Real.exp (-(β * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) ht))
  have he₂ : Real.exp (-(α₂ * t)) ≤ Real.exp (-(β * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) ht))
  have a₁ : M₁ * Real.exp (-(α₁ * t)) * u₀ ≤ M₁ * Real.exp (-(β * t)) * ‖WithLp.toLp 2 (y 0)‖ := by
    gcongr
  have a₂ : M₂ * Real.exp (-(α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ ≤
      M₂ * Real.exp (-(β * t)) * ‖WithLp.toLp 2 (y 0)‖ := by
    gcongr
  have a₃ : M₁ * M₂ * k * Real.exp (-(β * t)) * u₀ * t ≤
      M₁ * M₂ * k * Real.exp (-(β * t)) * ‖WithLp.toLp 2 (y 0)‖ * t := by
    gcongr
  have := hd₁ t ht
  nlinarith

/-- **An explicit decay bound at a lower rate.** Under the hypotheses of
`Matrix.norm_le_of_fromBlocks_zero₁₂`, for `α < β = min α₁ α₂`, every trajectory of
`[[A₁, 0], [K, A₂]]` has `‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`, from
`t exp (-β t) ≤ exp (-α t) / (e (β - α))`. -/
theorem norm_le_of_fromBlocks_zero₁₂_of_lt {A₁ : Matrix n₁ n₁ ℝ} {K : Matrix n₂ n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {M₁ M₂ α₁ α₂ α k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, K i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) {x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (hx : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 K A₂)).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k / (Real.exp 1 * (min α₁ α₂ - α))) *
      Real.exp (-(α * t)) * ‖x 0‖ := by
  have h := norm_le_of_fromBlocks_zero₁₂ hM₁ hM₂ hk hK h₁ h₂ hx ht
  have h1 : Real.exp (-(min α₁ α₂ * t)) ≤ Real.exp (-(α * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hα.le ht))
  have h2 := mul_exp_neg_le hα t
  calc ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := h
    _ = (M₁ + M₂) * ‖x 0‖ * Real.exp (-(min α₁ α₂ * t)) +
        M₁ * M₂ * k * ‖x 0‖ * (t * Real.exp (-(min α₁ α₂ * t))) := by ring
    _ ≤ (M₁ + M₂) * ‖x 0‖ * Real.exp (-(α * t)) +
        M₁ * M₂ * k * ‖x 0‖ * (Real.exp (-(α * t)) / (Real.exp 1 * (min α₁ α₂ - α))) := by
      gcongr
    _ = _ := by ring

/-- **An explicit decay bound for a block diagonal system.** If `ẋ₁ = A₁ x₁` and `ẋ₂ = A₂ x₂`
decay as `‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, every trajectory of `[[A₁, 0], [0, A₂]]` has
`‖x t‖ ≤ max M₁ M₂ exp (-min α₁ α₂ t) ‖x 0‖`: no loss in the rate or the constant. The
hypothesis `0 ≤ max M₁ M₂` holds as soon as one stage has a nonzero state. -/
theorem norm_le_of_fromBlocks_diagonal {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {M₁ M₂ α₁ α₂ : ℝ} (hM : 0 ≤ max M₁ M₂)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    {x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂)}
    (hx : (toEuclideanCLM (𝕜 := ℝ) (fromBlocks A₁ 0 0 A₂)).IsTrajectoryOn x (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ := by
  obtain ⟨y, rfl⟩ : ∃ y : ℝ → n₁ ⊕ n₂ → ℝ, x = fun τ => WithLp.toLp 2 (y τ) :=
    ⟨fun τ => (x τ).ofLp, by funext τ; simp⟩
  obtain ⟨hy₁, hy₂⟩ := hasDerivWithinAt_fromBlocks_zero₁₂ (isTrajectoryOn_toEuclideanCLM_iff.1 hx)
  simp only [zero_mulVec, add_zero] at hy₂
  dsimp only
  have hm : 0 ≤ max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) :=
    mul_nonneg hM (Real.exp_pos _).le
  have hd₁ : ‖WithLp.toLp 2 (y t ∘ Sum.inl)‖ ≤
      max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inl)‖ :=
    (h₁ _ (isTrajectoryOn_toEuclideanCLM_iff.2 hy₁) t ht).trans (by
      gcongr
      · exact le_max_left _ _
      · exact min_le_left _ _)
  have hd₂ : ‖WithLp.toLp 2 (y t ∘ Sum.inr)‖ ≤
      max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖WithLp.toLp 2 (y 0 ∘ Sum.inr)‖ :=
    (h₂ _ (isTrajectoryOn_toEuclideanCLM_iff.2 hy₂) t ht).trans (by
      gcongr
      · exact le_max_right _ _
      · exact min_le_right _ _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).1 ?_
  rw [mul_pow, norm_toLp_sq_sum, norm_toLp_sq_sum]
  have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).2 hd₁
  have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).2 hd₂
  rw [mul_pow] at *
  nlinarith

end Explicit

end Matrix

namespace LTISystem

open Matrix

variable {n₁ n₂ n m p q : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-! ### Cascades and parallel connections -/

/-- The eigenvalues of a cascade are those of its two stages. -/
theorem mem_spectrum_series_A_iff [Fintype p] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q)
    {μ : ℂ} :
    μ ∈ spectrum ℂ ((S₁.series S₂).A.map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (S₁.A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (S₂.A.map (algebraMap ℝ ℂ)) :=
  mem_spectrum_map_fromBlocks_zero₁₂_iff _ _ _

/-- The eigenvalues of a parallel connection are those of its two branches. -/
theorem mem_spectrum_parallel_A_iff (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) {μ : ℂ} :
    μ ∈ spectrum ℂ ((S₁.parallel S₂).A.map (algebraMap ℝ ℂ)) ↔
      μ ∈ spectrum ℂ (S₁.A.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (S₂.A.map (algebraMap ℝ ℂ)) :=
  mem_spectrum_map_fromBlocks_zero₁₂_iff _ _ _

/-- **A cascade is internally stable iff both stages are**, for every coupling. -/
theorem isHurwitz_series_A_iff [Fintype p] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q) :
    (S₁.series S₂).A.IsHurwitz ↔ S₁.A.IsHurwitz ∧ S₂.A.IsHurwitz :=
  isHurwitz_fromBlocks_zero₁₂_iff

/-- **A parallel connection is internally stable iff both branches are.** -/
theorem isHurwitz_parallel_A_iff (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) :
    (S₁.parallel S₂).A.IsHurwitz ↔ S₁.A.IsHurwitz ∧ S₂.A.IsHurwitz :=
  isHurwitz_fromBlocks_zero₁₂_iff

/-- Relabelling the state preserves internal stability. -/
theorem isHurwitz_reindexState_A_iff [Fintype n] [DecidableEq n] (e : n₁ ≃ n)
    (S : LTISystem n₁ m p) : (S.reindexState e).A.IsHurwitz ↔ S.A.IsHurwitz :=
  isHurwitz_submatrix_equiv_iff e.symm

/-- **A cascade of exponentially stable stages is exponentially stable**, for every coupling,
in the Euclidean norm of the combined state. -/
theorem isExponentiallyStable_series [Fintype p] {S₁ : LTISystem n₁ m p}
    {S₂ : LTISystem n₂ p q} (h₁ : (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsExponentiallyStable)
    (h₂ : (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsExponentiallyStable) :
    (toEuclideanCLM (𝕜 := ℝ) (S₁.series S₂).A).IsExponentiallyStable :=
  isHurwitz_iff_isExponentiallyStable.1 <| (isHurwitz_series_A_iff S₁ S₂).2
    ⟨isHurwitz_iff_isExponentiallyStable.2 h₁, isHurwitz_iff_isExponentiallyStable.2 h₂⟩

/-- **A parallel connection of exponentially stable branches is exponentially stable.** -/
theorem isExponentiallyStable_parallel {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ m p}
    (h₁ : (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsExponentiallyStable)
    (h₂ : (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsExponentiallyStable) :
    (toEuclideanCLM (𝕜 := ℝ) (S₁.parallel S₂).A).IsExponentiallyStable :=
  isHurwitz_iff_isExponentiallyStable.1 <| (isHurwitz_parallel_A_iff S₁ S₂).2
    ⟨isHurwitz_iff_isExponentiallyStable.2 h₁, isHurwitz_iff_isExponentiallyStable.2 h₂⟩

/-! ### Decay rates -/

/-- A decay bound with constant `M` also holds with `|M|`. -/
private theorem decay_abs {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {M α : ℝ}
    (h : ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ |M| * Real.exp (-(α * t)) * ‖x 0‖ :=
  fun x hx t ht => (h x hx t ht).trans (by gcongr; exact le_abs_self M)

/-- **An explicit decay bound for a cascade.** If the stages decay as
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖` with `Mᵢ ≥ 0`, and the coupling `K = B₂ C₁` has Frobenius norm
at most `k` (`∑ i j, K i j ^ 2 ≤ k ^ 2`, a bound on its Euclidean operator norm that is
checked entrywise), then every trajectory of the cascade has
`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k t) exp (-β t) ‖x 0‖` with `β = min α₁ α₂`.

The proof is by variation of constants on the second stage, which is driven by `K x₁`
(`Matrix.norm_le_of_fromBlocks_zero₁₂`). The factor `t` cannot be dropped for equal rates. -/
theorem norm_le_series [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    {M₁ M₂ α₁ α₂ k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, (S₂.B * S₁.C) i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (S₁.series S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k * t) * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ :=
  fun _ hx _ ht => norm_le_of_fromBlocks_zero₁₂ hM₁ hM₂ hk hK h₁ h₂ hx ht

/-- **An explicit decay bound for a cascade at a lower rate.** Under the hypotheses of
`LTISystem.norm_le_series`, for every `α < β = min α₁ α₂` every trajectory of the cascade has
`‖x t‖ ≤ (M₁ + M₂ + M₁ M₂ k / (e (β - α))) exp (-α t) ‖x 0‖`, by
`t exp (-β t) ≤ exp (-α t) / (e (β - α))`. -/
theorem norm_le_series_of_lt [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    {M₁ M₂ α₁ α₂ α k : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hk : 0 ≤ k)
    (hK : ∑ i, ∑ j, (S₂.B * S₁.C) i j ^ 2 ≤ k ^ 2)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) :
    ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (S₁.series S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ (M₁ + M₂ + M₁ * M₂ * k / (Real.exp 1 * (min α₁ α₂ - α))) *
          Real.exp (-(α * t)) * ‖x 0‖ :=
  fun _ hx _ ht => norm_le_of_fromBlocks_zero₁₂_of_lt hM₁ hM₂ hk hK h₁ h₂ hα hx ht

/-- **An explicit decay bound for a parallel connection.** If the branches decay as
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, the parallel connection has
`‖x t‖ ≤ max M₁ M₂ exp (-min α₁ α₂ t) ‖x 0‖`, at the rate `min α₁ α₂` itself. -/
theorem norm_le_parallel {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ m p} {M₁ M₂ α₁ α₂ : ℝ}
    (hM : 0 ≤ max M₁ M₂)
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (S₁.parallel S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ max M₁ M₂ * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ :=
  fun _ hx _ ht => norm_le_of_fromBlocks_diagonal hM h₁ h₂ hx ht

/-- **The decay rate of a cascade.** If the stages decay at the rates `α₁` and `α₂`,
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, the cascade decays at every rate `α < min α₁ α₂`, for every
coupling: `‖x t‖ ≤ M exp (-α t) ‖x 0‖` for some `M`. `LTISystem.norm_le_series_of_lt` gives
`M`, and `LTISystem.norm_le_series` the bound at the rate `min α₁ α₂` with a factor `1 + t`;
for equal rates that factor cannot be dropped. -/
theorem exists_norm_le_series [Fintype p] {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ p q}
    {M₁ M₂ α₁ α₂ α : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (S₁.series S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ :=
  ⟨_, norm_le_series_of_lt (abs_nonneg M₁) (abs_nonneg M₂) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity)).ge (decay_abs h₁) (decay_abs h₂) hα⟩

/-- **The decay rate of a parallel connection.** If the branches decay at the rates `α₁` and
`α₂`, the parallel connection decays at the rate `min α₁ α₂`
(`LTISystem.norm_le_parallel` gives the constant). -/
theorem exists_norm_le_parallel {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ m p}
    {M₁ M₂ α₁ α₂ : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (S₁.parallel S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(min α₁ α₂ * t)) * ‖x 0‖ :=
  ⟨_, norm_le_parallel (le_max_of_le_left (abs_nonneg M₁)) (decay_abs h₁) (decay_abs h₂)⟩

end LTISystem
