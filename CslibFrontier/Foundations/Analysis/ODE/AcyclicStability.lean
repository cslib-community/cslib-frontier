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
cascade decays at **every rate `α < min α₁ α₂`** (`LTISystem.exists_norm_le_series`,
`LTISystem.exists_norm_le_parallel`, and `Matrix.BlockTriangular.exists_norm_le` for networks).
The rate `min α₁ α₂` itself is not claimed: for two equal stages the cascade may have a Jordan
block and the trajectory `t exp (-α t)`, which no bound `M exp (-α t)` covers (see the tests).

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

/-- Decay rates `α₁` and `α₂` of two state matrices put both spectra below `-α` for every
`α < min α₁ α₂`. -/
private theorem re_lt_of_decay {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {M₁ M₂ α₁ α₂ α : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) A₁).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) A₂).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A₁.map (algebraMap ℝ ℂ)) ∨ μ ∈ spectrum ℂ (A₂.map (algebraMap ℝ ℂ))) :
    μ.re < -α := by
  rcases hμ with hμ | hμ
  · linarith [re_le_of_forall_norm_le h₁ hμ, min_le_left α₁ α₂]
  · linarith [re_le_of_forall_norm_le h₂ hμ, min_le_right α₁ α₂]

/-- **The decay rate of a cascade.** If the stages decay at the rates `α₁` and `α₂`,
`‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖`, the cascade decays at every rate `α < min α₁ α₂`, for every
coupling: `‖x t‖ ≤ M exp (-α t) ‖x 0‖` for some `M`. The rate `min α₁ α₂` itself is not claimed;
for equal rates it can fail by a factor `t`. -/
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
  exists_norm_le_of_forall_re_lt fun _ hμ =>
    re_lt_of_decay h₁ h₂ hα ((mem_spectrum_series_A_iff S₁ S₂).1 hμ)

/-- **The decay rate of a parallel connection.** If the branches decay at the rates `α₁` and
`α₂`, the parallel connection decays at every rate `α < min α₁ α₂`. -/
theorem exists_norm_le_parallel {S₁ : LTISystem n₁ m p} {S₂ : LTISystem n₂ m p}
    {M₁ M₂ α₁ α₂ α : ℝ}
    (h₁ : ∀ x : ℝ → EuclideanSpace ℝ n₁, (toEuclideanCLM (𝕜 := ℝ) S₁.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₁ * Real.exp (-(α₁ * t)) * ‖x 0‖)
    (h₂ : ∀ x : ℝ → EuclideanSpace ℝ n₂, (toEuclideanCLM (𝕜 := ℝ) S₂.A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M₂ * Real.exp (-(α₂ * t)) * ‖x 0‖)
    (hα : α < min α₁ α₂) :
    ∃ M : ℝ, ∀ x : ℝ → EuclideanSpace ℝ (n₁ ⊕ n₂),
      (toEuclideanCLM (𝕜 := ℝ) (S₁.parallel S₂).A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖ :=
  exists_norm_le_of_forall_re_lt fun _ hμ =>
    re_lt_of_decay h₁ h₂ hα ((mem_spectrum_parallel_A_iff S₁ S₂).1 hμ)

end LTISystem
