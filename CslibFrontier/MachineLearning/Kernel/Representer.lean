/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Kernel.Basic
public import CslibFrontier.MachineLearning.LossMinimization.RLM
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The Generalized Representer Theorem and Kernel RLM Reduction

In any real reproducing kernel Hilbert space `H` over `X` (possibly infinite-dimensional, such as
the Gaussian RBF RKHS), the sample span `sampleSpan H x = span ℝ {feature H (x i) | i : Fin m}`
is finite-dimensional and hence closed (`isClosed_sampleSpan`). Orthogonally projecting any
`f : H` onto `sampleSpan H x` preserves its values at every training point `x i` while never
increasing `‖f‖` (`representer_projection_le`). This yields:

1. **Generalized Representer Theorem, existence form** [MohriRostamizadehTalwalkar2018,
   Theorem 6.11; ShalevShwartzBenDavid2014, Theorem 16.1]: for any nondecreasing regularizer
   `Ω` on `[0, ∞)` and any real-valued loss `L : (Fin m → ℝ) → ℝ`, whenever `f ↦ L (f ∘ x) + Ω ‖f‖`
   has a minimizer in `H`, it admits a minimizer of the form `∑ i, α i • feature H (x i)`.
   (Whereas Mohri Theorem 6.11 and Schölkopf–Herbrich–Smola allow extended-real losses in
   `ℝ ∪ {+∞}`, the statements here take real-valued `L`, matching [ShalevShwartzBenDavid2014,
   Theorem 16.1] and Mathlib's `RKHS.mem_topologicalClosure_span_kerFun`.)
2. **Generalized Representer Theorem, strict form** [ScholkopfHerbrichSmola2001, Theorem 1]: when
   `Ω` is strictly increasing on `[0, ∞)` and `L` is real-valued, **every** minimizer has the
   finite kernel expansion `∑ i, α i • feature H (x i)`. This sharpens Mathlib's
   `RKHS.mem_topologicalClosure_span_kerFun` to an explicit finite sum via finite-dimensionality of
   `sampleSpan H x`.
3. **Gram-matrix reduction and infinite-dimensional existence for Tikhonov RLM**
   [ShalevShwartzBenDavid2014, Section 16.2]: for any example space `Z` with input map `x : Z → X`,
   prediction loss `loss (f (x z)) z`, and regularization weight `r > 0`, minimizing
   `empiricalRisk + r ‖f‖²` over all of `H` reduces identically to minimizing the
   finite-dimensional quadratic objective `gramObjective` over `α : Fin m → ℝ`
   (`isMinOn_tikhonov_sum_smul_feature_iff`), and a global Tikhonov RLM rule exists over `Set.univ`
   whenever each `loss (·) z` is continuous and bounded below, without requiring `[ProperSpace H]`
   (`exists_isRLM_tikhonov_rkhs`).

## Main definitions

* `Cslib.MachineLearning.Kernel.sampleSpan`: the finite-dimensional subspace spanned by
  `{feature H (x i) | i : Fin m}`.
* `Cslib.MachineLearning.Kernel.gramObjective`: the finite-dimensional Gram-matrix regularized
  objective `𝔼_j [loss ((G *ᵥ α) j) (S j)] + r * (α ⬝ᵥ (G *ᵥ α))`.

## Main results

* `Cslib.MachineLearning.Kernel.norm_sum_smul_feature_sq`:
  `‖∑ i, α i • feature H (x i)‖² = α ⬝ᵥ (((scalarKernel H).submatrix x x) *ᵥ α)`.
* `Cslib.MachineLearning.Kernel.exists_minimizer_eq_sum_smul_feature`: existence form of the
  Generalized Representer Theorem for nondecreasing `Ω` [MohriRostamizadehTalwalkar2018,
  Theorem 6.11].
* `Cslib.MachineLearning.Kernel.exists_eq_sum_smul_feature_of_strictMonoOn`: strict form of the
  Generalized Representer Theorem for strictly increasing `Ω` [ScholkopfHerbrichSmola2001,
  Theorem 1].
* `Cslib.MachineLearning.IsRLM.exists_eq_sum_smul_feature`: every Tikhonov RLM rule over a
  real RKHS outputs finite kernel expansions.
* `Cslib.MachineLearning.Kernel.isMinOn_tikhonov_sum_smul_feature_iff`: equivalence between
  infinite-dimensional RKHS Tikhonov minimization and finite-dimensional Gram-matrix minimization.
* `Cslib.MachineLearning.Kernel.exists_isRLM_tikhonov_rkhs`: unconditional existence of a global
  Tikhonov RLM rule over any real RKHS (without `[ProperSpace H]`).

## References

* [B. Schölkopf, R. Herbrich, A. J. Smola, *A Generalized Representer
  Theorem*][ScholkopfHerbrichSmola2001], Theorem 1
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Section 6.3.2, Theorem 6.11
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Section 16.2, Theorem 16.1
-/

public noncomputable section

open Finset Matrix Submodule
open scoped BigOperators RealInnerProductSpace

namespace Cslib.MachineLearning.Kernel

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-! ### Finite sample span and Gram-matrix algebra -/

/-- The finite-dimensional subspace of `H` spanned by the kernel sections `feature H (x i)` at the
sample points `x : Fin m → X`. -/
def sampleSpan {m : ℕ} (x : Fin m → X) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i => feature H (x i))

theorem sampleSpan_def {m : ℕ} (x : Fin m → X) :
    sampleSpan H x = Submodule.span ℝ (Set.range fun i => feature H (x i)) := by
  rw [sampleSpan]

instance finiteDimensional_sampleSpan {m : ℕ} (x : Fin m → X) :
    FiniteDimensional ℝ (sampleSpan H x) := by
  rw [sampleSpan_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem isClosed_sampleSpan {m : ℕ} (x : Fin m → X) : IsClosed (sampleSpan H x : Set H) :=
  (sampleSpan H x).isClosed_of_finiteDimensional

instance completeSpace_sampleSpan {m : ℕ} (x : Fin m → X) :
    CompleteSpace (sampleSpan H x) :=
  (isClosed_sampleSpan H x).completeSpace_coe

/-- Membership in `sampleSpan H x` is equivalent to being a finite linear combination of the sample
kernel sections `feature H (x i)`. -/
theorem mem_sampleSpan_iff {m : ℕ} {x : Fin m → X} {f : H} :
    f ∈ sampleSpan H x ↔ ∃ α : Fin m → ℝ, f = ∑ i, α i • feature H (x i) := by
  rw [sampleSpan_def, Submodule.mem_span_range_iff_exists_fun]
  simp only [eq_comm]

variable {H} in
/-- Evaluation of a finite kernel expansion `∑ i, α i • feature H (x i)` at any point `z : X`. -/
theorem sum_smul_feature_apply {m : ℕ} (x : Fin m → X) (α : Fin m → ℝ) (z : X) :
    (∑ i, α i • feature H (x i)) z = ∑ i, α i * scalarKernel H (x i) z := by
  rw [← inner_feature, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_feature_feature]

variable {H} in
/-- Evaluation of a finite kernel expansion at the sample points equals the Gram matrix-vector
product `((scalarKernel H).submatrix x x) *ᵥ α`. -/
theorem sum_smul_feature_apply_sample {m : ℕ} (x : Fin m → X) (α : Fin m → ℝ) (j : Fin m) :
    (∑ i, α i • feature H (x i)) (x j) = (((scalarKernel H).submatrix x x) *ᵥ α) j := by
  rw [sum_smul_feature_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.submatrix_apply, scalarKernel_comm, mul_comm]

variable {H} in
/-- The squared RKHS norm of a finite kernel expansion equals the Gram quadratic form
`α ⬝ᵥ (((scalarKernel H).submatrix x x) *ᵥ α)`. -/
theorem norm_sum_smul_feature_sq {m : ℕ} (x : Fin m → X) (α : Fin m → ℝ) :
    ‖∑ i, α i • feature H (x i)‖ ^ 2 = α ⬝ᵥ (((scalarKernel H).submatrix x x) *ᵥ α) := by
  rw [← real_inner_self_eq_norm_sq, ← gram_feature_eq_submatrix]
  simpa using (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (fun i => feature H (x i)) α α).symm

/-! ### Generalized Representer Theorem -/

variable {H} in
/-- Orthogonally projecting `f : H` onto `sampleSpan H x` leaves its values at every sample point
`x i` unchanged. -/
theorem starProjection_sampleSpan_apply {m : ℕ} (x : Fin m → X) (f : H) (i : Fin m) :
    (sampleSpan H x).starProjection f (x i) = f (x i) := by
  have hmem : feature H (x i) ∈ sampleSpan H x := by
    rw [sampleSpan_def]
    exact Submodule.subset_span ⟨i, rfl⟩
  have horth : ⟪f - (sampleSpan H x).starProjection f, feature H (x i)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hmem
      ((sampleSpan H x).sub_starProjection_mem_orthogonal f)
  rw [inner_feature, RKHS.coe_sub, Pi.sub_apply, sub_eq_zero] at horth
  exact horth.symm

variable {H} in
/-- Projecting onto `sampleSpan H x` never increases a regularized empirical objective whose
penalty `Ω` is nondecreasing on `[0, ∞)`. -/
theorem representer_projection_le {m : ℕ} (x : Fin m → X) (L : (Fin m → ℝ) → ℝ)
    {Ω : ℝ → ℝ} (hΩ : MonotoneOn Ω (Set.Ici 0)) (f : H) :
    L (fun i => (sampleSpan H x).starProjection f (x i)) + Ω ‖(sampleSpan H x).starProjection f‖ ≤
      L (fun i => f (x i)) + Ω ‖f‖ := by
  have heval : (fun i => (sampleSpan H x).starProjection f (x i)) = fun i => f (x i) :=
    funext fun i => starProjection_sampleSpan_apply x f i
  rw [heval]
  exact add_le_add le_rfl
    (hΩ (norm_nonneg _) (norm_nonneg _) ((sampleSpan H x).norm_starProjection_apply_le f))

/-- **Generalized Representer Theorem (existence form)** [MohriRostamizadehTalwalkar2018,
Theorem 6.11; ShalevShwartzBenDavid2014, Theorem 16.1]: for any data points `x : Fin m → X`, any
real-valued empirical objective `L : (Fin m → ℝ) → ℝ` (unlike Mohri's `ℝ ∪ {+∞}` codomain), and
any nondecreasing regularizer `Ω` on `[0, ∞)`, whenever `f : H` minimizes `p ↦ L (p ∘ x) + Ω ‖p‖`
over `H`, there exists a finite kernel expansion `f' = ∑ i, α i • feature H (x i)` that also
minimizes the objective, agrees with `f` at every sample point, and satisfies `‖f'‖ ≤ ‖f‖`. -/
theorem exists_minimizer_eq_sum_smul_feature {m : ℕ} (x : Fin m → X) (L : (Fin m → ℝ) → ℝ)
    {Ω : ℝ → ℝ} (hΩ : MonotoneOn Ω (Set.Ici 0)) {f : H}
    (hf : ∀ p : H, L (fun i => f (x i)) + Ω ‖f‖ ≤ L (fun i => p (x i)) + Ω ‖p‖) :
    ∃ α : Fin m → ℝ,
      let f' : H := ∑ i, α i • feature H (x i)
      (∀ i, f' (x i) = f (x i)) ∧
      ‖f'‖ ≤ ‖f‖ ∧
      ∀ p : H, L (fun i => f' (x i)) + Ω ‖f'‖ ≤ L (fun i => p (x i)) + Ω ‖p‖ := by
  obtain ⟨α, hα⟩ := (mem_sampleSpan_iff H).1 ((sampleSpan H x).starProjection_apply_mem f)
  refine ⟨α, ?_, ?_, fun p => ?_⟩
  · intro i
    rw [← hα]
    exact starProjection_sampleSpan_apply x f i
  · rw [← hα]
    exact (sampleSpan H x).norm_starProjection_apply_le f
  · rw [← hα]
    exact (representer_projection_le x L hΩ f).trans (hf p)

private theorem span_kerFun_eq_sampleSpan {m : ℕ} (x : Fin m → X) :
    Submodule.span ℝ (Set.range fun iv : Fin m × ℝ => RKHS.kerFun H (x iv.1) iv.2) =
      sampleSpan H x := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, r⟩, rfl⟩
    have hker : RKHS.kerFun H (x i) r = r • feature H (x i) := by
      rw [feature_def, ← map_smul, smul_eq_mul, mul_one]
    change RKHS.kerFun H (x i) r ∈ sampleSpan H x
    rw [hker, sampleSpan_def]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
  · rw [sampleSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(i, 1), (feature_def H (x i)).symm⟩

/-- **Generalized Representer Theorem (strict form)** [ScholkopfHerbrichSmola2001, Theorem 1]:
for data points `x : Fin m → X`, any real-valued empirical objective `L : (Fin m → ℝ) → ℝ` (unlike
the source's `ℝ ∪ {+∞}` codomain), and any strictly increasing regularizer `Ω` on `[0, ∞)`,
**every** minimizer `f : H` of `p ↦ L (p ∘ x) + Ω ‖p‖` admits a finite kernel expansion
`f = ∑ i, α i • feature H (x i)`. -/
theorem exists_eq_sum_smul_feature_of_strictMonoOn {m : ℕ} (x : Fin m → X) (L : (Fin m → ℝ) → ℝ)
    {Ω : ℝ → ℝ} (hΩ : StrictMonoOn Ω (Set.Ici 0)) {f : H}
    (hf : ∀ p : H, L (fun i => f (x i)) + Ω ‖f‖ ≤ L (fun i => p (x i)) + Ω ‖p‖) :
    ∃ α : Fin m → ℝ, f = ∑ i, α i • feature H (x i) := by
  have hmem := RKHS.mem_topologicalClosure_span_kerFun x L Ω hΩ f hf
  rw [span_kerFun_eq_sampleSpan, (isClosed_sampleSpan H x).submodule_topologicalClosure_eq] at hmem
  exact (mem_sampleSpan_iff H).1 hmem

/-! ### Tikhonov RLM reduction and existence in infinite-dimensional RKHS -/

section TikhonovRLM

variable {Z : Type*}

/-- The finite-dimensional Gram-matrix Tikhonov objective associated with a kernel `K`, input
map `x : Z → X`, scalar loss `loss : ℝ → Z → ℝ`, regularization parameter `r`, and sample
`S : Fin m → Z`: `𝔼_j [loss ((G *ᵥ α) j) (S j)] + r * (α ⬝ᵥ (G *ᵥ α))`, where
`G = K.submatrix (x ∘ S) (x ∘ S)`. -/
def gramObjective (K : Matrix X X ℝ) (x : Z → X) (loss : ℝ → Z → ℝ) (r : ℝ) {m : ℕ}
    (S : Fin m → Z) (α : Fin m → ℝ) : ℝ :=
  let G := K.submatrix (x ∘ S) (x ∘ S)
  (Finset.expect Finset.univ fun j => loss ((G *ᵥ α) j) (S j)) + r * (α ⬝ᵥ (G *ᵥ α))

theorem gramObjective_def (K : Matrix X X ℝ) (x : Z → X) (loss : ℝ → Z → ℝ) (r : ℝ) {m : ℕ}
    (S : Fin m → Z) (α : Fin m → ℝ) :
    gramObjective K x loss r S α =
      (Finset.expect Finset.univ fun j =>
        loss (((K.submatrix (x ∘ S) (x ∘ S)) *ᵥ α) j) (S j)) +
      r * (α ⬝ᵥ (((K.submatrix (x ∘ S) (x ∘ S)) *ᵥ α))) := by
  rw [gramObjective]

/-- Evaluating the RKHS Tikhonov objective on a finite kernel expansion recovers `gramObjective`. -/
theorem empiricalRisk_add_norm_sq_sum_smul_feature (x : Z → X) (loss : ℝ → Z → ℝ) (r : ℝ) {m : ℕ}
    (S : Fin m → Z) (α : Fin m → ℝ) :
    empiricalRisk (fun f : H => fun z : Z => loss (f (x z)) z) S
        (∑ i, α i • feature H (x (S i))) +
      r * ‖∑ i, α i • feature H (x (S i))‖ ^ 2 =
      gramObjective (scalarKernel H) x loss r S α := by
  rw [empiricalRisk_def, gramObjective_def]
  have hnorm : ‖∑ i, α i • feature H (x (S i))‖ ^ 2 =
      α ⬝ᵥ (((scalarKernel H).submatrix (x ∘ S) (x ∘ S)) *ᵥ α) :=
    norm_sum_smul_feature_sq (x := x ∘ S) α
  rw [hnorm]
  congr 1
  refine Finset.expect_congr rfl fun j _ => ?_
  exact congrArg (fun t => loss t (S j)) (sum_smul_feature_apply_sample (x := x ∘ S) α j)

variable {H} in
/-- Every unconstrained Tikhonov RLM rule over a real RKHS with `r > 0` whose loss depends on `f`
only through point evaluations `f (x z)` returns a finite kernel expansion supported on the
training inputs [ShalevShwartzBenDavid2014, Theorem 16.1]. -/
theorem _root_.Cslib.MachineLearning.IsRLM.exists_eq_sum_smul_feature {ℓ : H → Z → ℝ}
    (x : Z → X) (hℓ : ∀ f g z, f (x z) = g (x z) → ℓ f z = ℓ g z) {r : ℝ} (hr : 0 < r)
    {m : ℕ} {A : (Fin m → Z) → H}
    (hA : IsRLM ℓ (fun f : H => r * ‖f‖ ^ 2) Set.univ A) (S : Fin m → Z) :
    ∃ α : Fin m → ℝ, A S = ∑ i, α i • feature H (x (S i)) := by
  let V := sampleSpan H (fun i => x (S i))
  let p : H := V.starProjection (A S)
  have hrisk : empiricalRisk ℓ S p = empiricalRisk ℓ S (A S) := by
    rw [empiricalRisk_def, empiricalRisk_def]
    refine Finset.expect_congr rfl fun i _ =>
      hℓ p (A S) (S i) (starProjection_sampleSpan_apply (fun i => x (S i)) (A S) i)
  have hle : empiricalRisk ℓ S (A S) + r * ‖A S‖ ^ 2 ≤ empiricalRisk ℓ S p + r * ‖p‖ ^ 2 :=
    hA.le S (Set.mem_univ p)
  have hnorm_sq : ‖A S‖ ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith
  have horth : ⟪p, A S - p⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem (A S))
      (V.sub_starProjection_mem_orthogonal (A S))
  have hpyth : ‖A S‖ ^ 2 = ‖p‖ ^ 2 + ‖A S - p‖ ^ 2 := by
    calc ‖A S‖ ^ 2 = ‖p + (A S - p)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖p‖ ^ 2 + ‖A S - p‖ ^ 2 := by rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hsub : A S - p = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖A S - p‖]))
  have hmem : A S ∈ V := (sub_eq_zero.1 hsub) ▸ V.starProjection_apply_mem (A S)
  exact (mem_sampleSpan_iff H).1 hmem

/-- **Gram-matrix reduction of Tikhonov RLM** [ShalevShwartzBenDavid2014, Section 16.2]: for any
`r ≥ 0`, a finite kernel expansion `∑ i, α i • feature H (x (S i))` minimizes the
infinite-dimensional RKHS Tikhonov objective over `H` if and only if `α : Fin m → ℝ` minimizes
`gramObjective` over `Fin m → ℝ`. -/
theorem isMinOn_tikhonov_sum_smul_feature_iff (x : Z → X) (loss : ℝ → Z → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {m : ℕ} (S : Fin m → Z) (α : Fin m → ℝ) :
    IsMinOn
      (fun f : H =>
        empiricalRisk (fun f : H => fun z : Z => loss (f (x z)) z) S f + r * ‖f‖ ^ 2)
      Set.univ (∑ i, α i • feature H (x (S i))) ↔
      IsMinOn (gramObjective (scalarKernel H) x loss r S) Set.univ α := by
  simp only [isMinOn_univ_iff]
  constructor
  · intro hmin β
    rw [← empiricalRisk_add_norm_sq_sum_smul_feature H,
      ← empiricalRisk_add_norm_sq_sum_smul_feature H]
    exact hmin _
  · intro hmin f
    obtain ⟨β, hβ⟩ :=
      (mem_sampleSpan_iff H).1 ((sampleSpan H (fun i => x (S i))).starProjection_apply_mem f)
    have hproj := representer_projection_le (fun i => x (S i))
      (fun v => Finset.expect Finset.univ fun i => loss (v i) (S i))
      (fun _ ha _ _ hab => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hr) f
    have hminβ := hmin β
    rw [← empiricalRisk_add_norm_sq_sum_smul_feature H,
      ← empiricalRisk_add_norm_sq_sum_smul_feature H] at hminβ
    rw [← hβ] at hminβ
    exact hminβ.trans (by simpa only [empiricalRisk_def] using hproj)

/-- **Existence of global Tikhonov RLM minimizers in any real RKHS** (without `[ProperSpace H]`):
if `loss (·) z` is continuous and bounded below for every example `z : Z`, and `r > 0`, then there
exists an unconstrained Tikhonov RLM rule `A : (Fin m → Z) → H` over all of `H`. This covers
infinite-dimensional RKHSs such as the Gaussian RBF space by reducing minimization on each sample
`S` to the finite-dimensional (hence proper) subspace `sampleSpan H (x ∘ S)` via the Representer
Theorem. -/
theorem exists_isRLM_tikhonov_rkhs {x : Z → X} {loss : ℝ → Z → ℝ}
    (hcont : ∀ z, Continuous fun t => loss t z)
    (hbdd : ∀ z, BddBelow (Set.range fun t => loss t z))
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ A : (Fin m → Z) → H,
      IsRLM (fun f : H => fun z : Z => loss (f (x z)) z)
        (fun f : H => r * ‖f‖ ^ 2) Set.univ A := by
  have hS : ∀ S : Fin m → Z,
      ∃ f : H, IsMinOn
        (fun f : H =>
          empiricalRisk (fun f : H => fun z : Z => loss (f (x z)) z) S f + r * ‖f‖ ^ 2)
        Set.univ f := by
    intro S
    let V := sampleSpan H (fun i => x (S i))
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    choose c hc using fun i : Fin m => hbdd (S i)
    -- For empty samples `m = 0`, `0` minimizes `0 + r * ‖f‖²`.
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0, isMinOn_univ_iff.2 fun f => ?_⟩
      simp only [empiricalRisk_def, Finset.univ_eq_empty, Finset.expect_empty, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero, zero_add]
      positivity
    · let cmin : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ c
      have hcmin : ∀ (v : V) (i : Fin m), cmin ≤ loss ((v : H) (x (S i))) (S i) := fun v i =>
        (Finset.inf'_le c (Finset.mem_univ i)).trans (hc i ⟨(v : H) (x (S i)), rfl⟩)
      have hℓV : ∀ i : Fin m, ContinuousOn (fun v : V => loss ((v : H) (x (S i))) (S i)) Set.univ :=
        fun i => ((hcont (S i)).comp ((RKHS.continuous_eval_const (H := H) (x (S i))).comp
          continuous_subtypeVal)).continuousOn
      obtain ⟨A_V, hA_V⟩ := exists_isRLM_tikhonov (E := V) (Z := Fin m)
        (ℓ := fun v : V => fun i : Fin m => loss ((v : H) (x (S i))) (S i))
        isClosed_univ Set.univ_nonempty hℓV (fun v _ i => hcmin v i) hr m
      refine ⟨(A_V id : H), fun f _ => ?_⟩
      let p : V := V.orthogonalProjectionOnto f
      have hp_val : (p : H) = V.starProjection f := rfl
      have hle_V := hA_V.le id (Set.mem_univ p)
      have hproj := representer_projection_le (fun i => x (S i))
        (fun v => Finset.expect Finset.univ fun i => loss (v i) (S i))
        (fun _ ha _ _ hab => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hr.le) f
      calc empiricalRisk (fun f : H => fun z : Z => loss (f (x z)) z) S (A_V id : H) +
            r * ‖(A_V id : H)‖ ^ 2
          ≤ empiricalRisk (fun f : H => fun z : Z => loss (f (x z)) z) S (p : H) +
              r * ‖(p : H)‖ ^ 2 := by
            simpa only [empiricalRisk_def, id_eq, norm_coe] using hle_V
        _ ≤ empiricalRisk (fun f : H => fun z : Z => loss (f (x z)) z) S f + r * ‖f‖ ^ 2 := by
            simpa only [hp_val, empiricalRisk_def] using hproj
  choose A hAmin using hS
  exact ⟨A, fun _ => Set.mem_univ _, hAmin⟩

end TikhonovRLM

end Cslib.MachineLearning.Kernel
