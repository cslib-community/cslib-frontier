/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDataProcessing
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Entropy Pinching and Server Superposition States

This module provides finite-dimensional quantum entropy pinching tools supporting
unconditional 2-server and 3-server PIR communication lower bounds:

1. **Pinching and block-diagonal von Neumann entropy** (`vonNeumannEntropy_le_pinching`,
   `vonNeumannEntropy_fromBlocks`, `vonNeumannEntropy_blockDiagonal`,
   `vonNeumannEntropy_smul_of_isDensityMatrix`, `vonNeumannEntropy_le_submatrix_sum`,
   `vonNeumannEntropy_le_blockDiagonal_sum`): bistochastic Kraus pinching does not decrease
   `vonNeumannEntropy`, decomposing the entropy of block-diagonal mixtures into Shannon entropy
   of block weights plus weighted block entropies.
2. **Two-server superposition entropy** (`twoServerSuperposition`,
   `norm_twoServerSuperposition`, `twoServer_superposition_entropy_le`): entropy bound for the
   classical-query / answer superposition encoding.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.twoServerSuperposition`: server-superposition encoding
  `√w₁ ∑ √π₁(q₁) |inl(f₁ q₁ x, q₁)⟩ + √w₂ ∑ √π₂(q₂) |inr(f₂ q₂ x, q₂)⟩`.

## Main results

* `Cslib.Crypto.Protocols.PIR.vonNeumannEntropy_le_pinching`: bistochastic Kraus pinching cannot
  decrease von Neumann entropy.
* `Cslib.Crypto.Protocols.PIR.vonNeumannEntropy_fromBlocks`,
  `Cslib.Crypto.Protocols.PIR.vonNeumannEntropy_blockDiagonal`,
  `Cslib.Crypto.Protocols.PIR.vonNeumannEntropy_smul_of_isDensityMatrix`: block-diagonal and
  scalar-multiple entropy identities.
* `Cslib.Crypto.Protocols.PIR.twoServer_superposition_entropy_le`: entropy bound for the
  two-server superposition state.

## References

* [A. S. Holevo, *Bounds for the Quantity of Information Transmitted by a Quantum Communication
  Channel*][Holevo1973]
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

section PinchingEntropy

variable {ι κ α X : Type*}

private def fromBlocksAlgHom [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Matrix ι ι ℂ × Matrix κ κ ℂ →ₐ[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun p := Matrix.fromBlocks p.1 0 0 p.2
  map_one' := Matrix.fromBlocks_one
  map_mul' p q := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rfl
  map_zero' := by ext (i | i) (j | j) <;> simp
  map_add' p q := by
    simp only [Matrix.fromBlocks_add, add_zero]
    rfl
  commutes' r := by
    change Matrix.fromBlocks (algebraMap ℝ (Matrix ι ι ℂ) r) 0 0
      (algebraMap ℝ (Matrix κ κ ℂ) r) = algebraMap ℝ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) r
    simp only [Algebra.algebraMap_eq_smul_one]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private theorem cfc_fromBlocks_diagonal [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) := by
  classical
  let T := spectrum ℝ (Matrix.fromBlocks A 0 0 B) ∪ spectrum ℝ A ∪ spectrum ℝ B
  have hT : T.Finite :=
    ((Matrix.fromBlocks A 0 0 B).finite_real_spectrum.union A.finite_real_spectrum).union
      B.finite_real_spectrum
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hbig : IsSelfAdjoint (Matrix.fromBlocks A 0 0 B) := by
    change (Matrix.fromBlocks A 0 0 B)ᴴ = _
    simp only [Matrix.fromBlocks_conjTranspose, hA.eq, hB.eq, Matrix.conjTranspose_zero]
  have h1 := (cfc_congr fun r hr => (hp r (Or.inl (Or.inl hr))).symm).trans
    (cfc_polynomial P _ hbig)
  have h2 := (cfc_congr fun r hr => (hp r (Or.inl (Or.inr hr))).symm).trans
    (cfc_polynomial P A hA.isSelfAdjoint)
  have h3 := (cfc_congr fun r hr => (hp r (Or.inr hr)).symm).trans
    (cfc_polynomial P B hB.isSelfAdjoint)
  rw [h1, h2, h3]
  change Polynomial.aeval (fromBlocksAlgHom (A, B)) P =
    fromBlocksAlgHom (Polynomial.aeval A P, Polynomial.aeval B P)
  rw [Polynomial.aeval_algHom_apply]
  congr 1
  ext1
  · exact (Polynomial.aeval_algHom_apply (AlgHom.fst ℝ (Matrix ι ι ℂ) (Matrix κ κ ℂ)) (A, B) P).symm
  · exact (Polynomial.aeval_algHom_apply (AlgHom.snd ℝ (Matrix ι ι ℂ) (Matrix κ κ ℂ)) (A, B) P).symm

private theorem trace_fromBlocks [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

private theorem cfc_diagonal_real [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Matrix.diagonal fun i => (d i : ℂ)) = Matrix.diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hD : IsSelfAdjoint D := by
    change Dᴴ = D
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  let T : Set ℝ := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hc : cfc f D = Polynomial.aeval D P := by
    rw [← cfc_polynomial P D hD]
    exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
  have haeval (Q : Polynomial ℝ) :
      Polynomial.aeval D Q = Matrix.diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, ihp, ihq]
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow, Polynomial.eval_monomial,
          Complex.real_smul]
      · simp [D, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow, hij]
  rw [hc, haeval P]
  congr 1; funext i
  exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))

/-- Von Neumann entropy of a block-diagonal `2 × 2` Hermitian matrix splits as the sum of the
block entropies. -/
theorem vonNeumannEntropy_fromBlocks [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    vonNeumannEntropy (Matrix.fromBlocks A 0 0 B) =
      vonNeumannEntropy A + vonNeumannEntropy B := by
  unfold vonNeumannEntropy
  rw [cfc_fromBlocks_diagonal Real.log hA hB]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [trace_fromBlocks, Complex.add_re]
  ring

/-- Von Neumann entropy of a `blockDiagonal` Hermitian matrix splits as the sum over blocks. -/
theorem vonNeumannEntropy_blockDiagonal [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (A : X → Matrix ι ι ℂ) (hA : ∀ x, (A x).IsHermitian) :
    vonNeumannEntropy (Matrix.blockDiagonal A) = ∑ x : X, vonNeumannEntropy (A x) := by
  unfold vonNeumannEntropy
  rw [Matrix.cfc_blockDiagonal Real.log A hA, ← Matrix.blockDiagonal_mul,
    Matrix.trace_blockDiagonal, Complex.re_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

private theorem smul_diagonal_real [DecidableEq ι] (w : ℝ) (d : ι → ℝ) :
    w • Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => ((w * d i : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [h, Complex.real_smul]

/-- Scaling a density matrix `σ` by `w ≥ 0` satisfies
`S(w • σ) = w * S(σ) + Real.negMulLog w / Real.log 2`. -/
theorem vonNeumannEntropy_smul_of_isDensityMatrix [Fintype ι] [DecidableEq ι]
    {w : ℝ} (hw : 0 ≤ w) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    vonNeumannEntropy (w • σ) = w * vonNeumannEntropy σ + Real.negMulLog w / Real.log 2 := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp [vonNeumannEntropy, Real.negMulLog]
  let hH := hσ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let d : ι → ℝ := hH.eigenvalues
  have hspec : σ = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ := hH.spectral_theorem
  have hwσ : w • σ = U * Matrix.diagonal (fun i => ((w * d i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal_real]
  have hdiag : (Matrix.diagonal fun i => ((w * d i : ℝ) : ℂ)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext i; simp
  have hsum_d : ∑ i : ι, d i = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq_one] at ht
    have hre := congrArg Complex.re ht.symm
    simpa [d] using hre
  rw [hwσ, vonNeumannEntropy_conj_isometry hU hdiag, vonNeumannEntropy_diagonal,
    vonNeumannEntropy_eq_sum_eigenvalues hH]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hsum_d, one_mul, add_div]
  ring

private theorem vonNeumannEntropy_eq_logb_card_sub_relativeEntropy [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    let π : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
    vonNeumannEntropy ρ =
      Real.logb 2 (Fintype.card ι) - relativeEntropyReal ρ π / Real.log 2 := by
  intro π
  have hπ_cfc : cfc Real.log π = (-Real.log (Fintype.card ι)) • (1 : Matrix ι ι ℂ) := by
    have hdiag : π = Matrix.diagonal fun _ : ι => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      ext i j; by_cases h : i = j <;> simp [π, h]
    rw [hdiag, cfc_diagonal_real Real.log]
    ext i j
    by_cases h : i = j
    · subst h; simp [Real.log_inv]
    · simp [h]
  have hrel : relativeEntropyReal ρ π =
      (ρ * cfc Real.log ρ).trace.re + Real.log (Fintype.card ι) := by
    rw [relativeEntropyReal, hπ_cfc, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ.trace_eq_one]
    simp only [Complex.real_smul, Complex.ofReal_re, mul_one, sub_neg_eq_add]
  rw [hrel, vonNeumannEntropy, Real.logb, add_div]
  ring

/-- **Bistochastic Kraus pinching monotonicity of von Neumann entropy:**
any trace-preserving unital Kraus family `K : α → Matrix ι ι ℂ` (`∑ Kₐᴴ Kₐ = 1` and
`∑ Kₐ Kₐᴴ = 1`) cannot decrease `vonNeumannEntropy`. -/
theorem vonNeumannEntropy_le_pinching [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1)
    (hKu : ∑ a ∈ s, K a * (K a)ᴴ = 1) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (∑ a ∈ s, K a * ρ * (K a)ᴴ) := by
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have ht := hρ.trace_eq_one
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at ht
    exact zero_ne_one ht
  let π : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hπ_real : π = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [π]
  have hπ_psd : π.PosSemidef := hπ_real ▸ PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  let σ := ∑ a ∈ s, K a * ρ * (K a)ᴴ
  have hσ_dens : IsDensityMatrix σ := by
    refine ⟨posSemidef_sum _ fun a _ => hρ.posSemidef.mul_mul_conjTranspose_same (K a), ?_⟩
    calc σ.trace = ∑ a ∈ s, ((K a)ᴴ * K a * ρ).trace := by
          rw [Matrix.trace_sum]
          exact Finset.sum_congr rfl fun a _ => by
            rw [Matrix.trace_mul_comm (K a * ρ) (K a)ᴴ, Matrix.mul_assoc]
      _ = ((∑ a ∈ s, (K a)ᴴ * K a) * ρ).trace := by rw [← Matrix.trace_sum, ← Finset.sum_mul]
      _ = 1 := by rw [hK, Matrix.one_mul, hρ.trace_eq_one]
  have hKπ : ∑ a ∈ s, K a * π * (K a)ᴴ = π := by
    have hmul : ∀ a ∈ s, K a * π * (K a)ᴴ = (Fintype.card ι : ℂ)⁻¹ • (K a * (K a)ᴴ) := fun a _ => by
      simp only [π, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl hmul, ← Finset.smul_sum, hKu]
  have hk := relativeEntropy_kraus_le s K hK hρ.posSemidef hπ_psd
  change relativeEntropy σ (∑ a ∈ s, K a * π * (K a)ᴴ) ≤ relativeEntropy ρ π at hk
  rw [hKπ] at hk
  have hsupp (A : Matrix ι ι ℂ) : SupportLE A π := fun v hv => by
    have hv0 : ((Fintype.card ι : ℂ)⁻¹) • v = 0 := by
      simpa only [π, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
    have hc : ((Fintype.card ι : ℂ)⁻¹) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    simp [smul_eq_zero.mp hv0 |>.resolve_left hc]
  rw [relativeEntropy_of_supportLE (hsupp σ), relativeEntropy_of_supportLE (hsupp ρ),
    WithTop.coe_le_coe] at hk
  rw [vonNeumannEntropy_eq_logb_card_sub_relativeEntropy hρ,
    vonNeumannEntropy_eq_logb_card_sub_relativeEntropy hσ_dens]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hk (Real.log_pos (by norm_num)).le) _

/-- Block-diagonal pinching on `ι ⊕ κ`: `S(ρ) ≤ S(ρ₁₁) + S(ρ₂₂)`. -/
theorem vonNeumannEntropy_le_submatrix_sum [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {ρ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤
      vonNeumannEntropy (ρ.submatrix Sum.inl Sum.inl) +
        vonNeumannEntropy (ρ.submatrix Sum.inr Sum.inr) := by
  let P : Bool → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := fun b =>
    if b then Matrix.fromBlocks 0 0 0 1 else Matrix.fromBlocks 1 0 0 0
  have hP_herm (b : Bool) : (P b).IsHermitian := by
    cases b <;>
    · change (P _ )ᴴ = _; simp [P, Matrix.fromBlocks_conjTranspose]
  have hP_sq (b : Bool) : P b * P b = P b := by
    cases b <;>
    · simp only [P, Bool.false_eq_true, ↓reduceIte, Matrix.fromBlocks_multiply, Matrix.mul_zero,
        Matrix.mul_one, add_zero, zero_add]
  have hP_sum : ∑ b : Bool, P b = 1 := by
    rw [Fintype.sum_bool]
    simp only [P, ↓reduceIte, Bool.false_eq_true, Matrix.fromBlocks_add, add_zero, zero_add]
    exact Matrix.fromBlocks_one
  have hK : ∑ b ∈ Finset.univ, (P b)ᴴ * P b = 1 := by
    simp_rw [fun b => (hP_herm b).eq, hP_sq]; exact hP_sum
  have hKu : ∑ b ∈ Finset.univ, P b * (P b)ᴴ = 1 := by
    simp_rw [fun b => (hP_herm b).eq, hP_sq]; exact hP_sum
  have hpinch := vonNeumannEntropy_le_pinching Finset.univ P hK hKu hρ
  have hblock : ∑ b ∈ Finset.univ, P b * ρ * (P b)ᴴ =
      Matrix.fromBlocks (ρ.submatrix Sum.inl Sum.inl) 0 0 (ρ.submatrix Sum.inr Sum.inr) := by
    rw [Fintype.sum_bool]
    simp only [P, ↓reduceIte, Bool.false_eq_true]
    ext (i | i) (j | j) <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hblock, vonNeumannEntropy_fromBlocks (hρ.posSemidef.isHermitian.submatrix Sum.inl)
    (hρ.posSemidef.isHermitian.submatrix Sum.inr)] at hpinch
  exact hpinch

/-- Block-diagonal pinching on `ι × X`: `S(ρ) ≤ ∑ x, S(ρ_x)`. -/
theorem vonNeumannEntropy_le_blockDiagonal_sum [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {ρ : Matrix (ι × X) (ι × X) ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤
      ∑ x : X, vonNeumannEntropy (ρ.submatrix (fun i => (i, x)) (fun i => (i, x))) := by
  let P (x : X) : Matrix (ι × X) (ι × X) ℂ :=
    Matrix.blockDiagonal fun y => if y = x then (1 : Matrix ι ι ℂ) else 0
  have hP_herm (x : X) : (P x).IsHermitian := by
    change (P x)ᴴ = P x
    rw [Matrix.blockDiagonal_conjTranspose]
    congr 1; funext y
    split_ifs <;> simp
  have hP_sq (x : X) : P x * P x = P x := by
    dsimp only [P]
    rw [← Matrix.blockDiagonal_mul]
    congr 1; funext y
    split_ifs <;> simp
  have hP_sum : ∑ x : X, P x = 1 := by
    ext ⟨i, y⟩ ⟨j, z⟩
    rw [Matrix.sum_apply]
    simp only [P, Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hyz : y = z
    · subst hyz
      rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx.symm]) (by simp)]
      simp [Matrix.one_apply]
    · simp only [hyz, ↓reduceIte, and_false]
      exact Finset.sum_eq_zero fun x _ => by simp
  have hK : ∑ x ∈ Finset.univ, (P x)ᴴ * P x = 1 := by
    simp_rw [fun x => (hP_herm x).eq, hP_sq]; exact hP_sum
  have hKu : ∑ x ∈ Finset.univ, P x * (P x)ᴴ = 1 := by
    simp_rw [fun x => (hP_herm x).eq, hP_sq]; exact hP_sum
  have hpinch := vonNeumannEntropy_le_pinching Finset.univ P hK hKu hρ
  have hP_entry (x : X) (a b : ι × X) :
      P x a b = if a.2 = x ∧ b = a then 1 else 0 := by
    rcases a with ⟨i, y⟩
    rcases b with ⟨j, z⟩
    simp only [P, Matrix.blockDiagonal_apply, Prod.mk.injEq]
    by_cases hyz : y = z
    · subst hyz
      by_cases hyx : y = x <;> by_cases hij : i = j <;>
        simp [hyx, hij, Matrix.one_apply, Ne.symm]
    · simp [hyz, Ne.symm hyz]
  have hP_mul_left (x : X) (A : Matrix (ι × X) (ι × X) ℂ) (a b : ι × X) :
      (P x * A) a b = if a.2 = x then A a b else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a
      (fun c _ h => by simp [hP_entry, h]) (by simp)]
    simp [hP_entry]
  have h_mul_P_right (x : X) (A : Matrix (ι × X) (ι × X) ℂ) (a b : ι × X) :
      (A * P x) a b = if b.2 = x then A a b else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b
      (fun c _ h => by simp [hP_entry, Ne.symm h]) (by simp)]
    by_cases hb : b.2 = x <;> simp [hP_entry, hb]
  have hblock : ∑ x ∈ Finset.univ, P x * ρ * (P x)ᴴ =
      Matrix.blockDiagonal (fun x => ρ.submatrix (fun i => (i, x)) (fun i => (i, x))) := by
    ext ⟨i, y⟩ ⟨j, z⟩
    rw [Matrix.sum_apply]
    have hterm (x : X) : (P x * ρ * (P x)ᴴ) (i, y) (j, z) =
        if y = x ∧ z = x then ρ (i, y) (j, z) else 0 := by
      rw [(hP_herm x).eq, h_mul_P_right, hP_mul_left]
      by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz]
    simp_rw [hterm, Matrix.blockDiagonal_apply, Matrix.submatrix_apply]
    by_cases hyz : y = z
    · subst hyz
      rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx.symm]) (by simp)]
      simp
    · simp only [hyz, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun ⟨h1, h2⟩ => hyz (h1.trans h2.symm))
  rw [hblock, vonNeumannEntropy_blockDiagonal _ fun x => hρ.posSemidef.isHermitian.submatrix _]
    at hpinch
  exact hpinch

end PinchingEntropy

section SuperpositionState

variable {ι Q₁ Q₂ A₁ A₂ : Type*}

/-- Pure server-superposition state for a 2-server database encoding `(f₁, f₂)`:
`|ψ_x⟩ = √w₁ ∑_{q₁} √(π₁ q₁) |inl(f₁ q₁ x, q₁)⟩ + √w₂ ∑_{q₂} √(π₂ q₂) |inr(f₂ q₂ x, q₂)⟩`. -/
@[expose] noncomputable def twoServerSuperposition [DecidableEq A₁] [DecidableEq A₂]
    (π₁ : PMF Q₁) (π₂ : PMF Q₂) (f₁ : Q₁ → (ι → Bool) → A₁) (f₂ : Q₂ → (ι → Bool) → A₂)
    (w₁ w₂ : ℝ) (x : ι → Bool) : EuclideanSpace ℂ ((A₁ × Q₁) ⊕ (A₂ × Q₂)) :=
  WithLp.toLp 2 fun z => match z with
    | Sum.inl (b₁, q₁) =>
        if b₁ = f₁ q₁ x then ((Real.sqrt w₁ * Real.sqrt (π₁ q₁).toReal : ℝ) : ℂ) else 0
    | Sum.inr (b₂, q₂) =>
        if b₂ = f₂ q₂ x then ((Real.sqrt w₂ * Real.sqrt (π₂ q₂).toReal : ℝ) : ℂ) else 0

theorem norm_twoServerSuperposition [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    [DecidableEq A₁] [DecidableEq A₂]
    (π₁ : PMF Q₁) (π₂ : PMF Q₂) (f₁ : Q₁ → (ι → Bool) → A₁) (f₂ : Q₂ → (ι → Bool) → A₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (x : ι → Bool) :
    ‖twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x‖ = 1 := by
  have hsq : ‖twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right]
    have h1 : ∑ q₁ : Q₁, ∑ b₁ : A₁,
        ‖(twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x).ofLp (Sum.inl (b₁, q₁))‖ ^ 2 = w₁ := by
      have hq (q₁ : Q₁) : ∑ b₁ : A₁,
          ‖(twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x).ofLp (Sum.inl (b₁, q₁))‖ ^ 2 =
          w₁ * (π₁ q₁).toReal := by
        rw [Finset.sum_eq_single (f₁ q₁ x) (fun b _ hb => by simp [twoServerSuperposition, hb])
          (by simp)]
        simp only [twoServerSuperposition, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          mul_pow, Real.sq_sqrt hw₁, Real.sq_sqrt ENNReal.toReal_nonneg]
      simp_rw [hq, ← Finset.mul_sum, sum_toReal, mul_one]
    have h2 : ∑ q₂ : Q₂, ∑ b₂ : A₂,
        ‖(twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x).ofLp (Sum.inr (b₂, q₂))‖ ^ 2 = w₂ := by
      have hq (q₂ : Q₂) : ∑ b₂ : A₂,
          ‖(twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x).ofLp (Sum.inr (b₂, q₂))‖ ^ 2 =
          w₂ * (π₂ q₂).toReal := by
        rw [Finset.sum_eq_single (f₂ q₂ x) (fun b _ hb => by simp [twoServerSuperposition, hb])
          (by simp)]
        simp only [twoServerSuperposition, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          mul_pow, Real.sq_sqrt hw₂, Real.sq_sqrt ENNReal.toReal_nonneg]
      simp_rw [hq, ← Finset.mul_sum, sum_toReal, mul_one]
    rw [h1, h2, hw]
  nlinarith [norm_nonneg (twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x)]

theorem sqrt_div_mul_sqrt_mul_sqrt {m p w : ℝ} (hm : 0 ≤ m) (hp : 0 < p) :
    Real.sqrt (m / p) * (Real.sqrt w * Real.sqrt p) = Real.sqrt m * Real.sqrt w := by
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [Real.sqrt_div hm]
  field_simp [hs]

theorem mat_mul_pureState_mul_conjTranspose {α β : Type*} [Fintype β]
    (A : Matrix α β ℂ) (v : EuclideanSpace ℂ β) :
    A * pureState v * Aᴴ = pureState (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private noncomputable def singleSideState [DecidableEq A₁]
    (π : PMF Q₁) (f : Q₁ → (ι → Bool) → A₁) (x : ι → Bool) :
    EuclideanSpace ℂ (A₁ × Q₁) :=
  WithLp.toLp 2 fun (b, q) =>
    if b = f q x then ((Real.sqrt (π q).toReal : ℝ) : ℂ) else 0

private theorem entropy_pure_submatrix_singleSide [Fintype ι] [DecidableEq ι]
    [Fintype Q₁] [Fintype A₁] [DecidableEq Q₁] [DecidableEq A₁]
    (π : PMF Q₁) (f : Q₁ → (ι → Bool) → A₁) (p : PMF (ι → Bool)) :
    let σ := ∑ x : ι → Bool, (p x).toReal • pureState (singleSideState π f x)
    IsDensityMatrix σ ∧ vonNeumannEntropy σ ≤ entropy π + Real.logb 2 (Fintype.card A₁) := by
  classical
  intro σ
  have hψ₁ (x : ι → Bool) : ‖singleSideState π f x‖ = 1 := by
    have hsq : ‖singleSideState π f x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      have hq (q : Q₁) : ∑ b : A₁, ‖(singleSideState π f x).ofLp (b, q)‖ ^ 2 = (π q).toReal := by
        rw [Finset.sum_eq_single (f q x) (fun b _ hb => by simp [singleSideState, hb]) (by simp)]
        simp [singleSideState, Real.sq_sqrt ENNReal.toReal_nonneg]
      simp_rw [hq, sum_toReal]
    nlinarith [norm_nonneg (singleSideState π f x)]
  have hσ : IsDensityMatrix σ := by
    change IsDensityMatrix (∑ x : ι → Bool, (p x).toReal • pureState (singleSideState π f x))
    rw [← partialTraceRight_classicalQuantumState p (fun x => pureState (singleSideState π f x))]
    exact (isDensityMatrix_classicalQuantumState p
      (fun x => isDensityMatrix_pureState (hψ₁ x))).partialTraceRight
  have hpinch := vonNeumannEntropy_le_blockDiagonal_sum hσ
  have hblock (q : Q₁) :
      σ.submatrix (fun b => (b, q)) (fun b => (b, q)) =
        (π q).toReal • ∑ x : ι → Bool, (p x).toReal • pureState (ket (f q x)) := by
    ext b b'
    simp only [σ, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
      pureState_apply, Complex.real_smul, singleSideState, ket_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hb : b = f q x <;> by_cases hb' : b' = f q x
    · subst hb hb'
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, mul_one, star_one]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      ring
    · simp [hb, hb']
    · simp [hb, hb']
    · simp [hb, hb']
  have hτ (q : Q₁) :
      IsDensityMatrix (∑ x : ι → Bool, (p x).toReal • pureState (ket (f q x))) := by
    rw [← partialTraceRight_classicalQuantumState p (fun x => pureState (ket (f q x)))]
    exact (isDensityMatrix_classicalQuantumState p
      (fun x => isDensityMatrix_pureState (norm_ket (f q x)))).partialTraceRight
  have hent_block (q : Q₁) :
      vonNeumannEntropy (σ.submatrix (fun b => (b, q)) (fun b => (b, q))) ≤
        (π q).toReal * Real.logb 2 (Fintype.card A₁) +
          Real.negMulLog (π q).toReal / Real.log 2 := by
    rw [hblock q, vonNeumannEntropy_smul_of_isDensityMatrix ENNReal.toReal_nonneg (hτ q)]
    have hle := vonNeumannEntropy_le_logb_card (hτ q)
    linarith [mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := π q))]
  have hsum_ent := hpinch.trans (Finset.sum_le_sum fun q _ => hent_block q)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul, ← Finset.sum_div,
    ← entropy_eq_sum] at hsum_ent
  exact ⟨hσ, by linarith⟩

private theorem submatrix_twoServer_sum_pureState {ι ℋ A Q : Type*}
    [Fintype ι] [DecidableEq ι] (p : PMF (ι → Bool)) {w : ℝ} (hw : 0 ≤ w)
    (ψ : (ι → Bool) → EuclideanSpace ℂ ℋ) (φ : (ι → Bool) → EuclideanSpace ℂ (A × Q))
    (s : A × Q → ℋ) (hs : ∀ x z, (ψ x).ofLp (s z) = (Real.sqrt w : ℂ) * (φ x).ofLp z) :
    (∑ x : ι → Bool, (p x).toReal • pureState (ψ x)).submatrix s s =
      w • ∑ x : ι → Bool, (p x).toReal • pureState (φ x) := by
  have hsq : (Real.sqrt w : ℂ) * star (Real.sqrt w : ℂ) = (w : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply,
    Complex.real_smul, hs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ((p x).toReal : ℂ) * (((Real.sqrt w : ℂ) * (φ x).ofLp u) *
          star ((Real.sqrt w : ℂ) * (φ x).ofLp v))
      = ((p x).toReal : ℂ) * (((Real.sqrt w : ℂ) * star (Real.sqrt w : ℂ)) *
          ((φ x).ofLp u * star ((φ x).ofLp v))) := by
        rw [star_mul']; ring
    _ = (w : ℂ) * (((p x).toReal : ℂ) * ((φ x).ofLp u * star ((φ x).ofLp v))) := by
        rw [hsq]; ring

/-- **Superposition entropy upper bound:** for any prior `p : PMF (ι → Bool)` and weights
`w₁, w₂ ≥ 0` with `w₁ + w₂ = 1`, the von Neumann entropy of the mixture of
`twoServerSuperposition` states is at most
`h₂(w₁) + w₁ (H(π₁) + log₂ |A₁|) + w₂ (H(π₂) + log₂ |A₂|)`. -/
theorem twoServer_superposition_entropy_le [Fintype ι] [DecidableEq ι]
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [Fintype A₁] [Fintype A₂] [DecidableEq A₁] [DecidableEq A₂]
    (π₁ : PMF Q₁) (π₂ : PMF Q₂) (f₁ : Q₁ → (ι → Bool) → A₁) (f₂ : Q₂ → (ι → Bool) → A₂)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (p : PMF (ι → Bool)) :
    vonNeumannEntropy (∑ x : ι → Bool, (p x).toReal •
        pureState (twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x)) ≤
      Real.binEntropy w₁ / Real.log 2 +
        w₁ * (entropy π₁ + Real.logb 2 (Fintype.card A₁)) +
        w₂ * (entropy π₂ + Real.logb 2 (Fintype.card A₂)) := by
  classical
  let ρbar :=
    ∑ x : ι → Bool, (p x).toReal • pureState (twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x)
  have hρbar : IsDensityMatrix ρbar := by
    change IsDensityMatrix
      (∑ x : ι → Bool, (p x).toReal • pureState (twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x))
    rw [← partialTraceRight_classicalQuantumState p
      (fun x => pureState (twoServerSuperposition π₁ π₂ f₁ f₂ w₁ w₂ x))]
    exact (isDensityMatrix_classicalQuantumState p (fun x => isDensityMatrix_pureState
      (norm_twoServerSuperposition π₁ π₂ f₁ f₂ hw₁ hw₂ hw x))).partialTraceRight
  have hpinch := vonNeumannEntropy_le_submatrix_sum hρbar
  obtain ⟨hσ₁, he₁⟩ := entropy_pure_submatrix_singleSide π₁ f₁ p
  obtain ⟨hσ₂, he₂⟩ := entropy_pure_submatrix_singleSide π₂ f₂ p
  have hsub₁ : ρbar.submatrix Sum.inl Sum.inl =
      w₁ • ∑ x : ι → Bool, (p x).toReal • pureState (singleSideState π₁ f₁ x) :=
    submatrix_twoServer_sum_pureState p hw₁ _ (fun x => singleSideState π₁ f₁ x) Sum.inl
      fun x z => by
        rcases z with ⟨b, q⟩
        dsimp only [twoServerSuperposition, singleSideState]
        split_ifs <;> simp [Complex.ofReal_mul]
  have hsub₂ : ρbar.submatrix Sum.inr Sum.inr =
      w₂ • ∑ x : ι → Bool, (p x).toReal • pureState (singleSideState π₂ f₂ x) :=
    submatrix_twoServer_sum_pureState p hw₂ _ (fun x => singleSideState π₂ f₂ x) Sum.inr
      fun x z => by
        rcases z with ⟨b, q⟩
        dsimp only [twoServerSuperposition, singleSideState]
        split_ifs <;> simp [Complex.ofReal_mul]
  rw [hsub₁, hsub₂, vonNeumannEntropy_smul_of_isDensityMatrix hw₁ hσ₁,
    vonNeumannEntropy_smul_of_isDensityMatrix hw₂ hσ₂] at hpinch
  have hw2 : w₂ = 1 - w₁ := by linarith
  have hbin : Real.binEntropy w₁ / Real.log 2 =
      Real.negMulLog w₁ / Real.log 2 + Real.negMulLog w₂ / Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hw2, add_div]
  have hm₁ := mul_le_mul_of_nonneg_left he₁ hw₁
  have hm₂ := mul_le_mul_of_nonneg_left he₂ hw₂
  linarith

end SuperpositionState

end Cslib.Crypto.Protocols.PIR
