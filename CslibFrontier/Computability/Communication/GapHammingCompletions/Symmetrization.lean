/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.FactorizationNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Symmetrization and Walsh–Hadamard Trace-Norm Inequality

This module constructs the group-averaged hypercube symmetrization `symmetrizeMatrix M` over all
XOR shifts and coordinate permutations (`BitString n × Equiv.Perm (Fin n)`), proves that:

* `symmetrizeMatrix M` is radial (depends only on `hammingDist x y`, hence XOR-invariant
  `symmetrizeMatrix M x y = f (x + y)`);
* pointwise inequalities and equalities on Hamming-distance shells pass through
  `symmetrizeMatrix` (`symmetrizeMatrix_le_of_forall_le`, `le_symmetrizeMatrix_of_forall_le`,
  `symmetrizeMatrix_eq_of_forall_eq`);
* symmetrization does not increase trace norm (`traceNorm_symmetrizeMatrix_le`);
* any XOR-invariant matrix `A x y = f (x + y)` satisfies
  `2 ^ n * ∑ S, |fourierCoeff f S| ≤ ‖A‖_tr` (`two_pow_mul_sum_abs_fourierCoeff_le_traceNorm`),
  via the Hermitian unitary Walsh–Hadamard multiplier matrix `walshSignMatrix`;
* normalized trace norm is bounded above by `γ₂` (`traceNorm_div_two_pow_le_gamma2Norm`).

## Main definitions

* `Cslib.Communication.symmetrizeMatrix`: group-averaged hypercube symmetrization of a real matrix.

## Main results

* `Cslib.Communication.symmetrizeMatrix_eq_of_hammingDist_eq`: radiality of `symmetrizeMatrix`.
* `Cslib.Communication.symmetrizeMatrix_eq_add_zero`: XOR-invariance of `symmetrizeMatrix`.
* `Cslib.Communication.symmetrizeMatrix_le_of_forall_le`,
  `Cslib.Communication.le_symmetrizeMatrix_of_forall_le`,
  `Cslib.Communication.symmetrizeMatrix_eq_of_forall_eq`: entrywise bounds and equalities on
  Hamming-distance shells.
* `Cslib.Communication.traceNorm_symmetrizeMatrix_le`: trace-norm contraction under symmetrization.
* `Cslib.Communication.two_pow_mul_sum_abs_fourierCoeff_le_traceNorm`: Walsh–Hadamard Fourier `ℓ₁`
  lower bound on trace norm.
* `Cslib.Communication.traceNorm_div_two_pow_le_gamma2Norm`: `‖M‖_tr / 2 ^ n ≤ γ₂(M)`.

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString
open scoped BigOperators MatrixOrder

variable {n : ℕ}

/-- Permute and XOR-shift a bitstring: `(z, π) · x := fun i => (x + z) (π i)`. -/
private def cubeAction (z : BitString n) (π : Equiv.Perm (Fin n)) (x : BitString n) :
    BitString n :=
  fun i => (x + z) (π i)

private def cubeActionEquiv (z : BitString n) (π : Equiv.Perm (Fin n)) :
    BitString n ≃ BitString n where
  toFun := cubeAction z π
  invFun := fun y i => y (π.symm i) + z i
  left_inv x := funext fun i => by
    simp only [cubeAction, Equiv.apply_symm_apply, Pi.add_apply, Bool.add_eq_xor]
    cases x i <;> cases z i <;> rfl
  right_inv y := funext fun i => by
    simp only [cubeAction, Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
    cases y i <;> cases z (π i) <;> rfl

private theorem hammingDist_cubeAction (z : BitString n) (π : Equiv.Perm (Fin n))
    (x y : BitString n) :
    hammingDist (cubeAction z π x) (cubeAction z π y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, fun heq => hi.2 ?_⟩
    simp only [cubeAction, Pi.add_apply, heq]
  · intro _ _ _ _ h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, fun heq => hj.2 ?_⟩
    simp only [cubeAction, Pi.add_apply, Equiv.apply_symm_apply, Bool.add_eq_xor] at heq
    cases h1 : x j <;> cases h2 : y j <;> cases h3 : z j <;> simp_all

private theorem exists_cubeAction_eq_of_hammingDist_eq {x₁ y₁ x₂ y₂ : BitString n}
    (h : hammingDist x₁ y₁ = hammingDist x₂ y₂) :
    ∃ (z : BitString n) (π : Equiv.Perm (Fin n)),
      cubeAction z π x₁ = x₂ ∧ cubeAction z π y₁ = y₂ := by
  let S₁ : Finset (Fin n) := univ.filter fun i => x₁ i ≠ y₁ i
  let S₂ : Finset (Fin n) := univ.filter fun i => x₂ i ≠ y₂ i
  have hcard : S₁.card = S₂.card := h
  let eS : S₂ ≃ S₁ := (Fintype.equivOfCardEq (by simp [Fintype.card_coe, hcard])).symm
  have hcompl : Fintype.card (S₁ᶜ : Finset (Fin n)) = Fintype.card (S₂ᶜ : Finset (Fin n)) := by
    simp only [Fintype.card_coe, card_compl, Fintype.card_fin]
    omega
  let eC : (S₂ᶜ : Finset (Fin n)) ≃ (S₁ᶜ : Finset (Fin n)) :=
    (Fintype.equivOfCardEq hcompl).symm
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ S₂ then (eS ⟨i, hi⟩).val else (eC ⟨i, mem_compl.mpr hi⟩).val
      invFun := fun j =>
        if hj : j ∈ S₁ then (eS.symm ⟨j, hj⟩).val else (eC.symm ⟨j, mem_compl.mpr hj⟩).val
      left_inv := fun i => by
        by_cases hi : i ∈ S₂
        · have h1 : (eS ⟨i, hi⟩).val ∈ S₁ := (eS ⟨i, hi⟩).property
          simp only [hi, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have h1 : (eC ⟨i, mem_compl.mpr hi⟩).val ∉ S₁ :=
            mem_compl.mp (eC ⟨i, mem_compl.mpr hi⟩).property
          simp only [hi, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases hj : j ∈ S₁
        · have h1 : (eS.symm ⟨j, hj⟩).val ∈ S₂ := (eS.symm ⟨j, hj⟩).property
          simp only [hj, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have h1 : (eC.symm ⟨j, mem_compl.mpr hj⟩).val ∉ S₂ :=
            mem_compl.mp (eC.symm ⟨j, mem_compl.mpr hj⟩).property
          simp only [hj, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.apply_symm_apply] }
  let z : BitString n := fun j => x₁ j + x₂ (π.symm j)
  refine ⟨z, π, ?_, ?_⟩
  · funext i
    simp only [cubeAction, z, Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
    cases x₁ (π i) <;> cases x₂ i <;> rfl
  · funext i
    simp only [cubeAction, z, Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
    by_cases hi : i ∈ S₂
    · have h1 : π i ∈ S₁ := by
        simp only [π, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact (eS ⟨i, hi⟩).property
      have hne1 : x₁ (π i) ≠ y₁ (π i) := (mem_filter.mp h1).2
      have hne2 : x₂ i ≠ y₂ i := (mem_filter.mp hi).2
      cases hx1 : x₁ (π i) <;> cases hy1 : y₁ (π i) <;> cases hx2 : x₂ i <;> cases hy2 : y₂ i <;>
        simp_all
    · have h1 : π i ∉ S₁ := by
        simp only [π, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact mem_compl.mp (eC ⟨i, mem_compl.mpr hi⟩).property
      have heq1 : x₁ (π i) = y₁ (π i) :=
        not_ne_iff.mp fun hc => h1 (mem_filter.mpr ⟨mem_univ _, hc⟩)
      have heq2 : x₂ i = y₂ i := not_ne_iff.mp fun hc => hi (mem_filter.mpr ⟨mem_univ _, hc⟩)
      cases hx1 : x₁ (π i) <;> cases hy1 : y₁ (π i) <;> cases hx2 : x₂ i <;> cases hy2 : y₂ i <;>
        simp_all

/-- Group-averaged hypercube symmetrization of a real matrix `M` over all XOR shifts and
coordinate permutations. -/
noncomputable def symmetrizeMatrix (M : Matrix (BitString n) (BitString n) ℝ) :
    Matrix (BitString n) (BitString n) ℝ :=
  ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ •
    ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
      M.submatrix (cubeAction z π) (cubeAction z π)

/-- `symmetrizeMatrix M` depends only on the Hamming distance between its row and column indices.
-/
theorem symmetrizeMatrix_eq_of_hammingDist_eq (M : Matrix (BitString n) (BitString n) ℝ)
    {x₁ y₁ x₂ y₂ : BitString n} (h : hammingDist x₁ y₁ = hammingDist x₂ y₂) :
    symmetrizeMatrix M x₁ y₁ = symmetrizeMatrix M x₂ y₂ := by
  obtain ⟨z₀, π₀, hx, hy⟩ := exists_cubeAction_eq_of_hammingDist_eq h
  simp only [symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    smul_eq_mul]
  congr 1
  have hcomp : ∀ (z : BitString n) (π : Equiv.Perm (Fin n)) (u : BitString n),
      cubeAction z π (cubeAction z₀ π₀ u) =
        cubeAction (z₀ + fun j => z (π₀.symm j)) (π₀ * π) u := fun z π u => by
    funext i
    simp only [cubeAction, Pi.add_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.symm_apply_apply, Bool.add_eq_xor]
    cases u (π₀ (π i)) <;> cases z₀ (π₀ (π i)) <;> cases z (π i) <;> rfl
  rw [← hx, ← hy]
  simp_rw [hcomp]
  let e : (BitString n × Equiv.Perm (Fin n)) ≃ (BitString n × Equiv.Perm (Fin n)) :=
    { toFun := fun p => (z₀ + fun j => p.1 (π₀.symm j), π₀ * p.2)
      invFun := fun q => (fun i => (q.1 + z₀) (π₀ i), π₀⁻¹ * q.2)
      left_inv := fun ⟨z, π⟩ => Prod.ext
        (funext fun i => by
          simp only [Pi.add_apply, Equiv.symm_apply_apply, Bool.add_eq_xor]
          cases z₀ (π₀ i) <;> cases z i <;> rfl)
        (by simp)
      right_inv := fun ⟨z, π⟩ => Prod.ext
        (funext fun j => by
          simp only [Pi.add_apply, Equiv.apply_symm_apply, Bool.add_eq_xor]
          cases z₀ j <;> cases z j <;> rfl)
        (by simp) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- `symmetrizeMatrix M` is XOR-invariant: its `(x, y)` entry depends only on `x + y`. -/
theorem symmetrizeMatrix_eq_add_zero (M : Matrix (BitString n) (BitString n) ℝ) :
    symmetrizeMatrix M = Matrix.of fun x y : BitString n => symmetrizeMatrix M (x + y) 0 :=
  Matrix.ext fun x y => symmetrizeMatrix_eq_of_hammingDist_eq M (by
    rw [hammingDist_eq_hammingNorm_add, hammingDist_zero_right])

/-- Entrywise upper bound preserved by `symmetrizeMatrix` on a Hamming-distance shell. -/
theorem symmetrizeMatrix_le_of_forall_le {M : Matrix (BitString n) (BitString n) ℝ} {c : ℝ}
    {x y : BitString n} (h : ∀ x' y', hammingDist x' y' = hammingDist x y → M x' y' ≤ c) :
    symmetrizeMatrix M x y ≤ c := by
  simp only [symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    smul_eq_mul]
  have hpos : (0 : ℝ) < (2 ^ n * n.factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hsum : ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
      M (cubeAction z π x) (cubeAction z π y) ≤
      ((2 ^ n * n.factorial : ℕ) : ℝ) * c := by
    calc ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n), M (cubeAction z π x) (cubeAction z π y)
        ≤ ∑ _z : BitString n, ∑ _π : Equiv.Perm (Fin n), c :=
          sum_le_sum fun z _ => sum_le_sum fun π _ => h _ _ (hammingDist_cubeAction z π x y)
      _ = ((2 ^ n * n.factorial : ℕ) : ℝ) * c := by
          simp only [sum_const, card_univ, BitString.card, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  calc ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * _
      ≤ ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * (((2 ^ n * n.factorial : ℕ) : ℝ) * c) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Entrywise lower bound preserved by `symmetrizeMatrix` on a Hamming-distance shell. -/
theorem le_symmetrizeMatrix_of_forall_le {M : Matrix (BitString n) (BitString n) ℝ} {c : ℝ}
    {x y : BitString n} (h : ∀ x' y', hammingDist x' y' = hammingDist x y → c ≤ M x' y') :
    c ≤ symmetrizeMatrix M x y := by
  have hneg : symmetrizeMatrix (-M) x y = -symmetrizeMatrix M x y := by
    simp only [symmetrizeMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
      Matrix.neg_apply, sum_neg_distrib, smul_eq_mul, mul_neg]
  have hle := symmetrizeMatrix_le_of_forall_le (M := -M) (c := -c) fun x' y' hd =>
    neg_le_neg (h x' y' hd)
  rw [hneg] at hle
  exact le_of_neg_le_neg hle

/-- Constant value on a Hamming-distance shell is preserved by `symmetrizeMatrix`. -/
theorem symmetrizeMatrix_eq_of_forall_eq {M : Matrix (BitString n) (BitString n) ℝ} {c : ℝ}
    {x y : BitString n} (h : ∀ x' y', hammingDist x' y' = hammingDist x y → M x' y' = c) :
    symmetrizeMatrix M x y = c :=
  le_antisymm
    (symmetrizeMatrix_le_of_forall_le fun x' y' hd => (h x' y' hd).le)
    (le_symmetrizeMatrix_of_forall_le fun x' y' hd => (h x' y' hd).ge)

private theorem traceNorm_sum_le {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem traceNorm_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (e : ι ≃ ι) :
    (A.submatrix e e).traceNorm = A.traceNorm := by
  let P : Matrix ι ι ℂ := Matrix.of fun i j => if j = e i then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, eq_comm]
    · intro k _ hk
      have hne : i ≠ e k := fun h => hk (by simp [h])
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsub : A.submatrix e e = P * A * Pᴴ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (e j)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsub, Matrix.traceNorm_isometry_conj hP]

/-- Hypercube symmetrization does not increase the matrix trace norm. -/
theorem traceNorm_symmetrizeMatrix_le (M : Matrix (BitString n) (BitString n) ℝ) :
    ((symmetrizeMatrix M).map Complex.ofReal).traceNorm ≤ (M.map Complex.ofReal).traceNorm := by
  have hmap : (symmetrizeMatrix M).map Complex.ofReal =
      ((((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
          (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π) := by
    ext x y
    simp [symmetrizeMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.submatrix_apply]
  rw [hmap, Matrix.traceNorm_smul]
  have hpos : (0 : ℝ) < (2 ^ n * n.factorial : ℕ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.two_pow_pos n) (Nat.factorial_pos n))
  have hnorm_c : ‖((((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)‖ =
      ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [hnorm_c]
  have hsum : (∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
      (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm ≤
      ((2 ^ n * n.factorial : ℕ) : ℝ) * (M.map Complex.ofReal).traceNorm := by
    calc (∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
            (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm
        ≤ ∑ z : BitString n, (∑ π : Equiv.Perm (Fin n),
            (M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm :=
          traceNorm_sum_le _ _
      _ ≤ ∑ z : BitString n, ∑ π : Equiv.Perm (Fin n),
            ((M.map Complex.ofReal).submatrix (cubeAction z π) (cubeAction z π)).traceNorm :=
          sum_le_sum fun _ _ => traceNorm_sum_le _ _
      _ = ∑ _z : BitString n, ∑ _π : Equiv.Perm (Fin n), (M.map Complex.ofReal).traceNorm :=
          sum_congr rfl fun z _ => sum_congr rfl fun π _ =>
            traceNorm_submatrix_equiv (M.map Complex.ofReal) (cubeActionEquiv z π)
      _ = ((2 ^ n * n.factorial : ℕ) : ℝ) * (M.map Complex.ofReal).traceNorm := by
          simp only [sum_const, card_univ, BitString.card, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  calc ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * _
      ≤ ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ *
          (((2 ^ n * n.factorial : ℕ) : ℝ) * (M.map Complex.ofReal).traceNorm) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    _ = (M.map Complex.ofReal).traceNorm := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Casting a real Fourier character `chi ℝ S x` to `ℂ` yields `chi ℂ S x`. -/
private theorem chi_real_cast (S : Finset (Fin n)) (x : BitString n) :
    ((chi ℝ S x : ℝ) : ℂ) = chi ℂ S x := by
  simp only [chi, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- Walsh–Hadamard multiplier matrix `V_{x,y} = 2^{-n} ∑_S sgn(S) χ_S(x) χ_S(y)`. -/
private noncomputable def walshSignMatrix (sgn : Finset (Fin n) → ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun x y => ((2 ^ n : ℂ)⁻¹) * ∑ S : Finset (Fin n), sgn S * chi ℂ S x * chi ℂ S y

private theorem walshSignMatrix_isHermitian {sgn : Finset (Fin n) → ℂ}
    (hconj : ∀ S, starRingEnd ℂ (sgn S) = sgn S) : (walshSignMatrix sgn).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, walshSignMatrix, Matrix.of_apply, Complex.star_def,
    map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  have hchi : ∀ z : BitString n, starRingEnd ℂ (chi ℂ S z) = chi ℂ S z := fun z => by
    rw [← chi_real_cast S z, Complex.conj_ofReal]
  rw [hconj, hchi, hchi]
  ring

private theorem walshSignMatrix_mem_unitaryGroup {sgn : Finset (Fin n) → ℂ}
    (hconj : ∀ S, starRingEnd ℂ (sgn S) = sgn S) (hsq : ∀ S, sgn S * sgn S = 1) :
    walshSignMatrix sgn ∈ unitaryGroup (BitString n) ℂ := by
  refine (walshSignMatrix_isHermitian hconj).mem_unitaryGroup_of_mul_self ?_
  ext x z
  simp only [Matrix.mul_apply, walshSignMatrix, Matrix.of_apply, Matrix.one_apply]
  have hexp :
      ∑ y : BitString n,
        ((2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), sgn S * chi ℂ S x * chi ℂ S y) *
        ((2 ^ n : ℂ)⁻¹ * ∑ T : Finset (Fin n), sgn T * chi ℂ T y * chi ℂ T z) =
      ((2 ^ n : ℂ)⁻¹ * (2 ^ n : ℂ)⁻¹) *
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          (sgn S * sgn T * chi ℂ S x * chi ℂ T z) * ∑ y : BitString n, chi ℂ S y * chi ℂ T y := by
    sum_ring
  rw [hexp]
  have horth : ∀ S T : Finset (Fin n),
      ∑ y : BitString n, chi ℂ S y * chi ℂ T y = if S = T then (2 : ℂ) ^ n else 0 := fun S T => by
    have hR := expect_chi_mul_chi S T
    rw [expect_eq_sum_div_card, card_univ, BitString.card] at hR
    have h2n : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
    have hsumR : ∑ y : BitString n, chi ℝ S y * chi ℝ T y =
        if S = T then (2 : ℝ) ^ n else 0 := by
      split_ifs at hR ⊢ with hST
      · exact (div_eq_one_iff_eq h2n).mp (by simpa using hR)
      · exact (div_eq_zero_iff.mp (by simpa using hR)).resolve_right h2n
    have hcast := congrArg Complex.ofReal hsumR
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, chi_real_cast, apply_ite Complex.ofReal,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] using hcast
  simp only [horth, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hsum_chi : ∑ S : Finset (Fin n), chi ℂ S x * chi ℂ S z =
      if x = z then (2 : ℂ) ^ n else 0 := by
    have hR := sum_chi_mul_chi x z
    rw [Fintype.card_fin] at hR
    have hcast := congrArg Complex.ofReal hR
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, chi_real_cast, apply_ite Complex.ofReal,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] using hcast
  have hsimp :
      ∑ S : Finset (Fin n), sgn S * sgn S * chi ℂ S x * chi ℂ S z * (2 : ℂ) ^ n =
      (2 : ℂ) ^ n * ∑ S : Finset (Fin n), chi ℂ S x * chi ℂ S z := by
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [hsq S, one_mul]
    ring
  rw [hsimp, hsum_chi]
  have h2nc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  split_ifs with hxz
  · field_simp [h2nc]
  · simp

private theorem trace_walshSignMatrix_mul_xor (sgn : Finset (Fin n) → ℂ) (f : BitString n → ℝ) :
    (walshSignMatrix sgn *
      (Matrix.of fun x y : BitString n => f (x + y)).map Complex.ofReal).trace =
      (2 : ℂ) ^ n * ∑ S : Finset (Fin n), sgn S * (fourierCoeff f S : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, walshSignMatrix, Matrix.of_apply,
    Matrix.map_apply]
  have hcomm : ∀ x y : BitString n, f (y + x) = f (x + y) := fun x y => by rw [add_comm]
  simp_rw [hcomm]
  have hstep1 :
      ∑ x : BitString n, ∑ y : BitString n,
        ((2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), sgn S * chi ℂ S x * chi ℂ S y) * (f (x + y) : ℂ) =
      (2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n), sgn S *
        ∑ x : BitString n, ∑ y : BitString n, (f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y) := by
    sum_ring
  rw [hstep1]
  have hinner : ∀ S : Finset (Fin n),
      ∑ x : BitString n, ∑ y : BitString n, (f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y) =
        (2 : ℂ) ^ n * ((2 : ℂ) ^ n * (fourierCoeff f S : ℂ)) := fun S => by
    have hxy : ∀ x : BitString n,
        ∑ y : BitString n, (f (x + y) : ℂ) * (chi ℂ S x * chi ℂ S y) =
          ∑ w : BitString n, (f w : ℂ) * chi ℂ S w := fun x =>
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by simp only [Equiv.coe_addLeft, chi_add]
    simp_rw [hxy, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    have hfS := fourierCoeff_eq_sum f S
    rw [Fintype.card_fin] at hfS
    have hsumR : ∑ w : BitString n, f w * chi ℝ S w = (2 : ℝ) ^ n * fourierCoeff f S := by
      rw [hfS, mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero)]
    have hcast := congrArg Complex.ofReal hsumR
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, chi_real_cast, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using hcast
  simp_rw [hinner]
  have h2nc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  calc (2 ^ n : ℂ)⁻¹ * (sgn S * ((2 : ℂ) ^ n * ((2 : ℂ) ^ n * (fourierCoeff f S : ℂ))))
      = ((2 ^ n : ℂ)⁻¹ * (2 : ℂ) ^ n) * ((2 : ℂ) ^ n * (sgn S * (fourierCoeff f S : ℂ))) := by ring
    _ = (2 : ℂ) ^ n * (sgn S * (fourierCoeff f S : ℂ)) := by rw [inv_mul_cancel₀ h2nc, one_mul]

/-- **Walsh–Hadamard trace-norm formula for XOR-invariant matrices**: if `A x y = f (x + y)`, then
`2 ^ n * ∑ S, |fourierCoeff f S| ≤ (A.map Complex.ofReal).traceNorm`. -/
theorem two_pow_mul_sum_abs_fourierCoeff_le_traceNorm (f : BitString n → ℝ) :
    (2 : ℝ) ^ n * ∑ S : Finset (Fin n), |fourierCoeff f S| ≤
      ((Matrix.of fun x y : BitString n => f (x + y)).map Complex.ofReal).traceNorm := by
  let sgn : Finset (Fin n) → ℂ := fun S => if 0 ≤ fourierCoeff f S then 1 else -1
  have hconj : ∀ S, starRingEnd ℂ (sgn S) = sgn S := fun S => by
    dsimp only [sgn]
    split_ifs <;> simp
  have hsq : ∀ S, sgn S * sgn S = 1 := fun S => by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hbound := Matrix.re_trace_conjTranspose_mul_le_traceNorm
    ((Matrix.of fun x y : BitString n => f (x + y)).map Complex.ofReal) (walshSignMatrix sgn)
    (walshSignMatrix_mem_unitaryGroup hconj hsq)
  rw [(walshSignMatrix_isHermitian hconj).eq, trace_walshSignMatrix_mul_xor] at hbound
  have hsgn_abs : ∀ S, sgn S * (fourierCoeff f S : ℂ) = ((|fourierCoeff f S| : ℝ) : ℂ) :=
    fun S => by
    dsimp only [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg]
  simp_rw [hsgn_abs] at hbound
  have hcast : (2 : ℂ) ^ n * ∑ S : Finset (Fin n), ((|fourierCoeff f S| : ℝ) : ℂ) =
      (((2 : ℝ) ^ n * ∑ S : Finset (Fin n), |fourierCoeff f S| : ℝ) : ℂ) := by
    push_cast
    rfl
  rwa [hcast, Complex.ofReal_re] at hbound

/-- Normalized trace norm of any `BitString n × BitString n` real matrix is bounded by its `γ₂`
factorization norm. -/
theorem traceNorm_div_two_pow_le_gamma2Norm (M : Matrix (BitString n) (BitString n) ℝ) :
    (M.map Complex.ofReal).traceNorm / (2 : ℝ) ^ n ≤ gamma2Norm M := by
  have hγ := traceNorm_le_gamma2Norm_mul_sqrt_card M
  have hcard : Real.sqrt ((Fintype.card (BitString n) : ℝ) * (Fintype.card (BitString n) : ℝ)) =
      (2 : ℝ) ^ n := by
    rw [BitString.card, Real.sqrt_mul_self (by positivity)]
    push_cast
    rfl
  rw [hcard] at hγ
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr hγ

end Cslib.Communication
