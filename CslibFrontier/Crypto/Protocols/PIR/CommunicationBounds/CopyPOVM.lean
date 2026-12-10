/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Product
public import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith

/-!
# Tensor-Power POVMs and Copy Subadditivity

This module provides finite-dimensional `k`-copy product measurements, postprocessing density-law
compatibility (`Cslib.Quantum.POVM.map`), and subadditivity for mixtures of `k`-fold tensor product
states, supporting the 3-server PIR quantum communication reduction:

* `productPOVM`: `k`-fold tensor product of a finite POVM `M : POVM Ω ι`.
* `measureDensity_map`: measuring `M.map f` on a density matrix equals
  `(M.measureDensity ρ hρ).map f`.
* `vonNeumannEntropy_sum_productDensity_le`: `S(∑ x, p(x) σ(x)^{⊗ k}) ≤ k · S(∑ x, p(x) σ(x))`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.productPOVM`

## Main results

* `Cslib.Crypto.Protocols.PIR.productPOVM_densityProb_productDensity`
* `Cslib.Crypto.Protocols.PIR.measureDensity_map`
* `Cslib.Crypto.Protocols.PIR.vonNeumannEntropy_sum_productDensity_le`
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Matrix Finset
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

section ProductPOVMAndCopies

variable {ι κ Ω β X : Type*}

private theorem posSemidef_productDensity {ι : Type*} [Finite ι] {k : ℕ}
    (E : Fin k → Matrix ι ι ℂ) (hE : ∀ t, (E t).PosSemidef) :
    (productDensity E).PosSemidef := by
  let _ := Fintype.ofFinite ι
  induction k with
  | zero =>
    let zeroT : Fin 0 → ι := Fin.elim0
    have hz (z : Fin 0 → ι) : z = zeroT := funext fun i => i.elim0
    have heq : productDensity E = pureState (ket zeroT) := by
      classical
      ext x y
      rw [hz x, hz y]
      simp [productDensity_apply, ket_apply]
    rw [heq]
    exact posSemidef_pureState _
  | succ k ih =>
    let e := (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).symm
    have ht := ((hE 0).kronecker (ih (fun t => E t.succ) (fun t => hE t.succ))).submatrix e
    convert ht using 1
    ext x y
    simp [productDensity_apply, Fin.prod_univ_succ, Fin.tail, e]

/-- `k`-fold tensor product of a POVM `M` on `ℂ^ι`. -/
noncomputable def productPOVM [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : POVM Ω ι) : POVM (Fin k → Ω) (Fin k → ι) where
  effect ω := productDensity fun t => M.effect (ω t)
  posSemidef ω := posSemidef_productDensity _ fun t => M.posSemidef (ω t)
  sum_effect := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [productDensity_apply]
    have h1 (t : Fin k) : ∑ a : Ω, M.effect a (x t) (y t) = if x t = y t then 1 else 0 := by
      rw [← Matrix.sum_apply, M.sum_effect]
      exact Matrix.one_apply
    rw [← Fintype.prod_sum fun t a => M.effect a (x t) (y t)]
    simp_rw [h1]
    by_cases hxy : x = y
    · subst hxy; simp
    · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hxy
      rw [Matrix.one_apply_ne hxy]
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)

private theorem productPOVM_effect [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : POVM Ω ι) (ω : Fin k → Ω) (x y : Fin k → ι) :
    (productPOVM k M).effect ω x y = ∏ t : Fin k, M.effect (ω t) (x t) (y t) :=
  productDensity_apply _ x y

theorem productPOVM_densityProb_productDensity [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (M : POVM Ω ι) (ρ : Fin k → Matrix ι ι ℂ) (hρ : ∀ t, (ρ t).PosSemidef)
    (ω : Fin k → Ω) :
    (productPOVM k M).densityProb (productDensity ρ) ω =
      ∏ t : Fin k, M.densityProb (ρ t) (ω t) := by
  have hre (t : Fin k) :
      ((M.effect (ω t) * ρ t).trace.re : ℂ) = (M.effect (ω t) * ρ t).trace := by
    have hnn := Complex.nonneg_iff.mp ((M.posSemidef (ω t)).trace_mul_nonneg (hρ t))
    exact Complex.ext rfl (by simp [hnn.2])
  have htr : ((productPOVM k M).effect ω * productDensity ρ).trace =
      ((∏ t : Fin k, M.densityProb (ρ t) (ω t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp_rw [POVM.densityProb, hre]
    change ∑ x : Fin k → ι, ((productPOVM k M).effect ω * productDensity ρ) x x =
      ∏ t : Fin k, ∑ a : ι, (M.effect (ω t) * ρ t) a a
    simp only [Matrix.mul_apply, productPOVM_effect, productDensity_apply]
    have hrow (x : Fin k → ι) :
        (∑ y : Fin k → ι, (∏ t : Fin k, M.effect (ω t) (x t) (y t)) *
          (∏ t : Fin k, ρ t (y t) (x t))) =
          ∏ t : Fin k, ∑ b : ι, M.effect (ω t) (x t) b * ρ t b (x t) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun t b => M.effect (ω t) (x t) b * ρ t b (x t)).symm
    simp_rw [hrow]
    exact (Fintype.prod_sum fun t a => ∑ b : ι, M.effect (ω t) a b * ρ t b a).symm
  rw [POVM.densityProb, htr, Complex.ofReal_re]

/-- Postprocessing outcomes of `M : POVM Ω ι` along `f : Ω → β` pushes forward
`M.measureDensity ρ hρ`. -/
theorem measureDensity_map [Fintype Ω] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (M : POVM Ω ι) (f : Ω → β) (ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) :
    (M.map f).measureDensity ρ hρ = (M.measureDensity ρ hρ).map f := by
  ext b
  have hd : (M.map f).densityProb ρ b =
      ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), M.densityProb ρ ω := by
    simp only [POVM.densityProb, POVM.map_effect, Finset.sum_mul, Matrix.trace_sum,
      Complex.re_sum]
  rw [POVM.measureDensity_apply, hd, PMF.map_apply, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun ω _ => M.densityProb_nonneg hρ.posSemidef ω]
  simp only [Finset.sum_filter, POVM.measureDensity_apply, eq_comm]

private theorem submatrix_sum_smul [Fintype X] (p : PMF X) (M : X → Matrix ι ι ℂ)
    (e : κ → ι) :
    (∑ x : X, (p x).toReal • M x).submatrix e e =
      ∑ x : X, (p x).toReal • (M x).submatrix e e := by
  ext i j; simp [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

private theorem partialTraceRight_sum_productDensity [Fintype ι] [Fintype X]
    {k : ℕ} (p : PMF X) (σ : X → Matrix ι ι ℂ) (hσ : ∀ x, IsDensityMatrix (σ x)) :
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
    partialTraceRight
        ((∑ x : X, (p x).toReal • productDensity (fun _ : Fin (k + 1) => σ x)).submatrix e e) =
      ∑ x : X, (p x).toReal • σ x := by
  intro e
  rw [submatrix_sum_smul, partialTraceRight_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change partialTraceRight (((p x).toReal : ℂ) • _) = ((p x).toReal : ℂ) • σ x
  rw [partialTraceRight_smul]
  congr 1
  have htail : IsDensityMatrix (productDensity (fun _ : Fin k => σ x)) :=
    isDensityMatrix_productDensity _ fun _ => hσ x
  ext i j
  rw [partialTraceRight_apply]
  have hprod (u : Fin k → ι) :
      ((productDensity (fun _ : Fin (k + 1) => σ x)).submatrix e e) (i, u) (j, u) =
        σ x i j * productDensity (fun _ : Fin k => σ x) u u := by
    simp [e, Fin.prod_univ_succ]
  simp_rw [hprod, ← Finset.mul_sum]
  change σ x i j * (productDensity (fun _ : Fin k => σ x)).trace = σ x i j
  rw [htail.trace_eq_one, mul_one]

private theorem partialTraceLeft_sum_productDensity [Fintype ι] [Fintype X]
    {k : ℕ} (p : PMF X) (σ : X → Matrix ι ι ℂ) (hσ : ∀ x, IsDensityMatrix (σ x)) :
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
    partialTraceLeft
        ((∑ x : X, (p x).toReal • productDensity (fun _ : Fin (k + 1) => σ x)).submatrix e e) =
      ∑ x : X, (p x).toReal • productDensity (fun _ : Fin k => σ x) := by
  intro e
  rw [submatrix_sum_smul, partialTraceLeft_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change partialTraceLeft (((p x).toReal : ℂ) • _) =
    ((p x).toReal : ℂ) • productDensity fun _ : Fin k => σ x
  rw [partialTraceLeft_smul]
  congr 1
  ext u v
  rw [partialTraceLeft_apply]
  have hprod (i : ι) :
      ((productDensity (fun _ : Fin (k + 1) => σ x)).submatrix e e) (i, u) (i, v) =
        σ x i i * productDensity (fun _ : Fin k => σ x) u v := by
    simp [e, Fin.prod_univ_succ]
  simp_rw [hprod, ← Finset.sum_mul]
  change (σ x).trace * productDensity (fun _ : Fin k => σ x) u v =
    productDensity (fun _ : Fin k => σ x) u v
  rw [(hσ x).trace_eq_one, one_mul]

/-- **`K`-copy subadditivity for mixtures of product states:**
`S(∑ x, p(x) • σ(x)^{⊗ k}) ≤ k · S(∑ x, p(x) • σ(x))`. -/
theorem vonNeumannEntropy_sum_productDensity_le [Fintype ι] [DecidableEq ι] [Fintype X]
    (p : PMF X) (σ : X → Matrix ι ι ℂ) (hσ : ∀ x, IsDensityMatrix (σ x)) (k : ℕ) :
    vonNeumannEntropy (∑ x : X, (p x).toReal • productDensity (fun _ : Fin k => σ x)) ≤
      (k : ℝ) * vonNeumannEntropy (∑ x : X, (p x).toReal • σ x) := by
  classical
  induction k with
  | zero =>
    have hdens : IsDensityMatrix
        (∑ x : X, (p x).toReal • productDensity (fun _ : Fin 0 => σ x)) := by
      rw [← partialTraceRight_classicalQuantumState p
        (fun x => productDensity (fun _ : Fin 0 => σ x))]
      exact (isDensityMatrix_classicalQuantumState p
        (fun x => isDensityMatrix_productDensity _ fun i => i.elim0)).partialTraceRight
    have hle := vonNeumannEntropy_le_logb_card hdens
    rw [Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, Real.logb_one] at hle
    simpa only [Nat.cast_zero, zero_mul] using hle
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
    let ρ := ∑ x : X, (p x).toReal • productDensity (fun _ : Fin (k + 1) => σ x)
    have hρ : IsDensityMatrix ρ := by
      change IsDensityMatrix (∑ x : X, (p x).toReal • productDensity (fun _ : Fin (k + 1) => σ x))
      rw [← partialTraceRight_classicalQuantumState p
        (fun x => productDensity (fun _ : Fin (k + 1) => σ x))]
      exact (isDensityMatrix_classicalQuantumState p
        (fun x => isDensityMatrix_productDensity _ fun _ => hσ x)).partialTraceRight
    let ρ' := ρ.submatrix e e
    have hρ' : IsDensityMatrix ρ' := hρ.submatrix_equiv e
    have hreidx : vonNeumannEntropy ρ' = vonNeumannEntropy ρ := by
      let U : Matrix (ι × (Fin k → ι)) (Fin (k + 1) → ι) ℂ :=
        Matrix.of fun p q => if e p = q then 1 else 0
      have hU : Uᴴ * U = 1 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single (e.symm a)]
        · simp [Equiv.apply_symm_apply]
        · intro z _ hz
          have : e z ≠ a := fun h => hz (e.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · simp
      have hconj : U * ρ * Uᴴ = ρ' := by
        ext a b
        simp only [ρ', Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
          Matrix.of_apply]
        rw [Finset.sum_eq_single (e b)]
        · simp only [↓reduceIte, star_one, mul_one]
          rw [Finset.sum_eq_single (e a)]
          · simp
          · intro z _ hz; simp [hz.symm]
          · simp
        · intro z _ hz; simp [hz.symm]
        · simp
      rw [← hconj, vonNeumannEntropy_conj_isometry hU hρ.posSemidef.isHermitian]
    have hsub := vonNeumannEntropy_subadditivity hρ'
    rw [hreidx, partialTraceRight_sum_productDensity p σ hσ,
      partialTraceLeft_sum_productDensity p σ hσ] at hsub
    push_cast
    linarith

end ProductPOVMAndCopies

end Cslib.Crypto.Protocols.PIR
