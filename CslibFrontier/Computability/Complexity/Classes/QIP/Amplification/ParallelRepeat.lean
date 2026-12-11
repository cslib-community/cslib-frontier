/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank

/-!
# Parallel Repetition Definitions and Completeness for 3-Message QIP

This module defines the `k`-fold parallel AND repetition `Cslib.Quantum.parallelRepeatVerifier`
of a fixed finite-dimensional 3-message quantum interactive verifier `V`, together with the
corresponding `k`-fold tensor-product prover `Cslib.Quantum.parallelRepeatProver`, and proves
exact product completeness (`P.acceptProb ^ k`) as well as operator monotonicity of
`Matrix.kroneckerPow` on positive semidefinite matrices.

This is a single-instance finite-dimensional step toward uniform `QIP(3, 1, b) ⊆ QIP(3, 1, b ^ k)`
(#12378); it does not formalize uniform circuit-family complexity classes.

## Main definitions

* `Cslib.Quantum.parallelRepeatVerifier`: `k`-fold parallel AND repetition of a 3-message verifier.
* `Cslib.Quantum.parallelRepeatProver`: `k`-fold tensor product of a 3-message unitary prover.

## Main results

* `Cslib.Quantum.kroneckerPow_sub_posSemidef`: operator monotonicity `A ≼ B → A^{⊗ k} ≼ B^{⊗ k}`
  for positive semidefinite matrices.
* `Cslib.Quantum.acceptProb_parallelRepeatProver`: exact product acceptance probability
  `P.acceptProb ^ k` for `parallelRepeatProver P k`.
* `Cslib.Quantum.qip3_parallel_completeness`, `Cslib.Quantum.qip3_parallel_perfect_completeness`:
  `k`-fold parallel repetition achieves completeness at least `c ^ k` and preserves perfect
  completeness `1`.

## Implementation notes

We reuse the flat `k`-fold Kronecker power `Matrix.kroneckerPow` from
`CslibFrontier/Foundations/LinearAlgebra/Matrix/KroneckerRank.lean` indexed by `Fin k → ι`.
Operator monotonicity `kroneckerPow_sub_posSemidef` is proved directly by induction on `k` via the
splitting `(B - A) ⊗ B^{⊗ k} + A ⊗ (B^{⊗ k} - A^{⊗ k})`. The `@[simp]` interface lemmas
`parallelRepeatVerifier_v0`, `parallelRepeatVerifier_m0`, `mem_parallelRepeatVerifier_acc`, and
`parallelRepeatVerifier_step` allow downstream modules (`QIP.Amplification.Soundness`) to reason
about `parallelRepeatVerifier` without exposing its body.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder

section KroneckerPow

variable {ι : Type*}

/-- Conjugate transpose commutes with `Matrix.kroneckerPow`. -/
@[simp]
theorem kroneckerPow_conjTranspose (A : Matrix ι ι ℂ) (k : ℕ) :
    (kroneckerPow A k)ᴴ = kroneckerPow Aᴴ k := by
  ext x y
  simp only [conjTranspose_apply, kroneckerPow_apply, star_prod]

/-- Scalar multiplication pulls out of `Matrix.kroneckerPow` as the `k`-th power. -/
theorem kroneckerPow_smul (c : ℂ) (A : Matrix ι ι ℂ) (k : ℕ) :
    kroneckerPow (c • A) k = c ^ k • kroneckerPow A k := by
  ext x y
  simp only [kroneckerPow_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pointwise coordinate equality indicators multiply to the function equality indicator. -/
protected theorem prod_ite_eq [DecidableEq ι] (k : ℕ) (x y : Fin k → ι) :
    (∏ i : Fin k, if x i = y i then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

private theorem kroneckerPow_mem_unitaryGroup [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (k : ℕ) :
    kroneckerPow U k ∈ unitaryGroup (Fin k → ι) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kroneckerPow_conjTranspose, ← kroneckerPow_mul]
  have h1 : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  rw [h1, kroneckerPow_one_matrix]

/-- The `k`-fold Kronecker power of a unitary matrix. -/
private def kronPowUnitary [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (k : ℕ) : unitaryGroup (Fin k → ι) ℂ :=
  ⟨kroneckerPow (U : Matrix ι ι ℂ) k, kroneckerPow_mem_unitaryGroup U.property k⟩

/-- Positive semidefiniteness is preserved by `Matrix.kroneckerPow`. -/
private theorem kroneckerPow_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (k : ℕ) :
    (kroneckerPow A k).PosSemidef := by
  classical
  induction k with
  | zero =>
    rw [kroneckerPow_zero]
    exact PosSemidef.one
  | succ k ih =>
    rw [kroneckerPow_succ_eq_submatrix]
    exact (hA.kronecker ih).submatrix _

/-- Operator monotonicity of `k`-fold Kronecker power on positive semidefinite matrices:
if `0 ≤ A` and `0 ≤ B - A`, then `0 ≤ B^{⊗ k} - A^{⊗ k}`. -/
theorem kroneckerPow_sub_posSemidef {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (k : ℕ) :
    (kroneckerPow B k - kroneckerPow A k).PosSemidef := by
  classical
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBA
  induction k with
  | zero =>
    simp [PosSemidef.zero]
  | succ k ih =>
    have hstep :
        kroneckerPow B (k + 1) - kroneckerPow A (k + 1) =
          ((B - A) ⊗ₖ kroneckerPow B k + A ⊗ₖ (kroneckerPow B k - kroneckerPow A k)).submatrix
            (Fin.consEquiv fun _ => ι).symm (Fin.consEquiv fun _ => ι).symm := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply, kroneckerMap_apply,
        kroneckerPow_apply, Fin.prod_univ_succ, Fin.consEquiv_symm_apply, Fin.tail]
      ring
    rw [hstep]
    exact ((hBA.kronecker (kroneckerPow_posSemidef hB k)).add (hA.kronecker ih)).submatrix _

/-- `k`-fold tensor product of a state vector `ψ : EuclideanSpace ℂ ι`. -/
private noncomputable def tensorPowVec (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin k → ι) :=
  WithLp.toLp 2 fun x => ∏ i : Fin k, ψ.ofLp (x i)

@[simp]
private theorem tensorPowVec_apply (k : ℕ) (ψ : EuclideanSpace ℂ ι) (x : Fin k → ι) :
    (tensorPowVec k ψ).ofLp x = ∏ i : Fin k, ψ.ofLp (x i) :=
  rfl

private theorem norm_sq_tensorPowVec [Fintype ι] (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowVec k ψ‖ ^ 2 = (‖ψ‖ ^ 2) ^ k := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [tensorPowVec_apply, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (x : ι) => ‖ψ.ofLp x‖ ^ 2), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem norm_tensorPowVec [Fintype ι] (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowVec k ψ‖ = ‖ψ‖ ^ k := by
  have h := norm_sq_tensorPowVec k ψ
  rw [← pow_mul, mul_comm 2 k, pow_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) k) two_ne_zero).mp h

end KroneckerPow

section ParallelRepeatDefinition

private theorem sum_prod_arrowProdEquiv {α β : Type*} [Fintype α] [Fintype β] (k : ℕ)
    (f g : Fin k → α × β → ℂ) :
    (∑ x : (Fin k → α) × (Fin k → β),
      (∏ i : Fin k, f i (x.fst i, x.snd i)) * (∏ i : Fin k, g i (x.fst i, x.snd i))) =
    ∏ i : Fin k, ∑ ab : α × β, f i ab * g i ab := by
  rw [Fintype.prod_sum]
  refine ((Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => α) (fun _ => β)).sum_comp fun x =>
    (∏ i : Fin k, f i (x.fst i, x.snd i)) * (∏ i : Fin k, g i (x.fst i, x.snd i))).symm.trans ?_
  refine sum_congr rfl fun y _ => ?_
  rw [Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]

variable {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- The `k`-fold parallel AND repetition of a 3-message verifier `V`. It stays strictly in
3 messages (`m = 3`) and accepts iff all `k` copies simultaneously accept. -/
noncomputable def parallelRepeatVerifier (V : QIPVerifier 3 VReg MReg) (k : ℕ) :
    QIPVerifier 3 (Fin k → VReg) (Fin k → MReg) where
  v0 := fun _ => V.v0
  m0 := fun _ => V.m0
  acc := univ.filter fun v => ∀ i : Fin k, v i ∈ V.acc
  step j :=
    reindexUnitary (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg))
      (kronPowUnitary (V.step j) k)

@[simp]
theorem parallelRepeatVerifier_v0 (V : QIPVerifier 3 VReg MReg) (k : ℕ) :
    (parallelRepeatVerifier V k).v0 = fun _ => V.v0 := by
  rfl

@[simp]
theorem parallelRepeatVerifier_m0 (V : QIPVerifier 3 VReg MReg) (k : ℕ) :
    (parallelRepeatVerifier V k).m0 = fun _ => V.m0 := by
  rfl

@[simp]
theorem mem_parallelRepeatVerifier_acc (V : QIPVerifier 3 VReg MReg) (k : ℕ) (v : Fin k → VReg) :
    v ∈ (parallelRepeatVerifier V k).acc ↔ ∀ i : Fin k, v i ∈ V.acc := by
  simp [parallelRepeatVerifier]

theorem parallelRepeatVerifier_step (V : QIPVerifier 3 VReg MReg) (k : ℕ) (j : Fin (3 / 2 + 1)) :
    ((parallelRepeatVerifier V k).step j :
      Matrix ((Fin k → VReg) × (Fin k → MReg)) ((Fin k → VReg) × (Fin k → MReg)) ℂ) =
      (kroneckerPow (V.step j : Matrix (VReg × MReg) (VReg × MReg) ℂ) k).submatrix
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)).symm
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)).symm := by
  rfl

/-- The `k`-fold tensor-product unitary prover for `parallelRepeatVerifier V k`. -/
noncomputable def parallelRepeatProver {V : QIPVerifier 3 VReg MReg}
    (P : UnitaryProver V PReg) (k : ℕ) :
    UnitaryProver (parallelRepeatVerifier V k) (Fin k → PReg) where
  p0 := fun _ => P.p0
  initState :=
    reindexVec (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => MReg) (fun _ => PReg))
      (tensorPowVec k P.initState)
  norm_initState := by
    rw [LinearIsometryEquiv.norm_map, norm_tensorPowVec, P.norm_initState, one_pow]
  turn j :=
    reindexUnitary (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => MReg) (fun _ => PReg))
      (kronPowUnitary (P.turn j) k)

private theorem unitaryLeft_kronPow_apply (U : unitaryGroup (VReg × MReg) ℂ) (k : ℕ)
    (ψ : EuclideanSpace ℂ (((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg)))
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ v m p, ψ.ofLp ((v, m), p) = ∏ i : Fin k, φ.ofLp ((v i, m i), p i))
    (v : Fin k → VReg) (m : Fin k → MReg) (p : Fin k → PReg) :
    (unitaryEquiv (unitaryLeft (τ := Fin k → PReg)
        (reindexUnitary (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg))
          (kronPowUnitary U k))) ψ).ofLp ((v, m), p) =
      ∏ i : Fin k, (unitaryEquiv (unitaryLeft (τ := PReg) U) φ).ofLp ((v i, m i), p i) := by
  have hsingle (i : Fin k) :
      (unitaryEquiv (unitaryLeft (τ := PReg) U) φ).ofLp ((v i, m i), p i) =
        ∑ vm : VReg × MReg, (U : Matrix _ _ ℂ) (v i, m i) vm * φ.ofLp (vm, p i) := by
    simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      Matrix.mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun vm _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hsingle, ← sum_prod_arrowProdEquiv k (fun i vm => (U : Matrix _ _ ℂ) (v i, m i) vm)
    (fun i vm => φ.ofLp (vm, p i))]
  simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    Matrix.mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, reindexUnitary_coe, kronPowUnitary, submatrix_apply, kroneckerPow_apply,
    Equiv.arrowProdEquivProdArrow_symm_apply]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun vm _ => ?_
  rw [Finset.sum_ite_eq, hψ]
  simp

private theorem unitaryRight_kronPow_apply (U : unitaryGroup (MReg × PReg) ℂ) (k : ℕ)
    (ψ : EuclideanSpace ℂ (((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg)))
    (φ : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (hψ : ∀ v m p, ψ.ofLp ((v, m), p) = ∏ i : Fin k, φ.ofLp ((v i, m i), p i))
    (v : Fin k → VReg) (m : Fin k → MReg) (p : Fin k → PReg) :
    (unitaryEquiv (unitaryRight (ι := Fin k → VReg)
        (reindexUnitary (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => MReg) (fun _ => PReg))
          (kronPowUnitary U k))) ψ).ofLp ((v, m), p) =
      ∏ i : Fin k, (unitaryEquiv (unitaryRight (ι := VReg) U) φ).ofLp ((v i, m i), p i) := by
  have hsingle (i : Fin k) :
      (unitaryEquiv (unitaryRight (ι := VReg) U) φ).ofLp ((v i, m i), p i) =
        ∑ mp : MReg × PReg, (U : Matrix _ _ ℂ) (m i, p i) mp * φ.ofLp ((v i, mp.fst), mp.snd) := by
    simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
      OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
      kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ,
      ite_true]
  simp_rw [hsingle, ← sum_prod_arrowProdEquiv k (fun i mp => (U : Matrix _ _ ℂ) (m i, p i) mp)
    (fun i mp => φ.ofLp ((v i, mp.fst), mp.snd))]
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
    OneMemClass.coe_one, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ,
    ite_true, kronPowUnitary, kroneckerPow_apply, Equiv.arrowProdEquivProdArrow_symm_apply]
  refine sum_congr rfl fun mp _ => sum_congr rfl fun p' _ => ?_
  rw [hψ]

private theorem parallelRepeatProver_finalState_apply {V : QIPVerifier 3 VReg MReg}
    (P : UnitaryProver V PReg) (k : ℕ)
    (v : Fin k → VReg) (m : Fin k → MReg) (p : Fin k → PReg) :
    (parallelRepeatProver P k).finalState.ofLp ((v, m), p) =
      ∏ i : Fin k, P.finalState.ofLp ((v i, m i), p i) := by
  have hodd : (3 : ℕ) % 2 = 1 := by decide
  -- Initial joint state factors coordinatewise across the `k` copies.
  have hinit (v' : Fin k → VReg) (m' : Fin k → MReg) (p' : Fin k → PReg) :
      (parallelRepeatProver P k).initVec.ofLp ((v', m'), p') =
        ∏ i : Fin k, P.initVec.ofLp ((v' i, m' i), p' i) := by
    simp only [UnitaryProver.initVec, hodd, ↓reduceIte, reindexVec_apply, prodState_apply,
      parallelRepeatProver, parallelRepeatVerifier, tensorPowVec_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, Equiv.arrowProdEquivProdArrow_symm_apply, ket_apply]
    rw [← Quantum.prod_ite_eq k v' (fun _ => V.v0), ← Finset.prod_mul_distrib]
  -- Propagate factorization through verifier step 0, prover turn 0, and verifier step 1.
  have hstep0 (v' : Fin k → VReg) (m' : Fin k → MReg) (p' : Fin k → PReg) :
      ((parallelRepeatProver P k).stateAfter 0 (by decide)).ofLp ((v', m'), p') =
        ∏ i : Fin k, (P.stateAfter 0 (by decide)).ofLp ((v' i, m' i), p' i) :=
    unitaryLeft_kronPow_apply (V.step ⟨0, by decide⟩) k _ _ hinit v' m' p'
  have hturn (v' : Fin k → VReg) (m' : Fin k → MReg) (p' : Fin k → PReg) :
      (unitaryEquiv (unitaryRight ((parallelRepeatProver P k).turn ⟨0, by decide⟩))
          ((parallelRepeatProver P k).stateAfter 0 (by decide))).ofLp ((v', m'), p') =
        ∏ i : Fin k,
          (unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩))
            (P.stateAfter 0 (by decide))).ofLp ((v' i, m' i), p' i) :=
    unitaryRight_kronPow_apply (P.turn ⟨0, by decide⟩) k _ _ hstep0 v' m' p'
  exact unitaryLeft_kronPow_apply (V.step ⟨1, by decide⟩) k _ _ hturn v m p

/-- Exact completeness of the `k`-fold tensor-product prover: its acceptance probability is
`P.acceptProb ^ k`. -/
theorem acceptProb_parallelRepeatProver {V : QIPVerifier 3 VReg MReg}
    (P : UnitaryProver V PReg) (k : ℕ) :
    (parallelRepeatProver P k).acceptProb = P.acceptProb ^ k := by
  unfold UnitaryProver.acceptProb acceptProbVec measureProb
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  -- Factor each summand as a coordinatewise product over the `k` copies.
  have hlhs :
      (∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
        if v ∈ (parallelRepeatVerifier V k).acc then
          ‖(parallelRepeatProver P k).finalState.ofLp ((v, m), p)‖ ^ 2
        else 0) =
      ∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
        ∏ i : Fin k, if v i ∈ V.acc then ‖P.finalState.ofLp ((v i, m i), p i)‖ ^ 2 else 0 := by
    refine sum_congr rfl fun v _ => sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
    rw [parallelRepeatProver_finalState_apply, norm_prod, ← Finset.prod_pow]
    by_cases hv : ∀ i : Fin k, v i ∈ V.acc
    · simp only [mem_parallelRepeatVerifier_acc, hv, ↓reduceIte, implies_true]
    · simp only [mem_parallelRepeatVerifier_acc, hv, ↓reduceIte]
      push Not at hv
      obtain ⟨i, hi⟩ := hv
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
  rw [hlhs]
  -- Reindex the triple sum over `Fin k → (VReg × MReg) × PReg` to apply `Fintype.prod_sum`.
  let f : ((VReg × MReg) × PReg) → ℝ :=
    fun ((v, m), p) => if v ∈ V.acc then ‖P.finalState.ofLp ((v, m), p)‖ ^ 2 else 0
  let e : (Fin k → (VReg × MReg) × PReg) ≃
      ((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg) :=
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg × MReg) (fun _ => PReg)).trans
      (Equiv.prodCongr
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg))
        (Equiv.refl (Fin k → PReg)))
  have hprod :
      (∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
        ∏ i : Fin k, if v i ∈ V.acc then ‖P.finalState.ofLp ((v i, m i), p i)‖ ^ 2 else 0) =
      ∏ _i : Fin k, ∑ v : VReg, ∑ m : MReg, ∑ p : PReg,
        if v ∈ V.acc then ‖P.finalState.ofLp ((v, m), p)‖ ^ 2 else 0 := by
    calc (∑ v : Fin k → VReg, ∑ m : Fin k → MReg, ∑ p : Fin k → PReg,
            ∏ i : Fin k, if v i ∈ V.acc then ‖P.finalState.ofLp ((v i, m i), p i)‖ ^ 2 else 0)
        = ∑ y : ((Fin k → VReg) × (Fin k → MReg)) × (Fin k → PReg),
            ∏ i : Fin k, f (e.symm y i) := by
          symm
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          rfl
      _ = ∑ g : Fin k → (VReg × MReg) × PReg, ∏ i : Fin k, f (g i) :=
          e.symm.sum_comp (fun g => ∏ i : Fin k, f (g i))
      _ = ∏ _i : Fin k, ∑ x : (VReg × MReg) × PReg, f x :=
          (Fintype.prod_sum (fun (_ : Fin k) x => f x)).symm
      _ = ∏ _i : Fin k, ∑ v : VReg, ∑ m : MReg, ∑ p : PReg,
            if v ∈ V.acc then ‖P.finalState.ofLp ((v, m), p)‖ ^ 2 else 0 := by
          refine Finset.prod_congr rfl fun _ _ => ?_
          simp only [Fintype.sum_prod_type, f]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Single-instance finite-dimensional completeness step for `k`-fold parallel repetition of a
fixed 3-message verifier (#12378; not the uniform complexity-class theorem): if `P` achieves
acceptance probability `c ≥ 0`, then `parallelRepeatProver P k` achieves at least `c ^ k`. -/
theorem qip3_parallel_completeness {V : QIPVerifier 3 VReg MReg} [Nonempty PReg]
    {P : UnitaryProver V PReg} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ P.acceptProb) (k : ℕ) :
    c ^ k ≤ qipUnitaryValue (parallelRepeatVerifier V k) := by
  calc c ^ k ≤ P.acceptProb ^ k := pow_le_pow_left₀ hc0 hc k
    _ = (parallelRepeatProver P k).acceptProb := (acceptProb_parallelRepeatProver P k).symm
    _ ≤ qipUnitaryValue (parallelRepeatVerifier V k) :=
      acceptProb_le_qipUnitaryValue _ (parallelRepeatProver P k)

/-- Perfect completeness `1` is preserved by `k`-fold parallel repetition. -/
theorem qip3_parallel_perfect_completeness {V : QIPVerifier 3 VReg MReg} [Nonempty PReg]
    {P : UnitaryProver V PReg} (hP : P.acceptProb = 1) (k : ℕ) :
    (parallelRepeatProver P k).acceptProb = 1 ∧
      qipUnitaryValue (parallelRepeatVerifier V k) = 1 := by
  have h1 : (parallelRepeatProver P k).acceptProb = 1 := by
    rw [acceptProb_parallelRepeatProver, hP, one_pow]
  refine ⟨h1, le_antisymm (qipUnitaryValue_le_one _) ?_⟩
  rw [← h1]
  exact acceptProb_le_qipUnitaryValue _ (parallelRepeatProver P k)

end ParallelRepeatDefinition

end Cslib.Quantum
