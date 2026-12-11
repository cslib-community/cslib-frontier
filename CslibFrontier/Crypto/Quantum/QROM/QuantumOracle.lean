/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Random Oracle Model (QROM): Oracles, Phase-Kickback Duality, and Subset Projections

This module builds the foundational Quantum Random Oracle Model (QROM) layer on top of
`Cslib.Quantum.ValueQuery`, `Cslib.Quantum.ValueAdversary`, and `Cslib.Quantum.HadamardTransform`:
quantum oracle algorithms, standard XOR and phase-kickback random oracles with bidirectional
Hadamard conjugation duality, subset query-magnitude projections with one-step oracle disturbance
bounds, and square-root measurement-probability continuity.

## Main definitions

* `Cslib.Crypto.QROM.QuantumOracleAlg`,
  `Cslib.Crypto.QROM.QuantumOracleAlg.runAt`,
  `Cslib.Crypto.QROM.QuantumOracleAlg.run`: `q`-query quantum oracle algorithm
  structure and execution.
* `Cslib.Crypto.QROM.responseRegisterEquiv`, `Cslib.Crypto.QROM.xorOracle`,
  `Cslib.Crypto.QROM.phaseKickbackStep`, `Cslib.Crypto.QROM.phaseKickbackOracle`,
  `Cslib.Crypto.QROM.responseHadamard`: XOR and phase-kickback bit-string oracles and
  response-register
  Hadamard transform.
* `Cslib.Crypto.QROM.setQueryProj`, `Cslib.Crypto.QROM.complQueryProj`: orthogonal projections onto
  query
  indices inside and outside a subset `S : Finset ι`.

## Main results

* `Cslib.Crypto.QROM.responseHadamard_xorOracle_responseHadamard`,
  `Cslib.Crypto.QROM.responseHadamard_involutive`,
  `Cslib.Crypto.QROM.responseHadamard_phaseKickbackOracle_responseHadamard`: bidirectional XOR ↔
  phase-kickback duality via response-register Hadamard conjugation.
* `Cslib.Crypto.QROM.norm_sq_setQueryProj`,
  `Cslib.Crypto.QROM.norm_sq_setQueryProj_add_complQueryProj`,
  `Cslib.Crypto.QROM.valueOracle_complQueryProj_eq`,
  `Cslib.Crypto.QROM.norm_valueOracle_sub_le_of_agree_compl`: Parseval identities, complement
  invariance, and sharp one-step oracle disturbance `‖O_G ψ - O_H ψ‖ ≤ 2 * ‖P_S ψ‖`.
* `Cslib.Crypto.QROM.abs_sqrt_measureProb_sub_le_norm_sub`: square-root measurement-probability
  continuity `|√(measureProb ψ acc) - √(measureProb φ acc)| ≤ ‖ψ - φ‖`.

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`).
* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani,
  *Strengths and Weaknesses of Quantum Computing*][BBBV1997],
  SIAM J. Comput. 26(5):1510–1523, 1997.
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString

/-! ### Quantum oracle algorithms -/

/-- A `queries`-query quantum oracle algorithm over query domain `ι`, response register `V`, and
workspace `W`, acting on `ValueState ι V W = EuclideanSpace ℂ (ι × V × W)`. -/
structure QuantumOracleAlg (ι V W : Type*) [Fintype ι] [Fintype V] [Fintype W] where
  /-- Number of coherent oracle queries made by the algorithm. -/
  queries : ℕ
  /-- Initial quantum state before `unitary 0`. -/
  init : ValueState ι V W
  /-- Inter-query table-independent linear isometries `U_0, ..., U_q`. -/
  unitary : ℕ → (ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)

/-- Execute a `QuantumOracleAlg` for `t` queries against a fixed oracle table `H : ι → α`. -/
@[expose] noncomputable def QuantumOracleAlg.runAt {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) : ValueState ι V W :=
  runValue step A.unitary A.init H t

/-- Final state of `A` after all `A.queries` oracle calls to `H`. -/
@[expose] noncomputable def QuantumOracleAlg.run {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) : ValueState ι V W :=
  A.runAt step H A.queries

/-- Executing a `QuantumOracleAlg` preserves norms. -/
theorem QuantumOracleAlg.norm_runAt {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (t : ℕ) :
    ‖A.runAt step H t‖ = ‖A.init‖ :=
  norm_runValue step A.unitary A.init H t

/-- Final state norm equals initial state norm. -/
theorem QuantumOracleAlg.norm_run {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) :
    ‖A.run step H‖ = ‖A.init‖ :=
  A.norm_runAt step H A.queries

/-! ### XOR oracle and phase-kickback duality -/

section XorDuality

variable {ι W : Type*} [Fintype ι] [Fintype W] {m : ℕ}

/-- Coordinate equivalence isolating the `BitString m` response register for `hadamardTransform`. -/
@[expose] def responseRegisterEquiv (ι : Type*) (m : ℕ) (W : Type*) :
    (ι × BitString m × W) ≃ (Fin m → Bool) × (ι × W) where
  toFun | (i, y, w) => (y, (i, w))
  invFun | (y, (i, w)) => (i, y, w)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard XOR quantum random oracle `|x, y, w⟩ ↦ |x, y ⊕ H(x), w⟩` on `BitString m`. -/
@[expose] noncomputable def xorOracle (H : ι → BitString m) :
    ValueState ι (BitString m) W ≃ₗᵢ[ℂ] ValueState ι (BitString m) W :=
  valueOracle addStep H

/-- Coordinate evaluation of `xorOracle H`. -/
@[simp] theorem xorOracle_apply (H : ι → BitString m) (ψ : ValueState ι (BitString m) W)
    (i : ι) (y : BitString m) (w : W) :
    (xorOracle H ψ).ofLp (i, y, w) = ψ.ofLp (i, y + H i, w) := by
  have hsub : y - H i = y + H i := by
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg]
    cases H i k <;> rfl
  simp only [xorOracle, valueOracle_apply, addStep_apply, hsub]

/-- Single-register phase-kickback operator `|u⟩ ↦ (-1)^{u · a} |u⟩` on `BitString m`. -/
@[expose] noncomputable def phaseKickbackStep (a : BitString m) :
    EuclideanSpace ℂ (BitString m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BitString m) where
  toFun φ := WithLp.toLp 2 fun u => ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u
  invFun φ := WithLp.toLp 2 fun u => ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u
  map_add' φ₁ φ₂ := by
    ext u
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c φ := by
    ext u
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv φ := by
    ext u
    have hsq : ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (u ⬝ᵥ a)
    change ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * (((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u) = φ.ofLp u
    calc
      ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * (((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u) =
          (((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * ((signVal (u ⬝ᵥ a) : ℝ) : ℂ)) * φ.ofLp u := by ring
      _ = φ.ofLp u := by rw [hsq, one_mul]
  right_inv φ := by
    ext u
    have hsq : ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (u ⬝ᵥ a)
    change ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * (((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u) = φ.ofLp u
    calc
      ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * (((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u) =
          (((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * ((signVal (u ⬝ᵥ a) : ℝ) : ℂ)) * φ.ofLp u := by ring
      _ = φ.ofLp u := by rw [hsq, one_mul]
  norm_map' φ := by
    have hsq :
        ‖(WithLp.toLp 2 fun u : BitString m => ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u :
          EuclideanSpace ℂ (BitString m))‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_signVal, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `phaseKickbackStep a`. -/
@[simp] theorem phaseKickbackStep_apply (a : BitString m)
    (φ : EuclideanSpace ℂ (BitString m)) (u : BitString m) :
    (phaseKickbackStep a φ).ofLp u = ((signVal (u ⬝ᵥ a) : ℝ) : ℂ) * φ.ofLp u :=
  rfl

/-- Phase-kickback quantum random oracle `|x, u, w⟩ ↦ (-1)^{u · H(x)} |x, u, w⟩`. -/
@[expose] noncomputable def phaseKickbackOracle (H : ι → BitString m) :
    ValueState ι (BitString m) W ≃ₗᵢ[ℂ] ValueState ι (BitString m) W :=
  valueOracle phaseKickbackStep H

/-- Coordinate evaluation of `phaseKickbackOracle H`. -/
@[simp] theorem phaseKickbackOracle_apply (H : ι → BitString m)
    (ψ : ValueState ι (BitString m) W) (i : ι) (u : BitString m) (w : W) :
    (phaseKickbackOracle H ψ).ofLp (i, u, w) =
      ((signVal (u ⬝ᵥ H i) : ℝ) : ℂ) * ψ.ofLp (i, u, w) := by
  simp only [phaseKickbackOracle, valueOracle_apply, phaseKickbackStep_apply]

/-- `m`-qubit Hadamard transform `H^{⊗m}` acting on the `BitString m` response register. -/
@[expose] noncomputable def responseHadamard :
    ValueState ι (BitString m) W →ₗᵢ[ℂ] ValueState ι (BitString m) W :=
  hadamardTransform (responseRegisterEquiv ι m W)

private theorem dotProduct_add_right (a y z : BitString m) :
    a ⬝ᵥ (y + z) = ((a ⬝ᵥ y) ^^ (a ⬝ᵥ z)) := by
  simp only [dotProduct]
  change ∑ k : Fin m, a k * (y k + z k) = (∑ k : Fin m, a k * y k) + (∑ k : Fin m, a k * z k)
  simp only [mul_add, sum_add_distrib]

/-- **XOR → Phase-Kickback Duality**: conjugating `xorOracle H` by `responseHadamard` (`H^{⊗m}` on
the response register) yields `phaseKickbackOracle H`. -/
theorem responseHadamard_xorOracle_responseHadamard (H : ι → BitString m)
    (ψ : ValueState ι (BitString m) W) :
    responseHadamard (xorOracle H (responseHadamard ψ)) = phaseKickbackOracle H ψ := by
  classical
  ext ⟨i, u, w⟩
  simp only [responseHadamard, hadamardTransform_apply, responseRegisterEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, xorOracle_apply, phaseKickbackOracle_apply,
    Fintype.card_fin]
  have hnorm :
      (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ) ^ m)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  have hinner :
      (∑ y : BitString m,
        ((signVal (y ⬝ᵥ u) : ℝ) : ℂ) *
          ((((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
            ∑ a : BitString m, ((signVal (a ⬝ᵥ (y + H i)) : ℝ) : ℂ) * ψ.ofLp (i, a, w))) =
      (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
        ∑ a : BitString m,
          (((∑ y : BitString m, signVal (u ⬝ᵥ y) * signVal (a ⬝ᵥ y) : ℝ) : ℂ) *
            (((signVal (a ⬝ᵥ H i) : ℝ) : ℂ) * ψ.ofLp (i, a, w))) := by
    rw [mul_sum]
    trans ∑ y : BitString m, ∑ a : BitString m,
        (((Real.sqrt (2 ^ m))⁻¹ : ℝ) : ℂ) *
          (((signVal (u ⬝ᵥ y) * signVal (a ⬝ᵥ y) : ℝ) : ℂ) *
            (((signVal (a ⬝ᵥ H i) : ℝ) : ℂ) * ψ.ofLp (i, a, w)))
    · refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [dotProduct_add_right, signVal_xor, dotProduct_comm y u]
      push_cast
      ring
    · rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, ← sum_mul, ← Complex.ofReal_sum]
  rw [hinner, ← mul_assoc, hnorm]
  have horth : ∀ a : BitString m,
      (∑ y : BitString m, signVal (u ⬝ᵥ y) * signVal (a ⬝ᵥ y)) =
        if u = a then (2 : ℝ) ^ m else 0 := fun a => by
    have h := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct u a
    rw [Fintype.card_fin] at h
    exact h
  simp_rw [horth]
  rw [sum_eq_single u
    (fun a _ hau => by simp only [Ne.symm hau, ↓reduceIte, Complex.ofReal_zero, zero_mul])
    (fun h => absurd (mem_univ u) h)]
  simp only [↓reduceIte, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have h2 : ((2 : ℂ) ^ m) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- The response-register Hadamard transform `responseHadamard` is an involution (`H² = I`). -/
theorem responseHadamard_involutive (ψ : ValueState ι (BitString m) W) :
    responseHadamard (responseHadamard ψ) = ψ := by
  have h0 : xorOracle (fun _ : ι => (0 : BitString m)) (responseHadamard ψ) =
      responseHadamard ψ := by
    ext ⟨i, y, w⟩
    simp only [xorOracle_apply, add_zero]
  have hp0 : phaseKickbackOracle (fun _ : ι => (0 : BitString m)) ψ = ψ := by
    ext ⟨i, u, w⟩
    have hdot : u ⬝ᵥ (0 : BitString m) = false := by
      simp only [dotProduct, Pi.zero_apply, mul_zero, sum_const_zero]
      rfl
    simp only [phaseKickbackOracle_apply, hdot, signVal_false, Complex.ofReal_one, one_mul]
  rw [← h0, responseHadamard_xorOracle_responseHadamard, hp0]

/-- **Phase-Kickback → XOR Duality**: conjugating `phaseKickbackOracle H` by `responseHadamard`
recovers `xorOracle H`. -/
theorem responseHadamard_phaseKickbackOracle_responseHadamard (H : ι → BitString m)
    (ψ : ValueState ι (BitString m) W) :
    responseHadamard (phaseKickbackOracle H (responseHadamard ψ)) = xorOracle H ψ := by
  rw [← responseHadamard_xorOracle_responseHadamard H (responseHadamard ψ),
    responseHadamard_involutive, responseHadamard_involutive]

end XorDuality

/-! ### Subset query-magnitude projections and disturbance bounds -/

section SubsetProjections

variable {ι V W α : Type*} [DecidableEq ι]

/-- Orthogonal projection of `ψ : ValueState ι V W` onto query indices `i ∈ S`. -/
@[expose] noncomputable def setQueryProj (S : Finset ι) :
    ValueState ι V W →ₗ[ℂ] ValueState ι V W :=
  projOutcomes (fun p : ι × V × W => p.1 ∈ S)

/-- Orthogonal projection of `ψ : ValueState ι V W` onto query indices `i ∉ S`. -/
@[expose] noncomputable def complQueryProj (S : Finset ι) :
    ValueState ι V W →ₗ[ℂ] ValueState ι V W :=
  projOutcomes (fun p : ι × V × W => p.1 ∉ S)

/-- Coordinate evaluation of `setQueryProj S`. -/
@[simp] theorem setQueryProj_apply (S : Finset ι) (ψ : ValueState ι V W) (p : ι × V × W) :
    (setQueryProj S ψ).ofLp p = if p.1 ∈ S then ψ.ofLp p else 0 :=
  rfl

/-- Coordinate evaluation of `complQueryProj S`. -/
@[simp] theorem complQueryProj_apply (S : Finset ι) (ψ : ValueState ι V W) (p : ι × V × W) :
    (complQueryProj S ψ).ofLp p = if p.1 ∉ S then ψ.ofLp p else 0 :=
  rfl

/-- `setQueryProj S` and `complQueryProj S` form a complementary decomposition of the identity. -/
theorem setQueryProj_add_complQueryProj (S : Finset ι) (ψ : ValueState ι V W) :
    setQueryProj S ψ + complQueryProj S ψ = ψ :=
  projOutcomes_add_projOutcomes_not (fun p : ι × V × W => p.1 ∈ S) ψ

variable [Fintype ι] [Fintype V] [Fintype W]

/-- The squared norm of `setQueryProj S ψ` is the sum of squared query-slice norms on `S`. -/
theorem norm_sq_setQueryProj (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S ψ‖ ^ 2 = ∑ i ∈ S, ‖querySlice i ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
  have hzero :
      ∑ i ∈ univ.filter (fun i => i ∉ S),
        ∑ vw : V × W, ‖(setQueryProj S ψ).ofLp (i, vw)‖ ^ 2 = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun vw _ => ?_
    simp only [setQueryProj_apply, (mem_filter.mp hi).2, ↓reduceIte, norm_zero,
      zero_pow two_ne_zero]
  rw [hzero, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun i hi => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun ⟨v, w⟩ _ => ?_
  simp only [setQueryProj_apply, hi, ↓reduceIte, querySlice_apply]

/-- The squared norm of `setQueryProj S ψ` equals the measurement probability of querying `S`. -/
theorem norm_sq_setQueryProj_eq_measureProb (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S ψ‖ ^ 2 = measureProb ψ (univ.filter fun p : ι × V × W => p.1 ∈ S) :=
  norm_projOutcomes_sq (fun p : ι × V × W => p.1 ∈ S) ψ

/-- Pythagorean decomposition of `‖ψ‖²` into `setQueryProj S ψ` and `complQueryProj S ψ`. -/
theorem norm_sq_setQueryProj_add_complQueryProj (S : Finset ι) (ψ : ValueState ι V W) :
    ‖setQueryProj S ψ‖ ^ 2 + ‖complQueryProj S ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [setQueryProj, complQueryProj, norm_projOutcomes_sq, norm_projOutcomes_sq,
    measureProb, measureProb, sum_filter_add_sum_filter_not, EuclideanSpace.norm_sq_eq]

/-- Applying `valueOracle step H` preserves the norm of `setQueryProj S ψ`:
`‖O_H (P_S ψ)‖ = ‖P_S ψ‖`. -/
theorem norm_valueOracle_setQueryProj
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (H : ι → α) (S : Finset ι) (ψ : ValueState ι V W) :
    ‖valueOracle step H (setQueryProj S ψ)‖ = ‖setQueryProj S ψ‖ :=
  (valueOracle step H).norm_map _

/-- If `G` and `H` agree outside `S`, then `O_G` and `O_H` agree identically on `complQueryProj S`.
-/
theorem valueOracle_complQueryProj_eq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (ψ : ValueState ι V W) :
    valueOracle step G (complQueryProj S ψ) = valueOracle step H (complQueryProj S ψ) := by
  ext ⟨i, v, w⟩
  simp only [valueOracle_apply, complQueryProj_apply]
  by_cases hi : i ∈ S
  · have hzero : (WithLp.toLp 2 fun v' : V => if i ∉ S then ψ.ofLp (i, v', w) else 0) =
        (0 : EuclideanSpace ℂ V) := by
      ext v'
      change (if i ∉ S then ψ.ofLp (i, v', w) else 0) = 0
      simp only [hi, not_true_eq_false, ↓reduceIte]
    rw [hzero, map_zero, map_zero]
  · rw [hagree i hi]

/-- **Sharp one-step oracle disturbance on a subset `S`**: if `G` and `H` agree outside `S`, then
`‖O_G ψ - O_H ψ‖ ≤ 2 * ‖setQueryProj S ψ‖`. -/
theorem norm_valueOracle_sub_le_of_agree_compl
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (ψ : ValueState ι V W) :
    ‖valueOracle step G ψ - valueOracle step H ψ‖ ≤ 2 * ‖setQueryProj S ψ‖ := by
  have hdecomp :
      valueOracle step G ψ - valueOracle step H ψ =
        valueOracle step G (setQueryProj S ψ) - valueOracle step H (setQueryProj S ψ) := by
    conv_lhs =>
      rw [← setQueryProj_add_complQueryProj S ψ, map_add, map_add,
        valueOracle_complQueryProj_eq step hagree ψ]
    abel
  rw [hdecomp]
  calc
    ‖valueOracle step G (setQueryProj S ψ) - valueOracle step H (setQueryProj S ψ)‖
        ≤ ‖valueOracle step G (setQueryProj S ψ)‖ + ‖valueOracle step H (setQueryProj S ψ)‖ :=
      norm_sub_le _ _
    _ = 2 * ‖setQueryProj S ψ‖ := by
      rw [(valueOracle step G).norm_map, (valueOracle step H).norm_map, two_mul]

end SubsetProjections

/-! ### Square-root measurement-probability continuity -/

/-- For any two vectors `ψ, φ` (not necessarily unit) and any acceptance event `acc`, the
square-root measurement probabilities differ by at most `‖ψ - φ‖`. -/
theorem abs_sqrt_measureProb_sub_le_norm_sub {κ : Type*} [Fintype κ]
    (ψ φ : EuclideanSpace ℂ κ) (acc : Finset κ) :
    |Real.sqrt (measureProb ψ acc) - Real.sqrt (measureProb φ acc)| ≤ ‖ψ - φ‖ := by
  have h1 : Real.sqrt (measureProb ψ acc) = ‖restrictOutcomes acc ψ‖ := by
    rw [← norm_restrictOutcomes_sq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Real.sqrt (measureProb φ acc) = ‖restrictOutcomes acc φ‖ := by
    rw [← norm_restrictOutcomes_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, h2]
  calc
    |‖restrictOutcomes acc ψ‖ - ‖restrictOutcomes acc φ‖|
        ≤ ‖restrictOutcomes acc ψ - restrictOutcomes acc φ‖ := abs_norm_sub_norm_le _ _
    _ = ‖restrictOutcomes acc (ψ - φ)‖ := by rw [← map_sub]
    _ ≤ ‖ψ - φ‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_restrictOutcomes_sq, ← measureProb_univ]
      exact measureProb_le_measureProb_univ (ψ - φ) acc

end Cslib.Crypto.QROM
