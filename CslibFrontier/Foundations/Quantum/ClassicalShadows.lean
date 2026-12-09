/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.MedianOfMeans
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Shadows of Quantum States (Huang–Kueng–Preskill 2020)

This module formalizes the classical shadow tomography framework of
[Huang, Kueng, and Preskill][HuangKuengPreskill2020], establishing:

1. **Single-qubit randomized Pauli channel & projective 3-design variance**:
   the single-qubit randomized Pauli measurement channel `M₁(A) = (A + tr(A) I) / 3`, its exact
   inverse `M₁⁻¹(B) = 3 B - tr(B) I`, the general `d`-dimensional `Projective3Design` variance
   theorem `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)`, and an unconditional `8 × 8` verification that the six
   single-qubit Pauli stabilizer eigenstates form a projective 3-design (`pauliSixStateDesign`).
2. **Multi-qubit randomized Pauli shadows & exact unbiasedness**:
   `n`-qubit randomized local Pauli measurements (`ShadowOutcome`, `pauliShadowPOVM`, `shadowPMF`),
   inverted snapshots (`shadowSnapshot`), linear estimators (`shadowEstimator`,
   `pauliShadowEstimator`), exact unbiasedness (`expect_shadowSnapshot`, `expect_shadowEstimator`,
   `expect_pauliShadowEstimator`), and the phase bridge to canonical `Cslib.Quantum.pauliString`.
3. **Exact `3^k` Pauli variance & general `k`-local Hermitian AM–GM bound**:
   exact Pauli variance `Var(ô_w) = 3^{|w|} - tr(P_w ρ)² ≤ 3^{|w|}` and general `k`-local
   Hermitian variance bounds `Var(tr(O ρ̂)) ≤ 4^k · 2^{-n} tr(O₀²) ≤ 4^k min(‖O₀‖_∞², ‖O‖_∞²)`.
4. **Weighted-`PMF` median-of-means & simultaneous sample complexity**:
   generalization of the median trick and median-of-means estimator to arbitrary finite `PMF`s,
   end-to-end quantum sample complexity `O(3^k log(M/δ) / ε²)` for Pauli observables and
   `O(4^k B² log(M/δ) / ε²)` for `k`-local observables (independent of qubit count `|ι|`), and a
   concrete million-observable witness (`M = 10^6, k = 3, ε = 1/20, δ = 1/100`).

## Main definitions

* `Cslib.Quantum.PauliBasis`, `Cslib.Quantum.pauliBasisMatrix`, `Cslib.Quantum.pauliEigenvec`:
  single-qubit Pauli measurement bases and six stabilizer eigenstates.
* `Cslib.Quantum.singleQubitShadowChannel`, `Cslib.Quantum.singleQubitShadowChannelInv`,
  `Cslib.Quantum.singleQubitSnapshot`: single-qubit depolarizing channel, inverse, and snapshot.
* `Cslib.Quantum.Projective3Design`, `Cslib.Quantum.pauliSixStateDesign`: general `d`-dimensional
  projective 3-design interface and concrete `d = 2` six-state 3-design witness.
* `Cslib.Quantum.qubitTensor`, `Cslib.Quantum.pauliWordMatrix`, `Cslib.Quantum.pauliSupport`,
  `Cslib.Quantum.pauliWeight`: multi-qubit tensor products and Hermitian Pauli strings.
* `Cslib.Quantum.ShadowOutcome`, `Cslib.Quantum.pauliShadowPOVM`, `Cslib.Quantum.shadowPMF`,
  `Cslib.Quantum.shadowSnapshot`, `Cslib.Quantum.shadowEstimator`,
  `Cslib.Quantum.pauliShadowEstimator`: `n`-qubit randomized Pauli classical shadow protocol.
* `Cslib.Quantum.IsSupportedOn`, `Cslib.Quantum.IsKLocal`: `k`-local quantum observables.
* `Cslib.Quantum.pmfExpect`, `Cslib.Quantum.pmfVar`, `Cslib.Quantum.medianOfMeansPMF`,
  `Cslib.Quantum.shadowBatchSize`, `Cslib.Quantum.shadowMedianRounds`: weighted-`PMF` moments and
  median-of-means parameters.

## Main results

* `Cslib.Quantum.Projective3Design.variance_estimator_le` &
  `Cslib.Quantum.pauliSixState_variance_le`: projective 3-design shadow variance bound
  `≤ 3 tr(O₀²)` and its unconditional `d = 2` instantiation.
* `Cslib.Quantum.expect_shadowSnapshot`, `Cslib.Quantum.expect_shadowEstimator`,
  `Cslib.Quantum.expect_pauliShadowEstimator`: exact unbiasedness of randomized Pauli shadows.
* `Cslib.Quantum.pauliShadow_var_eq`, `Cslib.Quantum.pauliShadow_var_le`,
  `Cslib.Quantum.localShadow_var_le_hs`, `Cslib.Quantum.localShadow_var_le_min_opNorm_sq`:
  exact `3^k` Pauli variance and general `k`-local `4^k` variance bounds.
* `Cslib.Quantum.pauliShadow_sampleComplexity`, `Cslib.Quantum.localShadow_sampleComplexity`,
  `Cslib.Quantum.pauliShadow_sampleComplexity_million_witness`: end-to-end quantum simultaneous
  sample-complexity guarantees.

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
-/

set_option autoImplicit false

open scoped ComplexOrder

namespace Cslib.Quantum

open Cslib.Probability

public section

/-! ### Section 1: Single-qubit Pauli bases and six stabilizer eigenstates -/

/-- The three single-qubit Pauli measurement bases (`X`, `Y`, `Z`). -/
inductive PauliBasis : Type
  | X
  | Y
  | Z
  deriving Repr

/-- Decidable equality on `PauliBasis`. -/
instance : DecidableEq PauliBasis
  | .X, .X | .Y, .Y | .Z, .Z => isTrue rfl
  | .X, .Y | .X, .Z | .Y, .X | .Y, .Z | .Z, .X | .Z, .Y => isFalse (by intro h; cases h)

/-- Equivalence between `PauliBasis` and `Fin 3`. -/
private def pauliBasisEquivFin3 : PauliBasis ≃ Fin 3 where
  toFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  invFun
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .Z
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `PauliBasis` is finite with cardinality `3`. -/
instance : Fintype PauliBasis where
  elems := {.X, .Y, .Z}
  complete b := by cases b <;> simp

@[simp]
private theorem card_pauliBasis : Fintype.card PauliBasis = 3 := by
  simpa using Fintype.card_congr pauliBasisEquivFin3

/-- Sums over `PauliBasis` expand as `f .X + f .Y + f .Z`. -/
private theorem sum_pauliBasis {M : Type*} [AddCommMonoid M] (f : PauliBasis → M) :
    ∑ b : PauliBasis, f b = f .X + f .Y + f .Z := by
  have h := Fintype.sum_equiv pauliBasisEquivFin3 f (fun i => f (pauliBasisEquivFin3.symm i))
    (fun b => by simp)
  rw [h, Fin.sum_univ_three]
  rfl

/-- Canonical `2 × 2` Pauli matrix for each `PauliBasis`, reusing `pauliX`, `pauliY`, `pauliZ`. -/
noncomputable def pauliBasisMatrix : PauliBasis → Matrix Bool Bool ℂ
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

/-- `pauliBasisMatrix .X` is `pauliX`. -/
@[simp]
theorem pauliBasisMatrix_X : pauliBasisMatrix .X = pauliX := by rfl

/-- `pauliBasisMatrix .Y` is `pauliY`. -/
@[simp]
theorem pauliBasisMatrix_Y : pauliBasisMatrix .Y = pauliY := by rfl

/-- `pauliBasisMatrix .Z` is `pauliZ`. -/
@[simp]
theorem pauliBasisMatrix_Z : pauliBasisMatrix .Z = pauliZ := by rfl

private theorem pauliBasisMatrix_isHermitian (b : PauliBasis) :
    (pauliBasisMatrix b).IsHermitian := by
  cases b
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

@[simp]
private theorem pauliBasisMatrix_mul_self (b : PauliBasis) :
    pauliBasisMatrix b * pauliBasisMatrix b = 1 := by
  cases b
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Every single-qubit Pauli basis matrix is traceless. -/
@[simp]
theorem trace_pauliBasisMatrix (b : PauliBasis) : (pauliBasisMatrix b).trace = 0 := by
  cases b <;> simp [Matrix.trace, pauliBasisMatrix]

/-- Hilbert–Schmidt orthogonality of the single-qubit Pauli matrices. -/
theorem trace_pauliBasisMatrix_mul (b b' : PauliBasis) :
    (pauliBasisMatrix b * pauliBasisMatrix b').trace = if b = b' then 2 else 0 := by
  cases b <;> cases b' <;>
    simp [Matrix.trace, Matrix.mul_apply, pauliBasisMatrix] <;> ring

/-- Exact Pauli basis expansion of any single-qubit `2 × 2` matrix. -/
private theorem pauli_expansion_singleQubit (A : Matrix Bool Bool ℂ) :
    A = (2 : ℂ)⁻¹ • (A.trace • (1 : Matrix Bool Bool ℂ) +
      ∑ b : PauliBasis, (pauliBasisMatrix b * A).trace • pauliBasisMatrix b) := by
  ext i j
  rw [sum_pauliBasis]
  cases i <;> cases j <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_bool, pauliBasisMatrix, pauliX_apply, pauliY_apply,
      pauliZ_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false,
      Bool.not_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      mul_neg, neg_mul]
  · ring
  · linear_combination (2 : ℂ)⁻¹ * (A false true - A true false) * Complex.I_sq
  · linear_combination (2 : ℂ)⁻¹ * (A true false - A false true) * Complex.I_sq
  · ring

/-- The six single-qubit Pauli stabilizer unit eigenstates: `s = false` is the `+1` eigenstate
and `s = true` is the `-1` eigenstate of `pauliBasisMatrix b`. -/
noncomputable def pauliEigenvec (b : PauliBasis) (s : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 <| fun c : Bool =>
    match b, s, c with
    | .Z, false, false => 1
    | .Z, false, true  => 0
    | .Z, true,  false => 0
    | .Z, true,  true  => 1
    | .X, false, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .X, false, true  => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .X, true,  false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .X, true,  true  => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .Y, false, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .Y, false, true  => Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .Y, true,  false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | .Y, true,  true  => -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Every single-qubit Pauli stabilizer eigenstate has unit Euclidean norm. -/
theorem norm_pauliEigenvec (b : PauliBasis) (s : Bool) : ‖pauliEigenvec b s‖ = 1 := by
  have hsq : ‖pauliEigenvec b s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases b <;> cases s <;>
      simp [pauliEigenvec, norm_inv, Complex.norm_real, Complex.norm_I] <;> ring
  have hnn : 0 ≤ ‖pauliEigenvec b s‖ := norm_nonneg _
  nlinarith

/-- Closed-form eigenprojector identity `|ψ_{b,s}⟩⟨ψ_{b,s}| = (I + (-1)^s P_b) / 2`. -/
theorem pureState_pauliEigenvec (b : PauliBasis) (s : Bool) :
    pureState (pauliEigenvec b s) =
      (2 : ℂ)⁻¹ • (1 + (if s then (-1 : ℂ) else 1) • pauliBasisMatrix b) := by
  ext i j
  have hconj : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq := inv_sqrt_two_mul_self
  have hI : star (Complex.I) = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  cases b <;> cases s <;> cases i <;> cases j <;>
    simp only [pureState_apply, pauliEigenvec, pauliBasisMatrix, pauliX_apply, pauliY_apply,
      pauliZ_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte,
      star_zero, star_one, star_neg, star_mul', hconj, hI, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_neg, mul_comm, mul_left_comm, hsq] <;>
    first | ring1 | linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- Each Pauli eigenstate projector is a valid density matrix. -/
private theorem isDensityMatrix_pureState_pauliEigenvec (b : PauliBasis) (s : Bool) :
    IsDensityMatrix (pureState (pauliEigenvec b s)) :=
  isDensityMatrix_pureState (norm_pauliEigenvec b s)

/-- Each Pauli eigenstate projector has trace `1`. -/
@[simp]
private theorem trace_pureState_pauliEigenvec (b : PauliBasis) (s : Bool) :
    (pureState (pauliEigenvec b s)).trace = 1 :=
  (isDensityMatrix_pureState_pauliEigenvec b s).trace_eq_one

private theorem sum_pureState_pauliEigenvec (b : PauliBasis) :
    ∑ s : Bool, pureState (pauliEigenvec b s) = (1 : Matrix Bool Bool ℂ) := by
  rw [Fintype.sum_bool]
  ext i j
  simp only [pureState_pauliEigenvec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

/-! ### Section 2: Single-qubit randomized Pauli measurement channel and exact inverse -/

/-- The single-qubit randomized Pauli measurement channel
`M₁(A) = (1 / 3) ∑_{b ∈ {X,Y,Z}} ∑_{s ∈ Bool} tr(|ψ_{b,s}⟩⟨ψ_{b,s}| A) |ψ_{b,s}⟩⟨ψ_{b,s}|`. -/
noncomputable def singleQubitShadowChannel (A : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
    (pureState (pauliEigenvec b s) * A).trace • pureState (pauliEigenvec b s)

/-- Exact depolarizing formula `M₁(A) = (A + tr(A) I) / 3` for the single-qubit randomized
Pauli measurement channel. -/
theorem singleQubitShadowChannel_eq (A : Matrix Bool Bool ℂ) :
    singleQubitShadowChannel A = (3 : ℂ)⁻¹ • (A + A.trace • (1 : Matrix Bool Bool ℂ)) := by
  have hinner : ∀ b : PauliBasis,
      (∑ s : Bool, (pureState (pauliEigenvec b s) * A).trace • pureState (pauliEigenvec b s)) =
        (2 : ℂ)⁻¹ • (A.trace • (1 : Matrix Bool Bool ℂ) +
          (pauliBasisMatrix b * A).trace • pauliBasisMatrix b) := by
    intro b
    rw [Fintype.sum_bool]
    simp only [pureState_pauliEigenvec, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul,
      smul_mul_assoc, add_mul, neg_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg,
      one_mul, smul_eq_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
    ring
  rw [singleQubitShadowChannel]
  simp_rw [hinner]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_pauliBasis]
  have hexp := pauli_expansion_singleQubit A
  have hsumP :
      (∑ b : PauliBasis, (pauliBasisMatrix b * A).trace • pauliBasisMatrix b) =
        (2 : ℂ) • A - A.trace • (1 : Matrix Bool Bool ℂ) := by
    have h2 : (2 : ℂ) • A = A.trace • (1 : Matrix Bool Bool ℂ) +
        ∑ b : PauliBasis, (pauliBasisMatrix b * A).trace • pauliBasisMatrix b := by
      conv_lhs => rw [hexp]
      rw [smul_smul]
      norm_num
    rw [h2, add_sub_cancel_left]
  rw [hsumP]
  have h3 : (3 : ℕ) • (A.trace • (1 : Matrix Bool Bool ℂ)) =
      ((3 : ℂ) * A.trace) • (1 : Matrix Bool Bool ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [h3]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- The exact inverse `M₁⁻¹(B) = 3 B - tr(B) I` of the single-qubit randomized Pauli channel. -/
noncomputable def singleQubitShadowChannelInv (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (3 : ℂ) • B - B.trace • (1 : Matrix Bool Bool ℂ)

/-- Formula specification for `singleQubitShadowChannelInv`. -/
theorem singleQubitShadowChannelInv_eq (B : Matrix Bool Bool ℂ) :
    singleQubitShadowChannelInv B = (3 : ℂ) • B - B.trace • (1 : Matrix Bool Bool ℂ) := by rfl

/-- Left inverse identity `M₁⁻¹(M₁(A)) = A`. -/
@[simp]
theorem singleQubitShadowChannelInv_comp (A : Matrix Bool Bool ℂ) :
    singleQubitShadowChannelInv (singleQubitShadowChannel A) = A := by
  rw [singleQubitShadowChannelInv, singleQubitShadowChannel_eq]
  have htr : ((3 : ℂ)⁻¹ • (A + A.trace • (1 : Matrix Bool Bool ℂ))).trace = A.trace := by
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_bool]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [htr, smul_smul]
  norm_num

/-- Right inverse identity `M₁(M₁⁻¹(B)) = B`. -/
@[simp]
theorem singleQubitShadowChannel_comp_inv (B : Matrix Bool Bool ℂ) :
    singleQubitShadowChannel (singleQubitShadowChannelInv B) = B := by
  rw [singleQubitShadowChannel_eq, singleQubitShadowChannelInv]
  have htr : ((3 : ℂ) • B - B.trace • (1 : Matrix Bool Bool ℂ)).trace = B.trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_bool]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [htr, sub_add_cancel, smul_smul]
  norm_num

/-- `singleQubitShadowChannelInv` preserves trace. -/
@[simp]
private theorem trace_singleQubitShadowChannelInv (B : Matrix Bool Bool ℂ) :
    (singleQubitShadowChannelInv B).trace = B.trace := by
  rw [singleQubitShadowChannelInv, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_bool]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The single-qubit Pauli classical shadow snapshot `ρ̂_{b,s} = M₁⁻¹(|ψ_{b,s}⟩⟨ψ_{b,s}|)`. -/
noncomputable def singleQubitSnapshot (b : PauliBasis) (s : Bool) : Matrix Bool Bool ℂ :=
  singleQubitShadowChannelInv (pureState (pauliEigenvec b s))

/-- Snapshot formula `M₁⁻¹(|ψ_{b,s}⟩⟨ψ_{b,s}|) = 3 |ψ_{b,s}⟩⟨ψ_{b,s}| - I`. -/
private theorem singleQubitShadowChannelInv_pureState_pauliEigenvec (b : PauliBasis) (s : Bool) :
    singleQubitShadowChannelInv (pureState (pauliEigenvec b s)) =
      (3 : ℂ) • pureState (pauliEigenvec b s) - 1 := by
  rw [singleQubitShadowChannelInv, trace_pureState_pauliEigenvec, one_smul]

/-- Explicit projector formula `singleQubitSnapshot b s = 3 |ψ_{b,s}⟩⟨ψ_{b,s}| - I`. -/
theorem singleQubitSnapshot_eq (b : PauliBasis) (s : Bool) :
    singleQubitSnapshot b s = (3 : ℂ) • pureState (pauliEigenvec b s) - 1 :=
  singleQubitShadowChannelInv_pureState_pauliEigenvec b s

/-- Pauli expansion `M₁⁻¹(|ψ_{b,s}⟩⟨ψ_{b,s}|) = (I + 3 (-1)^s P_b) / 2`. -/
private theorem singleQubitShadowChannelInv_pureState_pauliEigenvec_pauli (b : PauliBasis) (s :
    Bool) :
    singleQubitShadowChannelInv (pureState (pauliEigenvec b s)) =
      (2 : ℂ)⁻¹ • (1 + (3 : ℂ) • (if s then (-1 : ℂ) else 1) • pauliBasisMatrix b) := by
  rw [singleQubitShadowChannelInv_pureState_pauliEigenvec, pureState_pauliEigenvec]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  ring

private theorem singleQubitSnapshot_pauli (b : PauliBasis) (s : Bool) :
    singleQubitSnapshot b s =
      (2 : ℂ)⁻¹ • (1 + (3 : ℂ) • (if s then (-1 : ℂ) else 1) • pauliBasisMatrix b) :=
  singleQubitShadowChannelInv_pureState_pauliEigenvec_pauli b s

@[simp]
private theorem trace_singleQubitSnapshot (b : PauliBasis) (s : Bool) :
    (singleQubitSnapshot b s).trace = 1 := by
  rw [singleQubitSnapshot, trace_singleQubitShadowChannelInv, trace_pureState_pauliEigenvec]

private theorem trace_pauliBasisMatrix_mul_singleQubitSnapshot (b b' : PauliBasis) (s : Bool) :
    (pauliBasisMatrix b' * singleQubitSnapshot b s).trace =
      if b' = b then (if s then -3 else 3) else 0 := by
  rw [singleQubitSnapshot_pauli, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, trace_pauliBasisMatrix, zero_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_pauliBasisMatrix_mul]
  by_cases h : b' = b
  · subst h
    cases s <;> simp <;> ring
  · simp [h]

/-! ### Section 3: Tensor powers, permutation operators, and general projective 3-designs -/

/-- The `t`-fold tensor power `A^{⊗ t}` acting on `(Fin t → ι)`. -/
def matrixTensorPow {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun i j => ∏ r : Fin t, A (i r) (j r)

/-- Entrywise formula for `matrixTensorPow`. -/
@[simp]
theorem matrixTensorPow_apply {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) (i j : Fin t → ι) :
    matrixTensorPow t A i j = ∏ r : Fin t, A (i r) (j r) := by rfl

/-- The permutation operator `W_π` on `(ℂ^ι)^{⊗ t}` sending basis states via `i r = j (π r)`. -/
def permOperator {ι : Type*} [DecidableEq ι] (t : ℕ) (π : Equiv.Perm (Fin t)) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun i j => if ∀ r : Fin t, i r = j (π r) then 1 else 0

/-- Entrywise formula for `permOperator`. -/
@[simp]
theorem permOperator_apply {ι : Type*} [DecidableEq ι] (t : ℕ) (π : Equiv.Perm (Fin t))
    (i j : Fin t → ι) :
    permOperator (ι := ι) t π i j = if ∀ r : Fin t, i r = j (π r) then 1 else 0 := by rfl

/-- The traceless component `O₀ = O - (tr(O) / d) I` of a matrix on `ℂ^ι`. -/
noncomputable def tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  O - ((Fintype.card ι : ℂ)⁻¹ * O.trace) • (1 : Matrix ι ι ℂ)

/-- Formula specification for `tracelessPart`. -/
theorem tracelessPart_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℂ) :
    tracelessPart O = O - ((Fintype.card ι : ℂ)⁻¹ * O.trace) • (1 : Matrix ι ι ℂ) := by rfl

@[simp]
private theorem trace_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (O : Matrix ι ι ℂ) : (tracelessPart O).trace = 0 := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tracelessPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp [hd]
  ring

/-- A traceless matrix equals its own `tracelessPart`. -/
private theorem tracelessPart_of_trace_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.trace = 0) : tracelessPart O = O := by
  rw [tracelessPart, hO, mul_zero, zero_smul, sub_zero]

private theorem isHermitian_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) : (tracelessPart O).IsHermitian := by
  rw [tracelessPart, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hO.eq]
  have htr : star O.trace = O.trace := by
    rw [← Matrix.trace_conjTranspose, hO.eq]
  have hd : star ((Fintype.card ι : ℂ)⁻¹) = (Fintype.card ι : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
  rw [star_mul', htr, hd, mul_comm]

private theorem star_trace_mul_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (A * B).trace = (A * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

private theorem trace_tracelessPart_sq_re_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    (tracelessPart O * tracelessPart O).trace.re ≤ (O * O).trace.re := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htrC :
      (tracelessPart O * tracelessPart O).trace =
        (O * O).trace - (Fintype.card ι : ℂ)⁻¹ * O.trace ^ 2 := by
    simp only [tracelessPart, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
    field_simp [hd]
    ring
  have hOtr : O.trace = ((O.trace.re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.mp
      (by rw [← Complex.star_def, ← Matrix.trace_conjTranspose, hO.eq])).symm
  have hre :
      (tracelessPart O * tracelessPart O).trace.re =
        (O * O).trace.re - (Fintype.card ι : ℝ)⁻¹ * (O.trace.re) ^ 2 := by
    have h := congrArg Complex.re htrC
    rw [hOtr] at h
    simpa [Complex.sub_re, Complex.mul_re, sq] using h
  have hnn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * (O.trace.re) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)) (sq_nonneg _)
  linarith

/-- Explicit enumeration of the two permutations in `Equiv.Perm (Fin 2)`. -/
private theorem sum_perm_fin2 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ π : Equiv.Perm (Fin 2), f π = f 1 + f (Equiv.swap 0 1) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have huniv : ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ :=
    Finset.eq_univ_of_card _
      (by rw [Finset.card_pair hne, Fintype.card_perm, Fintype.card_fin]; rfl)
  rw [← huniv, Finset.sum_pair hne]

private def perm3_01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def perm3_02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def perm3_12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def perm3_012 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def perm3_021 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2

/-- Explicit enumeration of the six permutations in `Equiv.Perm (Fin 3)`. -/
private theorem sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ π : Equiv.Perm (Fin 3), f π =
      f 1 + f perm3_01 + f perm3_02 + f perm3_12 + f perm3_012 + f perm3_021 := by
  have h1 : (1 : Equiv.Perm (Fin 3)) ∉
      ({perm3_01, perm3_02, perm3_12, perm3_012, perm3_021} : Finset _) := by decide
  have h2 : perm3_01 ∉ ({perm3_02, perm3_12, perm3_012, perm3_021} : Finset _) := by decide
  have h3 : perm3_02 ∉ ({perm3_12, perm3_012, perm3_021} : Finset _) := by decide
  have h4 : perm3_12 ∉ ({perm3_012, perm3_021} : Finset _) := by decide
  have h5 : perm3_012 ≠ perm3_021 := by decide
  have huniv : ({1, perm3_01, perm3_02, perm3_12, perm3_012, perm3_021} :
      Finset (Equiv.Perm (Fin 3))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      simp only [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_pair h5,
        Fintype.card_perm, Fintype.card_fin]
      rfl)
  rw [← huniv, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_pair h5]
  abel

private noncomputable def depolShadowChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (((Fintype.card ι : ℂ) + 1)⁻¹) • (A + A.trace • (1 : Matrix ι ι ℂ))

private noncomputable def depolShadowChannelInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ) + 1) • B - B.trace • (1 : Matrix ι ι ℂ)

@[simp]
private theorem depolShadowChannelInv_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : depolShadowChannelInv (depolShadowChannel A) = A := by
  have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  rw [depolShadowChannelInv, depolShadowChannel]
  have htr :
      ((((Fintype.card ι : ℂ) + 1)⁻¹) • (A + A.trace • (1 : Matrix ι ι ℂ))).trace = A.trace := by
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      smul_eq_mul]
    field_simp [hd1]
    ring
  rw [htr, smul_smul, mul_inv_cancel₀ hd1, one_smul, add_sub_cancel_right]

/-- Right inverse identity `M_d(M_d⁻¹(B)) = B`. -/
@[simp]
private theorem depolShadowChannel_comp_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : depolShadowChannel (depolShadowChannelInv B) = B := by
  have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  rw [depolShadowChannel, depolShadowChannelInv]
  have htr :
      (((Fintype.card ι : ℂ) + 1) • B - B.trace • (1 : Matrix ι ι ℂ)).trace = B.trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [htr, sub_add_cancel, smul_smul, inv_mul_cancel₀ hd1, one_smul]

/-- `depolShadowChannelInv` preserves trace. -/
@[simp]
private theorem trace_depolShadowChannelInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : (depolShadowChannelInv B).trace = B.trace := by
  rw [depolShadowChannelInv, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  ring

/-- `depolShadowChannelInv` preserves Hermiticity. -/
private theorem depolShadowChannelInv_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) : (depolShadowChannelInv B).IsHermitian := by
  rw [depolShadowChannelInv, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hB.eq]
  have htr : star B.trace = B.trace := by
    rw [← Matrix.trace_conjTranspose, hB.eq]
  have hd1 : star ((Fintype.card ι : ℂ) + 1) = (Fintype.card ι : ℂ) + 1 := by
    simp
  rw [htr, hd1]

/-- A finite weighted projective 3-design on `ℂ^ι`: an ensemble of unit vectors `state x` with
probability weights `weight x` whose third tensor moment matches the Haar average over the
symmetric subspace `Sym^3(ℂ^ι)`. -/
structure Projective3Design (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] where
  /-- Probability weight of each ensemble member. -/
  weight : α → ℝ
  /-- Unit state vector of each ensemble member. -/
  state : α → EuclideanSpace ℂ ι
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ x, 0 ≤ weight x
  /-- Weights sum to `1`. -/
  sum_weight : ∑ x, weight x = 1
  /-- Each ensemble vector has unit Euclidean norm. -/
  norm_state : ∀ x, ‖state x‖ = 1
  /-- Exact third-moment projective 3-design identity on `(ℂ^ι)^{⊗ 3}`. -/
  thirdMoment :
    (∑ x, (weight x : ℂ) • matrixTensorPow 3 (pureState (state x))) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π

private theorem ascFactorial_three (d : ℕ) :
    Nat.ascFactorial d 3 = d * (d + 1) * (d + 2) := by
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private theorem ascFactorial_two (d : ℕ) :
    Nat.ascFactorial d 2 = d * (d + 1) := by
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

namespace Projective3Design

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

private theorem sum_ite_eq_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Prop) [Decidable P] (a b : ι) :
    (∑ k : ι, if P ∧ a = k ∧ k = b then (1 : ℂ) else 0) = if P ∧ a = b then 1 else 0 := by
  by_cases h : P ∧ a = b
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun k _ hk =>
      ite_eq_right fun hk' => hk hk'.2.1.symm]
    exact ite_eq_left ⟨h.1, rfl, h.2⟩
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h ⟨hk.1, hk.2.1.trans hk.2.2⟩

private theorem sum_matrixTensorPow_traceLast {ι α : Type*} [Fintype ι] [Fintype α]
    (w : α → ℝ) (ψ : α → EuclideanSpace ℂ ι) (hψ : ∀ x, ‖ψ x‖ = 1) (t : ℕ) (i j : Fin t → ι) :
    (∑ k : ι, (∑ x, (w x : ℂ) • matrixTensorPow (t + 1) (pureState (ψ x)))
        (Fin.snoc i k) (Fin.snoc j k)) =
      (∑ x, (w x : ℂ) • matrixTensorPow t (pureState (ψ x))) i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have htr : ∑ k : ι, pureState (ψ x) k k = 1 := (isDensityMatrix_pureState (hψ x)).trace_eq_one
  calc ∑ k : ι, (w x : ℂ) * ((∏ r : Fin t, pureState (ψ x) (i r) (j r)) * pureState (ψ x) k k)
      = (w x : ℂ) * (∏ r : Fin t, pureState (ψ x) (i r) (j r)) * ∑ k : ι, pureState (ψ x) k k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = (w x : ℂ) * ∏ r : Fin t, pureState (ψ x) (i r) (j r) := by rw [htr, mul_one]

/-- Every projective 3-design is automatically a projective 2-design (obtained by partial-tracing
the third tensor copy of `thirdMoment`). -/
theorem secondMoment (D : Projective3Design ι α) :
    (∑ x, (D.weight x : ℂ) • matrixTensorPow 2 (pureState (D.state x))) =
      (((Nat.ascFactorial (Fintype.card ι) 2 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π := by
  by_cases hne : Nonempty ι
  · ext i j
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun k _ =>
      congrFun (congrFun D.thirdMoment (Fin.snoc i k)) (Fin.snoc j k)
    rw [sum_matrixTensorPow_traceLast D.weight D.state D.norm_state 2 i j] at hsum
    have hrhs_perm :
        (∑ k : ι,
          (∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π)
            (Fin.snoc i k) (Fin.snoc j k)) =
          ((Fintype.card ι : ℂ) + 2) *
            ((∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π) i j) := by
      have hsn0 (u : Fin 2 → ι) (k : ι) : (Fin.snoc u k : Fin 3 → ι) 0 = u 0 := by simp [Fin.snoc]
      have hsn1 (u : Fin 2 → ι) (k : ι) : (Fin.snoc u k : Fin 3 → ι) 1 = u 1 := by simp [Fin.snoc]
      have hsn2 (u : Fin 2 → ι) (k : ι) : (Fin.snoc u k : Fin 3 → ι) 2 = k := by simp [Fin.snoc]
      simp_rw [Matrix.sum_apply]
      simp only [sum_perm_fin3, sum_perm_fin2, permOperator_apply, Fin.forall_fin_succ,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true,
        Equiv.Perm.coe_one, id_eq, perm3_01, perm3_02, perm3_12, perm3_012, perm3_021,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
        hsn0, hsn1, hsn2]
      have hswap (a b c d : ι) :
          (∑ k : ι, if a = k ∧ b = c ∧ k = d then (1 : ℂ) else 0) =
            if a = d ∧ b = c then 1 else 0 := by
        simpa only [and_assoc, and_left_comm, and_comm] using
          sum_ite_eq_and_eq (b = c) a d
      have h02 := hswap (i 0) (i 1) (j 1) (j 0)
      have h12 := sum_ite_eq_and_eq (i 0 = j 0) (i 1) (j 1)
      have h012 := sum_ite_eq_and_eq (i 0 = j 1) (i 1) (j 0)
      have h021 := hswap (i 0) (i 1) (j 0) (j 1)
      simp only [Finset.sum_add_distrib, h02, h12, h012, h021, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      by_cases ha : i 0 = j 0 ∧ i 1 = j 1 <;> by_cases hb : i 0 = j 1 ∧ i 1 = j 0 <;>
        simp only [ha, hb, ↓reduceIte] <;> ring
    rw [hsum]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hrhs_perm]
    have hd2 : ((Fintype.card ι : ℂ) + 2) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card ι + 1)
    rw [ascFactorial_three, ascFactorial_two]
    push_cast
    field_simp [hd2]
  · ext i j
    exact False.elim (hne ⟨i 0⟩)

private theorem firstMoment (D : Projective3Design ι α) :
    (∑ x, (D.weight x : ℂ) • pureState (D.state x)) =
      ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
  by_cases hne : Nonempty ι
  · ext u v
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun k _ =>
      congrFun (congrFun D.secondMoment (Fin.snoc (fun _ : Fin 1 => u) k))
        (Fin.snoc (fun _ : Fin 1 => v) k)
    rw [sum_matrixTensorPow_traceLast D.weight D.state D.norm_state 1
      (fun _ => u) (fun _ => v)] at hsum
    have hlhs_eq :
        (∑ x, (D.weight x : ℂ) • matrixTensorPow 1 (pureState (D.state x)))
          (fun _ => u) (fun _ => v) =
        (∑ x, (D.weight x : ℂ) • pureState (D.state x)) u v := by
      simp [matrixTensorPow_apply]
    have hrhs_perm :
        (∑ k : ι,
          (∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π)
            (Fin.snoc (fun _ : Fin 1 => u) k) (Fin.snoc (fun _ : Fin 1 => v) k)) =
          ((Fintype.card ι : ℂ) + 1) * (1 : Matrix ι ι ℂ) u v := by
      have hsn0 (w k : ι) : (Fin.snoc (fun _ : Fin 1 => w) k : Fin 2 → ι) 0 = w := by
        simp [Fin.snoc]
      have hsn1 (w k : ι) : (Fin.snoc (fun _ : Fin 1 => w) k : Fin 2 → ι) 1 = k := by
        simp [Fin.snoc]
      simp_rw [Matrix.sum_apply]
      simp only [sum_perm_fin2, permOperator_apply, Fin.forall_fin_two, hsn0, hsn1,
        Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, and_true,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.one_apply]
      have hswap : (∑ k : ι, if u = k ∧ k = v then (1 : ℂ) else 0) = if u = v then 1 else 0 := by
        simpa only [true_and] using sum_ite_eq_and_eq True u v
      rw [hswap]
      ring
    rw [← hlhs_eq, hsum]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hrhs_perm, ascFactorial_two]
    have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
    push_cast
    field_simp [hd1]
  · ext u v
    exact False.elim (hne ⟨u⟩)

/-- Canonical `POVM α ι` induced by a projective 3-design, with effects
`E_x = (d * weight x) • |ψ_x⟩⟨ψ_x|`. -/
noncomputable def toPOVM [Nonempty ι] (D : Projective3Design ι α) : POVM α ι where
  effect x := (((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x)
  posSemidef x := by
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * D.weight x :=
      mul_nonneg (Nat.cast_nonneg _) (D.weight_nonneg x)
    have hC : ((((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x)) =
        ((Fintype.card ι : ℝ) * D.weight x) • pureState (D.state x) := rfl
    rw [hC]
    exact (posSemidef_pureState (D.state x)).smul hnn
  sum_effect := by
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hfactor :
        (∑ x, (((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x)) =
          (Fintype.card ι : ℂ) • ∑ x, (D.weight x : ℂ) • pureState (D.state x) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul]
      push_cast
      rfl
    rw [hfactor, D.firstMoment, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- Effect formula for `Projective3Design.toPOVM`. -/
@[simp]
theorem toPOVM_effect [Nonempty ι] (D : Projective3Design ι α) (x : α) :
    D.toPOVM.effect x =
      (((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x) := by rfl

/-- Born-rule probability of outcome `x` under `D.toPOVM` on density matrix `ρ`. -/
private theorem densityProb_toPOVM [Nonempty ι] (D : Projective3Design ι α) (ρ : Matrix ι ι ℂ)
    (x : α) :
    D.toPOVM.densityProb ρ x =
      (Fintype.card ι : ℝ) * D.weight x * (pureState (D.state x) * ρ).trace.re := by
  rw [POVM.densityProb, toPOVM_effect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

private theorem channel_eq (D : Projective3Design ι α) (A : Matrix ι ι ℂ) :
    (∑ x, ((Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * A).trace) •
        pureState (D.state x)) = depolShadowChannel A := by
  by_cases hne : Nonempty ι
  · ext u v
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun a _ =>
      Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun b _ =>
        congrArg (· * A b a) (congrFun (congrFun D.secondMoment
          (Fin.cons u (fun _ => a))) (Fin.cons v (fun _ => b)))
    have hlhs :
        (∑ a : ι, ∑ b : ι,
          (∑ x, (D.weight x : ℂ) • matrixTensorPow 2 (pureState (D.state x)))
            (Fin.cons u (fun _ => a)) (Fin.cons v (fun _ => b)) * A b a) =
          ∑ x, (D.weight x : ℂ) * (pureState (D.state x) * A).trace *
            pureState (D.state x) u v := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul,
        Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hrhs :
        (∑ a : ι, ∑ b : ι,
          (∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π)
            (Fin.cons u (fun _ => a)) (Fin.cons v (fun _ => b)) * A b a) =
          A.trace * (1 : Matrix ι ι ℂ) u v + A u v := by
      simp_rw [Matrix.sum_apply]
      simp only [sum_perm_fin2, permOperator_apply, Fin.forall_fin_two,
        Fin.cons_zero, Fin.cons_one, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
        Equiv.swap_apply_right, add_mul, Finset.sum_add_distrib, Matrix.one_apply]
      have hterm1 : (∑ a : ι, ∑ b : ι, (if u = v ∧ a = b then (1 : ℂ) else 0) * A b a) =
          A.trace * (if u = v then 1 else 0) := by
        by_cases huv : u = v
        · subst huv
          simp [Matrix.trace, Matrix.diag_apply]
        · simp [huv]
      have hterm2 : (∑ a : ι, ∑ b : ι, (if u = b ∧ a = v then (1 : ℂ) else 0) * A b a) = A u v := by
        rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v) fun a _ hav =>
          Finset.sum_eq_zero fun b _ => by simp [hav]]
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun b _ hbu => by simp [Ne.symm hbu]]
        simp
      rw [hterm1, hterm2]
    rw [hlhs] at hsum
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    rw [hrhs] at hsum
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Matrix.sum_apply, Matrix.smul_apply, depolShadowChannel, Matrix.add_apply,
      smul_eq_mul]
    calc ∑ x, (Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * A).trace *
            pureState (D.state x) u v
        = (Fintype.card ι : ℂ) *
            ∑ x, (D.weight x : ℂ) * ((pureState (D.state x) * A).trace *
              pureState (D.state x) u v) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ = (Fintype.card ι : ℂ) *
            ((((Nat.ascFactorial (Fintype.card ι) 2 : ℕ) : ℂ))⁻¹ *
              (A.trace * (1 : Matrix ι ι ℂ) u v + A u v)) := by rw [hsum]
      _ = ((Fintype.card ι : ℂ) + 1)⁻¹ * (A u v + A.trace * (1 : Matrix ι ι ℂ) u v) := by
            rw [ascFactorial_two]
            push_cast
            field_simp [hd]
            ring
  · ext u v
    exact False.elim (hne ⟨u⟩)

/-- Classical shadow snapshot `ρ̂_x = M_d⁻¹(|ψ_x⟩⟨ψ_x|) = (d + 1) |ψ_x⟩⟨ψ_x| - I`. -/
noncomputable def snapshot (D : Projective3Design ι α) (x : α) : Matrix ι ι ℂ :=
  depolShadowChannelInv (pureState (D.state x))

/-- Explicit formula `D.snapshot x = (d + 1) |ψ_x⟩⟨ψ_x| - I`. -/
theorem snapshot_eq (D : Projective3Design ι α) (x : α) :
    D.snapshot x = ((Fintype.card ι : ℂ) + 1) • pureState (D.state x) - 1 := by
  rw [snapshot, depolShadowChannelInv, (isDensityMatrix_pureState (D.norm_state x)).trace_eq_one,
    one_smul]

/-- Every shadow snapshot is Hermitian. -/
private theorem snapshot_isHermitian (D : Projective3Design ι α) (x : α) :
    (D.snapshot x).IsHermitian :=
  depolShadowChannelInv_isHermitian (posSemidef_pureState (D.state x)).isHermitian

/-- Every shadow snapshot has trace `1`. -/
@[simp]
private theorem trace_snapshot (D : Projective3Design ι α) (x : α) : (D.snapshot x).trace = 1 := by
  rw [snapshot, trace_depolShadowChannelInv,
    (isDensityMatrix_pureState (D.norm_state x)).trace_eq_one]

private theorem expect_snapshot_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (∑ x, (D.toPOVM.densityProb ρ x : ℂ) • D.snapshot x) = ρ := by
  have hprob : ∀ x, (D.toPOVM.densityProb ρ x : ℂ) =
      (Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * ρ).trace := by
    intro x
    rw [D.densityProb_toPOVM ρ x]
    have htr := (Complex.conj_eq_iff_re.mp (star_trace_mul_of_isHermitian
      (posSemidef_pureState (D.state x)).isHermitian hρ.posSemidef.isHermitian)).symm
    push_cast
    rw [← htr]
  simp_rw [hprob, snapshot, depolShadowChannelInv]
  have hlin :
      (∑ x, ((Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * ρ).trace) •
          (((Fintype.card ι : ℂ) + 1) • pureState (D.state x) -
            (pureState (D.state x)).trace • (1 : Matrix ι ι ℂ))) =
        depolShadowChannelInv
          (∑ x, ((Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * ρ).trace) •
            pureState (D.state x)) := by
    rw [depolShadowChannelInv, Finset.smul_sum, Matrix.trace_sum, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul, smul_smul, smul_smul,
      mul_comm ((Fintype.card ι : ℂ) + 1)]
  rw [hlin, D.channel_eq, depolShadowChannelInv_comp]

private theorem expect_estimator_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (∑ x, D.toPOVM.densityProb ρ x * (O * D.snapshot x).trace.re) = (O * ρ).trace.re := by
  have hC :
      (∑ x, (D.toPOVM.densityProb ρ x : ℂ) * (O * D.snapshot x).trace) = (O * ρ).trace := by
    calc
      (∑ x, (D.toPOVM.densityProb ρ x : ℂ) * (O * D.snapshot x).trace)
          = (O * ∑ x, (D.toPOVM.densityProb ρ x : ℂ) • D.snapshot x).trace := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (O * ρ).trace := by rw [D.expect_snapshot_eq hρ]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

private def fin3ProdEquiv (ι : Type*) : (Fin 3 → ι) ≃ ι × ι × ι where
  toFun f := (f 0, f 1, f 2)
  invFun p r := match r with | ⟨0, _⟩ => p.fst | ⟨1, _⟩ => p.snd.fst | ⟨2, _⟩ => p.snd.snd
  left_inv f := by ext r; fin_cases r <;> rfl
  right_inv _ := rfl

private theorem sum_permOperator_contract_three (A B C : Matrix ι ι ℂ) :
    (∑ π : Equiv.Perm (Fin 3), ∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
      permOperator (ι := ι) 3 π i j * (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2))) =
    A.trace * B.trace * C.trace + (A * B).trace * C.trace +
      (A * C).trace * B.trace + A.trace * (B * C).trace +
      (A * B * C).trace + (A * C * B).trace := by
  have hperm_eval (π : Equiv.Perm (Fin 3)) :
      (∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
        permOperator (ι := ι) 3 π i j * (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2))) =
        ∑ j : Fin 3 → ι, A (j 0) (j (π 0)) * B (j 1) (j (π 1)) * C (j 2) (j (π 2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem (fun r => j (π r)) (Finset.mem_univ _) fun i _ hne => by
      simp [permOperator_apply, show ¬ ∀ r : Fin 3, i r = j (π r) from fun h => hne (funext h)]]
    simp [permOperator_apply]
  have htr_id : (∑ j : Fin 3 → ι, A (j 0) (j 0) * B (j 1) (j 1) * C (j 2) (j 2)) =
      A.trace * B.trace * C.trace := by
    refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
      A q.fst q.fst * B q.snd.fst q.snd.fst * C q.snd.snd q.snd.snd) fun _ => rfl).trans ?_
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply]
  have htr_01 : (∑ j : Fin 3 → ι, A (j 0) (j 1) * B (j 1) (j 0) * C (j 2) (j 2)) =
      (A * B).trace * C.trace := by
    refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
      A q.fst q.snd.fst * B q.snd.fst q.fst * C q.snd.snd q.snd.snd) fun _ => rfl).trans ?_
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr_02 : (∑ j : Fin 3 → ι, A (j 0) (j 2) * B (j 1) (j 1) * C (j 2) (j 0)) =
      (A * C).trace * B.trace := by
    refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
      A q.fst q.snd.snd * C q.snd.snd q.fst * B q.snd.fst q.snd.fst)
      fun _ => by dsimp only [fin3ProdEquiv, Equiv.coe_fn_mk]; ring).trans ?_
    simp only [Fintype.sum_prod_type]
    conv_lhs => arg 2; ext j0; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr_12 : (∑ j : Fin 3 → ι, A (j 0) (j 0) * B (j 1) (j 2) * C (j 2) (j 1)) =
      A.trace * (B * C).trace := by
    refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
      A q.fst q.fst * (B q.snd.fst q.snd.snd * C q.snd.snd q.snd.fst))
      fun _ => by dsimp only [fin3ProdEquiv, Equiv.coe_fn_mk]; ring).trans ?_
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr_012 : (∑ j : Fin 3 → ι, A (j 0) (j 1) * B (j 1) (j 2) * C (j 2) (j 0)) =
      (A * B * C).trace := by
    refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
      A q.fst q.snd.fst * B q.snd.fst q.snd.snd * C q.snd.snd q.fst) fun _ => rfl).trans ?_
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have htr_021 : (∑ j : Fin 3 → ι, A (j 0) (j 2) * B (j 1) (j 0) * C (j 2) (j 1)) =
      (A * C * B).trace := by
    refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
      A q.fst q.snd.snd * B q.snd.fst q.fst * C q.snd.snd q.snd.fst) fun _ => rfl).trans ?_
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hperm_eval]
  rw [sum_perm_fin3]
  simp only [Equiv.Perm.coe_one, id_eq, perm3_01, perm3_02, perm3_12, perm3_012, perm3_021,
    Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
    htr_id, htr_01, htr_02, htr_12, htr_012, htr_021]

/-- Six-term trace contraction identity for any projective 3-design and arbitrary matrices
`A, B, C : Matrix ι ι ℂ`. -/
private theorem sum_weight_mul_trace_three (D : Projective3Design ι α) (A B C : Matrix ι ι ℂ) :
    (∑ x, (D.weight x : ℂ) * (pureState (D.state x) * A).trace *
        (pureState (D.state x) * B).trace * (pureState (D.state x) * C).trace) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ *
        (A.trace * B.trace * C.trace + (A * B).trace * C.trace +
          (A * C).trace * B.trace + A.trace * (B * C).trace +
          (A * B * C).trace + (A * C * B).trace) := by
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3 → ι))) rfl fun i _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3 → ι))) rfl fun j _ =>
      congrArg (· * (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2)))
        (congrFun (congrFun D.thirdMoment i) j)
  have hlhs :
      (∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
        (∑ x, (D.weight x : ℂ) • matrixTensorPow 3 (pureState (D.state x))) i j *
          (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2))) =
        ∑ x, (D.weight x : ℂ) * (pureState (D.state x) * A).trace *
          (pureState (D.state x) * B).trace * (pureState (D.state x) * C).trace := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul,
      Fin.prod_univ_three, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    set P := pureState (D.state x)
    have hfactor (i j : Fin 3 → ι) :
        (D.weight x : ℂ) * (P (i 0) (j 0) * P (i 1) (j 1) * P (i 2) (j 2)) *
          (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2)) =
        (D.weight x : ℂ) * ((P (i 0) (j 0) * A (j 0) (i 0)) *
          (P (i 1) (j 1) * B (j 1) (i 1)) * (P (i 2) (j 2) * C (j 2) (i 2))) := by ring
    simp_rw [hfactor, ← Finset.mul_sum]
    have h1 (i : Fin 3 → ι) :
        (∑ j : Fin 3 → ι,
          (P (i 0) (j 0) * A (j 0) (i 0)) * (P (i 1) (j 1) * B (j 1) (i 1)) *
            (P (i 2) (j 2) * C (j 2) (i 2))) =
        (P * A) (i 0) (i 0) * (P * B) (i 1) (i 1) * (P * C) (i 2) (i 2) := by
      refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun q =>
        (P (i 0) q.fst * A q.fst (i 0)) * (P (i 1) q.snd.fst * B q.snd.fst (i 1)) *
          (P (i 2) q.snd.snd * C q.snd.snd (i 2))) fun _ => rfl).trans ?_
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [Matrix.mul_apply]
    simp_rw [h1]
    have hprod :
        (∑ i : Fin 3 → ι, (P * A) (i 0) (i 0) * (P * B) (i 1) (i 1) * (P * C) (i 2) (i 2)) =
        (P * A).trace * (P * B).trace * (P * C).trace := by
      refine (Fintype.sum_equiv (fin3ProdEquiv ι) _ (fun p =>
        (P * A) p.fst p.fst * (P * B) p.snd.fst p.snd.fst *
          (P * C) p.snd.snd p.snd.snd) fun _ => rfl).trans ?_
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [Matrix.trace, Matrix.diag_apply]
    rw [hprod]
    ring
  rw [← hlhs, hsum]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simpa only [mul_assoc] using sum_permOperator_contract_three A B C

/-- Exact second moment of the traceless shadow estimator `tr(O₀ ρ̂_x)` for any projective
3-design ([Huang, Kueng, and Preskill][HuangKuengPreskill2020]). -/
private theorem secondMoment_traceless_estimator_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((tracelessPart O * D.snapshot x).trace.re) ^ 2) =
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
        ((tracelessPart O * tracelessPart O).trace.re +
          2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re) := by
  let O0 := tracelessPart O
  have hO0 : O0.IsHermitian := isHermitian_tracelessPart hO
  have hO0tr : O0.trace = 0 := trace_tracelessPart O
  have hC :
      (∑ x, (D.toPOVM.densityProb ρ x : ℂ) * ((O0 * D.snapshot x).trace) ^ 2) =
        (((Fintype.card ι : ℂ) + 1) / ((Fintype.card ι : ℂ) + 2)) *
          ((O0 * O0).trace + 2 * (ρ * (O0 * O0)).trace) := by
    have hterm : ∀ x,
        (D.toPOVM.densityProb ρ x : ℂ) * ((O0 * D.snapshot x).trace) ^ 2 =
          (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) ^ 2 *
            ((D.weight x : ℂ) * (pureState (D.state x) * ρ).trace *
              (pureState (D.state x) * O0).trace * (pureState (D.state x) * O0).trace) := by
      intro x
      rw [D.densityProb_toPOVM ρ x]
      have hpr := (Complex.conj_eq_iff_re.mp (star_trace_mul_of_isHermitian
        (posSemidef_pureState (D.state x)).isHermitian hρ.posSemidef.isHermitian)).symm
      have hsnap : (O0 * D.snapshot x).trace =
          ((Fintype.card ι : ℂ) + 1) * (pureState (D.state x) * O0).trace := by
        rw [D.snapshot_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
          Matrix.trace_smul, hO0tr, sub_zero, smul_eq_mul, Matrix.trace_mul_comm]
      push_cast
      rw [← hpr, hsnap]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, D.sum_weight_mul_trace_three ρ O0 O0, hρ.trace_eq_one, hO0tr]
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
    have hd2 : ((Fintype.card ι : ℂ) + 2) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card ι + 1)
    rw [ascFactorial_three, Matrix.mul_assoc]
    push_cast
    field_simp [hd, hd1, hd2]
    ring
  have hre := congrArg Complex.re hC
  have hlhs_re :
      (∑ x, (D.toPOVM.densityProb ρ x : ℂ) * ((O0 * D.snapshot x).trace) ^ 2).re =
        ∑ x, D.toPOVM.densityProb ρ x * ((O0 * D.snapshot x).trace.re) ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have htr := (Complex.conj_eq_iff_re.mp
      (star_trace_mul_of_isHermitian hO0 (D.snapshot_isHermitian x))).symm
    rw [htr]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs_re :
      ((((Fintype.card ι : ℂ) + 1) / ((Fintype.card ι : ℂ) + 2)) *
          ((O0 * O0).trace + 2 * (ρ * (O0 * O0)).trace)).re =
        ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
          ((O0 * O0).trace.re + 2 * (ρ * (O0 * O0)).trace.re) := by
    have hO0sq : (O0 * O0).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hO0.eq]
    have h1 := (Complex.conj_eq_iff_re.mp (star_trace_mul_of_isHermitian hO0 hO0)).symm
    have h2 := (Complex.conj_eq_iff_re.mp
      (star_trace_mul_of_isHermitian hρ.posSemidef.isHermitian hO0sq)).symm
    have hc : (((Fintype.card ι : ℂ) + 1) / ((Fintype.card ι : ℂ) + 2)) =
        ((((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h1, h2, hc]
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2c, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    simp only [Complex.ofReal_re]
  rw [hlhs_re, hrhs_re] at hre
  exact hre

private theorem variance_estimator_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((O * D.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) =
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
        ((tracelessPart O * tracelessPart O).trace.re +
          2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re) -
        ((tracelessPart O * ρ).trace.re) ^ 2 := by
  let O0 := tracelessPart O
  have hO0 : O0.IsHermitian := isHermitian_tracelessPart hO
  have hshift : ∀ x,
      (O * D.snapshot x).trace.re - (O * ρ).trace.re =
        (O0 * D.snapshot x).trace.re - (O0 * ρ).trace.re := by
    intro x
    have h1 : (O * D.snapshot x).trace - (O * ρ).trace =
        (O0 * D.snapshot x).trace - (O0 * ρ).trace := by
      rw [show O0 = O - ((Fintype.card ι : ℂ)⁻¹ * O.trace) • 1 from rfl,
        Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, D.trace_snapshot x, hρ.trace_eq_one]
      ring
    simpa [Complex.sub_re] using congrArg Complex.re h1
  simp_rw [hshift]
  have hexpand :
      (∑ x, D.toPOVM.densityProb ρ x *
          ((O0 * D.snapshot x).trace.re - (O0 * ρ).trace.re) ^ 2) =
        (∑ x, D.toPOVM.densityProb ρ x * ((O0 * D.snapshot x).trace.re) ^ 2) -
          2 * (O0 * ρ).trace.re *
            (∑ x, D.toPOVM.densityProb ρ x * (O0 * D.snapshot x).trace.re) +
          ((O0 * ρ).trace.re) ^ 2 * (∑ x, D.toPOVM.densityProb ρ x) := by
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    · refine Finset.sum_congr rfl fun x _ => by ring
  have hsumP : ∑ x, D.toPOVM.densityProb ρ x = 1 := by
    rw [POVM.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
  rw [hexpand, D.secondMoment_traceless_estimator_eq hρ hO, D.expect_estimator_eq hρ, hsumP]
  ring

/-- For any density matrix `ρ`, `I - ρ` is positive semidefinite. -/
private theorem posSemidef_one_sub_of_isDensityMatrix {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ((1 : Matrix ι ι ℂ) - ρ).PosSemidef := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i =>
    (hH.posSemidef_iff_eigenvalues_nonneg.mp hρ.posSemidef) i
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    rw [Complex.one_re, Complex.re_sum] at hre
    simpa [RCLike.ofReal_re] using hre.symm
  have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hdiag :
      (Matrix.diagonal (fun i : ι => ((1 - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hle1 i), rfl⟩
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * U.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hspec : ρ = U * Matrix.diagonal (fun i : ι => ((hH.eigenvalues i : ℝ) : ℂ)) *
      U.conjTranspose := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have heq : (1 : Matrix ι ι ℂ) - ρ =
      U.conjTranspose.conjTranspose *
        Matrix.diagonal (fun i : ι => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * U.conjTranspose := by
    have hdiag_sub :
        Matrix.diagonal (fun i : ι => ((1 - hH.eigenvalues i : ℝ) : ℂ)) =
          (1 : Matrix ι ι ℂ) -
            Matrix.diagonal (fun i : ι => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [Matrix.conjTranspose_conjTranspose, hdiag_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hU_mul, ← hspec]
  rw [heq]
  exact hdiag.conjTranspose_mul_mul_same U.conjTranspose

omit [DecidableEq ι] in
/-- For any density matrix `ρ` and Hermitian `H`, `tr(ρ H²).re ≤ tr(H²).re`. -/
private theorem trace_mul_sq_re_le_of_isDensityMatrix {ρ H : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hH : H.IsHermitian) :
    (ρ * (H * H)).trace.re ≤ (H * H).trace.re := by
  classical
  have hHsq_psd : (H * H).PosSemidef := by
    simpa [hH.eq] using Matrix.posSemidef_conjTranspose_mul_self H
  have hdiff_psd : ((1 : Matrix ι ι ℂ) - ρ).PosSemidef :=
    posSemidef_one_sub_of_isDensityMatrix hρ
  have htr_nn : 0 ≤ (((1 : Matrix ι ι ℂ) - ρ) * (H * H)).trace :=
    hdiff_psd.trace_mul_nonneg hHsq_psd
  have hre_nn : 0 ≤ (((1 : Matrix ι ι ℂ) - ρ) * (H * H)).trace.re :=
    (Complex.nonneg_iff.mp htr_nn).left
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hre_nn
  linarith

private theorem variance_estimator_le_dim [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((O * D.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) ≤
      3 * ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
        (tracelessPart O * tracelessPart O).trace.re := by
  rw [D.variance_estimator_eq hρ hO]
  have hO0 : (tracelessPart O).IsHermitian := isHermitian_tracelessPart hO
  have htr_le := trace_mul_sq_re_le_of_isDensityMatrix hρ hO0
  have hcoef_nn : 0 ≤ ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) := by
    positivity
  have hsq_nn : 0 ≤ ((tracelessPart O * ρ).trace.re) ^ 2 := sq_nonneg _
  have hstep :
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
          ((tracelessPart O * tracelessPart O).trace.re +
            2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re) ≤
        3 * ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
          (tracelessPart O * tracelessPart O).trace.re := by
    calc
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
            ((tracelessPart O * tracelessPart O).trace.re +
              2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re)
          ≤ ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
              (3 * (tracelessPart O * tracelessPart O).trace.re) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoef_nn
      _ = 3 * ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
            (tracelessPart O * tracelessPart O).trace.re := by ring
  linarith

/-- Universal projective 3-design shadow variance bound `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)`
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]). -/
theorem variance_estimator_le [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((O * D.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) ≤
      3 * (tracelessPart O * tracelessPart O).trace.re := by
  have hdim := D.variance_estimator_le_dim hρ hO
  have hO0 : (tracelessPart O).IsHermitian := isHermitian_tracelessPart hO
  have htr_nn : 0 ≤ (tracelessPart O * tracelessPart O).trace.re := by
    have hpsd : (tracelessPart O * tracelessPart O).PosSemidef := by
      simpa [hO0.eq] using Matrix.posSemidef_conjTranspose_mul_self (tracelessPart O)
    exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).left
  have hfrac : 3 * ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) ≤ 3 := by
    have hd2 : (0 : ℝ) < (Fintype.card ι : ℝ) + 2 := by positivity
    rw [div_le_iff₀ hd2]
    linarith
  exact hdim.trans (mul_le_mul_of_nonneg_right hfrac htr_nn)

end Projective3Design

/-! ### Section 4: Concrete `8 × 8` six-state projective 3-design on `(ℂ^2)^{⊗ 3}` -/

/-- Exact two-copy Pauli sum identity `X ⊗ X + Y ⊗ Y + Z ⊗ Z = 2 SWAP - I ⊗ I` entrywise. -/
private theorem sum_pauliBasisMatrix_mul_apply (u v u' v' : Bool) :
    (∑ b : PauliBasis, pauliBasisMatrix b u v * pauliBasisMatrix b u' v') =
      2 * (if u = v' ∧ u' = v then (1 : ℂ) else 0) -
        (if u = v ∧ u' = v' then (1 : ℂ) else 0) := by
  rw [sum_pauliBasis]
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    simp [pauliBasisMatrix] <;> ring

/-- Vanishing of the `3 × 3` antisymmetrizer on the 2-element type `Bool`: the sum over even
permutations equals the sum over odd permutations. -/
private theorem bool_three_antisym_eq (u v : Fin 3 → Bool) :
    (if u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 then (1 : ℂ) else 0) +
      (if u 0 = v 1 ∧ u 1 = v 2 ∧ u 2 = v 0 then (1 : ℂ) else 0) +
      (if u 0 = v 2 ∧ u 1 = v 0 ∧ u 2 = v 1 then (1 : ℂ) else 0) =
    (if u 0 = v 1 ∧ u 1 = v 0 ∧ u 2 = v 2 then (1 : ℂ) else 0) +
      (if u 0 = v 2 ∧ u 1 = v 1 ∧ u 2 = v 0 then (1 : ℂ) else 0) +
      (if u 0 = v 0 ∧ u 1 = v 2 ∧ u 2 = v 1 then (1 : ℂ) else 0) := by
  have hnat : ∀ a b c x y z : Bool,
      ((if a = x ∧ b = y ∧ c = z then 1 else 0) +
        (if a = y ∧ b = z ∧ c = x then 1 else 0) +
        (if a = z ∧ b = x ∧ c = y then 1 else 0) : ℕ) =
      (if a = y ∧ b = x ∧ c = z then 1 else 0) +
        (if a = z ∧ b = y ∧ c = x then 1 else 0) +
        (if a = x ∧ b = z ∧ c = y then 1 else 0) := by decide
  have h := congrArg (Nat.cast (R := ℂ)) (hnat (u 0) (u 1) (u 2) (v 0) (v 1) (v 2))
  simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using h

private theorem pauliSixState_thirdMoment :
    (∑ x : PauliBasis × Bool,
      (6 : ℂ)⁻¹ • matrixTensorPow 3 (pureState (pauliEigenvec x.fst x.snd))) =
      (((Nat.ascFactorial (Fintype.card Bool) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := Bool) 3 π := by
  ext u v
  let d00 : ℂ := if u 0 = v 0 then 1 else 0
  let d11 : ℂ := if u 1 = v 1 then 1 else 0
  let d22 : ℂ := if u 2 = v 2 then 1 else 0
  have hbool_sum : ∀ b : PauliBasis,
      (∑ s : Bool,
        ∏ r : Fin 3, pureState (pauliEigenvec b s) (u r) (v r)) =
      (4 : ℂ)⁻¹ * (d00 * d11 * d22 +
        d00 * (pauliBasisMatrix b (u 1) (v 1) * pauliBasisMatrix b (u 2) (v 2)) +
        d11 * (pauliBasisMatrix b (u 0) (v 0) * pauliBasisMatrix b (u 2) (v 2)) +
        d22 * (pauliBasisMatrix b (u 0) (v 0) * pauliBasisMatrix b (u 1) (v 1))) := by
    intro b
    rw [Fintype.sum_bool]
    simp only [Fin.prod_univ_three, pureState_pauliEigenvec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, d00, d11, d22]
    ring
  have hlhs :
      (∑ x : PauliBasis × Bool,
        (6 : ℂ)⁻¹ • matrixTensorPow 3 (pureState (pauliEigenvec x.fst x.snd))) u v =
      (24 : ℂ)⁻¹ * (2 * (d00 * (if u 1 = v 2 ∧ u 2 = v 1 then 1 else 0) +
        d11 * (if u 0 = v 2 ∧ u 2 = v 0 then 1 else 0) +
        d22 * (if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0))) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hbool_sum]
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_pauliBasis,
      nsmul_eq_mul, ← Finset.mul_sum, sum_pauliBasisMatrix_mul_apply]
    have h12_eq : d00 * (if u 1 = v 1 ∧ u 2 = v 2 then (1 : ℂ) else 0) = d00 * d11 * d22 := by
      simp only [d00, d11, d22]
      by_cases h0 : u 0 = v 0 <;> by_cases h1 : u 1 = v 1 <;> by_cases h2 : u 2 = v 2 <;>
        simp [h0, h1, h2]
    have h02_eq : d11 * (if u 0 = v 0 ∧ u 2 = v 2 then (1 : ℂ) else 0) = d00 * d11 * d22 := by
      simp only [d00, d11, d22]
      by_cases h0 : u 0 = v 0 <;> by_cases h1 : u 1 = v 1 <;> by_cases h2 : u 2 = v 2 <;>
        simp [h0, h1, h2]
    have h01_eq : d22 * (if u 0 = v 0 ∧ u 1 = v 1 then (1 : ℂ) else 0) = d00 * d11 * d22 := by
      simp only [d00, d11, d22]
      by_cases h0 : u 0 = v 0 <;> by_cases h1 : u 1 = v 1 <;> by_cases h2 : u 2 = v 2 <;>
        simp [h0, h1, h2]
    rw [mul_sub, mul_sub, mul_sub, h12_eq, h02_eq, h01_eq]
    push_cast
    ring
  have hrhs :
      ((((Nat.ascFactorial (Fintype.card Bool) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := Bool) 3 π) u v =
      (24 : ℂ)⁻¹ * (2 * (d00 * (if u 1 = v 2 ∧ u 2 = v 1 then 1 else 0) +
        d11 * (if u 0 = v 2 ∧ u 2 = v 0 then 1 else 0) +
        d22 * (if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0))) := by
    rw [Matrix.smul_apply, Matrix.sum_apply, sum_perm_fin3]
    simp only [smul_eq_mul, permOperator_apply, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, Equiv.Perm.coe_one, id_eq,
      perm3_01, perm3_02, perm3_12, perm3_012, perm3_021, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    have hasc : (((Nat.ascFactorial (Fintype.card Bool) 3 : ℕ) : ℂ)) = 24 := by
      rw [Fintype.card_bool, ascFactorial_three]
      norm_num
    rw [hasc]
    have hanti := bool_three_antisym_eq u v
    have hmul_ite (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
      split_ifs <;> simp_all
    have hc1 : d00 * (if u 1 = v 2 ∧ u 2 = v 1 then (1 : ℂ) else 0) =
        if u 0 = v 0 ∧ u 1 = v 2 ∧ u 2 = v 1 then 1 else 0 := hmul_ite _ _
    have hc2 : d11 * (if u 0 = v 2 ∧ u 2 = v 0 then (1 : ℂ) else 0) =
        if u 0 = v 2 ∧ u 1 = v 1 ∧ u 2 = v 0 then 1 else 0 := by
      simp only [d11, hmul_ite, and_left_comm]
    have hc3 : d22 * (if u 0 = v 1 ∧ u 1 = v 0 then (1 : ℂ) else 0) =
        if u 0 = v 1 ∧ u 1 = v 0 ∧ u 2 = v 2 then 1 else 0 := by
      simp only [d22, hmul_ite, and_comm, and_assoc]
    rw [hc1, hc2, hc3]
    linear_combination (24 : ℂ)⁻¹ * hanti
  rw [hlhs, hrhs]

/-- Unconditional `d = 2` `Projective3Design` formed by the six single-qubit Pauli stabilizer
eigenstates with uniform weights `1 / 6`. -/
noncomputable def pauliSixStateDesign : Projective3Design Bool (PauliBasis × Bool) where
  weight _ := (6 : ℝ)⁻¹
  state x := pauliEigenvec x.fst x.snd
  weight_nonneg _ := by norm_num
  sum_weight := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_pauliBasis, Fintype.card_bool]
    norm_num
  norm_state x := norm_pauliEigenvec x.fst x.snd
  thirdMoment := by
    simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using pauliSixState_thirdMoment

/-- Weight specification for `pauliSixStateDesign`. -/
@[simp]
theorem pauliSixStateDesign_weight (x : PauliBasis × Bool) :
    pauliSixStateDesign.weight x = (6 : ℝ)⁻¹ := by rfl

/-- State specification for `pauliSixStateDesign`. -/
@[simp]
theorem pauliSixStateDesign_state (x : PauliBasis × Bool) :
    pauliSixStateDesign.state x = pauliEigenvec x.fst x.snd := by rfl

/-- The snapshot of `pauliSixStateDesign` agrees with `singleQubitSnapshot`. -/
theorem pauliSixStateDesign_snapshot_eq (b : PauliBasis) (s : Bool) :
    pauliSixStateDesign.snapshot (b, s) = singleQubitSnapshot b s := by
  rw [Projective3Design.snapshot_eq, singleQubitSnapshot_eq, Fintype.card_bool]
  norm_num

private theorem pauliSixState_variance_eq {ρ O : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x : PauliBasis × Bool,
      pauliSixStateDesign.toPOVM.densityProb ρ x *
        ((O * pauliSixStateDesign.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) =
      (3 / 4 : ℝ) *
        ((tracelessPart O * tracelessPart O).trace.re +
          2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re) -
        ((tracelessPart O * ρ).trace.re) ^ 2 := by
  have h := pauliSixStateDesign.variance_estimator_eq hρ hO
  rw [Fintype.card_bool] at h
  have hcoef : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = (3 / 4 : ℝ) := by norm_num
  rwa [hcoef] at h

/-- Universal shadow variance bound `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)` instantiated unconditionally
at `d = 2` on the six Pauli stabilizer states ([HuangKuengPreskill2020]). -/
theorem pauliSixState_variance_le {ρ O : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x : PauliBasis × Bool,
      pauliSixStateDesign.toPOVM.densityProb ρ x *
        ((O * pauliSixStateDesign.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) ≤
      3 * (tracelessPart O * tracelessPart O).trace.re :=
  pauliSixStateDesign.variance_estimator_le hρ hO

/-- Exact single-qubit Pauli observable shadow variance: `Var(tr(P_b ρ̂)) = 3 - tr(P_b ρ)²`. -/
theorem pauliSixState_pauli_variance_eq {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (b : PauliBasis) :
    (∑ x : PauliBasis × Bool,
      pauliSixStateDesign.toPOVM.densityProb ρ x *
        ((pauliBasisMatrix b * pauliSixStateDesign.snapshot x).trace.re -
          (pauliBasisMatrix b * ρ).trace.re) ^ 2) =
      3 - ((pauliBasisMatrix b * ρ).trace.re) ^ 2 := by
  have h := pauliSixState_variance_eq hρ (pauliBasisMatrix_isHermitian b)
  have htraceless : tracelessPart (pauliBasisMatrix b) = pauliBasisMatrix b :=
    tracelessPart_of_trace_eq_zero (trace_pauliBasisMatrix b)
  rw [htraceless, pauliBasisMatrix_mul_self, Matrix.mul_one, Matrix.trace_one, Fintype.card_bool,
    hρ.trace_eq_one] at h
  simp only [Complex.natCast_re, Complex.one_re] at h
  linarith

/-! ### Shared PMF Expectation and Variance Definitions -/

section SharedDefs

/-- Expectation of a real-valued observable `f` under a finite probability mass function `p`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * f x

/-- Definitional unfolding lemma for `pmfExpect`. -/
@[simp]
theorem pmfExpect_eq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ x, (p x).toReal * f x := by
  rfl

/-- Variance of a real-valued observable `f` under a finite probability mass function `p`. -/
noncomputable def pmfVar {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (p x).toReal * (f x - pmfExpect p f) ^ 2

/-- Definitional unfolding lemma for `pmfVar`. -/
@[simp]
theorem pmfVar_eq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f = ∑ x, (p x).toReal * (f x - pmfExpect p f) ^ 2 := by
  rfl

end SharedDefs

/-! ### Basic Weighted-PMF Moment Properties -/

private theorem pmfExpect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    pmfExpect p (fun _ => c) = c := by
  rw [pmfExpect_eq, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

private theorem pmfExpect_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun x => f x - g x) = pmfExpect p f - pmfExpect p g := by
  simp only [pmfExpect_eq, mul_sub, Finset.sum_sub_distrib]

private theorem pmfExpect_mul_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun x => c * f x) = c * pmfExpect p f := by
  simp only [pmfExpect_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem pmfExpect_sub_expect_eq_zero {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p (fun x => f x - pmfExpect p f) = 0 := by
  rw [pmfExpect_sub, pmfExpect_const, sub_self]

/-- Second-moment expansion `pmfVar p f = E[f^2] - (E[f])^2`. -/
theorem pmfVar_eq_expect_sq_sub_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f = pmfExpect p (fun x => (f x) ^ 2) - (pmfExpect p f) ^ 2 := by
  rw [pmfVar_eq]
  set μ := pmfExpect p f
  have h1 : ∀ x : α, (p x).toReal * (f x - μ) ^ 2 =
      (p x).toReal * (f x) ^ 2 - 2 * μ * ((p x).toReal * f x) + (p x).toReal * μ ^ 2 := by
    intro x
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul, ← pmfExpect_eq, ← pmfExpect_eq]
  ring

private theorem sum_pureState_mul_singleQubitSnapshot_entry (u v x y : Bool) :
    (3 : ℂ)⁻¹ *
      ∑ b : PauliBasis, ∑ s : Bool,
        pureState (pauliEigenvec b s) u v * singleQubitSnapshot b s x y =
      if v = x ∧ u = y then 1 else 0 := by
  rw [sum_pauliBasis]
  simp only [Fintype.sum_bool, pureState_pauliEigenvec, singleQubitSnapshot_pauli]
  cases u <;> cases v <;> cases x <;> cases y <;>
    simp only [pauliBasisMatrix_X, pauliBasisMatrix_Y, pauliBasisMatrix_Z,
      pauliX_apply, pauliY_apply, pauliZ_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true, and_self, and_false, false_and] <;>
    first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring)

/-! ### Section 2: Multi-Qubit Tensor Products (`qubitTensor`) -/

section QubitTensor

variable {ι : Type*} [Fintype ι]

/-- Tensor product of a family `A : ι → Matrix Bool Bool ℂ` of single-qubit operators acting on
the `|ι|`-qubit computational basis `ι → Bool`. -/
def qubitTensor (A : ι → Matrix Bool Bool ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

/-- Entrywise specification of `qubitTensor`. -/
@[simp]
theorem qubitTensor_apply (A : ι → Matrix Bool Bool ℂ) (x y : ι → Bool) :
    qubitTensor A x y = ∏ i, A i (x i) (y i) := by rfl

/-- Tensor product of identity matrices is the identity matrix. -/
@[simp]
theorem qubitTensor_one :
    qubitTensor (fun _ : ι => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [qubitTensor_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem qubitTensor_smul (c : ι → ℂ) (A : ι → Matrix Bool Bool ℂ) :
    qubitTensor (fun i => c i • A i) = (∏ i, c i) • qubitTensor A := by
  ext x y
  simp only [qubitTensor_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Multiplication of tensor-product operators is componentwise multiplication. -/
theorem qubitTensor_mul [DecidableEq ι] (A B : ι → Matrix Bool Bool ℂ) :
    qubitTensor A * qubitTensor B = qubitTensor (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, qubitTensor_apply]
  trans ∑ y : ι → Bool, ∏ i, A i (x i) (y i) * B i (y i) (z i)
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum fun i b => A i (x i) b * B i b (z i)).symm

/-- Conjugate transpose commutes with `qubitTensor`. -/
private theorem conjTranspose_qubitTensor (A : ι → Matrix Bool Bool ℂ) :
    (qubitTensor A).conjTranspose = qubitTensor (fun i => (A i).conjTranspose) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, qubitTensor_apply, star_prod]

private theorem isHermitian_qubitTensor {A : ι → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (qubitTensor A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_qubitTensor]
  congr 1
  ext i x y
  exact congr_fun (congr_fun (hA i).eq x) y

/-- Trace of a tensor product equals the product of the single-qubit traces. -/
theorem trace_qubitTensor [DecidableEq ι] (A : ι → Matrix Bool Bool ℂ) :
    (qubitTensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, qubitTensor_apply]
  exact (Fintype.prod_sum fun i b => A i b b).symm

/-- Trace of a product of two tensor products factors across qubits. -/
private theorem trace_qubitTensor_mul [DecidableEq ι] (A B : ι → Matrix Bool Bool ℂ) :
    (qubitTensor A * qubitTensor B).trace = ∏ i, (A i * B i).trace := by
  rw [qubitTensor_mul, trace_qubitTensor]

/-- Product state vector `⨂_i ψ_i` in `EuclideanSpace ℂ (ι → Bool)`. -/
private noncomputable def qubitProdState (ψ : ι → EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ (ι → Bool) :=
  WithLp.toLp 2 fun x => ∏ i, (ψ i).ofLp (x i)

/-- Entrywise evaluation of `qubitProdState`. -/
@[simp]
private theorem qubitProdState_apply (ψ : ι → EuclideanSpace ℂ Bool) (x : ι → Bool) :
    (qubitProdState ψ).ofLp x = ∏ i, (ψ i).ofLp (x i) := by rfl

/-- Tensor product of single-qubit pure states equals the pure state of `qubitProdState`. -/
private theorem qubitTensor_pureState (ψ : ι → EuclideanSpace ℂ Bool) :
    qubitTensor (fun i => pureState (ψ i)) = pureState (qubitProdState ψ) := by
  ext x y
  simp only [qubitTensor_apply, pureState_apply, qubitProdState_apply, Finset.prod_mul_distrib,
    star_prod]

/-- Tensor product of single-qubit pure states is positive semidefinite. -/
private theorem posSemidef_qubitTensor_pureState (ψ : ι → EuclideanSpace ℂ Bool) :
    (qubitTensor (fun i => pureState (ψ i))).PosSemidef := by
  rw [qubitTensor_pureState]
  exact posSemidef_pureState (qubitProdState ψ)

/-- Multilinearity of `qubitTensor` with respect to finite sums over dependent families. -/
private theorem sum_qubitTensor_eq_qubitTensor_sum [DecidableEq ι] {κ : ι → Type*} [∀ i,
    Fintype (κ i)]
    (A : (i : ι) → κ i → Matrix Bool Bool ℂ) :
    ∑ f : (i : ι) → κ i, qubitTensor (fun i => A i (f i)) =
      qubitTensor (fun i => ∑ k : κ i, A i k) := by
  ext x y
  simp only [Matrix.sum_apply, qubitTensor_apply]
  symm
  exact Fintype.prod_sum fun i k => A i k (x i) (y i)

end QubitTensor

/-! ### Section 3: `n`-Qubit Randomized Pauli Shadows and Exact Unbiasedness -/

section ClassicalShadow

/-- Classical outcome of a single randomized Pauli shadow round on `ι` qubits: a choice of
single-qubit Pauli measurement basis per qubit together with the observed binary outcomes. -/
@[ext]
structure ShadowOutcome (ι : Type*) where
  /-- Single-qubit Pauli measurement basis chosen on each qubit. -/
  basis : ι → PauliBasis
  /-- Binary measurement outcome (`false` for `+1`, `true` for `-1`) on each qubit. -/
  bits : ι → Bool

/-- Equivalence between `ShadowOutcome ι` and pairs of basis and bit-string assignments. -/
def ShadowOutcome.equivProd (ι : Type*) : ShadowOutcome ι ≃ (ι → PauliBasis) × (ι → Bool) where
  toFun o := (o.basis, o.bits)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `ShadowOutcome.equivProd`. -/
@[simp]
theorem ShadowOutcome.equivProd_apply {ι : Type*} (o : ShadowOutcome ι) :
    ShadowOutcome.equivProd ι o = (o.basis, o.bits) := by rfl

/-- Evaluation of `(ShadowOutcome.equivProd ι).symm`. -/
@[simp]
theorem ShadowOutcome.equivProd_symm_apply {ι : Type*} (p : (ι → PauliBasis) × (ι → Bool)) :
    (ShadowOutcome.equivProd ι).symm p = ⟨p.1, p.2⟩ := by rfl

instance (ι : Type*) [Fintype ι] : DecidableEq (ShadowOutcome ι) :=
  (ShadowOutcome.equivProd ι).decidableEq

instance (ι : Type*) [Fintype ι] [DecidableEq ι] : Fintype (ShadowOutcome ι) :=
  Fintype.ofEquiv _ (ShadowOutcome.equivProd ι).symm

variable {ι : Type*} [Fintype ι]

/-- Multi-qubit stabilizer state projector `⨂_i |s_i, b_i⟩⟨s_i, b_i|`. -/
private noncomputable def pauliShadowProj (b : ι → PauliBasis) (s : ι → Bool) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  qubitTensor fun i => pureState (pauliEigenvec (b i) (s i))

/-- Specification equation for `pauliShadowProj`. -/
private theorem pauliShadowProj_def (b : ι → PauliBasis) (s : ι → Bool) :
    pauliShadowProj b s =
      qubitTensor fun i => pureState (pauliEigenvec (b i) (s i)) := by rfl

/-- Every multi-qubit Pauli stabilizer projector is positive semidefinite. -/
private theorem posSemidef_pauliShadowProj (b : ι → PauliBasis) (s : ι → Bool) :
    (pauliShadowProj b s).PosSemidef :=
  posSemidef_qubitTensor_pureState fun i => pauliEigenvec (b i) (s i)

/-- Every multi-qubit Pauli stabilizer projector has unit trace. -/
@[simp]
private theorem trace_pauliShadowProj [DecidableEq ι] (b : ι → PauliBasis) (s : ι → Bool) :
    (pauliShadowProj b s).trace = 1 := by
  rw [pauliShadowProj_def, trace_qubitTensor]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [trace_pureState, norm_pauliEigenvec]
  norm_num

/-- For any fixed basis assignment `b`, summing the stabilizer projectors over outcomes is `1`. -/
private theorem sum_pauliShadowProj_outcome [DecidableEq ι] (b : ι → PauliBasis) :
    ∑ s : ι → Bool, pauliShadowProj b s = 1 := by
  simp only [pauliShadowProj_def]
  rw [sum_qubitTensor_eq_qubitTensor_sum (A := fun i s => pureState (pauliEigenvec (b i) s))]
  simp only [sum_pureState_pauliEigenvec, qubitTensor_one]

/-- Summing all stabilizer projectors over both bases and outcomes yields `3^{|ι|} I`. -/
private theorem sum_pauliShadowProj [DecidableEq ι] :
    ∑ o : ShadowOutcome ι, pauliShadowProj o.basis o.bits =
      ((3 : ℂ) ^ Fintype.card ι) • 1 := by
  rw [Fintype.sum_equiv (ShadowOutcome.equivProd ι) (fun o => pauliShadowProj o.basis o.bits)
    (fun p => pauliShadowProj p.1 p.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [sum_pauliShadowProj_outcome, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, card_pauliBasis]
  ext x y
  simp only [Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- The randomized Pauli shadow measurement POVM on `ι` qubits, with effects
`E_{b, s} = 3^{-|ι|} ⨂_i |s_i, b_i⟩⟨s_i, b_i|`. -/
noncomputable def pauliShadowPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    POVM (ShadowOutcome ι) (ι → Bool) where
  effect o := ((3 : ℂ) ^ Fintype.card ι)⁻¹ • pauliShadowProj o.basis o.bits
  posSemidef o := by
    have hnonneg : (0 : ℝ) ≤ ((3 : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
    have hsmul : ((3 : ℂ) ^ Fintype.card ι)⁻¹ • pauliShadowProj o.basis o.bits =
        (((3 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • pauliShadowProj o.basis o.bits := by
      ext x y
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat, smul_eq_mul]
    rw [hsmul]
    exact (posSemidef_pauliShadowProj o.basis o.bits).smul hnonneg
  sum_effect := by
    rw [← Finset.smul_sum, sum_pauliShadowProj, smul_smul]
    have hne : ((3 : ℂ) ^ Fintype.card ι) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hne, one_smul]

/-- Effect specification of `pauliShadowPOVM`. -/
@[simp]
theorem pauliShadowPOVM_effect [DecidableEq ι] (o : ShadowOutcome ι) :
    (pauliShadowPOVM ι).effect o =
      ((3 : ℂ) ^ Fintype.card ι)⁻¹ •
        qubitTensor (fun i => pureState (pauliEigenvec (o.basis i) (o.bits i))) := by rfl

/-- The Born-rule probability distribution over randomized Pauli shadow outcomes for a density
matrix `ρ`, defined via `Cslib.Quantum.POVM.measureDensity`. -/
noncomputable def shadowPMF [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) : PMF (ShadowOutcome ι) :=
  (pauliShadowPOVM ι).measureDensity ρ hρ

/-- `ENNReal` probability of outcome `o` under `shadowPMF`. -/
private theorem shadowPMF_apply [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (o : ShadowOutcome ι) :
    shadowPMF ρ hρ o =
      ENNReal.ofReal
        (((3 : ℝ) ^ Fintype.card ι)⁻¹ * (pauliShadowProj o.basis o.bits * ρ).trace.re) := by
  rw [shadowPMF, POVM.measureDensity_apply, POVM.densityProb, pauliShadowPOVM_effect,
    ← pauliShadowProj_def,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hcast : (((3 : ℂ) ^ Fintype.card ι)⁻¹) = ((((3 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hcast, Complex.re_ofReal_mul]

/-- Real-valued probability of outcome `o` under `shadowPMF`. -/
private theorem shadowPMF_toReal_proj [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (o : ShadowOutcome ι) :
    (shadowPMF ρ hρ o).toReal =
      ((3 : ℝ) ^ Fintype.card ι)⁻¹ * (pauliShadowProj o.basis o.bits * ρ).trace.re := by
  have hnonneg : 0 ≤ (pauliShadowPOVM ι).densityProb ρ o :=
    (pauliShadowPOVM ι).densityProb_nonneg hρ.posSemidef o
  have hprob : (pauliShadowPOVM ι).densityProb ρ o =
      ((3 : ℝ) ^ Fintype.card ι)⁻¹ * (pauliShadowProj o.basis o.bits * ρ).trace.re := by
    rw [POVM.densityProb, pauliShadowPOVM_effect, ← pauliShadowProj_def, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    have hcast : (((3 : ℂ) ^ Fintype.card ι)⁻¹) =
        ((((3 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) := by
      simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hcast, Complex.re_ofReal_mul]
  rw [shadowPMF_apply, ← hprob, ENNReal.toReal_ofReal hnonneg, hprob]

/-- Exact real probability mass of an outcome under `shadowPMF`. -/
theorem shadowPMF_toReal [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (o : ShadowOutcome ι) :
    (shadowPMF ρ hρ o).toReal = ((pauliShadowPOVM ι).effect o * ρ).trace.re := by
  unfold shadowPMF
  rw [POVM.measureDensity_apply,
    ENNReal.toReal_ofReal ((pauliShadowPOVM ι).densityProb_nonneg hρ.posSemidef o)]
  rfl

/-- Complex-cast probability of outcome `o` equals `3^{-|ι|} tr(Π_{b,s} ρ)` exactly. -/
private theorem ofReal_shadowPMF_toReal [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (o : ShadowOutcome ι) :
    ((shadowPMF ρ hρ o).toReal : ℂ) =
      ((3 : ℂ) ^ Fintype.card ι)⁻¹ * (pauliShadowProj o.basis o.bits * ρ).trace := by
  rw [shadowPMF_toReal_proj]
  have hre : ((pauliShadowProj o.basis o.bits * ρ).trace.re : ℂ) =
      (pauliShadowProj o.basis o.bits * ρ).trace :=
    Complex.conj_eq_iff_re.mp (star_trace_mul_of_isHermitian
      (posSemidef_pauliShadowProj o.basis o.bits).isHermitian hρ.posSemidef.isHermitian)
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, hre]

/-- Inverted `ι`-qubit classical shadow snapshot `ρ̂(b, s) = ⨂_i (3 |s_i, b_i⟩⟨s_i, b_i| - I)`. -/
noncomputable def shadowSnapshot (o : ShadowOutcome ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  qubitTensor fun i => singleQubitSnapshot (o.basis i) (o.bits i)

/-- Specification equation for `shadowSnapshot`. -/
theorem shadowSnapshot_def (b : ι → PauliBasis) (s : ι → Bool) :
    shadowSnapshot ⟨b, s⟩ = qubitTensor fun i => singleQubitSnapshot (b i) (s i) := by rfl

@[simp]
private theorem shadowSnapshot_apply (b : ι → PauliBasis) (s x y : ι → Bool) :
    shadowSnapshot ⟨b, s⟩ x y = ∏ i, singleQubitSnapshot (b i) (s i) (x i) (y i) := by rfl

@[simp]
private theorem trace_shadowSnapshot [DecidableEq ι] (o : ShadowOutcome ι) :
    (shadowSnapshot o).trace = 1 := by
  rcases o with ⟨b, s⟩
  rw [shadowSnapshot_def, trace_qubitTensor]
  refine Finset.prod_eq_one fun i _ => trace_singleQubitSnapshot (b i) (s i)

/-- Real linear estimator `tr(O ρ̂).re` for an observable `O` on a classical shadow outcome `o`. -/
noncomputable def shadowEstimator [DecidableEq ι] (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (o : ShadowOutcome ι) : ℝ :=
  (O * shadowSnapshot o).trace.re

/-- Specification equation for `shadowEstimator`. -/
theorem shadowEstimator_def [DecidableEq ι] (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (o : ShadowOutcome ι) :
    shadowEstimator O o = (O * shadowSnapshot o).trace.re := by rfl

private theorem sum_trace_mul_smul_eq_of_kernel {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] (c : ℂ) (B C : κ → Matrix α α ℂ)
    (hker : ∀ u v x y : α, ∑ k : κ, c * B k u v * C k x y = if v = x ∧ u = y then 1 else 0)
    (A : Matrix α α ℂ) :
    ∑ k : κ, (c * (B k * A).trace) • C k = A := by
  ext x y
  rw [Matrix.sum_apply]
  calc ∑ k : κ, ((c * (B k * A).trace) • C k) x y
      = ∑ k : κ, ∑ u : α, ∑ v : α, (c * B k u v * C k x y) * A v u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u : α, ∑ v : α, (∑ k : κ, c * B k u v * C k x y) * A v u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
    _ = ∑ u : α, ∑ v : α, (if v = x ∧ u = y then 1 else 0) * A v u := by
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hker u v x y]
    _ = A x y := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun u _ hu =>
          Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu h.right]
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun v _ hv =>
          ite_eq_right fun h => hv h.left]
        simp

private theorem prod_ite_pair_eq (u v x y : ι → Bool) :
    (∏ i : ι, if v i = x i ∧ u i = y i then (1 : ℂ) else 0) =
      if v = x ∧ u = y then 1 else 0 := by
  by_cases h : v = x ∧ u = y
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left ⟨congr_fun h.left i, congr_fun h.right i⟩
  · rw [ite_eq_right h]
    have hex : ∃ i, ¬ (v i = x i ∧ u i = y i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).left, funext fun i => (hall i).right⟩
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Exact linear channel inversion for arbitrary matrices `A`: averaging
`3^{-|ι|} tr(Π_{b,s} A) ρ̂(b, s)` over all `6^{|ι|}` shadow outcomes recovers `A`. -/
private theorem sum_pauliShadow_snapshot [DecidableEq ι] (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ∑ o : ShadowOutcome ι,
        (((3 : ℂ) ^ Fintype.card ι)⁻¹ * (pauliShadowProj o.basis o.bits * A).trace) •
          shadowSnapshot o = A := by
  refine sum_trace_mul_smul_eq_of_kernel (α := ι → Bool) (κ := ShadowOutcome ι)
    ((3 : ℂ) ^ Fintype.card ι)⁻¹ (fun o => pauliShadowProj o.basis o.bits) shadowSnapshot
    (fun u v x y => ?_) A
  have hprod :
      ∑ o : ShadowOutcome ι,
        ((3 : ℂ) ^ Fintype.card ι)⁻¹ *
          pauliShadowProj o.basis o.bits u v * shadowSnapshot o x y =
      ∏ i : ι,
        (3 : ℂ)⁻¹ *
          ∑ b0 : PauliBasis, ∑ s0 : Bool,
            pureState (pauliEigenvec b0 s0) (u i) (v i) *
              singleQubitSnapshot b0 s0 (x i) (y i) := by
    have hfactor (i : ι) :
        (3 : ℂ)⁻¹ *
          ∑ b0 : PauliBasis, ∑ s0 : Bool,
            pureState (pauliEigenvec b0 s0) (u i) (v i) *
              singleQubitSnapshot b0 s0 (x i) (y i) =
        ∑ p0 : PauliBasis × Bool,
          (3 : ℂ)⁻¹ *
            (pureState (pauliEigenvec p0.fst p0.snd) (u i) (v i) *
              singleQubitSnapshot p0.fst p0.snd (x i) (y i)) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b0 _ => Finset.mul_sum _ _ _
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    let e : (ι → PauliBasis × Bool) ≃ ShadowOutcome ι :=
      { toFun := fun f => ⟨fun i => (f i).fst, fun i => (f i).snd⟩
        invFun := fun o i => (o.basis i, o.bits i)
        left_inv := fun _ => by ext i <;> rfl
        right_inv := fun o => by cases o; rfl }
    symm
    refine Fintype.sum_equiv e _ _ fun f => ?_
    change ∏ i : ι,
        (3 : ℂ)⁻¹ *
          (pureState (pauliEigenvec (f i).fst (f i).snd) (u i) (v i) *
            singleQubitSnapshot (f i).fst (f i).snd (x i) (y i)) =
      ((3 : ℂ) ^ Fintype.card ι)⁻¹ *
        pauliShadowProj (fun i => (f i).fst) (fun i => (f i).snd) u v *
        shadowSnapshot ⟨fun i => (f i).fst, fun i => (f i).snd⟩ x y
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, inv_pow, pauliShadowProj_def, qubitTensor_apply,
      shadowSnapshot_apply, mul_assoc]
  rw [hprod]
  simp_rw [sum_pureState_mul_singleQubitSnapshot_entry]
  exact prod_ite_pair_eq u v x y

/-- **Exact Unbiasedness** ([Huang, Kueng, and Preskill][HuangKuengPreskill2020]): the expectation
of the randomized Pauli classical shadow snapshot `ρ̂` over `shadowPMF ρ hρ` equals `ρ`
identically. -/
theorem expect_shadowSnapshot [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) :
    ∑ o : ShadowOutcome ι, (shadowPMF ρ hρ o).toReal • shadowSnapshot o = ρ := by
  have hcast : ∀ o : ShadowOutcome ι,
      (shadowPMF ρ hρ o).toReal • shadowSnapshot o =
        (((3 : ℂ) ^ Fintype.card ι)⁻¹ * (pauliShadowProj o.basis o.bits * ρ).trace) •
          shadowSnapshot o := by
    intro o
    rw [← ofReal_shadowPMF_toReal ρ hρ o]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  simp_rw [hcast]
  exact sum_pauliShadow_snapshot ρ

/-- Complex expectation of `tr(O ρ̂)` equals `tr(O ρ)` for any matrix `O`. -/
private theorem expect_trace_mul_shadowSnapshot [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ∑ o : ShadowOutcome ι, ((shadowPMF ρ hρ o).toReal : ℂ) * (O * shadowSnapshot o).trace =
      (O * ρ).trace := by
  have hlin :
      ∑ o : ShadowOutcome ι, ((shadowPMF ρ hρ o).toReal : ℂ) * (O * shadowSnapshot o).trace =
        (O * ∑ o : ShadowOutcome ι, (shadowPMF ρ hρ o).toReal • shadowSnapshot o).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  rw [hlin, expect_shadowSnapshot ρ hρ]

/-- Exact unbiasedness of the real linear shadow estimator `shadowEstimator O`. -/
theorem expect_shadowEstimator [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    pmfExpect (shadowPMF ρ hρ) (shadowEstimator O) = (O * ρ).trace.re := by
  rw [pmfExpect_eq]
  have hre := congrArg Complex.re (expect_trace_mul_shadowSnapshot ρ hρ O)
  rw [Complex.re_sum] at hre
  simpa only [Complex.re_ofReal_mul, shadowEstimator_def] using hre

end ClassicalShadow

/-! ### Section 4: `n`-Qubit Hermitian Pauli Strings, `PauliTwirl` Bridge, and Pauli Estimator -/

section PauliWords

/-- Single-qubit Pauli operator indexed by `Option PauliBasis` (`none ↦ I`, `some b ↦ σ_b`). -/
noncomputable def pauliOpMatrix : Option PauliBasis → Matrix Bool Bool ℂ
  | none => 1
  | some b => pauliBasisMatrix b

/-- `pauliOpMatrix none` is the `2 × 2` identity matrix. -/
@[simp]
theorem pauliOpMatrix_none : pauliOpMatrix none = 1 := by rfl

/-- `pauliOpMatrix (some b)` is `pauliBasisMatrix b`. -/
@[simp]
theorem pauliOpMatrix_some (b : PauliBasis) :
    pauliOpMatrix (some b) = pauliBasisMatrix b := by rfl

/-- Every single-qubit Pauli operator is Hermitian. -/
private theorem isHermitian_pauliOpMatrix (p : Option PauliBasis) :
    (pauliOpMatrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliBasisMatrix_isHermitian _

/-- Every single-qubit Pauli operator squares to `1`. -/
@[simp]
private theorem pauliOpMatrix_mul_self (p : Option PauliBasis) :
    pauliOpMatrix p * pauliOpMatrix p = 1 := by
  cases p
  · exact Matrix.mul_one 1
  · exact pauliBasisMatrix_mul_self _

/-- Single-qubit Hilbert–Schmidt orthogonality of `{I, X, Y, Z}`. -/
private theorem trace_pauliOpMatrix_mul (p q : Option PauliBasis) :
    (pauliOpMatrix p * pauliOpMatrix q).trace = if p = q then 2 else 0 := by
  cases p with
  | none =>
    cases q with
    | none => simp [Matrix.trace_one]
    | some b => simp [trace_pauliBasisMatrix]
  | some b =>
    cases q with
    | none => simp [trace_pauliBasisMatrix]
    | some b' =>
      simpa only [pauliOpMatrix_some, Option.some.injEq] using trace_pauliBasisMatrix_mul b b'

/-- Single-qubit factor of the closed-form Pauli shadow estimator: `1` on identity, `±3` on a
matching Pauli basis, and `0` on a mismatched Pauli basis. -/
private def singleQubitPauliEstimator (p : Option PauliBasis) (b : PauliBasis) (s : Bool) : ℝ :=
  match p with
  | none => 1
  | some b' => if b' = b then (if s then -3 else 3) else 0

/-- `singleQubitPauliEstimator` returns `1` on the identity factor `none`. -/
@[simp]
private theorem singleQubitPauliEstimator_none (b : PauliBasis) (s : Bool) :
    singleQubitPauliEstimator none b s = 1 := by rfl

/-- `singleQubitPauliEstimator` returns `±3` on a matching basis and `0` otherwise. -/
@[simp]
private theorem singleQubitPauliEstimator_some (b' b : PauliBasis) (s : Bool) :
    singleQubitPauliEstimator (some b') b s =
      if b' = b then (if s then -3 else 3) else 0 := by rfl

/-- Binary `X`-exponent vector of a Pauli word (`X` and `Y` sites carry `true`). -/
def pauliWordXBits {ι : Type*} (w : ι → Option PauliBasis) : ι → Bool :=
  fun i => match w i with
    | some .X => true
    | some .Y => true
    | _ => false

/-- Entrywise specification of `pauliWordXBits`. -/
@[simp]
theorem pauliWordXBits_apply {ι : Type*} (w : ι → Option PauliBasis) (i : ι) :
    pauliWordXBits w i =
      match w i with | some .X => true | some .Y => true | _ => false := by rfl

/-- Binary `Z`-exponent vector of a Pauli word (`Z` and `Y` sites carry `true`). -/
def pauliWordZBits {ι : Type*} (w : ι → Option PauliBasis) : ι → Bool :=
  fun i => match w i with
    | some .Z => true
    | some .Y => true
    | _ => false

/-- Entrywise specification of `pauliWordZBits`. -/
@[simp]
theorem pauliWordZBits_apply {ι : Type*} (w : ι → Option PauliBasis) (i : ι) :
    pauliWordZBits w i =
      match w i with | some .Z => true | some .Y => true | _ => false := by rfl

private theorem singleQubit_pauliOpMatrix_eq (p : Option PauliBasis) (y z : Bool) :
    pauliOpMatrix p y z =
      if z = y + (match p with | some .X => true | some .Y => true | _ => false) then
        (if p = some .Y then Complex.I else 1) *
          (Cslib.BitString.signVal
            ((match p with | some .Z => true | some .Y => true | _ => false) * z) : ℂ)
      else 0 := by
  have ha1 : (false + false : Bool) = false := by decide
  have ha2 : (false + true : Bool) = true := by decide
  have ha3 : (true + false : Bool) = true := by decide
  have ha4 : (true + true : Bool) = false := by decide
  have hm1 : (false * false : Bool) = false := by decide
  have hm2 : (false * true : Bool) = false := by decide
  have hm3 : (true * false : Bool) = false := by decide
  have hm4 : (true * true : Bool) = true := by decide
  cases p with
  | none =>
    cases y <;> cases z <;>
      simp [pauliOpMatrix, Cslib.BitString.signVal, ha1, ha3, hm1, hm2]
  | some b =>
    cases b <;> cases y <;> cases z <;>
      simp [pauliOpMatrix, pauliBasisMatrix, pauliX_apply, pauliY_apply, pauliZ_apply,
        Cslib.BitString.signVal, ha1, ha2, ha3, ha4, hm1, hm2, hm3, hm4]

variable {ι : Type*} [Fintype ι]

/-- Hermitian `n`-qubit Pauli string `P_w = ⨂_i pauliOpMatrix (w i)`. -/
noncomputable def pauliWordMatrix (w : ι → Option PauliBasis) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  qubitTensor fun i => pauliOpMatrix (w i)

/-- Specification equation for `pauliWordMatrix`. -/
theorem pauliWordMatrix_def (w : ι → Option PauliBasis) :
    pauliWordMatrix w = qubitTensor fun i => pauliOpMatrix (w i) := by rfl

/-- Support of a Pauli word: the qubits on which it acts nontrivially. -/
def pauliSupport (w : ι → Option PauliBasis) : Finset ι :=
  Finset.univ.filter fun i => (w i).isSome

/-- Specification equation for `pauliSupport`. -/
theorem mem_pauliSupport {w : ι → Option PauliBasis} {i : ι} :
    i ∈ pauliSupport w ↔ (w i).isSome = true := by
  simp only [pauliSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Pauli weight `|w|`: number of non-identity tensor factors in `w`. -/
def pauliWeight (w : ι → Option PauliBasis) : ℕ :=
  (pauliSupport w).card

/-- Specification equation for `pauliWeight`. -/
theorem pauliWeight_def (w : ι → Option PauliBasis) :
    pauliWeight w = (pauliSupport w).card := by rfl

/-- Number of `Y` factors in a Pauli word `w`. -/
def pauliWordYCount (w : ι → Option PauliBasis) : ℕ :=
  (Finset.univ.filter fun i => w i = some .Y).card

/-- Specification equation for `pauliWordYCount`. -/
theorem pauliWordYCount_def (w : ι → Option PauliBasis) :
    pauliWordYCount w = (Finset.univ.filter fun i => w i = some .Y).card := by rfl

/-- Exact bridge between Hermitian `pauliWordMatrix w` and `Cslib.Quantum.pauliString` from
`PauliTwirl`: `P_w = i^{y(w)} • pauliString a_w b_w`. -/
theorem pauliWordMatrix_eq_smul_pauliString [DecidableEq ι] (w : ι → Option PauliBasis) :
    pauliWordMatrix w =
      (Complex.I ^ pauliWordYCount w) • pauliString (pauliWordXBits w) (pauliWordZBits w) := by
  ext y z
  rw [pauliWordMatrix_def, qubitTensor_apply, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  have hI : Complex.I ^ pauliWordYCount w = ∏ i : ι, if w i = some .Y then Complex.I else 1 := by
    rw [pauliWordYCount_def, ← Finset.prod_const, ← Finset.prod_filter]
  have hsign : (Cslib.BitString.signVal (pauliWordZBits w ⬝ᵥ z) : ℂ) =
      ∏ i : ι, (Cslib.BitString.signVal (pauliWordZBits w i * z i) : ℂ) := by
    change (Cslib.BitString.signVal (∑ i : ι, pauliWordZBits w i * z i) : ℂ) = _
    rw [Cslib.BitString.signVal_sum, Complex.ofReal_prod]
  by_cases h : z = y + pauliWordXBits w
  · rw [ite_eq_left h, hI, hsign, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [singleQubit_pauliOpMatrix_eq (w i) (y i) (z i)]
    have hi : z i = y i + pauliWordXBits w i := congr_fun h i
    exact ite_eq_left hi
  · rw [ite_eq_right h, mul_zero]
    have hex : ∃ i, z i ≠ y i + pauliWordXBits w i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [singleQubit_pauliOpMatrix_eq (w i) (y i) (z i)]
    exact ite_eq_right hi

/-- Every Hermitian `n`-qubit Pauli string is Hermitian. -/
theorem isHermitian_pauliWordMatrix (w : ι → Option PauliBasis) :
    (pauliWordMatrix w).IsHermitian :=
  isHermitian_qubitTensor fun i => isHermitian_pauliOpMatrix (w i)

@[simp]
private theorem pauliWordMatrix_mul_self [DecidableEq ι] (w : ι → Option PauliBasis) :
    pauliWordMatrix w * pauliWordMatrix w = 1 := by
  rw [pauliWordMatrix_def, qubitTensor_mul]
  simp only [pauliOpMatrix_mul_self, qubitTensor_one]

/-- Hilbert–Schmidt orthogonality of the `4^{|ι|}` Hermitian `n`-qubit Pauli strings. -/
theorem trace_pauliWordMatrix_mul [DecidableEq ι] (w w' : ι → Option PauliBasis) :
    (pauliWordMatrix w * pauliWordMatrix w').trace =
      if w = w' then (2 : ℂ) ^ Fintype.card ι else 0 := by
  rw [pauliWordMatrix_def, pauliWordMatrix_def, trace_qubitTensor_mul]
  simp_rw [trace_pauliOpMatrix_mul]
  by_cases h : w = w'
  · subst h
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ]
  · rw [ite_eq_right h]
    have hex : ∃ i, w i ≠ w' i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem sum_pauliOpMatrix_entry (u v x y : Bool) :
    (2 : ℂ)⁻¹ * ∑ p : Option PauliBasis, pauliOpMatrix p u v * pauliOpMatrix p x y =
      if v = x ∧ u = y then 1 else 0 := by
  rw [Fintype.sum_option, sum_pauliBasis]
  cases u <;> cases v <;> cases x <;> cases y <;>
    simp only [pauliOpMatrix_none, pauliOpMatrix_some,
      pauliBasisMatrix_X, pauliBasisMatrix_Y, pauliBasisMatrix_Z,
      Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      ↓reduceIte, and_self, and_false, false_and] <;>
    first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring)

private theorem eq_sum_pauliWordMatrix [DecidableEq ι] (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    A = ((2 : ℂ) ^ Fintype.card ι)⁻¹ •
      ∑ w : ι → Option PauliBasis, (pauliWordMatrix w * A).trace • pauliWordMatrix w := by
  symm
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  refine sum_trace_mul_smul_eq_of_kernel (α := ι → Bool) (κ := ι → Option PauliBasis)
    ((2 : ℂ) ^ Fintype.card ι)⁻¹ pauliWordMatrix pauliWordMatrix (fun u v x y => ?_) A
  have hprod :
      ∑ w : ι → Option PauliBasis,
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ * pauliWordMatrix w u v * pauliWordMatrix w x y =
      ∏ i : ι,
        (2 : ℂ)⁻¹ * ∑ p : Option PauliBasis,
          pauliOpMatrix p (u i) (v i) * pauliOpMatrix p (x i) (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      inv_pow, pauliWordMatrix_def, qubitTensor_apply, qubitTensor_apply, mul_assoc]
  rw [hprod]
  simp_rw [sum_pauliOpMatrix_entry]
  exact prod_ite_pair_eq u v x y

/-- Closed-form factorized Pauli shadow estimator `ô_w(b, s) = ∏_i ô_{w_i}(b_i, s_i)`. -/
def pauliShadowEstimator (w : ι → Option PauliBasis) (o : ShadowOutcome ι) : ℝ :=
  ∏ i, singleQubitPauliEstimator (w i) (o.basis i) (o.bits i)

/-- Specification equation for `pauliShadowEstimator`. -/
private theorem pauliShadowEstimator_def (w : ι → Option PauliBasis)
    (b : ι → PauliBasis) (s : ι → Bool) :
    pauliShadowEstimator w ⟨b, s⟩ =
      ∏ i, singleQubitPauliEstimator (w i) (b i) (s i) := by rfl

/-- Closed-form conditional evaluation of `pauliShadowEstimator`:
`3^{|w|} ∏_{i ∈ supp(w)} (-1)^{s_i}` when `b` matches `w` on its support, and `0` otherwise. -/
theorem pauliShadowEstimator_eq_ite (w : ι → Option PauliBasis)
    (b : ι → PauliBasis) (s : ι → Bool) :
    pauliShadowEstimator w ⟨b, s⟩ =
      if ∀ i, w i = none ∨ w i = some (b i) then
        (3 : ℝ) ^ pauliWeight w * ∏ i ∈ pauliSupport w, (if s i then (-1 : ℝ) else 1)
      else 0 := by
  rw [pauliShadowEstimator_def]
  by_cases hmatch : ∀ i, w i = none ∨ w i = some (b i)
  · rw [ite_eq_left hmatch, pauliWeight_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have hfilt :
        ∏ i : ι, singleQubitPauliEstimator (w i) (b i) (s i) =
          ∏ i ∈ pauliSupport w, singleQubitPauliEstimator (w i) (b i) (s i) := by
      rw [pauliSupport, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hw : w i with
      | none =>
        simp only [singleQubitPauliEstimator_none, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte]
      | some b' => simp only [Option.isSome_some, ↓reduceIte]
    rw [hfilt]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsome : (w i).isSome = true := mem_pauliSupport.mp hi
    rcases hmatch i with hnone | hsome_eq
    · rw [hnone] at hsome
      cases hsome
    · rw [hsome_eq, singleQubitPauliEstimator_some, ite_eq_left rfl]
      cases s i <;> norm_num
  · rw [ite_eq_right hmatch]
    have hex : ∃ i, w i ≠ none ∧ w i ≠ some (b i) := by
      by_contra hall
      push Not at hall
      refine hmatch fun i => ?_
      by_cases hnone : w i = none
      · exact Or.inl hnone
      · exact Or.inr (hall i hnone)
    rcases hex with ⟨i, hne_none, hne_b⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hw : w i with
    | none => exact absurd hw hne_none
    | some b' =>
      rw [singleQubitPauliEstimator_some]
      have hbb : b' ≠ b i := fun h => hne_b (by rw [hw, h])
      exact ite_eq_right hbb

private theorem trace_pauliWordMatrix_mul_shadowSnapshot [DecidableEq ι] (w : ι → Option PauliBasis)
    (o : ShadowOutcome ι) :
    (pauliWordMatrix w * shadowSnapshot o).trace = (pauliShadowEstimator w o : ℂ) := by
  rcases o with ⟨b, s⟩
  rw [pauliWordMatrix_def, shadowSnapshot_def, trace_qubitTensor_mul, pauliShadowEstimator_def,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hw : w i with
  | none =>
    simp only [pauliOpMatrix_none, Matrix.one_mul, trace_singleQubitSnapshot,
      singleQubitPauliEstimator_none, Complex.ofReal_one]
  | some b' =>
    rw [pauliOpMatrix_some, trace_pauliBasisMatrix_mul_singleQubitSnapshot,
      singleQubitPauliEstimator_some]
    by_cases h : b' = b i
    · rw [ite_eq_left h, ite_eq_left h]
      cases s i <;> simp
    · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero]

/-- The general `shadowEstimator` evaluated on a Hermitian Pauli string `P_w` coincides with the
closed-form `pauliShadowEstimator w`. -/
theorem shadowEstimator_pauliWordMatrix_eq [DecidableEq ι] (w : ι → Option PauliBasis)
    (o : ShadowOutcome ι) :
    shadowEstimator (pauliWordMatrix w) o = pauliShadowEstimator w o := by
  rw [shadowEstimator_def, trace_pauliWordMatrix_mul_shadowSnapshot, Complex.ofReal_re]

/-- Exact unbiasedness of the closed-form Pauli shadow estimator `ô_w`. -/
theorem expect_pauliShadowEstimator [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (w : ι → Option PauliBasis) :
    pmfExpect (shadowPMF ρ hρ) (pauliShadowEstimator w) = (pauliWordMatrix w * ρ).trace.re := by
  have hfun : pauliShadowEstimator w = shadowEstimator (pauliWordMatrix w) :=
    funext fun o => (shadowEstimator_pauliWordMatrix_eq w o).symm
  rw [hfun]
  exact expect_shadowEstimator ρ hρ (pauliWordMatrix w)

end PauliWords

/-- Real Pauli coefficient `α_w(A) = 2^{-|ι|} Re(tr(P_w A))` of an operator `A`. -/
private noncomputable def pauliCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Option PauliBasis) (A : Matrix (ι → Bool) (ι → Bool) ℂ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (pauliWordMatrix w * A).trace.re

/-- Equational specification of `pauliCoeff`. -/
private theorem pauliCoeff_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Option PauliBasis) (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    pauliCoeff w A = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (pauliWordMatrix w * A).trace.re := by
  rfl

/-- Real-coefficient Pauli expansion of a Hermitian matrix. -/
private theorem eq_sum_pauliCoeff_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : A.IsHermitian) :
    A = ∑ w : ι → Option PauliBasis, (pauliCoeff w A : ℂ) • pauliWordMatrix w := by
  conv_lhs => rw [eq_sum_pauliWordMatrix A, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul]
  rw [pauliCoeff_eq, (Complex.conj_eq_iff_re.mp
    (star_trace_mul_of_isHermitian (isHermitian_pauliWordMatrix w) hA)).symm]
  push_cast
  rfl

/-- Parseval identity in the Hermitian Pauli basis:
`∑ w, (pauliCoeff w A)² = 2^{-|ι|} Re(tr(A²))`. -/
private theorem sum_pauliCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : A.IsHermitian) :
    ∑ w : ι → Option PauliBasis, (pauliCoeff w A) ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (A * A).trace.re := by
  have htr : (A * A).trace =
      ((2 : ℂ) ^ Fintype.card ι) *
        ∑ w : ι → Option PauliBasis, ((pauliCoeff w A : ℂ) ^ 2) := by
    conv_lhs => rw [eq_sum_pauliCoeff_smul hA]
    rw [Finset.sum_mul, Matrix.trace_sum]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, trace_pauliWordMatrix_mul]
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have hre : (A * A).trace.re =
      ((2 : ℝ) ^ Fintype.card ι) * ∑ w : ι → Option PauliBasis, (pauliCoeff w A) ^ 2 := by
    have hcast : ((2 : ℂ) ^ Fintype.card ι) *
        ∑ w : ι → Option PauliBasis, ((pauliCoeff w A : ℂ) ^ 2) =
        ((((2 : ℝ) ^ Fintype.card ι) *
          ∑ w : ι → Option PauliBasis, (pauliCoeff w A) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [htr, hcast, Complex.ofReal_re]
  rw [hre]
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpos]

/-- Variance is bounded above by the second moment. -/
private theorem pmfVar_le_expect_sq {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfVar p f ≤ pmfExpect p (fun x => (f x) ^ 2) := by
  rw [pmfVar_eq_expect_sq_sub_sq]
  linarith [sq_nonneg (pmfExpect p f)]

/-- Adding a constant leaves `pmfVar` invariant. -/
private theorem pmfVar_add_const {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    pmfVar p (fun x => f x + c) = pmfVar p f := by
  have hexp : pmfExpect p (fun x => f x + c) = pmfExpect p f + c := by
    unfold pmfExpect
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
      one_mul]
  unfold pmfVar
  rw [hexp]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem pmfExpect_shadowPMF_eq_re_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (f : ShadowOutcome ι → ℝ) :
    pmfExpect (shadowPMF ρ hρ) f =
      ((∑ o : ShadowOutcome ι, (f o : ℂ) • (pauliShadowPOVM ι).effect o) * ρ).trace.re := by
  unfold pmfExpect
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [shadowPMF_toReal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, mul_comm]

/-! ### Exact Pauli cross-moments and `3 ^ k` variance -/

private theorem singleQubit_secondMoment_matrix (p q : Option PauliBasis) :
    (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
      ((singleQubitPauliEstimator p b s * singleQubitPauliEstimator q b s : ℝ) : ℂ) •
        pureState (pauliEigenvec b s) =
    if p = none ∨ q = none ∨ p = q then
      (if p.isSome ∧ q.isSome then (3 : ℂ) else 1) • (pauliOpMatrix p * pauliOpMatrix q)
    else 0 := by
  cases p with
  | none =>
    cases q with
    | none =>
      simp only [singleQubitPauliEstimator_none, mul_one, Complex.ofReal_one, one_smul,
        sum_pureState_pauliEigenvec, Finset.sum_const, Finset.card_univ, card_pauliBasis,
        ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, smul_smul, Option.isSome_none,
        Bool.false_eq_true, false_and, ite_false, ite_true, pauliOpMatrix_none, true_or]
      rw [inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_smul]
    | some b₂ =>
      simp only [singleQubitPauliEstimator_none, one_mul, singleQubitPauliEstimator_some,
        Option.isSome_none, true_or, ite_true, pauliOpMatrix_none, pauliOpMatrix_some]
      have hinner : ∀ b : PauliBasis,
          ∑ s : Bool, (((if b₂ = b then if s then (-3 : ℝ) else 3 else 0) : ℝ) : ℂ) •
            pureState (pauliEigenvec b s) =
          if b = b₂ then (3 : ℂ) • pauliBasisMatrix b₂ else 0 := by
        intro b
        by_cases hbb : b = b₂
        · subst hbb
          rw [Fintype.sum_bool]
          simp only [ite_true, pureState_pauliEigenvec]
          ext c d
          simp
          ring
        · have hne : b₂ ≠ b := Ne.symm hbb
          simp [hbb, hne]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
      norm_num
  | some b₁ =>
    cases q with
    | none =>
      simp only [singleQubitPauliEstimator_none, mul_one, singleQubitPauliEstimator_some,
        Option.isSome_none, or_true, true_or, ite_true, pauliOpMatrix_none, pauliOpMatrix_some]
      have hinner : ∀ b : PauliBasis,
          ∑ s : Bool, (((if b₁ = b then if s then (-3 : ℝ) else 3 else 0) : ℝ) : ℂ) •
            pureState (pauliEigenvec b s) =
          if b = b₁ then (3 : ℂ) • pauliBasisMatrix b₁ else 0 := by
        intro b
        by_cases hbb : b = b₁
        · subst hbb
          rw [Fintype.sum_bool]
          simp only [ite_true, pureState_pauliEigenvec]
          ext c d
          simp
          ring
        · have hne : b₁ ≠ b := Ne.symm hbb
          simp [hbb, hne]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
      norm_num
    | some b₂ =>
      by_cases h12 : b₁ = b₂
      · subst h12
        simp only [singleQubitPauliEstimator_some, Option.isSome_some, and_self, ite_true,
          or_true, pauliOpMatrix_some, pauliBasisMatrix_mul_self]
        have hinner : ∀ b : PauliBasis,
            ∑ s : Bool, (((if b₁ = b then if s then (-3 : ℝ) else 3 else 0) *
              (if b₁ = b then if s then (-3 : ℝ) else 3 else 0) : ℝ) : ℂ) •
              pureState (pauliEigenvec b s) =
            if b = b₁ then (9 : ℂ) • 1 else 0 := by
          intro b
          by_cases hbb : b = b₁
          · subst hbb
            have hsq : ∀ s : Bool,
                (((if s then (-3 : ℝ) else 3) * (if s then (-3 : ℝ) else 3) : ℝ) : ℂ) = 9 := by
              intro s
              cases s <;> norm_num
            simp only [ite_true, hsq, ← Finset.smul_sum, sum_pureState_pauliEigenvec]
          · have hne : b₁ ≠ b := Ne.symm hbb
            simp [hbb, hne]
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
        norm_num
      · have hne : (some b₁ : Option PauliBasis) ≠ some b₂ := by
          intro h
          exact h12 (Option.some.inj h)
        have hzero : ∀ b : PauliBasis, ∀ s : Bool,
            singleQubitPauliEstimator (some b₁) b s *
              singleQubitPauliEstimator (some b₂) b s = 0 := by
          intro b s
          simp only [singleQubitPauliEstimator_some]
          by_cases hb1 : b₁ = b
          · subst hb1
            simp [Ne.symm h12]
          · simp [hb1]
        simp only [hzero, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero,
          hne, or_false, reduceCtorEq, ↓reduceIte]

/-- Qubit-wise compatibility of two Pauli words: on every qubit where both are non-identity,
they agree. -/
private def pauliCompatible {ι : Type*} (v w : ι → Option PauliBasis) : Prop :=
  ∀ i : ι, v i = none ∨ w i = none ∨ v i = w i

/-- `Decidable` instance for `pauliCompatible` over finite qubit sets. -/
private instance instDecidablePauliCompatible {ι : Type*} [Fintype ι]
    (v w : ι → Option PauliBasis) : Decidable (pauliCompatible v w) :=
  Fintype.decidableForallFintype

/-- Number of qubits where both Pauli words are non-identity. -/
private def pauliOverlap {ι : Type*} [Fintype ι] (v w : ι → Option PauliBasis) : ℕ :=
  (Finset.univ.filter fun i => (v i).isSome ∧ (w i).isSome).card

/-- Equational specification of `pauliOverlap`. -/
private theorem pauliOverlap_eq {ι : Type*} [Fintype ι] (v w : ι → Option PauliBasis) :
    pauliOverlap v w = (Finset.univ.filter fun i => (v i).isSome ∧ (w i).isSome).card := by
  rfl

/-- Overlap of a Pauli word with itself equals its Pauli weight. -/
@[simp]
private theorem pauliOverlap_self {ι : Type*} [Fintype ι] (w : ι → Option PauliBasis) :
    pauliOverlap w w = pauliWeight w := by
  simp [pauliOverlap_eq, pauliWeight_def, pauliSupport]

private theorem multiQubit_secondMoment_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → Option PauliBasis) :
    ∑ o : ShadowOutcome ι,
      ((pauliShadowEstimator v o * pauliShadowEstimator w o : ℝ) : ℂ) •
        (pauliShadowPOVM ι).effect o =
    if pauliCompatible v w then
      ((3 : ℂ) ^ pauliOverlap v w) • (pauliWordMatrix v * pauliWordMatrix w)
    else 0 := by
  have hlhs :
      ∑ o : ShadowOutcome ι,
        ((pauliShadowEstimator v o * pauliShadowEstimator w o : ℝ) : ℂ) •
          (pauliShadowPOVM ι).effect o =
      qubitTensor (fun i =>
        (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
          ((singleQubitPauliEstimator (v i) b s *
            singleQubitPauliEstimator (w i) b s : ℝ) : ℂ) •
            pureState (pauliEigenvec b s)) := by
    have hsplit : ∀ o : ShadowOutcome ι,
        ((pauliShadowEstimator v o * pauliShadowEstimator w o : ℝ) : ℂ) •
          (pauliShadowPOVM ι).effect o =
        qubitTensor (fun i =>
          (3 : ℂ)⁻¹ •
            (((singleQubitPauliEstimator (v i) (o.basis i) (o.bits i) *
              singleQubitPauliEstimator (w i) (o.basis i) (o.bits i) : ℝ) : ℂ) •
              pureState (pauliEigenvec (o.basis i) (o.bits i)))) := by
      intro o
      rw [pauliShadowPOVM_effect, smul_smul, qubitTensor_smul, qubitTensor_smul, smul_smul]
      congr 1
      simp only [pauliShadowEstimator, Finset.prod_const, Finset.card_univ, inv_pow,
        Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib]
      ring
    simp_rw [hsplit]
    have hsum :
        ∑ o : ShadowOutcome ι,
          qubitTensor (fun i =>
            (3 : ℂ)⁻¹ •
              (((singleQubitPauliEstimator (v i) (o.basis i) (o.bits i) *
                singleQubitPauliEstimator (w i) (o.basis i) (o.bits i) : ℝ) : ℂ) •
                pureState (pauliEigenvec (o.basis i) (o.bits i)))) =
        ∑ f : ι → PauliBasis × Bool,
          qubitTensor (fun i =>
            (3 : ℂ)⁻¹ •
              (((singleQubitPauliEstimator (v i) (f i).fst (f i).snd *
                singleQubitPauliEstimator (w i) (f i).fst (f i).snd : ℝ) : ℂ) •
                pureState (pauliEigenvec (f i).fst (f i).snd))) := by
      let e : ShadowOutcome ι ≃ (ι → PauliBasis × Bool) :=
        { toFun := fun o i => (o.basis i, o.bits i)
          invFun := fun f => ⟨fun i => (f i).fst, fun i => (f i).snd⟩
          left_inv := fun o => by cases o; rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum, sum_qubitTensor_eq_qubitTensor_sum
      (A := fun i (p : PauliBasis × Bool) =>
        (3 : ℂ)⁻¹ •
          (((singleQubitPauliEstimator (v i) p.fst p.snd *
            singleQubitPauliEstimator (w i) p.fst p.snd : ℝ) : ℂ) •
            pureState (pauliEigenvec p.fst p.snd)))]
    congr 1
    funext i
    rw [← Finset.smul_sum, Fintype.sum_prod_type]
  rw [hlhs]
  simp_rw [singleQubit_secondMoment_matrix]
  by_cases hcompat : pauliCompatible v w
  · simp only [hcompat, ite_true]
    have hcoord : ∀ i : ι,
        (if v i = none ∨ w i = none ∨ v i = w i then
          (if (v i).isSome ∧ (w i).isSome then (3 : ℂ) else 1) •
            (pauliOpMatrix (v i) * pauliOpMatrix (w i))
        else 0) =
        (if (v i).isSome ∧ (w i).isSome then (3 : ℂ) else 1) •
          (pauliOpMatrix (v i) * pauliOpMatrix (w i)) := by
      intro i
      simp only [hcompat i, ite_true]
    simp_rw [hcoord]
    rw [qubitTensor_smul, pauliWordMatrix_def, pauliWordMatrix_def, qubitTensor_mul]
    congr 1
    rw [pauliOverlap_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · simp only [hcompat, ite_false]
    have ⟨i, hi⟩ : ∃ i : ι, ¬ (v i = none ∨ w i = none ∨ v i = w i) := by
      unfold pauliCompatible at hcompat
      push Not at hcompat
      rcases hcompat with ⟨i, h1, h2, h3⟩
      exact ⟨i, fun h => h.elim h1 fun h' => h'.elim h2 h3⟩
    ext x y
    simp only [qubitTensor_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exact cross-moment of two Pauli shadow estimators under `shadowPMF ρ hρ`. -/
private theorem expect_pauliEstimator_mul_pauliEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (v w : ι → Option PauliBasis) :
    pmfExpect (shadowPMF ρ hρ) (fun o => pauliShadowEstimator v o * pauliShadowEstimator w o) =
    if pauliCompatible v w then
      (3 : ℝ) ^ pauliOverlap v w * (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re
    else 0 := by
  rw [pmfExpect_shadowPMF_eq_re_trace, multiQubit_secondMoment_matrix]
  by_cases hcompat : pauliCompatible v w
  · simp only [hcompat, ite_true, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : (3 : ℂ) ^ pauliOverlap v w = (((3 : ℝ) ^ pauliOverlap v w : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.re_ofReal_mul]
  · simp only [hcompat, ite_false, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]

/-- Exact second moment of a weight-`k` Pauli shadow estimator: `E[ô_w²] = 3 ^ k`. -/
theorem pauliShadow_secondMoment_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    pmfExpect (shadowPMF ρ hρ) (fun o => (pauliShadowEstimator w o) ^ 2) =
      (3 : ℝ) ^ pauliWeight w := by
  have h := expect_pauliEstimator_mul_pauliEstimator ρ hρ w w
  have hcompat : pauliCompatible w w := fun _ => Or.inr (Or.inr rfl)
  simp only [hcompat, ite_true, pauliOverlap_self, pauliWordMatrix_mul_self, one_mul,
    hρ.trace_eq_one, Complex.one_re, mul_one] at h
  simpa [sq] using h

/-- Exact variance of a weight-`k` Pauli shadow estimator:
`Var(ô_w) = 3 ^ k - (tr(P_w ρ).re)²`. -/
theorem pauliShadow_var_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    pmfVar (shadowPMF ρ hρ) (pauliShadowEstimator w) =
      (3 : ℝ) ^ pauliWeight w - ((pauliWordMatrix w * ρ).trace.re) ^ 2 := by
  rw [pmfVar_eq_expect_sq_sub_sq, pauliShadow_secondMoment_eq, expect_pauliShadowEstimator]

/-- Upper bound on the variance of a weight-`k` Pauli shadow estimator: `Var(ô_w) ≤ 3 ^ k`. -/
theorem pauliShadow_var_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    pmfVar (shadowPMF ρ hρ) (pauliShadowEstimator w) ≤ (3 : ℝ) ^ pauliWeight w := by
  rw [pauliShadow_var_eq]
  linarith [sq_nonneg ((pauliWordMatrix w * ρ).trace.re)]

/-- Exact variance of `shadowEstimator (pauliWordMatrix w)`. -/
theorem shadowEstimator_pauliWordMatrix_var_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    pmfVar (shadowPMF ρ hρ) (shadowEstimator (pauliWordMatrix w)) =
      (3 : ℝ) ^ pauliWeight w - ((pauliWordMatrix w * ρ).trace.re) ^ 2 := by
  have hfun : shadowEstimator (pauliWordMatrix w) = pauliShadowEstimator w :=
    funext fun o => shadowEstimator_pauliWordMatrix_eq w o
  rw [hfun]
  exact pauliShadow_var_eq ρ hρ w

/-! ### General `k`-local Hermitian AM–GM variance bound -/

/-- Subtracting the trace component shifts `shadowEstimator` by an outcome-independent constant,
preserving its variance. -/
private theorem pmfVar_shadowEstimator_eq_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    pmfVar (shadowPMF ρ hρ) (shadowEstimator O) =
      pmfVar (shadowPMF ρ hρ) (shadowEstimator (tracelessPart O)) := by
  have hshift : shadowEstimator O =
      fun o => shadowEstimator (tracelessPart O) o +
        ((Fintype.card (ι → Bool) : ℂ)⁻¹ * O.trace).re := by
    funext o
    simp only [shadowEstimator_def, tracelessPart_eq, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      Matrix.trace_sub, Matrix.trace_smul, trace_shadowSnapshot, smul_eq_mul, mul_one,
      Complex.sub_re]
    ring
  rw [hshift, pmfVar_add_const]

/-- An observable `O` is supported on a qubit subset `S` if every Pauli word acting non-trivially
outside `S` has zero Hilbert–Schmidt overlap with `O`. -/
def IsSupportedOn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∀ w : ι → Option PauliBasis, (∃ i : ι, i ∉ S ∧ (w i).isSome) →
    (pauliWordMatrix w * O).trace = 0

/-- Equational specification of `IsSupportedOn`. -/
theorem isSupportedOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    IsSupportedOn S O ↔
      ∀ w : ι → Option PauliBasis, (∃ i : ι, i ∉ S ∧ (w i).isSome) →
        (pauliWordMatrix w * O).trace = 0 := by
  rfl

/-- An observable `O` is `k`-local if it is supported on some subset `S` of at most `k` qubits. -/
def IsKLocal {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ IsSupportedOn S O

/-- Equational specification of `IsKLocal`. -/
theorem isKLocal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    IsKLocal k O ↔ ∃ S : Finset ι, S.card ≤ k ∧ IsSupportedOn S O := by
  rfl

/-- Taking the traceless part preserves qubit support `IsSupportedOn S`. -/
private theorem isSupportedOn_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {O : Matrix (ι → Bool) (ι → Bool) ℂ} (hS : IsSupportedOn S O) :
    IsSupportedOn S (tracelessPart O) := by
  intro w hw
  rw [tracelessPart_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, hS w hw, zero_sub]
  rcases hw with ⟨i, _, hi⟩
  have htr : (pauliWordMatrix w).trace = 0 := by
    rw [pauliWordMatrix_def, trace_qubitTensor]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hwi : w i with
    | none => simp [hwi] at hi
    | some b => exact trace_pauliBasisMatrix b
  simp [htr]

private theorem abs_re_trace_pauliProd_mul_density_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {v w : ι → Option PauliBasis} (hcompat : pauliCompatible v w) :
    |(pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re| ≤ 1 := by
  set P : Matrix (ι → Bool) (ι → Bool) ℂ := pauliWordMatrix v * pauliWordMatrix w
  have hP_coord_herm : ∀ i : ι, (pauliOpMatrix (v i) * pauliOpMatrix (w i)).IsHermitian := by
    intro i
    rcases hcompat i with hv | hw | hvw
    · simp [hv, isHermitian_pauliOpMatrix]
    · simp [hw, isHermitian_pauliOpMatrix]
    · rw [hvw, pauliOpMatrix_mul_self]
      exact Matrix.isHermitian_one
  have hP_coord_sq : ∀ i : ι,
      (pauliOpMatrix (v i) * pauliOpMatrix (w i)) *
        (pauliOpMatrix (v i) * pauliOpMatrix (w i)) = 1 := by
    intro i
    rcases hcompat i with hv | hw | hvw
    · simp [hv]
    · simp [hw]
    · rw [hvw, pauliOpMatrix_mul_self, mul_one]
  have hP_herm : P.IsHermitian := by
    dsimp [P]
    rw [pauliWordMatrix_def, pauliWordMatrix_def, qubitTensor_mul]
    exact isHermitian_qubitTensor hP_coord_herm
  have hP_sq : P * P = 1 := by
    dsimp [P]
    rw [pauliWordMatrix_def, pauliWordMatrix_def, qubitTensor_mul, qubitTensor_mul]
    simp only [hP_coord_sq, qubitTensor_one]
  have hhalf : (0 : ℂ) ≤ ((2 : ℂ)⁻¹ : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨by norm_num, by simp⟩
  have hpos_add : (1 + P).PosSemidef := by
    have hEq : (1 + P) = ((2 : ℂ)⁻¹ : ℂ) • ((1 + P).conjTranspose * (1 + P)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hP_herm.eq]
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, hP_sq]
      ext x y
      simp
      ring
    rw [hEq]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 + P)).smul hhalf
  have hpos_sub : (1 - P).PosSemidef := by
    have hEq : (1 - P) = ((2 : ℂ)⁻¹ : ℂ) • ((1 - P).conjTranspose * (1 - P)) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hP_sq]
      ext x y
      simp
      ring
    rw [hEq]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 - P)).smul hhalf
  have h1 : 0 ≤ ((1 + P) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hpos_add.trace_mul_nonneg hρ.posSemidef)).left
  have h2 : 0 ≤ ((1 - P) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hpos_sub.trace_mul_nonneg hρ.posSemidef)).left
  rw [add_mul, one_mul, Matrix.trace_add, hρ.trace_eq_one, Complex.add_re, Complex.one_re] at h1
  rw [sub_mul, one_mul, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Exact combinatorial identity underlying the `k`-local `4^k` shadow variance bound:
for every Pauli word `v` supported inside `S`, summing `3 ^ (pauliOverlap v w)` over all
compatible Pauli words `w` supported inside `S` equals `4 ^ S.card`. -/
private theorem sum_compatible_three_pow_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ι → Option PauliBasis) (hv : ∀ i : ι, i ∉ S → v i = none) :
    ∑ w : ι → Option PauliBasis,
      (if (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w then
        (3 : ℝ) ^ pauliOverlap v w
      else 0) = (4 : ℝ) ^ S.card := by
  let g : ι → Option PauliBasis → ℝ := fun i p =>
    if i ∈ S then
      if v i = none then 1
      else if p = none then 1
      else if p = v i then 3
      else 0
    else
      if p = none then 1 else 0
  have hterm : ∀ w : ι → Option PauliBasis,
      (if (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w then
        (3 : ℝ) ^ pauliOverlap v w
      else 0) = ∏ i : ι, g i (w i) := by
    intro w
    split_ifs with hcond
    · rcases hcond with ⟨hwS, hcompat⟩
      have hcoord : ∀ i : ι,
          g i (w i) = if (v i).isSome ∧ (w i).isSome then (3 : ℝ) else 1 := by
        intro i
        dsimp [g]
        by_cases hiS : i ∈ S
        · simp only [hiS, ite_true]
          cases hvi : v i with
          | none => simp
          | some bv =>
            cases hwi : w i with
            | none => simp
            | some bw =>
              have heq : some bv = some bw := by
                rcases hcompat i with h1 | h2 | h3
                · simp [hvi] at h1
                · simp [hwi] at h2
                · simpa [hvi, hwi] using h3
              have hbw : bw = bv := (Option.some.inj heq).symm
              simp [hbw]
        · have hvi : v i = none := hv i hiS
          have hwi : w i = none := hwS i hiS
          simp [hiS, hvi, hwi]
      simp_rw [hcoord]
      rw [pauliOverlap_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    · have hex : ∃ i : ι, g i (w i) = 0 := by
        by_cases hwS : ∀ i : ι, i ∉ S → w i = none
        · have hnc : ¬ pauliCompatible v w := fun hc => hcond ⟨hwS, hc⟩
          unfold pauliCompatible at hnc
          push Not at hnc
          rcases hnc with ⟨i, hvi, hwi, hne⟩
          have hiS : i ∈ S := by
            by_contra hnot
            exact hvi (hv i hnot)
          refine ⟨i, ?_⟩
          dsimp [g]
          simp [hiS, hvi, hwi, Ne.symm hne]
        · push Not at hwS
          rcases hwS with ⟨i, hiS, hwi⟩
          refine ⟨i, ?_⟩
          dsimp [g]
          simp [hiS, hwi]
      rcases hex with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hfactor : ∀ i : ι, ∑ p : Option PauliBasis, g i p = if i ∈ S then (4 : ℝ) else 1 := by
    intro i
    have hsum4 : ∀ f : Option PauliBasis → ℝ,
        ∑ p : Option PauliBasis, f p = f none + f (some .X) + f (some .Y) + f (some .Z) := by
      intro f
      rw [Fintype.sum_option]
      have h3 : ∑ b : PauliBasis, f (some b) = f (some .X) + f (some .Y) + f (some .Z) := by
        change ∑ b ∈ ({.X, .Y, .Z} : Finset PauliBasis), f (some b) =
          f (some .X) + f (some .Y) + f (some .Z)
        simp [add_assoc]
      rw [h3]
      ring
    rw [hsum4]
    dsimp [g]
    by_cases hiS : i ∈ S
    · simp only [hiS, ite_true]
      cases hvi : v i with
      | none => norm_num
      | some b =>
        cases b <;> norm_num
    · simp only [hiS, ite_false]
      norm_num
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem expect_sq_shadowEstimator_eq_sum_pauliCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (A : Matrix (ι → Bool) (ι → Bool) ℂ) (hA : A.IsHermitian) :
    pmfExpect (shadowPMF ρ hρ) (fun o => (shadowEstimator A o) ^ 2) =
      ∑ v : ι → Option PauliBasis, ∑ w : ι → Option PauliBasis,
        pauliCoeff v A * pauliCoeff w A *
          (if pauliCompatible v w then
            (3 : ℝ) ^ pauliOverlap v w * (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re
          else 0) := by
  have hest (o : ShadowOutcome ι) :
      shadowEstimator A o =
        ∑ w : ι → Option PauliBasis, pauliCoeff w A * pauliShadowEstimator w o := by
    rw [shadowEstimator_def]
    conv_lhs => rw [eq_sum_pauliCoeff_smul hA]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliWordMatrix_mul_shadowSnapshot,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold pmfExpect
  simp_rw [hest, sq, Finset.sum_mul, Finset.mul_sum]
  calc ∑ o : ShadowOutcome ι, ∑ v : ι → Option PauliBasis, ∑ w : ι → Option PauliBasis,
        (shadowPMF ρ hρ o).toReal *
          ((pauliCoeff v A * pauliShadowEstimator v o) *
            (pauliCoeff w A * pauliShadowEstimator w o))
      = ∑ o : ShadowOutcome ι, ∑ v : ι → Option PauliBasis, ∑ w : ι → Option PauliBasis,
          pauliCoeff v A * pauliCoeff w A *
            ((shadowPMF ρ hρ o).toReal *
              (pauliShadowEstimator v o * pauliShadowEstimator w o)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ v : ι → Option PauliBasis, ∑ w : ι → Option PauliBasis,
          pauliCoeff v A * pauliCoeff w A *
            ∑ o : ShadowOutcome ι,
              (shadowPMF ρ hρ o).toReal *
                (pauliShadowEstimator v o * pauliShadowEstimator w o) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
    _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
        rw [← pmfExpect_eq, expect_pauliEstimator_mul_pauliEstimator]

/-- General `k`-local Hermitian AM–GM Hilbert–Schmidt variance bound
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]):
for any Hermitian `O` supported on at most `k` qubits,
`Var(tr(O ρ̂)) ≤ 4 ^ k * 2^{-|ι|} * tr(O₀²)`. -/
theorem localShadow_var_le_hs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {k : ℕ} (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hO : O.IsHermitian) (hloc : IsKLocal k O) :
    pmfVar (shadowPMF ρ hρ) (shadowEstimator O) ≤
      (4 : ℝ) ^ k * ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        (tracelessPart O * tracelessPart O).trace.re := by
  rcases hloc with ⟨S, hSk, hSO⟩
  set O₀ : Matrix (ι → Bool) (ι → Bool) ℂ := tracelessPart O
  have hO₀ : O₀.IsHermitian := isHermitian_tracelessPart hO
  have hSO₀ : IsSupportedOn S O₀ := isSupportedOn_tracelessPart hSO
  rw [pmfVar_shadowEstimator_eq_tracelessPart ρ hρ O]
  refine le_trans (pmfVar_le_expect_sq (shadowPMF ρ hρ) (shadowEstimator O₀)) ?_
  rw [expect_sq_shadowEstimator_eq_sum_pauliCoeff ρ hρ O₀ hO₀]
  have hzero_out (w : ι → Option PauliBasis) (hnot : ¬ (∀ i : ι, i ∉ S → w i = none)) :
      pauliCoeff w O₀ = 0 := by
    push Not at hnot
    rcases hnot with ⟨i, hiS, hwi⟩
    rw [pauliCoeff_eq, hSO₀ w ⟨i, hiS, Option.isSome_iff_ne_none.mpr hwi⟩, Complex.zero_re,
      mul_zero]
  let P (v w : ι → Option PauliBasis) : Prop :=
    (∀ i : ι, i ∉ S → v i = none) ∧ (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w
  have hsum_le :
      ∑ v, ∑ w, pauliCoeff v O₀ * pauliCoeff w O₀ *
          (if pauliCompatible v w then
            (3 : ℝ) ^ pauliOverlap v w * (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re
          else 0) ≤
      ∑ v, ∑ w, if P v w then
          ((pauliCoeff v O₀) ^ 2 + (pauliCoeff w O₀) ^ 2) / 2 * (3 : ℝ) ^ pauliOverlap v w
        else 0 := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    by_cases hvS : ∀ i : ι, i ∉ S → v i = none
    · by_cases hwS : ∀ i : ι, i ∉ S → w i = none
      · by_cases hcompat : pauliCompatible v w
        · have hP : P v w := ⟨hvS, hwS, hcompat⟩
          simp only [hcompat, hP, ↓reduceIte]
          have htr := abs_re_trace_pauliProd_mul_density_le_one hρ hcompat
          have hpow : (0 : ℝ) ≤ (3 : ℝ) ^ pauliOverlap v w := by positivity
          have habs : pauliCoeff v O₀ * pauliCoeff w O₀ *
              (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re ≤
              ((pauliCoeff v O₀) ^ 2 + (pauliCoeff w O₀) ^ 2) / 2 := by
            have h1 : |pauliCoeff v O₀ * pauliCoeff w O₀ *
                (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re| ≤
                |pauliCoeff v O₀| * |pauliCoeff w O₀| := by
              rw [abs_mul, abs_mul]
              exact mul_le_of_le_one_right (by positivity) htr
            nlinarith [le_abs_self (pauliCoeff v O₀ * pauliCoeff w O₀ *
              (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re),
              sq_nonneg (|pauliCoeff v O₀| - |pauliCoeff w O₀|),
              sq_abs (pauliCoeff v O₀), sq_abs (pauliCoeff w O₀)]
          nlinarith [mul_le_mul_of_nonneg_right habs hpow]
        · simp [P, hcompat]
      · simp [P, hwS, hzero_out w hwS]
    · simp [P, hvS, hzero_out v hvS]
  have hswap :
      ∑ v, ∑ w, (if P v w then (pauliCoeff w O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0) =
      ∑ v, ∑ w, (if P v w then (pauliCoeff v O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    have hcsym (a b : ι → Option PauliBasis) (h : pauliCompatible a b) : pauliCompatible b a :=
      fun i => (h i).elim (Or.inr ∘ Or.inl) (fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr ∘ Eq.symm))
    have hPsym : P w v ↔ P v w := by
      simp only [P, show pauliCompatible w v ↔ pauliCompatible v w from ⟨hcsym w v, hcsym v w⟩]
      tauto
    have hosym : pauliOverlap w v = pauliOverlap v w := by
      simp only [pauliOverlap_eq]
      congr 1
      ext i
      simp [and_comm]
    rw [hosym, if_congr hPsym rfl rfl]
  have hsymm :
      ∑ v, ∑ w, (if P v w then
          ((pauliCoeff v O₀) ^ 2 + (pauliCoeff w O₀) ^ 2) / 2 * (3 : ℝ) ^ pauliOverlap v w
        else 0) =
      ∑ v, ∑ w, if P v w then (pauliCoeff v O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0 := by
    simp_rw [show ∀ v w, (if P v w then
        ((pauliCoeff v O₀) ^ 2 + (pauliCoeff w O₀) ^ 2) / 2 * (3 : ℝ) ^ pauliOverlap v w else 0) =
      (if P v w then (pauliCoeff v O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0) / 2 +
      (if P v w then (pauliCoeff w O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0) / 2 from
        fun v w => by split_ifs <;> ring,
      Finset.sum_add_distrib, ← Finset.sum_div, hswap]
    ring
  have heval :
      ∑ v, ∑ w, (if P v w then (pauliCoeff v O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0) =
      (4 : ℝ) ^ S.card * ∑ v, (pauliCoeff v O₀) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hvS : ∀ i : ι, i ∉ S → v i = none
    · simp_rw [show ∀ w, (if P v w then (pauliCoeff v O₀) ^ 2 * (3 : ℝ) ^ pauliOverlap v w else 0) =
          (pauliCoeff v O₀) ^ 2 *
            (if (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w then
              (3 : ℝ) ^ pauliOverlap v w
            else 0) from fun w => by split_ifs <;> simp_all [P],
        ← Finset.mul_sum, sum_compatible_three_pow_overlap S v hvS]
      ring
    · simp [P, hvS, hzero_out v hvS]
  calc _ ≤ (4 : ℝ) ^ S.card * ∑ v, (pauliCoeff v O₀) ^ 2 := by rw [← heval, ← hsymm]; exact hsum_le
    _ ≤ (4 : ℝ) ^ k * ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (O₀ * O₀).trace.re := by
        rw [sum_pauliCoeff_sq hO₀, mul_assoc]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hSk) ?_
        rw [← sum_pauliCoeff_sq hO₀]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Hilbert–Schmidt to spectral-norm bound (`min ‖O₀‖_∞² ‖O‖_∞²`) -/

section SpectralNorm
open scoped Matrix.Norms.L2Operator

/-- For any Hermitian matrix `A`, `Re(tr(A²)) ≤ card κ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖²`. -/
private theorem trace_mul_self_re_le_card_mul_opNorm_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re ≤ (Fintype.card κ : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
  have htr : (A * A).trace.re = ∑ x : κ, ∑ y : κ, ‖A y x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    have hxy : A x y = star (A y x) := by
      have := congr_fun (congr_fun hA.eq x) y
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hxy, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  have hcol : ∀ x : κ, ∑ y : κ, ‖A y x‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
    intro x
    let e : EuclideanSpace ℂ κ := PiLp.single (2 : ENNReal) x (1 : ℂ)
    have he_norm : ‖e‖ = 1 := by
      change ‖(PiLp.single (2 : ENNReal) x (1 : ℂ) : EuclideanSpace ℂ κ)‖ = 1
      rw [PiLp.norm_single]
      norm_num
    have hmul : ∀ y : κ, (A.mulVec e.ofLp) y = A y x := by
      intro y
      simp [Matrix.mulVec, dotProduct, e]
    have hvec : ∑ y : κ, ‖A y x‖ ^ 2 =
        ‖(EuclideanSpace.equiv κ ℂ).symm (A.mulVec e.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [hmul y]
    rw [hvec, Matrix.l2_opNorm_toEuclideanCLM]
    have hle : ‖(EuclideanSpace.equiv κ ℂ).symm (A.mulVec e.ofLp)‖ ≤ ‖A‖ * ‖e‖ :=
      Matrix.l2_opNorm_mulVec A e
    rw [he_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc
    ∑ x : κ, ∑ y : κ, ‖A y x‖ ^ 2
        ≤ ∑ _x : κ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := Finset.sum_le_sum fun x _ => hcol x
    _ = (Fintype.card κ : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
          simp

/-- Normalized Hilbert–Schmidt norm of `tracelessPart O` is bounded by
`min ‖tracelessPart O‖_∞² ‖O‖_∞²`. -/
private theorem normalized_hs_tracelessPart_le_min_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix (ι → Bool) (ι → Bool) ℂ} (hO : O.IsHermitian) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (tracelessPart O * tracelessPart O).trace.re ≤
      min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2)
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2) := by
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hne : (2 : ℝ) ^ Fintype.card ι ≠ 0 := ne_of_gt hpos
  refine le_min ?_ ?_
  · have h1 := trace_mul_self_re_le_card_mul_opNorm_sq (isHermitian_tracelessPart hO)
    rw [hcard] at h1
    calc
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (tracelessPart O * tracelessPart O).trace.re
          ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
            ((2 : ℝ) ^ Fintype.card ι * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hpos))
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · have h1 := le_trans (trace_tracelessPart_sq_re_le hO)
      (trace_mul_self_re_le_card_mul_opNorm_sq hO)
    rw [hcard] at h1
    calc
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (tracelessPart O * tracelessPart O).trace.re
          ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
            ((2 : ℝ) ^ Fintype.card ι * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hpos))
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2 := by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Spectral-norm form of the `k`-local Hermitian variance bound
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]):
for any `k`-local Hermitian observable `O`,
`Var(tr(O ρ̂)) ≤ 4 ^ k * min (‖O₀‖_∞²) (‖O‖_∞²)`. -/
theorem localShadow_var_le_min_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {k : ℕ} (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hO : O.IsHermitian) (hloc : IsKLocal k O) :
    pmfVar (shadowPMF ρ hρ) (shadowEstimator O) ≤
      (4 : ℝ) ^ k *
        min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2)
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2) := by
  have h1 := localShadow_var_le_hs ρ hρ O hO hloc
  have h2 := normalized_hs_tracelessPart_le_min_opNorm_sq hO
  have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
  rw [mul_assoc] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hpow)

end SpectralNorm

section MedianOfMeans

/-! ### Exact Unbiasedness and Variance Scaling for i.i.d. Batch Means -/

private theorem expect_univ_fin_eq {K : ℕ} (u : Fin K → ℝ) :
    (Finset.univ.expect fun l : Fin K => u l) = ((K : ℝ)⁻¹) * ∑ l : Fin K, u l := by
  rw [Finset.expect_univ, Fintype.card_fin, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]

private theorem pmfExpect_iid_prod {α : Type*} [Fintype α] (p : PMF α) {K : ℕ}
    (h : Fin K → α → ℝ) :
    pmfExpect (PMF.iid p K) (fun v => ∏ l : Fin K, h l (v l)) =
      ∏ l : Fin K, pmfExpect p (h l) := by
  rw [pmfExpect_eq]
  have hterm : ∀ v : Fin K → α,
      ((PMF.iid p K) v).toReal * (∏ l : Fin K, h l (v l)) =
        ∏ l : Fin K, (p (v l)).toReal * h l (v l) := by
    intro v
    rw [PMF.iid_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun l x => (p x).toReal * h l x)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [pmfExpect_eq]

private theorem prod_ite_two {K : ℕ} {i j : Fin K} (hij : i ≠ j) (a b : ℝ) :
    (∏ l : Fin K, if l = i then a else if l = j then b else (1 : ℝ)) = a * b := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset (Fin K)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase ((Finset.univ : Finset (Fin K)).erase i) _ hj]
  have hrest :
      ∏ l ∈ ((Finset.univ : Finset (Fin K)).erase i).erase j,
        (if l = i then a else if l = j then b else (1 : ℝ)) = 1 :=
    Finset.prod_eq_one fun l hl => by
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).left
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
      simp [hli, hlj]
  simp [hij.symm, hrest]

private theorem pmfExpect_iid_mul_of_ne {α : Type*} [Fintype α] (p : PMF α) {K : ℕ}
    {i j : Fin K} (hij : i ≠ j) (u v : α → ℝ) :
    pmfExpect (PMF.iid p K) (fun w => u (w i) * v (w j)) = pmfExpect p u * pmfExpect p v := by
  let h : Fin K → α → ℝ := fun l x => if l = i then u x else if l = j then v x else 1
  have hprod (w : Fin K → α) : (∏ l : Fin K, h l (w l)) = u (w i) * v (w j) := by
    have heq : (∏ l : Fin K, h l (w l)) =
        ∏ l : Fin K, if l = i then u (w i) else if l = j then v (w j) else (1 : ℝ) :=
      Finset.prod_congr rfl fun l _ => by
        by_cases hli : l = i
        · subst hli; simp [h]
        · by_cases hlj : l = j
          · subst hlj; simp [h, hli]
          · simp [h, hli, hlj]
    rw [heq, prod_ite_two hij]
  have hrhs : (∏ l : Fin K, pmfExpect p (h l)) = pmfExpect p u * pmfExpect p v := by
    have heq : (∏ l : Fin K, pmfExpect p (h l)) =
        ∏ l : Fin K, if l = i then pmfExpect p u else if l = j then pmfExpect p v else 1 :=
      Finset.prod_congr rfl fun l _ => by
        by_cases hli : l = i
        · subst hli; simp [h]
        · by_cases hlj : l = j
          · subst hlj; simp [h, hli]
          · have h1 : h l = fun _ => (1 : ℝ) := funext fun _ => by simp [h, hli, hlj]
            rw [h1, pmfExpect_const, ite_eq_right hli, ite_eq_right hlj]
    rw [heq, prod_ite_two hij]
  calc
    pmfExpect (PMF.iid p K) (fun w => u (w i) * v (w j))
        = pmfExpect (PMF.iid p K) (fun w => ∏ l : Fin K, h l (w l)) := by
          simp_rw [hprod]
    _ = ∏ l : Fin K, pmfExpect p (h l) := pmfExpect_iid_prod p h
    _ = pmfExpect p u * pmfExpect p v := hrhs

private theorem pmfExpect_iid_eval {α : Type*} [Fintype α] (p : PMF α) {K : ℕ}
    (i : Fin K) (f : α → ℝ) :
    pmfExpect (PMF.iid p K) (fun v => f (v i)) = pmfExpect p f := by
  rw [pmfExpect_eq, pmfExpect_eq, PMF.iid_eq_pi, PMF.sum_pi_mul_eval]

private theorem pmfExpect_iid_expect {α : Type*} [Fintype α] (p : PMF α) {K : ℕ} (hK : 1 ≤ K)
    (g : α → ℝ) :
    pmfExpect (PMF.iid p K) (fun v => Finset.univ.expect fun l => g (v l)) = pmfExpect p g := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [expect_univ_fin_eq]
  rw [pmfExpect_mul_const, pmfExpect_eq, PMF.iid_eq_pi, PMF.sum_pi_mul_sum]
  simp_rw [← pmfExpect_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK0]

/-- The variance of the empirical mean of `K ≥ 1` i.i.d. draws from `p` scales as `pmfVar p g / K`.
Generalizes `Cslib.Probability.expect_expect_sub_sq` to arbitrary finite `PMF`. -/
theorem pmfVar_iid_expect {α : Type*} [Fintype α] (p : PMF α) {K : ℕ} (hK : 1 ≤ K)
    (g : α → ℝ) :
    pmfVar (PMF.iid p K) (fun v => Finset.univ.expect fun l => g (v l)) =
      pmfVar p g / (K : ℝ) := by
  rw [pmfVar_eq, pmfExpect_iid_expect p hK g]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set μ := pmfExpect p g
  set c : α → ℝ := fun x => g x - μ
  have hc0 : pmfExpect p c = 0 := pmfExpect_sub_expect_eq_zero p g
  have hdev : ∀ v : Fin K → α,
      (Finset.univ.expect fun l => g (v l)) - μ = ((K : ℝ)⁻¹) * ∑ l : Fin K, c (v l) := by
    intro v
    rw [expect_univ_fin_eq]
    have hsum : ∑ l : Fin K, c (v l) = (∑ l : Fin K, g (v l)) - (K : ℝ) * μ := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum]
    field_simp [hK0]
  have hsq : ∀ v : Fin K → α,
      ((Finset.univ.expect fun l => g (v l)) - μ) ^ 2 =
        ((K : ℝ)⁻¹) ^ 2 * ∑ i : Fin K, ∑ j : Fin K, c (v i) * c (v j) := by
    intro v
    rw [hdev v, mul_pow, sq (∑ l : Fin K, c (v l)), Finset.sum_mul_sum]
  simp_rw [hsq, ← pmfExpect_eq]
  rw [pmfExpect_mul_const]
  have hdouble :
      pmfExpect (PMF.iid p K) (fun v => ∑ i : Fin K, ∑ j : Fin K, c (v i) * c (v j)) =
        ∑ i : Fin K, ∑ j : Fin K, pmfExpect (PMF.iid p K) (fun v => c (v i) * c (v j)) := by
    simp only [pmfExpect_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hdouble]
  have hinner : ∀ i : Fin K,
      (∑ j : Fin K, pmfExpect (PMF.iid p K) (fun v => c (v i) * c (v j))) = pmfVar p g := by
    intro i
    rw [Finset.sum_eq_single i]
    · have hdiag :
          (fun v : Fin K → α => c (v i) * c (v i)) = (fun v : Fin K → α => (c (v i)) ^ 2) := by
        funext v
        ring
      rw [hdiag, pmfExpect_iid_eval p i (fun x => (c x) ^ 2), pmfExpect_eq, pmfVar_eq]
    · intro j _ hji
      rw [pmfExpect_iid_mul_of_ne p hji.symm c c, hc0, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK0]

private theorem pmf_iid_expect_abs_sub_gt_le {α : Type*} [Fintype α] (p : PMF α) {K : ℕ}
    (hK : 1 ≤ K) (g : α → ℝ) {t : ℝ} (ht : 0 < t) :
    ((PMF.iid p K).toOuterMeasure
      {v | t < |(Finset.univ.expect fun l => g (v l)) - pmfExpect p g|}).toReal ≤
      pmfVar p g / ((K : ℝ) * t ^ 2) := by
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hcheb := PMF.sum_mul_ite_le_sum_mul_sq_div (PMF.iid p K)
    (fun v => Finset.univ.expect fun l => g (v l)) (pmfExpect p g) ht
    (fun v => t < |(Finset.univ.expect fun l => g (v l)) - pmfExpect p g|)
    (fun _ hv => le_of_lt hv)
  have hvar :
      (∑ v : Fin K → α,
        ((PMF.iid p K) v).toReal *
          ((Finset.univ.expect fun l => g (v l)) - pmfExpect p g) ^ 2) =
        pmfVar p g / (K : ℝ) := by
    rw [← pmfExpect_iid_expect p hK g, ← pmfVar_eq, pmfVar_iid_expect p hK g]
  calc
    (∑ v : Fin K → α, ((PMF.iid p K) v).toReal *
        if v ∈ {w | t < |(Finset.univ.expect fun l => g (w l)) - pmfExpect p g|} then 1 else 0)
        ≤ (pmfVar p g / (K : ℝ)) / t ^ 2 := by
          simpa only [Set.mem_ofPred_eq, hvar] using hcheb
    _ = pmfVar p g / ((K : ℝ) * t ^ 2) := div_div _ _ _

/-! ### Weighted-PMF Median Trick -/

private theorem pmf_map_decide_bad_le {α : Type*} (p : PMF α) (g : α → ℝ) {μ t q : ℝ}
    (hfail : (p.toOuterMeasure {x | t < |g x - μ|}).toReal ≤ q) :
    ((PMF.map (fun x => decide (t < |g x - μ|)) p) true).toReal ≤ q := by
  have hpre : (fun x => decide (t < |g x - μ|)) ⁻¹' ({true} : Set Bool) =
      {x : α | t < |g x - μ|} := by ext x; simp
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre]
  exact hfail

private theorem pmf_iid_abs_median_sub_gt_le {α : Type*} (p : PMF α) (g : α → ℝ)
    {μ t q : ℝ} (hfail : (p.toOuterMeasure {x | t < |g x - μ|}).toReal ≤ q)
    (hq : q ≤ 1 / 2) (r : ℕ) :
    ((PMF.iid p (2 * r)).toOuterMeasure
      {ω | t < |Cslib.median (fun i => g (ω i)) - μ|}).toReal ≤
      (4 * q * (1 - q)) ^ r := by
  let bad : α → Bool := fun x => decide (t < |g x - μ|)
  have hbad_prob : ((PMF.map bad p) true).toReal ≤ q := pmf_map_decide_bad_le p g hfail
  have hsub :
      {ω : Fin (2 * r) → α | t < |Cslib.median (fun i => g (ω i)) - μ|} ⊆
        (fun ω i => bad (ω i)) ⁻¹'
          {v : Fin (2 * r) → Bool | r ≤ (Finset.univ.filter fun i => v i = true).card} := by
    intro ω hω
    change r ≤ (Finset.univ.filter fun i : Fin (2 * r) => bad (ω i) = true).card
    by_contra hlt
    push Not at hlt
    have hbad_eq :
        (Finset.univ.filter fun i : Fin (2 * r) => bad (ω i) = true) =
          (Finset.univ.filter fun i : Fin (2 * r) => ¬ (|g (ω i) - μ| ≤ t)) := by
      ext i
      simp [bad, not_le]
    have hpart :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * r))))
        (fun i : Fin (2 * r) => |g (ω i) - μ| ≤ t)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    rw [hbad_eq] at hlt
    have hgood :
        Fintype.card (Fin (2 * r)) <
          2 * (Finset.univ.filter fun i : Fin (2 * r) => |g (ω i) - μ| ≤ t).card := by
      rw [Fintype.card_fin]
      omega
    exact not_le_of_gt hω (Cslib.abs_median_sub_le hgood)
  calc
    ((PMF.iid p (2 * r)).toOuterMeasure
        {ω | t < |Cslib.median (fun i => g (ω i)) - μ|}).toReal
        ≤ ((PMF.iid p (2 * r)).toOuterMeasure
            ((fun ω i => bad (ω i)) ⁻¹'
              {v | r ≤ (Finset.univ.filter fun i => v i = true).card})).toReal :=
          PMF.toOuterMeasure_toReal_mono (PMF.iid p (2 * r)) hsub
    _ = ((PMF.iid (PMF.map bad p) (2 * r)).toOuterMeasure
          {v | r ≤ (Finset.univ.filter fun i => v i = true).card}).toReal := by
          rw [PMF.iid_map, PMF.toOuterMeasure_map_apply]
    _ ≤ (4 * q * (1 - q)) ^ r := PMF.iid_card_ge_le hbad_prob hq r

/-! ### Weighted-PMF Median-of-Means and Simultaneous Union Bound -/

/-- Joint sampling distribution of `2 * r` independent groups, each consisting of `K` i.i.d.
draws from `p`, matching the sample space of `Cslib.Probability.medianOfMeans`. -/
noncomputable def medianOfMeansPMF {α : Type*} (p : PMF α) (r K : ℕ) :
    PMF (Fin (2 * r) → Fin K → α) :=
  PMF.iid (PMF.iid p K) (2 * r)

/-- Definitional unfolding lemma for `medianOfMeansPMF`. -/
@[simp]
theorem medianOfMeansPMF_eq {α : Type*} (p : PMF α) (r K : ℕ) :
    medianOfMeansPMF p r K = PMF.iid (PMF.iid p K) (2 * r) := by
  rfl

/-- Weighted-PMF Median-of-Means exponential tail: if `K ≥ 1` and `3 * pmfVar p g ≤ K * ε^2`,
then `medianOfMeans g` deviates from `pmfExpect p g` by more than `ε` with probability at most
`(8 / 9) ^ r`. Generalizes `Cslib.Probability.dens_abs_medianOfMeans_sub_gt_le` to non-uniform
finite `PMF`. -/
theorem pmf_medianOfMeans_abs_sub_gt_le {α : Type*} [Fintype α] (p : PMF α)
    {r K : ℕ} (hK : 1 ≤ K) (g : α → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hvar : 3 * pmfVar p g ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ε < |medianOfMeans g ω - pmfExpect p g|}).toReal ≤ (8 / 9) ^ r := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom : 0 < (K : ℝ) * ε ^ 2 := mul_pos hKpos (sq_pos_of_pos hε)
  have hbatch :
      ((PMF.iid p K).toOuterMeasure
        {v | ε < |(Finset.univ.expect fun l => g (v l)) - pmfExpect p g|}).toReal ≤ 1 / 3 := by
    calc
      ((PMF.iid p K).toOuterMeasure
          {v | ε < |(Finset.univ.expect fun l => g (v l)) - pmfExpect p g|}).toReal
          ≤ pmfVar p g / ((K : ℝ) * ε ^ 2) := pmf_iid_expect_abs_sub_gt_le p hK g hε
      _ ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hdenom (by norm_num : (0 : ℝ) < 3)]
        linarith
  have hmed := pmf_iid_abs_median_sub_gt_le (PMF.iid p K)
    (fun v => Finset.univ.expect fun l => g (v l)) hbatch (by norm_num) r
  have hconst : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 := by norm_num
  rw [hconst] at hmed
  rw [medianOfMeansPMF_eq]
  exact hmed

private theorem pmf_medianOfMeans_simultaneous_finset_le {α γ : Type*} [Fintype α] (p : PMF α)
    (J : Finset γ) (g : γ → α → ℝ) {r K : ℕ} (hK : 1 ≤ K) {V ε : ℝ} (hε : 0 < ε)
    (hvar : ∀ j ∈ J, pmfVar p (g j) ≤ V) (hKV : 3 * V ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ∃ j ∈ J, ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|}).toReal ≤
      (J.card : ℝ) * (8 / 9) ^ r := by
  have hevent :
      {ω : Fin (2 * r) → Fin K → α |
          ∃ j ∈ J, ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|} =
        ⋃ j ∈ J, {ω | ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|} := by
    ext ω
    simp
  rw [hevent]
  calc
    ((medianOfMeansPMF p r K).toOuterMeasure
        (⋃ j ∈ J, {ω | ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|})).toReal
        ≤ ∑ j ∈ J, ((medianOfMeansPMF p r K).toOuterMeasure
            {ω | ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|}).toReal :=
          PMF.toOuterMeasure_toReal_biUnion_finset_le (medianOfMeansPMF p r K) J _
    _ ≤ ∑ _j ∈ J, ((8 / 9 : ℝ) ^ r) := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact pmf_medianOfMeans_abs_sub_gt_le p hK (g j) hε (by linarith [hvar j hj])
    _ = (J.card : ℝ) * (8 / 9) ^ r := by
      rw [Finset.sum_const, nsmul_eq_mul]

private theorem pmf_medianOfMeans_simultaneous_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : β → α → ℝ) {r K : ℕ} (hK : 1 ≤ K) {V ε : ℝ} (hε : 0 < ε)
    (hvar : ∀ j : β, pmfVar p (g j) ≤ V) (hKV : 3 * V ≤ (K : ℝ) * ε ^ 2) :
    ((medianOfMeansPMF p r K).toOuterMeasure
      {ω | ∃ j : β, ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|}).toReal ≤
      (Fintype.card β : ℝ) * (8 / 9) ^ r := by
  have h := pmf_medianOfMeans_simultaneous_finset_le p (Finset.univ : Finset β) g (r := r) hK hε
    (fun j _ => hvar j) hKV
  simpa only [Finset.mem_univ, true_and, Finset.card_univ] using h

/-! ### Guarded Sample-Complexity Parameters and Simultaneous Guarantees -/

/-- Guarded batch size `K ≥ 1` for Median-of-Means with variance cap `V` and accuracy `ε`. -/
noncomputable def shadowBatchSize (V ε : ℝ) : ℕ :=
  max 1 ⌈3 * V / ε ^ 2⌉₊

/-- Definitional unfolding lemma for `shadowBatchSize`. -/
@[simp]
theorem shadowBatchSize_eq (V ε : ℝ) :
    shadowBatchSize V ε = max 1 ⌈3 * V / ε ^ 2⌉₊ := by
  rfl

private theorem one_le_shadowBatchSize (V ε : ℝ) : 1 ≤ shadowBatchSize V ε :=
  Nat.le_max_left 1 _

private theorem three_mul_le_shadowBatchSize_mul_sq {V ε : ℝ} (hε : 0 < ε) :
    3 * V ≤ (shadowBatchSize V ε : ℝ) * ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hceil : 3 * V / ε ^ 2 ≤ (shadowBatchSize V ε : ℝ) := by
    calc
      3 * V / ε ^ 2 ≤ (⌈3 * V / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (shadowBatchSize V ε : ℝ) := by
        rw [shadowBatchSize_eq]
        exact Nat.cast_le.mpr (Nat.le_max_right 1 ⌈3 * V / ε ^ 2⌉₊)
  exact (div_le_iff₀ hε2).mp hceil

private theorem shadowBatchSize_le {V : ℝ} (hV : 0 ≤ V) (ε : ℝ) :
    (shadowBatchSize V ε : ℝ) ≤ 3 * V / ε ^ 2 + 1 := by
  have hx : 0 ≤ 3 * V / ε ^ 2 := div_nonneg (by linarith) (sq_nonneg ε)
  rw [shadowBatchSize_eq, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (le_of_lt (Nat.ceil_lt_add_one hx))

/-- Guarded median-round half-count `r ≥ 1` for `M` observables and failure probability `δ`,
producing `2 * r` independent groups with failure probability `(8 / 9) ^ r ≤ δ / M`. -/
noncomputable def shadowMedianRounds (M : ℕ) (δ : ℝ) : ℕ :=
  max 1 ⌈Real.log ((M : ℝ) / δ) / Real.log (9 / 8)⌉₊

/-- Definitional unfolding lemma for `shadowMedianRounds`. -/
@[simp]
theorem shadowMedianRounds_eq (M : ℕ) (δ : ℝ) :
    shadowMedianRounds M δ = max 1 ⌈Real.log ((M : ℝ) / δ) / Real.log (9 / 8)⌉₊ := by
  rfl

private theorem one_le_shadowMedianRounds (M : ℕ) (δ : ℝ) : 1 ≤ shadowMedianRounds M δ :=
  Nat.le_max_left 1 _

private theorem one_ninth_le_log_nine_eighths : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
  have hexp : Real.exp (1 / 9 : ℝ) ≤ 9 / 8 := by
    have h1 : (8 / 9 : ℝ) ≤ Real.exp (-(1 / 9 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 9 : ℝ))
      linarith
    rw [Real.exp_neg] at h1
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 9) h1
    rw [inv_inv] at hinv
    norm_num at hinv
    exact hinv
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private theorem log_nine_eighths_pos : (0 : ℝ) < Real.log (9 / 8) :=
  Real.log_pos (by norm_num)

private theorem mul_eight_ninths_pow_shadowMedianRounds_le {M : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (M : ℝ) * (8 / 9) ^ shadowMedianRounds M δ ≤ δ := by
  by_cases hM : M = 0
  · subst hM
    simp [le_of_lt hδ]
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hlog_pos : 0 < Real.log (9 / 8) := log_nine_eighths_pos
    have hr : Real.log ((M : ℝ) / δ) / Real.log (9 / 8) ≤ (shadowMedianRounds M δ : ℝ) := by
      calc
        Real.log ((M : ℝ) / δ) / Real.log (9 / 8)
            ≤ (⌈Real.log ((M : ℝ) / δ) / Real.log (9 / 8)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (shadowMedianRounds M δ : ℝ) := by
          exact_mod_cast Nat.le_max_right 1 _
    have hlog_le : Real.log ((M : ℝ) / δ) ≤ Real.log ((9 / 8 : ℝ) ^ shadowMedianRounds M δ) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog_pos).mp hr
    have hdiv_le : (M : ℝ) / δ ≤ (9 / 8 : ℝ) ^ shadowMedianRounds M δ := by
      exact (Real.log_le_log_iff (div_pos hMpos hδ) (pow_pos (by norm_num) _)).mp hlog_le
    have hmul : (M : ℝ) ≤ (9 / 8 : ℝ) ^ shadowMedianRounds M δ * δ :=
      (div_le_iff₀ hδ).mp hdiv_le
    have hprod :
        (9 / 8 : ℝ) ^ shadowMedianRounds M δ * (8 / 9 : ℝ) ^ shadowMedianRounds M δ = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (M : ℝ) * (8 / 9) ^ shadowMedianRounds M δ
          ≤ ((9 / 8 : ℝ) ^ shadowMedianRounds M δ * δ) *
              (8 / 9) ^ shadowMedianRounds M δ := by
            exact mul_le_mul_of_nonneg_right hmul (pow_nonneg (by norm_num) _)
      _ = δ * ((9 / 8 : ℝ) ^ shadowMedianRounds M δ * (8 / 9) ^ shadowMedianRounds M δ) := by
            ring
      _ = δ := by rw [hprod, mul_one]

private theorem shadowMedianRounds_le (M : ℕ) (δ : ℝ) :
    (shadowMedianRounds M δ : ℝ) ≤ 9 * max 0 (Real.log ((M : ℝ) / δ)) + 1 := by
  set x : ℝ := Real.log ((M : ℝ) / δ) / Real.log (9 / 8)
  have hlog_pos : 0 < Real.log (9 / 8) := log_nine_eighths_pos
  have hbound : max 0 x ≤ 9 * max 0 (Real.log ((M : ℝ) / δ)) := by
    refine max_le (by positivity) ?_
    calc
      x ≤ max 0 (Real.log ((M : ℝ) / δ)) / Real.log (9 / 8) :=
        div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hlog_pos)
      _ ≤ max 0 (Real.log ((M : ℝ) / δ)) / (1 / 9) :=
        div_le_div_of_nonneg_left (le_max_left _ _) (by norm_num) one_ninth_le_log_nine_eighths
      _ = 9 * max 0 (Real.log ((M : ℝ) / δ)) := by ring
  rw [shadowMedianRounds_eq, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith [le_max_left (0 : ℝ) (Real.log ((M : ℝ) / δ))]) ?_
  by_cases hx : 0 ≤ x
  · have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := le_of_lt (Nat.ceil_lt_add_one hx)
    linarith [le_max_right (0 : ℝ) x]
  · have hceil0 : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.mpr (le_of_lt (not_le.mp hx))
    rw [hceil0, Nat.cast_zero]
    linarith [le_max_left (0 : ℝ) (Real.log ((M : ℝ) / δ))]

private theorem hkp_medianOfMeans_sampleComplexity {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : β → α → ℝ) {V ε δ : ℝ} (hV : 0 ≤ V) (hε : 0 < ε) (hδ : 0 < δ)
    (hvar : ∀ j : β, pmfVar p (g j) ≤ V) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF p r K).toOuterMeasure
        {ω | ∃ j : β, ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤
        2 * (9 * max 0 (Real.log ((Fintype.card β : ℝ) / δ)) + 1) * (3 * V / ε ^ 2 + 1) := by
  refine ⟨shadowMedianRounds (Fintype.card β) δ, shadowBatchSize V ε,
    one_le_shadowMedianRounds _ _, one_le_shadowBatchSize _ _, ?_, ?_⟩
  · calc
      ((medianOfMeansPMF p (shadowMedianRounds (Fintype.card β) δ)
          (shadowBatchSize V ε)).toOuterMeasure
          {ω | ∃ j : β, ε < |medianOfMeans (g j) ω - pmfExpect p (g j)|}).toReal
          ≤ (Fintype.card β : ℝ) * (8 / 9) ^ shadowMedianRounds (Fintype.card β) δ :=
            pmf_medianOfMeans_simultaneous_le p g (one_le_shadowBatchSize V ε) hε hvar
              (three_mul_le_shadowBatchSize_mul_sq hε)
      _ ≤ δ := mul_eight_ninths_pow_shadowMedianRounds_le hδ
  · have hr := shadowMedianRounds_le (Fintype.card β) δ
    have hK := shadowBatchSize_le hV ε
    have hr0 : (0 : ℝ) ≤ (shadowMedianRounds (Fintype.card β) δ : ℝ) := Nat.cast_nonneg _
    have hprod := mul_le_mul hr hK (Nat.cast_nonneg _) (by linarith)
    calc
      (2 * shadowMedianRounds (Fintype.card β) δ * shadowBatchSize V ε : ℝ)
          = 2 * ((shadowMedianRounds (Fintype.card β) δ : ℝ) * (shadowBatchSize V ε : ℝ)) := by
            ring
      _ ≤ 2 * ((9 * max 0 (Real.log ((Fintype.card β : ℝ) / δ)) + 1) *
            (3 * V / ε ^ 2 + 1)) := by
            linarith
      _ = 2 * (9 * max 0 (Real.log ((Fintype.card β : ℝ) / δ)) + 1) * (3 * V / ε ^ 2 + 1) := by
            ring

private theorem sample_bound_mul_of_regime {M : ℕ} {V ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hregV : ε ^ 2 ≤ V) (hregM : 2 * δ ≤ (M : ℝ)) :
    2 * (9 * max 0 (Real.log ((M : ℝ) / δ)) + 1) * (3 * V / ε ^ 2 + 1) ≤
      84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  have h2le : (2 : ℝ) ≤ (M : ℝ) / δ := (le_div_iff₀ hδ).mpr hregM
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_ge : (0.6931471803 : ℝ) < Real.log ((M : ℝ) / δ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2le)
  have hlog_nonneg : 0 ≤ Real.log ((M : ℝ) / δ) := by linarith
  rw [max_eq_right hlog_nonneg]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hVε : 1 ≤ V / ε ^ 2 := (one_le_div hε2).mpr hregV
  have h1 : 9 * Real.log ((M : ℝ) / δ) + 1 ≤ (21 / 2 : ℝ) * Real.log ((M : ℝ) / δ) := by
    linarith
  have hdiv_eq : 3 * V / ε ^ 2 = 3 * (V / ε ^ 2) := by ring
  have h2 : 3 * V / ε ^ 2 + 1 ≤ 4 * (V / ε ^ 2) := by linarith
  have h3 : 0 ≤ 3 * V / ε ^ 2 + 1 := by linarith
  have hmul := mul_le_mul h1 h2 h3 (by linarith)
  calc
    2 * (9 * Real.log ((M : ℝ) / δ) + 1) * (3 * V / ε ^ 2 + 1)
        = 2 * ((9 * Real.log ((M : ℝ) / δ) + 1) * (3 * V / ε ^ 2 + 1)) := by ring
    _ ≤ 2 * (((21 / 2 : ℝ) * Real.log ((M : ℝ) / δ)) * (4 * (V / ε ^ 2))) := by linarith
    _ = 84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 := by ring

private theorem hkp_pauli_sampleComplexity {α : Type*} [Fintype α] (p : PMF α)
    {M k : ℕ} (g : Fin M → α → ℝ) (μ : Fin M → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hunbiased : ∀ m : Fin M, pmfExpect p (g m) = μ m)
    (hvar : ∀ m : Fin M, pmfVar p (g m) ≤ (3 : ℝ) ^ k) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF p r K).toOuterMeasure
        {ω | ∃ m : Fin M, ε < |medianOfMeans (g m) ω - μ m|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤
        2 * (9 * max 0 (Real.log ((M : ℝ) / δ)) + 1) * (3 * (3 : ℝ) ^ k / ε ^ 2 + 1) := by
  have hV : (0 : ℝ) ≤ (3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  obtain ⟨r, K, hr, hK, hprob, hN⟩ :=
    hkp_medianOfMeans_sampleComplexity p g hV hε hδ hvar
  refine ⟨r, K, hr, hK, ?_, ?_⟩
  · simpa only [hunbiased] using hprob
  · simpa only [Fintype.card_fin] using hN

private theorem hkp_pauli_sampleComplexity_mul {α : Type*} [Fintype α] (p : PMF α)
    {M k : ℕ} (g : Fin M → α → ℝ) (μ : Fin M → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ))
    (hunbiased : ∀ m : Fin M, pmfExpect p (g m) = μ m)
    (hvar : ∀ m : Fin M, pmfVar p (g m) ≤ (3 : ℝ) ^ k) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF p r K).toOuterMeasure
        {ω | ∃ m : Fin M, ε < |medianOfMeans (g m) ω - μ m|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤ 84 * (3 : ℝ) ^ k * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  obtain ⟨r, K, hr, hK, hprob, hN⟩ :=
    hkp_pauli_sampleComplexity p g μ hε hδ hunbiased hvar
  have hregV : ε ^ 2 ≤ (3 : ℝ) ^ k := by
    have h1 : ε ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    linarith
  exact ⟨r, K, hr, hK, hprob,
    le_trans hN (sample_bound_mul_of_regime hε hδ hregV hMδ)⟩

private theorem hkp_kLocal_sampleComplexity {α : Type*} [Fintype α] (p : PMF α)
    {M k : ℕ} (g : Fin M → α → ℝ) (μ : Fin M → ℝ) {B ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hunbiased : ∀ m : Fin M, pmfExpect p (g m) = μ m)
    (hvar : ∀ m : Fin M, pmfVar p (g m) ≤ (4 : ℝ) ^ k * B ^ 2) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF p r K).toOuterMeasure
        {ω | ∃ m : Fin M, ε < |medianOfMeans (g m) ω - μ m|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤
        2 * (9 * max 0 (Real.log ((M : ℝ) / δ)) + 1) *
          (3 * ((4 : ℝ) ^ k * B ^ 2) / ε ^ 2 + 1) := by
  have hV : (0 : ℝ) ≤ (4 : ℝ) ^ k * B ^ 2 :=
    mul_nonneg (pow_nonneg (by norm_num) k) (sq_nonneg B)
  obtain ⟨r, K, hr, hK, hprob, hN⟩ :=
    hkp_medianOfMeans_sampleComplexity p g hV hε hδ hvar
  refine ⟨r, K, hr, hK, ?_, ?_⟩
  · simpa only [hunbiased] using hprob
  · simpa only [Fintype.card_fin] using hN

private theorem hkp_kLocal_sampleComplexity_mul {α : Type*} [Fintype α] (p : PMF α)
    {M k : ℕ} (g : Fin M → α → ℝ) (μ : Fin M → ℝ) {B ε δ : ℝ}
    (hε : 0 < ε) (hεB : ε ≤ B) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ))
    (hunbiased : ∀ m : Fin M, pmfExpect p (g m) = μ m)
    (hvar : ∀ m : Fin M, pmfVar p (g m) ≤ (4 : ℝ) ^ k * B ^ 2) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF p r K).toOuterMeasure
        {ω | ∃ m : Fin M, ε < |medianOfMeans (g m) ω - μ m|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤
        84 * ((4 : ℝ) ^ k * B ^ 2) * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  obtain ⟨r, K, hr, hK, hprob, hN⟩ :=
    hkp_kLocal_sampleComplexity p g μ hε hδ hunbiased hvar
  have hregV : ε ^ 2 ≤ (4 : ℝ) ^ k * B ^ 2 := by
    have h1 : ε ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) hεB
    have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    nlinarith [sq_nonneg B]
  exact ⟨r, K, hr, hK, hprob,
    le_trans hN (sample_bound_mul_of_regime hε hδ hregV hMδ)⟩

/-! ### Concrete Witness Parameters (`M = 10^6, k = 3, ε = 0.05, δ = 0.01`) -/

/-- Exact concrete sample-complexity parameters for `M = 10^6` weight-`≤ 3` Pauli observables
at accuracy `ε = 1 / 20` (`0.05`) and failure probability `δ = 1 / 100` (`0.01`):
`K = 32400`, `r = 157`, and total copies `2 * r * K = 10173600`. -/
theorem hkp_pauli_witness_params :
    shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) = 32400 ∧
      shadowMedianRounds (10 ^ 6) (1 / 100) = 157 ∧
      2 * shadowMedianRounds (10 ^ 6) (1 / 100) * shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) =
        10173600 := by
  have hK : shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) = 32400 := by
    rw [shadowBatchSize_eq]
    have hval : 3 * ((3 : ℝ) ^ 3) / (1 / 20 : ℝ) ^ 2 = (32400 : ℕ) := by norm_num
    rw [hval, Nat.ceil_natCast]
    norm_num
  have hr : shadowMedianRounds (10 ^ 6) (1 / 100) = 157 := by
    rw [shadowMedianRounds_eq]
    have hlog_pos : 0 < Real.log (9 / 8) := log_nine_eighths_pos
    have harg : (((10 ^ 6 : ℕ) : ℝ) / (1 / 100 : ℝ)) = (10 : ℝ) ^ 8 := by norm_num
    rw [harg]
    have hlow : (156 : ℝ) < Real.log ((10 : ℝ) ^ 8) / Real.log (9 / 8) := by
      rw [lt_div_iff₀ hlog_pos]
      have hpow : (156 : ℝ) * Real.log (9 / 8) = Real.log ((9 / 8 : ℝ) ^ (156 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      rw [hpow]
      exact Real.log_lt_log (pow_pos (by norm_num) _) (by norm_num)
    have hhigh : Real.log ((10 : ℝ) ^ 8) / Real.log (9 / 8) ≤ (157 : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have hpow : (157 : ℝ) * Real.log (9 / 8) = Real.log ((9 / 8 : ℝ) ^ (157 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      rw [hpow]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hceil : ⌈Real.log ((10 : ℝ) ^ 8) / Real.log (9 / 8)⌉₊ = 157 := by
      rw [Nat.ceil_eq_iff (by norm_num : 157 ≠ 0)]
      exact ⟨by simpa using hlow, hhigh⟩
    rw [hceil]
    norm_num
  refine ⟨hK, hr, ?_⟩
  rw [hK, hr]

/-- Concrete simultaneous sample-complexity witness at `M = 10^6`, `k = 3`, `ε = 1 / 20`,
`δ = 1 / 100`: `r = 157` (`314` groups) and `K = 32400` (`10,173,600` total copies) suffice
simultaneously for any `10^6` unbiased estimators with variance at most `3^3 = 27`. -/
theorem hkp_pauli_witness_million {α : Type*} [Fintype α] (p : PMF α)
    (g : Fin (10 ^ 6) → α → ℝ) (μ : Fin (10 ^ 6) → ℝ)
    (hunbiased : ∀ m : Fin (10 ^ 6), pmfExpect p (g m) = μ m)
    (hvar : ∀ m : Fin (10 ^ 6), pmfVar p (g m) ≤ (3 : ℝ) ^ 3) :
    ((medianOfMeansPMF p 157 32400).toOuterMeasure
      {ω | ∃ m : Fin (10 ^ 6), (1 / 20 : ℝ) < |medianOfMeans (g m) ω - μ m|}).toReal ≤
      1 / 100 := by
  have ⟨_, hr, _⟩ := hkp_pauli_witness_params
  have hprob :=
    pmf_medianOfMeans_simultaneous_le p g (r := 157) (K := 32400) (by omega)
      (by norm_num : (0 : ℝ) < 1 / 20) hvar (by norm_num)
  have hbound : ((10 ^ 6 : ℕ) : ℝ) * (8 / 9 : ℝ) ^ 157 ≤ 1 / 100 := by
    have h := mul_eight_ninths_pow_shadowMedianRounds_le (M := 10 ^ 6)
      (δ := (1 / 100 : ℝ)) (by norm_num)
    rwa [hr] at h
  have hfin : Fintype.card (Fin (10 ^ 6)) = 10 ^ 6 := Fintype.card_fin _
  calc
    ((medianOfMeansPMF p 157 32400).toOuterMeasure
        {ω | ∃ m : Fin (10 ^ 6), (1 / 20 : ℝ) < |medianOfMeans (g m) ω - μ m|}).toReal
        ≤ (Fintype.card (Fin (10 ^ 6)) : ℝ) * (8 / 9) ^ 157 := by
          simpa only [hunbiased] using hprob
    _ ≤ 1 / 100 := by
          rw [hfin]
          exact hbound

end MedianOfMeans

/-! ### End-to-End Quantum Simultaneous Sample-Complexity Guarantees -/

/-- **Simultaneous Classical Shadow Sample Complexity (Pauli Observables)**
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]):
for any `ι`-qubit quantum state `ρ` and any `M` weight-`≤ k` Pauli observables `w`, randomized
Pauli classical shadows (`shadowPMF ρ hρ`) with median-of-means estimation simultaneously estimate
all `M` expectation values `tr(P_{w m} ρ).re` to additive error `≤ ε` with failure probability
`≤ δ` using at most `84 * 3 ^ k * log(M / δ) / ε ^ 2` copies of `ρ`, independent of the qubit
count `Fintype.card ι`. -/
theorem pauliShadow_sampleComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {M k : ℕ} (w : Fin M → (ι → Option PauliBasis))
    (hw : ∀ m : Fin M, pauliWeight (w m) ≤ k)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF (shadowPMF ρ hρ) r K).toOuterMeasure
        {ω | ∃ m : Fin M,
          ε < |medianOfMeans (pauliShadowEstimator (w m)) ω -
            (pauliWordMatrix (w m) * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤ 84 * (3 : ℝ) ^ k * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  refine hkp_pauli_sampleComplexity_mul (shadowPMF ρ hρ)
    (fun m => pauliShadowEstimator (w m)) (fun m => (pauliWordMatrix (w m) * ρ).trace.re)
    hε hε1 hδ hMδ (fun m => expect_pauliShadowEstimator ρ hρ (w m)) fun m => ?_
  exact le_trans (pauliShadow_var_le ρ hρ (w m))
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (hw m))

/-- **Simultaneous Classical Shadow Sample Complexity (`k`-Local Hermitian Observables)**
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]):
for any `ι`-qubit quantum state `ρ` and any `M` `k`-local Hermitian observables `O m` with
spectral norm `‖Matrix.toEuclideanCLM (𝕜 := ℂ) (O m)‖ ≤ B`, randomized Pauli classical shadows
with median-of-means estimation simultaneously estimate all `M` expectation values
`tr(O m * ρ).re` to additive error `≤ ε` with failure probability `≤ δ` using at most
`84 * (4 ^ k * B ^ 2) * log(M / δ) / ε ^ 2` copies of `ρ`, independent of `Fintype.card ι`. -/
theorem localShadow_sampleComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {M k : ℕ} (O : Fin M → Matrix (ι → Bool) (ι → Bool) ℂ)
    (hH : ∀ m : Fin M, (O m).IsHermitian) (hloc : ∀ m : Fin M, IsKLocal k (O m))
    {B ε δ : ℝ} (hB : ∀ m : Fin M, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (O m)‖ ≤ B)
    (hε : 0 < ε) (hεB : ε ≤ B) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ∃ (r K : ℕ), 1 ≤ r ∧ 1 ≤ K ∧
      ((medianOfMeansPMF (shadowPMF ρ hρ) r K).toOuterMeasure
        {ω | ∃ m : Fin M,
          ε < |medianOfMeans (shadowEstimator (O m)) ω - (O m * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * r * K : ℝ) ≤ 84 * ((4 : ℝ) ^ k * B ^ 2) * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  refine hkp_kLocal_sampleComplexity_mul (shadowPMF ρ hρ)
    (fun m => shadowEstimator (O m)) (fun m => (O m * ρ).trace.re)
    hε hεB hδ hMδ (fun m => expect_shadowEstimator ρ hρ (O m)) fun m => ?_
  have h1 := localShadow_var_le_min_opNorm_sq ρ hρ (O m) (hH m) (hloc m)
  have h2 :
      min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart (O m))‖ ^ 2)
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (O m)‖ ^ 2) ≤ B ^ 2 :=
    le_trans (min_le_right _ _) (pow_le_pow_left₀ (norm_nonneg _) (hB m) 2)
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) k))

/-- **Concrete Million-Observable Quantum Witness (`M = 10^6, k = 3, ε = 1/20, δ = 1/100`):**
for any `ι`-qubit quantum state `ρ` and any `10^6` Pauli observables of weight at most `3`,
`2 * 157 * 32400 = 10,173,600` classical shadow copies suffice for simultaneous additive accuracy
`1 / 20` with failure probability at most `1 / 100`. -/
theorem pauliShadow_sampleComplexity_million_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : Fin (10 ^ 6) → (ι → Option PauliBasis))
    (hw : ∀ m : Fin (10 ^ 6), pauliWeight (w m) ≤ 3) :
    ((medianOfMeansPMF (shadowPMF ρ hρ) 157 32400).toOuterMeasure
      {ω | ∃ m : Fin (10 ^ 6),
        (1 / 20 : ℝ) < |medianOfMeans (pauliShadowEstimator (w m)) ω -
          (pauliWordMatrix (w m) * ρ).trace.re|}).toReal ≤ 1 / 100 := by
  refine hkp_pauli_witness_million (shadowPMF ρ hρ)
    (fun m => pauliShadowEstimator (w m)) (fun m => (pauliWordMatrix (w m) * ρ).trace.re)
    (fun m => expect_pauliShadowEstimator ρ hρ (w m)) fun m => ?_
  exact le_trans (pauliShadow_var_le ρ hρ (w m))
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (hw m))

end

end Cslib.Quantum
