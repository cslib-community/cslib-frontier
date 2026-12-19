/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.ProgressBound
import CslibFrontier.Foundations.Quantum.TableRegister
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Query Quasi-Evenness and Flagship Bosonic Sampling Upper Bound

This module completes the second-quantization compressed-oracle engine of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026] by lifting
single-Kraus quasi-evenness preservation (`ProgressBound.lean`) to the full purified bosonic
oracle (Corollary 11.2), proving post-query concentration on the `(r, o)`-quasi-even condensate
subspace `QEC_{(r, o)}` (Theorem 11.1), and combining Lemma 9.1, Theorem 8.1, and Theorem 11.1
into the flagship sampling upper bound (Theorem 7.1 / `thm:big-upper-bound-thm`).

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_sandwichedBosonOracle`:
  the condensate-sandwiched bosonic oracle is a contraction (`NormBound 1`).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_qeGe_sandwichedBosonStep_qe`:
  single-query quasi-evenness preservation for `((U ⊗ 1) ⊗ 1) * sandwichedBosonOracle`
  ([BostanciHaferkampNirkheZhandry2026], Corollary 11.2).
* `conProj_toEuclideanLin_sandwichedPostQueryState`:
  condensate invariance `(1 ⊗ Con_r) |ψ_{R, r}⟩ = |ψ_{R, r}⟩`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.norm_compl_qecProj_postQuery_le`:
  post-query state overlap outside `QEC_{(r, o)}`
  ([BostanciHaferkampNirkheZhandry2026], Theorem 11.1).
* `Cslib.Quantum.CompressedOracle.SecondQuantization.expected_sample_distinct_prob_le`:
  expected probability over `(S, U) ~ Strong` that a `T`-query quantum algorithm outputs `v`
  distinct elements of `S` ([BostanciHaferkampNirkheZhandry2026], Theorem 7.1).

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 7 and 11
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Cslib.Quantum Cslib.Quantum.CompressedOracle
open scoped BigOperators ComplexOrder Kronecker InnerProductSpace

/-! ### Pauli algebra on the table register and block-diagonal bosonic step bounds -/

section BosonStepBounds

/-- Complement of a right Kronecker tensor with the identity: `1 - 1 ⊗ A = 1 ⊗ (1 - A)`. -/
theorem one_sub_one_kronecker {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Matrix β β ℂ) :
    (1 : Matrix (α × β) (α × β) ℂ) - (1 : Matrix α α ℂ) ⊗ₖ A =
      (1 : Matrix α α ℂ) ⊗ₖ (1 - A) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h : a₁ = a₂ <;> simp [Matrix.one_apply, kroneckerMap_apply, h]

/-- Pauli `Z_y` is Hermitian on `BitString n → Bool`. -/
theorem pauliZAt_isHermitian {n : ℕ} (y : BitString n) : (pauliZAt y).IsHermitian := by
  ext u₁ u₂; simp only [Matrix.conjTranspose_apply, pauliZAt, diagonal_apply]
  by_cases h : u₁ = u₂
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- Pauli `X_y` is Hermitian on `BitString n → Bool`. -/
theorem pauliXAt_isHermitian {n : ℕ} (y : BitString n) : (pauliXAt y).IsHermitian := by
  ext u₁ u₂; simp only [Matrix.conjTranspose_apply, pauliXAt, Matrix.of_apply]
  have hiff : (u₂ = Function.update u₁ y (!u₁ y)) ↔ (u₁ = Function.update u₂ y (!u₂ y)) := by
    constructor <;> intro h <;> subst h <;> ext z <;> by_cases hz : z = y <;> simp [hz]
  by_cases h : u₁ = Function.update u₂ y (!u₂ y)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

/-- Pauli `Z_y^2 = 1` on `BitString n → Bool`. -/
theorem pauliZAt_mul_self {n : ℕ} (y : BitString n) : pauliZAt y * pauliZAt y = 1 := by
  ext u₁ u₂; simp only [pauliZAt, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
  by_cases h : u₁ = u₂
  · subst h; cases u₁ y <;> simp
  · simp [h]

/-- Pauli `X_y^2 = 1` on `BitString n → Bool`. -/
theorem pauliXAt_mul_self {n : ℕ} (y : BitString n) : pauliXAt y * pauliXAt y = 1 := by
  ext u₁ u₂; simp only [Matrix.mul_apply, pauliXAt, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Function.update u₂ y (!u₂ y))]
  · have hinv :
        Function.update (Function.update u₂ y (!u₂ y)) y
          (!Function.update u₂ y (!u₂ y) y) = u₂ := by
      ext z; by_cases hz : z = y <;> simp [hz]
    rw [hinv, ite_eq_left rfl, mul_one]
  · intro u _ hu; simp [hu]
  · simp

/-- Pauli anticommutation `Z_y X_y + X_y Z_y = 0` on `BitString n → Bool`. -/
theorem pauliZAt_mul_pauliXAt_add {n : ℕ} (y : BitString n) :
    pauliZAt y * pauliXAt y + pauliXAt y * pauliZAt y = 0 := by
  ext u₁ u₂
  simp only [Matrix.add_apply, Matrix.zero_apply, pauliZAt, pauliXAt, diagonal_mul, mul_diagonal,
    Matrix.of_apply]
  by_cases h : u₁ = Function.update u₂ y (!u₂ y)
  · rw [ite_eq_left h, h, Function.update_self]; cases u₂ y <;> simp
  · simp [h]

/-- Explicit matrix entries of `(1 ⊗ Q_L) * bosonStepOp op0 op1 * (1 ⊗ Q_R)` showing its
block-diagonal structure over the algorithm register `((b₁, y₁), w₁) : (Bool × BitString n) × W`. -/
theorem bosonStepOp_sandwich_apply {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (op0 op1 : BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (Q_L Q_R : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (b₁ : Bool) (y₁ : BitString n) (w₁ : W) (a₂ : (Bool × BitString n) × W)
    (u₁ u₂ : BitString n → Bool) (s₁ s₂ : Sym (BitString n) ℓ) :
    (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
      bosonStepOp (W := W) op0 op1 *
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_R))
        ((((b₁, y₁), w₁), u₁), s₁) ((a₂, u₂), s₂) =
      if ((b₁, y₁), w₁) = a₂ then
        if b₁ then
          (pauliZAt y₁ ⊗ₖ (Q_L * op0 y₁ * Q_R) +
            pauliXAt y₁ ⊗ₖ (Q_L * op1 y₁ * Q_R)) (u₁, s₁) (u₂, s₂)
        else
          ((1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ (Q_L * Q_R))
            (u₁, s₁) (u₂, s₂)
      else 0 := by
  have hL (a : (Bool × BitString n) × W) (u : BitString n → Bool) (t₂ : Sym (BitString n) ℓ) :
      (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
        bosonStepOp (W := W) op0 op1) ((((b₁, y₁), w₁), u₁), s₁) ((a, u), t₂) =
      ∑ t₁ : Sym (BitString n) ℓ,
        Q_L s₁ t₁ * bosonStepOp (W := W) op0 op1 ((((b₁, y₁), w₁), u₁), t₁) ((a, u), t₂) := by
    rw [Matrix.mul_apply, sum_bosonPurified, Finset.sum_eq_single ((b₁, y₁), w₁)]
    · rw [Finset.sum_eq_single u₁]
      · refine Finset.sum_congr rfl fun t₁ _ => by simp [kroneckerMap_apply]
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu'.symm]
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [kroneckerMap_apply, ha'.symm]
    · simp
  rw [Matrix.mul_apply, sum_bosonPurified]
  simp_rw [hL]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single u₂]
    · simp only [kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, bosonStepOp,
        Matrix.of_apply, Matrix.add_apply]
      by_cases ha : ((b₁, y₁), w₁) = a₂
      · subst ha
        rw [ite_eq_left rfl]
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hu : u₁ = u₂
          · subst hu
            simp only [true_and, ite_true, one_mul, mul_ite, mul_one, mul_zero, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.sum_eq_single t₂]
            · simp
            · intro t₁ _ ht₁; simp [ht₁]
            · simp
          · simp [hu]
        · simp only [↓reduceIte, Matrix.mul_apply, Finset.sum_mul, mul_add, add_mul,
            Finset.sum_add_distrib]
          congr 1 <;>
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t₁ _ => by ring
      · rw [ite_eq_right ha]; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu']
    · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [kroneckerMap_apply, ha']
  · simp

/-- Block-diagonal operator-norm bound for `(1 ⊗ Q_L) * bosonStepOp op0 op1 * (1 ⊗ Q_R)` in terms of
its `b = false` and `b = true` branch bounds on `(BitString n → Bool) × Sym (BitString n) ℓ`. -/
theorem normBound_bosonStepOp_block {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (op0 op1 : BitString n → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    (Q_L Q_R : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)
    {c : ℝ} (hc : 0 ≤ c)
    (hfalse : NormBound (Q_L * Q_R) c)
    (htrue : ∀ y : BitString n,
      NormBound (pauliZAt y ⊗ₖ (Q_L * op0 y * Q_R) + pauliXAt y ⊗ₖ (Q_L * op1 y * Q_R)) c) :
    NormBound
      (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
        bosonStepOp (W := W) op0 op1 *
        ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_R)) c := by
  set M := ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_L) *
      bosonStepOp (W := W) op0 op1 *
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ Q_R)
  intro φ
  let slice (a : (Bool × BitString n) × W) :
      EuclideanSpace ℂ ((BitString n → Bool) × Sym (BitString n) ℓ) :=
    WithLp.toLp 2 fun us => φ.ofLp ((a, us.1), us.2)
  have hsq : ‖M.toEuclideanLin φ‖ ^ 2 ≤ (c * ‖φ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_bosonPurified,
      sum_bosonPurified, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨⟨b, y⟩, w⟩ _ => ?_
    let Ba : Matrix ((BitString n → Bool) × Sym (BitString n) ℓ)
        ((BitString n → Bool) × Sym (BitString n) ℓ) ℂ :=
      if b then
        pauliZAt y ⊗ₖ (Q_L * op0 y * Q_R) + pauliXAt y ⊗ₖ (Q_L * op1 y * Q_R)
      else (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ (Q_L * Q_R)
    have hBa : NormBound Ba c := by
      dsimp only [Ba]
      split_ifs
      · exact htrue y
      · exact hfalse.one_kronecker
    have hslice_eq (u : BitString n → Bool) (s : Sym (BitString n) ℓ) :
        (M.toEuclideanLin φ).ofLp ((((b, y), w), u), s) =
          (Ba.toEuclideanLin (slice ((b, y), w))).ofLp (u, s) := by
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
      rw [sum_bosonPurified, Finset.sum_eq_single ((b, y), w), Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun s' _ => ?_
        dsimp only [M]
        rw [bosonStepOp_sandwich_apply, ite_eq_left rfl]
        dsimp only [Ba, slice, WithLp.ofLp_toLp]
        cases b <;> rfl
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          dsimp only [M]
          rw [bosonStepOp_sandwich_apply, ite_eq_right ha'.symm, zero_mul]
      · simp
    have hnorm_a := hBa.norm_sq_le (slice ((b, y), w))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at hnorm_a
    simpa only [hslice_eq, slice, WithLp.ofLp_toLp] using hnorm_a
  nlinarith [norm_nonneg (M.toEuclideanLin φ), mul_nonneg hc (norm_nonneg φ)]

/-- `sandwichedBosonOracle` is a contraction (`NormBound 1`) whenever `0 ≤ κ`. -/
theorem normBound_sandwichedBosonOracle {n ℓ R r : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ) :
    NormBound (sandwichedBosonOracle n ℓ (W := W) κ R r) 1 := by
  have h1 := normBound_bosonStepOp_block (W := W)
    (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true) 1 1 zero_le_one
    (by rw [Matrix.mul_one]; intro φ; simp)
    (fun y => by
      set W_R := conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R
      have hWpsd : W_R.PosSemidef := by
        have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
        rwa [(conProj_isHermitian n ℓ R).eq] at h
      set E0 := cfc (krausEigFn κ false) W_R
      set E1 := cfc (krausEigFn κ true) W_R
      have hE0_h : E0.IsHermitian := by
        rw [Matrix.IsHermitian, ← star_eq_conjTranspose,
          show E0 = cfc (krausEigFn κ false) W_R from rfl, ← cfc_star (krausEigFn κ false) W_R]
        rfl
      have hE1_h : E1.IsHermitian := by
        rw [Matrix.IsHermitian, ← star_eq_conjTranspose,
          show E1 = cfc (krausEigFn κ true) W_R from rfl, ← cfc_star (krausEigFn κ true) W_R]
        rfl
      have hcomm : E0 * E1 = E1 * E0 := by
        simp only [E0, E1, ← cfc_mul (krausEigFn κ false) (krausEigFn κ true) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _),
          ← cfc_mul (krausEigFn κ true) (krausEigFn κ false) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _)]
        exact cfc_congr fun x _ => mul_comm _ _
      have hsq_sum : E0 * E0 + E1 * E1 = 1 := by
        rw [← map_one (algebraMap ℝ (Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)),
          ← cfc_const (1 : ℝ) W_R (ha := hWpsd.isHermitian.isSelfAdjoint)]
        simp only [E0, E1, ← cfc_mul (krausEigFn κ false) (krausEigFn κ false) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _),
          ← cfc_mul (krausEigFn κ true) (krausEigFn κ true) W_R
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _)]
        rw [← cfc_add (f := fun x => krausEigFn κ false x * krausEigFn κ false x)
          (g := fun x => krausEigFn κ true x * krausEigFn κ true x) (a := W_R)
          (continuousOn_spectrum_matrix W_R _) (continuousOn_spectrum_matrix W_R _)]
        refine cfc_congr fun γ hγ => ?_
        have hγ_nn : 0 ≤ γ := by
          rw [hWpsd.isHermitian.spectrum_real_eq_range_eigenvalues] at hγ
          obtain ⟨i, rfl⟩ := hγ
          exact hWpsd.eigenvalues_nonneg i
        have hexp1 : Real.exp (-κ * γ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ hγ_nn])
        simp only [krausEigFn]
        rw [Real.mul_self_sqrt (mul_nonneg (Real.exp_pos _).le (by linarith))]
        ring
      set U := pauliZAt y ⊗ₖ E0 + pauliXAt y ⊗ₖ E1
      have hU_mem : U ∈ unitaryGroup _ ℂ := by
        rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
        have hUh : Uᴴ = U := by
          simp only [U, conjTranspose_add, conjTranspose_kronecker, (pauliZAt_isHermitian y).eq,
            (pauliXAt_isHermitian y).eq, hE0_h.eq, hE1_h.eq]
        rw [hUh]
        simp only [U, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
          pauliZAt_mul_self, pauliXAt_mul_self, hcomm]
        have hmid : (pauliXAt y * pauliZAt y) ⊗ₖ (E1 * E0) +
            (pauliZAt y * pauliXAt y) ⊗ₖ (E1 * E0) = 0 := by
          rw [← Matrix.add_kronecker, add_comm, pauliZAt_mul_pauliXAt_add, zero_kronecker]
        rw [add_assoc, ← add_assoc ((pauliXAt y * pauliZAt y) ⊗ₖ (E1 * E0)), hmid, zero_add,
          ← Matrix.kronecker_add, hsq_sum, one_kronecker_one]
      have hfac : pauliZAt y ⊗ₖ (1 * sandwichedKrausOp n ℓ κ R r false y * 1) +
            pauliXAt y ⊗ₖ (1 * sandwichedKrausOp n ℓ κ R r true y * 1) =
          ((1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ conProj n ℓ r) * U *
            ((1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ) ⊗ₖ conProj n ℓ r) := by
        simp only [Matrix.one_mul, Matrix.mul_one, sandwichedKrausOp, U, Matrix.mul_add,
          Matrix.add_mul, ← Matrix.mul_kronecker_mul, E0, E1, W_R]
      rw [hfac]
      simpa only [one_mul, mul_one] using
        (((normBound_conProj n ℓ r).one_kronecker).mul (normBound_of_mem_unitaryGroup hU_mem)).mul
          ((normBound_conProj n ℓ r).one_kronecker))
  simpa only [one_kronecker_one, Matrix.one_mul, Matrix.mul_one, sandwichedBosonOracle] using h1

/-- **Corollary 11.2 (`cor:QEboundO`)**: single-query quasi-evenness preservation for
`((U ⊗ 1) ⊗ 1) * sandwichedBosonOracle n ℓ κ R r`
([BostanciHaferkampNirkheZhandry2026], Corollary 11.2). -/
theorem normBound_qeGe_sandwichedBosonStep_qe {n ℓ R r o d : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (hℓ : 0 < ℓ) (hd : 1 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (U : Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ) (hU : NormBound U 1) :
    NormBound
      (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeGeProj n ℓ (o + d)) *
        (((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          sandwichedBosonOracle n ℓ κ R r) *
        ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeProj n ℓ o))
      ((32 * qecStepRate κ R ℓ) ^ d) := by
  have hcomm : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeGeProj n ℓ (o + d)) *
        ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
      ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        (1 ⊗ₖ qeGeProj n ℓ (o + d)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have hreassoc :
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeGeProj n ℓ (o + d)) *
        (((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          sandwichedBosonOracle n ℓ κ R r) *
        (1 ⊗ₖ qeProj n ℓ o) =
      ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        ((1 ⊗ₖ qeGeProj n ℓ (o + d)) * sandwichedBosonOracle n ℓ κ R r * (1 ⊗ₖ qeProj n ℓ o)) := by
    rw [← Matrix.mul_assoc _ ((U ⊗ₖ 1) ⊗ₖ 1), hcomm]
    simp only [Matrix.mul_assoc]
  rw [hreassoc]
  have hU_lift : NormBound ((U ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) 1 :=
    (hU.kronecker_one).kronecker_one
  have hstep := normBound_bosonStepOp_block (W := W)
    (sandwichedKrausOp n ℓ κ R r false) (sandwichedKrausOp n ℓ κ R r true)
    (qeGeProj n ℓ (o + d)) (qeProj n ℓ o) (c := (32 * qecStepRate κ R ℓ) ^ d)
    (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
    (by
      rw [qeGeProj_mul_qeProj_eq_zero n ℓ (o₁ := o + d) (o₂ := o) (by omega)]
      exact normBound_zero (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d))
    (fun y => by
      have h0 := (normBound_pauliZAt y).kronecker
        (normBound_qeGe_sandwichedKrausOp_qe (r := r) (o := o) hℓ hd hκ hsmall false y)
      have h1 := (normBound_pauliXAt y).kronecker
        (normBound_qeGe_sandwichedKrausOp_qe (r := r) (o := o) hℓ hd hκ hsmall true y)
      rw [one_mul] at h0 h1
      refine (h0.add h1).mono ?_
      have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
      have hmul : (2 : ℝ) * (16 * qecStepRate κ R ℓ) ^ d ≤ (32 * qecStepRate κ R ℓ) ^ d := by
        calc (2 : ℝ) * (16 * qecStepRate κ R ℓ) ^ d
            ≤ (2 : ℝ) ^ d * (16 * qecStepRate κ R ℓ) ^ d :=
              mul_le_mul_of_nonneg_right h2d
                (pow_nonneg (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) d)
          _ = (32 * qecStepRate κ R ℓ) ^ d := by rw [← mul_pow]; congr 1; ring
      linarith)
  simpa only [one_mul, sandwichedBosonOracle] using hU_lift.mul hstep

end BosonStepBounds

/-! ### Post-query QEC concentration (Theorem 11.1) and Flagship Theorem 7.1 -/

section SamplingUpperBound

/-- `runQueryAlg` equals a reversed `List.ofFn` matrix product applied to the initial state. -/
theorem runQueryAlg_eq_listProd {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (T : ℕ) (stepU : Fin T → Matrix α α ℂ) (O : Matrix α α ℂ) (ψ : EuclideanSpace ℂ α),
      runQueryAlg T stepU O ψ =
        (List.ofFn fun i : Fin T => stepU i.rev * O).prod.toEuclideanLin ψ
  | 0, _, _, ψ => by simp [runQueryAlg, Matrix.toLpLin_one]
  | t + 1, stepU, O, ψ => by
    rw [runQueryAlg, runQueryAlg_eq_listProd t (fun i => stepU i.castSucc) O ψ,
      ← toEuclideanLin_mul_apply, List.ofFn_succ, List.prod_cons, Fin.rev_zero]
    have hfn : (fun i : Fin t => stepU i.rev.castSucc * O) =
        fun i : Fin t => stepU i.succ.rev * O := funext fun i => by rw [Fin.rev_succ]
    rw [hfn]

/-- `bosonInitState` lies in the `0`-quasi-even subspace `QE_0`. -/
theorem qeProj_zero_toEuclideanLin_bosonInitState {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeProj n ℓ 0).toEuclideanLin
      (bosonInitState n ℓ ψ₀) = bosonInitState n ℓ ψ₀ := by
  simp only [bosonInitState, kronecker_toEuclideanLin_vecTensor, Matrix.toLpLin_one,
    LinearMap.id_apply]
  congr 1; ext s
  simp only [qeProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, ket_apply]
  by_cases hs : s = zeroModeSym n ℓ
  · subst hs
    have h0 : IsQuasiEven n ℓ 0 (zeroModeSym n ℓ) := by
      simp [IsQuasiEven, oddNonZeroCount_zeroModeSym]
    simp [h0]
  · simp [hs]

/-- `sandwichedPostQueryState` stays supported inside the `r`-condensate subspace `Con_r`. -/
theorem conProj_toEuclideanLin_sandwichedPostQueryState {n ℓ R r : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (κ : ℝ) :
    ∀ (T : ℕ)
      (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
      (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)),
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r).toEuclideanLin
        (sandwichedPostQueryState n ℓ κ R r T stepU ψ₀) =
        sandwichedPostQueryState n ℓ κ R r T stepU ψ₀
  | 0, _, ψ₀ => by
    simp only [sandwichedPostQueryState, runQueryAlg, bosonInitState,
      kronecker_toEuclideanLin_vecTensor, Matrix.toLpLin_one, LinearMap.id_apply]
    congr 1
    ext s
    simp only [conProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, ket_apply]
    by_cases hs : s = zeroModeSym n ℓ
    · subst hs
      have h0 : IsCondensate n ℓ r (zeroModeSym n ℓ) := by
        simp [IsCondensate, nonZeroOcc_zeroModeSym]
      simp [h0]
    · simp [hs]
  | t + 1, stepU, ψ₀ => by
    have ih := conProj_toEuclideanLin_sandwichedPostQueryState (n := n) (ℓ := ℓ) (R := R) (r := r)
      κ t (fun i => stepU i.castSucc) ψ₀
    simp only [sandwichedPostQueryState, runQueryAlg] at ih ⊢
    rw [← ih]
    simp only [← toEuclideanLin_mul_apply]
    refine congrArg (fun M => Matrix.toEuclideanLin M _) ?_
    have hcomm : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r) *
          ((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) =
        ((stepU (Fin.last t) ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
          (1 ⊗ₖ conProj n ℓ r) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc _ (((stepU (Fin.last t) ⊗ₖ 1) ⊗ₖ 1) * sandwichedBosonOracle n ℓ κ R r),
      ← Matrix.mul_assoc _ ((stepU (Fin.last t) ⊗ₖ 1) ⊗ₖ 1), hcomm, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc ((stepU (Fin.last t) ⊗ₖ 1) ⊗ₖ 1)]
    refine congrArg (((stepU (Fin.last t) ⊗ₖ
      (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
      (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) * ·) ?_
    rw [← Matrix.mul_assoc (1 ⊗ₖ conProj n ℓ r)]
    ext ⟨⟨⟨⟨b₁, y₁⟩, w₁⟩, u₁⟩, s₁⟩ ⟨⟨a₂, u₂⟩, s₂⟩
    dsimp only [sandwichedBosonOracle]
    rw [bosonStepOp_sandwich_apply, Matrix.mul_apply, sum_bosonPurified]
    have hmul_R :
        ∑ a : (Bool × BitString n) × W, ∑ u : BitString n → Bool, ∑ s : Sym (BitString n) ℓ,
          sandwichedBosonOracle n ℓ (W := W) κ R r ((((b₁, y₁), w₁), u₁), s₁) ((a, u), s) *
            (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
                (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r)
              ((a, u), s) ((a₂, u₂), s₂)) =
        sandwichedBosonOracle n ℓ (W := W) κ R r ((((b₁, y₁), w₁), u₁), s₁) ((a₂, u₂), s₂) *
          (if IsCondensate n ℓ r s₂ then 1 else 0) := by
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single s₂]
          · simp [kroneckerMap_apply, conProj]
          · intro s _ hs; simp [kroneckerMap_apply, conProj, hs]
          · simp
        · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [kroneckerMap_apply, hu]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [kroneckerMap_apply, ha]
      · simp
    dsimp only [sandwichedBosonOracle] at hmul_R
    rw [hmul_R]
    simp only [bosonStepOp, Matrix.of_apply, kroneckerMap_apply, Matrix.add_apply, Matrix.one_apply,
      sandwichedKrausOp, conProj, diagonal_mul, mul_diagonal]
    by_cases ha : ((b₁, y₁), w₁) = a₂
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte, diagonal_apply]
        by_cases hu : u₁ = u₂ <;> by_cases hs : s₁ = s₂ <;>
          by_cases hc : IsCondensate n ℓ r s₂ <;> simp [hu, hs, hc]
      · simp only [↓reduceIte]
        by_cases h1 : IsCondensate n ℓ r s₁ <;> by_cases h2 : IsCondensate n ℓ r s₂ <;>
          simp [h1, h2]
    · simp [ha]

/-- **Theorem 11.1 (`thm:main_progress_bound`)**: the post-query bosonic state `|ψ_PQ⟩` lies within
`ι + C(T + o, T - 1) * (32 * qecStepRate κ R ℓ)^{o + 1}` of the `(r, o)`-quasi-even condensate
subspace `QEC_{(r, o)}` ([BostanciHaferkampNirkheZhandry2026], Theorem 11.1). -/
theorem norm_compl_qecProj_postQuery_le {n ℓ T r R o : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (hT : 1 ≤ T) (hℓ : 0 < ℓ) {κ ι : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r)
    (hR : r + 2 * aKrausDeg 1 r (ι / (2 : ℝ) ^ ((n + 2) * T) / (4 * (T + 1 : ℝ))) ≤ R)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖(((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
        (1 - qecProj n ℓ r o)).toEuclideanLin (bosonPostQueryState n ℓ κ T stepU ψ₀))‖ ≤
      (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) * ‖ψ₀‖ := by
  set P := (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ (1 - qecProj n ℓ r o)
  set ψPQ := bosonPostQueryState n ℓ κ T stepU ψ₀
  set ψRr := sandwichedPostQueryState n ℓ κ R r T stepU ψ₀
  have hP_nb : NormBound P 1 := by
    have h1 : NormBound (1 - qecProj n ℓ r o) 1 := by
      have heq : 1 - qecProj n ℓ r o =
          diagonal fun s : Sym (BitString n) ℓ => if ¬IsQEC n ℓ r o s then (1 : ℂ) else 0 := by
        ext s t; simp only [Matrix.sub_apply, Matrix.one_apply, qecProj, diagonal_apply]
        by_cases hst : s = t
        · subst hst; by_cases hq : IsQEC n ℓ r o s <;> simp [hq]
        · simp [hst]
      rw [heq]; exact normBound_diagonal_ite _
    exact h1.one_kronecker
  have hterm1 : ‖P.toEuclideanLin (ψPQ - ψRr)‖ ≤ ι * ‖ψ₀‖ := by
    have h1 := hP_nb (ψPQ - ψRr)
    rw [one_mul] at h1
    exact h1.trans
      (norm_bosonPostQueryState_sub_sandwiched_le hκ0 hκ1 hι0 hι1 hr hR stepU hstepU ψ₀)
  have hterm2 : ‖P.toEuclideanLin ψRr‖ ≤
      (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1) * ‖ψ₀‖ := by
    have hcon : ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r).toEuclideanLin
        ψRr = ψRr :=
      conProj_toEuclideanLin_sandwichedPostQueryState (n := n) (ℓ := ℓ) (R := R) (r := r)
        κ T stepU ψ₀
    have hP_con : P * ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ conProj n ℓ r) =
        ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ (1 - qeProj n ℓ o)) *
          (1 ⊗ₖ conProj n ℓ r) := by
      simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      congr 1; ext s t
      simp only [Matrix.sub_mul, Matrix.one_mul, qecProj, qeProj, conProj, diagonal_mul_diagonal,
        Matrix.sub_apply, diagonal_apply, IsQEC]
      by_cases hst : s = t
      · subst hst
        by_cases hc : IsCondensate n ℓ r s <;> by_cases hq : IsQuasiEven n ℓ o s <;> simp [hc, hq]
      · simp [hst]
    have hP_eq : P.toEuclideanLin ψRr =
        (((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
            (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ
          (1 - qeProj n ℓ o)).toEuclideanLin ψRr) := by
      rw [← hcon, ← toEuclideanLin_mul_apply, hP_con, toEuclideanLin_mul_apply, hcon]
    rw [hP_eq]
    have hψRr_prod : ψRr =
        (List.ofFn fun i : Fin T =>
          ((stepU i.rev ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
            sandwichedBosonOracle n ℓ κ R r).prod.toEuclideanLin (bosonInitState n ℓ ψ₀) :=
      runQueryAlg_eq_listProd T _ _ _
    rw [hψRr_prod, ← qeProj_zero_toEuclideanLin_bosonInitState ψ₀, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply]
    have hsb := normBound_starsAndBars_progress
      (fun j => (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
          (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qeProj n ℓ j)
      (fun i j => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, qeProj_mul_qeProj])
      (fun i => (normBound_qeProj n ℓ i).one_kronecker)
      (fun i => by
        rw [one_sub_one_kronecker, one_sub_qeProj]
        exact (normBound_qeGeProj n ℓ _).one_kronecker)
      (ε := 32 * qecStepRate κ R ℓ)
      (mul_nonneg (by norm_num) (qecStepRate_nonneg κ R ℓ)) T hT
      (fun i => ((stepU i.rev ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        sandwichedBosonOracle n ℓ κ R r)
      (fun i => by
        simpa only [one_mul] using
          (((hstepU i.rev).kronecker_one).kronecker_one).mul
            (normBound_sandwichedBosonOracle (W := W) hκ0))
      (fun i a b => by
        rw [one_sub_one_kronecker, one_sub_qeProj, show a + b + 1 = a + (b + 1) by omega]
        exact normBound_qeGe_sandwichedBosonStep_qe hℓ (Nat.succ_pos b) hκ0 hsmall
          (stepU i.rev) (hstepU i.rev))
      o (bosonInitState n ℓ ψ₀)
    rw [one_sub_one_kronecker] at hsb
    have hnorm_init : ‖bosonInitState n ℓ ψ₀‖ = ‖ψ₀‖ := by
      simp only [bosonInitState, norm_vecTensor, norm_ket, mul_one]
    rw [hnorm_init] at hsb
    simpa only [Matrix.mul_assoc] using hsb
  have hsplit : P.toEuclideanLin ψPQ = P.toEuclideanLin (ψPQ - ψRr) + P.toEuclideanLin ψRr := by
    rw [map_sub, sub_add_cancel]
  rw [hsplit]
  calc ‖P.toEuclideanLin (ψPQ - ψRr) + P.toEuclideanLin ψRr‖
      ≤ ‖P.toEuclideanLin (ψPQ - ψRr)‖ + ‖P.toEuclideanLin ψRr‖ := norm_add_le _ _
    _ ≤ ι * ‖ψ₀‖ + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1) * ‖ψ₀‖ :=
        add_le_add hterm1 hterm2
    _ = _ := by ring

/-- The exact momentum-basis bosonic oracle `bosonOracle` is unitary, hence a contraction. -/
theorem normBound_bosonOracle {n ℓ : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ) :
    NormBound (bosonOracle n ℓ (W := W) κ) 1 := by
  rw [← bosonPurifyV1_conj_phaseV2_eq_bosonOracle hκ n ℓ]
  have hV := bosonPurifyV1_unitary hκ n ℓ (W := W)
  have hV_mem : bosonPurifyV1 n ℓ (W := W) κ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; exact hV.1
  have hVh_mem : (bosonPurifyV1 n ℓ (W := W) κ)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]; exact hV.2
  have hP_nb : NormBound (bosonPhaseV2 n ℓ (W := W)) 1 := by
    intro φ
    have hsq : ‖(bosonPhaseV2 n ℓ (W := W)).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ⟨⟨⟨⟨b, y⟩, w⟩, u⟩, s⟩ _ => ?_
      simp only [bosonPhaseV2, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
      split_ifs <;> simp
    nlinarith [norm_nonneg ((bosonPhaseV2 n ℓ (W := W)).toEuclideanLin φ), norm_nonneg φ]
  simpa only [one_mul] using
    ((normBound_of_mem_unitaryGroup hVh_mem).mul hP_nb).mul (normBound_of_mem_unitaryGroup hV_mem)

/-- Norm non-expansion of `bosonPostQueryState` under contraction step operators. -/
theorem norm_bosonPostQueryState_le {n ℓ T : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W)) :
    ‖bosonPostQueryState n ℓ κ T stepU ψ₀‖ ≤ ‖ψ₀‖ := by
  unfold bosonPostQueryState
  rw [runQueryAlg_eq_listProd]
  have hb := normBound_listProd_of_normBound_one
    (List.ofFn fun i : Fin T =>
      ((stepU i.rev ⊗ₖ (1 : Matrix (BitString n → Bool) (BitString n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ)) *
        bosonOracle n ℓ κ)
    (fun M hM => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
      simpa only [one_mul] using
        (((hstepU i.rev).kronecker_one).kronecker_one).mul (normBound_bosonOracle (W := W) hκ))
    (bosonInitState n ℓ ψ₀)
  simpa only [one_mul, bosonInitState, norm_vecTensor, norm_ket, mul_one] using hb

/-- The momentum-basis success projector `(1 ⊗ U_H) * succProj * (1 ⊗ U_H)` is Hermitian,
idempotent, and a contraction. -/
theorem momentumSuccProj_props {Alg : Type*} [Fintype Alg] [DecidableEq Alg] {n ℓ v : ℕ}
    (guesses : Alg → Fin v → BitString n) :
    let P := ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) * succProj n ℓ v guesses *
      ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ)
    P.IsHermitian ∧ P * P = P ∧ NormBound P 1 := by
  intro P
  have hH2 : ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) * (1 ⊗ₖ fockHadamard n ℓ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, fockHadamard_mul_self, one_kronecker_one]
  have hH_mem : ((1 : Matrix Alg Alg ℂ) ⊗ₖ fockHadamard n ℓ) ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      (fockHadamard_isHermitian n ℓ).eq, hH2]
  have hS_h : (succProj n ℓ v guesses).IsHermitian := by
    ext ⟨au₁, s₁⟩ ⟨au₂, s₂⟩
    simp only [Matrix.conjTranspose_apply, succProj, controlled_apply, diagonal_apply]
    by_cases h1 : au₁ = au₂
    · subst h1
      by_cases h2 : s₁ = s₂
      · subst h2; split_ifs <;> simp
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  have hS_idem : succProj n ℓ v guesses * succProj n ℓ v guesses = succProj n ℓ v guesses := by
    rw [succProj, controlled_mul_controlled]
    congr 1; funext au; simp only [diagonal_mul_diagonal]
    congr 1; funext s; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    simp only [P, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      (fockHadamard_isHermitian n ℓ).eq, hS_h.eq, Matrix.mul_assoc]
  · simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ fockHadamard n ℓ) (1 ⊗ₖ fockHadamard n ℓ), hH2, Matrix.one_mul,
      ← Matrix.mul_assoc (succProj n ℓ v guesses) (succProj n ℓ v guesses)
        (1 ⊗ₖ fockHadamard n ℓ), hS_idem]
  · have hS_nb : NormBound (succProj n ℓ v guesses) 1 :=
      normBound_controlled fun _ => normBound_diagonal_ite _
    simpa only [one_mul] using
      ((normBound_of_mem_unitaryGroup hH_mem).mul hS_nb).mul (normBound_of_mem_unitaryGroup hH_mem)

/-- Norm-squared quadratic-form identity for a Hermitian idempotent `P` and Hermitian `Q`:
`‖P (Q ψ)‖^2 = Re ⟪ψ, (Q * P * Q) ψ⟫`. -/
theorem norm_sq_proj_mul_hermitian {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Matrix α α ℂ} (hPh : P.IsHermitian) (hP2 : P * P = P) (hQh : Q.IsHermitian)
    (ψ : EuclideanSpace ℂ α) :
    ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 = (⟪ψ, (Q * P * Q).toEuclideanLin ψ⟫_ℂ).re := by
  have h1 : (⟪P.toEuclideanLin (Q.toEuclideanLin ψ),
      P.toEuclideanLin (Q.toEuclideanLin ψ)⟫_ℂ).re =
      ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [← h1]
  congr 1
  rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hPh.eq, hP2,
    inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    hQh.eq, Matrix.mul_assoc]

/-- **Theorem 7.1 (`thm:big-upper-bound-thm`, Flagship Layer-A Result)**:
for any `T`-query quantum algorithm (`T ≥ 1`) with contraction step operators `stepU`, initial
state `ψ₀`, and output extractor `guesses : ((Bool × BitString n) × W) → Fin v → BitString n`,
the expected probability over `(S, U) ~ Strong` of outputting `v` distinct elements of `S` is
bounded by the sum of the quasi-even condensate sampling term (Theorem 8.1) and the squared
post-query `QEC_{(r, o)}`-escape bound (Theorem 11.1)
([BostanciHaferkampNirkheZhandry2026], Theorem 7.1). -/
theorem expected_sample_distinct_prob_le {n ℓ v T r R o : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (hT : 1 ≤ T) (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓN : 4 * ℓ ≤ 2 ^ n) (hv : 1 ≤ v) (ho : 4 * o ≤ v)
    {κ ι : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (hsmall : κ * ((R + 1 : ℕ) : ℝ) ^ 4 / Real.sqrt (ℓ : ℝ) ≤ 1 / 2)
    (hr : sandwichInnerRad T (ι / (2 : ℝ) ^ ((n + 2) * T)) ≤ r)
    (hR : r + 2 * aKrausDeg 1 r (ι / (2 : ℝ) ^ ((n + 2) * T) / (4 * (T + 1 : ℝ))) ≤ R)
    (stepU : Fin T → Matrix ((Bool × BitString n) × W) ((Bool × BitString n) × W) ℂ)
    (hstepU : ∀ t : Fin T, NormBound (stepU t) 1)
    (ψ₀ : EuclideanSpace ℂ ((Bool × BitString n) × W))
    (guesses : (Bool × BitString n) × W → Fin v → BitString n) :
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        strongWeight κ n ℓ s u *
          ‖(succProjAt s guesses).toEuclideanLin
            (runQueryAlg T stepU (classicalPhaseOracle u) ψ₀)‖ ^ 2 ≤
      (4 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
            Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v +
        2 * (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) ^ 2) *
      ‖ψ₀‖ ^ 2 := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hrℓ
  rw [expected_succ_prob_eq_norm_sq hκ0 stepU ψ₀ guesses]
  set P := ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ) *
      succProj n ℓ v (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1) *
      ((1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
        (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ fockHadamard n ℓ)
  set Q := (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ qecProj n ℓ r o
  set ψ := bosonPostQueryState n ℓ κ T stepU ψ₀
  obtain ⟨hP_herm, hP_idem, hP_nb⟩ := momentumSuccProj_props (n := n) (ℓ := ℓ)
    (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, conjTranspose_one,
      (qecProj_isHermitian n ℓ r o).eq]
  have hψ_le : ‖ψ‖ ≤ ‖ψ₀‖ := norm_bosonPostQueryState_le hκ0 stepU hstepU ψ₀
  set B : ℝ := 2 * (2 * (v : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt (ℓ : ℝ) /
    Real.sqrt (Real.sqrt ((2 : ℝ) ^ n))) ^ v
  have hPQ_sq : ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 ≤ B * ‖ψ₀‖ ^ 2 := by
    rw [norm_sq_proj_mul_hermitian hP_herm hP_idem hQ_herm ψ]
    have hqpq := normBound_qec_succProj
      (fun au : ((Bool × BitString n) × W) × (BitString n → Bool) => guesses au.1)
      hr1 hrℓ hℓN hv ho ψ
    calc (⟪ψ, (Q * P * Q).toEuclideanLin ψ⟫_ℂ).re
        ≤ ‖⟪ψ, (Q * P * Q).toEuclideanLin ψ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖(Q * P * Q).toEuclideanLin ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (B * ‖ψ‖) := mul_le_mul_of_nonneg_left hqpq (norm_nonneg _)
      _ = B * ‖ψ‖ ^ 2 := by ring
      _ ≤ B * ‖ψ₀‖ ^ 2 := by gcongr
  set Qcompl := (1 : Matrix (((Bool × BitString n) × W) × (BitString n → Bool))
      (((Bool × BitString n) × W) × (BitString n → Bool)) ℂ) ⊗ₖ (1 - qecProj n ℓ r o)
  have hQcompl_eq : (1 : Matrix _ _ ℂ) - Q = Qcompl := one_sub_one_kronecker (qecProj n ℓ r o)
  have hcompl_le : ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ ≤
      (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) * ‖ψ₀‖ := by
    have h1 := hP_nb (Qcompl.toEuclideanLin ψ)
    rw [one_mul] at h1
    exact h1.trans (norm_compl_qecProj_postQuery_le hT hℓ hκ0 hκ1 hι0 hι1 hsmall hr hR stepU
      hstepU ψ₀)
  have hsplit : P.toEuclideanLin ψ =
      P.toEuclideanLin (Q.toEuclideanLin ψ) + P.toEuclideanLin (Qcompl.toEuclideanLin ψ) := by
    rw [← hQcompl_eq, ← map_add, ← LinearMap.add_apply, ← map_add, add_sub_cancel,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have htri : ‖P.toEuclideanLin ψ‖ ≤
      ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ + ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have hsq_tri : ‖P.toEuclideanLin ψ‖ ^ 2 ≤
      2 * ‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ ^ 2 +
        2 * ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ ^ 2 := by
    have h1 : ‖P.toEuclideanLin ψ‖ ^ 2 ≤
        (‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ +
          ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖P.toEuclideanLin (Q.toEuclideanLin ψ)‖ -
      ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖)]
  have hcompl_sq : ‖P.toEuclideanLin (Qcompl.toEuclideanLin ψ)‖ ^ 2 ≤
      ((ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1)) * ‖ψ₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcompl_le 2
  nlinarith [mul_pow (ι + (Nat.choose (T + o) (T - 1) : ℝ) * (32 * qecStepRate κ R ℓ) ^ (o + 1))
    ‖ψ₀‖ 2]

end SamplingUpperBound

end Cslib.Quantum.CompressedOracle.SecondQuantization
