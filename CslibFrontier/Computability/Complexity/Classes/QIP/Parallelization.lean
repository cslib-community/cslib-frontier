/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic

/-!
# Single-Instance Finite-Dimensional QIP Round Reduction

Single-instance finite-dimensional step toward uniform `QIP(3) = QIP` (#12378); this module does
not prove the uniform complexity-class parallelization theorem of [KitaevWatrous2000] Theorem 4 or
[Watrous2008] Theorem 12 over `UniformInteractiveVerifier` / `Cslib.Complexity.QIP`.

For an arbitrary fixed finite-dimensional `m`-message verifier (`1 ≤ m`) with arbitrary unitaries
(no gate set, circuit-size bound, or uniformity), iterated round halving produces a `3`-message
finite-dimensional verifier preserving perfect completeness `1` and bounding soundness
`s` by `1 - (1 - s) / m²`.

## Main definitions

* `Cslib.Quantum.halveMessages`: message count `2 * ((m / 2 + 1) / 2) + 1` after one halving step.
* `Cslib.Quantum.HalveVReg`, `Cslib.Quantum.HalveMReg`: verifier and message registers of the
  halved protocol.
* `Cslib.Quantum.halveVerifier`: single-instance finite-dimensional round-halving step for
  `4 ≤ m`.
* `Cslib.Quantum.CompressedVReg`, `Cslib.Quantum.CompressedMReg`: verifier and message registers
  of the `3`-message compressed protocol.
* `Cslib.Quantum.compressToThreeVerifier`: single-instance finite-dimensional iterated
  round-halving verifier compressing `m` messages (`1 ≤ m`) to `3` messages.

## Main results

* `Cslib.Quantum.halveVerifier_completeness`, `Cslib.Quantum.halveVerifier_soundness`:
  completeness `(1 + c) / 2` and soundness `(1 + √s) / 2` for one finite-dimensional halving step.
* `Cslib.Quantum.kitaevWatrous_m_to_three`: single-instance finite-dimensional `m`-to-`3`
  round-reduction step toward uniform `QIP(3) = QIP` (#12378), preserving perfect completeness `1`
  and bounding soundness by `1 - (1 - s) / m²`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace

/-! ### Elementary Cauchy–Schwarz projection overlap bound -/

section OverlapBound

/-- Elementary Cauchy–Schwarz bound for the Kitaev–Watrous soundness analysis:
for unit vectors `x, y ∈ ℂ^ι` and an accepting set `S` with `measureProb y S ≤ s`,
the average of `‖⟪y, x⟫_ℂ‖²` and `measureProb x S` is at most `(1 + √s) / 2`. -/
private theorem half_add_measureProb_le_one_add_sqrt_div_two
    {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (S : Finset ι) {s : ℝ} (hS : measureProb y S ≤ s) :
    (‖⟪y, x⟫_ℂ‖ ^ 2 + measureProb x S) / 2 ≤ (1 + Real.sqrt s) / 2 := by
  classical
  set p₁ := measureProb x S
  set q := measureProb y S
  have hp₁0 : 0 ≤ p₁ := measureProb_nonneg x S
  have hp₁1 : p₁ ≤ 1 := by
    have h := measureProb_le_measureProb_univ x S
    rw [measureProb_univ, hx, one_pow] at h
    exact h
  have hq0 : 0 ≤ q := measureProb_nonneg y S
  have hq1 : q ≤ 1 := by
    have h := measureProb_le_measureProb_univ y S
    rw [measureProb_univ, hy, one_pow] at h
    exact h
  have hcs (T : Finset ι) :
      ∑ i ∈ T, ‖y.ofLp i‖ * ‖x.ofLp i‖ ≤
        Real.sqrt (measureProb y T) * Real.sqrt (measureProb x T) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => ‖y.ofLp i‖) (fun i => ‖x.ofLp i‖)
    have hrhs : (∑ i ∈ T, ‖y.ofLp i‖ ^ 2) * (∑ i ∈ T, ‖x.ofLp i‖ ^ 2) =
        (Real.sqrt (measureProb y T) * Real.sqrt (measureProb x T)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (measureProb_nonneg y T), Real.sq_sqrt (measureProb_nonneg x T)]
      rfl
    rw [hrhs] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hnorm_le : ‖⟪y, x⟫_ℂ‖ ≤
      Real.sqrt q * Real.sqrt p₁ + Real.sqrt (1 - q) * Real.sqrt (1 - p₁) := by
    have hinner : ⟪y, x⟫_ℂ =
        (∑ i ∈ S, ⟪y.ofLp i, x.ofLp i⟫_ℂ) + ∑ i ∈ Sᶜ, ⟪y.ofLp i, x.ofLp i⟫_ℂ := by
      rw [PiLp.inner_apply, sum_add_sum_compl]
    have htri : ‖⟪y, x⟫_ℂ‖ ≤
        (∑ i ∈ S, ‖y.ofLp i‖ * ‖x.ofLp i‖) + ∑ i ∈ Sᶜ, ‖y.ofLp i‖ * ‖x.ofLp i‖ := by
      rw [hinner]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le S _).trans (sum_le_sum fun i _ => ?_)
        simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm, le_refl]
      · refine (norm_sum_le Sᶜ _).trans (sum_le_sum fun i _ => ?_)
        simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm, le_refl]
    have hcompl_y : measureProb y Sᶜ = 1 - q := by
      rw [measureProb_compl, hy, one_pow]
    have hcompl_x : measureProb x Sᶜ = 1 - p₁ := by
      rw [measureProb_compl, hx, one_pow]
    calc ‖⟪y, x⟫_ℂ‖
        ≤ (∑ i ∈ S, ‖y.ofLp i‖ * ‖x.ofLp i‖) + ∑ i ∈ Sᶜ, ‖y.ofLp i‖ * ‖x.ofLp i‖ := htri
      _ ≤ Real.sqrt q * Real.sqrt p₁ +
            Real.sqrt (measureProb y Sᶜ) * Real.sqrt (measureProb x Sᶜ) :=
          add_le_add (hcs S) (hcs Sᶜ)
      _ = Real.sqrt q * Real.sqrt p₁ + Real.sqrt (1 - q) * Real.sqrt (1 - p₁) := by
          rw [hcompl_y, hcompl_x]
  have hsq_inner : ‖⟪y, x⟫_ℂ‖ ^ 2 ≤
      (Real.sqrt q * Real.sqrt p₁ + Real.sqrt (1 - q) * Real.sqrt (1 - p₁)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  set A := q * (2 * p₁ - 1) + 2 * Real.sqrt (q * (1 - q)) * Real.sqrt (p₁ * (1 - p₁))
  have hexpand :
      (Real.sqrt q * Real.sqrt p₁ + Real.sqrt (1 - q) * Real.sqrt (1 - p₁)) ^ 2 + p₁ =
        1 + A := by
    have hq_sub : 0 ≤ 1 - q := by linarith
    have hp_sub : 0 ≤ 1 - p₁ := by linarith
    have hsq1 : (Real.sqrt q * Real.sqrt p₁) ^ 2 = q * p₁ := by
      rw [mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hp₁0]
    have hsq2 : (Real.sqrt (1 - q) * Real.sqrt (1 - p₁)) ^ 2 = (1 - q) * (1 - p₁) := by
      rw [mul_pow, Real.sq_sqrt hq_sub, Real.sq_sqrt hp_sub]
    have hcross :
        Real.sqrt q * Real.sqrt p₁ * (Real.sqrt (1 - q) * Real.sqrt (1 - p₁)) =
          Real.sqrt (q * (1 - q)) * Real.sqrt (p₁ * (1 - p₁)) := by
      rw [Real.sqrt_mul hq0, Real.sqrt_mul hp₁0]
      ring
    calc (Real.sqrt q * Real.sqrt p₁ + Real.sqrt (1 - q) * Real.sqrt (1 - p₁)) ^ 2 + p₁
        = (Real.sqrt q * Real.sqrt p₁) ^ 2 + (Real.sqrt (1 - q) * Real.sqrt (1 - p₁)) ^ 2 +
            2 * (Real.sqrt q * Real.sqrt p₁ * (Real.sqrt (1 - q) * Real.sqrt (1 - p₁))) + p₁ := by
          ring
      _ = q * p₁ + (1 - q) * (1 - p₁) +
            2 * (Real.sqrt (q * (1 - q)) * Real.sqrt (p₁ * (1 - p₁))) + p₁ := by
          rw [hsq1, hsq2, hcross]
      _ = 1 + A := by simp only [A]; ring
  have hA_sq : A ^ 2 ≤ q := by
    have hq_prod : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
    have hp_prod : 0 ≤ p₁ * (1 - p₁) := mul_nonneg hp₁0 (by linarith)
    have hdiff : q - A ^ 2 =
        (Real.sqrt (q * (1 - q)) * (2 * p₁ - 1) - 2 * q * Real.sqrt (p₁ * (1 - p₁))) ^ 2 := by
      set sq := Real.sqrt (q * (1 - q))
      set sp := Real.sqrt (p₁ * (1 - p₁))
      have h1 : sq ^ 2 = q * (1 - q) := Real.sq_sqrt hq_prod
      have h2 : sp ^ 2 = p₁ * (1 - p₁) := Real.sq_sqrt hp_prod
      dsimp only [A]
      change q - (q * (2 * p₁ - 1) + 2 * sq * sp) ^ 2 = (sq * (2 * p₁ - 1) - 2 * q * sp) ^ 2
      ring_nf
      rw [h1, h2]
      ring
    have hnn := sq_nonneg
      (Real.sqrt (q * (1 - q)) * (2 * p₁ - 1) - 2 * q * Real.sqrt (p₁ * (1 - p₁)))
    linarith only [hdiff, hnn]
  have hA_le : A ≤ Real.sqrt q := by
    have hsq : A ^ 2 ≤ Real.sqrt q ^ 2 := by rw [Real.sq_sqrt hq0]; exact hA_sq
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg q)
  have hsqrt_le : Real.sqrt q ≤ Real.sqrt s := Real.sqrt_le_sqrt hS
  linarith

/-- Linearization `(1 + √s) / 2 ≤ 1 - (1 - s) / 4` for `0 ≤ s`. -/
private theorem one_add_sqrt_div_two_le_one_sub_div_four {s : ℝ} (hs0 : 0 ≤ s) :
    (1 + Real.sqrt s) / 2 ≤ 1 - (1 - s) / 4 := by
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hnn : 0 ≤ (1 - Real.sqrt s) ^ 2 := sq_nonneg _
  have hexp : (1 - Real.sqrt s) ^ 2 = 1 - 2 * Real.sqrt s + s := by
    rw [sub_sq, one_pow, mul_one, hsq]
  linarith only [hnn, hexp]

end OverlapBound

/-! ### Unitary building blocks -/

section UnitaryHelpers

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

/-- Permutation unitary associated with a bijection `σ : ι ≃ ι`, sending `|x⟩ ↦ |σ x⟩`. -/
private noncomputable def permUnitary (σ : ι ≃ ι) : unitaryGroup ι ℂ :=
  ⟨Matrix.of fun i j => if i = σ j then 1 else 0, by
    rw [mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    calc ∑ k : ι, star (if k = σ i then (1 : ℂ) else 0) * (if k = σ j then 1 else 0)
        = ∑ k : ι, if k = σ i then (if k = σ j then (1 : ℂ) else 0) else 0 := by
          refine sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
      _ = if σ i = σ j then 1 else 0 := by simp
      _ = if i = j then 1 else 0 := by simp [σ.injective.eq_iff]⟩

@[simp] private theorem unitaryEquiv_permUnitary_apply (σ : ι ≃ ι) (ψ : EuclideanSpace ℂ ι)
    (i : ι) :
    (unitaryEquiv (permUnitary σ) ψ).ofLp i = ψ.ofLp (σ.symm i) := by
  simp only [unitaryEquiv_apply, permUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    have hne : i ≠ σ j := fun h => hj (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- Block-diagonal unitary on `Bool × ι` controlled on the `Bool` register: applies `U0` on
`false` and `U1` on `true`. -/
private noncomputable def boolCtrlUnitary (U0 U1 : unitaryGroup ι ℂ) :
    unitaryGroup (Bool × ι) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.fst = q.fst then
        if p.fst then (U1 : Matrix ι ι ℂ) p.snd q.snd else (U0 : Matrix ι ι ℂ) p.snd q.snd
      else 0, by
    rw [mem_unitaryGroup_iff']
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    by_cases hb : b₁ = b₂
    · subst hb
      cases b₁
      · have hU0 := congrFun (congrFun (mem_unitaryGroup_iff'.mp U0.property) i₁) i₂
        simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
          Matrix.one_apply, Complex.star_def] at hU0
        simpa [conjTranspose_apply, Complex.star_def] using hU0
      · have hU1 := congrFun (congrFun (mem_unitaryGroup_iff'.mp U1.property) i₁) i₂
        simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
          Matrix.one_apply, Complex.star_def] at hU1
        simpa [conjTranspose_apply, Complex.star_def] using hU1
    · cases b₁ <;> cases b₂ <;> simp at hb ⊢⟩

private theorem unitaryEquiv_boolCtrlUnitary_apply (U0 U1 : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ (Bool × ι)) (b : Bool) (i : ι) :
    (unitaryEquiv (boolCtrlUnitary U0 U1) ψ).ofLp (b, i) =
      (unitaryEquiv (if b then U1 else U0) (WithLp.toLp 2 fun j => ψ.ofLp (b, j))).ofLp i := by
  simp only [unitaryEquiv_apply, boolCtrlUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type]
  cases b <;> simp

/-- Single-qubit Hadamard gate on `Bool`. -/
private noncomputable def hadamardBool : unitaryGroup Bool ℂ :=
  ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

private theorem unitaryEquiv_hadamardBool_apply (ψ : EuclideanSpace ℂ Bool) (b : Bool) :
    (unitaryEquiv hadamardBool ψ).ofLp b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp false + (if b then -1 else 1) * ψ.ofLp true) := by
  simp only [unitaryEquiv_apply, hadamardBool, Gate.hadamardMatrix, Matrix.mulVec, dotProduct,
    Fintype.sum_bool]
  cases b <;> simp <;> ring

private theorem permUnitary_mul_apply (σ : ι ≃ ι) (U : unitaryGroup ι ℂ) (y x : ι) :
    ((permUnitary σ * U : unitaryGroup ι ℂ) : Matrix ι ι ℂ) y x =
      (U : Matrix ι ι ℂ) (σ.symm y) x := by
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (σ.symm y)]
  · simp [permUnitary]
  · intro k _ hk
    have hne : y ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [permUnitary, hne]
  · intro h; exact absurd (mem_univ _) h

/-- For any basis state `|p0⟩` and unit vector `ξ`, there exists a unitary mapping `|p0⟩` to `ξ`. -/
private theorem exists_unitary_ket_eq (p0 : κ) {ξ : EuclideanSpace ℂ κ} (hξ : ‖ξ‖ = 1) :
    ∃ U : unitaryGroup κ ℂ, unitaryEquiv U (ket p0) = ξ := by
  have hinner : ∀ _ _ : Unit, ⟪ket p0, ket p0⟫_ℂ = ⟪ξ, ξ⟫_ℂ := fun _ _ => by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_ket, hξ]
  obtain ⟨U, hU⟩ := exists_unitary_of_inner_eq (fun _ : Unit => ket p0) (fun _ : Unit => ξ) hinner
  exact ⟨U, hU ()⟩

/-- A unitary of the form `I ⊗ U` preserves measurement probabilities on the first register. -/
private theorem measureProb_kronUnitary_one_left (U : unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (S : Finset ι) :
    measureProb (unitaryEquiv (kronUnitary (1 : unitaryGroup ι ℂ) U) ψ)
        (univ.filter fun p => p.fst ∈ S) =
      measureProb ψ (univ.filter fun p => p.fst ∈ S) := by
  have hslice (i : ι) :
      (WithLp.toLp 2 fun k => (unitaryEquiv (kronUnitary (1 : unitaryGroup ι ℂ) U) ψ).ofLp (i, k) :
          EuclideanSpace ℂ κ) =
        unitaryEquiv U (WithLp.toLp 2 fun k => ψ.ofLp (i, k)) := by
    ext k
    simp only [unitaryEquiv_apply, kronUnitary_coe, OneMemClass.coe_one, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ, ite_true]
  have hsum (φ : EuclideanSpace ℂ (ι × κ)) :
      measureProb φ (univ.filter fun p => p.fst ∈ S) =
        ∑ i ∈ S, ‖(WithLp.toLp 2 fun k => φ.ofLp (i, k) : EuclideanSpace ℂ κ)‖ ^ 2 := by
    unfold measureProb
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsplit : ∑ i : ι, ∑ k : κ, (if i ∈ S then ‖φ.ofLp (i, k)‖ ^ 2 else 0) =
        ∑ i : ι, if i ∈ S then ∑ k : κ, ‖φ.ofLp (i, k)‖ ^ 2 else 0 :=
      sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hsplit, ← Finset.sum_filter, show univ.filter (fun i => i ∈ S) = S by ext i; simp]
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [hsum, hsum]
  refine sum_congr rfl fun i _ => ?_
  rw [hslice i, LinearIsometryEquiv.norm_map]

/-- Any prover unitary `unitaryRight U` acting on `M × P` preserves the verifier's acceptance
probability on `V`. -/
private theorem acceptProbVec_unitaryRight (acc : Finset ι) (U : unitaryGroup (κ × τ) ℂ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    acceptProbVec acc (unitaryEquiv (unitaryRight (ι := ι) U) ψ) = acceptProbVec acc ψ := by
  unfold acceptProbVec unitaryRight
  rw [unitaryEquiv_reindexUnitary]
  let e := (Equiv.prodAssoc ι κ τ).symm
  have hreindex (φ : EuclideanSpace ℂ (ι × (κ × τ))) :
      measureProb (reindexVec e φ) (univ.filter fun x => x.fst.fst ∈ acc) =
        measureProb φ (univ.filter fun p => p.fst ∈ acc) := by
    unfold measureProb
    refine Finset.sum_bij (fun x _ => e.symm x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact e.symm.injective h
    · intro y hy
      refine ⟨e y, ?_, e.symm_apply_apply y⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy
    · intro x _
      simp only [reindexVec_apply]
  rw [hreindex, measureProb_kronUnitary_one_left, ← hreindex,
    LinearIsometryEquiv.apply_symm_apply]

/-- Lifting `I_M ⊗ W` via `unitaryRight` equals `I_{V × M} ⊗ W`. -/
private theorem unitaryRight_kronUnitary_one (W : unitaryGroup τ ℂ) :
    unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W) =
      kronUnitary (1 : unitaryGroup (ι × κ) ℂ) W := by
  apply Subtype.ext
  ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
  simp only [unitaryRight, reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one,
    submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hv : v₁ = v₂ <;> by_cases hm : m₁ = m₂ <;> simp [hv, hm]

/-- A verifier unitary on `V × M` commutes with a private prover unitary on `P`. -/
private theorem unitaryLeft_mul_unitaryRight_one (U : unitaryGroup (ι × κ) ℂ)
    (W : unitaryGroup τ ℂ) :
    unitaryLeft (τ := τ) U * unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W) =
      unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W) * unitaryLeft (τ := τ) U := by
  rw [unitaryRight_kronUnitary_one, unitaryLeft, ← kronUnitary_mul, ← kronUnitary_mul,
    mul_one, one_mul, one_mul, mul_one]

/-- `unitaryRight (kronUnitary 1 W)` acts on `|v, m, p⟩` by applying `W` to the private register. -/
private theorem unitaryEquiv_unitaryRight_one_ket (v : ι) (m : κ) (p : τ) (W : unitaryGroup τ ℂ) :
    unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W))
        (ket ((v, m), p)) =
      prodState (ket (v, m)) (unitaryEquiv W (ket p)) := by
  rw [unitaryRight_kronUnitary_one, ← prodState_ket, unitaryEquiv_kronUnitary_prodState,
    unitaryEquiv_one]

private theorem unitaryEquiv_star_cancel (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (star U) (unitaryEquiv U ψ) = ψ := by
  rw [unitaryEquiv_star_eq_symm, LinearIsometryEquiv.symm_apply_apply]

private theorem unitaryEquiv_cancel_star (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv U (unitaryEquiv (star U) ψ) = ψ := by
  rw [unitaryEquiv_star_eq_symm, LinearIsometryEquiv.apply_symm_apply]

private theorem unitaryEquiv_unitaryRight_one_comm_left (U : unitaryGroup (ι × κ) ℂ)
    (W : unitaryGroup τ ℂ) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W))
        (unitaryEquiv (unitaryLeft (τ := τ) U) ψ) =
      unitaryEquiv (unitaryLeft (τ := τ) U)
        (unitaryEquiv (unitaryRight (ι := ι) (kronUnitary (1 : unitaryGroup κ ℂ) W)) ψ) := by
  rw [← unitaryEquiv_mul, ← unitaryLeft_mul_unitaryRight_one, unitaryEquiv_mul]

private theorem unitaryEquiv_kronUnitary_one_left_apply (U : unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (k : κ) :
    (unitaryEquiv (kronUnitary (1 : unitaryGroup ι ℂ) U) ψ).ofLp (i, k) =
      (unitaryEquiv U (WithLp.toLp 2 fun k' => ψ.ofLp (i, k'))).ofLp k := by
  simp only [unitaryEquiv_apply, kronUnitary_coe, OneMemClass.coe_one, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ, ite_true]

private theorem unitaryEquiv_kronUnitary_one_right_apply (U : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) (i : ι) (k : κ) :
    (unitaryEquiv (kronUnitary U (1 : unitaryGroup κ ℂ)) ψ).ofLp (i, k) =
      (unitaryEquiv U (WithLp.toLp 2 fun i' => ψ.ofLp (i', k))).ofLp i := by
  simp only [unitaryEquiv_apply, kronUnitary_coe, OneMemClass.coe_one, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]

private theorem unitaryEquiv_unitaryLeft_apply (U : unitaryGroup (ι × κ) ℂ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (vm : ι × κ) (p : τ) :
    (unitaryEquiv (unitaryLeft (τ := τ) U) ψ).ofLp (vm, p) =
      (unitaryEquiv U (WithLp.toLp 2 fun x => ψ.ofLp (x, p))).ofLp vm :=
  unitaryEquiv_kronUnitary_one_right_apply U ψ vm p

private theorem unitaryEquiv_unitaryLeft_permUnitary_apply (σ : (ι × κ) ≃ (ι × κ))
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (vm : ι × κ) (p : τ) :
    (unitaryEquiv (unitaryLeft (τ := τ) (permUnitary σ)) ψ).ofLp (vm, p) =
      ψ.ofLp (σ.symm vm, p) := by
  rw [unitaryEquiv_unitaryLeft_apply, unitaryEquiv_permUnitary_apply]

private theorem unitaryEquiv_unitaryRight_apply (U : unitaryGroup (κ × τ) ℂ)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) (v : ι) (m : κ) (p : τ) :
    (unitaryEquiv (unitaryRight (ι := ι) U) ψ).ofLp ((v, m), p) =
      (unitaryEquiv U (WithLp.toLp 2 fun x => ψ.ofLp ((v, x.fst), x.snd))).ofLp (m, p) := by
  rw [unitaryRight, unitaryEquiv_reindexUnitary]
  simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    unitaryEquiv_kronUnitary_one_left_apply]
  rfl

end UnitaryHelpers

/-! ### Kitaev–Watrous halving verifier -/

section HalvingVerifier

/-- Number of messages after one step of Kitaev–Watrous parallelization (`m ≥ 4`). -/
@[expose] def halveMessages (m : ℕ) : ℕ :=
  2 * ((m / 2 + 1) / 2) + 1

private theorem halveMessages_lt {m : ℕ} (hm : 4 ≤ m) : halveMessages m < m := by
  unfold halveMessages
  omega

private theorem halveMessages_ge_three {m : ℕ} (hm : 4 ≤ m) : 3 ≤ halveMessages m := by
  unfold halveMessages
  omega

private theorem halveMessages_mod_two (m : ℕ) : halveMessages m % 2 = 1 := by
  unfold halveMessages
  omega

private theorem halveMessages_div_two (m : ℕ) : halveMessages m / 2 = (m / 2 + 1) / 2 := by
  unfold halveMessages
  omega

/-- Verifier private register `(coin, ok, trash_b, v)` of the halved verifier. -/
@[expose] def HalveVReg (VReg : Type*) := Bool × Bool × Bool × VReg

/-- Message register `(msg_b, msg_v, msg_m)` of the halved verifier. -/
@[expose] def HalveMReg (VReg MReg : Type*) := Bool × VReg × MReg

instance instFintypeHalveVReg {VReg : Type*} [Fintype VReg] : Fintype (HalveVReg VReg) :=
  inferInstanceAs (Fintype (Bool × Bool × Bool × VReg))

instance instDecidableEqHalveVReg {VReg : Type*} [DecidableEq VReg] :
    DecidableEq (HalveVReg VReg) :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × VReg))

instance instFintypeHalveMReg {VReg MReg : Type*} [Fintype VReg] [Fintype MReg] :
    Fintype (HalveMReg VReg MReg) :=
  inferInstanceAs (Fintype (Bool × VReg × MReg))

instance instDecidableEqHalveMReg {VReg MReg : Type*} [DecidableEq VReg] [DecidableEq MReg] :
    DecidableEq (HalveMReg VReg MReg) :=
  inferInstanceAs (DecidableEq (Bool × VReg × MReg))

variable {m : ℕ} {VReg MReg PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Reindex `HalveVReg VReg × HalveMReg VReg MReg` to isolate `coin` on the left. -/
private def halveVMToCoin (VReg MReg : Type*) :
    HalveVReg VReg × HalveMReg VReg MReg ≃
      Bool × ((Bool × Bool × Bool × VReg) × (VReg × MReg)) where
  toFun := fun ((coin, ok, tb, v), (mb, mv, mm)) => (coin, ((ok, tb, mb, mv), (v, mm)))
  invFun := fun (coin, ((ok, tb, mb, mv), (v, mm))) => ((coin, ok, tb, v), (mb, mv, mm))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Swap `(trash_b, v)` with `(msg_b, msg_v)` inside `HalveVReg VReg × HalveMReg VReg MReg`. -/
private def halveSwapEquiv (VReg MReg : Type*) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg where
  toFun := fun ((coin, ok, tb, v), (mb, mv, mm)) => ((coin, ok, mb, mv), (tb, v, mm))
  invFun := fun ((coin, ok, tb, v), (mb, mv, mm)) => ((coin, ok, mb, mv), (tb, v, mm))
  left_inv _ := rfl
  right_inv _ := rfl

/-- XOR `coin` into `msg_b` inside `HalveVReg VReg × HalveMReg VReg MReg`. -/
private def halveXorCoinEquiv (VReg MReg : Type*) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg where
  toFun := fun ((coin, ok, tb, v), (mb, mv, mm)) => ((coin, ok, tb, v), (xor mb coin, mv, mm))
  invFun := fun ((coin, ok, tb, v), (mb, mv, mm)) => ((coin, ok, tb, v), (xor mb coin, mv, mm))
  left_inv := fun ((coin, _, _, _), (mb, _, _)) => by cases coin <;> cases mb <;> rfl
  right_inv := fun ((coin, _, _, _), (mb, _, _)) => by cases coin <;> cases mb <;> rfl

/-- Controlled on `coin = false`, XOR `(v = V.v0 ∧ (m % 2 = 0 → msg_m = V.m0))` into `ok`. -/
private def halveCheckInitEquiv (V : QIPVerifier m VReg MReg) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg where
  toFun := fun ((coin, ok, tb, v), (mb, mv, mm)) =>
    let cond : Bool := (!coin) && decide (v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
    ((coin, xor ok cond, tb, v), (mb, mv, mm))
  invFun := fun ((coin, ok, tb, v), (mb, mv, mm)) =>
    let cond : Bool := (!coin) && decide (v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
    ((coin, xor ok cond, tb, v), (mb, mv, mm))
  left_inv := fun ((coin, ok, _, v), (_, _, mm)) => by
    dsimp only
    cases ok <;> cases ((!coin) && decide (v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))) <;> rfl
  right_inv := fun ((coin, ok, _, v), (_, _, mm)) => by
    dsimp only
    cases ok <;> cases ((!coin) && decide (v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))) <;> rfl

/-- Controlled on `coin = true`, XOR `(v ∈ V.acc)` into `ok`. -/
private def halveCheckAccEquiv (V : QIPVerifier m VReg MReg) :
    HalveVReg VReg × HalveMReg VReg MReg ≃ HalveVReg VReg × HalveMReg VReg MReg where
  toFun := fun ((coin, ok, tb, v), (mb, mv, mm)) =>
    let cond : Bool := coin && decide (v ∈ V.acc)
    ((coin, xor ok cond, tb, v), (mb, mv, mm))
  invFun := fun ((coin, ok, tb, v), (mb, mv, mm)) =>
    let cond : Bool := coin && decide (v ∈ V.acc)
    ((coin, xor ok cond, tb, v), (mb, mv, mm))
  left_inv := fun ((coin, ok, _, v), (_, _, _)) => by
    dsimp only
    cases ok <;> cases (coin && decide (v ∈ V.acc)) <;> rfl
  right_inv := fun ((coin, ok, _, v), (_, _, _)) => by
    dsimp only
    cases ok <;> cases (coin && decide (v ∈ V.acc)) <;> rfl

/-- Lift a unitary on `VReg × MReg` to act on `(v, msg_m)` of `HalveVReg VReg × HalveMReg VReg MReg`
conditioned on `coin`: `U0` when `coin = false`, `U1` when `coin = true`. -/
private noncomputable def halveCtrlStep (U0 U1 : unitaryGroup (VReg × MReg) ℂ) :
    unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ :=
  reindexUnitary (halveVMToCoin VReg MReg).symm
    (boolCtrlUnitary (kronUnitary 1 U0) (kronUnitary 1 U1))

/-- Step 0 of the Kitaev–Watrous halving verifier: Hadamard on `coin`, swap `(trash_b, v)` with
`(msg_b, msg_v)`, apply `V.step mid` controlled on `coin = true`, and XOR `coin` into `msg_b`. -/
private noncomputable def halveStep0 (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ :=
  let mid := (m / 2) / 2
  have hmid : mid < m / 2 + 1 := by omega
  permUnitary (halveXorCoinEquiv VReg MReg) *
    halveCtrlStep 1 (V.step ⟨mid, hmid⟩) *
    permUnitary (halveSwapEquiv VReg MReg) *
    reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1)

/-- Step `j` (`1 ≤ j ≤ halveMessages m / 2`) of the Kitaev–Watrous halving verifier. -/
private noncomputable def halveStepSucc (V : QIPVerifier m VReg MReg)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ halveMessages m / 2) :
    unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ :=
  let r := m / 2
  let mid := r / 2
  let r' := halveMessages m / 2
  let uFalse : unitaryGroup (VReg × MReg) ℂ :=
    if hlt : j ≤ mid then star (V.step ⟨mid - j, by omega⟩) else 1
  let uTrue : unitaryGroup (VReg × MReg) ℂ :=
    V.step ⟨mid + j, by
      have : r' = (r + 1) / 2 := halveMessages_div_two m
      omega⟩
  let base := halveCtrlStep uFalse uTrue
  let withInit := if j = mid then permUnitary (halveCheckInitEquiv V) * base else base
  if j = r' then permUnitary (halveCheckAccEquiv V) * withInit else withInit

/-- Extract the `ok` flag from `HalveVReg VReg`. -/
private def halveVRegOk : HalveVReg VReg → Bool := fun (_, ok, _, _) => ok

/-- Single-instance finite-dimensional round-halving verifier (an iterated-halving step toward
#12378, distinct from the direct Figure 3 construction of [KitaevWatrous2000] §4): reduces a fixed
`m`-message verifier (`4 ≤ m`) to a `halveMessages m`-message verifier. -/
noncomputable def halveVerifier (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    QIPVerifier (halveMessages m) (HalveVReg VReg) (HalveMReg VReg MReg) where
  v0 := (false, false, false, V.v0)
  m0 := (false, V.v0, V.m0)
  acc := univ.filter fun s => halveVRegOk s = true
  step t :=
    if h0 : t.val = 0 then
      halveStep0 V hm
    else
      halveStepSucc V t.val (by omega) (by omega)

/-- Initial private state of `halveVerifier`. -/
@[simp] theorem halveVerifier_v0 (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    (halveVerifier V hm).v0 = (false, false, false, V.v0) := by rfl

/-- Initial message state of `halveVerifier`. -/
@[simp] theorem halveVerifier_m0 (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    (halveVerifier V hm).m0 = (false, V.v0, V.m0) := by rfl

/-- Accepting basis states of `halveVerifier` are those with `ok = true`. -/
@[simp] theorem mem_halveVerifier_acc (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (coin ok tb : Bool) (v : VReg) :
    ((coin, ok, tb, v) : HalveVReg VReg) ∈ (halveVerifier V hm).acc ↔ ok = true := by
  let s : HalveVReg VReg := (coin, ok, tb, v)
  change s ∈ univ.filter (fun s : HalveVReg VReg => halveVRegOk s = true) ↔ ok = true
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ s, h⟩⟩

omit [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg] in
private theorem halveVMToCoin_apply (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg)
    (mm : MReg) :
    halveVMToCoin VReg MReg ((coin, ok, tb, v), (mb, mv, mm)) =
      (coin, ((ok, tb, mb, mv), (v, mm))) := rfl

private theorem halveCtrlStep_apply (U0 U1 : unitaryGroup (VReg × MReg) ℂ)
    (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg)
    (coin' ok' tb' : Bool) (v' : VReg) (mb' : Bool) (mv' : VReg) (mm' : MReg) :
    (halveCtrlStep U0 U1 :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (mb, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) =
    if coin = coin' ∧ ok = ok' ∧ tb = tb' ∧ mb = mb' ∧ mv = mv' then
      ((if coin then U1 else U0 : unitaryGroup (VReg × MReg) ℂ) : Matrix _ _ ℂ)
        (v, mm) (v', mm')
    else 0 := by
  simp only [halveCtrlStep, reindexUnitary_coe, boolCtrlUnitary, kronUnitary_coe,
    OneMemClass.coe_one, submatrix_apply, Equiv.symm_symm, halveVMToCoin_apply,
    Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  cases coin <;> cases coin' <;>
    by_cases hok : ok = ok' <;> by_cases htb : tb = tb' <;>
    by_cases hmb : mb = mb' <;> by_cases hmv : mv = mv' <;>
    simp [hok, htb, hmb, hmv]

/-- Matrix entries of step `0` of `halveVerifier V hm` in terms of `V.step ((m / 2) / 2)`. -/
theorem halveVerifier_step_zero_apply (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg)
    (coin' ok' tb' : Bool) (v' : VReg) (mb' : Bool) (mv' : VReg) (mm' : MReg) :
    ((halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (mb, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) =
    if ok = ok' ∧ tb = mb' ∧ mb = xor tb' coin ∧ mv = v' then
      Gate.hadamardMatrix coin coin' *
        ((if coin then V.step ⟨(m / 2) / 2, by omega⟩ else 1 :
            unitaryGroup (VReg × MReg) ℂ) : Matrix _ _ ℂ) (v, mm) (mv', mm')
    else 0 := by
  have hstep0 : (halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ = halveStep0 V hm := by
    simp [halveVerifier]
  rw [hstep0, halveStep0, mul_assoc, mul_assoc, permUnitary_mul_apply]
  let x₀ : HalveVReg VReg × HalveMReg VReg MReg := ((coin, ok', mb', mv'), (tb', v', mm'))
  change ((halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩) *
      (permUnitary (halveSwapEquiv VReg MReg) *
        reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1)) :
        unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ) :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (xor mb coin, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) = _
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x₀]
  · rw [permUnitary_mul_apply]
    change (halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩) :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
        ((coin, ok, tb, v), (xor mb coin, mv, mm)) x₀ *
      ((reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1) :
          unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ) :
          Matrix (HalveVReg VReg × HalveMReg VReg MReg)
            (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
        ((coin, ok', tb', v'), (mb', mv', mm')) ((coin', ok', tb', v'), (mb', mv', mm')) = _
    rw [halveCtrlStep_apply]
    simp only [reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one, submatrix_apply,
      Equiv.symm_symm, halveVMToCoin_apply, kroneckerMap_apply, Matrix.one_apply, hadamardBool,
      ↓reduceIte, mul_one, true_and]
    have hxor : xor mb coin = tb' ↔ mb = xor tb' coin := by
      cases mb <;> cases tb' <;> cases coin <;> decide
    simp only [hxor]
    split_ifs <;> ring
  · rintro ⟨⟨cx, okx, tbx, vx⟩, ⟨mbx, mvx, mmx⟩⟩ _ hx
    rw [permUnitary_mul_apply]
    change (halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩) :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
        ((coin, ok, tb, v), (xor mb coin, mv, mm)) ((cx, okx, tbx, vx), (mbx, mvx, mmx)) *
      ((reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1) :
          unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ) :
          Matrix (HalveVReg VReg × HalveMReg VReg MReg)
            (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
        ((cx, okx, mbx, mvx), (tbx, vx, mmx)) ((coin', ok', tb', v'), (mb', mv', mm')) = 0
    by_cases hcx : coin = cx
    · subst hcx
      simp only [reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one, submatrix_apply,
        Equiv.symm_symm, halveVMToCoin_apply, kroneckerMap_apply, Matrix.one_apply, hadamardBool,
        Prod.mk.injEq]
      have hneq : ¬ ((okx = ok' ∧ mbx = tb' ∧ tbx = mb' ∧ vx = mv') ∧ mvx = v' ∧ mmx = mm') := by
        rintro ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        exact hx rfl
      simp [hneq]
    · simp [halveCtrlStep_apply, hcx]
  · intro h
    exact absurd (mem_univ x₀) h

/-- Matrix entries of step `t` (`t ≠ 0`) of `halveVerifier V hm` in terms of `V.step`, `V.v0`,
`V.m0`, and `V.acc`. -/
theorem halveVerifier_step_succ_apply (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (t : Fin (halveMessages m / 2 + 1)) (ht : t.val ≠ 0)
    (coin ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg)
    (coin' ok' tb' : Bool) (v' : VReg) (mb' : Bool) (mv' : VReg) (mm' : MReg) :
    ((halveVerifier V hm).step t :
        Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ)
      ((coin, ok, tb, v), (mb, mv, mm))
      ((coin', ok', tb', v'), (mb', mv', mm')) =
    let flip : Bool :=
      if coin then
        decide (t.val = halveMessages m / 2 ∧ v ∈ V.acc)
      else
        decide (t.val = (m / 2) / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
    let U : unitaryGroup (VReg × MReg) ℂ :=
      if coin then
        V.step ⟨(m / 2) / 2 + t.val, by have := t.isLt; unfold halveMessages at this; omega⟩
      else if hlt : t.val ≤ (m / 2) / 2 then
        star (V.step ⟨(m / 2) / 2 - t.val, by omega⟩)
      else 1
    if coin = coin' ∧ ok = xor ok' flip ∧ tb = tb' ∧ mb = mb' ∧ mv = mv' then
      (U : Matrix _ _ ℂ) (v, mm) (v', mm')
    else 0 := by
  have hstep : (halveVerifier V hm).step t = halveStepSucc V t.val (by omega) (by omega) := by
    unfold halveVerifier
    dsimp only
    exact dite_eq_right ht
  have hite (p : Prop) [Decidable p]
      (σ : (HalveVReg VReg × HalveMReg VReg MReg) ≃ (HalveVReg VReg × HalveMReg VReg MReg))
      (U : unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ) (y x) :
      ((if p then permUnitary σ * U else U :
          unitaryGroup (HalveVReg VReg × HalveMReg VReg MReg) ℂ) :
          Matrix (HalveVReg VReg × HalveMReg VReg MReg)
            (HalveVReg VReg × HalveMReg VReg MReg) ℂ) y x =
        (U : Matrix (HalveVReg VReg × HalveMReg VReg MReg)
          (HalveVReg VReg × HalveMReg VReg MReg) ℂ) (if p then σ.symm y else y) x := by
    split_ifs <;> simp [permUnitary_mul_apply]
  rw [hstep, halveStepSucc]
  dsimp only
  set a : Bool := decide (t.val = halveMessages m / 2 ∧ v ∈ V.acc)
  set b : Bool := decide (t.val = (m / 2) / 2 ∧ v = V.v0 ∧ (m % 2 = 0 → mm = V.m0))
  set ok₁ : Bool := xor ok (coin && a)
  have h1 : (if t.val = halveMessages m / 2 then
      (halveCheckAccEquiv V).symm ((coin, ok, tb, v), (mb, mv, mm))
      else ((coin, ok, tb, v), (mb, mv, mm))) =
      (((coin, ok₁, tb, v), (mb, mv, mm)) : HalveVReg VReg × HalveMReg VReg MReg) := by
    by_cases h : t.val = halveMessages m / 2
    · simp only [h, ↓reduceIte, halveCheckAccEquiv, Equiv.coe_fn_symm_mk, ok₁, a, true_and]
    · simp only [h, ↓reduceIte, ok₁, a, false_and, decide_false, Bool.and_false, Bool.xor_false]
  set ok₂ : Bool := xor ok₁ ((!coin) && b)
  have h2 : (if t.val = (m / 2) / 2 then
      (halveCheckInitEquiv V).symm ((coin, ok₁, tb, v), (mb, mv, mm))
      else ((coin, ok₁, tb, v), (mb, mv, mm))) =
      (((coin, ok₂, tb, v), (mb, mv, mm)) : HalveVReg VReg × HalveMReg VReg MReg) := by
    by_cases h : t.val = (m / 2) / 2
    · simp only [h, ↓reduceIte, halveCheckInitEquiv, Equiv.coe_fn_symm_mk, ok₂, b, true_and]
    · simp only [h, ↓reduceIte, ok₂, b, false_and, decide_false, Bool.and_false, Bool.xor_false]
  rw [hite, hite, h1, h2, halveCtrlStep_apply]
  have hxor : xor (xor ok (coin && a)) ((!coin) && b) = ok' ↔
      ok = xor ok' (if coin then a else b) := by
    cases coin <;> cases ok <;> cases ok' <;> cases a <;> cases b <;> decide
  simp only [ok₂, ok₁, hxor]

/-! #### Branch decomposition of the halved protocol -/

/-- Extended prover private register `(trash_b, msg_b, msg_v, p)` used in the branch analysis. -/
private def HalvePBig (VReg PReg : Type*) := Bool × Bool × VReg × PReg

private instance instFintypeHalvePBig {VReg PReg : Type*} [Fintype VReg] [Fintype PReg] :
    Fintype (HalvePBig VReg PReg) :=
  inferInstanceAs (Fintype (Bool × Bool × VReg × PReg))

private instance instDecidableEqHalvePBig {VReg PReg : Type*} [DecidableEq VReg]
    [DecidableEq PReg] : DecidableEq (HalvePBig VReg PReg) :=
  inferInstanceAs (DecidableEq (Bool × Bool × VReg × PReg))

/-- Reindex `(MReg × HalvePBig VReg PReg)` to `Bool × (HalveMReg VReg MReg × PReg)` isolating
`trash_b`. -/
private def halveMPToTrash (VReg MReg PReg : Type*) :
    MReg × HalvePBig VReg PReg ≃ Bool × (HalveMReg VReg MReg × PReg) where
  toFun x := (x.snd.fst, ((x.snd.snd.fst, x.snd.snd.snd.fst, x.fst), x.snd.snd.snd.snd))
  invFun y := (y.snd.fst.snd.snd, (y.fst, y.snd.fst.fst, y.snd.fst.snd.fst, y.snd.snd))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lift a prover unitary on `HalveMReg × PReg` to `MReg × HalvePBig` acting trivially on
`trash_b`. -/
private noncomputable def liftTurnQ (U : unitaryGroup (HalveMReg VReg MReg × PReg) ℂ) :
    unitaryGroup (MReg × HalvePBig VReg PReg) ℂ :=
  reindexUnitary (halveMPToTrash VReg MReg PReg).symm (kronUnitary (1 : unitaryGroup Bool ℂ) U)

/-- Flip `msg_b` inside `HalvePBig VReg PReg`. -/
private def flipMsgBPBigEquiv (VReg PReg : Type*) :
    HalvePBig VReg PReg ≃ HalvePBig VReg PReg where
  toFun x := (x.fst, !x.snd.fst, x.snd.snd)
  invFun x := (x.fst, !x.snd.fst, x.snd.snd)
  left_inv x := by
    cases x with | mk tb rest =>
    cases rest with | mk mb _ =>
    cases mb <;> rfl
  right_inv x := by
    cases x with | mk tb rest =>
    cases rest with | mk mb _ =>
    cases mb <;> rfl

/-- Flip `msg_b` as a private unitary on `HalvePBig VReg PReg`. -/
private noncomputable def flipMsgBPBig : unitaryGroup (HalvePBig VReg PReg) ℂ :=
  permUnitary (flipMsgBPBigEquiv VReg PReg)

/-- Flip `msg_b` lifted to `MReg × HalvePBig VReg PReg`. -/
private noncomputable def flipMsgB : unitaryGroup (MReg × HalvePBig VReg PReg) ℂ :=
  kronUnitary (1 : unitaryGroup MReg ℂ) (flipMsgBPBig (VReg := VReg) (PReg := PReg))

/-- XOR a decidable predicate `P` into the `ok : Bool` qubit of `Bool × Z`. -/
private def xorOkEquiv {Z : Type*} (P : Z → Prop) [DecidablePred P] :
    Bool × Z ≃ Bool × Z where
  toFun y := (xor y.fst (decide (P y.snd)), y.snd)
  invFun y := (xor y.fst (decide (P y.snd)), y.snd)
  left_inv y := by
    cases y with | mk b z =>
    dsimp only
    cases b <;> cases decide (P z) <;> rfl
  right_inv y := by
    cases y with | mk b z =>
    dsimp only
    cases b <;> cases decide (P z) <;> rfl

/-- Extract the `coin`-branch slice of a joint state of `halveVerifier`. -/
private noncomputable def halveCoinSlice
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    EuclideanSpace ℂ (Bool × ((VReg × MReg) × HalvePBig VReg PReg)) :=
  WithLp.toLp 2 fun y =>
    ψ.ofLp (((coin, y.fst, y.snd.snd.fst, y.snd.fst.fst),
      (y.snd.snd.snd.fst, y.snd.snd.snd.snd.fst, y.snd.fst.snd)), y.snd.snd.snd.snd.snd)

/-- Midpoint state vector on `(VReg × MReg) × HalvePBig` extracted from `Q.initState`. -/
private noncomputable def halveMidVec {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg) :=
  WithLp.toLp 2 fun z =>
    if z.snd.snd.fst = false ∧ z.snd.snd.snd.fst = V.v0 then
      Q.initState.ofLp ((z.snd.fst, z.fst.fst, z.fst.snd), z.snd.snd.snd.snd)
    else 0

private theorem norm_halveMidVec {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ‖halveMidVec Q‖ = 1 := by
  have hsq : ‖halveMidVec Q‖ ^ 2 = ‖Q.initState‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : (HalveMReg VReg MReg × PReg) → (VReg × MReg) × HalvePBig VReg PReg :=
      fun x => ((x.fst.snd.fst, x.fst.snd.snd), (x.fst.fst, false, V.v0, x.snd))
    have hsplit :
        ∑ z : (VReg × MReg) × HalvePBig VReg PReg, ‖(halveMidVec Q).ofLp z‖ ^ 2 =
          ∑ z ∈ univ.filter (fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.snd.snd.fst = false ∧ z.snd.snd.snd.fst = V.v0),
              ‖Q.initState.ofLp ((z.snd.fst, z.fst.fst, z.fst.snd), z.snd.snd.snd.snd)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun z _ => ?_
      simp only [halveMidVec]
      split_ifs <;> simp
    rw [hsplit]
    refine (Finset.sum_bij (fun x _ => emb x) ?_ ?_ ?_ ?_).symm
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
    · intro x₁ _ x₂ _ h
      rcases x₁ with ⟨⟨b₁, v₁, m₁⟩, p₁⟩
      rcases x₂ with ⟨⟨b₂, v₂, m₂⟩, p₂⟩
      simp only [emb] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _, _, rfl⟩⟩
      rfl
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      rcases z with ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩
      dsimp only at hz
      rcases hz with ⟨rfl, rfl⟩
      exact ⟨((tb, v, mm), p), mem_univ _, rfl⟩
    · intro x _
      rfl
  rw [Q.norm_initState, one_pow] at hsq
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)

/-- Backward branch state of `Q` in `halveVerifier V hm` after `k` steps (`0 ≤ k ≤ (m/2)/2`). -/
private noncomputable def halveBackState {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    (k : ℕ) → k ≤ (m / 2) / 2 → EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg)
  | 0, _ => halveMidVec Q
  | k + 1, hk =>
      have hk' : k < halveMessages m / 2 := by
        have := halveMessages_div_two m
        omega
      unitaryEquiv (unitaryLeft (star (V.step ⟨(m / 2) / 2 - (k + 1), by omega⟩)))
        (unitaryEquiv (unitaryRight (liftTurnQ (Q.turn ⟨k, hk'⟩)))
          (halveBackState Q k (Nat.le_of_succ_le hk)))

/-- Forward branch state of `Q` in `halveVerifier V hm` after `k` steps
(`0 ≤ k ≤ halveMessages m / 2`). -/
private noncomputable def halveFwdState {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    (k : ℕ) → k ≤ halveMessages m / 2 → EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg)
  | 0, _ =>
      unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2, by omega⟩))
        (unitaryEquiv (unitaryRight flipMsgB) (halveMidVec Q))
  | k + 1, hk =>
      have hidx : (m / 2) / 2 + (k + 1) < m / 2 + 1 := by
        have := halveMessages_div_two m
        omega
      unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2 + (k + 1), hidx⟩))
        (unitaryEquiv (unitaryRight (liftTurnQ (Q.turn ⟨k, hk⟩)))
          (halveFwdState Q k (Nat.le_of_succ_le hk)))

private theorem norm_halveFwdState {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k ≤ halveMessages m / 2), ‖halveFwdState Q k hk‖ = 1
  | 0, _ => by
      simp only [halveFwdState, LinearIsometryEquiv.norm_map, norm_halveMidVec]
  | k + 1, hk => by
      simp only [halveFwdState, LinearIsometryEquiv.norm_map,
        norm_halveFwdState Q k (Nat.le_of_succ_le hk)]

omit [DecidableEq PReg] in
private theorem acceptProbVec_halve_eq_sum_slices {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
    acceptProbVec (halveVerifier V hm).acc ψ =
      measureProb (halveCoinSlice ψ false) (univ.filter fun y => y.fst = true) +
        measureProb (halveCoinSlice ψ true) (univ.filter fun y => y.fst = true) := by
  let e : ((HalveVReg VReg × HalveMReg VReg MReg) × PReg) ≃
      Bool × (Bool × ((VReg × MReg) × HalvePBig VReg PReg)) :=
    { toFun := fun x =>
        (x.fst.fst.fst, (x.fst.fst.snd.fst, ((x.fst.fst.snd.snd.snd, x.fst.snd.snd.snd),
          (x.fst.fst.snd.snd.fst, x.fst.snd.fst, x.fst.snd.snd.fst, x.snd))))
      invFun := fun y =>
        (((y.fst, y.snd.fst, y.snd.snd.snd.fst, y.snd.snd.fst.fst),
          (y.snd.snd.snd.snd.fst, y.snd.snd.snd.snd.snd.fst, y.snd.snd.fst.snd)),
          y.snd.snd.snd.snd.snd.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold acceptProbVec measureProb halveVerifier
  simp only [mem_filter, mem_univ, true_and]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have hcomp :
      (∑ x : (HalveVReg VReg × HalveMReg VReg MReg) × PReg,
          if halveVRegOk x.fst.fst = true then ‖ψ.ofLp x‖ ^ 2 else 0) =
        ∑ y : Bool × (Bool × ((VReg × MReg) × HalvePBig VReg PReg)),
          if y.snd.fst = true then ‖ψ.ofLp (e.symm y)‖ ^ 2 else 0 :=
    (e.symm.sum_comp fun x => if halveVRegOk x.fst.fst = true then ‖ψ.ofLp x‖ ^ 2 else 0).symm
  rw [hcomp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1

private theorem halveCoinSlice_unitaryRight
    (U : unitaryGroup (HalveMReg VReg MReg × PReg) ℂ)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    halveCoinSlice (unitaryEquiv (unitaryRight (ι := HalveVReg VReg) U) ψ) coin =
      unitaryEquiv (kronUnitary (1 : unitaryGroup Bool ℂ)
          (unitaryRight (ι := VReg) (liftTurnQ U)))
        (halveCoinSlice ψ coin) := by
  ext ⟨ok, ⟨⟨v, mm⟩, pb⟩⟩
  rcases pb with ⟨tb, mb, mv, p⟩
  let hv : HalveVReg VReg := (coin, ok, tb, v)
  let hmsg : HalveMReg VReg MReg := (mb, mv, mm)
  let hpb : HalvePBig VReg PReg := (tb, mb, mv, p)
  change (unitaryEquiv (unitaryRight (ι := HalveVReg VReg) U) ψ).ofLp ((hv, hmsg), p) =
    (unitaryEquiv (kronUnitary (1 : unitaryGroup Bool ℂ)
      (unitaryRight (ι := VReg) (liftTurnQ U))) (halveCoinSlice ψ coin)).ofLp (ok, ((v, mm), hpb))
  rw [unitaryEquiv_unitaryRight_apply, unitaryEquiv_kronUnitary_one_left_apply,
    unitaryEquiv_unitaryRight_apply, liftTurnQ, unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, halveMPToTrash, Equiv.symm_symm]
  rw [unitaryEquiv_kronUnitary_one_left_apply]
  congr 1

private theorem halveCoinSlice_halveCtrlStep
    (U0 U1 : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    halveCoinSlice (unitaryEquiv (unitaryLeft (τ := PReg) (halveCtrlStep U0 U1)) ψ) coin =
      unitaryEquiv (kronUnitary (1 : unitaryGroup Bool ℂ)
          (unitaryLeft (τ := HalvePBig VReg PReg) (if coin then U1 else U0)))
        (halveCoinSlice ψ coin) := by
  ext ⟨ok, ⟨⟨v, mm⟩, pb⟩⟩
  rcases pb with ⟨tb, mb, mv, p⟩
  let hv : HalveVReg VReg := (coin, ok, tb, v)
  let hmsg : HalveMReg VReg MReg := (mb, mv, mm)
  let hpb : HalvePBig VReg PReg := (tb, mb, mv, p)
  change (unitaryEquiv (unitaryLeft (τ := PReg) (halveCtrlStep U0 U1)) ψ).ofLp ((hv, hmsg), p) =
    (unitaryEquiv (kronUnitary (1 : unitaryGroup Bool ℂ)
      (unitaryLeft (τ := HalvePBig VReg PReg) (if coin then U1 else U0)))
        (halveCoinSlice ψ coin)).ofLp (ok, ((v, mm), hpb))
  rw [unitaryEquiv_unitaryLeft_apply, halveCtrlStep, unitaryEquiv_reindexUnitary,
    unitaryEquiv_kronUnitary_one_left_apply, unitaryEquiv_unitaryLeft_apply]
  dsimp only [reindexVec_apply, halveVMToCoin, Equiv.symm_symm]
  rw [unitaryEquiv_boolCtrlUnitary_apply]
  cases coin <;>
    · dsimp only [hv, hmsg, ↓reduceIte, Bool.false_eq_true]
      change (unitaryEquiv (kronUnitary (1 : unitaryGroup (Bool × Bool × Bool × VReg) ℂ) _) _).ofLp
          ((ok, tb, mb, mv), (v, mm)) = _
      rw [unitaryEquiv_kronUnitary_one_left_apply]
      congr 1

private theorem halveCoinSlice_checkInit (V : QIPVerifier m VReg MReg)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    halveCoinSlice
        (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (halveCheckInitEquiv V))) ψ) coin =
      if coin then
        halveCoinSlice ψ true
      else
        unitaryEquiv
          (permUnitary (xorOkEquiv fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)))
          (halveCoinSlice ψ false) := by
  cases coin
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte, halveCoinSlice,
      unitaryEquiv_unitaryLeft_permUnitary_apply, unitaryEquiv_permUnitary_apply,
      halveCheckInitEquiv, xorOkEquiv, Equiv.coe_fn_symm_mk, Bool.not_false, Bool.true_and]
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    simp only [↓reduceIte, halveCoinSlice, unitaryEquiv_unitaryLeft_permUnitary_apply,
      halveCheckInitEquiv, Equiv.coe_fn_symm_mk, Bool.not_true, Bool.false_and, Bool.xor_false]

private theorem halveCoinSlice_checkAcc (V : QIPVerifier m VReg MReg)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) (coin : Bool) :
    halveCoinSlice
        (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (halveCheckAccEquiv V))) ψ) coin =
      if coin then
        unitaryEquiv
          (permUnitary (xorOkEquiv fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.fst.fst ∈ V.acc))
          (halveCoinSlice ψ true)
      else
        halveCoinSlice ψ false := by
  cases coin
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    simp only [Bool.false_eq_true, ↓reduceIte, halveCoinSlice,
      unitaryEquiv_unitaryLeft_permUnitary_apply, halveCheckAccEquiv, Equiv.coe_fn_symm_mk,
      Bool.false_and, Bool.xor_false]
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    simp only [↓reduceIte, halveCoinSlice, unitaryEquiv_unitaryLeft_permUnitary_apply,
      unitaryEquiv_permUnitary_apply, halveCheckAccEquiv, xorOkEquiv, Equiv.coe_fn_symm_mk,
      Bool.true_and]

private theorem halveStep0_hadamard_apply {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg)
    (c ok tb : Bool) (v : VReg) (mb : Bool) (mv : VReg) (mm : MReg) (p : PReg) :
    (unitaryEquiv
      (unitaryLeft (τ := PReg)
        (reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1)))
      Q.initVec).ofLp (((c, ok, tb, v), (mb, mv, mm)), p) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if ok = false ∧ tb = false ∧ v = V.v0 then Q.initState.ofLp ((mb, mv, mm), p) else 0 := by
  have hinit : Q.initVec =
      reindexVec (Equiv.prodAssoc (HalveVReg VReg) (HalveMReg VReg MReg) PReg).symm
        (prodState (ket (false, false, false, V.v0)) Q.initState) := by
    simp only [UnitaryProver.initVec, halveMessages_mod_two, ↓reduceIte, halveVerifier]
  let hv : HalveVReg VReg := (c, ok, tb, v)
  let hmsg : HalveMReg VReg MReg := (mb, mv, mm)
  change (unitaryEquiv (unitaryLeft (τ := PReg)
    (reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1)))
      Q.initVec).ofLp ((hv, hmsg), p) = _
  simp only [unitaryEquiv_unitaryLeft_apply, unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, Equiv.symm_symm, halveVMToCoin]
  rw [unitaryEquiv_kronUnitary_one_right_apply, unitaryEquiv_hadamardBool_apply]
  dsimp only [reindexVec_apply, halveVMToCoin]
  rw [hinit]
  simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, prodState_apply]
  have hket (b : Bool) :
      (ket ((false, false, false, V.v0) : HalveVReg VReg)).ofLp
          ((b, ok, tb, v) : HalveVReg VReg) =
        if b = false ∧ ok = false ∧ tb = false ∧ v = V.v0 then 1 else 0 := by
    rw [ket_apply]
    have hiff : (((b, ok, tb, v) : HalveVReg VReg) = (false, false, false, V.v0)) ↔
        (b = false ∧ ok = false ∧ tb = false ∧ v = V.v0) := by
      simp
    exact if_congr hiff rfl rfl
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((ket ((false, false, false, V.v0) : HalveVReg VReg)).ofLp
          ((false, ok, tb, v) : HalveVReg VReg) * Q.initState.ofLp ((mb, mv, mm), p) +
        (if c = true then -1 else 1) *
          ((ket ((false, false, false, V.v0) : HalveVReg VReg)).ofLp
            ((true, ok, tb, v) : HalveVReg VReg) * Q.initState.ofLp ((mb, mv, mm), p))) = _
  rw [hket false, hket true]
  by_cases hok : ok = false <;> by_cases htb : tb = false <;> by_cases hv' : v = V.v0 <;>
    simp [hok, htb, hv']

private theorem halveCoinSlice_step0 {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    halveCoinSlice (Q.stateAfter 0 (Nat.zero_le _)) false =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false) (halveBackState Q 0 (Nat.zero_le _)) ∧
    halveCoinSlice (Q.stateAfter 0 (Nat.zero_le _)) true =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false) (halveFwdState Q 0 (Nat.zero_le _)) := by
  have hstep0 : (halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ = halveStep0 V hm := by
    simp only [halveVerifier, ↓reduceDIte]
  rw [UnitaryProver.stateAfter, hstep0]
  unfold halveStep0
  simp only [unitaryLeft_mul, unitaryEquiv_mul]
  set ψ₁ := unitaryEquiv
    (unitaryLeft (τ := PReg)
      (reindexUnitary (halveVMToCoin VReg MReg).symm (kronUnitary hadamardBool 1))) Q.initVec
  set ψ₂ := unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (halveSwapEquiv VReg MReg))) ψ₁
  set ψ₃ := unitaryEquiv
    (unitaryLeft (τ := PReg) (halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩))) ψ₂
  have hψ₂_slice (c : Bool) :
      halveCoinSlice ψ₂ c =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false) (halveMidVec Q) := by
    ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    have hswap : ψ₂.ofLp (((c, ok, tb, v), (mb, mv, mm)), p) =
        ψ₁.ofLp (((c, ok, mb, mv), (tb, v, mm)), p) :=
      unitaryEquiv_unitaryLeft_permUnitary_apply (halveSwapEquiv VReg MReg) ψ₁ _ _
    simp only [halveCoinSlice, hswap, ψ₁, halveStep0_hadamard_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, prodState_apply, ket_apply, halveMidVec]
    cases ok <;> by_cases hmb : mb = false <;> by_cases hmv : mv = V.v0 <;> simp [hmb, hmv]
  have hψ₃_false :
      halveCoinSlice ψ₃ false =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false) (halveMidVec Q) := by
    rw [show ψ₃ = unitaryEquiv (unitaryLeft (τ := PReg)
      (halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩))) ψ₂ from rfl,
      halveCoinSlice_halveCtrlStep, hψ₂_slice false]
    simp only [Bool.false_eq_true, ↓reduceIte, unitaryLeft_one, kronUnitary_one, map_smul,
      unitaryEquiv_one]
  have hψ₃_true :
      halveCoinSlice ψ₃ true =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false)
          (unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2, by omega⟩)) (halveMidVec Q)) := by
    rw [show ψ₃ = unitaryEquiv (unitaryLeft (τ := PReg)
      (halveCtrlStep 1 (V.step ⟨(m / 2) / 2, by omega⟩))) ψ₂ from rfl,
      halveCoinSlice_halveCtrlStep, hψ₂_slice true]
    simp only [↓reduceIte, map_smul, unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one]
  have hxor (c ok : Bool) (v : VReg) (mm : MReg) (tb mb : Bool) (mv : VReg) (p : PReg) :
      (halveCoinSlice (unitaryEquiv (unitaryLeft (τ := PReg)
          (permUnitary (halveXorCoinEquiv VReg MReg))) ψ₃) c).ofLp
          (ok, ((v, mm), (tb, mb, mv, p))) =
        (halveCoinSlice ψ₃ c).ofLp (ok, ((v, mm), (tb, xor mb c, mv, p))) :=
    unitaryEquiv_unitaryLeft_permUnitary_apply (halveXorCoinEquiv VReg MReg) ψ₃ _ _
  constructor
  · ext ⟨ok, ⟨⟨v, mm⟩, ⟨tb, mb, mv, p⟩⟩⟩
    rw [hxor, Bool.xor_false, hψ₃_false]
    rfl
  · have hcomm :
        unitaryEquiv (unitaryRight (ι := VReg)
            (flipMsgB (VReg := VReg) (MReg := MReg) (PReg := PReg)))
          (unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2, by omega⟩)) (halveMidVec Q)) =
        halveFwdState Q 0 (Nat.zero_le _) := by
      simp only [halveFwdState, ← unitaryEquiv_mul, flipMsgB, ← unitaryLeft_mul_unitaryRight_one]
    rw [← hcomm]
    ext ⟨ok, ⟨⟨v, mm⟩, pb⟩⟩
    rcases pb with ⟨tb, mb, mv, p⟩
    let hpb : HalvePBig VReg PReg := (tb, mb, mv, p)
    change (halveCoinSlice (unitaryEquiv (unitaryLeft (τ := PReg)
        (permUnitary (halveXorCoinEquiv VReg MReg))) ψ₃) true).ofLp (ok, ((v, mm), hpb)) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • prodState (ket false)
        (unitaryEquiv (unitaryRight (ι := VReg)
          (flipMsgB (VReg := VReg) (MReg := MReg) (PReg := PReg)))
          (unitaryEquiv (unitaryLeft (V.step ⟨(m / 2) / 2, by omega⟩))
            (halveMidVec Q)))).ofLp (ok, ((v, mm), hpb))
    rw [hxor, Bool.xor_true, hψ₃_true]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, prodState_apply, flipMsgB,
      unitaryRight_kronUnitary_one]
    rw [unitaryEquiv_kronUnitary_one_left_apply, flipMsgBPBig, unitaryEquiv_permUnitary_apply]
    rfl

private theorem measureProb_xorOk_prodState {Z : Type*} [Fintype Z] [DecidableEq Z]
    (P : Z → Prop) [DecidablePred P] (w : EuclideanSpace ℂ Z) :
    measureProb
        (unitaryEquiv (permUnitary (xorOkEquiv P)) (prodState (ket false) w))
        (univ.filter fun y : Bool × Z => y.fst = true) =
      measureProb w (univ.filter P) := by
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
  refine sum_congr rfl fun z _ => ?_
  simp only [unitaryEquiv_permUnitary_apply, xorOkEquiv, Equiv.coe_fn_symm_mk, prodState_apply,
    ket_apply]
  by_cases hP : P z <;> simp [hP]

private theorem halveCoinSlice_stepSucc_false (V : QIPVerifier m VReg MReg)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ halveMessages m / 2)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
    halveCoinSlice (unitaryEquiv (unitaryLeft (τ := PReg) (halveStepSucc V j hj1 hjr)) ψ) false =
      if hlt : j < (m / 2) / 2 then
        unitaryEquiv
          (kronUnitary (1 : unitaryGroup Bool ℂ)
            (unitaryLeft (τ := HalvePBig VReg PReg) (star (V.step ⟨(m / 2) / 2 - j, by omega⟩))))
          (halveCoinSlice ψ false)
      else if j = (m / 2) / 2 then
        unitaryEquiv
          (permUnitary (xorOkEquiv fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)))
          (unitaryEquiv
            (kronUnitary (1 : unitaryGroup Bool ℂ)
              (unitaryLeft (τ := HalvePBig VReg PReg) (star (V.step ⟨0, Nat.succ_pos _⟩))))
            (halveCoinSlice ψ false))
      else
        halveCoinSlice ψ false := by
  unfold halveStepSucc
  dsimp only
  have hacc (φ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
      halveCoinSlice
          (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (halveCheckAccEquiv V))) φ) false =
        halveCoinSlice φ false := by
    rw [halveCoinSlice_checkAcc]
    rfl
  by_cases hlt : j < (m / 2) / 2
  · have hle : j ≤ (m / 2) / 2 := Nat.le_of_lt hlt
    have hne : j ≠ (m / 2) / 2 := Nat.ne_of_lt hlt
    simp only [hlt, hle, hne, ↓reduceDIte, ↓reduceIte]
    by_cases hr : j = halveMessages m / 2
    · simp only [hr, ↓reduceIte]
      rw [unitaryLeft_mul, unitaryEquiv_mul, hacc, halveCoinSlice_halveCtrlStep]
      rfl
    · simp only [hr, ↓reduceIte]
      rw [halveCoinSlice_halveCtrlStep]
      rfl
  · by_cases heq : j = (m / 2) / 2
    · simp only [heq, le_refl, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      by_cases hr : (m / 2) / 2 = halveMessages m / 2
      · simp only [hr, ↓reduceIte]
        rw [unitaryLeft_mul, unitaryEquiv_mul, hacc, unitaryLeft_mul, unitaryEquiv_mul,
          halveCoinSlice_checkInit]
        simp only [Bool.false_eq_true, ↓reduceIte, halveCoinSlice_halveCtrlStep, Nat.sub_self]
      · simp only [hr, ↓reduceIte]
        rw [unitaryLeft_mul, unitaryEquiv_mul, halveCoinSlice_checkInit]
        simp only [Bool.false_eq_true, ↓reduceIte, halveCoinSlice_halveCtrlStep, Nat.sub_self]
    · have hnle : ¬ (j ≤ (m / 2) / 2) := by omega
      simp only [hlt, heq, hnle, ↓reduceDIte, ↓reduceIte]
      by_cases hr : j = halveMessages m / 2
      · simp only [hr, ↓reduceIte]
        rw [unitaryLeft_mul, unitaryEquiv_mul, hacc, halveCoinSlice_halveCtrlStep]
        simp only [Bool.false_eq_true, ↓reduceIte, unitaryLeft_one, kronUnitary_one,
          unitaryEquiv_one]
      · simp only [hr, ↓reduceIte]
        rw [halveCoinSlice_halveCtrlStep]
        simp only [Bool.false_eq_true, ↓reduceIte, unitaryLeft_one, kronUnitary_one,
          unitaryEquiv_one]

private theorem halveCoinSlice_stepSucc_true (V : QIPVerifier m VReg MReg)
    (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ halveMessages m / 2)
    (ψ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
    halveCoinSlice (unitaryEquiv (unitaryLeft (τ := PReg) (halveStepSucc V j hj1 hjr)) ψ) true =
      have hidx : (m / 2) / 2 + j < m / 2 + 1 := by
        have := halveMessages_div_two m
        omega
      let base := unitaryEquiv
        (kronUnitary (1 : unitaryGroup Bool ℂ)
          (unitaryLeft (τ := HalvePBig VReg PReg) (V.step ⟨(m / 2) / 2 + j, hidx⟩)))
        (halveCoinSlice ψ true)
      if j = halveMessages m / 2 then
        unitaryEquiv
          (permUnitary (xorOkEquiv fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.fst.fst ∈ V.acc))
          base
      else
        base := by
  unfold halveStepSucc
  dsimp only
  have hinit (φ : EuclideanSpace ℂ ((HalveVReg VReg × HalveMReg VReg MReg) × PReg)) :
      halveCoinSlice
          (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (halveCheckInitEquiv V))) φ) true =
        halveCoinSlice φ true := by
    rw [halveCoinSlice_checkInit]
    rfl
  by_cases hr : j = halveMessages m / 2
  · simp only [hr, ↓reduceIte]
    rw [unitaryLeft_mul, unitaryEquiv_mul, halveCoinSlice_checkAcc]
    simp only [↓reduceIte]
    by_cases hmid : halveMessages m / 2 = (m / 2) / 2
    · simp only [hmid, ↓reduceIte]
      rw [unitaryLeft_mul, unitaryEquiv_mul, hinit, halveCoinSlice_halveCtrlStep]
      rfl
    · simp only [hmid, ↓reduceIte]
      rw [halveCoinSlice_halveCtrlStep]
      rfl
  · simp only [hr, ↓reduceIte]
    by_cases hmid : j = (m / 2) / 2
    · simp only [hmid, ↓reduceIte]
      rw [unitaryLeft_mul, unitaryEquiv_mul, hinit, halveCoinSlice_halveCtrlStep]
      rfl
    · simp only [hmid, ↓reduceIte]
      rw [halveCoinSlice_halveCtrlStep]
      rfl

private theorem halveCoinSlice_false_lt_mid {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k < (m / 2) / 2) (hk' : k ≤ halveMessages m / 2),
      halveCoinSlice (Q.stateAfter k hk') false =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          prodState (ket false) (halveBackState Q k (Nat.le_of_lt hk))
  | 0, _, _ => (halveCoinSlice_step0 Q).1
  | k + 1, hk, hk' => by
      have hstep : (halveVerifier V hm).step ⟨k + 1, Nat.lt_succ_of_le hk'⟩ =
          halveStepSucc V (k + 1) (by omega) hk' := by
        simp only [halveVerifier, Nat.succ_ne_zero, ↓reduceDIte]
      rw [UnitaryProver.stateAfter, hstep, halveCoinSlice_stepSucc_false]
      simp only [hk, ↓reduceDIte, halveCoinSlice_unitaryRight,
        halveCoinSlice_false_lt_mid Q k (Nat.lt_of_succ_lt hk) (Nat.le_of_succ_le hk'), map_smul,
        unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one]
      rfl

private theorem halveCoinSlice_false_at_mid {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) (hmid_le : (m / 2) / 2 ≤ halveMessages m / 2) :
    halveCoinSlice (Q.stateAfter ((m / 2) / 2) hmid_le) false =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        unitaryEquiv
          (permUnitary (xorOkEquiv fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)))
          (prodState (ket false) (halveBackState Q ((m / 2) / 2) le_rfl)) := by
  have hmid_pos : 1 ≤ (m / 2) / 2 := by omega
  set k := (m / 2) / 2 - 1
  have hk_succ : k + 1 = (m / 2) / 2 := Nat.sub_add_cancel hmid_pos
  have hk_le : k + 1 ≤ halveMessages m / 2 := hk_succ ▸ hmid_le
  have hstep : (halveVerifier V hm).step ⟨k + 1, Nat.lt_succ_of_le hk_le⟩ =
      halveStepSucc V (k + 1) (by omega) hk_le := by
    simp only [halveVerifier, Nat.succ_ne_zero, ↓reduceDIte]
  have hst : Q.stateAfter ((m / 2) / 2) hmid_le = Q.stateAfter (k + 1) hk_le := by
    congr 1
    exact hk_succ.symm
  rw [hst, UnitaryProver.stateAfter, hstep, halveCoinSlice_stepSucc_false]
  simp only [hk_succ, lt_irrefl, ↓reduceDIte, ↓reduceIte, halveCoinSlice_unitaryRight,
    halveCoinSlice_false_lt_mid Q k (by omega) (Nat.le_of_succ_le hk_le), map_smul,
    unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one]
  congr 1
  have hback : halveBackState Q ((m / 2) / 2) le_rfl =
      halveBackState Q (k + 1) (le_of_eq hk_succ) := by
    congr 1
    exact hk_succ.symm
  rw [hback, halveBackState]
  have hsub : (m / 2) / 2 - (k + 1) = 0 := by omega
  simp only [hsub]

private theorem measureProb_halveCoinSlice_false_ge_mid {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (t : ℕ), (m / 2) / 2 ≤ t → ∀ (ht_le : t ≤ halveMessages m / 2),
      measureProb (halveCoinSlice (Q.stateAfter t ht_le) false)
          (univ.filter fun y => y.fst = true) =
        measureProb (halveBackState Q ((m / 2) / 2) le_rfl)
          (univ.filter fun z => z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)) / 2 := by
  intro t ht_ge ht_le
  induction t with
  | zero => omega
  | succ k ih =>
      by_cases hkm : k + 1 = (m / 2) / 2
      · have hst : Q.stateAfter (k + 1) ht_le =
            Q.stateAfter ((m / 2) / 2) (hkm ▸ ht_le) := by
          congr 1
        rw [hst, halveCoinSlice_false_at_mid, measureProb_smul, measureProb_xorOk_prodState]
        have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
            inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hnorm, inv_mul_eq_div]
      · have hk_ge : (m / 2) / 2 ≤ k := by omega
        have hnlt : ¬ (k + 1 < (m / 2) / 2) := by omega
        have hstep : (halveVerifier V hm).step ⟨k + 1, Nat.lt_succ_of_le ht_le⟩ =
            halveStepSucc V (k + 1) (by omega) ht_le := by
          simp only [halveVerifier, Nat.succ_ne_zero, ↓reduceDIte]
        rw [UnitaryProver.stateAfter, hstep, halveCoinSlice_stepSucc_false]
        simp only [hnlt, hkm, ↓reduceDIte, ↓reduceIte, halveCoinSlice_unitaryRight]
        have hpres := measureProb_kronUnitary_one_left
          (unitaryRight (ι := VReg) (liftTurnQ (Q.turn ⟨k, ht_le⟩)))
          (halveCoinSlice (Q.stateAfter k (Nat.le_of_succ_le ht_le)) false) {true}
        have hfilt : (univ.filter fun y : Bool × ((VReg × MReg) × HalvePBig VReg PReg) =>
            y.fst = true) = univ.filter fun y => y.fst ∈ ({true} : Finset Bool) := by
          ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        rw [hfilt, hpres, ← hfilt, ih hk_ge (Nat.le_of_succ_le ht_le)]

private theorem halveCoinSlice_true_lt_r' {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k < halveMessages m / 2),
      halveCoinSlice (Q.stateAfter k (Nat.le_of_lt hk)) true =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          prodState (ket false) (halveFwdState Q k (Nat.le_of_lt hk))
  | 0, _ => (halveCoinSlice_step0 Q).2
  | k + 1, hk => by
      have hk_le : k + 1 ≤ halveMessages m / 2 := Nat.le_of_lt hk
      have hne_r' : k + 1 ≠ halveMessages m / 2 := Nat.ne_of_lt hk
      have hstep : (halveVerifier V hm).step ⟨k + 1, Nat.lt_succ_of_le hk_le⟩ =
          halveStepSucc V (k + 1) (by omega) hk_le := by
        simp only [halveVerifier, Nat.succ_ne_zero, ↓reduceDIte]
      rw [UnitaryProver.stateAfter, hstep, halveCoinSlice_stepSucc_true]
      simp only [hne_r', ↓reduceIte, halveCoinSlice_unitaryRight,
        halveCoinSlice_true_lt_r' Q k (Nat.lt_of_succ_lt hk), map_smul,
        unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one]
      rfl

private theorem measureProb_halveCoinSlice_true_final {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    measureProb (halveCoinSlice Q.finalState true) (univ.filter fun y => y.fst = true) =
      acceptProbVec V.acc (halveFwdState Q (halveMessages m / 2) le_rfl) / 2 := by
  have hr'_pos : 1 ≤ halveMessages m / 2 := by
    have := halveMessages_div_two m
    omega
  set k := halveMessages m / 2 - 1
  have hk_succ : k + 1 = halveMessages m / 2 := Nat.sub_add_cancel hr'_pos
  have hk_le : k + 1 ≤ halveMessages m / 2 := le_of_eq hk_succ
  have hstep : (halveVerifier V hm).step ⟨k + 1, Nat.lt_succ_of_le hk_le⟩ =
      halveStepSucc V (k + 1) (by omega) hk_le := by
    simp only [halveVerifier, Nat.succ_ne_zero, ↓reduceDIte]
  have hfin : Q.finalState = Q.stateAfter (k + 1) hk_le := by
    unfold UnitaryProver.finalState
    congr 1
    exact hk_succ.symm
  rw [hfin, UnitaryProver.stateAfter, hstep, halveCoinSlice_stepSucc_true]
  simp only [hk_succ, ↓reduceIte, halveCoinSlice_unitaryRight,
    halveCoinSlice_true_lt_r' Q k (by omega), map_smul, unitaryEquiv_kronUnitary_prodState,
    unitaryEquiv_one, measureProb_smul, measureProb_xorOk_prodState]
  have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfwd : halveFwdState Q (halveMessages m / 2) le_rfl = halveFwdState Q (k + 1) hk_le := by
    congr 1
    exact hk_succ.symm
  rw [hnorm, inv_mul_eq_div, hfwd, halveFwdState]
  simp only [hk_succ]
  rfl

/-- Exact two-branch acceptance probability formula for any unitary prover interacting with
`halveVerifier V hm`. -/
private theorem halveVerifier_acceptProb_eq {V : QIPVerifier m VReg MReg} {hm : 4 ≤ m}
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    Q.acceptProb =
      (measureProb (halveBackState Q ((m / 2) / 2) le_rfl)
          (univ.filter fun z => z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)) +
        acceptProbVec V.acc (halveFwdState Q (halveMessages m / 2) le_rfl)) / 2 := by
  unfold UnitaryProver.acceptProb
  rw [acceptProbVec_halve_eq_sum_slices,
    show Q.finalState = Q.stateAfter (halveMessages m / 2) le_rfl from rfl,
    measureProb_halveCoinSlice_false_ge_mid Q (halveMessages m / 2) (by
      have := halveMessages_div_two m; omega) le_rfl,
    ← show Q.finalState = Q.stateAfter (halveMessages m / 2) le_rfl from rfl,
    measureProb_halveCoinSlice_true_final Q]
  ring

/-! #### Completeness of `halveVerifier` -/

/-- Reindex `HalveMReg VReg MReg × PReg` to `Bool × (VReg × (MReg × PReg))`. -/
private def halveMPToBool (VReg MReg PReg : Type*) :
    HalveMReg VReg MReg × PReg ≃ Bool × (VReg × (MReg × PReg)) where
  toFun x := (x.fst.fst, (x.fst.snd.fst, (x.fst.snd.snd, x.snd)))
  invFun y := ((y.fst, y.snd.fst, y.snd.snd.fst), y.snd.snd.snd)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem honestHalveProver_norm_initState {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    let mid := (m / 2) / 2
    let φ := unitaryEquiv (unitaryRight (P.turn ⟨mid - 1, by omega⟩))
      (P.stateAfter (mid - 1) (by omega))
    ‖(WithLp.toLp 2 fun x : HalveMReg VReg MReg × PReg =>
        if x.fst.fst = false then φ.ofLp ((x.fst.snd.fst, x.fst.snd.snd), x.snd) else 0 :
        EuclideanSpace ℂ (HalveMReg VReg MReg × PReg))‖ = 1 := by
  let mid := (m / 2) / 2
  let φ := unitaryEquiv (unitaryRight (P.turn ⟨mid - 1, by omega⟩))
    (P.stateAfter (mid - 1) (by omega))
  have hφ : ‖φ‖ = 1 := by
    simp only [φ, LinearIsometryEquiv.norm_map, UnitaryProver.norm_stateAfter]
  have hsq :
      ‖(WithLp.toLp 2 fun x : HalveMReg VReg MReg × PReg =>
          if x.fst.fst = false then φ.ofLp ((x.fst.snd.fst, x.fst.snd.snd), x.snd) else 0 :
          EuclideanSpace ℂ (HalveMReg VReg MReg × PReg))‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : ((VReg × MReg) × PReg) → HalveMReg VReg MReg × PReg :=
      fun z => ((false, z.fst.fst, z.fst.snd), z.snd)
    have hsplit :
        (∑ x : HalveMReg VReg MReg × PReg,
            ‖if x.fst.fst = false then φ.ofLp ((x.fst.snd.fst, x.fst.snd.snd), x.snd) else 0‖ ^
              2) =
          ∑ x ∈ univ.filter (fun x : HalveMReg VReg MReg × PReg => x.fst.fst = false),
            ‖φ.ofLp ((x.fst.snd.fst, x.fst.snd.snd), x.snd)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    refine (Finset.sum_bij (fun z _ => emb z) ?_ ?_ ?_ ?_).symm
    · intro z _
      exact mem_filter.mpr ⟨mem_univ _, rfl⟩
    · intro z₁ _ z₂ _ h
      rcases z₁ with ⟨⟨v₁, m₁⟩, p₁⟩
      rcases z₂ with ⟨⟨v₂, m₂⟩, p₂⟩
      change (((false, v₁, m₁), p₁) : (Bool × VReg × MReg) × PReg) = ((false, v₂, m₂), p₂) at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨_, rfl, rfl⟩, rfl⟩
      rfl
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rcases x with ⟨⟨mb, v, mm⟩, p⟩
      change mb = false at hx
      subst hx
      exact ⟨((v, mm), p), mem_univ _, rfl⟩
    · intro z _
      rfl
  rw [hφ, one_pow] at hsq
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [one_pow]; exact hsq)

/-- Honest prover for `halveVerifier V hm` simulating a prover `P` for `V`. -/
private noncomputable def honestHalveProver {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) : UnitaryProver (halveVerifier V hm) PReg where
  p0 := P.p0
  initState :=
    let mid := (m / 2) / 2
    let φ := unitaryEquiv (unitaryRight (P.turn ⟨mid - 1, by omega⟩))
      (P.stateAfter (mid - 1) (by omega))
    WithLp.toLp 2 fun x =>
      if x.fst.fst = false then φ.ofLp ((x.fst.snd.fst, x.fst.snd.snd), x.snd) else 0
  norm_initState := honestHalveProver_norm_initState hm P
  turn k :=
    let mid := (m / 2) / 2
    let uFalse : unitaryGroup (MReg × PReg) ℂ :=
      if hk : k.val < mid then star (P.turn ⟨mid - 1 - k.val, by omega⟩) else 1
    let uTrue : unitaryGroup (MReg × PReg) ℂ :=
      P.turn ⟨mid + k.val, by have := halveMessages_div_two m; omega⟩
    reindexUnitary (halveMPToBool VReg MReg PReg).symm
      (boolCtrlUnitary (kronUnitary 1 uFalse) (kronUnitary 1 uTrue))

/-- Embed a state on `(VReg × MReg) × PReg` into `(VReg × MReg) × HalvePBig VReg PReg` with
`trash_b = false`, `msg_b = mb`, and `msg_v = V.v0`. -/
private noncomputable def embedHonest (V : QIPVerifier m VReg MReg) (mb : Bool)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    EuclideanSpace ℂ ((VReg × MReg) × HalvePBig VReg PReg) :=
  WithLp.toLp 2 fun z =>
    if z.snd.fst = false ∧ z.snd.snd.fst = mb ∧ z.snd.snd.snd.fst = V.v0 then
      w.ofLp (z.fst, z.snd.snd.snd.snd)
    else 0

private theorem embedHonest_unitaryLeft (V : QIPVerifier m VReg MReg) (mb : Bool)
    (U : unitaryGroup (VReg × MReg) ℂ) (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := HalvePBig VReg PReg) U) (embedHonest V mb w) =
      embedHonest V mb (unitaryEquiv (unitaryLeft (τ := PReg) U) w) := by
  ext ⟨vm, pb⟩
  rcases pb with ⟨tb, b, mv, p⟩
  let hpb : HalvePBig VReg PReg := (tb, b, mv, p)
  change (unitaryEquiv (unitaryLeft (τ := HalvePBig VReg PReg) U) (embedHonest V mb w)).ofLp
      (vm, hpb) = (embedHonest V mb (unitaryEquiv (unitaryLeft (τ := PReg) U) w)).ofLp (vm, hpb)
  rw [unitaryEquiv_unitaryLeft_apply]
  dsimp only [embedHonest, hpb]
  by_cases hcond : tb = false ∧ b = mb ∧ mv = V.v0
  · simp only [hcond, and_self, ↓reduceIte, unitaryEquiv_unitaryLeft_apply]
  · simp only [hcond, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : VReg × MReg => (0 : ℂ)) = 0 := rfl
    rw [hzero, map_zero]
    rfl

private theorem embedHonest_flipMsgB (V : QIPVerifier m VReg MReg)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryRight (ι := VReg) (flipMsgB (VReg := VReg) (MReg := MReg) (PReg := PReg)))
        (embedHonest V false w) =
      embedHonest V true w := by
  ext ⟨vm, pb⟩
  rcases pb with ⟨tb, b, mv, p⟩
  let hpb : HalvePBig VReg PReg := (tb, b, mv, p)
  change (unitaryEquiv (unitaryRight (ι := VReg)
      (flipMsgB (VReg := VReg) (MReg := MReg) (PReg := PReg))) (embedHonest V false w)).ofLp
      (vm, hpb) = (embedHonest V true w).ofLp (vm, hpb)
  rw [flipMsgB, unitaryRight_kronUnitary_one, unitaryEquiv_kronUnitary_one_left_apply,
    flipMsgBPBig, unitaryEquiv_permUnitary_apply]
  have hsymm : (flipMsgBPBigEquiv VReg PReg).symm hpb = (tb, !b, mv, p) := rfl
  rw [hsymm]
  dsimp only [hpb, embedHonest]
  cases b <;> simp

private theorem embedHonest_liftTurn_boolCtrl (V : QIPVerifier m VReg MReg) (mb : Bool)
    (U0 U1 : unitaryGroup (MReg × PReg) ℂ) (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv
        (unitaryRight (ι := VReg)
          (liftTurnQ
            (reindexUnitary (halveMPToBool VReg MReg PReg).symm
              (boolCtrlUnitary (kronUnitary 1 U0) (kronUnitary 1 U1)))))
        (embedHonest V mb w) =
      embedHonest V mb (unitaryEquiv (unitaryRight (ι := VReg) (if mb then U1 else U0)) w) := by
  ext ⟨⟨v, mm⟩, pb⟩
  rcases pb with ⟨tb, b, mv, p⟩
  let hpb : HalvePBig VReg PReg := (tb, b, mv, p)
  change (unitaryEquiv (unitaryRight (ι := VReg)
      (liftTurnQ (reindexUnitary (halveMPToBool VReg MReg PReg).symm
        (boolCtrlUnitary (kronUnitary 1 U0) (kronUnitary 1 U1))))) (embedHonest V mb w)).ofLp
      ((v, mm), hpb) =
    (embedHonest V mb (unitaryEquiv (unitaryRight (ι := VReg) (if mb then U1 else U0)) w)).ofLp
      ((v, mm), hpb)
  rw [unitaryEquiv_unitaryRight_apply, liftTurnQ, unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, halveMPToTrash, Equiv.symm_symm, hpb]
  rw [unitaryEquiv_kronUnitary_one_left_apply, unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, halveMPToBool, Equiv.symm_symm]
  rw [unitaryEquiv_boolCtrlUnitary_apply]
  by_cases hcond : tb = false ∧ b = mb ∧ mv = V.v0
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    dsimp only [embedHonest, hpb]
    have hstep (U : unitaryGroup (MReg × PReg) ℂ) :
        (unitaryEquiv (kronUnitary (1 : unitaryGroup VReg ℂ) U)
          (WithLp.toLp 2 fun x : VReg × MReg × PReg =>
            (embedHonest V b w).ofLp ((v, x.snd.fst), (false, b, x.fst, x.snd.snd)))).ofLp
          (V.v0, (mm, p)) =
        (unitaryEquiv (unitaryRight (ι := VReg) U) w).ofLp ((v, mm), p) := by
      rw [unitaryEquiv_kronUnitary_one_left_apply, unitaryEquiv_unitaryRight_apply]
      refine congrArg (fun u => (unitaryEquiv U u).ofLp (mm, p)) ?_
      ext ⟨m', p'⟩
      change (if false = false ∧ b = b ∧ V.v0 = V.v0 then w.ofLp ((v, m'), p') else 0) = _
      simp
    cases b with
    | false =>
      simp only [and_self, ↓reduceIte, Bool.false_eq_true]
      exact hstep U0
    | true =>
      simp only [and_self, ↓reduceIte]
      exact hstep U1
  · have hrhs : (embedHonest V mb
        (unitaryEquiv (unitaryRight (ι := VReg) (if mb then U1 else U0)) w)).ofLp
        ((v, mm), hpb) = 0 := by
      dsimp only [embedHonest, hpb]
      simp [hcond]
    rw [hrhs]
    have hzero : (WithLp.toLp 2 fun x : MReg × PReg =>
        (embedHonest V mb w).ofLp ((v, x.fst), (tb, b, mv, x.snd)) :
        EuclideanSpace ℂ (MReg × PReg)) = 0 := by
      ext ⟨m', p'⟩
      dsimp only [embedHonest]
      simp only [hcond, ↓reduceIte]
      rfl
    have hstep (U : unitaryGroup (MReg × PReg) ℂ) :
        (unitaryEquiv (kronUnitary (1 : unitaryGroup VReg ℂ) U)
          (WithLp.toLp 2 fun x : VReg × MReg × PReg =>
            (embedHonest V mb w).ofLp ((v, x.snd.fst), (tb, b, x.fst, x.snd.snd)))).ofLp
          (mv, (mm, p)) = 0 := by
      rw [unitaryEquiv_kronUnitary_one_left_apply]
      change (unitaryEquiv U (WithLp.toLp 2 fun x : MReg × PReg =>
          (embedHonest V mb w).ofLp ((v, x.fst), (tb, b, mv, x.snd)))).ofLp (mm, p) = 0
      rw [hzero, map_zero]
      rfl
    cases b
    · exact hstep U0
    · exact hstep U1

omit [DecidableEq PReg] in
private theorem measureProb_embedHonest (V : QIPVerifier m VReg MReg) (mb : Bool)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg))
    (Pred : VReg × MReg → Prop) [DecidablePred Pred] :
    measureProb (embedHonest V mb w)
        (univ.filter fun z : (VReg × MReg) × HalvePBig VReg PReg => Pred z.fst) =
      measureProb w (univ.filter fun z : (VReg × MReg) × PReg => Pred z.fst) := by
  unfold measureProb
  rw [Finset.sum_filter, Finset.sum_filter]
  let emb : ((VReg × MReg) × PReg) → (VReg × MReg) × HalvePBig VReg PReg :=
    fun z => (z.fst, (false, mb, V.v0, z.snd))
  have hsplit :
      (∑ z : (VReg × MReg) × HalvePBig VReg PReg,
          if Pred z.fst then ‖(embedHonest V mb w).ofLp z‖ ^ 2 else 0) =
        ∑ z ∈ univ.filter (fun z : (VReg × MReg) × HalvePBig VReg PReg =>
          z.snd.fst = false ∧ z.snd.snd.fst = mb ∧ z.snd.snd.snd.fst = V.v0),
            if Pred z.fst then ‖w.ofLp (z.fst, z.snd.snd.snd.snd)‖ ^ 2 else 0 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun z _ => ?_
    simp only [embedHonest]
    split_ifs <;> simp
  rw [hsplit]
  refine (Finset.sum_bij (fun z _ => emb z) ?_ ?_ ?_ ?_).symm
  · intro z _; exact mem_filter.mpr ⟨mem_univ _, rfl, rfl, rfl⟩
  · intro z₁ _ z₂ _ h
    rcases z₁ with ⟨vm₁, p₁⟩
    rcases z₂ with ⟨vm₂, p₂⟩
    change ((vm₁, (false, mb, V.v0, p₁)) : (VReg × MReg) × (Bool × Bool × VReg × PReg)) =
      (vm₂, (false, mb, V.v0, p₂)) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _, _, rfl⟩
    rfl
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rcases z with ⟨vm, pb⟩
    rcases pb with ⟨tb, b, mv, p⟩
    change tb = false ∧ b = mb ∧ mv = V.v0 at hz
    rcases hz with ⟨rfl, rfl, rfl⟩
    exact ⟨(vm, p), mem_univ _, rfl⟩
  · intro z _; rfl

private theorem honestHalveProver_midVec {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    halveMidVec (honestHalveProver hm P) =
      embedHonest V false
        (unitaryEquiv (unitaryRight (P.turn ⟨(m / 2) / 2 - 1, by omega⟩))
          (P.stateAfter ((m / 2) / 2 - 1) (by omega))) := by
  ext ⟨⟨v, mm⟩, pb⟩
  rcases pb with ⟨tb, b, mv, p⟩
  simp only [halveMidVec, honestHalveProver, embedHonest]
  by_cases htb : tb = false <;> by_cases hb : b = false <;> by_cases hmv : mv = V.v0 <;>
    simp [htb, hb, hmv]

private theorem honestHalveProver_back_lt {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    ∀ (k : ℕ) (hk : k < (m / 2) / 2),
      halveBackState (honestHalveProver hm P) k (Nat.le_of_lt hk) =
        embedHonest V false
          (unitaryEquiv (unitaryRight (P.turn ⟨(m / 2) / 2 - 1 - k, by omega⟩))
            (P.stateAfter ((m / 2) / 2 - 1 - k) (by omega)))
  | 0, _ => honestHalveProver_midVec hm P
  | k + 1, hk => by
      have hk_prev : k < (m / 2) / 2 := Nat.lt_of_succ_lt hk
      rw [halveBackState, honestHalveProver_back_lt hm P k hk_prev]
      dsimp only [honestHalveProver]
      rw [embedHonest_liftTurn_boolCtrl]
      simp only [Bool.false_eq_true, ↓reduceIte, hk_prev, ↓reduceDIte, embedHonest_unitaryLeft]
      congr 1
      rw [← unitaryRight_star, unitaryEquiv_star_cancel]
      have hst : P.stateAfter ((m / 2) / 2 - 1 - k) (by omega) =
          P.stateAfter (((m / 2) / 2 - 1 - (k + 1)) + 1) (by omega) := by
        congr 1
        omega
      rw [hst, UnitaryProver.stateAfter]
      have hfin : (⟨(m / 2) / 2 - (k + 1), by omega⟩ : Fin (m / 2 + 1)) =
          ⟨((m / 2) / 2 - 1 - (k + 1)) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, ← unitaryLeft_star, unitaryEquiv_star_cancel]

private theorem honestHalveProver_back_at_mid {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    halveBackState (honestHalveProver hm P) ((m / 2) / 2) le_rfl =
      embedHonest V false P.initVec := by
  have hmid_pos : 1 ≤ (m / 2) / 2 := by omega
  set k := (m / 2) / 2 - 1
  have hk_succ : k + 1 = (m / 2) / 2 := Nat.sub_add_cancel hmid_pos
  have hback : halveBackState (honestHalveProver hm P) ((m / 2) / 2) le_rfl =
      halveBackState (honestHalveProver hm P) (k + 1) (le_of_eq hk_succ) := by
    congr 1
    exact hk_succ.symm
  rw [hback, halveBackState, honestHalveProver_back_lt hm P k (by omega)]
  dsimp only [honestHalveProver]
  rw [embedHonest_liftTurn_boolCtrl]
  have hk_lt : k < (m / 2) / 2 := by omega
  simp only [Bool.false_eq_true, ↓reduceIte, hk_lt, ↓reduceDIte, embedHonest_unitaryLeft]
  congr 1
  rw [← unitaryRight_star, unitaryEquiv_star_cancel]
  have hst : P.stateAfter ((m / 2) / 2 - 1 - k) (by omega) = P.stateAfter 0 (Nat.zero_le _) := by
    congr 1
    omega
  rw [hst, UnitaryProver.stateAfter]
  have hfin : (⟨(m / 2) / 2 - (k + 1), by omega⟩ : Fin (m / 2 + 1)) = ⟨0, Nat.succ_pos _⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hfin, ← unitaryLeft_star, unitaryEquiv_star_cancel]

private theorem honestHalveProver_fwd {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    ∀ (k : ℕ) (hk : k ≤ halveMessages m / 2),
      halveFwdState (honestHalveProver hm P) k hk =
        embedHonest V true (P.stateAfter ((m / 2) / 2 + k) (by
          have := halveMessages_div_two m; omega))
  | 0, _ => by
      rw [halveFwdState, honestHalveProver_midVec, embedHonest_flipMsgB, embedHonest_unitaryLeft]
      congr 1
      have hmid_pos : 1 ≤ (m / 2) / 2 := by omega
      have hst : P.stateAfter ((m / 2) / 2 + 0) (by omega) =
          P.stateAfter (((m / 2) / 2 - 1) + 1) (by omega) := by
        congr 1
        omega
      rw [hst, UnitaryProver.stateAfter]
      have hfin : (⟨(m / 2) / 2, by omega⟩ : Fin (m / 2 + 1)) =
          ⟨((m / 2) / 2 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
  | k + 1, hk => by
      rw [halveFwdState, honestHalveProver_fwd hm P k (Nat.le_of_succ_le hk)]
      dsimp only [honestHalveProver]
      rw [embedHonest_liftTurn_boolCtrl]
      simp only [↓reduceIte, embedHonest_unitaryLeft]
      congr 1

private theorem measureProb_initVec_eq_one {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) :
    measureProb P.initVec
        (univ.filter fun z : (VReg × MReg) × PReg =>
          z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)) = 1 := by
  have hcompl :
      measureProb P.initVec
          (univ.filter fun z : (VReg × MReg) × PReg =>
            z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0))ᶜ = 0 := by
    unfold measureProb
    refine sum_eq_zero fun z hz => ?_
    simp only [mem_compl, mem_filter, mem_univ, true_and] at hz
    have hzero : P.initVec.ofLp z = 0 := by
      unfold UnitaryProver.initVec
      split_ifs with hmod
      · rcases z with ⟨⟨v, mm⟩, p⟩
        have hv : v ≠ V.v0 := by
          intro hv; apply hz; exact ⟨hv, fun h0 => by omega⟩
        simp [reindexVec_apply, prodState_apply, ket_apply, hv]
      · rcases z with ⟨⟨v, mm⟩, p⟩
        have hne : ((v, mm), p) ≠ ((V.v0, V.m0), P.p0) := by
          intro heq
          simp only [Prod.mk.injEq] at heq
          exact hz ⟨heq.1.1, fun _ => heq.1.2⟩
        simp [ket_apply, hne]
    simp [hzero]
  have h := measureProb_compl P.initVec
    (univ.filter fun z : (VReg × MReg) × PReg =>
      z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0))
  rw [hcompl, P.norm_initVec, one_pow] at h
  linarith

/-- Exact acceptance probability of the honest prover for `halveVerifier V hm`. -/
private theorem halveVerifier_honest_acceptProb (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) :
    (honestHalveProver hm P).acceptProb = (1 + P.acceptProb) / 2 := by
  rw [halveVerifier_acceptProb_eq, honestHalveProver_back_at_mid, honestHalveProver_fwd]
  have h1 :
      measureProb (embedHonest V false P.initVec)
          (univ.filter fun z : (VReg × MReg) × HalvePBig VReg PReg =>
            z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)) = 1 := by
    rw [measureProb_embedHonest V false P.initVec
      (fun vm => vm.fst = V.v0 ∧ (m % 2 = 0 → vm.snd = V.m0))]
    exact measureProb_initVec_eq_one P
  have h2 :
      acceptProbVec V.acc
          (embedHonest V true (P.stateAfter ((m / 2) / 2 + halveMessages m / 2) (by
            have := halveMessages_div_two m; omega))) = P.acceptProb := by
    unfold acceptProbVec UnitaryProver.acceptProb UnitaryProver.finalState
    rw [measureProb_embedHonest V true _ (fun vm => vm.fst ∈ V.acc)]
    congr 2
    have := halveMessages_div_two m
    omega
  rw [h1, h2]

/-- Completeness of one single-instance finite-dimensional round-halving step toward #12378: if
`P` achieves acceptance probability at least `c` against `V`, then there exists a unitary prover on
the same private register `PReg` achieving at least `(1 + c) / 2` against `halveVerifier V hm`. -/
theorem halveVerifier_completeness (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) {c : ℝ} (hc : c ≤ P.acceptProb) :
    ∃ Q : UnitaryProver (halveVerifier V hm) PReg, (1 + c) / 2 ≤ Q.acceptProb := by
  refine ⟨honestHalveProver hm P, ?_⟩
  rw [halveVerifier_honest_acceptProb]
  linarith

/-- Perfect completeness (`P.acceptProb = 1`) is preserved by `halveVerifier`. -/
private theorem halveVerifier_completeness_one (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (P : UnitaryProver V PReg) (hP : P.acceptProb = 1) :
    ∃ Q : UnitaryProver (halveVerifier V hm) PReg, Q.acceptProb = 1 := by
  refine ⟨honestHalveProver hm P, ?_⟩
  rw [halveVerifier_honest_acceptProb, hP]
  norm_num

/-- Optimal unitary value lower bound under `halveVerifier`. -/
private theorem halveVerifier_value_ge (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    (1 + qipUnitaryValue V) / 2 ≤ qipUnitaryValue (halveVerifier V hm) := by
  have hle : qipUnitaryValue V ≤ 2 * qipUnitaryValue (halveVerifier V hm) - 1 := by
    rw [qipUnitaryValue_le_iff]
    intro d P
    have hQ := acceptProb_le_qipUnitaryValue (halveVerifier V hm) (honestHalveProver hm P)
    rw [halveVerifier_honest_acceptProb] at hQ
    linarith
  linarith

/-- Optimal unitary value `1` is preserved by `halveVerifier`. -/
private theorem halveVerifier_value_eq_one (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    (hV : qipUnitaryValue V = 1) :
    qipUnitaryValue (halveVerifier V hm) = 1 := by
  have hge := halveVerifier_value_ge V hm
  rw [hV] at hge
  have hle := qipUnitaryValue_le_one (halveVerifier V hm)
  linarith

/-! #### Soundness of `halveVerifier` -/

/-- Folded protocol unitary `V_t T_{t-1} ⋯ T_0 V_0` on `(VReg × MReg) × PReg`. -/
private noncomputable def protocolUnitary (V : QIPVerifier m VReg MReg)
    (turns : Fin (m / 2) → unitaryGroup (MReg × PReg) ℂ) :
    (t : ℕ) → t ≤ m / 2 → unitaryGroup ((VReg × MReg) × PReg) ℂ
  | 0, _ => unitaryLeft (V.step ⟨0, Nat.succ_pos _⟩)
  | t + 1, ht =>
      unitaryLeft (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) *
        unitaryRight (turns ⟨t, ht⟩) *
        protocolUnitary V turns t (Nat.le_of_succ_le ht)

private theorem stateAfter_eq_protocolUnitary {V : QIPVerifier m VReg MReg}
    (P : UnitaryProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      P.stateAfter t ht = unitaryEquiv (protocolUnitary V P.turn t ht) P.initVec
  | 0, _ => rfl
  | t + 1, ht => by
      rw [UnitaryProver.stateAfter, stateAfter_eq_protocolUnitary P t (Nat.le_of_succ_le ht),
        protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul]

/-- Simulated prover turns on `MReg × HalvePBig VReg PReg` derived from a prover `Q` against
`halveVerifier V hm`. -/
private noncomputable def simHalveTurns {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (Q : UnitaryProver (halveVerifier V hm) PReg)
    (t : Fin (m / 2)) : unitaryGroup (MReg × HalvePBig VReg PReg) ℂ :=
  let mid := (m / 2) / 2
  if hlt : t.val + 1 < mid then
    star (liftTurnQ (Q.turn ⟨mid - 1 - t.val, by have := halveMessages_div_two m; omega⟩))
  else if heq : t.val + 1 = mid then
    flipMsgB * star (liftTurnQ (Q.turn ⟨0, by have := halveMessages_div_two m; omega⟩))
  else
    liftTurnQ (Q.turn ⟨t.val - mid, by have := halveMessages_div_two m; omega⟩)

private theorem protocolUnitary_simHalve_lt_mid {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (t : ℕ) (ht : t < (m / 2) / 2),
      unitaryEquiv (protocolUnitary V (simHalveTurns hm Q) t (by omega))
          (halveBackState Q ((m / 2) / 2) le_rfl) =
        unitaryEquiv
          (unitaryRight (ι := VReg)
            (liftTurnQ (Q.turn ⟨(m / 2) / 2 - 1 - t, by
              have := halveMessages_div_two m; omega⟩)))
          (halveBackState Q ((m / 2) / 2 - 1 - t) (by omega))
  | 0, _ => by
      have hmid_pos : 1 ≤ (m / 2) / 2 := by omega
      have hback : halveBackState Q ((m / 2) / 2) le_rfl =
          halveBackState Q (((m / 2) / 2 - 1) + 1) (by omega) := by
        congr 1
        omega
      rw [protocolUnitary, hback, halveBackState]
      have hfin : (⟨(m / 2) / 2 - (((m / 2) / 2 - 1) + 1), by omega⟩ : Fin (m / 2 + 1)) =
          ⟨0, Nat.succ_pos _⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, ← unitaryLeft_star, unitaryEquiv_cancel_star]
      congr 3
  | t + 1, ht => by
      have ht_prev : t < (m / 2) / 2 := Nat.lt_of_succ_lt ht
      rw [protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        protocolUnitary_simHalve_lt_mid hm Q t ht_prev]
      have hturn : simHalveTurns hm Q ⟨t, by omega⟩ =
          star (liftTurnQ (Q.turn ⟨(m / 2) / 2 - 1 - t, by
            have := halveMessages_div_two m; omega⟩)) := by
        unfold simHalveTurns
        simp only [ht, ↓reduceDIte]
      rw [hturn, ← unitaryRight_star, unitaryEquiv_star_cancel]
      have hback : halveBackState Q ((m / 2) / 2 - 1 - t) (by omega) =
          halveBackState Q (((m / 2) / 2 - 1 - (t + 1)) + 1) (by omega) := by
        congr 1
        omega
      rw [hback, halveBackState]
      have hfin : (⟨(m / 2) / 2 - (((m / 2) / 2 - 1 - (t + 1)) + 1), by omega⟩ : Fin (m / 2 + 1)) =
          ⟨t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, ← unitaryLeft_star, unitaryEquiv_cancel_star]

private theorem protocolUnitary_simHalve_ge_mid {V : QIPVerifier m VReg MReg} (hm : 4 ≤ m)
    (Q : UnitaryProver (halveVerifier V hm) PReg) :
    ∀ (k : ℕ) (hk : k ≤ halveMessages m / 2),
      unitaryEquiv
          (protocolUnitary V (simHalveTurns hm Q) ((m / 2) / 2 + k) (by
            have := halveMessages_div_two m; omega))
          (halveBackState Q ((m / 2) / 2) le_rfl) =
        halveFwdState Q k hk
  | 0, _ => by
      have hmid_pos : 1 ≤ (m / 2) / 2 := by omega
      set t := (m / 2) / 2 - 1
      have ht_succ : t + 1 = (m / 2) / 2 := Nat.sub_add_cancel hmid_pos
      have hprot : protocolUnitary V (simHalveTurns hm Q) ((m / 2) / 2 + 0) (by omega) =
          protocolUnitary V (simHalveTurns hm Q) (t + 1) (by omega) := by
        congr 1
        omega
      rw [hprot, protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        protocolUnitary_simHalve_lt_mid hm Q t (by omega)]
      have hturn : simHalveTurns hm Q ⟨t, by omega⟩ =
          flipMsgB * star (liftTurnQ (Q.turn ⟨0, by
            have := halveMessages_div_two m; omega⟩)) := by
        unfold simHalveTurns
        simp only [ht_succ, lt_irrefl, ↓reduceDIte]
      have hidx0 : (m / 2) / 2 - 1 - t = 0 := by omega
      have hback0 : halveBackState Q ((m / 2) / 2 - 1 - t) (by omega) = halveMidVec Q := by
        have h : halveBackState Q ((m / 2) / 2 - 1 - t) (by omega) =
            halveBackState Q 0 (Nat.zero_le _) := by
          congr 1
        rw [h, halveBackState]
      have hq0 : (⟨(m / 2) / 2 - 1 - t, by have := halveMessages_div_two m; omega⟩ :
          Fin (halveMessages m / 2)) = ⟨0, by have := halveMessages_div_two m; omega⟩ :=
        Fin.ext hidx0
      rw [hturn, hq0, hback0, unitaryRight_mul, unitaryEquiv_mul, ← unitaryRight_star,
        unitaryEquiv_star_cancel]
      have hfin : (⟨t + 1, by omega⟩ : Fin (m / 2 + 1)) = ⟨(m / 2) / 2, by omega⟩ :=
        Fin.ext ht_succ
      rw [hfin, halveFwdState]
  | k + 1, hk => by
      change unitaryEquiv (protocolUnitary V (simHalveTurns hm Q) (((m / 2) / 2 + k) + 1) _) _ = _
      rw [protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul,
        protocolUnitary_simHalve_ge_mid hm Q k (Nat.le_of_succ_le hk)]
      have hturn : simHalveTurns hm Q ⟨(m / 2) / 2 + k, by
            have := halveMessages_div_two m; omega⟩ =
          liftTurnQ (Q.turn ⟨k, hk⟩) := by
        unfold simHalveTurns
        have hnlt : ¬ ((m / 2) / 2 + k + 1 < (m / 2) / 2) := by omega
        have hneq : ¬ ((m / 2) / 2 + k + 1 = (m / 2) / 2) := by omega
        simp only [hnlt, hneq, ↓reduceDIte]
        congr 3
        omega
      rw [hturn, halveFwdState]
      rfl

/-- Normalized coordinate projection of `ψ` onto a subset `S` of positive measurement weight. -/
private theorem exists_normalized_projection {α : Type*} [Fintype α]
    (ψ : EuclideanSpace ℂ α) (S : Finset α) (hp_pos : 0 < measureProb ψ S) :
    ∃ φ : EuclideanSpace ℂ α,
      ‖φ‖ = 1 ∧ (∀ z ∉ S, φ.ofLp z = 0) ∧ ‖⟪φ, ψ⟫_ℂ‖ ^ 2 = measureProb ψ S := by
  classical
  set p := measureProb ψ S
  have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  let φ : EuclideanSpace ℂ α :=
    WithLp.toLp 2 fun z => if z ∈ S then (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * ψ.ofLp z else 0
  have hnorm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 :
          ∑ z : α, ‖φ.ofLp z‖ ^ 2 = ∑ z ∈ S, ((Real.sqrt p)⁻¹) ^ 2 * ‖ψ.ofLp z‖ ^ 2 := by
        rw [show S = univ.filter (· ∈ S) by ext z; simp, Finset.sum_filter]
        refine sum_congr rfl fun z _ => ?_
        simp only [φ]
        split_ifs
        · rw [norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsqrt_pos))]
        · simp
      rw [h1, ← Finset.mul_sum]
      change ((Real.sqrt p)⁻¹) ^ 2 * p = 1
      rw [inv_pow, Real.sq_sqrt hp_nonneg, inv_mul_cancel₀ (ne_of_gt hp_pos)]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hsq)
  have hsupp : ∀ z ∉ S, φ.ofLp z = 0 := fun z hz => by simp [φ, hz]
  have hinner_sq : ‖⟪φ, ψ⟫_ℂ‖ ^ 2 = p := by
    have hinner : ⟪φ, ψ⟫_ℂ = ((Real.sqrt p : ℝ) : ℂ) := by
      rw [PiLp.inner_apply]
      have h1 :
          ∑ z : α, ⟪φ.ofLp z, ψ.ofLp z⟫_ℂ =
            ∑ z ∈ S, (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
        rw [show S = univ.filter (· ∈ S) by ext z; simp, Finset.sum_filter]
        refine sum_congr rfl fun z _ => ?_
        simp only [φ]
        split_ifs
        · simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
          rw [show ψ.ofLp z * ((((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.ofLp z)) =
              (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (ψ.ofLp z * (starRingEnd ℂ) (ψ.ofLp z)) by ring,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp
      rw [h1, ← Finset.mul_sum, ← Complex.ofReal_sum]
      change (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (p : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      calc (Real.sqrt p)⁻¹ * p
          = (Real.sqrt p)⁻¹ * (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp_nonneg]
        _ = Real.sqrt p := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_mul]
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsqrt_pos), Real.sq_sqrt hp_nonneg]
  exact ⟨φ, hnorm, hsupp, hinner_sq⟩

/-- Any unit state supported on valid initial `(v0, m0?)` configurations is realizable as the
initial input to a unitary prover executing fixed turns `turns` against `V` (for `2 ≤ m`). -/
private theorem exists_prover_finalState_eq_protocolUnitary {V : QIPVerifier m VReg MReg}
    (hm : 2 ≤ m) [Nonempty PReg] (turns : Fin (m / 2) → unitaryGroup (MReg × PReg) ℂ)
    {ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)} (hnorm : ‖ψ‖ = 1)
    (hsupp : ∀ z : (VReg × MReg) × PReg,
      ¬ (z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)) → ψ.ofLp z = 0) :
    ∃ P : UnitaryProver V PReg,
      P.finalState = unitaryEquiv (protocolUnitary V turns (m / 2) le_rfl) ψ := by
  obtain ⟨p0⟩ := ‹Nonempty PReg›
  by_cases hodd : m % 2 = 1
  · let initS : EuclideanSpace ℂ (MReg × PReg) :=
      WithLp.toLp 2 fun mp => ψ.ofLp ((V.v0, mp.fst), mp.snd)
    have hinit_eq :
        reindexVec (Equiv.prodAssoc VReg MReg PReg).symm (prodState (ket V.v0) initS) = ψ := by
      ext ⟨⟨v, mm⟩, pb⟩
      simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, prodState_apply,
        ket_apply, initS]
      by_cases hv : v = V.v0
      · subst hv
        simp
      · simp only [hv, ↓reduceIte, zero_mul]
        exact (hsupp ((v, mm), pb) fun h => hv h.1).symm
    have hnorm_initS : ‖initS‖ = 1 := by
      have h := congrArg (fun v => ‖v‖) hinit_eq
      rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, one_mul, hnorm] at h
      exact h
    let P : UnitaryProver V PReg :=
      { p0 := p0, initState := initS, norm_initState := hnorm_initS, turn := turns }
    refine ⟨P, ?_⟩
    rw [UnitaryProver.finalState, stateAfter_eq_protocolUnitary]
    have hinitV : P.initVec = ψ := by
      simp only [UnitaryProver.initVec, hodd, ↓reduceIte, P, hinit_eq]
    rw [hinitV]
  · have heven : m % 2 = 0 := by omega
    let ξ : EuclideanSpace ℂ PReg := WithLp.toLp 2 fun pb => ψ.ofLp ((V.v0, V.m0), pb)
    have htensor_eq : prodState (ket (V.v0, V.m0)) ξ = ψ := by
      ext ⟨⟨v, mm⟩, pb⟩
      simp only [prodState_apply, ket_apply, Prod.mk.injEq, ξ]
      by_cases hvm : v = V.v0 ∧ mm = V.m0
      · rcases hvm with ⟨rfl, rfl⟩
        simp
      · simp only [hvm, ↓reduceIte, zero_mul]
        exact (hsupp ((v, mm), pb) fun h => hvm ⟨h.1, h.2 heven⟩).symm
    have hnorm_ξ : ‖ξ‖ = 1 := by
      have h := congrArg (fun v => ‖v‖) htensor_eq
      rw [norm_prodState, norm_ket, one_mul, hnorm] at h
      exact h
    obtain ⟨U_prep, hU_prep⟩ := exists_unitary_ket_eq p0 hnorm_ξ
    let turns' : Fin (m / 2) → unitaryGroup (MReg × PReg) ℂ := fun t =>
      if t.val = 0 then turns t * kronUnitary 1 U_prep else turns t
    let P : UnitaryProver V PReg :=
      { p0 := p0, initState := ket (V.m0, p0), norm_initState := norm_ket _, turn := turns' }
    have hstate_ge1 : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht : t ≤ m / 2),
        P.stateAfter t ht = unitaryEquiv (protocolUnitary V turns t ht) ψ := by
      intro t
      induction t with
      | zero => intro ht1; omega
      | succ k ih =>
          intro _ ht
          cases k with
          | zero =>
              have hinitV : P.initVec = ket ((V.v0, V.m0), p0) := by
                simp only [UnitaryProver.initVec, hodd, ↓reduceIte, P]
              have ht0 : P.turn ⟨0, ht⟩ = turns ⟨0, ht⟩ * kronUnitary 1 U_prep := by
                simp only [P, turns', ↓reduceIte]
              rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, hinitV, ht0,
                unitaryRight_mul, unitaryEquiv_mul, unitaryEquiv_unitaryRight_one_comm_left,
                unitaryEquiv_unitaryRight_one_ket, hU_prep, htensor_eq, protocolUnitary,
                protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul]
          | succ k' =>
              have htk : P.turn ⟨k' + 1, ht⟩ = turns ⟨k' + 1, ht⟩ := by
                simp only [P, turns', Nat.succ_ne_zero, ↓reduceIte]
              rw [UnitaryProver.stateAfter, ih (by omega) (Nat.le_of_succ_le ht), htk]
              conv_rhs => rw [protocolUnitary, unitaryEquiv_mul, unitaryEquiv_mul]
    exact ⟨P, hstate_ge1 (m / 2) (by omega) le_rfl⟩

/-- Soundness of one single-instance finite-dimensional round-halving step toward #12378: if
`qipUnitaryValue V ≤ s`, then `qipUnitaryValue (halveVerifier V hm) ≤ (1 + √s) / 2`. -/
theorem halveVerifier_soundness (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m)
    {s : ℝ} (hV : qipUnitaryValue V ≤ s) :
    qipUnitaryValue (halveVerifier V hm) ≤ (1 + Real.sqrt s) / 2 := by
  rw [qipUnitaryValue_le_iff]
  intro d Q
  let PBig := HalvePBig VReg (Fin (d + 1))
  have : Nonempty PBig := ⟨(false, false, V.v0, Q.p0)⟩
  set ψ_back := halveBackState Q ((m / 2) / 2) le_rfl
  set ψ_fwd := halveFwdState Q (halveMessages m / 2) le_rfl
  set S_init : Finset ((VReg × MReg) × PBig) :=
    univ.filter fun z => z.fst.fst = V.v0 ∧ (m % 2 = 0 → z.fst.snd = V.m0)
  set p_false := measureProb ψ_back S_init
  rw [halveVerifier_acceptProb_eq]
  have hp_nonneg : 0 ≤ p_false := measureProb_nonneg ψ_back S_init
  by_cases hp0 : p_false = 0
  · have hfwd_le : acceptProbVec V.acc ψ_fwd ≤ 1 :=
      acceptProbVec_le_one V.acc (norm_halveFwdState Q (halveMessages m / 2) le_rfl)
    have hsqrt_nonneg : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
    change (p_false + acceptProbVec V.acc ψ_fwd) / 2 ≤ (1 + Real.sqrt s) / 2
    linarith
  · obtain ⟨ψ_valid, hnorm_valid, hsupp_valid, hinner_sq⟩ :=
      exists_normalized_projection ψ_back S_init (lt_of_le_of_ne hp_nonneg (Ne.symm hp0))
    let U_full := protocolUnitary V (simHalveTurns hm Q) (m / 2) le_rfl
    have hU_back : unitaryEquiv U_full ψ_back = ψ_fwd := by
      have heq : (m / 2) / 2 + halveMessages m / 2 = m / 2 := by
        have := halveMessages_div_two m
        omega
      have hU : U_full = protocolUnitary V (simHalveTurns hm Q)
          ((m / 2) / 2 + halveMessages m / 2) (le_of_eq heq) := by
        unfold U_full
        congr 1
        exact heq.symm
      rw [hU]
      exact protocolUnitary_simHalve_ge_mid hm Q (halveMessages m / 2) le_rfl
    set y := unitaryEquiv U_full ψ_valid
    have hy_norm : ‖y‖ = 1 := by simp only [y, LinearIsometryEquiv.norm_map, hnorm_valid]
    have hx_norm : ‖ψ_fwd‖ = 1 := norm_halveFwdState Q (halveMessages m / 2) le_rfl
    have hinner_yx : ‖⟪y, ψ_fwd⟫_ℂ‖ ^ 2 = p_false := by
      rw [← hU_back]
      simpa only [y, LinearIsometryEquiv.inner_map_map] using hinner_sq
    have hy_prob : acceptProbVec V.acc y ≤ s := by
      obtain ⟨P_sim, hP_sim⟩ := exists_prover_finalState_eq_protocolUnitary (V := V) (by omega)
        (simHalveTurns hm Q) hnorm_valid fun z hz =>
          hsupp_valid z (fun hmem => hz (mem_filter.mp hmem).2)
      change P_sim.finalState = y at hP_sim
      rw [← hP_sim]
      exact (acceptProb_le_qipUnitaryValue V P_sim).trans hV
    have hbound := half_add_measureProb_le_one_add_sqrt_div_two hx_norm hy_norm
      (univ.filter fun z : (VReg × MReg) × PBig => z.fst.fst ∈ V.acc) hy_prob
    rw [hinner_yx] at hbound
    exact hbound

end HalvingVerifier

/-! ### Exact padding of `m ∈ {1, 2, 3}` verifiers to `3` messages -/

section PadToThree

universe u

variable {VReg MReg : Type u} {PReg : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg]

/-- Pad a `1`-message verifier to `3` messages by appending an identity final step. -/
private noncomputable def padOneToThreeVerifier (V : QIPVerifier 1 VReg MReg) :
    QIPVerifier 3 VReg MReg where
  v0 := V.v0
  m0 := V.m0
  acc := V.acc
  step t := if t.val = 0 then V.step ⟨0, Nat.succ_pos _⟩ else 1

private theorem padOneToThreeVerifier_prover_to (V : QIPVerifier 1 VReg MReg)
    (P : UnitaryProver V PReg) :
    ∃ Q : UnitaryProver (padOneToThreeVerifier V) PReg, Q.acceptProb = P.acceptProb := by
  let Q : UnitaryProver (padOneToThreeVerifier V) PReg :=
    { p0 := P.p0
      initState := P.initState
      norm_initState := P.norm_initState
      turn := fun _ => 1 }
  refine ⟨Q, ?_⟩
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  have h0 : Q.stateAfter 0 (Nat.zero_le _) = P.stateAfter 0 le_rfl := by
    simp only [UnitaryProver.stateAfter, UnitaryProver.initVec, padOneToThreeVerifier, Q,
      ↓reduceIte]
  have h1 : Q.stateAfter 1 le_rfl = P.stateAfter 0 le_rfl := by
    change Q.stateAfter (0 + 1) le_rfl = P.stateAfter 0 le_rfl
    conv_lhs => rw [UnitaryProver.stateAfter]
    rw [h0]
    have hstep1 : (padOneToThreeVerifier V).step ⟨1, by omega⟩ = 1 := rfl
    have hturn0 : Q.turn ⟨0, by omega⟩ = 1 := rfl
    rw [hstep1, hturn0, unitaryRight_one, unitaryLeft_one, unitaryEquiv_one, unitaryEquiv_one]
  exact congrArg (acceptProbVec V.acc) h1

private theorem padOneToThreeVerifier_prover_from (V : QIPVerifier 1 VReg MReg)
    (Q : UnitaryProver (padOneToThreeVerifier V) PReg) :
    ∃ P : UnitaryProver V PReg, P.acceptProb = Q.acceptProb := by
  let P : UnitaryProver V PReg :=
    { p0 := Q.p0
      initState := Q.initState
      norm_initState := Q.norm_initState
      turn := fun t => Fin.elim0 t }
  refine ⟨P, ?_⟩
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  have h0 : Q.stateAfter 0 (Nat.zero_le _) = P.stateAfter 0 le_rfl := by
    simp only [UnitaryProver.stateAfter, UnitaryProver.initVec, padOneToThreeVerifier, P,
      ↓reduceIte]
  have h1 : Q.stateAfter 1 le_rfl =
      unitaryEquiv (unitaryRight (Q.turn ⟨0, by omega⟩)) (P.stateAfter 0 le_rfl) := by
    change Q.stateAfter (0 + 1) le_rfl = _
    conv_lhs => rw [UnitaryProver.stateAfter]
    rw [h0]
    have hstep1 : (padOneToThreeVerifier V).step ⟨1, by omega⟩ = 1 := rfl
    rw [hstep1, unitaryLeft_one, unitaryEquiv_one]
  change acceptProbVec V.acc (P.stateAfter 0 le_rfl) = acceptProbVec V.acc (Q.stateAfter 1 le_rfl)
  rw [h1, acceptProbVec_unitaryRight]

private theorem padOneToThreeVerifier_value (V : QIPVerifier 1 VReg MReg) :
    qipUnitaryValue (padOneToThreeVerifier V) = qipUnitaryValue V := by
  apply le_antisymm
  · rw [qipUnitaryValue_le_iff]
    intro d Q
    obtain ⟨P, hP⟩ := padOneToThreeVerifier_prover_from V Q
    rw [← hP]
    exact acceptProb_le_qipUnitaryValue V P
  · rw [qipUnitaryValue_le_iff]
    intro d P
    obtain ⟨Q, hQ⟩ := padOneToThreeVerifier_prover_to V P
    rw [← hQ]
    exact acceptProb_le_qipUnitaryValue (padOneToThreeVerifier V) Q

/-- Swap the private ancilla `trash_m` with the message register `msg_m`. -/
private def padTwoSwapEquiv (VReg MReg : Type*) :
    (VReg × MReg) × MReg ≃ (VReg × MReg) × MReg where
  toFun := fun ((v, tm), mm) => ((v, mm), tm)
  invFun := fun ((v, tm), mm) => ((v, mm), tm)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex `(VReg × MReg) × MReg` to `MReg × (VReg × MReg)` isolating `trash_m`. -/
private def padTwoVMToTrash (VReg MReg : Type*) :
    (VReg × MReg) × MReg ≃ MReg × (VReg × MReg) where
  toFun := fun ((v, tm), mm) => (tm, (v, mm))
  invFun := fun (tm, (v, mm)) => ((v, tm), mm)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lift a unitary on `VReg × MReg` to act on `(v, msg_m)` of `(VReg × MReg) × MReg` trivially on
`trash_m`. -/
private noncomputable def padTwoLiftVM (U : unitaryGroup (VReg × MReg) ℂ) :
    unitaryGroup ((VReg × MReg) × MReg) ℂ :=
  reindexUnitary (padTwoVMToTrash VReg MReg).symm (kronUnitary (1 : unitaryGroup MReg ℂ) U)

/-- Pad a `2`-message verifier to `3` messages by swapping the prover's initial message into a
discarded ancilla `trash_m` and running `V` on `(v, msg_m)`. -/
private noncomputable def padTwoToThreeVerifier (V : QIPVerifier 2 VReg MReg) :
    QIPVerifier 3 (VReg × MReg) MReg where
  v0 := (V.v0, V.m0)
  m0 := V.m0
  acc := univ.filter fun s => s.fst ∈ V.acc
  step t :=
    if t.val = 0 then
      padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) * permUnitary (padTwoSwapEquiv VReg MReg)
    else
      padTwoLiftVM (V.step ⟨1, by omega⟩)

/-- Reindex `((VReg × MReg) × MReg) × PReg` to `(VReg × MReg) × (MReg × PReg)` moving `trash_m`
into the prover register. -/
private def padTwoStateEquiv (VReg MReg PReg : Type*) :
    ((VReg × MReg) × MReg) × PReg ≃ (VReg × MReg) × (MReg × PReg) where
  toFun x := ((x.fst.fst.fst, x.fst.snd), (x.fst.fst.snd, x.snd))
  invFun y := (((y.fst.fst, y.snd.fst), y.fst.snd), y.snd.snd)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindex `MReg × (MReg × PReg)` to `MReg × (MReg × PReg)` swapping `msg_m` and `trash_m`. -/
private def padTwoMPToTrash (MReg PReg : Type*) :
    MReg × (MReg × PReg) ≃ MReg × (MReg × PReg) where
  toFun x := (x.snd.fst, (x.fst, x.snd.snd))
  invFun y := (y.snd.fst, (y.fst, y.snd.snd))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem padTwo_reindex_unitaryLeft (U : unitaryGroup (VReg × MReg) ℂ)
    (ψ : EuclideanSpace ℂ (((VReg × MReg) × MReg) × PReg)) :
    reindexVec (padTwoStateEquiv VReg MReg PReg)
        (unitaryEquiv (unitaryLeft (τ := PReg) (padTwoLiftVM U)) ψ) =
      unitaryEquiv (unitaryLeft (τ := MReg × PReg) U)
        (reindexVec (padTwoStateEquiv VReg MReg PReg) ψ) := by
  ext ⟨⟨v, mm⟩, ⟨tm, p⟩⟩
  simp only [reindexVec_apply, padTwoStateEquiv, Equiv.coe_fn_symm_mk]
  rw [unitaryEquiv_unitaryLeft_apply, unitaryEquiv_unitaryLeft_apply, padTwoLiftVM,
    unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, padTwoVMToTrash, Equiv.symm_symm]
  rw [unitaryEquiv_kronUnitary_one_left_apply]
  congr 1

private theorem padTwo_reindex_unitaryRight (U : unitaryGroup (MReg × PReg) ℂ)
    (ψ : EuclideanSpace ℂ (((VReg × MReg) × MReg) × PReg)) :
    reindexVec (padTwoStateEquiv VReg MReg PReg)
        (unitaryEquiv (unitaryRight (ι := VReg × MReg) U) ψ) =
      unitaryEquiv
        (unitaryRight (ι := VReg)
          (reindexUnitary (padTwoMPToTrash MReg PReg).symm
            (kronUnitary (1 : unitaryGroup MReg ℂ) U)))
        (reindexVec (padTwoStateEquiv VReg MReg PReg) ψ) := by
  ext ⟨⟨v, mm⟩, ⟨tm, p⟩⟩
  simp only [reindexVec_apply, padTwoStateEquiv, Equiv.coe_fn_symm_mk]
  rw [unitaryEquiv_unitaryRight_apply, unitaryEquiv_unitaryRight_apply,
    unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, padTwoMPToTrash, Equiv.symm_symm]
  rw [unitaryEquiv_kronUnitary_one_left_apply]
  congr 1

omit [DecidableEq PReg] in
private theorem padTwo_acceptProbVec_reindex (acc : Finset VReg)
    (ψ : EuclideanSpace ℂ (((VReg × MReg) × MReg) × PReg)) :
    acceptProbVec (univ.filter fun s : VReg × MReg => s.fst ∈ acc) ψ =
      acceptProbVec acc (reindexVec (padTwoStateEquiv VReg MReg PReg) ψ) := by
  unfold acceptProbVec measureProb
  let e := padTwoStateEquiv VReg MReg PReg
  refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact hy
  · intro x _
    simp [e, reindexVec_apply]

/-- Embed a state on `(VReg × MReg) × PReg` into `((VReg × MReg) × MReg) × PReg` with the
discarded ancilla `trash_m` set to `m0`. -/
private noncomputable def padTwoEmbed (m0 : MReg) (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    EuclideanSpace ℂ (((VReg × MReg) × MReg) × PReg) :=
  WithLp.toLp 2 fun x =>
    if x.fst.fst.snd = m0 then w.ofLp ((x.fst.fst.fst, x.fst.snd), x.snd) else 0

private theorem padTwoEmbed_unitaryLeft (m0 : MReg) (U : unitaryGroup (VReg × MReg) ℂ)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := PReg) (padTwoLiftVM U)) (padTwoEmbed m0 w) =
      padTwoEmbed m0 (unitaryEquiv (unitaryLeft (τ := PReg) U) w) := by
  ext ⟨⟨⟨v, tm⟩, mm⟩, p⟩
  rw [unitaryEquiv_unitaryLeft_apply, padTwoLiftVM, unitaryEquiv_reindexUnitary]
  dsimp only [reindexVec_apply, padTwoVMToTrash, Equiv.symm_symm]
  rw [unitaryEquiv_kronUnitary_one_left_apply]
  change (unitaryEquiv U (WithLp.toLp 2 fun k' : VReg × MReg =>
      (padTwoEmbed m0 w).ofLp (((k'.fst, tm), k'.snd), p))).ofLp (v, mm) =
    (padTwoEmbed m0 (unitaryEquiv (unitaryLeft (τ := PReg) U) w)).ofLp (((v, tm), mm), p)
  dsimp only [padTwoEmbed]
  by_cases htm : tm = m0
  · simp only [htm, ↓reduceIte, unitaryEquiv_unitaryLeft_apply]
  · simp only [htm, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : VReg × MReg => (0 : ℂ)) = 0 := rfl
    rw [hzero, map_zero]
    rfl

private theorem padTwoEmbed_unitaryRight (m0 : MReg) (U : unitaryGroup (MReg × PReg) ℂ)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryRight (ι := VReg × MReg) U) (padTwoEmbed m0 w) =
      padTwoEmbed m0 (unitaryEquiv (unitaryRight (ι := VReg) U) w) := by
  ext ⟨⟨⟨v, tm⟩, mm⟩, p⟩
  rw [unitaryEquiv_unitaryRight_apply]
  dsimp only [padTwoEmbed]
  by_cases htm : tm = m0
  · simp only [htm, ↓reduceIte, unitaryEquiv_unitaryRight_apply]
  · simp only [htm, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : MReg × PReg => (0 : ℂ)) = 0 := rfl
    rw [hzero, map_zero]
    rfl

omit [DecidableEq PReg] in
private theorem acceptProbVec_padTwoEmbed (acc : Finset VReg) (m0 : MReg)
    (w : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    acceptProbVec (univ.filter fun s : VReg × MReg => s.fst ∈ acc) (padTwoEmbed m0 w) =
      acceptProbVec acc w := by
  unfold acceptProbVec measureProb
  rw [Finset.sum_filter, Finset.sum_filter]
  let emb : ((VReg × MReg) × PReg) → ((VReg × MReg) × MReg) × PReg :=
    fun z => (((z.fst.fst, m0), z.fst.snd), z.snd)
  have hsplit :
      (∑ x : ((VReg × MReg) × MReg) × PReg,
          if x.fst.fst ∈ univ.filter (fun s : VReg × MReg => s.fst ∈ acc) then
            ‖(padTwoEmbed m0 w).ofLp x‖ ^ 2
          else 0) =
        ∑ x ∈ univ.filter (fun x : ((VReg × MReg) × MReg) × PReg => x.fst.fst.snd = m0),
          if x.fst.fst.fst ∈ acc then ‖w.ofLp ((x.fst.fst.fst, x.fst.snd), x.snd)‖ ^ 2 else 0 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [mem_filter, mem_univ, true_and, padTwoEmbed]
    split_ifs <;> simp
  rw [hsplit]
  refine (Finset.sum_bij (fun z _ => emb z) ?_ ?_ ?_ ?_).symm
  · intro z _; exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · intro z₁ _ z₂ _ h
    rcases z₁ with ⟨⟨v₁, m₁⟩, p₁⟩
    rcases z₂ with ⟨⟨v₂, m₂⟩, p₂⟩
    simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨rfl, _⟩, rfl⟩, rfl⟩
    rfl
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rcases x with ⟨⟨⟨v, tm⟩, mm⟩, p⟩
    dsimp only at hx
    subst hx
    exact ⟨((v, mm), p), mem_univ _, rfl⟩
  · intro z _; rfl

private theorem padTwoToThreeVerifier_prover_to (V : QIPVerifier 2 VReg MReg)
    (P : UnitaryProver V PReg) :
    ∃ Q : UnitaryProver (padTwoToThreeVerifier V) PReg, Q.acceptProb = P.acceptProb := by
  let Q : UnitaryProver (padTwoToThreeVerifier V) PReg :=
    { p0 := P.p0, initState := ket (V.m0, P.p0), norm_initState := norm_ket _, turn := P.turn }
  refine ⟨Q, ?_⟩
  have hswap :
      unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (padTwoSwapEquiv VReg MReg))) Q.initVec =
        padTwoEmbed V.m0 P.initVec := by
    ext ⟨⟨⟨v, tm⟩, mm⟩, p⟩
    rw [unitaryEquiv_unitaryLeft_permUnitary_apply]
    simp only [padTwoSwapEquiv, Equiv.coe_fn_symm_mk, UnitaryProver.initVec,
      padTwoToThreeVerifier, Q, ↓reduceIte, reindexVec_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, prodState_apply, ket_apply, padTwoEmbed]
    by_cases hv : v = V.v0 <;> by_cases htm : tm = V.m0 <;> by_cases hmm : mm = V.m0 <;>
      by_cases hp : p = P.p0 <;> simp [hv, htm, hmm, hp]
  have h0 : Q.stateAfter 0 (Nat.zero_le _) = padTwoEmbed V.m0 (P.stateAfter 0 (Nat.zero_le _)) := by
    rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter]
    have hstep0 : (padTwoToThreeVerifier V).step ⟨0, Nat.succ_pos _⟩ =
        padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) * permUnitary (padTwoSwapEquiv VReg MReg) := rfl
    rw [hstep0, unitaryLeft_mul, unitaryEquiv_mul, hswap, padTwoEmbed_unitaryLeft]
  have h1 : Q.stateAfter 1 le_rfl = padTwoEmbed V.m0 (P.stateAfter 1 le_rfl) := by
    change Q.stateAfter (0 + 1) le_rfl = padTwoEmbed V.m0 (P.stateAfter (0 + 1) le_rfl)
    conv_lhs => rw [UnitaryProver.stateAfter]
    conv_rhs => rw [UnitaryProver.stateAfter]
    rw [h0]
    have hstep1 : (padTwoToThreeVerifier V).step ⟨1, by omega⟩ =
        padTwoLiftVM (V.step ⟨1, by omega⟩) := rfl
    have hturn0 : Q.turn ⟨0, by omega⟩ = P.turn ⟨0, by omega⟩ := rfl
    rw [hstep1, hturn0, padTwoEmbed_unitaryRight, padTwoEmbed_unitaryLeft]
  unfold UnitaryProver.acceptProb UnitaryProver.finalState
  change acceptProbVec (univ.filter fun s : VReg × MReg => s.fst ∈ V.acc) (Q.stateAfter 1 le_rfl) =
    acceptProbVec V.acc (P.stateAfter 1 le_rfl)
  rw [h1, acceptProbVec_padTwoEmbed]

private theorem padTwoToThreeVerifier_prover_from (V : QIPVerifier 2 VReg MReg)
    (Q : UnitaryProver (padTwoToThreeVerifier V) PReg) :
    ∃ P : UnitaryProver V (MReg × PReg), P.acceptProb = Q.acceptProb := by
  let p0 : MReg × PReg := (V.m0, Q.p0)
  obtain ⟨U_prep, hU_prep⟩ := exists_unitary_ket_eq p0 Q.norm_initState
  let liftQ0 : unitaryGroup (MReg × (MReg × PReg)) ℂ :=
    reindexUnitary (padTwoMPToTrash MReg PReg).symm
      (kronUnitary (1 : unitaryGroup MReg ℂ) (Q.turn ⟨0, by omega⟩))
  let P : UnitaryProver V (MReg × PReg) :=
    { p0 := p0
      initState := ket (V.m0, p0)
      norm_initState := norm_ket _
      turn := fun _ => liftQ0 * kronUnitary 1 U_prep }
  refine ⟨P, ?_⟩
  have hswap :
      reindexVec (padTwoStateEquiv VReg MReg PReg)
          (unitaryEquiv (unitaryLeft (τ := PReg) (permUnitary (padTwoSwapEquiv VReg MReg)))
            Q.initVec) =
        prodState (ket (V.v0, V.m0)) Q.initState := by
    ext ⟨⟨v, mm⟩, ⟨tm, p⟩⟩
    simp only [reindexVec_apply, padTwoStateEquiv, Equiv.coe_fn_symm_mk]
    rw [unitaryEquiv_unitaryLeft_permUnitary_apply]
    simp only [padTwoSwapEquiv, Equiv.coe_fn_symm_mk, UnitaryProver.initVec,
      padTwoToThreeVerifier, ↓reduceIte, reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      prodState_apply, ket_apply, Prod.mk.injEq]
  have hfin : P.finalState = reindexVec (padTwoStateEquiv VReg MReg PReg) Q.finalState := by
    unfold UnitaryProver.finalState
    have hQ0 :
        reindexVec (padTwoStateEquiv VReg MReg PReg) (Q.stateAfter 0 (Nat.zero_le _)) =
          unitaryEquiv (unitaryLeft (τ := MReg × PReg) (V.step ⟨0, Nat.succ_pos _⟩))
            (prodState (ket (V.v0, V.m0)) Q.initState) := by
      rw [UnitaryProver.stateAfter]
      have hstep0 : (padTwoToThreeVerifier V).step ⟨0, Nat.succ_pos _⟩ =
          padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) * permUnitary (padTwoSwapEquiv VReg MReg) := rfl
      rw [hstep0, unitaryLeft_mul, unitaryEquiv_mul, padTwo_reindex_unitaryLeft, hswap]
    have hQ1 :
        reindexVec (padTwoStateEquiv VReg MReg PReg) (Q.stateAfter 1 le_rfl) =
          unitaryEquiv (unitaryLeft (τ := MReg × PReg) (V.step ⟨1, by omega⟩))
            (unitaryEquiv (unitaryRight (ι := VReg) liftQ0)
              (unitaryEquiv (unitaryLeft (τ := MReg × PReg) (V.step ⟨0, Nat.succ_pos _⟩))
                (prodState (ket (V.v0, V.m0)) Q.initState))) := by
      change reindexVec (padTwoStateEquiv VReg MReg PReg) (Q.stateAfter (0 + 1) le_rfl) = _
      rw [UnitaryProver.stateAfter]
      have hstep1 : (padTwoToThreeVerifier V).step ⟨1, by omega⟩ =
          padTwoLiftVM (V.step ⟨1, by omega⟩) := rfl
      rw [hstep1, padTwo_reindex_unitaryLeft, padTwo_reindex_unitaryRight, hQ0]
    change P.stateAfter (0 + 1) le_rfl =
      reindexVec (padTwoStateEquiv VReg MReg PReg) (Q.stateAfter 1 le_rfl)
    rw [hQ1, UnitaryProver.stateAfter, UnitaryProver.stateAfter]
    have hinitP : P.initVec = ket ((V.v0, V.m0), p0) := by
      simp only [UnitaryProver.initVec, show (2 : ℕ) % 2 ≠ 1 by omega, ↓reduceIte, P]
    rw [hinitP]
    simp only [P, unitaryRight_mul, unitaryEquiv_mul, unitaryEquiv_unitaryRight_one_comm_left,
      unitaryEquiv_unitaryRight_one_ket, hU_prep]
  unfold UnitaryProver.acceptProb
  rw [hfin]
  exact (padTwo_acceptProbVec_reindex V.acc Q.finalState).symm

private theorem padTwoToThreeVerifier_value (V : QIPVerifier 2 VReg MReg) :
    qipUnitaryValue (padTwoToThreeVerifier V) = qipUnitaryValue V := by
  apply le_antisymm
  · rw [qipUnitaryValue_le_iff]
    intro d Q
    have : Nonempty (MReg × Fin (d + 1)) := ⟨(V.m0, Q.p0)⟩
    obtain ⟨P, hP⟩ := padTwoToThreeVerifier_prover_from V Q
    rw [← hP]
    exact acceptProb_le_qipUnitaryValue V P
  · rw [qipUnitaryValue_le_iff]
    intro d P
    obtain ⟨Q, hQ⟩ := padTwoToThreeVerifier_prover_to V P
    rw [← hQ]
    exact acceptProb_le_qipUnitaryValue (padTwoToThreeVerifier V) Q

end PadToThree

/-! ### General `m`-to-`3` parallelization -/

section GeneralParallelization

universe u

/-- Number of Kitaev–Watrous halving steps needed to reduce `m` messages down to at most `3`. -/
private def halvingDepth (m : ℕ) : ℕ :=
  if h : 4 ≤ m then 1 + halvingDepth (halveMessages m) else 0
termination_by m
decreasing_by exact halveMessages_lt h

private theorem halvingDepth_of_lt_four {m : ℕ} (hm : m < 4) : halvingDepth m = 0 := by
  rw [halvingDepth]
  have h : ¬ (4 ≤ m) := by omega
  simp only [h, ↓reduceDIte]

private theorem halvingDepth_of_ge_four {m : ℕ} (hm : 4 ≤ m) :
    halvingDepth m = 1 + halvingDepth (halveMessages m) := by
  rw [halvingDepth]
  simp only [hm, ↓reduceDIte]

private theorem two_pow_halvingDepth_le_two_mul_sub :
    ∀ {m : ℕ}, 4 ≤ m → 2 ^ halvingDepth m ≤ 2 * (m / 2 - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      rw [halvingDepth_of_ge_four hm]
      by_cases h4' : 4 ≤ halveMessages m
      · have hih := ih (halveMessages m) (halveMessages_lt hm) h4'
        have hdiv : halveMessages m / 2 = (m / 2 + 1) / 2 := halveMessages_div_two m
        rw [pow_add, pow_one]
        omega
      · rw [halvingDepth_of_lt_four (by omega)]
        omega

private theorem two_pow_halvingDepth_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ halvingDepth m ≤ m := by
  by_cases h4 : 4 ≤ m
  · have h := two_pow_halvingDepth_le_two_mul_sub h4
    omega
  · rw [halvingDepth_of_lt_four (by omega)]
    omega

private theorem four_pow_halvingDepth_le_sq {m : ℕ} (hm : 1 ≤ m) : 4 ^ halvingDepth m ≤ m ^ 2 := by
  have h2 := two_pow_halvingDepth_le hm
  have h4 : 4 ^ halvingDepth m = (2 ^ halvingDepth m) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [h4]
  exact Nat.pow_le_pow_left h2 2

private def compressFuelVReg (fuel : ℕ) (VReg : Type u) (m : ℕ) : Type u :=
  Nat.rec (motive := fun _ => Type u → ℕ → Type u)
    (fun V _ => V)
    (fun _ ih V k =>
      match k with
      | 0 | 1 | 2 | 3 => V
      | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
    fuel VReg m

private def compressFuelMReg (fuel : ℕ) (VReg MReg : Type u) (m : ℕ) : Type u :=
  Nat.rec (motive := fun _ => Type u → Type u → ℕ → Type u)
    (fun _ M _ => M)
    (fun _ ih V M k =>
      match k with
      | 0 | 1 | 2 | 3 => M
      | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
    fuel VReg MReg m

private instance instFintypeCompressFuelVReg {fuel : ℕ} {VReg : Type u} [Fintype VReg] {m : ℕ} :
    Fintype (compressFuelVReg fuel VReg m) :=
  Nat.rec
    (motive := fun n => ∀ (V : Type u) [Fintype V] (k : ℕ), Fintype (compressFuelVReg n V k))
    (fun _ inst _ => inst)
    (fun _ ih V inst k =>
      match k with
      | 0 | 1 | 2 | 3 => inst
      | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
    fuel VReg m

private instance instDecidableEqCompressFuelVReg {fuel : ℕ} {VReg : Type u} [DecidableEq VReg]
    {m : ℕ} : DecidableEq (compressFuelVReg fuel VReg m) :=
  Nat.rec
    (motive := fun n => ∀ (V : Type u) [DecidableEq V] (k : ℕ),
      DecidableEq (compressFuelVReg n V k))
    (fun _ inst _ => inst)
    (fun _ ih V inst k =>
      match k with
      | 0 | 1 | 2 | 3 => inst
      | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
    fuel VReg m

private instance instFintypeCompressFuelMReg {fuel : ℕ} {VReg MReg : Type u} [Fintype VReg]
    [Fintype MReg] {m : ℕ} : Fintype (compressFuelMReg fuel VReg MReg m) :=
  Nat.rec
    (motive := fun n => ∀ (V M : Type u) [Fintype V] [Fintype M] (k : ℕ),
      Fintype (compressFuelMReg n V M k))
    (fun _ _ _ inst _ => inst)
    (fun _ ih V M _ inst k =>
      match k with
      | 0 | 1 | 2 | 3 => inst
      | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
    fuel VReg MReg m

private instance instDecidableEqCompressFuelMReg {fuel : ℕ} {VReg MReg : Type u} [DecidableEq VReg]
    [DecidableEq MReg] {m : ℕ} : DecidableEq (compressFuelMReg fuel VReg MReg m) :=
  Nat.rec
    (motive := fun n => ∀ (V M : Type u) [DecidableEq V] [DecidableEq M] (k : ℕ),
      DecidableEq (compressFuelMReg n V M k))
    (fun _ _ _ inst _ => inst)
    (fun _ ih V M _ inst k =>
      match k with
      | 0 | 1 | 2 | 3 => inst
      | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
    fuel VReg MReg m

private theorem compressFuelVReg_eq :
    ∀ (fuel₁ fuel₂ : ℕ) (VReg : Type u) {m : ℕ}, 3 ≤ m → m ≤ fuel₁ → m ≤ fuel₂ →
      compressFuelVReg fuel₁ VReg m = compressFuelVReg fuel₂ VReg m
  | 0, _, _, _, h3, h1, _ => absurd (h3.trans h1) (by decide)
  | _, 0, _, _, h3, _, h2 => absurd (h3.trans h2) (by decide)
  | _ + 1, _ + 1, _, 0, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, _, 1, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, _, 2, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, _, 3, _, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, VReg, m + 4, _, h1, h2 =>
      compressFuelVReg_eq fuel₁ fuel₂ (HalveVReg VReg)
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h1))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h2))

private theorem compressFuelMReg_eq :
    ∀ (fuel₁ fuel₂ : ℕ) (VReg MReg : Type u) {m : ℕ}, 3 ≤ m → m ≤ fuel₁ → m ≤ fuel₂ →
      compressFuelMReg fuel₁ VReg MReg m = compressFuelMReg fuel₂ VReg MReg m
  | 0, _, _, _, _, h3, h1, _ => absurd (h3.trans h1) (by decide)
  | _, 0, _, _, _, h3, _, h2 => absurd (h3.trans h2) (by decide)
  | _ + 1, _ + 1, _, _, 0, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, _, _, 1, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, _, _, 2, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, _, _, 3, _, _, _ => rfl
  | fuel₁ + 1, fuel₂ + 1, VReg, MReg, m + 4, _, h1, h2 =>
      compressFuelMReg_eq fuel₁ fuel₂ (HalveVReg VReg) (HalveMReg VReg MReg)
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h1))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h2))

private noncomputable def compressFuel :
    (fuel : ℕ) → {m : ℕ} → {VReg MReg : Type u} →
    [Fintype VReg] → [DecidableEq VReg] → [Fintype MReg] → [DecidableEq MReg] →
    (V : QIPVerifier m VReg MReg) → (3 ≤ m) → (m ≤ fuel) →
    QIPVerifier 3 (compressFuelVReg fuel VReg m) (compressFuelMReg fuel VReg MReg m)
  | 0, _, _, _, _, _, _, _, _, h3, hle => absurd (h3.trans hle) (by decide)
  | _ + 1, 0, _, _, _, _, _, _, _, h3, _ => absurd h3 (by decide)
  | _ + 1, 1, _, _, _, _, _, _, _, h3, _ => absurd h3 (by decide)
  | _ + 1, 2, _, _, _, _, _, _, _, h3, _ => absurd h3 (by decide)
  | _ + 1, 3, _, _, _, _, _, _, V, _, _ => V
  | fuel + 1, m + 4, _, _, _, _, _, _, V, _, hle =>
      compressFuel fuel (halveVerifier V (by omega))
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle))

private theorem compressFuel_heq :
    ∀ (fuel₁ fuel₂ : ℕ) {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (h3 : 3 ≤ m) (h1 : m ≤ fuel₁) (h2 : m ≤ fuel₂),
      HEq (compressFuel fuel₁ V h3 h1) (compressFuel fuel₂ V h3 h2)
  | 0, _, _, _, _, _, _, _, _, _, h3, h1, _ => absurd (h3.trans h1) (by decide)
  | _, 0, _, _, _, _, _, _, _, _, h3, _, h2 => absurd (h3.trans h2) (by decide)
  | _ + 1, _ + 1, 0, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, 1, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, 2, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, _ + 1, 3, _, _, _, _, _, _, _, _, _, _ => HEq.rfl
  | fuel₁ + 1, fuel₂ + 1, m + 4, _, _, _, _, _, _, V, _, h1, h2 =>
      compressFuel_heq fuel₁ fuel₂ (halveVerifier V (by omega))
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h1))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le h2))

private theorem compressFuel_completeness_one :
    ∀ (fuel : ℕ) {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (h3 : 3 ≤ m) (hle : m ≤ fuel),
      (∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
        ∃ (d' : ℕ) (Q : UnitaryProver (compressFuel fuel V h3 hle) (Fin (d' + 1))),
          Q.acceptProb = 1
  | 0, _, _, _, _, _, _, _, _, h3, hle, _ => absurd (h3.trans hle) (by decide)
  | _ + 1, 0, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, 1, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, 2, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, 3, _, _, _, _, _, _, _, _, _, h => h
  | fuel + 1, m + 4, _, _, _, _, _, _, V, _, hle, ⟨d, P, hP⟩ => by
      obtain ⟨Q, hQ⟩ := halveVerifier_completeness_one V (by omega) P hP
      exact compressFuel_completeness_one fuel (halveVerifier V (by omega))
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle))
        ⟨d, Q, hQ⟩

private theorem compressFuel_value_eq_one :
    ∀ (fuel : ℕ) {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (h3 : 3 ≤ m) (hle : m ≤ fuel),
      qipUnitaryValue V = 1 → qipUnitaryValue (compressFuel fuel V h3 hle) = 1
  | 0, _, _, _, _, _, _, _, _, h3, hle, _ => absurd (h3.trans hle) (by decide)
  | _ + 1, 0, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, 1, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, 2, _, _, _, _, _, _, _, h3, _, _ => absurd h3 (by decide)
  | _ + 1, 3, _, _, _, _, _, _, _, _, _, hV => hV
  | fuel + 1, m + 4, _, _, _, _, _, _, V, _, hle, hV =>
      compressFuel_value_eq_one fuel (halveVerifier V (by omega))
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle))
        (halveVerifier_value_eq_one V (by omega) hV)

private theorem compressFuel_soundness :
    ∀ (fuel : ℕ) {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (h3 : 3 ≤ m) (hle : m ≤ fuel)
      {s : ℝ}, qipUnitaryValue V ≤ s →
        qipUnitaryValue (compressFuel fuel V h3 hle) ≤ 1 - (1 - s) / (4 ^ halvingDepth m : ℝ)
  | 0, _, _, _, _, _, _, _, _, h3, hle, _, _ => absurd (h3.trans hle) (by decide)
  | _ + 1, 0, _, _, _, _, _, _, _, h3, _, _, _ => absurd h3 (by decide)
  | _ + 1, 1, _, _, _, _, _, _, _, h3, _, _, _ => absurd h3 (by decide)
  | _ + 1, 2, _, _, _, _, _, _, _, h3, _, _, _ => absurd h3 (by decide)
  | _ + 1, 3, _, _, _, _, _, _, V, _, _, s, hV => by
      have hd : halvingDepth 3 = 0 := halvingDepth_of_lt_four (by decide)
      rw [hd]
      have h1 : 1 - (1 - s) / (4 ^ 0 : ℝ) = s := by norm_num
      rw [h1]
      exact hV
  | fuel + 1, m + 4, _, _, _, _, _, _, V, _, hle, s, hV => by
      have hs0 : 0 ≤ s := (qipUnitaryValue_nonneg V).trans hV
      set s' := 1 - (1 - s) / 4
      have hstep : qipUnitaryValue (halveVerifier V (by omega)) ≤ s' :=
        (halveVerifier_soundness V (by omega) hV).trans
          (one_add_sqrt_div_two_le_one_sub_div_four hs0)
      have hih := compressFuel_soundness fuel (halveVerifier V (by omega))
        (halveMessages_ge_three (by omega))
        (Nat.le_of_lt_succ ((halveMessages_lt (by omega)).trans_le hle))
        hstep
      have hd : halvingDepth (m + 4) = 1 + halvingDepth (halveMessages (m + 4)) :=
        halvingDepth_of_ge_four (by omega)
      have hcalc :
          1 - (1 - s') / (4 ^ halvingDepth (halveMessages (m + 4)) : ℝ) =
            1 - (1 - s) / (4 ^ halvingDepth (m + 4) : ℝ) := by
        rw [hd, pow_add, pow_one]
        simp only [s']
        ring
      rw [← hcalc]
      exact hih

/-- Verifier private register of the `3`-message verifier produced by `compressToThreeVerifier`. -/
@[expose] def CompressedVReg (VReg MReg : Type u) : ℕ → Type u
  | 0 => VReg
  | 1 => VReg
  | 2 => VReg × MReg
  | 3 => VReg
  | m + 4 =>
      Nat.rec (motive := fun _ => Type u → ℕ → Type u)
        (fun V _ => V)
        (fun _ ih V k =>
          match k with
          | 0 | 1 | 2 | 3 => V
          | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
        (m + 4) VReg (m + 4)

/-- Message register of the `3`-message verifier produced by `compressToThreeVerifier`. -/
@[expose] def CompressedMReg (VReg MReg : Type u) : ℕ → Type u
  | 0 => MReg
  | 1 => MReg
  | 2 => MReg
  | 3 => MReg
  | m + 4 =>
      Nat.rec (motive := fun _ => Type u → Type u → ℕ → Type u)
        (fun _ M _ => M)
        (fun _ ih V M k =>
          match k with
          | 0 | 1 | 2 | 3 => M
          | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
        (m + 4) VReg MReg (m + 4)

/-- `Fintype` instance for `CompressedVReg`. -/
@[expose, instance_reducible]
def instFintypeCompressedVReg {VReg MReg : Type u} [Fintype VReg] [Fintype MReg] :
    ∀ {m : ℕ}, Fintype (CompressedVReg VReg MReg m)
  | 0 => inferInstanceAs (Fintype VReg)
  | 1 => inferInstanceAs (Fintype VReg)
  | 2 => inferInstanceAs (Fintype (VReg × MReg))
  | 3 => inferInstanceAs (Fintype VReg)
  | m + 4 =>
      Nat.rec
        (motive := fun n => ∀ (V : Type u) [Fintype V] (k : ℕ),
          Fintype (Nat.rec (motive := fun _ => Type u → ℕ → Type u)
            (fun V _ => V)
            (fun _ ih V k =>
              match k with
              | 0 | 1 | 2 | 3 => V
              | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
            n V k))
        (fun _ inst _ => inst)
        (fun _ ih V inst k =>
          match k with
          | 0 | 1 | 2 | 3 => inst
          | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
        (m + 4) VReg (m + 4)

attribute [instance] instFintypeCompressedVReg

/-- `DecidableEq` instance for `CompressedVReg`. -/
@[expose, instance_reducible]
def instDecidableEqCompressedVReg {VReg MReg : Type u} [DecidableEq VReg]
    [DecidableEq MReg] : ∀ {m : ℕ}, DecidableEq (CompressedVReg VReg MReg m)
  | 0 => inferInstanceAs (DecidableEq VReg)
  | 1 => inferInstanceAs (DecidableEq VReg)
  | 2 => inferInstanceAs (DecidableEq (VReg × MReg))
  | 3 => inferInstanceAs (DecidableEq VReg)
  | m + 4 =>
      Nat.rec
        (motive := fun n => ∀ (V : Type u) [DecidableEq V] (k : ℕ),
          DecidableEq (Nat.rec (motive := fun _ => Type u → ℕ → Type u)
            (fun V _ => V)
            (fun _ ih V k =>
              match k with
              | 0 | 1 | 2 | 3 => V
              | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
            n V k))
        (fun _ inst _ => inst)
        (fun _ ih V inst k =>
          match k with
          | 0 | 1 | 2 | 3 => inst
          | k + 4 => ih (HalveVReg V) (halveMessages (k + 4)))
        (m + 4) VReg (m + 4)

attribute [instance] instDecidableEqCompressedVReg

/-- `Fintype` instance for `CompressedMReg`. -/
@[expose, instance_reducible]
def instFintypeCompressedMReg {VReg MReg : Type u} [Fintype VReg] [Fintype MReg] :
    ∀ {m : ℕ}, Fintype (CompressedMReg VReg MReg m)
  | 0 => inferInstanceAs (Fintype MReg)
  | 1 => inferInstanceAs (Fintype MReg)
  | 2 => inferInstanceAs (Fintype MReg)
  | 3 => inferInstanceAs (Fintype MReg)
  | m + 4 =>
      Nat.rec
        (motive := fun n => ∀ (V M : Type u) [Fintype V] [Fintype M] (k : ℕ),
          Fintype (Nat.rec (motive := fun _ => Type u → Type u → ℕ → Type u)
            (fun _ M _ => M)
            (fun _ ih V M k =>
              match k with
              | 0 | 1 | 2 | 3 => M
              | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
            n V M k))
        (fun _ _ _ inst _ => inst)
        (fun _ ih V M _ inst k =>
          match k with
          | 0 | 1 | 2 | 3 => inst
          | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
        (m + 4) VReg MReg (m + 4)

attribute [instance] instFintypeCompressedMReg

/-- `DecidableEq` instance for `CompressedMReg`. -/
@[expose, instance_reducible]
def instDecidableEqCompressedMReg {VReg MReg : Type u} [DecidableEq VReg]
    [DecidableEq MReg] : ∀ {m : ℕ}, DecidableEq (CompressedMReg VReg MReg m)
  | 0 => inferInstanceAs (DecidableEq MReg)
  | 1 => inferInstanceAs (DecidableEq MReg)
  | 2 => inferInstanceAs (DecidableEq MReg)
  | 3 => inferInstanceAs (DecidableEq MReg)
  | m + 4 =>
      Nat.rec
        (motive := fun n => ∀ (V M : Type u) [DecidableEq V] [DecidableEq M] (k : ℕ),
          DecidableEq (Nat.rec (motive := fun _ => Type u → Type u → ℕ → Type u)
            (fun _ M _ => M)
            (fun _ ih V M k =>
              match k with
              | 0 | 1 | 2 | 3 => M
              | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
            n V M k))
        (fun _ _ _ inst _ => inst)
        (fun _ ih V M _ inst k =>
          match k with
          | 0 | 1 | 2 | 3 => inst
          | k + 4 => ih (HalveVReg V) (HalveMReg V M) (halveMessages (k + 4)))
        (m + 4) VReg MReg (m + 4)

attribute [instance] instDecidableEqCompressedMReg

/-- One-step recursion equation for `CompressedVReg` when `4 ≤ m`. -/
theorem CompressedVReg_of_four_le (VReg MReg : Type u) {m : ℕ} (hm : 4 ≤ m) :
    CompressedVReg VReg MReg m =
      CompressedVReg (HalveVReg VReg) (HalveMReg VReg MReg) (halveMessages m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change compressFuelVReg (k + 3) (HalveVReg VReg) (halveMessages (k + 4)) = _
  have hge3 : 3 ≤ halveMessages (k + 4) := halveMessages_ge_three (by omega)
  have hlt : halveMessages (k + 4) < k + 4 := halveMessages_lt (by omega)
  match h : halveMessages (k + 4) with
  | 0 | 1 | 2 => omega
  | 3 => rfl
  | n + 4 =>
      exact compressFuelVReg_eq (k + 3) (n + 4) (HalveVReg VReg) (by omega) (by omega) le_rfl

/-- One-step recursion equation for `CompressedMReg` when `4 ≤ m`. -/
theorem CompressedMReg_of_four_le (VReg MReg : Type u) {m : ℕ} (hm : 4 ≤ m) :
    CompressedMReg VReg MReg m =
      CompressedMReg (HalveVReg VReg) (HalveMReg VReg MReg) (halveMessages m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change compressFuelMReg (k + 3) (HalveVReg VReg) (HalveMReg VReg MReg) (halveMessages (k + 4)) = _
  have hge3 : 3 ≤ halveMessages (k + 4) := halveMessages_ge_three (by omega)
  have hlt : halveMessages (k + 4) < k + 4 := halveMessages_lt (by omega)
  match h : halveMessages (k + 4) with
  | 0 | 1 | 2 => omega
  | 3 => rfl
  | n + 4 =>
      exact compressFuelMReg_eq (k + 3) (n + 4) (HalveVReg VReg) (HalveMReg VReg MReg)
        (by omega) (by omega) le_rfl

/-- Single-instance finite-dimensional `m`-to-`3` round-reduction verifier (an iterated-halving
step toward uniform `QIP(3) = QIP` in #12378, distinct from the direct Figure 3 protocol of
[KitaevWatrous2000] §4): for any `1 ≤ m`, reduces a fixed `m`-message verifier to a `3`-message
verifier by iterating `halveVerifier` down to `3` messages (or exact padding for
`m ∈ {1, 2, 3}`). -/
noncomputable def compressToThreeVerifier :
    {m : ℕ} → {VReg MReg : Type u} →
    [Fintype VReg] → [DecidableEq VReg] → [Fintype MReg] → [DecidableEq MReg] →
    (V : QIPVerifier m VReg MReg) → (1 ≤ m) →
    QIPVerifier 3 (CompressedVReg VReg MReg m) (CompressedMReg VReg MReg m)
  | 0, _, _, _, _, _, _, _, hm => absurd hm (by omega)
  | 1, _, _, _, _, _, _, V, _ => padOneToThreeVerifier V
  | 2, _, _, _, _, _, _, V, _ => padTwoToThreeVerifier V
  | 3, _, _, _, _, _, _, V, _ => V
  | m + 4, _, _, _, _, _, _, V, _ => compressFuel (m + 4) V (by omega) le_rfl

/-- Initial private state of `compressToThreeVerifier` on a `1`-message verifier. -/
@[simp] theorem compressToThreeVerifier_one_v0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) :
    (compressToThreeVerifier V hm).v0 = V.v0 := by rfl

/-- Initial message state of `compressToThreeVerifier` on a `1`-message verifier. -/
@[simp] theorem compressToThreeVerifier_one_m0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) :
    (compressToThreeVerifier V hm).m0 = V.m0 := by rfl

/-- Accepting set of `compressToThreeVerifier` on a `1`-message verifier. -/
@[simp] theorem compressToThreeVerifier_one_acc {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) :
    (compressToThreeVerifier V hm).acc = V.acc := by rfl

/-- Step unitaries of `compressToThreeVerifier` on a `1`-message verifier: `V.step 0` on step `0`
and identity on step `1`. -/
@[simp] theorem compressToThreeVerifier_one_step {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) (t : Fin 2) :
    (compressToThreeVerifier V hm).step t =
      if t.val = 0 then V.step ⟨0, Nat.succ_pos _⟩ else 1 := by rfl

/-- Initial private state of `compressToThreeVerifier` on a `2`-message verifier. -/
@[simp] theorem compressToThreeVerifier_two_v0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) :
    (compressToThreeVerifier V hm).v0 = (V.v0, V.m0) := by rfl

/-- Initial message state of `compressToThreeVerifier` on a `2`-message verifier. -/
@[simp] theorem compressToThreeVerifier_two_m0 {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) :
    (compressToThreeVerifier V hm).m0 = V.m0 := by rfl

/-- Accepting basis states of `compressToThreeVerifier` on a `2`-message verifier ignore the
ancilla register and match `V.acc` on the first coordinate. -/
@[simp] theorem mem_compressToThreeVerifier_two_acc {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) (v : VReg) (tm : MReg) :
    (v, tm) ∈ (compressToThreeVerifier V hm).acc ↔ v ∈ V.acc := by
  change (v, tm) ∈ univ.filter (fun s : VReg × MReg => s.fst ∈ V.acc) ↔ v ∈ V.acc
  rw [Finset.mem_filter]
  simp

private theorem padTwoLiftVM_apply {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (U : unitaryGroup (VReg × MReg) ℂ) (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    (padTwoLiftVM U : Matrix ((VReg × MReg) × MReg) ((VReg × MReg) × MReg) ℂ)
        ((v, tm), mm) ((v', tm'), mm') =
      if tm = tm' then (U : Matrix _ _ ℂ) (v, mm) (v', mm') else 0 := by
  simp only [padTwoLiftVM, reindexUnitary_coe, kronUnitary_coe, OneMemClass.coe_one,
    submatrix_apply, Equiv.symm_symm, padTwoVMToTrash, Equiv.coe_fn_mk, kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- Matrix entries of step `0` of `compressToThreeVerifier` on a `2`-message verifier: swaps the
incoming message into the discarded ancilla and applies `V.step 0`. -/
theorem compressToThreeVerifier_two_step_zero_apply {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    ((compressToThreeVerifier V hm).step ⟨0, Nat.succ_pos _⟩ :
        Matrix (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2)
          (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2) ℂ)
      ((v, tm), mm) ((v', tm'), mm') =
    if tm = mm' then (V.step ⟨0, Nat.succ_pos _⟩ : Matrix _ _ ℂ) (v, mm) (v', tm') else 0 := by
  change (padTwoLiftVM (V.step ⟨0, Nat.succ_pos _⟩) * permUnitary (padTwoSwapEquiv VReg MReg) :
      Matrix _ _ ℂ) ((v, tm), mm) ((v', tm'), mm') = _
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single ((v', mm'), tm')]
  · simp [permUnitary, padTwoSwapEquiv, padTwoLiftVM_apply]
  · intro x _ hx
    have hne : x ≠ padTwoSwapEquiv VReg MReg ((v', tm'), mm') := hx
    simp [permUnitary, hne]
  · intro h; exact absurd (mem_univ _) h

/-- Matrix entries of step `1` of `compressToThreeVerifier` on a `2`-message verifier: preserves
the discarded ancilla and applies `V.step 1`. -/
theorem compressToThreeVerifier_two_step_one_apply {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2)
    (v : VReg) (tm mm : MReg) (v' : VReg) (tm' mm' : MReg) :
    ((compressToThreeVerifier V hm).step ⟨1, by omega⟩ :
        Matrix (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2)
          (CompressedVReg VReg MReg 2 × CompressedMReg VReg MReg 2) ℂ)
      ((v, tm), mm) ((v', tm'), mm') =
    if tm = tm' then (V.step ⟨1, by omega⟩ : Matrix _ _ ℂ) (v, mm) (v', mm') else 0 := by
  exact padTwoLiftVM_apply (V.step ⟨1, by omega⟩) v tm mm v' tm' mm'

/-- On a `3`-message verifier, `compressToThreeVerifier` is the identity. -/
@[simp] theorem compressToThreeVerifier_three {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 3 VReg MReg) (hm : 1 ≤ 3) :
    compressToThreeVerifier V hm = V := by rfl

private theorem compressFuel_heq_compressToThree {fuel m' : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (W : QIPVerifier m' VReg MReg) (h3 : 3 ≤ m') (hle : m' ≤ fuel) :
    HEq (compressFuel fuel W h3 hle) (compressToThreeVerifier W (by omega)) := by
  match fuel, m', W, h3, hle with
  | 0, _, _, h3, hle => exact absurd (h3.trans hle) (by decide)
  | _ + 1, 0, _, h3, _ => exact absurd h3 (by decide)
  | _ + 1, 1, _, h3, _ => exact absurd h3 (by decide)
  | _ + 1, 2, _, h3, _ => exact absurd h3 (by decide)
  | _ + 1, 3, _, _, _ => exact HEq.rfl
  | fuel + 1, n + 4, W, _, hle =>
      exact compressFuel_heq (fuel + 1) (n + 4) W (by omega) hle le_rfl

/-- One-step recursion equation for `compressToThreeVerifier` when `4 ≤ m`: compressing `V`
equals compressing `halveVerifier V hm` (heterogeneous over the equal register types
`CompressedVReg_of_four_le` / `CompressedMReg_of_four_le`, and directly homogeneous via
`eq_of_heq` at any concrete message count). -/
theorem compressToThreeVerifier_heq_of_four_le {m : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) :
    HEq (compressToThreeVerifier V (by omega))
      (compressToThreeVerifier (halveVerifier V hm) (by unfold halveMessages; omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact compressFuel_heq_compressToThree (halveVerifier V hm)
    (halveMessages_ge_three (by omega))
    (Nat.le_of_lt_succ (halveMessages_lt (by omega)))

/-- Single-instance completeness helper: `compressToThreeVerifier` preserves the existence of a
perfect-completeness unitary prover. -/
private theorem kitaevWatrous_m_to_three_completeness :
    ∀ {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m),
      (∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
        ∃ (d' : ℕ) (Q : UnitaryProver (compressToThreeVerifier V hm) (Fin (d' + 1))),
          Q.acceptProb = 1
  | 0, _, _, _, _, _, _, _, hm, _ => absurd hm (by omega)
  | 1, _, _, _, _, _, _, V, _, ⟨d, P, hP⟩ => by
      obtain ⟨Q, hQ⟩ := padOneToThreeVerifier_prover_to V P
      exact ⟨d, Q, hQ.trans hP⟩
  | 2, _, _, _, _, _, _, V, _, ⟨d, P, hP⟩ => by
      obtain ⟨Q, hQ⟩ := padTwoToThreeVerifier_prover_to V P
      exact ⟨d, Q, hQ.trans hP⟩
  | 3, _, _, _, _, _, _, _, _, h => h
  | m + 4, _, _, _, _, _, _, V, _, h =>
      compressFuel_completeness_one (m + 4) V (by omega) le_rfl h

/-- `compressToThreeVerifier` preserves optimal unitary value `1`. -/
private theorem kitaevWatrous_m_to_three_value_eq_one :
    ∀ {m : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m),
      qipUnitaryValue V = 1 → qipUnitaryValue (compressToThreeVerifier V hm) = 1
  | 0, _, _, _, _, _, _, _, hm, _ => absurd hm (by omega)
  | 1, _, _, _, _, _, _, V, _, hV => by
      change qipUnitaryValue (padOneToThreeVerifier V) = 1
      rw [padOneToThreeVerifier_value, hV]
  | 2, _, _, _, _, _, _, V, _, hV => by
      change qipUnitaryValue (padTwoToThreeVerifier V) = 1
      rw [padTwoToThreeVerifier_value, hV]
  | 3, _, _, _, _, _, _, _, _, hV => hV
  | m + 4, _, _, _, _, _, _, V, _, hV =>
      compressFuel_value_eq_one (m + 4) V (by omega) le_rfl hV

/-- Single-instance soundness helper: for `1 ≤ m`, if `qipUnitaryValue V ≤ s`, then
`qipUnitaryValue (compressToThreeVerifier V hm) ≤ 1 - (1 - s) / m²`. -/
private theorem kitaevWatrous_m_to_three_soundness {m : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) {s : ℝ}
    (hV : qipUnitaryValue V ≤ s) :
    qipUnitaryValue (compressToThreeVerifier V hm) ≤ 1 - (1 - s) / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  by_cases hs1 : s ≤ 1
  · have hs_le_bound : s ≤ 1 - (1 - s) / (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hm)
      have hdiv : (1 - s) / (m : ℝ) ^ 2 ≤ 1 - s :=
        div_le_self (by linarith) hm1
      linarith
    match m, V, hm with
    | 0, _, hm => exact absurd hm (by omega)
    | 1, V, _ =>
        change qipUnitaryValue (padOneToThreeVerifier V) ≤ _
        rw [padOneToThreeVerifier_value]
        exact hV.trans hs_le_bound
    | 2, V, _ =>
        change qipUnitaryValue (padTwoToThreeVerifier V) ≤ _
        rw [padTwoToThreeVerifier_value]
        exact hV.trans hs_le_bound
    | 3, V, _ =>
        exact hV.trans hs_le_bound
    | n + 4, V, _ =>
        have hiter := compressFuel_soundness (n + 4) V (by omega) le_rfl hV
        have h4le : ((4 ^ halvingDepth (n + 4) : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast four_pow_halvingDepth_le_sq (m := n + 4) (by omega)
        have h4pos : (0 : ℝ) < (4 ^ halvingDepth (n + 4) : ℝ) := by positivity
        have hdiv :
            (1 - s) / ((n + 4 : ℕ) : ℝ) ^ 2 ≤ (1 - s) / (4 ^ halvingDepth (n + 4) : ℝ) := by
          refine div_le_div_of_nonneg_left (by linarith) h4pos ?_
          simpa using h4le
        refine hiter.trans ?_
        linarith
  · have hdiv_nonpos : (1 - s) / (m : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le
    exact (qipUnitaryValue_le_one _).trans (by linarith)

/-- Single-instance finite-dimensional `m`-to-`3` round-reduction step toward uniform
`QIP(3) = QIP` (#12378; not the uniform complexity-class theorem of [KitaevWatrous2000] Theorem 4
or [Watrous2008] Theorem 12): every fixed finite-dimensional `m`-message verifier (`1 ≤ m`)
compresses via iterated halving to a `3`-message finite-dimensional verifier preserving perfect
completeness `1` and bounding soundness `s` by `1 - (1 - s) / m²`. -/
theorem kitaevWatrous_m_to_three {m : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) :
    ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
      ∃ (d' : ℕ) (Q : UnitaryProver (compressToThreeVerifier V hm) (Fin (d' + 1))),
        Q.acceptProb = 1) ∧
    (qipUnitaryValue V = 1 → qipUnitaryValue (compressToThreeVerifier V hm) = 1) ∧
    (∀ {s : ℝ}, qipUnitaryValue V ≤ s →
      qipUnitaryValue (compressToThreeVerifier V hm) ≤ 1 - (1 - s) / (m : ℝ) ^ 2) :=
  ⟨kitaevWatrous_m_to_three_completeness V hm,
   kitaevWatrous_m_to_three_value_eq_one V hm,
   fun hV => kitaevWatrous_m_to_three_soundness V hm hV⟩

end GeneralParallelization

end Cslib.Quantum
