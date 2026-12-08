/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.PerturbationProjection
public import Mathlib.Logic.Relation

/-!
# Stoquastic Hamiltonians and Perron–Frobenius Ground-State Theory

This module formalizes stoquastic Hermitian matrices (Hamiltonians with real entries and
non-positive off-diagonal entries in the computational basis, [BravyiBessenTerhal2006],
[BravyiDiVincenzoOliveiraTerhal2008]) together with their variational Perron–Frobenius spectral
theory:

1. **Stoquasticity and algebraic closure** (`Cslib.Quantum.IsStoquastic`,
   `Cslib.Quantum.IsStoquastic.zero`, `Cslib.Quantum.IsStoquastic.add`,
   `Cslib.Quantum.IsStoquastic.smul_nonneg`, `Cslib.Quantum.IsStoquastic.sum`,
   `Cslib.Quantum.IsStoquastic.diagonal_real`): Hermitian matrices with zero imaginary parts and
   non-positive off-diagonal entries form a convex cone containing all real diagonal matrices.
2. **Entrywise amplitude-taking and sign-free ground states** (`Cslib.Quantum.absState`,
   `Cslib.Quantum.stoquastic_rayleigh_absState_le`,
   `Cslib.Quantum.stoquastic_exists_nonneg_groundState`): replacing every amplitude `ψ_i` by
   `|ψ_i|` preserves the norm and can only lower the Rayleigh quotient of a stoquastic
   Hamiltonian, yielding a normalized entrywise nonnegative real ground-state eigenvector.
3. **Irreducibility and Perron–Frobenius uniqueness** (`Cslib.Quantum.OffDiagAdj`,
   `Cslib.Quantum.IsIrreducible`, `Cslib.Quantum.stoquastic_irreducible_unique_pos_groundState`):
   if the negative off-diagonal graph of `H` is strongly connected, then every nonzero nonnegative
   ground state is strictly positive in every coordinate, and the ground-state eigenspace is
   one-dimensional (every ground state `φ` satisfies `φ = ⟪ψ₀, φ⟫_ℂ • ψ₀`).
4. **Collatz–Wielandt variational bounds** (`Cslib.Quantum.collatzWielandt_lower`,
   `Cslib.Quantum.collatzWielandt_upper`): for any stoquastic `H` and any entrywise strictly
   positive real test vector `x : ι → ℝ`, the ground-state energy lies between the minimum and
   maximum local ratios `(realMatrix H *ᵥ x) i / x i`.

## Main definitions

* `Cslib.Quantum.IsStoquastic`: Hermitian, real-entry, non-positive off-diagonal matrix.
* `Cslib.Quantum.realMatrix`: real-part matrix `(H i j).re`.
* `Cslib.Quantum.absState`: entrywise modulus state `|ψ|_i = ‖ψ_i‖`.
* `Cslib.Quantum.IsNonnegRealState`, `Cslib.Quantum.IsPosRealState`: entrywise nonnegative and
  strictly positive real states in `EuclideanSpace ℂ ι`.
* `Cslib.Quantum.OffDiagAdj`, `Cslib.Quantum.IsIrreducible`: off-diagonal negative-entry
  adjacency and strong connectivity.

## Main results

* `Cslib.Quantum.stoquastic_rayleigh_absState_le`: `Re ⟪absState ψ, H (absState ψ)⟫ ≤ Re ⟪ψ, H ψ⟫`.
* `Cslib.Quantum.stoquastic_exists_nonneg_groundState`: existence of a unit nonnegative real
  ground state for every stoquastic Hamiltonian.
* `Cslib.Quantum.stoquastic_irreducible_unique_pos_groundState`: Perron–Frobenius existence of a
  strictly positive unit ground state `ψ₀` and simplicity `φ = ⟪ψ₀, φ⟫_ℂ • ψ₀`.
* `Cslib.Quantum.collatzWielandt_lower`, `Cslib.Quantum.collatzWielandt_upper`: Collatz–Wielandt
  enclosure of `groundEnergy` by entrywise ratios of a positive real vector.

## References

* [S. Bravyi, A. J. Bessen, B. M. Terhal, *Merlin–Arthur Games and Stoquastic Complexity*]
  [BravyiBessenTerhal2006].
* [S. Bravyi, D. P. DiVincenzo, R. Oliveira, B. M. Terhal,
  *The Complexity of Stoquastic Local Hamiltonian Problems*][BravyiDiVincenzoOliveiraTerhal2008].
* [A. Yu. Kitaev, A. H. Shen, M. N. Vyalyi, *Classical and Quantum Computation*]
  [KitaevShenVyalyi2002].
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped InnerProductSpace

/-! ### Stoquastic Hamiltonians and cone closure -/

section StoquasticDefs

/-- A complex matrix `H` is **stoquastic** if it is Hermitian, has purely real entries in the
computational basis, and has non-positive off-diagonal entries ([BravyiBessenTerhal2006],
[BravyiDiVincenzoOliveiraTerhal2008]). -/
structure IsStoquastic {ι : Type*} (H : Matrix ι ι ℂ) : Prop where
  /-- `H` is Hermitian. -/
  isHermitian : H.IsHermitian
  /-- Every entry of `H` is real in the computational basis. -/
  im_eq_zero : ∀ i j, (H i j).im = 0
  /-- Every off-diagonal entry of `H` is non-positive. -/
  offDiag_re_nonpos : ∀ i j, i ≠ j → (H i j).re ≤ 0

/-- Entrywise real part of a complex matrix `H`. -/
@[expose] def realMatrix {ι : Type*} (H : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  fun i j => (H i j).re

/-- Entrywise real-part symmetry for stoquastic (real Hermitian) matrices. -/
theorem IsStoquastic.realMatrix_symm {ι : Type*} {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    (i j : ι) : realMatrix H i j = realMatrix H j i := by
  have hij : H j i = star (H i j) := by
    have h := congrFun (congrFun hH.isHermitian.eq j) i
    simpa only [Matrix.conjTranspose_apply] using h.symm
  simp only [realMatrix, hij, Complex.star_def, Complex.conj_re]

/-- The zero matrix is stoquastic. -/
theorem IsStoquastic.zero {ι : Type*} : IsStoquastic (0 : Matrix ι ι ℂ) :=
  ⟨Matrix.isHermitian_zero, fun _ _ => rfl, fun _ _ _ => le_rfl⟩

/-- The sum of two stoquastic matrices is stoquastic. -/
theorem IsStoquastic.add {ι : Type*} {H₁ H₂ : Matrix ι ι ℂ}
    (h₁ : IsStoquastic H₁) (h₂ : IsStoquastic H₂) :
    IsStoquastic (H₁ + H₂) where
  isHermitian := h₁.isHermitian.add h₂.isHermitian
  im_eq_zero i j := by simp [h₁.im_eq_zero i j, h₂.im_eq_zero i j]
  offDiag_re_nonpos i j hij := by
    simp only [Matrix.add_apply, Complex.add_re]
    linarith [h₁.offDiag_re_nonpos i j hij, h₂.offDiag_re_nonpos i j hij]

/-- Nonnegative real scalar multiplication preserves stoquasticity. -/
theorem IsStoquastic.smul_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {H : Matrix ι ι ℂ} (hH : IsStoquastic H) :
    IsStoquastic ((c : ℂ) • H) where
  isHermitian := by
    ext i j
    have hij' : star (H j i) = H i j := congrFun (congrFun hH.isHermitian.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hij', mul_comm]
  im_eq_zero i j := by simp [hH.im_eq_zero i j]
  offDiag_re_nonpos i j hij := by
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hH.offDiag_re_nonpos i j hij)

/-- Finite sums of stoquastic matrices are stoquastic. -/
theorem IsStoquastic.sum {ι α : Type*} (s : Finset α) {f : α → Matrix ι ι ℂ}
    (hf : ∀ a ∈ s, IsStoquastic (f a)) :
    IsStoquastic (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsStoquastic.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Every real diagonal matrix is stoquastic. -/
theorem IsStoquastic.diagonal_real {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    IsStoquastic (Matrix.diagonal fun i => (d i : ℂ)) where
  isHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  im_eq_zero i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  offDiag_re_nonpos i j hij := by simp [hij]

end StoquasticDefs

/-! ### Entrywise amplitude states, positivity, and irreducibility -/

section StatesAndIrreducibility

/-- Entrywise modulus state `|ψ|` in `EuclideanSpace ℂ ι`, mapping `ψ_i ↦ (‖ψ_i‖ : ℂ)`. -/
@[expose] noncomputable def absState {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (‖ψ.ofLp i‖ : ℂ)

/-- Predicate asserting that every computational-basis amplitude of `ψ` is real and nonnegative. -/
@[expose] def IsNonnegRealState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ i, (ψ.ofLp i).im = 0 ∧ 0 ≤ (ψ.ofLp i).re

/-- Predicate asserting that every computational-basis amplitude of `ψ` is real and strictly
positive. -/
@[expose] def IsPosRealState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ i, (ψ.ofLp i).im = 0 ∧ 0 < (ψ.ofLp i).re

/-- Directed off-diagonal adjacency graph of `H`: there is an edge `i → j` iff `i ≠ j` and
`(H i j).re < 0`. -/
@[expose] def OffDiagAdj {ι : Type*} (H : Matrix ι ι ℂ) (i j : ι) : Prop :=
  i ≠ j ∧ (H i j).re < 0

/-- A matrix `H` is **irreducible** if its off-diagonal negative-entry graph `OffDiagAdj H` is
strongly connected (`∀ i j, ReflTransGen (OffDiagAdj H) i j`). -/
@[expose] def IsIrreducible {ι : Type*} (H : Matrix ι ι ℂ) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (OffDiagAdj H) i j

/-- Every entrywise strictly positive real state is nonnegative. -/
theorem IsPosRealState.isNonnegRealState {ι : Type*} {ψ : EuclideanSpace ℂ ι}
    (hψ : IsPosRealState ψ) : IsNonnegRealState ψ :=
  fun i => ⟨(hψ i).1, le_of_lt (hψ i).2⟩

/-- Taking entrywise moduli preserves the `L²` norm. -/
theorem norm_absState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ‖absState ψ‖ = ‖ψ‖ := by
  have hsq : ‖absState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [absState]
  nlinarith [norm_nonneg (absState ψ), norm_nonneg ψ]

/-- `absState ψ` is entrywise real and nonnegative. -/
theorem isNonnegRealState_absState {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    IsNonnegRealState (absState ψ) := by
  intro i
  simp [absState]

/-- Real-part expansion of `Re ⟪ψ, H ψ⟫` for a real-entry matrix `H`. -/
private theorem re_inner_toEuclideanCLM_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hreal : ∀ i j, (H i j).im = 0) (ψ : EuclideanSpace ℂ ι) :
    (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re =
      ∑ i : ι, ∑ j : ι, (H i j).re * (star (ψ.ofLp i) * ψ.ofLp j).re := by
  rw [inner_toEuclideanCLM_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hHij : H i j = ((H i j).re : ℂ) := Complex.ext rfl (by simp [hreal i j])
  calc
    (star (ψ.ofLp i) * H i j * ψ.ofLp j).re
        = (((H i j).re : ℂ) * (star (ψ.ofLp i) * ψ.ofLp j)).re := by
          congr 1; nth_rw 1 [hHij]; ring
    _ = (H i j).re * (star (ψ.ofLp i) * ψ.ofLp j).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- For a stoquastic Hamiltonian `H`, taking entrywise absolute values of any state `ψ` can only
decrease (or preserve) the Rayleigh expectation value `Re ⟪ψ, H ψ⟫`. -/
theorem stoquastic_rayleigh_absState_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : IsStoquastic H) (ψ : EuclideanSpace ℂ ι) :
    (⟪absState ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H (absState ψ)⟫_ℂ).re ≤
      (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re := by
  rw [re_inner_toEuclideanCLM_real hH.im_eq_zero (absState ψ),
    re_inner_toEuclideanCLM_real hH.im_eq_zero ψ]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have habs :
      (star ((absState ψ).ofLp i) * (absState ψ).ofLp j).re = ‖ψ.ofLp i‖ * ‖ψ.ofLp j‖ := by
    simp [absState]
  rw [habs]
  by_cases hij : i = j
  · subst hij
    have hdiag : (star (ψ.ofLp i) * ψ.ofLp i).re = ‖ψ.ofLp i‖ * ‖ψ.ofLp i‖ := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, sq]
    rw [hdiag]
  · have hre_le : (star (ψ.ofLp i) * ψ.ofLp j).re ≤ ‖ψ.ofLp i‖ * ‖ψ.ofLp j‖ := by
      calc
        (star (ψ.ofLp i) * ψ.ofLp j).re ≤ ‖star (ψ.ofLp i) * ψ.ofLp j‖ := Complex.re_le_norm _
        _ = ‖star (ψ.ofLp i)‖ * ‖ψ.ofLp j‖ := norm_mul _ _
        _ = ‖ψ.ofLp i‖ * ‖ψ.ofLp j‖ := by rw [norm_star]
    exact mul_le_mul_of_nonpos_left hre_le (hH.offDiag_re_nonpos i j hij)

end StatesAndIrreducibility

/-! ### Perron–Frobenius ground-state existence, positivity, and uniqueness -/

section PerronFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Every nonzero nonnegative real state has at least one strictly positive coordinate. -/
private theorem exists_pos_re_of_nonneg_ne_zero {ψ : EuclideanSpace ℂ ι}
    (hψ_ne : ψ ≠ 0) (hψ_nonneg : IsNonnegRealState ψ) :
    ∃ j₀ : ι, 0 < (ψ.ofLp j₀).re := by
  by_contra hall
  push Not at hall
  apply hψ_ne
  ext k
  apply Complex.ext
  · simp only [WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_re]
    exact le_antisymm (hall k) (hψ_nonneg k).2
  · simp only [WithLp.ofLp_zero, Pi.zero_apply, Complex.zero_im]
    exact (hψ_nonneg k).1

/-- Coordinatewise real-part eigenvector identity for a real-entry matrix `H` acting on a real
state `ψ`. -/
private theorem realMatrix_mulVec_of_eigenvector {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    {ψ : EuclideanSpace ℂ ι} (hψ_im : ∀ i, (ψ.ofLp i).im = 0) {μ : ℝ}
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (μ : ℂ) • ψ) (i : ι) :
    (realMatrix H *ᵥ fun j => (ψ.ofLp j).re) i = μ * (ψ.ofLp i).re := by
  have hi := congrArg (fun v : EuclideanSpace ℂ ι => (v.ofLp i).re) heig
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hi
  rw [Matrix.mulVec, dotProduct, ← hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [realMatrix, hH.im_eq_zero i j, hψ_im j, mul_zero, sub_zero]

/-- One-step positivity propagation along an off-diagonal negative edge `OffDiagAdj H i j` for any
nonnegative real eigenvector of a stoquastic matrix `H`. -/
private theorem pos_of_offDiagAdj_pos {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    {ψ : EuclideanSpace ℂ ι} (hψ : IsNonnegRealState ψ) {μ : ℝ}
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (μ : ℂ) • ψ)
    {i j : ι} (hadj : OffDiagAdj H i j) (hj : 0 < (ψ.ofLp j).re) :
    0 < (ψ.ofLp i).re := by
  by_contra hi_not_pos
  have hi0 : (ψ.ofLp i).re = 0 := le_antisymm (not_lt.mp hi_not_pos) (hψ i).2
  have hrow := realMatrix_mulVec_of_eigenvector hH (fun k => (hψ k).1) heig i
  rw [hi0, mul_zero, Matrix.mulVec, dotProduct] at hrow
  have hterm_nonpos : ∀ k ∈ (Finset.univ : Finset ι), realMatrix H i k * (ψ.ofLp k).re ≤ 0 := by
    intro k _
    by_cases hki : k = i
    · subst hki; simp [hi0]
    · exact mul_nonpos_of_nonpos_of_nonneg (hH.offDiag_re_nonpos i k (Ne.symm hki)) (hψ k).2
  have hj_neg : realMatrix H i j * (ψ.ofLp j).re < 0 := mul_neg_of_neg_of_pos hadj.2 hj
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k => realMatrix H i k * (ψ.ofLp k).re) (Finset.mem_univ j)
  have herase : ∑ k ∈ Finset.univ.erase j, realMatrix H i k * (ψ.ofLp k).re ≤ 0 :=
    Finset.sum_nonpos fun k hk => hterm_nonpos k (Finset.mem_of_mem_erase hk)
  linarith

/-- For an irreducible stoquastic Hamiltonian `H`, every nonzero nonnegative real eigenvector is
entrywise strictly positive. -/
theorem isPosRealState_of_nonneg_eigenvector {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    (hIrr : IsIrreducible H) {ψ : EuclideanSpace ℂ ι} (hψ_ne : ψ ≠ 0)
    (hψ_nonneg : IsNonnegRealState ψ) {μ : ℝ}
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (μ : ℂ) • ψ) :
    IsPosRealState ψ := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_re_of_nonneg_ne_zero hψ_ne hψ_nonneg
  intro i
  refine ⟨(hψ_nonneg i).1, ?_⟩
  have hpath : Relation.ReflTransGen (OffDiagAdj H) i j₀ := hIrr i j₀
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact hj₀
  | head hadj _ ih => exact pos_of_offDiagAdj_pos hH hψ_nonneg heig hadj ih

variable [Nonempty ι]

/-- Every stoquastic Hamiltonian admits a normalized entrywise nonnegative real ground-state
eigenvector attaining `groundEnergy hH.isHermitian`. -/
theorem stoquastic_exists_nonneg_groundState {H : Matrix ι ι ℂ} (hH : IsStoquastic H) :
    ∃ ψ : EuclideanSpace ℂ ι,
      ‖ψ‖ = 1 ∧
      IsNonnegRealState ψ ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (groundEnergy hH.isHermitian : ℂ) • ψ ∧
      (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re = groundEnergy hH.isHermitian := by
  obtain ⟨φ, hφ_norm, _, hφ_ray⟩ := exists_groundState hH.isHermitian
  let ψ : EuclideanSpace ℂ ι := absState φ
  have hψ_norm : ‖ψ‖ = 1 := by rw [norm_absState, hφ_norm]
  have hψ_ray : (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re = groundEnergy hH.isHermitian :=
    le_antisymm ((stoquastic_rayleigh_absState_le hH φ).trans_eq hφ_ray)
      (groundEnergy_le_rayleigh hH.isHermitian hψ_norm)
  have hψ_min :
      (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re = groundEnergy hH.isHermitian * ‖ψ‖ ^ 2 := by
    rw [hψ_norm, one_pow, mul_one, hψ_ray]
  exact ⟨ψ, hψ_norm, isNonnegRealState_absState φ,
    isEigenvector_of_rayleigh_eq_groundEnergy hH.isHermitian hψ_min, hψ_ray⟩

/-- Taking entrywise moduli of any ground-state eigenvector of a stoquastic matrix `H` produces a
ground-state eigenvector of `H`. -/
theorem absState_isGroundState {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    {φ : EuclideanSpace ℂ ι}
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H φ = (groundEnergy hH.isHermitian : ℂ) • φ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) H (absState φ) =
      (groundEnergy hH.isHermitian : ℂ) • absState φ := by
  have hφ_ray :
      (⟪φ, Matrix.toEuclideanCLM (𝕜 := ℂ) H φ⟫_ℂ).re = groundEnergy hH.isHermitian * ‖φ‖ ^ 2 := by
    rw [heig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
    change groundEnergy hH.isHermitian * ((‖φ‖ : ℂ) ^ 2).re =
      groundEnergy hH.isHermitian * ‖φ‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hle :
      (⟪absState φ, Matrix.toEuclideanCLM (𝕜 := ℂ) H (absState φ)⟫_ℂ).re ≤
        groundEnergy hH.isHermitian * ‖absState φ‖ ^ 2 := by
    rw [norm_absState]
    exact (stoquastic_rayleigh_absState_le hH φ).trans_eq hφ_ray
  exact isEigenvector_of_rayleigh_eq_groundEnergy hH.isHermitian
    (le_antisymm hle (groundEnergy_mul_norm_sq_le hH.isHermitian (absState φ)))

/-- **Perron–Frobenius Theorem for Irreducible Stoquastic Hamiltonians**: if `H` is stoquastic
and irreducible, then there exists a normalized entrywise strictly positive ground state `ψ₀`,
and the ground-state eigenspace is one-dimensional (every ground state `φ` satisfies
`φ = ⟪ψ₀, φ⟫_ℂ • ψ₀`). -/
theorem stoquastic_irreducible_unique_pos_groundState {H : Matrix ι ι ℂ}
    (hH : IsStoquastic H) (hIrr : IsIrreducible H) :
    ∃ ψ₀ : EuclideanSpace ℂ ι,
      ‖ψ₀‖ = 1 ∧
      IsPosRealState ψ₀ ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ₀ = (groundEnergy hH.isHermitian : ℂ) • ψ₀ ∧
      ∀ φ : EuclideanSpace ℂ ι,
        Matrix.toEuclideanCLM (𝕜 := ℂ) H φ = (groundEnergy hH.isHermitian : ℂ) • φ →
        φ = ⟪ψ₀, φ⟫_ℂ • ψ₀ := by
  obtain ⟨ψ₀, hψ₀_norm, hψ₀_nonneg, hψ₀_eig, _⟩ := stoquastic_exists_nonneg_groundState hH
  have hψ₀_ne : ψ₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hψ₀_norm
    norm_num at hψ₀_norm
  have hψ₀_pos : IsPosRealState ψ₀ :=
    isPosRealState_of_nonneg_eigenvector hH hIrr hψ₀_ne hψ₀_nonneg hψ₀_eig
  refine ⟨ψ₀, hψ₀_norm, hψ₀_pos, hψ₀_eig, fun φ hφ_eig => ?_⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hψ₀_i₀_ne : ψ₀.ofLp i₀ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith [(hψ₀_pos i₀).2]
  let c : ℂ := φ.ofLp i₀ / ψ₀.ofLp i₀
  let χ : EuclideanSpace ℂ ι := φ - c • ψ₀
  have hχ_eig : Matrix.toEuclideanCLM (𝕜 := ℂ) H χ = (groundEnergy hH.isHermitian : ℂ) • χ := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) H (φ - c • ψ₀) =
      (groundEnergy hH.isHermitian : ℂ) • (φ - c • ψ₀)
    rw [map_sub, map_smul, hφ_eig, hψ₀_eig, smul_sub, smul_comm c]
  have hχ_i₀ : χ.ofLp i₀ = 0 := by
    simp only [χ, c, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hψ₀_i₀_ne, sub_self]
  have hχ_zero : χ = 0 := by
    by_contra hχ_ne
    have habs_ne : absState χ ≠ 0 := by
      intro h0
      exact hχ_ne (norm_eq_zero.mp (by rw [← norm_absState, h0, norm_zero]))
    have habs_pos : IsPosRealState (absState χ) :=
      isPosRealState_of_nonneg_eigenvector hH hIrr habs_ne (isNonnegRealState_absState χ)
        (absState_isGroundState hH hχ_eig)
    have hpos_i₀ : 0 < ‖χ.ofLp i₀‖ := by
      simpa only [absState, Complex.ofReal_re] using (habs_pos i₀).2
    rw [hχ_i₀, norm_zero] at hpos_i₀
    exact lt_irrefl 0 hpos_i₀
  have hφ_eq : φ = c • ψ₀ := sub_eq_zero.mp hχ_zero
  have hc_eq : ⟪ψ₀, φ⟫_ℂ = c := by
    rw [hφ_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀_norm]
    simp
  rw [hc_eq]
  exact hφ_eq

end PerronFrobenius

/-! ### Collatz–Wielandt variational bounds -/

section CollatzWielandt

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Collatz–Wielandt lower bound**: for any stoquastic matrix `H` and any entrywise strictly
positive real test vector `x : ι → ℝ`,
`min_i ((realMatrix H *ᵥ x) i / x i) ≤ groundEnergy hH.isHermitian`. -/
theorem collatzWielandt_lower {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (realMatrix H *ᵥ x) i / x i) ≤
      groundEnergy hH.isHermitian := by
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => (realMatrix H *ᵥ x) i / x i)
  obtain ⟨ψ, hψ_norm, hψ_nonneg, hψ_eig, _⟩ := stoquastic_exists_nonneg_groundState hH
  let y : ι → ℝ := fun i => (ψ.ofLp i).re
  have hy_nonneg : ∀ i, 0 ≤ y i := fun i => (hψ_nonneg i).2
  have hψ_ne : ψ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hψ_norm; norm_num at hψ_norm
  have hsum_pos : 0 < ∑ i : ι, x i * y i := by
    obtain ⟨i₀, hi₀⟩ := exists_pos_re_of_nonneg_ne_zero hψ_ne hψ_nonneg
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => x i * y i) (Finset.mem_univ i₀)
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, x i * y i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hx i)) (hy_nonneg i)
    have hterm : 0 < x i₀ * y i₀ := mul_pos (hx i₀) hi₀
    linarith
  have hquad_eig :
      ∑ i : ι, x i * (realMatrix H *ᵥ y) i = groundEnergy hH.isHermitian * ∑ i : ι, x i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [realMatrix_mulVec_of_eigenvector hH (fun k => (hψ_nonneg k).1) hψ_eig i]
    ring
  have hquad_symm :
      ∑ i : ι, x i * (realMatrix H *ᵥ y) i = ∑ j : ι, y j * (realMatrix H *ᵥ x) j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hH.realMatrix_symm i j]
    ring
  have hle_sum : m * ∑ j : ι, x j * y j ≤ ∑ j : ι, y j * (realMatrix H *ᵥ x) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hm_le : m ≤ (realMatrix H *ᵥ x) j / x j :=
      Finset.inf'_le (fun i => (realMatrix H *ᵥ x) i / x i) (Finset.mem_univ j)
    have hmul : m * x j ≤ (realMatrix H *ᵥ x) j := (le_div_iff₀ (hx j)).mp hm_le
    calc
      m * (x j * y j) = y j * (m * x j) := by ring
      _ ≤ y j * (realMatrix H *ᵥ x) j := mul_le_mul_of_nonneg_left hmul (hy_nonneg j)
  exact le_of_mul_le_mul_right (by linarith) hsum_pos

/-- **Collatz–Wielandt upper bound**: for any stoquastic matrix `H` and any entrywise strictly
positive real test vector `x : ι → ℝ`,
`groundEnergy hH.isHermitian ≤ max_i ((realMatrix H *ᵥ x) i / x i)`. -/
theorem collatzWielandt_upper {H : Matrix ι ι ℂ} (hH : IsStoquastic H)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    groundEnergy hH.isHermitian ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => (realMatrix H *ᵥ x) i / x i) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => (realMatrix H *ᵥ x) i / x i)
  let ψ : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => (x i : ℂ)
  have hnorm_sq : ‖ψ‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ψ, abs_of_pos (hx i)]
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := by
    rw [hnorm_sq]
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => x i ^ 2) (Finset.mem_univ i₀)
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, x i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : 0 < x i₀ ^ 2 := sq_pos_of_pos (hx i₀)
    linarith
  have hray : (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re =
      ∑ i : ι, x i * (realMatrix H *ᵥ x) i := by
    rw [re_inner_toEuclideanCLM_real hH.im_eq_zero ψ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, realMatrix]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ψ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hray_le : (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re ≤ M * ‖ψ‖ ^ 2 := by
    rw [hray, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle_M : (realMatrix H *ᵥ x) i / x i ≤ M :=
      Finset.le_sup' (fun k => (realMatrix H *ᵥ x) k / x k) (Finset.mem_univ i)
    have hmul : (realMatrix H *ᵥ x) i ≤ M * x i := (div_le_iff₀ (hx i)).mp hle_M
    calc
      x i * (realMatrix H *ᵥ x) i ≤ x i * (M * x i) :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt (hx i))
      _ = M * x i ^ 2 := by ring
  exact le_of_mul_le_mul_right ((groundEnergy_mul_norm_sq_le hH.isHermitian ψ).trans hray_le)
    hnorm_pos

end CollatzWielandt

end Cslib.Quantum

end
