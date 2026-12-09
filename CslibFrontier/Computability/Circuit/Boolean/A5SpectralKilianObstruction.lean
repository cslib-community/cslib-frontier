/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.GroupTheory.SL2F4Fourier
public import CslibFrontier.Foundations.RepresentationTheory.MatrixFourierConvolution
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.GroupTheory.SL2F4Gowers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `A₅ ↪ SO(3, ℝ)` spectral flatness, inverse-pair, `AND₄`, and Kilian obstruction

This module formalizes exact unconditional obstructions against naive spectral-truncation and
local-peeling lower-bound arguments on width-5 (`A₅`) Barrington branching programs
[Barrington1989] embedded in `SO(3, ℝ)` via `Cslib.icosahedralRep` and its Galois conjugate
`Cslib.icosahedralConjRep` (`5A ↔ 5B`).

1. **`A₅` generation, faithfulness, Haar mean, and Schur orthogonality:**
   The `3`-cycles `h3A₀ = (0 1 2)` and `h3A₁ = (2 3 4)` generate all of `A₅`
   (`subgroupClosure_h3A_eq_top`). Every faithful orthogonal representation
   `ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ`—in particular both
   `Cslib.icosahedralRep` and `Cslib.icosahedralConjRep` (`icosahedralConjRep_injective`)—has exact
   Haar mean `0` (`sum_rep_eq_zero_of_orth_inj`) and exact 81-entry Schur orthogonality
   `∑ g, (ρ g) i j * (ρ g) k l = 20 * δ_{ik} * δ_{jl}` (`schur_orthogonality_of_orth_inj`).
2. **Matrix Boolean Fourier transform, Parseval, and read-once factorization:**
   Reusing `Cslib.BitString.fourierCoeff` [ODonnell2014] entrywise (`matrixFourierCoeff`) and
   `Cslib.frobNormSq` (`MatrixFourierConvolution`), every orthogonal matrix-valued Boolean function
   has total squared Frobenius Fourier energy `3`
   (`sum_frobNormSq_matrixFourierCoeff_of_orthogonal`). For any read-once `A₅` program
   `readOnceProg hs`, every Fourier mode factors as an ordered product of single-bit transfer
   matrices `stepMat` (`matrixFourierCoeff_readOnceProg`).
3. **Galois-invariant `2`-bit `3A` block contraction and uniform spectral flattening:**
   Using only the Galois-invariant trace sum `tr(ρ(h3A₀ h3A₁)) + tr(ρ(h3A₀ h3A₁⁻¹)) = 1`, every
   `2`-bit block satisfies `frobNormSq (stepMat a H₀ * stepMat b H₁) = if a = b then 7/8 else 5/8`
   (`frobNormSq_stepPair_eq`). Frobenius submultiplicativity (`Cslib.frobNormSq_mul_le`) yields
   uniform exponential flattening `≤ (7/8)^m` across all `2^{2m}` modes of `qWitness m`
   (`frobNormSq_matrixFourierCoeff_qWitness_le`), while the planted inverse-pair
   `qWitness m * (qWitness m).inv` has constant trace `3` (`trace_qWitness_mul_inv`) and the
   uncoupled expectation decays as `≤ (7/8)^m` (`expect_trace_qWitness_uncoupled_le`).
4. **All-degree truncation collapse and Frobenius-vs-operator-norm regression:**
   For every fixed degree `d`, the degree-`≤ d` Frobenius Fourier energy of `qWitness m` converges
   to `0` as `m → ∞` (`tendsto_sum_degLe_frobNormSq_qWitness_zero`), and at `m = 108` (`n = 216`)
   the `deg ≤ 3` truncation already captures strictly less than `1` of the total Parseval energy `3`
   (`sum_degLe3_frobNormSq_qWitness_lt_one`). Conversely,
   `frobNormSq ((1/4) • (R - A)) = (3 - tr(A R))/8` for orthogonal `R` and orthogonal involution `A`
   (`frobNormSq_quarter_sub_involution_eq`), achieving `1/2 > 1/4` on `a3 = (0 1)(2 4)` and
   `R = h3A₀ * h3A₁` (`frobNormSq_quarter_sub_involution_witness`).
5. **Cyclically locally reduced `AND₄` and Kilian randomization:**
   The 16-instruction depth-2 Barrington program `and4Prog` computes `AND₄` with `h3A₀ * h3A₁ ≠ 1`
   (`and4Prog_computes`) and is cyclically locally reduced (`isLocallyReduced_and4Prog`). Concrete
   premultiplied Kilian (1988) randomization `kilianProg P s` preserves length, local reducedness
   (`isLocallyReduced_kilianProg`), and exact evaluation whenever `s 0 = s L = 1`
   (`eval_kilianProg_pinned`), while having exact 3600-pair independent Haar marginals `0`
   (`sum_kilian_marginal_eq_zero`).

## Main definitions

* `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.matrixFourierCoeff`: entrywise Boolean
  Fourier coefficient of a `3 × 3` real matrix function via `Cslib.BitString.fourierCoeff`.
* `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.stepMat`: single-bit transfer matrix
  `(1/2) • (1 + (-1)^s • M)`.
* `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.readOnceProg`,
  `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.h3A₀`,
  `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.h3A₁`,
  `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.qWitness`: read-once `A₅` branching program
  witness.
* `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.and4Prog`,
  `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.IsLocallyReduced`,
  `Cslib.Circuits.Boolean.A5SpectralKilianObstruction.kilianProg`: non-local `16`-instruction
  `AND₄` program, cyclic local-reducedness predicate, and concrete Kilian randomization.

## Main results

All declarations below live in `Cslib.Circuits.Boolean.A5SpectralKilianObstruction`:

* `subgroupClosure_h3A_eq_top`
* `icosahedralConjRep_injective`
* `sum_rep_eq_zero_of_orth_inj`
* `schur_orthogonality_of_orth_inj`
* `sum_frobNormSq_matrixFourierCoeff`
* `sum_frobNormSq_matrixFourierCoeff_of_orthogonal`
* `matrixFourierCoeff_readOnceProg`
* `frobNormSq_stepPair_eq`
* `frobNormSq_matrixFourierCoeff_qWitness_le`
* `trace_qWitness_mul_inv`
* `expect_trace_qWitness_uncoupled_le`
* `sum_degLe_frobNormSq_qWitness_le`
* `tendsto_sum_degLe_frobNormSq_qWitness_zero`
* `sum_degLe3_frobNormSq_qWitness_lt_one`
* `frobNormSq_quarter_sub_involution_eq`
* `frobNormSq_quarter_sub_involution_witness`
* `and4Prog_computes`
* `isLocallyReduced_and4Prog`
* `eval_kilianProg`
* `eval_kilianProg_pinned`
* `isLocallyReduced_kilianProg`
* `sum_kilian_marginal_eq_zero`
* `a5_so3_spectral_kilian_obstruction`

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Circuits.Boolean.A5SpectralKilianObstruction

open Cslib Cslib.BranchingPrograms Cslib.BitString Equiv Equiv.Perm Finset Matrix
open scoped BigOperators

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev A5 := alternatingGroup (Fin 5)

/-! ### 1. Frobenius norm helpers, Boolean matrix Fourier transform, and `A₅` generators -/

private theorem frobNormSq_nonneg (A : Mat3) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem frobNormSq_eq_trace_transpose_mul (A : Mat3) : frobNormSq A = (Aᵀ * A).trace := by
  rw [frobNormSq_eq_trace_mul_transpose, Matrix.trace_mul_comm]

private theorem frobNormSq_eq_zero_iff (A : Mat3) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro hf
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)).mp hf
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_self_nonneg (A i k)).mp (hrow i (mem_univ i)) j (mem_univ j)
    exact mul_self_eq_zero.mp hij
  · rintro rfl
    simp [frobNormSq]

/-- Entrywise Boolean Fourier (Walsh–Hadamard) coefficient of a `3 × 3` real matrix function,
defined via `Cslib.BitString.fourierCoeff`. -/
@[expose] noncomputable def matrixFourierCoeff {n : ℕ}
    (F : (Fin n → Bool) → Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => BitString.fourierCoeff (fun x => F x i j) S

/-- Normalized sum representation of `matrixFourierCoeff`. -/
theorem matrixFourierCoeff_eq_sum {n : ℕ}
    (F : (Fin n → Bool) → Matrix (Fin 3) (Fin 3) ℝ) (S : Finset (Fin n)) :
    matrixFourierCoeff F S =
      ((2 : ℝ) ^ n)⁻¹ • ∑ x : Fin n → Bool, BitString.chi ℝ S x • F x := by
  ext i j
  simp only [matrixFourierCoeff, Matrix.of_apply, BitString.fourierCoeff_eq_sum,
    Fintype.card_fin, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Matrix Parseval identity:** summing squared Frobenius norms of all Boolean Fourier
coefficients equals the uniform expectation of the squared Frobenius norm. -/
theorem sum_frobNormSq_matrixFourierCoeff {n : ℕ}
    (F : (Fin n → Bool) → Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ S : Finset (Fin n), frobNormSq (matrixFourierCoeff F S) =
      𝔼 x : Fin n → Bool, frobNormSq (F x) := by
  simp only [frobNormSq, ← sq, matrixFourierCoeff, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin 3, ∑ S : Finset (Fin n), ∑ j : Fin 3,
      BitString.fourierCoeff (fun x => F x i j) S ^ 2 =
      ∑ j : Fin 3, 𝔼 x : Fin n → Bool, (F x i j) ^ 2 := fun i => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      (BitString.expect_sq_eq_sum_fourierCoeff_sq (fun x => F x i j)).symm
  simp_rw [hswap, ← Finset.expect_sum_comm]

/-- **Orthogonal matrix Parseval identity:** every `O(3, ℝ)`-valued Boolean function has total
squared Frobenius Fourier energy identically equal to `3`. -/
theorem sum_frobNormSq_matrixFourierCoeff_of_orthogonal {n : ℕ}
    {F : (Fin n → Bool) → Matrix (Fin 3) (Fin 3) ℝ} (hO : ∀ x, (F x)ᵀ * F x = 1) :
    ∑ S : Finset (Fin n), frobNormSq (matrixFourierCoeff F S) = 3 := by
  rw [sum_frobNormSq_matrixFourierCoeff]
  have hf : ∀ x : Fin n → Bool, frobNormSq (F x) = 3 := fun x => by
    rw [frobNormSq_eq_trace_transpose_mul, hO x, Matrix.trace_one, Fintype.card_fin]
    norm_num
  simp_rw [hf]
  exact Finset.expect_const Finset.univ_nonempty (3 : ℝ)

/-- Single-bit read-once Fourier transfer matrix `(1/2) • (1 + (-1)^s • M)`. -/
@[expose] noncomputable def stepMat (s : Bool) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ)⁻¹ • (1 + (if s then (-1 : ℝ) else 1) • M)

/-- Construct an even permutation in `A₅` as a product of two transpositions. -/
@[expose] def mkAlt2 (a b c d : Fin 5) (hab : a ≠ b := by decide)
    (hcd : c ≠ d := by decide) : alternatingGroup (Fin 5) :=
  ⟨swap a b * swap c d,
    Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩⟩

/-- Canonical `3`-cycle generator `h3A₀ = (0 1 2) ∈ A₅`. -/
@[expose] def h3A₀ : alternatingGroup (Fin 5) := mkAlt2 0 1 1 2

/-- Canonical `3`-cycle generator `h3A₁ = (2 3 4) ∈ A₅`. -/
@[expose] def h3A₁ : alternatingGroup (Fin 5) := mkAlt2 2 3 3 4

/-- Read-once `1`-bit-per-step `A₅` monoid program selecting `hs k` on `x k = true` and `1`
otherwise. -/
@[expose] def readOnceProg {n : ℕ} (hs : Fin n → alternatingGroup (Fin 5)) :
    MonoidProgram (Fin n) Bool (alternatingGroup (Fin 5)) :=
  FreeMonoid.ofList ((List.finRange n).map fun k => .cond k (hs k) 1)

/-- Alternating `2m`-bit read-once `A₅` witness program using the `3A` generators `h3A₀, h3A₁`. -/
@[expose] def qWitness (m : ℕ) :
    MonoidProgram (Fin (2 * m)) Bool (alternatingGroup (Fin 5)) :=
  readOnceProg fun k => if k.val % 2 = 0 then h3A₀ else h3A₁

private theorem h3A₀_ne_one : h3A₀ ≠ 1 := fun h => by
  have h0 := congrFun (congrArg (fun a : A5 => (a.val : Fin 5 → Fin 5)) h) 0
  simp [h3A₀, mkAlt2, swap_apply_def] at h0

private theorem h3A₀_cube : h3A₀ ^ 3 = 1 := Subtype.ext <| Perm.ext fun i => by
  simp only [Subgroup.coe_one, h3A₀, mkAlt2, pow_succ, pow_zero, one_mul, Perm.one_apply]
  fin_cases i <;> simp [swap_apply_def]

private theorem h3A₁_ne_one : h3A₁ ≠ 1 := fun h => by
  have h2 := congrFun (congrArg (fun a : A5 => (a.val : Fin 5 → Fin 5)) h) 2
  simp [h3A₁, mkAlt2, swap_apply_def] at h2

private theorem h3A₁_cube : h3A₁ ^ 3 = 1 := Subtype.ext <| Perm.ext fun i => by
  simp only [Subgroup.coe_one, h3A₁, mkAlt2, pow_succ, pow_zero, one_mul, Perm.one_apply]
  fin_cases i <;> simp [swap_apply_def]

/-- The product `h3A₀ * h3A₁` is a nontrivial `5`-cycle in `A₅`. -/
theorem h3A_prod_ne_one : h3A₀ * h3A₁ ≠ 1 := fun h => by
  have h0 := congrFun (congrArg (fun a : A5 => (a.val : Fin 5 → Fin 5)) h) 0
  simp [h3A₀, h3A₁, mkAlt2, swap_apply_def] at h0

private theorem h3A_prod_pow_five : (h3A₀ * h3A₁) ^ 5 = 1 := Subtype.ext <| Perm.ext fun i => by
  simp only [Subgroup.coe_one, Subgroup.coe_mul, h3A₀, h3A₁, mkAlt2, pow_succ, pow_zero,
    one_mul, Perm.mul_apply, Perm.one_apply]
  fin_cases i <;> simp [swap_apply_def]

/-- **Full `A₅` generation:** the two `3`-cycles `h3A₀ = (0 1 2)` and `h3A₁ = (2 3 4)` generate
all `60` elements of `alternatingGroup (Fin 5)`. -/
theorem subgroupClosure_h3A_eq_top :
    Subgroup.closure ({h3A₀, h3A₁} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  set H := Subgroup.closure ({h3A₀, h3A₁} : Set A5)
  have hh0 : h3A₀ ∈ H := Subgroup.subset_closure (by simp)
  have hh1 : h3A₁ ∈ H := Subgroup.subset_closure (by simp)
  let v : A5 := h3A₀ * h3A₁ * h3A₀ * h3A₁⁻¹
  have hv_mem : v ∈ H := mul_mem (mul_mem (mul_mem hh0 hh1) hh0) (inv_mem hh1)
  have hv_ne : v ≠ 1 := fun h => by
    have h0 := congrFun (congrArg (fun a : A5 => (a.val : Fin 5 → Fin 5)) h) 0
    simp [v, h3A₀, h3A₁, mkAlt2, swap_inv, swap_apply_def] at h0
  have hv_sq : v ^ 2 = 1 := Subtype.ext <| Perm.ext fun i => by
    simp only [Subgroup.coe_one, Subgroup.coe_mul, Subgroup.coe_inv, v, h3A₀, h3A₁, mkAlt2,
      pow_succ, pow_zero, one_mul, _root_.mul_inv_rev, swap_inv, Perm.mul_apply, Perm.one_apply]
    fin_cases i <;> simp [swap_apply_def]
  have hd_of_ord : ∀ (g : A5) (hg : g ∈ H) (p : ℕ), orderOf g = p → p ∣ Nat.card H :=
    fun g hg p hp => by
      have hord : orderOf (⟨g, hg⟩ : H) = p := by
        rw [← Subgroup.orderOf_coe]; exact hp
      simpa only [hord] using orderOf_dvd_natCard (⟨g, hg⟩ : H)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd2 : 2 ∣ Nat.card H := hd_of_ord v hv_mem 2 (orderOf_eq_prime hv_sq hv_ne)
  have hd3 : 3 ∣ Nat.card H := hd_of_ord h3A₀ hh0 3 (orderOf_eq_prime h3A₀_cube h3A₀_ne_one)
  have hd5 : 5 ∣ Nat.card H :=
    hd_of_ord (h3A₀ * h3A₁) (mul_mem hh0 hh1) 5
      (orderOf_eq_prime h3A_prod_pow_five h3A_prod_ne_one)
  have hd30 : 30 ∣ Nat.card H :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd2 hd3) hd5
  have hcardA5 : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]; rfl
  have hmul : H.index * Nat.card H = 60 := by rw [← hcardA5]; exact H.index_mul_card
  have hidx_cases : H.index = 1 ∨ H.index = 2 := by
    obtain ⟨k, hk⟩ := hd30
    rw [hk] at hmul
    have hmul' : 30 * (H.index * k) = 60 := by linarith
    have hk2 : H.index * k = 2 := by omega
    have hk_le : k ≤ 2 := by
      have hpos : 0 < H.index := by
        by_contra h0
        simp only [Nat.eq_zero_of_not_pos h0, zero_mul] at hk2
        omega
      nlinarith
    interval_cases k <;> omega
  rcases hidx_cases with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have : H.Normal := Subgroup.normal_of_index_eq_two h2
    have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
    · exact h3A₀_ne_one (Subgroup.mem_bot.mp (hbot ▸ hh0))
    · rw [htop, Subgroup.index_top] at h2; omega

/-! ### 2. `SO(3, ℝ)` character identities, Haar mean, and Schur orthogonality -/

private theorem so3_adjugate_eq_transpose {M : Mat3} (hO : Mᵀ * M = 1) (hD : M.det = 1) :
    M.adjugate = Mᵀ := by
  calc M.adjugate = (Mᵀ * M) * M.adjugate := by rw [hO, Matrix.one_mul]
    _ = Mᵀ * (M * M.adjugate) := Matrix.mul_assoc _ _ _
    _ = Mᵀ * (M.det • 1) := by rw [Matrix.mul_adjugate]
    _ = Mᵀ := by rw [hD, one_smul, Matrix.mul_one]

private theorem so3_trace_sq {M : Mat3} (hO : Mᵀ * M = 1) (hD : M.det = 1) :
    (M * M).trace = M.trace ^ 2 - 2 * M.trace := by
  have hadj : 2 * M.adjugate.trace = M.trace ^ 2 - (M * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.adjugate_fin_three, Matrix.of_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [so3_adjugate_eq_transpose hO hD, Matrix.trace_transpose] at hadj
  linarith

private theorem so3_cayley_hamilton {M : Mat3} (hO : Mᵀ * M = 1) (hD : M.det = 1) :
    M * M * M - M.trace • (M * M) + M.trace • M - 1 = 0 := by
  have hch : M * M * M - M.trace • (M * M) + M.adjugate.trace • M - M.det • 1 = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.one_apply, Matrix.zero_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        ↓reduceIte, Fin.reduceEq]; ring)
  simpa [so3_adjugate_eq_transpose hO hD, hD] using hch

private theorem so3_eq_one_of_trace_eq_three {M : Mat3} (hO : Mᵀ * M = 1) (ht : M.trace = 3) :
    M = 1 := by
  have hf : frobNormSq (M - 1) = 0 := by
    rw [frobNormSq_eq_trace_transpose_mul]
    simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hO, trace_sub, trace_transpose, trace_one, Fintype.card_fin, ht]
    norm_num
  exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff (M - 1)).mp hf)

private theorem rep_inv_val {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) (g : A5) : (ρ g⁻¹).val = (ρ g).valᵀ := by
  rw [map_inv, ← Matrix.one_mul ((ρ g)⁻¹).val, ← hO g, Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.mul_one]

private theorem trace_rep_ne_three {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {g : A5} (hg : g ≠ 1) : (ρ g).val.trace ≠ 3 := fun ht =>
  hg (hinj (by rw [map_one]; exact Subtype.ext (so3_eq_one_of_trace_eq_three (hO g) ht)))

private theorem trace_rep_of_sq {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {g : A5} (hg : g ≠ 1) (h2 : g * g = 1) : (ρ g).val.trace = -1 := by
  have hsq : (ρ g).val * (ρ g).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, h2, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  have ht := so3_trace_sq (hO g) (ρ g).prop
  rw [hsq, Matrix.trace_one, Fintype.card_fin] at ht
  have hne3 := trace_rep_ne_three hinj hO hg
  have hfac : ((ρ g).val.trace - 3) * ((ρ g).val.trace + 1) = 0 := by norm_num at ht; linarith
  rcases mul_eq_zero.mp hfac with h3 | hm1
  · exact absurd (sub_eq_zero.mp h3) hne3
  · linarith

private theorem trace_rep_of_cube {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {g : A5} (hg : g ≠ 1) (h3 : g ^ 3 = 1) : (ρ g).val.trace = 0 := by
  have hinv : g * g = g⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ, pow_zero] using h3)
  have hsq : (ρ g).val * (ρ g).val = (ρ g).valᵀ := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, hinv, rep_inv_val hO]
  have ht := so3_trace_sq (hO g) (ρ g).prop
  rw [hsq, trace_transpose] at ht
  have hne3 := trace_rep_ne_three hinj hO hg
  have hfac : (ρ g).val.trace * ((ρ g).val.trace - 3) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h3'
  · exact h0
  · exact absurd (sub_eq_zero.mp h3') hne3

private theorem trace_rep_of_pow_five {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {g : A5} (hg : g ≠ 1) (h5 : g ^ 5 = 1) :
    (ρ g).val.trace ^ 2 - (ρ g).val.trace - 1 = 0 ∧
      (ρ g).val.trace + (ρ (g ^ 2)).val.trace = 1 := by
  set M := (ρ g).val
  have hOg : Mᵀ * M = 1 := hO g
  have hDg : M.det = 1 := (ρ g).prop
  have hM2 : (ρ (g ^ 2)).val = M * M := by rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, sq]
  have hM4 : (M * M) * (M * M) = Mᵀ := by
    have h4 : g ^ 4 = g⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ, pow_zero] using h5)
    have h1 : (M * M) * (M * M) = (ρ (g ^ 4)).val := by
      rw [map_pow, Matrix.SpecialLinearGroup.coe_pow]
      simp only [M, pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [h1, h4, rep_inv_val hO]
  have ht2 : (M * M).trace = M.trace ^ 2 - 2 * M.trace := so3_trace_sq hOg hDg
  have hO2 : (M * M)ᵀ * (M * M) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M M, hOg, Matrix.one_mul, hOg]
  have ht4 := so3_trace_sq hO2 (by rw [det_mul, hDg, mul_one])
  rw [hM4, trace_transpose, ht2] at ht4
  have hfac : M.trace * (M.trace - 3) * (M.trace ^ 2 - M.trace - 1) = 0 := by
    have hpoly : M.trace * (M.trace - 3) * (M.trace ^ 2 - M.trace - 1) =
        (M.trace ^ 2 - 2 * M.trace) ^ 2 - 2 * (M.trace ^ 2 - 2 * M.trace) - M.trace := by ring
    rw [hpoly, ← ht4, sub_self]
  have hne3 : M.trace ≠ 3 := trace_rep_ne_three hinj hO hg
  have hne0 : M.trace ≠ 0 := fun h0 => by
    have hch := so3_cayley_hamilton hOg hDg
    simp only [h0, zero_smul, sub_zero, add_zero, sub_eq_zero] at hch
    have hM5 : M * M * M * M * M = 1 := by
      have := congrArg Subtype.val (map_pow ρ g 5)
      rw [h5, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_pow] at this
      simpa [M, pow_succ, pow_zero, one_mul, Matrix.mul_assoc] using this.symm
    have hM1 : M = 1 := by
      calc M = (M * M * M * M * M) * M := by rw [hM5, Matrix.one_mul]
        _ = (M * M * M) * (M * M * M) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hch, Matrix.one_mul]
    exact hg (hinj (by rw [map_one]; exact Subtype.ext hM1))
  have hquad : M.trace ^ 2 - M.trace - 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h12 | hq
    · rcases mul_eq_zero.mp h12 with h0 | h3'
      · exact absurd h0 hne0
      · exact absurd (sub_eq_zero.mp h3') hne3
    · exact hq
  exact ⟨hquad, by rw [hM2, ht2]; linarith⟩

private theorem trace_rep_conj (ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ) (c g : A5) :
    (ρ (c * g * c⁻¹)).val.trace = (ρ g).val.trace := by
  simp only [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The Galois-conjugate 3D icosahedral representation `Cslib.icosahedralConjRep` is injective. -/
theorem icosahedralConjRep_injective : Function.Injective icosahedralConjRep := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have := icosahedralConjRep.normal_ker
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal icosahedralConjRep.ker with hbot | htop
  · exact hbot
  · exfalso
    set g : A5 := h3A₀ * h3A₁
    have hg_ker : icosahedralConjRep g = 1 :=
      MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g)
    have htr_conj : (icosahedralConjRep g).val.trace = 3 := by
      rw [hg_ker, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]; norm_num
    obtain ⟨hquad, hsum⟩ :=
      trace_rep_of_pow_five icosahedralRep_injective icosahedralRep_orthogonal
        h3A_prod_ne_one h3A_prod_pow_five
    have htr5 : (symTracelessRep5 g).val.trace = 0 := by
      rw [trace_symTracelessRep5]; linarith
    have htr4 : (stdPermRep4 g).val.trace = -1 := by
      rw [trace_stdPermRep4]
      have hfix : (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; fin_cases i <;> simp [g, h3A₀, h3A₁, mkAlt2, swap_apply_def]
      rw [hfix]; norm_num
    have hg_ne : g ≠ 1 := h3A_prod_ne_one
    have hreg := regularChar_a5 g
    simp only [hg_ne, ↓reduceIte, htr_conj, htr4, htr5] at hreg
    have htr3 : (icosahedralRep g).val.trace = -2 := by linarith
    rw [htr3] at hquad
    norm_num at hquad

private theorem v4_idempotent_eq_zero {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    (1 : Mat3) + (ρ (mkAlt2 0 1 2 3)).val + (ρ (mkAlt2 0 2 1 3)).val +
      (ρ (mkAlt2 0 1 2 3 * mkAlt2 0 2 1 3)).val = 0 := by
  let v₁ : A5 := mkAlt2 0 1 2 3; let v₂ : A5 := mkAlt2 0 2 1 3; let v₃ : A5 := v₁ * v₂
  have hv_ne : v₁ ≠ 1 ∧ v₂ ≠ 1 ∧ v₃ ≠ 1 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (have h0 := congrFun (congrArg (fun a : A5 => (a.val : Fin 5 → Fin 5)) h) 0
       simp [v₁, v₂, v₃, mkAlt2, swap_apply_def] at h0)
  have hv_rel : v₁ * v₁ = 1 ∧ v₂ * v₂ = 1 ∧ v₂ * v₁ = v₁ * v₂ := by
    refine ⟨Subtype.ext <| Perm.ext fun i => ?_, Subtype.ext <| Perm.ext fun i => ?_,
      Subtype.ext <| Perm.ext fun i => ?_⟩ <;>
      (simp only [Subgroup.coe_mul, Subgroup.coe_one, v₁, v₂, mkAlt2, Perm.mul_apply,
        Perm.one_apply]; fin_cases i <;> simp [swap_apply_def])
  have hv3_sq : v₃ * v₃ = 1 := by
    calc (v₁ * v₂) * (v₁ * v₂) = v₁ * (v₂ * v₁) * v₂ := by group
      _ = (v₁ * v₁) * (v₂ * v₂) := by rw [hv_rel.2.2]; group
      _ = 1 := by rw [hv_rel.1, hv_rel.2.1, mul_one]
  let A₁ := (ρ v₁).val; let A₂ := (ρ v₂).val; let A₃ := (ρ v₃).val
  have hsym (v : A5) (hsq : v * v = 1) : (ρ v).valᵀ = (ρ v).val := by
    rw [← rep_inv_val hO, inv_eq_of_mul_eq_one_left hsq]
  have hmul {a b c : A5} (h : a * b = c) : (ρ a).val * (ρ b).val = (ρ c).val := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, h]
  have hA1 : A₁ * A₁ = 1 := (hmul hv_rel.1).trans (by simp)
  have hA2 : A₂ * A₂ = 1 := (hmul hv_rel.2.1).trans (by simp)
  have hA3 : A₃ * A₃ = 1 := (hmul hv3_sq).trans (by simp)
  have h12 : A₁ * A₂ = A₃ := hmul rfl
  have h21 : A₂ * A₁ = A₃ := hmul hv_rel.2.2
  have h13 : A₁ * A₃ = A₂ := by rw [← h12, ← Matrix.mul_assoc, hA1, Matrix.one_mul]
  have h31 : A₃ * A₁ = A₂ := by rw [← h21, Matrix.mul_assoc, hA1, Matrix.mul_one]
  have h23 : A₂ * A₃ = A₁ := by rw [← h21, ← Matrix.mul_assoc, hA2, Matrix.one_mul]
  have h32 : A₃ * A₂ = A₁ := by rw [← h12, Matrix.mul_assoc, hA2, Matrix.mul_one]
  set M : Mat3 := 1 + A₁ + A₂ + A₃
  have hM_T : Mᵀ = M := by
    simp only [M, A₁, A₂, A₃, transpose_add, transpose_one, hsym v₁ hv_rel.1, hsym v₂ hv_rel.2.1,
      hsym v₃ hv3_sq]
  have hM_sq : M * M = (4 : ℝ) • M := by
    ext i j
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA1, hA2, hA3,
      h12, h21, h13, h31, h23, h32, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact (frobNormSq_eq_zero_iff M).mp <| by
    rw [frobNormSq_eq_trace_transpose_mul, hM_T, hM_sq, trace_smul]
    simp only [M, trace_add, trace_one, Fintype.card_fin, A₁, A₂, A₃,
      trace_rep_of_sq hinj hO hv_ne.1 hv_rel.1, trace_rep_of_sq hinj hO hv_ne.2.1 hv_rel.2.1,
      trace_rep_of_sq hinj hO hv_ne.2.2 hv3_sq]; norm_num

/-- **Exact Haar mean `0_{3×3}`:** every faithful orthogonal `3D` representation of `A₅` averages
to `0` (proved via Klein-4 `V₄ ≤ A₅` idempotent annihilation). -/
theorem sum_rep_eq_zero_of_orth_inj
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    ∑ g : alternatingGroup (Fin 5), (ρ g).val = 0 := by
  let v₁ : A5 := mkAlt2 0 1 2 3; let v₂ : A5 := mkAlt2 0 2 1 3; let v₃ : A5 := v₁ * v₂
  set S : Mat3 := ∑ g : A5, (ρ g).val
  have hshift (a : A5) : (ρ a).val * S = S := by
    simp only [S, Matrix.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => by
      simp only [Equiv.coe_mulLeft, map_mul, Matrix.SpecialLinearGroup.coe_mul]
  have h4S : (4 : ℝ) • S = 0 := by
    calc (4 : ℝ) • S
        = 1 * S + (ρ v₁).val * S + (ρ v₂).val * S + (ρ v₃).val * S := by
            rw [Matrix.one_mul, hshift v₁, hshift v₂, hshift v₃]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = (1 + (ρ v₁).val + (ρ v₂).val + (ρ v₃).val) * S := by simp only [Matrix.add_mul]
      _ = 0 := by rw [v4_idempotent_eq_zero hinj hO, Matrix.zero_mul]
  simpa [smul_smul] using congrArg ((4 : ℝ)⁻¹ • ·) h4S

private theorem sl2_order_partition :
    (∀ g : GF4.SL2, g = 1 ∨ (g ≠ 1 ∧ g * g = 1) ∨ (g ≠ 1 ∧ g ^ 3 = 1) ∨ (g ≠ 1 ∧ g ^ 5 = 1)) ∧
    ((Finset.univ.filter fun g : GF4.SL2 => g ≠ 1 ∧ g * g = 1).card = 15) ∧
    ((Finset.univ.filter fun g : GF4.SL2 => g ≠ 1 ∧ g ^ 3 = 1).card = 20) ∧
    ((Finset.univ.filter fun g : GF4.SL2 => g ≠ 1 ∧ g ^ 5 = 1).card = 24) := by
  decide

private theorem sum_sq_pow_two_sl2_ord5 (f : GF4.SL2 → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun g : GF4.SL2 => g ≠ 1 ∧ g ^ 5 = 1), f (x ^ 2) =
      ∑ x ∈ Finset.univ.filter (fun g : GF4.SL2 => g ≠ 1 ∧ g ^ 5 = 1), f x := by
  let S5 : Finset GF4.SL2 := Finset.univ.filter fun g => g ≠ 1 ∧ g ^ 5 = 1
  have hpow6 : ∀ y ∈ S5, y ^ 6 = y := fun y hy => by
    have h5 := (mem_filter.mp hy).2.2
    rw [pow_succ, h5, one_mul]
  have hsq_mem : ∀ y ∈ S5, y ^ 2 ∈ S5 := fun y hy => by
    obtain ⟨hne, h5⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, fun h2 => hne ?_, ?_⟩
    · have h4 : y ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, one_pow]
      have h1 : y ^ 4 * y = 1 := by simpa [pow_succ] using h5
      rwa [h4, one_mul] at h1
    · rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]
  refine Finset.sum_nbij (fun x => x ^ 2) hsq_mem ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    dsimp only at hab
    have ha6 := hpow6 a ha; have hb6 := hpow6 b hb
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul] at ha6 hb6
    rw [← ha6, hab, hb6]
  · intro y hy
    refine ⟨y ^ 3, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · obtain ⟨hne, h5⟩ := (mem_filter.mp hy).2
      intro h3
      have h1 : y ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3, one_pow]
      exact hne ((hpow6 y hy).symm.trans h1)
    · rw [← pow_mul, mul_comm, pow_mul, (mem_filter.mp hy).2.2, one_pow]
    · dsimp only; rw [← pow_mul]; exact hpow6 y hy

private theorem sum_trace_sq_rep_eq_60 {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    ∑ g : A5, (ρ g).val.trace * (ρ g⁻¹).val.trace = 60 := by
  let e := GF4.sl2GF4EquivAlternatingGroup
  let ρ' := ρ.comp e.toMonoidHom
  have hrew : ∑ g : A5, (ρ g).val.trace * (ρ g⁻¹).val.trace =
      ∑ x : GF4.SL2, ((ρ' x).val.trace) ^ 2 :=
    (Fintype.sum_equiv e _ _ fun x => by
      simp only [ρ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        rep_inv_val hO, trace_transpose, sq]; rfl).symm
  rw [hrew]
  let S1 : Finset GF4.SL2 := {1}
  let S2 : Finset GF4.SL2 := Finset.univ.filter fun g => g ≠ 1 ∧ g * g = 1
  let S3 : Finset GF4.SL2 := Finset.univ.filter fun g => g ≠ 1 ∧ g ^ 3 = 1
  let S5 : Finset GF4.SL2 := Finset.univ.filter fun g => g ≠ 1 ∧ g ^ 5 = 1
  have hdisj : Disjoint S1 S2 ∧ Disjoint (S1 ∪ S2) S3 ∧ Disjoint (S1 ∪ S2 ∪ S3) S5 := by decide
  have huniv : S1 ∪ S2 ∪ S3 ∪ S5 = Finset.univ := by
    ext g
    simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, iff_true, S1, S2, S3, S5]
    rcases sl2_order_partition.1 g with h | h | h | h <;> tauto
  rw [← huniv, sum_union hdisj.2.2, sum_union hdisj.2.1, sum_union hdisj.1]
  have hsum1 : ∑ x ∈ S1, ((ρ' x).val.trace) ^ 2 = 9 := by
    simp [S1, ρ', Matrix.trace_one, Fintype.card_fin]; norm_num
  have hsum2 : ∑ x ∈ S2, ((ρ' x).val.trace) ^ 2 = 15 := by
    rw [sum_congr rfl fun x hx => ?_, sum_const, nsmul_eq_mul, mul_one]
    · exact_mod_cast sl2_order_partition.2.1
    · obtain ⟨hne, hsq⟩ := (mem_filter.mp hx).2
      have ht := trace_rep_of_sq hinj hO (g := e x) (fun h => hne (e.injective (by simpa using h)))
        (by rw [← map_mul, hsq, map_one])
      change ((ρ (e x)).val.trace) ^ 2 = 1; rw [ht]; norm_num
  have hsum3 : ∑ x ∈ S3, ((ρ' x).val.trace) ^ 2 = 0 :=
    sum_eq_zero fun x hx => by
      obtain ⟨hne, hcube⟩ := (mem_filter.mp hx).2
      have ht := trace_rep_of_cube hinj hO (g := e x)
        (fun h => hne (e.injective (by simpa using h))) (by rw [← map_pow, hcube, map_one])
      change ((ρ (e x)).val.trace) ^ 2 = 0; rw [ht]; norm_num
  have hsum5 : ∑ x ∈ S5, ((ρ' x).val.trace) ^ 2 = 36 := by
    have h2 : 2 * ∑ x ∈ S5, ((ρ' x).val.trace) ^ 2 = ∑ x ∈ S5, (3 : ℝ) := by
      rw [two_mul]
      conv_lhs => rhs; rw [← sum_sq_pow_two_sl2_ord5 fun x => ((ρ' x).val.trace) ^ 2]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hne, h5⟩ := (mem_filter.mp hx).2
      obtain ⟨hq, hs⟩ := trace_rep_of_pow_five hinj hO (g := e x)
        (fun h => hne (e.injective (by simpa using h))) (by rw [← map_pow, h5, map_one])
      change ((ρ (e x)).val.trace) ^ 2 + ((ρ (e (x ^ 2))).val.trace) ^ 2 = 3
      rw [map_pow]; nlinarith
    rw [sum_const, nsmul_eq_mul] at h2
    have hc : (S5.card : ℝ) = 24 := by exact_mod_cast sl2_order_partition.2.2.2
    linarith
  linarith

/-- **Exact 81-entry Schur orthogonality:** for every faithful orthogonal `3D` representation `ρ`
of `A₅`, `∑ g, (ρ g) i j * (ρ g) k l = 20 * δ_{ik} * δ_{jl}`. -/
theorem schur_orthogonality_of_orth_inj
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    (i j k l : Fin 3) :
    ∑ g : alternatingGroup (Fin 5), (ρ g).val i j * (ρ g).val k l =
      20 * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  let ρGL := Matrix.SpecialLinearGroup.toGL.comp ρ
  have hcard : (Fintype.card A5 : ℝ) = 60 := by
    have h60 : Fintype.card A5 = 60 := by rw [card_alternatingGroup, Fintype.card_fin]; rfl
    exact_mod_cast h60
  have hschur := schur_matrixCoeff_self ρGL (by
    rw [hcard]; exact sum_trace_sq_rep_eq_60 hinj hO) i j k l
  rw [hcard] at hschur
  have hlhs : ∑ g : A5, (ρ g).val i j * (ρ g).val k l =
      ∑ g : A5, (ρGL g).val i j * (ρGL g⁻¹).val l k :=
    Finset.sum_congr rfl fun g _ => by
      change (ρ g).val i j * (ρ g).val k l = (ρ g).val i j * (ρ g⁻¹).val l k
      rw [rep_inv_val hO, Matrix.transpose_apply]
  rw [hlhs, hschur]
  norm_num

/-! ### 3. Read-once Walsh–Hadamard factorization and uniform `(7/8)^m` flattening -/

/-- **Read-once matrix Walsh–Hadamard factorization:** every Boolean Fourier coefficient of
`x ↦ ρ ((readOnceProg hs).eval x)` factors as an ordered product of `stepMat` transfer matrices. -/
theorem matrixFourierCoeff_readOnceProg {n : ℕ}
    (ρ : alternatingGroup (Fin 5) →* Matrix (Fin 3) (Fin 3) ℝ)
    (hs : Fin n → alternatingGroup (Fin 5)) (S : Finset (Fin n)) :
    matrixFourierCoeff (fun x => ρ ((readOnceProg hs).eval x)) S =
      ((List.finRange n).map fun k => stepMat (decide (k ∈ S)) (ρ (hs k))).prod := by
  rw [matrixFourierCoeff_eq_sum]
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hS, readOnceProg, MonoidProgram.eval_eq_prod]
  | succ n ih =>
    let S' : Finset (Fin n) := univ.filter (·.succ ∈ S)
    have hchi (b : Bool) (y : Fin n → Bool) :
        BitString.chi ℝ S (Fin.cons b y) =
          (if 0 ∈ S ∧ b then (-1 : ℝ) else 1) * BitString.chi ℝ S' y := by
      rw [BitString.chi_eq_prod_univ, Fin.prod_univ_succ, BitString.chi_eq_prod_univ]
      congr 1
      · cases b <;> by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp only [S', mem_filter, mem_univ, true_and, Fin.cons_succ]
    have hsp : ∑ x : Fin (n + 1) → Bool, BitString.chi ℝ S x • ρ ((readOnceProg hs).eval x) =
        (1 + (if decide (0 ∈ S) then (-1 : ℝ) else 1) • ρ (hs 0)) *
          ∑ y : Fin n → Bool, BitString.chi ℝ S' y •
            ρ ((readOnceProg (hs ∘ Fin.succ)).eval y) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm, add_mul, one_mul, smul_mul_assoc, Finset.mul_sum, smul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;> exact sum_congr rfl fun y _ => by
        simp [hchi, readOnceProg, MonoidProgram.eval_eq_prod, List.finRange_succ,
          Function.comp_def, smul_smul]
    calc ((2 : ℝ) ^ (n + 1))⁻¹ •
            ∑ x : Fin (n + 1) → Bool, BitString.chi ℝ S x • ρ ((readOnceProg hs).eval x)
        = (2 : ℝ)⁻¹ • ((1 + (if decide (0 ∈ S) then (-1 : ℝ) else 1) • ρ (hs 0)) *
            (((2 : ℝ) ^ n)⁻¹ • ∑ y : Fin n → Bool, BitString.chi ℝ S' y •
              ρ ((readOnceProg (hs ∘ Fin.succ)).eval y))) := by
            rw [hsp, pow_succ', mul_inv, mul_smul, ← mul_smul_comm]
      _ = stepMat (decide (0 ∈ S)) (ρ (hs 0)) *
            (((List.finRange n).map fun k =>
              stepMat (decide (k ∈ S')) (ρ ((hs ∘ Fin.succ) k))).prod) := by
            rw [ih (hs ∘ Fin.succ) S', ← smul_mul_assoc]; rfl
      _ = ((List.finRange (n + 1)).map fun k => stepMat (decide (k ∈ S)) (ρ (hs k))).prod := by
            simp [S', List.finRange_succ, Function.comp_def]

/-- **Exact `2`-bit `3A` block contraction:** for orthogonal `H₀, H₁` with `tr(H₀) = tr(H₁) = 0`
and Galois-invariant `5`-cycle trace sum `tr(H₀ H₁) + tr(H₀ H₁ᵀ) = 1`, every `2`-bit block has
exact squared Frobenius norm `7/8` (if `a = b`) or `5/8` (if `a ≠ b`). -/
theorem frobNormSq_stepPair_eq {H₀ H₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (hO₀ : H₀ᵀ * H₀ = 1) (hO₁ : H₁ * H₁ᵀ = 1)
    (ht₀ : H₀.trace = 0) (ht₁ : H₁.trace = 0)
    (ht5 : (H₀ * H₁).trace + (H₀ * H₁ᵀ).trace = 1) (a b : Bool) :
    frobNormSq (stepMat a H₀ * stepMat b H₁) = if a = b then 7 / 8 else 5 / 8 := by
  have hsq (M : Mat3) (s : Bool) (hM : Mᵀ * M = 1) : (stepMat s M)ᵀ * stepMat s M =
      (1 / 4 : ℝ) • ((2 : ℝ) • 1 + (if s then (-1 : ℝ) else 1) • (M + Mᵀ)) := by
    cases s <;> (ext i j; simp only [stepMat, ↓reduceIte, Bool.false_eq_true, transpose_smul,
      transpose_add, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hM, smul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  have hT : (stepMat b H₁ᵀ)ᵀ = stepMat b H₁ ∧ (stepMat b H₁)ᵀ = stepMat b H₁ᵀ := by
    cases b <;> simp [stepMat]
  have h12 : (H₀ᵀ * H₁ᵀ).trace = (H₀ * H₁).trace ∧ (H₀ᵀ * H₁).trace = (H₀ * H₁ᵀ).trace :=
    ⟨by rw [← transpose_mul, trace_transpose, trace_mul_comm],
     by rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]⟩
  rw [frobNormSq_eq_trace_transpose_mul, transpose_mul, Matrix.mul_assoc, trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (stepMat b H₁), hT.2, ← hT.1, hsq H₀ a hO₀,
    hsq H₁ᵀ b (by simpa using hO₁), transpose_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, trace_smul, trace_add, trace_one, Fintype.card_fin, trace_transpose, ht₀, ht₁,
    h12.1, h12.2, smul_eq_mul]
  cases a <;> cases b <;> simp <;> linarith

private theorem frobNormSq_pairProd_le :
    ∀ m ≥ 1, ∀ f : Fin (2 * m) → Mat3,
      (∀ j : Fin m, frobNormSq (f ⟨2 * j, by omega⟩ * f ⟨2 * j + 1, by omega⟩) ≤ 7 / 8) →
      frobNormSq ((List.finRange (2 * m)).map f).prod ≤ (7 / 8 : ℝ) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro f hf
    by_cases hm0 : m = 0
    · subst hm0
      simpa [List.finRange_succ] using hf ⟨0, by omega⟩
    · have hm1 : m ≥ 1 := by omega
      have hfin : (List.finRange (2 * (m + 1))).map f =
          f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
            (List.finRange (2 * m)).map (fun k => f ⟨k.val + 2, by omega⟩) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        match i with
        | 0 => simp
        | 1 => simp
        | j + 2 => simp
      rw [hfin, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc]
      have hhead : frobNormSq (f ⟨0, by omega⟩ * f ⟨1, by omega⟩) ≤ 7 / 8 := hf ⟨0, by omega⟩
      have htail :
          frobNormSq ((List.finRange (2 * m)).map fun k => f ⟨k.val + 2, by omega⟩).prod ≤
          (7 / 8 : ℝ) ^ m := ih hm1 (fun k => f ⟨k.val + 2, by omega⟩) fun j => by
        simpa [Nat.mul_add, Nat.add_assoc] using hf ⟨j.val + 1, by omega⟩
      calc frobNormSq ((f ⟨0, by omega⟩ * f ⟨1, by omega⟩) *
              ((List.finRange (2 * m)).map fun k => f ⟨k.val + 2, by omega⟩).prod)
          ≤ frobNormSq (f ⟨0, by omega⟩ * f ⟨1, by omega⟩) *
              frobNormSq ((List.finRange (2 * m)).map fun k => f ⟨k.val + 2, by omega⟩).prod :=
            frobNormSq_mul_le _ _
        _ ≤ (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ m :=
            mul_le_mul hhead htail (frobNormSq_nonneg _) (by norm_num)
        _ = (7 / 8 : ℝ) ^ (m + 1) := by rw [pow_succ']

private theorem h3A_trace_triples {ρ : A5 →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    (ρ h3A₀).val.trace = 0 ∧ (ρ h3A₁).val.trace = 0 ∧
      (ρ (h3A₀ * h3A₁)).val.trace + (ρ (h3A₀ * h3A₁⁻¹)).val.trace = 1 := by
  have hconj : mkAlt2 1 4 4 2 * (h3A₀ * h3A₁) ^ 2 * (mkAlt2 1 4 4 2)⁻¹ = h3A₀ * h3A₁⁻¹ :=
    Subtype.ext <| Perm.ext fun i => by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, h3A₀, h3A₁, mkAlt2, pow_succ, pow_zero,
        one_mul, _root_.mul_inv_rev, swap_inv, Perm.mul_apply]
      fin_cases i <;> simp [swap_apply_def]
  refine ⟨trace_rep_of_cube hinj hO h3A₀_ne_one h3A₀_cube,
    trace_rep_of_cube hinj hO h3A₁_ne_one h3A₁_cube, ?_⟩
  rw [← hconj, trace_rep_conj]
  exact (trace_rep_of_pow_five hinj hO h3A_prod_ne_one h3A_prod_pow_five).2

/-- **Uniform exponential spectral flattening:** for every faithful orthogonal `3D` representation
`ρ` of `A₅`, every `m ≥ 1`, and every Walsh–Hadamard mode `S ⊆ Fin (2 * m)`, the squared Frobenius
Fourier coefficient of `qWitness m` is at most `(7 / 8) ^ m`. -/
theorem frobNormSq_matrixFourierCoeff_qWitness_le
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin (2 * m))) :
    frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S) ≤
      (7 / 8 : ℝ) ^ m := by
  obtain ⟨ht0, ht1, ht5⟩ := h3A_trace_triples hinj hO
  rw [show (fun x => (ρ ((qWitness m).eval x)).val) =
      fun x => (Matrix.SpecialLinearGroup.coeMonoidHom.comp ρ) ((qWitness m).eval x) from rfl,
    qWitness, matrixFourierCoeff_readOnceProg]
  refine frobNormSq_pairProd_le m hm _ fun j => ?_
  have hblk := frobNormSq_stepPair_eq (hO h3A₀)
    (by rw [← rep_inv_val hO, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel,
      map_one]; rfl)
    ht0 ht1
    (by rw [← rep_inv_val hO]; simpa [map_mul] using ht5)
    (decide (⟨2 * j.val, by omega⟩ ∈ S)) (decide (⟨2 * j.val + 1, by omega⟩ ∈ S))
  have hle : frobNormSq (stepMat (decide (⟨2 * j.val, by omega⟩ ∈ S)) (ρ h3A₀).val *
      stepMat (decide (⟨2 * j.val + 1, by omega⟩ ∈ S)) (ρ h3A₁).val) ≤ 7 / 8 := by
    rw [hblk]; split_ifs <;> norm_num
  simpa [Nat.mul_mod_right, Nat.add_mod] using hle

/-! ### 4. Planted inverse-pair, uncoupled control, degree-`d` collapse, & Frobenius regression -/

/-- **Planted inverse-pair coherence:** `qWitness m * (qWitness m).inv` evaluates to `1`, hence has
trace identically equal to `3` on every input. -/
theorem trace_qWitness_mul_inv (ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (m : ℕ) (x : Fin (2 * m) → Bool) :
    (ρ ((qWitness m * (qWitness m).inv).eval x)).val.trace = 3 := by
  simp only [MonoidProgram.eval_mul, MonoidProgram.eval_inv, mul_inv_cancel, map_one,
    Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- **Matched negative control (uncoupled inputs):** averaging `tr(ρ(Q_m(x) Q_m(y)⁻¹))` over
independent uniform inputs `x, y` equals `frobNormSq (matrixFourierCoeff (evalQ m) ∅) ≤ (7/8)^m`. -/
theorem expect_trace_qWitness_uncoupled_le
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    𝔼 x : Fin (2 * m) → Bool, 𝔼 y : Fin (2 * m) → Bool,
      (ρ ((qWitness m).eval x * ((qWitness m).eval y)⁻¹)).val.trace ≤ (7 / 8 : ℝ) ^ m := by
  refine le_trans (le_of_eq ?_) (frobNormSq_matrixFourierCoeff_qWitness_le hinj hO hm ∅)
  have hcard : (Fintype.card (Fin (2 * m) → Bool) : ℝ) = (2 : ℝ) ^ (2 * m) := by simp
  have hrhs : frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) ∅) =
      (((2 : ℝ) ^ (2 * m))⁻¹ * ((2 : ℝ) ^ (2 * m))⁻¹) *
        ∑ x : Fin (2 * m) → Bool, ∑ y : Fin (2 * m) → Bool,
          (ρ ((qWitness m).eval x * ((qWitness m).eval y)⁻¹)).val.trace := by
    rw [frobNormSq_eq_trace_mul_transpose, matrixFourierCoeff_eq_sum]
    simp only [BitString.chi_empty, one_smul, transpose_smul, transpose_sum, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, trace_sum,
      map_mul, Matrix.SpecialLinearGroup.coe_mul, rep_inv_val hO, mul_assoc]
    exact Finset.sum_comm
  rw [hrhs]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, hcard, div_eq_inv_mul,
    ← Finset.mul_sum, mul_assoc]

private theorem card_degLe_eq (n d : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ d).card =
      ∑ k ∈ Finset.range (d + 1), n.choose k := by
  have heq : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ d) =
      (Finset.range (d + 1)).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ]
    exact ⟨fun h => ⟨S.card, by omega, rfl⟩, fun ⟨k, hk, hcard⟩ => by omega⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint ((Finset.univ : Finset (Fin n)).powersetCard i)
      ((Finset.univ : Finset (Fin n)).powersetCard j)
    rw [Finset.disjoint_left]
    intro S hSi hSj
    exact hij ((mem_powersetCard.mp hSi).2.symm.trans (mem_powersetCard.mp hSj).2)

/-- **Exact degree-`d` truncation bound:** for every `d` and `m ≥ 1`, the total degree-`≤ d`
Frobenius Fourier energy of `qWitness m` is at most `(∑_{k ≤ d} C(2m, k)) * (7/8)^m`. -/
theorem sum_degLe_frobNormSq_qWitness_le
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card ≤ d),
        frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S) ≤
      ((∑ k ∈ Finset.range (d + 1), (2 * m).choose k : ℕ) : ℝ) * (7 / 8 : ℝ) ^ m := by
  have h1 := Finset.sum_le_card_nsmul
    ((Finset.univ : Finset (Finset (Fin (2 * m)))).filter fun S => S.card ≤ d)
    (fun S => frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S))
    ((7 / 8 : ℝ) ^ m)
    (fun S _ => frobNormSq_matrixFourierCoeff_qWitness_le hinj hO hm S)
  rw [nsmul_eq_mul, card_degLe_eq] at h1
  exact h1

/-- **Asymptotic all-degree truncation collapse:** for every fixed degree `d : ℕ`, the degree-`≤ d`
squared Frobenius Fourier weight of `qWitness m` converges to `0` as `m → ∞` (while total Parseval
weight and the planted inverse-pair trace remain identically `3`). -/
theorem tendsto_sum_degLe_frobNormSq_qWitness_zero
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) (d : ℕ) :
    Filter.Tendsto
      (fun m : ℕ =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card ≤ d),
          frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S))
      Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto
      (fun m : ℕ => ((d + 1 : ℝ) * (2 : ℝ) ^ d) * ((m : ℝ) ^ d * (7 / 8 : ℝ) ^ m))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d (r := (7 / 8 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ((d + 1 : ℝ) * (2 : ℝ) ^ d)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
      Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) ?_ htop
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
  refine (sum_degLe_frobNormSq_qWitness_le hinj hO hm d).trans ?_
  have hcomb : ∑ k ∈ Finset.range (d + 1), (2 * m).choose k ≤ (d + 1) * (2 * m) ^ d := by
    calc ∑ k ∈ Finset.range (d + 1), (2 * m).choose k
        ≤ ∑ _k ∈ Finset.range (d + 1), (2 * m) ^ d :=
          Finset.sum_le_sum fun k hk =>
            (Nat.choose_le_pow (2 * m) k).trans
              (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      _ = (d + 1) * (2 * m) ^ d := by rw [sum_const, card_range, smul_eq_mul]
  have hcombR : ((∑ k ∈ Finset.range (d + 1), (2 * m).choose k : ℕ) : ℝ) ≤
      ((d + 1 : ℝ) * (2 : ℝ) ^ d) * (m : ℝ) ^ d := by
    calc ((∑ k ∈ Finset.range (d + 1), (2 * m).choose k : ℕ) : ℝ)
        ≤ (((d + 1) * (2 * m) ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hcomb
      _ = ((d + 1 : ℝ) * (2 : ℝ) ^ d) * (m : ℝ) ^ d := by push_cast; ring
  calc ((∑ k ∈ Finset.range (d + 1), (2 * m).choose k : ℕ) : ℝ) * (7 / 8 : ℝ) ^ m
      ≤ (((d + 1 : ℝ) * (2 : ℝ) ^ d) * (m : ℝ) ^ d) * (7 / 8 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcombR (by positivity)
    _ = ((d + 1 : ℝ) * (2 : ℝ) ^ d) * ((m : ℝ) ^ d * (7 / 8 : ℝ) ^ m) := by ring

/-- **Explicit `deg ≤ 3` truncation collapse witness (`n = 216`, `m = 108`):** strictly less than
`1` out of total Parseval Frobenius energy `3` (`> 2/3` loss) lies on modes of degree `≤ 3`. -/
theorem sum_degLe3_frobNormSq_qWitness_lt_one
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * 108)))).filter (fun S => S.card ≤ 3),
        frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness 108).eval x)).val) S) < 1 := by
  refine (sum_degLe_frobNormSq_qWitness_le hinj hO (by omega) 3).trans_lt ?_
  have hc2 : (216 : ℕ).choose 2 = 23220 := by rw [Nat.choose_two_right]
  have hc3 : (216 : ℕ).choose 3 = 1656360 := by
    have h := Nat.choose_succ_right_eq 216 2
    rw [hc2] at h
    norm_num at h
    omega
  have hval : ∑ k ∈ Finset.range 4, (2 * 108).choose k = 1679797 := by
    rw [show (2 * 108 : ℕ) = 216 by norm_num]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, hc2, hc3]
  rw [hval]
  have h18 : (7 / 8 : ℝ) ^ 18 ≤ 1 / 11 := by norm_num
  have h108 : (7 / 8 : ℝ) ^ 108 ≤ (1 / 11 : ℝ) ^ 6 := by
    rw [show (108 : ℕ) = 18 * 6 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h18 6
  calc ((1679797 : ℕ) : ℝ) * (7 / 8 : ℝ) ^ 108
      ≤ 1679797 * (1 / 11 : ℝ) ^ 6 := by push_cast; gcongr
    _ < 1 := by norm_num

/-- **Exact Frobenius-vs-operator-norm identity:** for any orthogonal `R` and orthogonal involution
`A` (`Aᵀ = A`, `A * A = 1`), `frobNormSq ((1/4) • (R - A)) = (3 - (A * R).trace) / 8`. -/
theorem frobNormSq_quarter_sub_involution_eq {R A : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : Rᵀ * R = 1) (hAT : Aᵀ = A) (hA2 : A * A = 1) :
    frobNormSq ((4 : ℝ)⁻¹ • (R - A)) = (3 - (A * R).trace) / 8 := by
  rw [frobNormSq_eq_trace_transpose_mul, transpose_smul, transpose_sub, hAT, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hR, hA2, smul_smul,
    trace_smul, trace_sub, trace_sub, trace_sub, trace_one, Fintype.card_fin]
  have htr : (Rᵀ * A).trace = (A * R).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hAT]
  rw [htr, smul_eq_mul]
  norm_num
  ring

/-- **Frobenius-vs-operator-norm regression witness:** on the involution `a3 = (0 1)(2 4)` and the
`5`-cycle `h3A₀ * h3A₁`, `frobNormSq ((1/4) • (ρ(R) - ρ(a3))) = 1/2 > 1/4` in every faithful
orthogonal `3D` representation of `A₅` (refuting the false `≤ 1/4` per-block Frobenius bound). -/
theorem frobNormSq_quarter_sub_involution_witness
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    frobNormSq ((4 : ℝ)⁻¹ • ((ρ (h3A₀ * h3A₁)).val - (ρ (mkAlt2 0 1 2 4)).val)) = 1 / 2 := by
  let a3 : A5 := mkAlt2 0 1 2 4
  have ha3_sq : a3 * a3 = 1 := Subtype.ext <| Perm.ext fun i => by
    simp only [Subgroup.coe_mul, Subgroup.coe_one, a3, mkAlt2, Perm.mul_apply, Perm.one_apply]
    fin_cases i <;> simp [swap_apply_def]
  have hprod_ne : a3 * (h3A₀ * h3A₁) ≠ 1 := fun h => by
    have h1 := congrFun (congrArg (fun a : A5 => (a.val : Fin 5 → Fin 5)) h) 1
    simp [a3, h3A₀, h3A₁, mkAlt2, swap_apply_def] at h1
  have hprod_sq : (a3 * (h3A₀ * h3A₁)) * (a3 * (h3A₀ * h3A₁)) = 1 :=
    Subtype.ext <| Perm.ext fun i => by
      simp only [Subgroup.coe_mul, Subgroup.coe_one, a3, h3A₀, h3A₁, mkAlt2, Perm.mul_apply,
        Perm.one_apply]
      fin_cases i <;> simp [swap_apply_def]
  have hAT : (ρ a3).valᵀ = (ρ a3).val := by
    rw [← rep_inv_val hO, inv_eq_of_mul_eq_one_left ha3_sq]
  have hA2 : (ρ a3).val * (ρ a3).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ha3_sq, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  rw [frobNormSq_quarter_sub_involution_eq (hO (h3A₀ * h3A₁)) hAT hA2,
    ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul,
    trace_rep_of_sq hinj hO hprod_ne hprod_sq]
  norm_num

/-! ### 5. Cyclically locally reduced `16`-instruction `AND₄` and Kilian randomization -/

/-- Cyclically locally reduced Boolean monoid program: every instruction is genuinely
variable-dependent (`select true ≠ select false`) and no two cyclically adjacent instructions read
the same input variable. -/
@[expose] def IsLocallyReduced {ι G : Type*} (P : MonoidProgram ι Bool G) : Prop :=
  (∀ I ∈ P.toList, I.select true ≠ I.select false) ∧
    ∀ p ∈ P.toList.zip (P.toList.rotate 1), p.1.var ≠ p.2.var

/-- Canonical `16`-instruction depth-`2` Barrington `AND₄` program over `A₅`. -/
@[expose] def and4Prog : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
  let c i g : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) := .of (.cond i g 1)
  let cm (p q : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5))) := p * q * p.inv * q.inv
  cm (cm (c 0 (mkAlt2 0 1 0 2)) (c 1 (mkAlt2 0 1 0 4)))
     (cm (c 2 (mkAlt2 0 1 0 2)) (c 3 (mkAlt2 0 1 2 3)))

/-- `and4Prog` has exact length `16`. -/
theorem length_and4Prog : and4Prog.toList.length = 16 := rfl

/-- `and4Prog` `(h3A₀ * h3A₁)`-computes `AND₄` on `Fin 4 → Bool`. -/
theorem and4Prog_computes :
    and4Prog.Computes (h3A₀ * h3A₁) (fun x => (x 0 && x 1) && (x 2 && x 3)) := by
  have hc (i : Fin 4) (g : A5) : MonoidProgram.Computes (.of (.cond i g 1)) g (· i) :=
    fun x => by cases h : x i <;> simp [h]
  unfold and4Prog
  convert ((hc 0 _).and (hc 1 _)).and ((hc 2 _).and (hc 3 _)) using 1
  exact Subtype.ext <| Perm.ext fun i => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, h3A₀, h3A₁, mkAlt2, _root_.mul_inv_rev,
      swap_inv, Perm.mul_apply]
    fin_cases i <;> simp [swap_apply_def]

private theorem map_zip_eq {α β : Type*} (f : α → β) :
    ∀ (l₁ l₂ : List α), (l₁.zip l₂).map (fun q => (f q.1, f q.2)) = (l₁.map f).zip (l₂.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: t₁, _ :: t₂ => by simp only [List.zip_cons_cons, List.map_cons, map_zip_eq f t₁ t₂]

private theorem map_zip_rotate {α β : Type*} (f : α → β) (l : List α) :
    (l.zip (l.rotate 1)).map (fun q => (f q.1, f q.2)) = (l.map f).zip ((l.map f).rotate 1) := by
  rw [map_zip_eq, List.map_rotate]

private theorem map_fst_zipIdx_eq {α : Type*} :
    ∀ (l : List α) (k : ℕ), (l.zipIdx k).map Prod.fst = l
  | [], _ => rfl
  | _ :: t, k => by simp only [List.zipIdx_cons, List.map_cons, map_fst_zipIdx_eq t (k + 1)]

/-- `and4Prog` is cyclically locally reduced (all `16` instructions are non-constant and `0/16`
cyclically adjacent pairs share a variable). -/
theorem isLocallyReduced_and4Prog : IsLocallyReduced and4Prog := by
  have hne : ∀ {a b c d : Fin 5} {hab : a ≠ b} {hcd : c ≠ d},
      (swap a b * swap c d) 0 ≠ 0 ∨ (swap a b * swap c d) 1 ≠ 1 →
      mkAlt2 a b c d hab hcd ≠ 1 := fun h h1 => by
    have hval := congrArg (fun g : A5 => (g.val : Fin 5 → Fin 5)) h1
    rcases h with h0 | h1'
    · exact h0 (congrFun hval 0)
    · exact h1' (congrFun hval 1)
  have hne_inv : ∀ g : A5, g ≠ 1 → g⁻¹ ≠ 1 := fun g hg h => hg (inv_eq_one.mp h)
  constructor
  · intro I hI
    change I ∈ and4Prog.toList at hI
    simp only [and4Prog, FreeMonoid.toList_mul, FreeMonoid.toList_of, MonoidProgram.toList_inv,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Instruction.cond_select, Instruction.map_select, Function.comp_apply,
        Bool.cond_true, Bool.cond_false, inv_one, inv_inv] <;>
      first
      | exact hne (by decide)
      | exact hne_inv _ (hne (by decide))
  · have hvars : and4Prog.toList.map (·.var) =
        [0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 3, 2, 3, 2] := rfl
    intro p hp
    have hmem : (p.1.var, p.2.var) ∈
        (and4Prog.toList.map (·.var)).zip ((and4Prog.toList.map (·.var)).rotate 1) := by
      rw [← map_zip_rotate (·.var) and4Prog.toList]
      exact List.mem_map_of_mem hp
    rw [hvars] at hmem
    have hall : ∀ q ∈ ([0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 3, 2, 3, 2] : List (Fin 4)).zip
        (([0, 1, 0, 1, 2, 3, 2, 3, 1, 0, 1, 0, 3, 2, 3, 2] : List (Fin 4)).rotate 1),
        q.1 ≠ q.2 := by decide
    exact hall (p.1.var, p.2.var) hmem

/-- Concrete premultiplied Kilian (1988) randomization of a group monoid program:
instruction `r` maps bit `b` to `s r * select b * (s (r + 1))⁻¹`. -/
@[expose] def kilianProg {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) (s : ℕ → G) :
    MonoidProgram ι Bool G :=
  FreeMonoid.ofList <| (P.toList.zipIdx 0).map fun p =>
    ⟨p.1.var, fun b => s p.2 * p.1.select b * (s (p.2 + 1))⁻¹⟩

/-- Kilian randomization preserves program length. -/
@[simp] theorem length_kilianProg {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G)
    (s : ℕ → G) : (kilianProg P s).toList.length = P.toList.length := by
  simp [kilianProg]

private theorem eval_kilianProg_aux {ι G : Type*} [Group G] (s : ℕ → G) (x : ι → Bool) :
    ∀ k (l : List (Instruction ι Bool G)),
      ((l.zipIdx k).map fun p => s p.2 * p.1.eval x * (s (p.2 + 1))⁻¹).prod =
        s k * (l.map (·.eval x)).prod * (s (k + l.length))⁻¹
  | _, [] => by simp
  | k, _ :: r => by
    simp only [List.zipIdx_cons, List.map_cons, List.prod_cons, List.length_cons,
      eval_kilianProg_aux s x (k + 1) r, Nat.add_assoc]
    group

/-- **General Kilian telescoping identity:** `(kilianProg P s).eval x = s 0 * P.eval x * (s L)⁻¹`.
-/
theorem eval_kilianProg {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) (s : ℕ → G)
    (x : ι → Bool) : (kilianProg P s).eval x = s 0 * P.eval x * (s P.toList.length)⁻¹ := by
  simp only [kilianProg, MonoidProgram.eval_eq_prod, List.map_map]
  simpa only [Function.comp_def, Instruction.eval, Nat.zero_add] using
    eval_kilianProg_aux s x 0 P.toList

/-- **Pinned-endpoint Kilian exactness:** when `s 0 = 1` and `s P.toList.length = 1`,
`kilianProg P s` computes the exact same group element as `P` on every input. -/
theorem eval_kilianProg_pinned {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) (s : ℕ → G)
    (hs0 : s 0 = 1) (hsL : s P.toList.length = 1) (x : ι → Bool) :
    (kilianProg P s).eval x = P.eval x := by
  rw [eval_kilianProg, hs0, hsL, one_mul, inv_one, mul_one]

/-- Kilian randomization preserves cyclic local reducedness for every gauge sequence `s`. -/
theorem isLocallyReduced_kilianProg {ι G : Type*} [Group G] {P : MonoidProgram ι Bool G}
    (hP : IsLocallyReduced P) (s : ℕ → G) : IsLocallyReduced (kilianProg P s) := by
  constructor
  · intro I hI
    change I ∈ ((P.toList.zipIdx 0).map fun p =>
      (⟨p.1.var, fun b => s p.2 * p.1.select b * (s (p.2 + 1))⁻¹⟩ : Instruction ι Bool G)) at hI
    rw [List.mem_map] at hI
    obtain ⟨⟨J, r⟩, hJr, rfl⟩ := hI
    have hJ : J ∈ P.toList := by
      have hm := List.mem_map_of_mem (f := Prod.fst) hJr
      rwa [map_fst_zipIdx_eq] at hm
    intro heq
    exact hP.1 J hJ (mul_left_cancel (mul_right_cancel heq))
  · have hvars : (kilianProg P s).toList.map (·.var) = P.toList.map (·.var) := by
      simp only [kilianProg, FreeMonoid.toList_ofList, List.map_map, Function.comp_def]
      calc (P.toList.zipIdx 0).map (fun p => p.1.var)
          = ((P.toList.zipIdx 0).map Prod.fst).map (·.var) := by
              rw [List.map_map]; rfl
        _ = P.toList.map (·.var) := by rw [map_fst_zipIdx_eq]
    intro p hp
    have hmem : (p.1.var, p.2.var) ∈
        (P.toList.zip (P.toList.rotate 1)).map fun q => (q.1.var, q.2.var) := by
      rw [map_zip_rotate (·.var) P.toList, ← hvars,
        ← map_zip_rotate (·.var) (kilianProg P s).toList]
      exact List.mem_map_of_mem hp
    rw [List.mem_map] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    have hv1 : q.1.var = p.1.var := congrArg Prod.fst hqe
    have hv2 : q.2.var = p.2.var := congrArg Prod.snd hqe
    rw [← hv1, ← hv2]
    exact hP.2 q hq

/-- **Exact `3600`-pair Kilian Haar marginal privacy:** for every faithful orthogonal `3D`
representation `ρ` of `A₅` and every `g ∈ A₅`, averaging `ρ(sr * g * sr1⁻¹)` over all independent
gauge pairs `(sr, sr1) ∈ A₅ × A₅` equals `0_{3×3}`. -/
theorem sum_kilian_marginal_eq_zero
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1)
    (g : alternatingGroup (Fin 5)) :
    ∑ sr : alternatingGroup (Fin 5), ∑ sr1 : alternatingGroup (Fin 5),
      (ρ (sr * g * sr1⁻¹)).val = 0 := by
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_rep_eq_zero_of_orth_inj hinj hO, Matrix.zero_mul]

/-! ### 6. Unified unconditional frontier obstruction theorem -/

/-- **Unconditional `A₅ ↪ SO(3, ℝ)` Spectral & Kilian Obstruction Theorem:** holds for every
faithful orthogonal `3D` representation `ρ : alternatingGroup (Fin 5) →* SL(3, ℝ)`, in particular
both `Cslib.icosahedralRep` (`ρ₃`) and `Cslib.icosahedralConjRep` (`ρ₃'`). -/
theorem a5_so3_spectral_kilian_obstruction
    {ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ}
    (hinj : Function.Injective ρ) (hO : ∀ g, (ρ g).valᵀ * (ρ g).val = 1) :
    (Subgroup.closure ({h3A₀, h3A₁} : Set (alternatingGroup (Fin 5))) = ⊤) ∧
    (∀ i j k l : Fin 3, ∑ g : alternatingGroup (Fin 5), (ρ g).val i j * (ρ g).val k l =
      20 * (if i = k then 1 else 0) * (if j = l then 1 else 0)) ∧
    (∀ m ≥ 1,
      (∀ x, (ρ ((qWitness m * (qWitness m).inv).eval x)).val.trace = 3) ∧
      (∑ S : Finset (Fin (2 * m)),
        frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S) = 3) ∧
      (∀ S : Finset (Fin (2 * m)),
        frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S) ≤
          (7 / 8 : ℝ) ^ m) ∧
      (𝔼 x : Fin (2 * m) → Bool, 𝔼 y : Fin (2 * m) → Bool,
        (ρ ((qWitness m).eval x * ((qWitness m).eval y)⁻¹)).val.trace ≤ (7 / 8 : ℝ) ^ m)) ∧
    (∀ d : ℕ, Filter.Tendsto
      (fun m : ℕ =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * m)))).filter (fun S => S.card ≤ d),
          frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness m).eval x)).val) S))
      Filter.atTop (nhds 0)) ∧
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin (2 * 108)))).filter (fun S => S.card ≤ 3),
        frobNormSq (matrixFourierCoeff (fun x => (ρ ((qWitness 108).eval x)).val) S) < 1) ∧
    (frobNormSq ((4 : ℝ)⁻¹ • ((ρ (h3A₀ * h3A₁)).val - (ρ (mkAlt2 0 1 2 4)).val)) = 1 / 2) ∧
    (and4Prog.toList.length = 16 ∧
      and4Prog.Computes (h3A₀ * h3A₁) (fun x => (x 0 && x 1) && (x 2 && x 3)) ∧
      h3A₀ * h3A₁ ≠ 1 ∧ IsLocallyReduced and4Prog) ∧
    (∀ {ι : Type} (P : MonoidProgram ι Bool (alternatingGroup (Fin 5)))
      (s : ℕ → alternatingGroup (Fin 5)),
      (kilianProg P s).toList.length = P.toList.length ∧
      (IsLocallyReduced P → IsLocallyReduced (kilianProg P s)) ∧
      (s 0 = 1 → s P.toList.length = 1 → ∀ x, (kilianProg P s).eval x = P.eval x)) ∧
    (∀ g : alternatingGroup (Fin 5),
      ∑ sr : alternatingGroup (Fin 5), ∑ sr1 : alternatingGroup (Fin 5),
        (ρ (sr * g * sr1⁻¹)).val = 0) :=
  ⟨subgroupClosure_h3A_eq_top,
   schur_orthogonality_of_orth_inj hinj hO,
   fun m hm => ⟨trace_qWitness_mul_inv ρ m,
     sum_frobNormSq_matrixFourierCoeff_of_orthogonal fun _ => hO _,
     frobNormSq_matrixFourierCoeff_qWitness_le hinj hO hm,
     expect_trace_qWitness_uncoupled_le hinj hO hm⟩,
   tendsto_sum_degLe_frobNormSq_qWitness_zero hinj hO,
   sum_degLe3_frobNormSq_qWitness_lt_one hinj hO,
   frobNormSq_quarter_sub_involution_witness hinj hO,
   ⟨length_and4Prog, and4Prog_computes, h3A_prod_ne_one, isLocallyReduced_and4Prog⟩,
   fun P s => ⟨length_kilianProg P s, fun hP => isLocallyReduced_kilianProg hP s,
     fun hs0 hsL x => eval_kilianProg_pinned P s hs0 hsL x⟩,
   sum_kilian_marginal_eq_zero hinj hO⟩

end Cslib.Circuits.Boolean.A5SpectralKilianObstruction
