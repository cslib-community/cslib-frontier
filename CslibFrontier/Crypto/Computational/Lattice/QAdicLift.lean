/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Finite-Round Strict-PPT `q`-Adic Coordinate Lifting (Step toward `#1213`)

Intermediate finite-parameter step toward the classical BDD-from-mod-`q` coordinate-lifting
subroutine used in Regev's worst-case to average-case LWE reduction (`#1213`, after `[Regev2009]`,
classical BDD lifting from a `CVP^(p)` oracle; internal source locators omitted).

**Scope:** Rather than choosing the iteration count internally from an asymptotic BDD radius
promise, the constructions and theorems in this module take an explicit caller-supplied unary
round count `K` (`QAdicLiftInput.rounds`) together with an external final-rounding smallness
premise `hsmall : ∀ j, |(M⁻¹ *ᵥ e₀) j| / q ^ K < 1 / 2`. Given an invertible basis matrix
`M ∈ ℝ^{n × n}` and a target `t₀ = M *ᵥ c₀ + e₀`, each lifting round queries the mod-`q` oracle on
`t_i`, reduces the returned integer vector `s_i` canonically modulo `q` via `Int.emod`, and updates
`t_{i+1} = (t_i - M *ᵥ s_i) / q`. Whenever `s_i ≡ c_i (mod q)`, the remaining integer coordinate
vector `c_{i+1} = (c_i - s_i) / q` satisfies `t_{i+1} = M *ᵥ c_{i+1} + e₀ / q^{i+1}`, shrinking the
error by a factor of `q` each round so the BDD radius premise stays satisfied automatically. After
`K` rounds, the computable combinator solves `M *ᵥ y_K = t_K` via `BareissElimination.ratSolve`,
rounds `y_K` coordinatewise to recover `c_K`—even for `q = 2` and negative coordinates such as
`c₀ = -1`—and outputs `q^K * c_K + ∑_{i < K} q^i * s_i = c₀`.

Working over a general invertible matrix `M` makes the lifting basis-independent, covering both
the primal lattice `intLattice B` (`M = matR B`) and the inner-product dual lattice
`(intLattice B)*` (`M = (matR B)⁻¹ᵀ`, `M⁻¹ = (matR B)ᵀ`).

## Main definitions

* `Cslib.Crypto.qAdicLiftTargets`, `Cslib.Crypto.qAdicLiftCoords`,
  `Cslib.Crypto.qAdicLiftReconstruct`: real-valued `q`-adic lifting recurrence and exact
  coordinate reconstruction over any invertible matrix `M`.
* `Cslib.Crypto.QAdicLiftInput`, `Cslib.Crypto.QAdicLiftInput.enc`: structured input record and
  framed bit encoding (`encProd encNat (encProd encUnary (encProd RatTable.enc
  (encList encRat)))`: binary modulus `q`, unary round count `rounds`, row-major `RatTable.enc`
  encoding of `basis`, and framed rational target list).
* `Cslib.Crypto.qAdicLiftProb`: computable `ProbComp (List ℤ)` finite-round `q`-adic coordinate
  lifting combinator (solving `basis *ᵥ y_K = t_K` internally via `ratSolve`).

## Main results

* `Cslib.Crypto.qAdicLift_exact`: finite-round exact algebraic recovery step for arbitrary
  invertible `M`, given caller-supplied `K` and `∀ j, |(M⁻¹ *ᵥ e₀) j| / q^K < 1 / 2`.
* `Cslib.Crypto.qAdicLift_exact_primal`, `Cslib.Crypto.qAdicLift_exact_dual`: specializations of
  `qAdicLift_exact` to primal `intLattice B` and dual `(intLattice B)*`.
* `Cslib.Crypto.isPPTOn_qAdicLiftProb`: unconditional strict-PPT certificate via
  `IsPPTOn.iterateWith_spec`, bounding intermediate rational denominators via `rowDenomProd`.
* `Cslib.Crypto.qAdicLiftProb_succProb_ge`, `Cslib.Crypto.qAdicLiftProb_succProb_ge_primal`,
  `Cslib.Crypto.qAdicLiftProb_succProb_ge_dual`: finite-round adaptive union-bound success step
  (`≥ 1 - K * δ`) via `ProbComp.iterate_failure_toReal_le_mul`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  JACM 56(6) (2009), Article 34 (background for the classical BDD-from-mod-`q` coordinate-lifting
  step; internal source locators omitted).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators _root_.Matrix RealInnerProductSpace RatTable
open scoped LinearSystemInput LinearSolveResult

/-! ### 1. Exact Algebraic `q`-Adic Coordinate Lifting (Step toward `#1213`) -/

section AlgebraicLifting

variable {n : ℕ}

/-- Target vector after `k` rounds of `q`-adic lifting with oracle responses
`s 0, ..., s (k - 1)`: `t_{k+1} = (t_k - M *ᵥ s_k) / q`. -/
@[expose] noncomputable def qAdicLiftTargets (q : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (t₀ : Fin n → ℝ) (s : ℕ → Fin n → ℤ) : ℕ → Fin n → ℝ
  | 0 => t₀
  | k + 1 => fun r =>
      (qAdicLiftTargets q M t₀ s k r - (M *ᵥ fun j => (s k j : ℝ)) r) / (q : ℝ)

/-- Integer basis coordinates `c_k` remaining after `k` rounds of exact `q`-adic stripping:
`c_{k+1} = (c_k - s_k) / q`. -/
@[expose] def qAdicLiftCoords (q : ℕ) (c₀ : Fin n → ℤ) (s : ℕ → Fin n → ℤ) : ℕ → Fin n → ℤ
  | 0 => c₀
  | k + 1 => fun j => (qAdicLiftCoords q c₀ s k j - s k j) / (q : ℤ)

/-- Reconstructed integer coordinate vector after `K` rounds of `q`-adic lifting:
`q^K * round(M⁻¹ *ᵥ t_K) + ∑_{i < K} q^i * s_i`. -/
@[expose] noncomputable def qAdicLiftReconstruct (q K : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (t₀ : Fin n → ℝ) (s : ℕ → Fin n → ℤ) : Fin n → ℤ :=
  fun j =>
    (q : ℤ) ^ K * round ((M⁻¹ *ᵥ qAdicLiftTargets q M t₀ s K) j) +
      ∑ i ∈ Finset.range K, (q : ℤ) ^ i * s i j

private theorem round_intCast_add_of_abs_lt_half (z : ℤ) {δ : ℝ} (hδ : |δ| < 1 / 2) :
    round ((z : ℝ) + δ) = z := by
  rw [round_eq, add_assoc, Int.floor_intCast_add]
  have ⟨hlo, hhi⟩ := abs_lt.mp hδ
  have hfl : ⌊δ + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl, add_zero]

private theorem round_rat_eq_of_cast_abs_sub_lt_half (x : ℚ) (z : ℤ)
    (h : |(x : ℝ) - (z : ℝ)| < 1 / 2) : round x = z := by
  have hQ : |x - (z : ℚ)| < (1 / 2 : ℚ) := by
    have hcast : ((|x - (z : ℚ)| : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_intCast, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat] using h
    exact Rat.cast_lt.mp hcast
  rw [round_eq]
  have ⟨hlo, hhi⟩ := abs_lt.mp hQ
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private theorem int_mul_ediv_add_eq_of_zmod_eq {q : ℕ} {a b : ℤ}
    (h : (b : ZMod q) = (a : ZMod q)) :
    (q : ℤ) * ((a - b) / (q : ℤ)) + b = a := by
  have hdvd : (q : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a q).mp h
  rw [Int.mul_ediv_cancel' hdvd, sub_add_cancel]

/-- Shared one-round target update algebra: subtracting `M *ᵥ s` and dividing by `q` advances
`M *ᵥ c + e₀ / q^k` to `M *ᵥ ((c - s) / q) + e₀ / q^{k+1}` whenever `s ≡ c (mod q)`. -/
private theorem qAdicLift_target_step {q k : ℕ} (hq : 0 < q) (M : Matrix (Fin n) (Fin n) ℝ)
    (c s : Fin n → ℤ) (e₀ : Fin n → ℝ)
    (hs : ∀ j : Fin n, (s j : ZMod q) = (c j : ZMod q)) (r : Fin n) :
    ((M *ᵥ fun j => (c j : ℝ)) r + e₀ r / (q : ℝ) ^ k - (M *ᵥ fun j => (s j : ℝ)) r) / (q : ℝ) =
      (M *ᵥ fun j => (((c j - s j) / (q : ℤ) : ℤ) : ℝ)) r + e₀ r / (q : ℝ) ^ (k + 1) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hvec : (fun j => (c j : ℝ)) - (fun j => (s j : ℝ)) =
      (q : ℝ) • fun j => (((c j - s j) / (q : ℤ) : ℤ) : ℝ) := funext fun j => by
    have hstep := int_mul_ediv_add_eq_of_zmod_eq (hs j)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    cast_linarith only [hstep]
  have hmul : (M *ᵥ fun j => (c j : ℝ)) r - (M *ᵥ fun j => (s j : ℝ)) r =
      (q : ℝ) * (M *ᵥ fun j => (((c j - s j) / (q : ℤ) : ℤ) : ℝ)) r := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [add_sub_right_comm, hmul, add_div, mul_div_cancel_left₀ _ hqR, div_div, ← pow_succ]

/-- Coordinate telescoping invariant: if every oracle response `s i` (`i < k`) is congruent to
`qAdicLiftCoords q c₀ s i` modulo `q`, then `q^k * c_k + ∑_{i < k} q^i * s_i = c₀`. -/
private theorem qAdicLiftCoords_reconstruct {q k : ℕ} (c₀ : Fin n → ℤ) (s : ℕ → Fin n → ℤ)
    (horacle : ∀ i < k, ∀ j : Fin n,
      (s i j : ZMod q) = (qAdicLiftCoords q c₀ s i j : ZMod q)) (j : Fin n) :
    (q : ℤ) ^ k * qAdicLiftCoords q c₀ s k j + ∑ i ∈ Finset.range k, (q : ℤ) ^ i * s i j =
      c₀ j := by
  induction k with
  | zero => simp [qAdicLiftCoords]
  | succ k ih =>
    have hstep := int_mul_ediv_add_eq_of_zmod_eq (horacle k (Nat.lt_succ_self k) j)
    have hprev := ih (fun i hi => horacle i (Nat.lt_succ_of_lt hi))
    rw [Finset.sum_range_succ, qAdicLiftCoords]
    calc
      (q : ℤ) ^ (k + 1) * ((qAdicLiftCoords q c₀ s k j - s k j) / (q : ℤ)) +
          ((∑ i ∈ Finset.range k, (q : ℤ) ^ i * s i j) + (q : ℤ) ^ k * s k j)
        = (q : ℤ) ^ k * ((q : ℤ) * ((qAdicLiftCoords q c₀ s k j - s k j) / (q : ℤ)) + s k j) +
            ∑ i ∈ Finset.range k, (q : ℤ) ^ i * s i j := by ring
      _ = (q : ℤ) ^ k * qAdicLiftCoords q c₀ s k j +
            ∑ i ∈ Finset.range k, (q : ℤ) ^ i * s i j := by rw [hstep]
      _ = c₀ j := hprev

/-- Shrinking-error invariant: after `k` valid mod-`q` oracle rounds starting from
`t₀ = M *ᵥ c₀ + e₀`, the target satisfies `t_k = M *ᵥ c_k + e₀ / q^k`. -/
private theorem qAdicLiftTargets_eq {q k : ℕ} (hq : 0 < q) (M : Matrix (Fin n) (Fin n) ℝ)
    (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ) (s : ℕ → Fin n → ℤ)
    (horacle : ∀ i < k, ∀ j : Fin n,
      (s i j : ZMod q) = (qAdicLiftCoords q c₀ s i j : ZMod q)) :
    qAdicLiftTargets q M (M *ᵥ (fun j => (c₀ j : ℝ)) + e₀) s k =
      M *ᵥ (fun j => (qAdicLiftCoords q c₀ s k j : ℝ)) + fun r => e₀ r / (q : ℝ) ^ k := by
  induction k with
  | zero =>
    funext r
    simp [qAdicLiftTargets, qAdicLiftCoords]
  | succ k ih =>
    have hih := ih (fun i hi => horacle i (Nat.lt_succ_of_lt hi))
    funext r
    simp only [qAdicLiftTargets, hih, Pi.add_apply]
    exact qAdicLift_target_step hq M (qAdicLiftCoords q c₀ s k) (s k) e₀
      (horacle k (Nat.lt_succ_self k)) r

/-- Finite-round exact algebraic `q`-adic coordinate lifting step toward `#1213` (after
`[Regev2009]`): for any invertible basis matrix `M : Matrix (Fin n) (Fin n) ℝ`, target
`t₀ = M *ᵥ c₀ + e₀`, modulus `q > 0`, and caller-supplied round count `K`, if `K` oracle responses
`s 0, ..., s (K - 1)` satisfy `s i ≡ c_i (mod q)` and `|(M⁻¹ *ᵥ e₀) j| / q^K < 1 / 2` for every
`j`, then `qAdicLiftReconstruct` recovers `c₀` exactly (for arbitrary `c₀ ∈ ℤⁿ`, including negative
entries at `q = 2`). -/
theorem qAdicLift_exact {q K : ℕ} (hq : 0 < q) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ) (s : ℕ → Fin n → ℤ)
    (horacle : ∀ i < K, ∀ j : Fin n,
      (s i j : ZMod q) = (qAdicLiftCoords q c₀ s i j : ZMod q))
    (hsmall : ∀ j : Fin n, |(M⁻¹ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2) :
    qAdicLiftReconstruct q K M (M *ᵥ (fun j => (c₀ j : ℝ)) + e₀) s = c₀ := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ K := pow_pos (Nat.cast_pos.mpr hq) K
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  funext j
  unfold qAdicLiftReconstruct
  have hcoord : (M⁻¹ *ᵥ qAdicLiftTargets q M (M *ᵥ (fun i => (c₀ i : ℝ)) + e₀) s K) j =
      (qAdicLiftCoords q c₀ s K j : ℝ) + (M⁻¹ *ᵥ e₀) j / (q : ℝ) ^ K := by
    rw [qAdicLiftTargets_eq hq M c₀ e₀ s horacle, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      hinv, Matrix.one_mulVec]
    have hscale : (fun r => e₀ r / (q : ℝ) ^ K) = ((q : ℝ) ^ K)⁻¹ • e₀ :=
      funext fun r => div_eq_inv_mul _ _
    rw [hscale, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have habs : |(M⁻¹ *ᵥ e₀) j / (q : ℝ) ^ K| < 1 / 2 := by
    rw [abs_div, abs_of_pos hqpos]
    exact hsmall j
  rw [hcoord, round_intCast_add_of_abs_lt_half _ habs]
  exact qAdicLiftCoords_reconstruct c₀ s horacle j

/-- Primal-lattice specialization of the finite-round step `qAdicLift_exact` for `intLattice B`:
recovers exact integer basis coordinates `c₀` and the exact closest vector
`WithLp.toLp 2 (matR B *ᵥ cHat) = toVecℤ (B *ᵥ c₀) ∈ intLattice B`. -/
theorem qAdicLift_exact_primal {q K : ℕ} (hq : 0 < q) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ) (s : ℕ → Fin n → ℤ)
    (horacle : ∀ i < K, ∀ j : Fin n,
      (s i j : ZMod q) = (qAdicLiftCoords q c₀ s i j : ZMod q))
    (hsmall : ∀ j : Fin n, |((matR B)⁻¹ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2) :
    let cHat := qAdicLiftReconstruct q K (matR B) (matR B *ᵥ (fun j => (c₀ j : ℝ)) + e₀) s
    cHat = c₀ ∧
      WithLp.toLp 2 (matR B *ᵥ fun j => (cHat j : ℝ)) = toVecℤ (B *ᵥ c₀) ∧
      WithLp.toLp 2 (matR B *ᵥ fun j => (cHat j : ℝ)) ∈ intLattice B := by
  have hc : qAdicLiftReconstruct q K (matR B) (matR B *ᵥ (fun j => (c₀ j : ℝ)) + e₀) s = c₀ :=
    qAdicLift_exact hq (Matrix.isUnit_det_of_left_inverse (matR_inv_mul hB)) c₀ e₀ s horacle hsmall
  have hvec : WithLp.toLp 2 (matR B *ᵥ fun j => (c₀ j : ℝ)) = toVecℤ (B *ᵥ c₀) := by
    ext r
    exact (congrFun (ofLp_toVecℤ_mulVec B c₀) r).symm
  refine ⟨hc, ?_, ?_⟩
  · rw [hc]
    exact hvec
  · rw [hc, hvec]
    exact (mem_intLattice_iff B _).mpr ⟨c₀, rfl⟩

/-- Dual-lattice specialization of the finite-round step `qAdicLift_exact` for `(intLattice B)*`:
using dual basis `M = (matR B)⁻¹ᵀ` (whose inverse is `M⁻¹ = (matR B)ᵀ`), recovers exact dual
coordinates `c₀` and the exact closest dual lattice vector
`WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ cHat) ∈ (intLattice B)*`. -/
theorem qAdicLift_exact_dual {q K : ℕ} (hq : 0 < q) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ) (s : ℕ → Fin n → ℤ)
    (horacle : ∀ i < K, ∀ j : Fin n,
      (s i j : ZMod q) = (qAdicLiftCoords q c₀ s i j : ZMod q))
    (hsmall : ∀ j : Fin n, |((matR B)ᵀ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2) :
    let cHat := qAdicLiftReconstruct q K (matR B)⁻¹ᵀ ((matR B)⁻¹ᵀ *ᵥ (fun j => (c₀ j : ℝ)) + e₀) s
    cHat = c₀ ∧
      WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (cHat j : ℝ)) ∈
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) := by
  have hunitB : IsUnit (matR B).det := Matrix.isUnit_det_of_left_inverse (matR_inv_mul hB)
  have hinv_trans : ((matR B)⁻¹ᵀ)⁻¹ = (matR B)ᵀ := by
    have hmul : (matR B)ᵀ * (matR B)⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, matR_inv_mul hB, Matrix.transpose_one]
    exact Matrix.inv_eq_left_inv hmul
  have hunitDual : IsUnit ((matR B)⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact hunitB.ringInverse
  have hsmall' : ∀ j : Fin n, |(((matR B)⁻¹ᵀ)⁻¹ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2 := by
    simpa only [hinv_trans] using hsmall
  have hc := qAdicLift_exact hq hunitDual c₀ e₀ s horacle hsmall'
  refine ⟨hc, ?_⟩
  rw [hc, mem_dual_intLattice_iff hB]
  exact ⟨c₀, rfl⟩

end AlgebraicLifting

/-! ### 2. Computable Lifting Combinator & Encodings (`qAdicLiftProb`) -/

attribute [local irreducible] encRat encIntBin encNat encUnary RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

private theorem getD_map_intCast (l : List ℤ) (i : ℕ) :
    (l.map (Int.cast : ℤ → ℚ)).getD i 0 = (l.getD i 0 : ℚ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

/-- Row-wise rational matrix-vector multiplication `M *ᵥ v` on a `RatTable` and `List ℚ`. -/
private def ratTableMulVec (M : RatTable) (v : List ℚ) : List ℚ :=
  (List.range M.numRows).map fun r =>
    ((List.range M.numCols).map fun c => M.entry r c * v.getD c 0).sum

private theorem ratTableMulVec_getD (M : RatTable) (v : List ℚ) {r : ℕ} (hr : r < M.numRows) :
    (ratTableMulVec M v).getD r 0 =
      ((List.range M.numCols).map fun c => M.entry r c * v.getD c 0).sum :=
  List.getD_map_range _ 0 hr

private theorem ratTableMulVec_ofMatrix_getD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : List ℚ)
    (r : Fin m) :
    (ratTableMulVec (RowTable.ofMatrix A) v).getD r.val 0 =
      (A *ᵥ fun c : Fin n => v.getD c.val 0) r := by
  rw [ratTableMulVec_getD _ _ r.isLt, RowTable.numCols_ofMatrix, List.sum_map_range]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RowTable.entry_ofMatrix_of_lt A r.isLt c.isLt]

@[local fun_prop]
private theorem computableInPolyTime_ratTableMulVec :
    ComputableInPolyTime (fun p : RatTable × List ℚ => ratTableMulVec p.1 p.2)
      (encProd RatTable.enc (encList encRat)) (encList encRat) := by
  have hentry : ComputableInPolyTime
      (fun p : (RatTable × ℕ) × ℕ => let (mr, c) := p; mr.1.entry mr.2 c)
      (encProd (encProd RatTable.enc encUnary) encUnary) encRat := by
    realize_ppt [RowTable.entry]
  realize_ppt [ratTableMulVec]

@[local fun_prop]
private theorem computableInPolyTime_ratRound :
    ComputableInPolyTime (round : ℚ → ℤ) encRat encIntBin :=
  (rat_floor' (rat_add' id' (const (1 / 2 : ℚ)))).of_enc_eq fun x =>
    congrArg encIntBin (round_eq x)

/-- Input record for the finite-round strict-PPT `q`-adic coordinate lifting step `qAdicLiftProb`
(step toward `#1213`, after `[Regev2009]`). -/
structure QAdicLiftInput where
  /-- Lifting modulus `q` (encoded in binary via `encNat`). -/
  q : ℕ
  /-- Caller-supplied number of `q`-adic lifting rounds `K` (encoded in unary via `encUnary`). -/
  rounds : ℕ
  /-- Row-major rational basis matrix `M ∈ ℚ^{n × n}`. -/
  basis : RatTable
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  deriving DecidableEq, Repr

namespace QAdicLiftInput

/-- Framing encoding of `QAdicLiftInput` as
`encProd encNat (encProd encUnary (encProd RatTable.enc (encList encRat)))`: binary modulus `q`,
unary round count `rounds`, row-major `RatTable.enc` encoding of `basis` (unary dimensions, framed
binary rational entries), and framed rational `target`. -/
enc_structure enc : QAdicLiftInput where
  q : encNat,
  rounds : encUnary,
  basis : RatTable.enc,
  target : (encList encRat)

end QAdicLiftInput

open scoped QAdicLiftInput
attribute [local irreducible] QAdicLiftInput.enc

/-- Internal state of the `q`-adic lifting loop: current target `target`, accumulated lower
`q`-adic digits `acc = ∑_{j < i} q^j * s_j`, and current power `qPow = q^i`. -/
private structure QAdicLiftState where
  target : List ℚ
  acc : List ℤ
  qPow : ℕ
  deriving DecidableEq, Repr

private enc_structure encQAdicLiftState : QAdicLiftState where
  target : (encList encRat),
  acc : (encList encIntBin),
  qPow : encNat

attribute [local irreducible] encQAdicLiftState

private def qAdicLiftInit (inp : QAdicLiftInput) : QAdicLiftState :=
  ⟨(List.range inp.basis.numRows).map fun r => inp.target.getD r 0,
   List.replicate inp.basis.numCols 0,
   1⟩

private def qAdicLiftAdvance (inp : QAdicLiftInput) (st : QAdicLiftState)
    (raw : List ℤ) : QAdicLiftState :=
  if inp.q = 0 then st
  else
    let s : List ℤ := (List.range inp.basis.numCols).map fun c =>
      ((raw.getD c 0 % (inp.q : ℤ)).toNat : ℤ)
    let bs : List ℚ := ratTableMulVec inp.basis (s.map (Int.cast : ℤ → ℚ))
    let nextTarget : List ℚ := (List.range inp.basis.numRows).map fun r =>
      (st.target.getD r 0 - bs.getD r 0) / (inp.q : ℚ)
    let nextAcc : List ℤ := (List.range inp.basis.numCols).map fun c =>
      st.acc.getD c 0 + (st.qPow : ℤ) * s.getD c 0
    ⟨nextTarget, nextAcc, st.qPow * inp.q⟩

private def qAdicLiftStep (O : List ℚ → ProbComp (List ℤ))
    (inp : QAdicLiftInput) (st : QAdicLiftState) : ProbComp QAdicLiftState := do
  let raw ← O st.target
  pure (qAdicLiftAdvance inp st raw)

private def qAdicLiftFinish (inp : QAdicLiftInput) (st : QAdicLiftState) : List ℤ :=
  let yK : List ℚ := (ratSolve ⟨inp.basis, st.target⟩).solution.getD []
  (List.range inp.basis.numCols).map fun c =>
    (st.qPow : ℤ) * round (yK.getD c 0) + st.acc.getD c 0

/-- Computable `ProbComp (List ℤ)` finite-round `q`-adic coordinate lifting step toward `#1213`
(after `[Regev2009]`): runs `inp.rounds` adaptive queries to the mod-`q` oracle `O`, solves
`inp.basis *ᵥ y_K = t_K` via `BareissElimination.ratSolve`, rounds `y_K` coordinatewise, and
reconstructs `q^K * c_K + ∑_{i < K} q^i * s_i`. -/
def qAdicLiftProb (O : List ℚ → ProbComp (List ℤ)) (inp : QAdicLiftInput) : ProbComp (List ℤ) := do
  let final ← OracleComp.iterate inp.rounds (qAdicLiftStep O inp) (qAdicLiftInit inp)
  pure (qAdicLiftFinish inp final)

/-! ### 3. Unconditional Strict-PPT Certificate (`isPPTOn_qAdicLiftProb`) -/

section PPTCertificate

/-- Unconditional round-`i` loop invariant bounding bit-sizes of `QAdicLiftState` on all inputs and
all oracle outputs. -/
private def QAdicLiftSizeInv (inp : QAdicLiftInput) (i : ℕ) (st : QAdicLiftState) : Prop :=
  if inp.q = 0 then
    st = qAdicLiftInit inp
  else
    st.qPow = inp.q ^ i ∧
    st.target.length = inp.basis.numRows ∧
    st.acc.length = inp.basis.numCols ∧
    (∀ c < inp.basis.numCols, 0 ≤ st.acc.getD c 0 ∧ st.acc.getD c 0 < ((inp.q ^ i : ℕ) : ℤ)) ∧
    (∀ r < inp.basis.numRows,
      (inp.q : ℚ) ^ i * st.target.getD r 0 =
        inp.target.getD r 0 -
          (ratTableMulVec inp.basis (st.acc.map (Int.cast : ℤ → ℚ))).getD r 0)

private theorem qAdicLiftSizeInv_init (inp : QAdicLiftInput) :
    QAdicLiftSizeInv inp 0 (qAdicLiftInit inp) := by
  unfold QAdicLiftSizeInv
  split_ifs with hq
  · rfl
  · refine ⟨rfl, by simp [qAdicLiftInit], by simp [qAdicLiftInit],
      fun c hc => by simp [qAdicLiftInit, hc], fun r hr => ?_⟩
    have hzero : (ratTableMulVec inp.basis
        ((List.replicate inp.basis.numCols (0 : ℤ)).map (Int.cast : ℤ → ℚ))).getD r 0 = 0 := by
      rw [ratTableMulVec_getD _ _ hr, List.sum_map_range]
      exact Finset.sum_eq_zero fun c _ => by simp [c.isLt]
    rw [pow_zero, one_mul, qAdicLiftInit, List.getD_map_range _ _ hr, hzero, sub_zero]

private theorem qAdicLiftSizeInv_advance (inp : QAdicLiftInput) {i : ℕ} {st : QAdicLiftState}
    (hinv : QAdicLiftSizeInv inp i st) (raw : List ℤ) :
    QAdicLiftSizeInv inp (i + 1) (qAdicLiftAdvance inp st raw) := by
  by_cases hq : inp.q = 0
  · simpa only [QAdicLiftSizeInv, qAdicLiftAdvance, hq, ↓reduceIte] using hinv
  · simp only [QAdicLiftSizeInv, hq, ↓reduceIte] at hinv ⊢
    obtain ⟨hqPow, -, -, haBound, htel⟩ := hinv
    have hqZ : (0 : ℤ) < (inp.q : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hqQ : (inp.q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    set s : List ℤ := (List.range inp.basis.numCols).map fun c =>
      ((raw.getD c 0 % (inp.q : ℤ)).toNat : ℤ)
    refine ⟨by simp [qAdicLiftAdvance, hq, hqPow, pow_succ],
      by simp [qAdicLiftAdvance, hq], by simp [qAdicLiftAdvance, hq], ?_, ?_⟩
    · intro c hc
      have hsc : s.getD c 0 = raw.getD c 0 % (inp.q : ℤ) := by
        rw [List.getD_map_range _ 0 hc, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]
      have hs0 : 0 ≤ s.getD c 0 := hsc ▸ Int.emod_nonneg _ hqZ.ne'
      have hslt : s.getD c 0 < (inp.q : ℤ) := hsc ▸ Int.emod_lt_of_pos _ hqZ
      obtain ⟨ha0, halt⟩ := haBound c hc
      have hacc : (qAdicLiftAdvance inp st raw).acc.getD c 0 =
          st.acc.getD c 0 + ((inp.q ^ i : ℕ) : ℤ) * s.getD c 0 := by
        simp only [qAdicLiftAdvance, hq, ↓reduceIte, hqPow]
        exact List.getD_map_range _ 0 hc
      rw [hacc]
      have hmul : ((inp.q ^ i : ℕ) : ℤ) * s.getD c 0 ≤
          ((inp.q ^ i : ℕ) : ℤ) * ((inp.q : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
      push_cast [pow_succ] at hmul halt ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · intro r hr
      have hnt : (qAdicLiftAdvance inp st raw).target.getD r 0 =
          (st.target.getD r 0 - (ratTableMulVec inp.basis (s.map Int.cast)).getD r 0) /
            (inp.q : ℚ) := by
        simp only [qAdicLiftAdvance, hq, ↓reduceIte]
        exact List.getD_map_range _ 0 hr
      have hmul_next : (ratTableMulVec inp.basis
            ((qAdicLiftAdvance inp st raw).acc.map (Int.cast : ℤ → ℚ))).getD r 0 =
          (ratTableMulVec inp.basis (st.acc.map (Int.cast : ℤ → ℚ))).getD r 0 +
            (inp.q : ℚ) ^ i * (ratTableMulVec inp.basis (s.map (Int.cast : ℤ → ℚ))).getD r 0 := by
        rw [ratTableMulVec_getD _ _ hr, ratTableMulVec_getD _ _ hr, ratTableMulVec_getD _ _ hr,
          List.sum_map_range, List.sum_map_range, List.sum_map_range, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [getD_map_intCast, qAdicLiftAdvance, hq, ↓reduceIte, hqPow]
        rw [List.getD_map_range _ 0 c.isLt]
        push_cast
        ring
      rw [hnt, pow_succ, mul_assoc, mul_div_cancel₀ _ hqQ, mul_sub, htel r hr, hmul_next]
      ring

private theorem qAdicLiftInput_enc_bounds (inp : QAdicLiftInput) :
    let L := (QAdicLiftInput.enc inp).length
    inp.q.size ≤ L ∧ inp.rounds ≤ L ∧
      inp.basis.numRows ≤ L ∧ inp.basis.numCols ≤ L ∧
      (∀ r : Fin inp.basis.numRows, ∀ c : Fin inp.basis.numCols,
        (inp.basis.toMatrix r c).num.natAbs ≤ 2 ^ L ∧ (inp.basis.toMatrix r c).den ≤ 2 ^ L) ∧
      (∀ r : ℕ, (inp.target.getD r 0).num.natAbs ≤ 2 ^ L ∧
        (inp.target.getD r 0).den ≤ 2 ^ L) := by
  intro L
  have hL : (encProd encNat (encProd encUnary (encProd RatTable.enc (encList encRat)))
      (inp.q, inp.rounds, inp.basis, inp.target)).length = L := by
    rw [← QAdicLiftInput.enc_apply]
  have hq : (encNat inp.q).length ≤ L := (length_le_encProd_left encNat _ _).trans_eq hL
  have hr1 : (encProd encUnary (encProd RatTable.enc (encList encRat))
      (inp.rounds, inp.basis, inp.target)).length ≤ L :=
    (length_le_encProd_right encNat _ _).trans_eq hL
  have hrounds : (encUnary inp.rounds).length ≤ L :=
    (length_le_encProd_left encUnary _ _).trans hr1
  have hr2 : (encProd RatTable.enc (encList encRat) (inp.basis, inp.target)).length ≤ L :=
    (length_le_encProd_right encUnary _ _).trans hr1
  have hbasis : (RatTable.enc inp.basis).length ≤ L :=
    (length_le_encProd_left RatTable.enc _ _).trans hr2
  have htarget : (encList encRat inp.target).length ≤ L :=
    (length_le_encProd_right RatTable.enc _ _).trans hr2
  obtain ⟨hrows, hcols, hent⟩ := ratTable_encoding_bounds inp.basis
  exact ⟨by simpa only [encNat_apply, Nat.size_eq_bits_len] using hq,
    by simpa only [encUnary_apply, List.length_replicate] using hrounds,
    hrows.trans hbasis, hcols.trans hbasis,
    fun r c => ⟨(hent r c).1.trans (Nat.pow_le_pow_right (by omega) hbasis),
      (hent r c).2.trans (Nat.pow_le_pow_right (by omega) hbasis)⟩,
    fun _ => list_getD_rat_bounds htarget⟩

private theorem q_pow_le_two_pow_sq (inp : QAdicLiftInput) {i : ℕ} (hi : i ≤ inp.rounds) :
    inp.q ^ i ≤ 2 ^ ((QAdicLiftInput.enc inp).length ^ 2) := by
  set L := (QAdicLiftInput.enc inp).length
  obtain ⟨hqSize, hrounds, -⟩ := qAdicLiftInput_enc_bounds inp
  have hq_lt : inp.q < 2 ^ L :=
    (Nat.lt_size_self inp.q).trans_le (Nat.pow_le_pow_right (by omega) hqSize)
  calc
    inp.q ^ i ≤ (2 ^ L) ^ i := Nat.pow_le_pow_left hq_lt.le i
    _ = 2 ^ (L * i) := (pow_mul 2 L i).symm
    _ ≤ 2 ^ (L ^ 2) := by
      rw [sq]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left L (hi.trans hrounds))

private theorem length_encRat_target_entry_le (inp : QAdicLiftInput) {i : ℕ}
    {st : QAdicLiftState} (hq : inp.q ≠ 0) (hi : i ≤ inp.rounds)
    (hinv : QAdicLiftSizeInv inp i st) {r : ℕ} (hr : r < inp.basis.numRows) :
    let L := (QAdicLiftInput.enc inp).length
    (encRat (st.target.getD r 0)).length ≤ 6 * L ^ 2 + 7 * L + 9 := by
  intro L
  obtain ⟨-, -, -, haBound, htel⟩ := by simpa only [QAdicLiftSizeInv, hq, ↓reduceIte] using hinv
  obtain ⟨-, -, -, hcols, hent, htarg⟩ := qAdicLiftInput_enc_bounds inp
  let row : List ℚ := inp.target.getD r 0 :: normalizedRatRow inp.basis r
  set D := rowDenomProd row
  have hD_le : D ≤ 2 ^ ((L + 1) * L) := by
    refine (rowDenomProd_le_pow (b := L) fun q hq_mem => ?_).trans
      (Nat.pow_le_pow_right (by omega) ?_)
    · rcases List.mem_cons.mp hq_mem with rfl | hq_mem
      · exact (htarg r).2
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq_mem
        exact (hent ⟨r, hr⟩ ⟨c, List.mem_range.mp hc⟩).2
    · simpa only [row, normalizedRatRow, List.length_cons, List.length_map, List.length_range] using
        Nat.mul_le_mul_right L (Nat.add_le_add_right hcols 1)
  let f (c : Fin inp.basis.numCols) : ℤ :=
    (inp.basis.entry r c.val).num * Int.ofNat (D / (inp.basis.entry r c.val).den) *
      st.acc.getD c.val 0
  let A : ℤ := (inp.target.getD r 0).num * Int.ofNat (D / (inp.target.getD r 0).den) - ∑ c, f c
  have hdiv_eq : st.target.getD r 0 = Rat.divInt A ((D * inp.q ^ i : ℕ) : ℤ) := by
    have hDqi : ((D * inp.q ^ i : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (rowDenomProd_pos row).ne' (pow_ne_zero i hq))
    have hsum_eq : ((∑ c, f c : ℤ) : ℚ) =
        (D : ℚ) * (ratTableMulVec inp.basis (st.acc.map (Int.cast : ℤ → ℚ))).getD r 0 := by
      rw [ratTableMulVec_getD _ _ hr, List.sum_map_range, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [getD_map_intCast, Int.cast_mul, cast_clearRow_mem (r := row)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c.val, List.mem_range.mpr c.isLt, rfl⟩))]
      ring
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff hDqi, Int.cast_sub,
      cast_clearRow_mem List.mem_cons_self, hsum_eq, ← mul_sub, ← htel r hr]
    push_cast
    ring
  have hterm (x : ℚ) (hx : x.num.natAbs ≤ 2 ^ L) :
      (x.num * Int.ofNat (D / x.den)).natAbs ≤ 2 ^ L * D := by
    simpa only [Int.natAbs_mul, Int.ofNat_eq_natCast, Int.natAbs_natCast] using
      Nat.mul_le_mul hx (Nat.div_le_self D x.den)
  have hDqi_bd : D * inp.q ^ i ≤ 2 ^ ((L + 1) * L + L ^ 2) :=
    (Nat.mul_le_mul hD_le (q_pow_le_two_pow_sq inp hi)).trans_eq (pow_add 2 _ _).symm
  have hsum_abs : (∑ c, f c).natAbs ≤ inp.basis.numCols * (2 ^ L * D * inp.q ^ i) :=
    (Int.natAbs_sum_le Finset.univ f).trans
      ((Finset.sum_le_card_nsmul Finset.univ (fun c => (f c).natAbs) (2 ^ L * D * inp.q ^ i)
        fun c _ => by
          obtain ⟨ha0, halt⟩ := haBound c.val c.isLt
          simpa [f, Int.natAbs_mul] using Nat.mul_le_mul (hterm _ (hent ⟨r, hr⟩ c).1)
            (show (st.acc.getD c.val 0).natAbs ≤ inp.q ^ i by omega)).trans_eq (by simp))
  have hA_natAbs : A.natAbs ≤ 2 ^ (L + 1 + (L + ((L + 1) * L + L ^ 2))) := by
    have hcols_le : inp.basis.numCols + 1 ≤ 2 ^ (L + 1) :=
      (Nat.add_le_add (hcols.trans_lt Nat.lt_two_pow_self).le
        (Nat.one_le_two_pow (n := L))).trans_eq (by rw [pow_succ, mul_two])
    have h1 := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hterm _ (htarg r).1) hsum_abs)
    have h2 := Nat.le_mul_of_pos_right (2 ^ L * D) (Nat.one_le_pow i _ (Nat.pos_of_ne_zero hq))
    have h3 : A.natAbs ≤ (inp.basis.numCols + 1) * (2 ^ L * (D * inp.q ^ i)) := by nlinarith
    exact h3.trans ((Nat.mul_le_mul hcols_le (Nat.mul_le_mul_left _ hDqi_bd)).trans_eq
      (by rw [← pow_add, ← pow_add]))
  rw [hdiv_eq]
  have hsz1 := (Nat.size_le_size hA_natAbs).trans_eq Nat.size_pow
  have hsz2 := (Nat.size_le_size hDqi_bd).trans_eq Nat.size_pow
  have hle := length_encRat_divInt_le A ((D * inp.q ^ i : ℕ) : ℤ)
  simp only [length_encIntBin, Int.natAbs_natCast] at hle
  nlinarith

/-- Cubic encoding-length upper bound for every state satisfying `QAdicLiftSizeInv`. -/
private def qAdicLiftStateSizeBound (L : ℕ) : ℕ :=
  2 * (L * (2 * (6 * L ^ 2 + 7 * L + 9) + 1)) + 1 +
    (2 * (L * (2 * (L ^ 2 + 2) + 1)) + 1 + (L ^ 2 + 1))

private theorem length_qAdicLiftStateEnc_le (inp : QAdicLiftInput) {i : ℕ}
    {st : QAdicLiftState} (hi : i ≤ inp.rounds) (hinv : QAdicLiftSizeInv inp i st) :
    (encQAdicLiftState st).length ≤ qAdicLiftStateSizeBound (QAdicLiftInput.enc inp).length := by
  set L := (QAdicLiftInput.enc inp).length
  obtain ⟨-, -, hrows, hcols, -, htarg⟩ := qAdicLiftInput_enc_bounds inp
  have hcomp : st.target.length = inp.basis.numRows ∧
      (∀ x ∈ st.target, (encRat x).length ≤ 6 * L ^ 2 + 7 * L + 9) ∧
      st.acc.length = inp.basis.numCols ∧
      (∀ z ∈ st.acc, (encIntBin z).length ≤ L ^ 2 + 2) ∧
      (encNat st.qPow).length ≤ L ^ 2 + 1 := by
    by_cases hq : inp.q = 0
    · simp only [QAdicLiftSizeInv, hq, ↓reduceIte] at hinv
      subst hinv
      refine ⟨by simp [qAdicLiftInit], fun x hx => ?_, by simp [qAdicLiftInit], fun z hz => ?_, ?_⟩
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
        have hle := length_encRat_le (inp.target.getD r 0) (htarg r).1 (htarg r).2
        rw [Nat.size_pow] at hle
        nlinarith
      · rw [qAdicLiftInit, List.mem_replicate] at hz
        rw [hz.2, length_encIntBin, Int.natAbs_zero, Nat.size_zero]
        omega
      · simp only [qAdicLiftInit, encNat_apply, Nat.size_eq_bits_len]
        have : (1 : ℕ).size = 1 := by decide
        omega
    · have hinv' := hinv
      simp only [QAdicLiftSizeInv, hq, ↓reduceIte] at hinv'
      obtain ⟨hqPow, htLen, haLen, haBound, -⟩ := hinv'
      have hqi_le : inp.q ^ i ≤ 2 ^ (L ^ 2) := q_pow_le_two_pow_sq inp hi
      refine ⟨htLen, fun x hx => ?_, haLen, fun z hz => ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
        rw [← List.getD_eq_getElem st.target 0 hr]
        exact length_encRat_target_entry_le inp hq hi hinv (htLen ▸ hr)
      · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
        rw [← List.getD_eq_getElem st.acc 0 hc]
        obtain ⟨ha0, halt⟩ := haBound c (haLen ▸ hc)
        have hsz : (st.acc.getD c 0).natAbs.size ≤ L ^ 2 + 1 :=
          (Nat.size_le_size ((show (st.acc.getD c 0).natAbs ≤ inp.q ^ i by omega).trans
            hqi_le)).trans_eq Nat.size_pow
        rw [length_encIntBin]
        omega
      · rw [hqPow, encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size hqi_le).trans_eq Nat.size_pow
  obtain ⟨htLen, htMem, haLen, haMem, hp⟩ := hcomp
  have ht : (encList encRat st.target).length ≤ L * (2 * (6 * L ^ 2 + 7 * L + 9) + 1) :=
    (length_encList_le encRat st.target htMem).trans (htLen ▸ Nat.mul_le_mul_right _ hrows)
  have ha : (encList encIntBin st.acc).length ≤ L * (2 * (L ^ 2 + 2) + 1) :=
    (length_encList_le encIntBin st.acc haMem).trans (haLen ▸ Nat.mul_le_mul_right _ hcols)
  rw [encQAdicLiftState_apply, length_encProd, length_encProd]
  dsimp only [qAdicLiftStateSizeBound]
  gcongr

/-- **Unconditional strict-PPT certificate for `qAdicLiftProb`** (step toward `#1213`): whenever
the mod-`q` oracle `O` is strict PPT (`IsPPTOn (encList encRat) (encList encIntBin) O`), the
finite-round `q`-adic coordinate lifting combinator `qAdicLiftProb O` is unconditionally strict PPT
on `QAdicLiftInput.enc`. -/
theorem isPPTOn_qAdicLiftProb {O : List ℚ → ProbComp (List ℤ)}
    (hO : IsPPTOn (encList encRat) (encList encIntBin) O) :
    IsPPTOn QAdicLiftInput.enc (encList encIntBin) (qAdicLiftProb O) := by
  have hadv : ComputableInPolyTime
      (fun p : (QAdicLiftInput × QAdicLiftState) × List ℤ =>
        let (ist, raw) := p
        qAdicLiftAdvance ist.1 ist.2 raw)
      (encProd (encProd QAdicLiftInput.enc encQAdicLiftState) (encList encIntBin))
      encQAdicLiftState := by
    have _ : ComputableInPolyTime (fun p : ℤ × ℕ => ((p.1 % (p.2 : ℤ)).toNat : ℤ))
        (encProd encIntBin encNat) encIntBin := intBin_natCast.comp intBin_emodNat
    realize_ppt [qAdicLiftAdvance]
  have hstep : IsPPTOn (encProd QAdicLiftInput.enc encQAdicLiftState) encQAdicLiftState
      (fun p => qAdicLiftStep O p.1 p.2) := by
    have hO' : IsPPTOn (encProd QAdicLiftInput.enc encQAdicLiftState) (encList encIntBin)
        (fun p => O p.2.target) :=
      hO.preprocess (by realize_ppt)
    exact (hO'.map_with (f := fun p raw => qAdicLiftAdvance p.1 p.2 raw) hadv).congr fun _ => by
      simp only [qAdicLiftStep, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
      rfl
  have hsize : PolyBounded (fun inp => (QAdicLiftInput.enc inp).length)
      (fun inp => qAdicLiftStateSizeBound (QAdicLiftInput.enc inp).length) := by
    unfold qAdicLiftStateSizeBound
    growth_poly
  have hloop : IsPPTOn QAdicLiftInput.enc encQAdicLiftState
      (fun inp => OracleComp.iterate inp.rounds (qAdicLiftStep O inp) (qAdicLiftInit inp)) :=
    (IsPPTOn.iterateWith_spec (by realize_ppt) (by realize_ppt [qAdicLiftInit]) hstep
      QAdicLiftSizeInv qAdicLiftSizeInv_init
      (fun inp _ st _ hinv next hnext => by
        rw [qAdicLiftStep, ProbComp.eval_bind] at hnext
        obtain ⟨raw, -, hraw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hnext
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hraw
        rw [hraw]
        exact qAdicLiftSizeInv_advance inp hinv raw)
      hsize (fun inp _ _ hi hinv => length_qAdicLiftStateEnc_le inp hi hinv)).1
  have hfinish : ComputableInPolyTime
      (fun p : QAdicLiftInput × QAdicLiftState => qAdicLiftFinish p.1 p.2)
      (encProd QAdicLiftInput.enc encQAdicLiftState) (encList encIntBin) := by
    realize_ppt [qAdicLiftFinish]
  exact (hloop.map_with hfinish).congr fun _ => by
    simp only [qAdicLiftProb, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
    rfl

end PPTCertificate

/-! ### 4. Probabilistic Union-Bound Success Step (`qAdicLiftProb_succProb_ge`) -/

section ProbabilisticSuccess

variable {n : ℕ}

/-- Round-`i` correctness invariant for `qAdicLiftProb`: the state carries exact `q^i`, a target
vector `t_i = M *ᵥ c_i + e₀ / q^i`, and lower digits satisfying `q^i * c_i + acc = c₀`. -/
private def GoodLiftState (q : ℕ) (MR : Matrix (Fin n) (Fin n) ℝ) (c₀ : Fin n → ℤ)
    (e₀ : Fin n → ℝ) (i : ℕ) (st : QAdicLiftState) : Prop :=
  ∃ c : Fin n → ℤ,
    st.qPow = q ^ i ∧
    st.target.length = n ∧
    st.acc.length = n ∧
    (∀ j : Fin n, (q : ℤ) ^ i * c j + st.acc.getD j.val 0 = c₀ j) ∧
    (∀ r : Fin n, (st.target.getD r.val 0 : ℝ) =
      (MR *ᵥ fun j => (c j : ℝ)) r + e₀ r / (q : ℝ) ^ i)

private theorem map_ratCast_inv_mul {M : Matrix (Fin n) (Fin n) ℚ} (hM : M.det ≠ 0) :
    M⁻¹.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ) = 1 := by
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  ext i j
  have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hmul i) j)
  by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h

private theorem map_ratCast_inv {M : Matrix (Fin n) (Fin n) ℚ} (hM : M.det ≠ 0) :
    M⁻¹.map (Rat.cast : ℚ → ℝ) = (M.map (Rat.cast : ℚ → ℝ))⁻¹ :=
  (Matrix.inv_eq_left_inv (map_ratCast_inv_mul hM)).symm

private theorem ratSolve_ofMatrix_eq_inv_mulVec (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.det ≠ 0) (rhs : List ℚ) (j : Fin n) :
    ((ratSolve ⟨RowTable.ofMatrix M, rhs⟩).solution.getD []).getD j.val 0 =
      (M⁻¹ *ᵥ fun r : Fin n => rhs.getD r.val 0) j := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hto : (RowTable.ofMatrix M).toMatrix = M := RowTable.toMatrix_ofMatrix M
  have hspec := ratSolve_spec ⟨RowTable.ofMatrix M, rhs⟩
  dsimp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] at hspec
  have hcons : ∃ x : Fin n → ℚ, M *ᵥ x = fun r : Fin n => rhs.getD r.val 0 :=
    ⟨M⁻¹ *ᵥ _, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]⟩
  obtain ⟨sol, hsol⟩ := Option.ne_none_iff_exists'.mp fun hnone =>
    (hspec.2.mp hnone) (by rwa [hto])
  have hmul : M *ᵥ (fun j : Fin n => sol.getD j.val 0) = fun i : Fin n => rhs.getD i.val 0 := by
    rw [← hto]
    exact (hspec.1 sol hsol).2
  rw [hsol, Option.getD_some]
  have h := congrFun (congrArg (M⁻¹ *ᵥ ·) hmul) j
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec] at h

private theorem probComp_bind_pure_toOuterMeasure_le {α β : Type} (p : ProbComp α)
    (f : α → β) {A : Set α} {B : Set β} (hsub : ∀ a ∈ A, f a ∈ B) :
    ((ProbComp.eval (p >>= fun a => pure (f a))).toOuterMeasure Bᶜ).toReal ≤
      ((ProbComp.eval p).toOuterMeasure Aᶜ).toReal := by
  have hmap : ProbComp.eval (p >>= fun a => pure (f a)) = (ProbComp.eval p).map f := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [hmap, PMF.toOuterMeasure_map_apply]
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun a hfa ha => hfa (hsub a ha))

private theorem goodLiftState_step_of_oracle {q i : ℕ} (hq : 0 < q)
    (M : Matrix (Fin n) (Fin n) ℚ) (rounds : ℕ) (t₀ : List ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ)
    {st : QAdicLiftState} {c : Fin n → ℤ}
    (hqPow : st.qPow = q ^ i)
    (hrec : ∀ j : Fin n, (q : ℤ) ^ i * c j + st.acc.getD j.val 0 = c₀ j)
    (htarg : ∀ r : Fin n, (st.target.getD r.val 0 : ℝ) =
      ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (c j : ℝ)) r + e₀ r / (q : ℝ) ^ i)
    {raw : List ℤ} (hraw : ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c j : ZMod q)) :
    GoodLiftState q (M.map (Rat.cast : ℚ → ℝ)) c₀ e₀ (i + 1)
      (qAdicLiftAdvance ⟨q, rounds, RowTable.ofMatrix M, t₀⟩ st raw) := by
  have hq0 : q ≠ 0 := hq.ne'
  let s : Fin n → ℤ := fun j => raw.getD j.val 0 % (q : ℤ)
  have hs_zmod : ∀ j : Fin n, (s j : ZMod q) = (c j : ZMod q) := fun j =>
    (ZMod.intCast_mod (raw.getD j.val 0) q).trans (hraw j)
  have hs_toNat : ∀ j : Fin n, ((raw.getD j.val 0 % (q : ℤ)).toNat : ℤ) = s j := fun j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hq0))
  refine ⟨fun j => (c j - s j) / (q : ℤ), by simp [qAdicLiftAdvance, hq0, hqPow, pow_succ],
    by simp [qAdicLiftAdvance, hq0], by simp [qAdicLiftAdvance, hq0], fun j => ?_, fun r => ?_⟩
  · simp only [qAdicLiftAdvance, RowTable.numCols_ofMatrix, hq0, ↓reduceIte, hqPow]
    rw [List.getD_map_range _ 0 j.isLt, List.getD_map_range _ 0 j.isLt, hs_toNat j]
    have hstepZ := int_mul_ediv_add_eq_of_zmod_eq (hs_zmod j)
    have hrecj := hrec j
    push_cast [pow_succ]
    linear_combination (q : ℤ) ^ i * hstepZ + hrecj
  · simp only [qAdicLiftAdvance, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix,
      hq0, ↓reduceIte]
    rw [List.getD_map_range _ 0 r.isLt, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, htarg r,
      ratTableMulVec_ofMatrix_getD M _ r]
    have hbs : ((M *ᵥ fun j : Fin n =>
          (((List.range n).map fun c => ((raw.getD c 0 % (q : ℤ)).toNat : ℤ)).map
            (Int.cast : ℤ → ℚ)).getD j.val 0) r : ℝ) =
        ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (s j : ℝ)) r := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [getD_map_intCast, List.getD_map_range _ 0 j.isLt, hs_toNat j, Rat.cast_intCast]
    rw [hbs]
    exact qAdicLift_target_step hq (M.map (Rat.cast : ℚ → ℝ)) c s e₀ hs_zmod r

private theorem qAdicLiftFinish_eq_of_good {q K : ℕ} (hq : 0 < q)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : M.det ≠ 0)
    (t₀ : List ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ)
    (hsmall : ∀ j : Fin n, |((M.map (Rat.cast : ℚ → ℝ))⁻¹ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2)
    {st : QAdicLiftState}
    (hgood : GoodLiftState q (M.map (Rat.cast : ℚ → ℝ)) c₀ e₀ K st) :
    qAdicLiftFinish ⟨q, K, RowTable.ofMatrix M, t₀⟩ st = List.ofFn c₀ := by
  obtain ⟨cK, hqPow, -, -, hrec, htarg⟩ := hgood
  have hqpos : (0 : ℝ) < (q : ℝ) ^ K := pow_pos (Nat.cast_pos.mpr hq) K
  have hMinvR : (M.map (Rat.cast : ℚ → ℝ))⁻¹ * M.map (Rat.cast : ℚ → ℝ) = 1 :=
    map_ratCast_inv hM ▸ map_ratCast_inv_mul hM
  have hround : ∀ j : Fin n,
      round (((ratSolve ⟨RowTable.ofMatrix M, st.target⟩).solution.getD []).getD j.val 0) =
        cK j := fun j => by
    apply round_rat_eq_of_cast_abs_sub_lt_half
    have hmulR : (((ratSolve ⟨RowTable.ofMatrix M, st.target⟩).solution.getD []).getD j.val 0 : ℝ) =
        ((M.map (Rat.cast : ℚ → ℝ))⁻¹ *ᵥ fun r => (st.target.getD r.val 0 : ℝ)) j := by
      rw [ratSolve_ofMatrix_eq_inv_mulVec M hM st.target j, ← map_ratCast_inv hM]
      simp [Matrix.mulVec, dotProduct]
    have ht_fun : (fun r : Fin n => (st.target.getD r.val 0 : ℝ)) =
        M.map (Rat.cast : ℚ → ℝ) *ᵥ (fun i => (cK i : ℝ)) + ((q : ℝ) ^ K)⁻¹ • e₀ :=
      funext fun r => by rw [htarg r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hmulR, ht_fun, Matrix.mulVec_add, Matrix.mulVec_mulVec, hMinvR, Matrix.one_mulVec,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
      inv_mul_eq_div, abs_div, abs_of_pos hqpos]
    exact hsmall j
  apply List.ext_getElem (by simp [qAdicLiftFinish])
  intro j hj _
  have hj' : j < n := by simpa [qAdicLiftFinish] using hj
  simp only [qAdicLiftFinish, RowTable.numCols_ofMatrix, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, hqPow, hround ⟨j, hj'⟩]
  simpa using hrec ⟨j, hj'⟩

/-- Finite-round probabilistic union-bound success step toward `#1213` (after `[Regev2009]`; not a
standalone formalization of the cited BDD reduction, since the round count `K` is caller-supplied
in unary and the final coordinate-error smallness `hsmall` is an explicit premise): let
`M ∈ ℚ^{n × n}` satisfy `M.det ≠ 0`, `q > 0`, and let target `t₀ : Fin n → ℚ` satisfy
`(t₀ : ℝⁿ) = M *ᵥ c₀ + e₀` with `‖e₀‖ ≤ d` and `|(M⁻¹ *ᵥ e₀) j| / q^K < 1 / 2` for every `j`. If
the mod-`q` oracle `O` succeeds with probability at least `1 - δ` on every rational target `t'`
within Euclidean distance `d` of `M *ᵥ c'`, then `qAdicLiftProb O` recovers `List.ofFn c₀` exactly
with probability at least `1 - K * δ`. -/
theorem qAdicLiftProb_succProb_ge {q K : ℕ} (hq : 0 < q)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : M.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ)
    {d δ : ℝ} (he₀_norm : ‖WithLp.toLp 2 e₀‖ ≤ d)
    (ht₀ : ∀ r : Fin n, (t₀ r : ℝ) = ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (c₀ j : ℝ)) r + e₀ r)
    (hsmall : ∀ j : Fin n, |((M.map (Rat.cast : ℚ → ℝ))⁻¹ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2)
    (O : List ℚ → ProbComp (List ℤ))
    (hO : ∀ (t' : Fin n → ℚ) (c' : Fin n → ℤ),
      ‖WithLp.toLp 2 (fun r => (t' r : ℝ)) -
        WithLp.toLp 2 ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ fun j => (c' j : ℝ))‖ ≤ d →
      1 - δ ≤ ((ProbComp.eval (O (List.ofFn t'))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal) :
    let inp : QAdicLiftInput := ⟨q, K, RowTable.ofMatrix M, List.ofFn t₀⟩
    1 - (K : ℝ) * δ ≤
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal := by
  intro inp
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map (Rat.cast : ℚ → ℝ)
  have hdist (i : ℕ) (t' : Fin n → ℚ) (c : Fin n → ℤ)
      (ht' : ∀ r : Fin n, (t' r : ℝ) = (MR *ᵥ fun j => (c j : ℝ)) r + e₀ r / (q : ℝ) ^ i) :
      ‖WithLp.toLp 2 (fun r => (t' r : ℝ)) - WithLp.toLp 2 (MR *ᵥ fun j => (c j : ℝ))‖ ≤ d := by
    have hsub : WithLp.toLp 2 (fun r => (t' r : ℝ)) -
        WithLp.toLp 2 (MR *ᵥ fun j => (c j : ℝ)) = ((q : ℝ) ^ i)⁻¹ • WithLp.toLp 2 e₀ := by
      ext r
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ht' r, add_sub_cancel_left,
        div_eq_inv_mul]
    rw [hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hq) i)), inv_mul_eq_div]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast hq))).trans he₀_norm
  have hδ : 0 ≤ δ := by
    have hle1 := (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one (ProbComp.eval (O (List.ofFn t₀)))
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c₀ j : ZMod q)})).trans_eq
      ENNReal.toReal_one
    linarith [hO t₀ c₀ (hdist 0 t₀ c₀ (by simpa using ht₀))]
  have hinit : GoodLiftState q MR c₀ e₀ 0 (qAdicLiftInit inp) :=
    ⟨c₀, rfl, by simp [qAdicLiftInit, inp], by simp [qAdicLiftInit, inp],
      fun j => by simp [qAdicLiftInit, inp, j.isLt],
      fun r => by simp [qAdicLiftInit, inp, r.isLt, ht₀ r, MR]⟩
  have hstep : ∀ i < K, ∀ st, GoodLiftState q MR c₀ e₀ i st →
      ((ProbComp.eval (qAdicLiftStep O inp st)).toOuterMeasure
        {next | ¬ GoodLiftState q MR c₀ e₀ (i + 1) next}).toReal ≤ δ := by
    intro i _ st ⟨c, hqPow, htLen, _, hrec, htarg⟩
    let t' : Fin n → ℚ := fun r => st.target.getD r.val 0
    let GoodRaw : Set (List ℤ) :=
      {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c j : ZMod q)}
    refine (probComp_bind_pure_toOuterMeasure_le (O st.target) (qAdicLiftAdvance inp st)
      (A := GoodRaw) (B := {next | GoodLiftState q MR c₀ e₀ (i + 1) next})
      fun raw hgood => goodLiftState_step_of_oracle hq M K (List.ofFn t₀) c₀ e₀ hqPow hrec htarg
        hgood).trans ?_
    rw [← List.ofFn_getD_eq_of_length 0 htLen]
    linarith [hO t' c (hdist i t' c htarg),
      Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (ProbComp.eval (O (List.ofFn t'))) GoodRaw]
  unfold qAdicLiftProb
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (ProbComp.eval (OracleComp.iterate K (qAdicLiftStep O inp) (qAdicLiftInit inp) >>=
        fun final => pure (qAdicLiftFinish inp final))) {List.ofFn c₀},
    (probComp_bind_pure_toOuterMeasure_le
      (OracleComp.iterate K (qAdicLiftStep O inp) (qAdicLiftInit inp)) (qAdicLiftFinish inp)
      (A := {st | GoodLiftState q MR c₀ e₀ K st}) (B := {List.ofFn c₀})
      fun st hgood => qAdicLiftFinish_eq_of_good hq M hM (List.ofFn t₀) c₀ e₀ hsmall hgood).trans
      (ProbComp.iterate_failure_toReal_le_mul K (qAdicLiftStep O inp)
        (qAdicLiftInit inp) (GoodLiftState q MR c₀ e₀) hinit hδ hstep)]

private theorem matQ_det_ne_zero {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  have hdet : (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := by
    simpa using ((Int.castRingHom ℚ).map_det B).symm
  rw [hdet]
  exact Int.cast_ne_zero.mpr hB

private theorem map_ratCast_matQ (B : Matrix (Fin n) (Fin n) ℤ) :
    (B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = matR B := by
  ext i j
  simp [matR]

/-- Primal-lattice specialization of the finite-round step `qAdicLiftProb_succProb_ge` for
`intLattice B` (step toward `#1213`). -/
theorem qAdicLiftProb_succProb_ge_primal {q K : ℕ} (hq : 0 < q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ)
    {d δ : ℝ} (he₀_norm : ‖WithLp.toLp 2 e₀‖ ≤ d)
    (ht₀ : ∀ r : Fin n, (t₀ r : ℝ) = (matR B *ᵥ fun j => (c₀ j : ℝ)) r + e₀ r)
    (hsmall : ∀ j : Fin n, |((matR B)⁻¹ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2)
    (O : List ℚ → ProbComp (List ℤ))
    (hO : ∀ (t' : Fin n → ℚ) (c' : Fin n → ℤ),
      ‖WithLp.toLp 2 (fun r => (t' r : ℝ)) - toVecℤ (B *ᵥ c')‖ ≤ d →
      1 - δ ≤ ((ProbComp.eval (O (List.ofFn t'))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal) :
    let inp : QAdicLiftInput := ⟨q, K, RowTable.ofMatrix (B.map Int.cast), List.ofFn t₀⟩
    1 - (K : ℝ) * δ ≤
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal := by
  intro inp
  have hMR : (B.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = matR B := map_ratCast_matQ B
  refine qAdicLiftProb_succProb_ge hq (B.map Int.cast) (matQ_det_ne_zero hB) t₀ c₀ e₀ he₀_norm
    (by simpa only [hMR] using ht₀) (by simpa only [hMR] using hsmall) O ?_
  intro t' c' hdist
  apply hO t' c'
  simpa only [hMR, ← ofLp_toVecℤ_mulVec B c'] using hdist

/-- Dual-lattice specialization of the finite-round step `qAdicLiftProb_succProb_ge` for
`(intLattice B)*`, using dual basis `M = (B⁻¹)ᵀ` (step toward `#1213`). -/
theorem qAdicLiftProb_succProb_ge_dual {q K : ℕ} (hq : 0 < q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ)
    {d δ : ℝ} (he₀_norm : ‖WithLp.toLp 2 e₀‖ ≤ d)
    (ht₀ : ∀ r : Fin n, (t₀ r : ℝ) = ((matR B)⁻¹ᵀ *ᵥ fun j => (c₀ j : ℝ)) r + e₀ r)
    (hsmall : ∀ j : Fin n, |((matR B)ᵀ *ᵥ e₀) j| / (q : ℝ) ^ K < 1 / 2)
    (O : List ℚ → ProbComp (List ℤ))
    (hO : ∀ (t' : Fin n → ℚ) (c' : Fin n → ℤ),
      ‖WithLp.toLp 2 (fun r => (t' r : ℝ)) -
        WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c' j : ℝ))‖ ≤ d →
      1 - δ ≤ ((ProbComp.eval (O (List.ofFn t'))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal) :
    let inp : QAdicLiftInput := ⟨q, K, RowTable.ofMatrix (B.map Int.cast)⁻¹ᵀ, List.ofFn t₀⟩
    1 - (K : ℝ) * δ ≤
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal := by
  intro inp
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map Int.cast
  have hBQ : BQ.det ≠ 0 := matQ_det_ne_zero hB
  have hMdet : BQ⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact (isUnit_iff_ne_zero.mpr hBQ).ringInverse.ne_zero
  have hMR : BQ⁻¹ᵀ.map (Rat.cast : ℚ → ℝ) = (matR B)⁻¹ᵀ := by
    ext i j
    have h := congrFun (congrFun (map_ratCast_inv hBQ) j) i
    simpa [BQ, Matrix.transpose_apply, map_ratCast_matQ B] using h
  have hMRinv : ((matR B)⁻¹ᵀ)⁻¹ = (matR B)ᵀ :=
    Matrix.inv_eq_left_inv (by rw [← Matrix.transpose_mul, matR_inv_mul hB, Matrix.transpose_one])
  exact qAdicLiftProb_succProb_ge hq BQ⁻¹ᵀ hMdet t₀ c₀ e₀ he₀_norm
    (by simpa only [hMR] using ht₀) (by simpa only [hMR, hMRinv] using hsmall) O
    (by simpa only [hMR] using hO)

end ProbabilisticSuccess

/-! ### 5. Concrete Kernel-Checked Verification Examples (`q = 2` with `c₀ = -1` and `q = 5`) -/

/-- Exact primal recovery at `q = 2` with negative coordinate `c₀ = ![-1, 3]` and skewed basis
`B = !![1, 3; 0, 1]`, where `|(B⁻¹ *ᵥ e₀) 0| = 7/8 ≥ 1/2` (so `K = 0` direct rounding fails and
lifting rounds genuinely shrink the error), exercising both `qAdicLiftProb` (via
`qAdicLiftProb_succProb_ge_primal` on a deterministic rounding oracle) and
`qAdicLift_exact_primal`. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 3; 0, 1]
    let c₀ : Fin 2 → ℤ := ![-1, 3]
    let t₀ : Fin 2 → ℚ := ![65 / 8, 11 / 4]
    let e₀ : Fin 2 → ℝ := ![1 / 8, -(1 / 4)]
    let O : List ℚ → ProbComp (List ℤ) := fun t =>
      pure [round (t.getD 0 0) - 3 * round (t.getD 1 0), round (t.getD 1 0)]
    let inp : QAdicLiftInput := ⟨2, 2, RowTable.ofMatrix (B.map Int.cast), List.ofFn t₀⟩
    1 / 2 ≤ |((matR B)⁻¹ *ᵥ e₀) 0| ∧
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {[-1, 3]}).toReal = 1 ∧
      qAdicLiftReconstruct 2 2 (matR B) (matR B *ᵥ (fun j => (c₀ j : ℝ)) + e₀)
        (fun _ _ => (1 : ℤ)) = c₀ := by
  intro B c₀ t₀ e₀ O inp
  have hB : B.det ≠ 0 := by decide
  have hBinv : (matR B)⁻¹ = !![(1 : ℝ), -3; 0, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, matR, Matrix.mul_apply]
  have hnorm : ‖WithLp.toLp 2 e₀‖ ≤ (1 / 3 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp [e₀, Fin.sum_univ_two]
    norm_num
  have hsmall : ∀ j : Fin 2, |((matR B)⁻¹ *ᵥ e₀) j| / (2 : ℝ) ^ 2 < 1 / 2 := fun j => by
    rw [hBinv]
    fin_cases j <;> simp [e₀, Matrix.mulVec, dotProduct] <;> norm_num
  have hprob_ge : (1 : ℝ) ≤
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal := by
    have hprob := qAdicLiftProb_succProb_ge_primal (q := 2) (K := 2) (d := 1 / 3) (δ := 0)
      (by decide) B hB t₀ c₀ e₀ hnorm
      (fun r => by
        fin_cases r <;> simp [B, matR, t₀, c₀, e₀, Matrix.mulVec, dotProduct] <;> norm_num)
      hsmall O fun t' c' hdist => by
        have hcoord : ∀ i : Fin 2, |(t' i : ℝ) - ((B *ᵥ c') i : ℝ)| < 1 / 2 := fun i =>
          (lt_of_le_of_lt ((PiLp.norm_apply_le _ i).trans hdist) (by norm_num))
        have hr0 : round (t' 0) = c' 0 + 3 * c' 1 := by
          simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            round_rat_eq_of_cast_abs_sub_lt_half (t' 0) ((B *ᵥ c') 0) (hcoord 0)
        have hr1 : round (t' 1) = c' 1 := by
          simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            round_rat_eq_of_cast_abs_sub_lt_half (t' 1) ((B *ᵥ c') 1) (hcoord 1)
        simp [O, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, hr0, hr1]
    simpa only [mul_zero, sub_zero] using hprob
  have hprob_le :
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
  refine ⟨?_, ?_, ?_⟩
  · rw [hBinv]
    simp [e₀, Matrix.mulVec, dotProduct]
    norm_num
  · have hlist : List.ofFn c₀ = [-1, 3] := by decide
    rw [← hlist]
    exact le_antisymm hprob_le hprob_ge
  · exact (qAdicLift_exact_primal (q := 2) (K := 2) (by decide) hB c₀ e₀ (fun _ _ => (1 : ℤ))
      (fun i hi j => by interval_cases i <;> fin_cases j <;> decide) hsmall).1

/-- Exact dual-lattice recovery at `q = 5` for the non-unimodular basis `B = !![2, 3; 0, 3]`
(`det B = 6`), where `|((matR B)ᵀ *ᵥ e₀) 1| = 11/20 ≥ 1/2` (so `K = 0` rounding fails and lifting
rounds shrink the error), lifting `c₀ = ![-7, 11]` via both `qAdicLiftProb` (via
`qAdicLiftProb_succProb_ge_dual` on a deterministic nearest-plane oracle) and
`qAdicLift_exact_dual`. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 0, 3]
    let c₀ : Fin 2 → ℤ := ![-7, 11]
    let t₀ : Fin 2 → ℚ := ![-(41 / 12), 436 / 60]
    let e₀ : Fin 2 → ℝ := ![1 / 12, 1 / 10]
    let O : List ℚ → ProbComp (List ℤ) := fun t =>
      let c0 := round (2 * t.getD 0 0)
      let c1 := round (3 * t.getD 1 0 + (3 / 2 : ℚ) * (c0 : ℚ))
      pure [c0, c1]
    let inp : QAdicLiftInput := ⟨5, 2, RowTable.ofMatrix (B.map Int.cast)⁻¹ᵀ, List.ofFn t₀⟩
    1 / 2 ≤ |((matR B)ᵀ *ᵥ e₀) 1| ∧
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {[-7, 11]}).toReal = 1 ∧
      qAdicLiftReconstruct 5 2 (matR B)⁻¹ᵀ ((matR B)⁻¹ᵀ *ᵥ (fun j => (c₀ j : ℝ)) + e₀)
        (fun i => if i = 0 then ![3, 1] else ![3, 2]) = c₀ := by
  intro B c₀ t₀ e₀ O inp
  have hB : B.det ≠ 0 := by decide
  have hM : (matR B)⁻¹ᵀ = !![(1 / 2 : ℝ), 0; -(1 / 2), 1 / 3] := by
    have hinv : (matR B)⁻¹ = !![(1 / 2 : ℝ), -(1 / 2); 0, 1 / 3] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, matR, Matrix.mul_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hinv]
  have hnorm : ‖WithLp.toLp 2 e₀‖ ≤ (1 / 7 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp [e₀, Fin.sum_univ_two]
    norm_num
  have hsmall : ∀ j : Fin 2, |((matR B)ᵀ *ᵥ e₀) j| / (5 : ℝ) ^ 2 < 1 / 2 := fun j => by
    fin_cases j <;> simp [B, matR, e₀, Matrix.mulVec, dotProduct] <;> norm_num
  have hprob_ge : (1 : ℝ) ≤
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal := by
    have hprob := qAdicLiftProb_succProb_ge_dual (q := 5) (K := 2) (d := 1 / 7) (δ := 0)
      (by decide) B hB t₀ c₀ e₀ hnorm
      (fun r => by
        rw [hM]
        fin_cases r <;> simp [t₀, c₀, e₀, Matrix.mulVec, dotProduct] <;> norm_num)
      hsmall O fun t' c' hdist => by
        have h0 : |(t' 0 : ℝ) - (c' 0 : ℝ) / 2| ≤ 1 / 7 := by
          have := (PiLp.norm_apply_le _ (0 : Fin 2)).trans hdist
          simpa [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul] using this
        have h1 : |(t' 1 : ℝ) - (-(c' 0 : ℝ) / 2 + (c' 1 : ℝ) / 3)| ≤ 1 / 7 := by
          have := (PiLp.norm_apply_le _ (1 : Fin 2)).trans hdist
          simpa [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul] using this
        have hr0 : round (2 * t' 0) = c' 0 := by
          apply round_rat_eq_of_cast_abs_sub_lt_half
          rw [Rat.cast_mul, Rat.cast_ofNat]
          have h := abs_le.mp h0
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hr1 : round (3 * t' 1 + (3 / 2 : ℚ) * (c' 0 : ℚ)) = c' 1 := by
          apply round_rat_eq_of_cast_abs_sub_lt_half
          push_cast
          have h := abs_le.mp h1
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        simp [O, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, hr0, hr1]
    simpa only [mul_zero, sub_zero] using hprob
  have hprob_le :
      ((ProbComp.eval (qAdicLiftProb O inp)).toOuterMeasure {List.ofFn c₀}).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
  refine ⟨?_, ?_, ?_⟩
  · simp [B, matR, e₀, Matrix.mulVec, dotProduct]
    norm_num
  · have hlist : List.ofFn c₀ = [-7, 11] := by decide
    rw [← hlist]
    exact le_antisymm hprob_le hprob_ge
  · exact (qAdicLift_exact_dual (q := 5) (K := 2) (by decide) hB c₀ e₀
      (fun i => if i = 0 then ![3, 1] else ![3, 2])
      (fun i hi j => by interval_cases i <;> fin_cases j <;> decide) hsmall).1

end Cslib.Crypto
