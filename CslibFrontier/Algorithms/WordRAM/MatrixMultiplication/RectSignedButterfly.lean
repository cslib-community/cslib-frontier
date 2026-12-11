/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.RectangularMM
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.Fits
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed-integer rectangular matrix multiplication butterfly on `Cslib.WordRAM`

Compiles the elementary `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` rectangular matrix multiplication tensor from
`CslibFrontier.Foundations.LinearAlgebra.Tensor.RectangularMM` into a deterministic
(`Code.IsRandFree`), width-oblivious (`¬Code.ReadsWidth`), caller-safe `Basis.standard`
`Cslib.WordRAM` subroutine computing the full `N × N` signed-integer product of an `N × D` matrix
and a `D × N` matrix in `O(N ^ 2 * (log₂ N + 1) ^ 2)` instructions whenever
`D ≤ 4 ^ k` and `N ≤ rectMMBlockSize k`.

## Algebraic cancellation at `ε = 1`

Evaluating the `10`-term border-rank identity for `⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` at `ε = 1` produces a
pure `ℤ`-bilinear algorithm whose error tensor `Cslib.Tensor.baseError` vanishes whenever the output
coordinate is `Sum.inr ()` or both input coordinates are `Sum.inl`. Taking the `(10 * k)`-th
Kronecker power and restricting all three index tuples to exact `Sum.inr`-Hamming weight `k` forces
their `Sum.inr`-supports to coincide, annihilating `Cslib.Tensor.baseError` identically in pure `ℤ`
arithmetic without `ℤ[ε]` polynomial interpolation or Bini divisions
(`hammingShell_restrict_at_one_eq`).

## Main definitions

* `RectCallFrame`: caller frame and flat row-major pointer descriptor.
* `rectButterflyTime`, `rectButterflySpace`, `rectButterflyWidth`: explicit instruction, scratch,
  and physical word-width bounds.
* `HoldsRectArgs`: register precondition for calling `code`.
* `code`: deterministic, width-oblivious `Code Basis.standard 48` butterfly subroutine.
* `rectMMProgram`: standalone flat `Program Basis.standard 48` list-output driver.

## Main results

* `hammingShell_restrict_at_one_eq`: exact `ε = 1` Hamming-shell cancellation over `ℤ`.
* `isRandFree_code`, `not_readsWidth_code`: determinism and width-obliviousness of `code`.
* `exec_rectSignedButterfly`: caller-safe framed execution computing exact signed `Matrix.mul`.
* `rectButterflyTime_le_n_sq_log_sq`: explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` time bound.
* `executesList_rectMMProgram`: end-to-end `ExecutesList` certificate for `rectMMProgram`.

## References

* [D. Bini, *Relations between exact and approximate bilinear algorithms*][Bini1980]
* [P. Bürgisser, M. Clausen and M. A. Shokrollahi,
  *Algebraic Complexity Theory*][BurgisserClausenShokrollahi1997]
* [T. M. Chan and R. R. Williams, *Deterministic APSP, Orthogonal Vectors, and More: Quickly
  Derandomizing Razborov–Smolensky*][ChanWilliams2016]
* [A. Schönhage, *Partial and total matrix multiplication*][Schonhage1981]
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Tensor
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population population_zero population_succ population_le
   prefixCount prefixCount_zero prefixCount_succ prefixCount_le prefixCount_full)
open scoped Polynomial

/-- Caller frame and flat row-major pointer descriptor for `N × D` by `D × N` signed MM. -/
structure RectCallFrame where
  /-- Outer matrix dimension `N` (`≤ rectMMBlockSize level`). -/
  n : ℕ
  /-- Inner contraction dimension `D` (`≤ 4 ^ level`). -/
  d : ℕ
  /-- Recursive tensor level `k` (`10 * k` Kronecker butterfly stages). -/
  level : ℕ
  /-- Base memory address of the left `N × D` input matrix. -/
  leftPtr : ℕ
  /-- Base memory address of the right `D × N` input matrix. -/
  rightPtr : ℕ
  /-- Base memory address of the `N × N` output matrix. -/
  outPtr : ℕ
  /-- Base memory address of the scratch buffer region. -/
  scratchPtr : ℕ
  /-- Upper bound on absolute entries of the left input matrix. -/
  maxAbsLeft : ℕ
  /-- Upper bound on absolute entries of the right input matrix. -/
  maxAbsRight : ℕ
  deriving DecidableEq, Repr

/-- Exact instruction allowance for `10 * k` radix-`7→10` and `10→10` Kronecker stages. -/
@[expose] def rectButterflyTime (n k : ℕ) : ℕ :=
  1840 * (10 * k + 1) * 10 ^ (10 * k) + 64 * n ^ 2 + 256

/-- Contiguous scratch words required past `scratchPtr`. -/
@[expose] def rectButterflySpace (n k : ℕ) : ℕ :=
  4 * 10 ^ (10 * k) + 3 * n * (4 ^ k) + n ^ 2 + 64

/-- Physical word-width threshold covering addresses and `(7^L)^2 * 10^L` leaf growth. -/
@[expose] def rectButterflyWidth (f : RectCallFrame) : ℕ :=
  64 + 2 * Nat.clog 2
    (f.leftPtr + f.rightPtr + f.outPtr + f.scratchPtr + rectButterflySpace f.n f.level +
      7 ^ (20 * f.level) * 10 ^ (10 * f.level) * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) + 4)

/-! ### Exact `ε = 1` Hamming-shell cancellation over `ℤ` -/

private theorem baseError_eq_zero_of_isRight_out
    (a b : RectMMInput) (c : RectMMOutput) (hc : c.isRight = true) :
    baseError ℤ a b c = 0 := by
  cases c with
  | inl _ => simp only [Sum.isRight_inl, Bool.false_eq_true] at hc
  | inr u =>
      cases u
      cases a <;> cases b <;> rfl

private theorem baseError_eq_zero_of_isLeft_inputs
    (a b : RectMMInput) (c : RectMMOutput)
    (ha : a.isRight = false) (hb : b.isRight = false) :
    baseError ℤ a b c = 0 := by
  cases a with
  | inr _ => simp only [Sum.isRight_inr, Bool.true_eq_false] at ha
  | inl _ =>
      cases b with
      | inr _ => simp only [Sum.isRight_inr, Bool.true_eq_false] at hb
      | inl _ => cases c <;> rfl

private theorem rectMMBaseTensor_eq_zero_of_inr_out_inl_left
    (a b : RectMMInput) (c : RectMMOutput)
    (ha : a.isRight = false) (hc : c.isRight = true) :
    rectMMBaseTensor ℤ a b c = 0 := by
  cases a with
  | inr _ => simp only [Sum.isRight_inr, Bool.true_eq_false] at ha
  | inl _ =>
      cases c with
      | inl _ => simp only [Sum.isRight_inl, Bool.false_eq_true] at hc
      | inr u => cases u; cases b <;> rfl

private theorem rectMMBaseTensor_eq_zero_of_inr_out_inl_right
    (a b : RectMMInput) (c : RectMMOutput)
    (hb : b.isRight = false) (hc : c.isRight = true) :
    rectMMBaseTensor ℤ a b c = 0 := by
  cases b with
  | inr _ => simp only [Sum.isRight_inr, Bool.true_eq_false] at hb
  | inl _ =>
      cases c with
      | inl _ => simp only [Sum.isRight_inl, Bool.false_eq_true] at hc
      | inr u => cases u; cases a <;> rfl

/-- Exact `ε = 1` Hamming-shell cancellation: restricting `u, v, w` to `Sum.inr`-weight `k`
annihilates `baseError ℤ` identically and recovers all `choose (10 * k) k` copies of
`mm (3 ^ (9 * k)) (4 ^ k) (3 ^ (9 * k))`. -/
theorem hammingShell_restrict_at_one_eq (k : ℕ)
    (u v : Fin (10 * k) → RectMMInput) (w : Fin (10 * k) → RectMMOutput)
    (hu : (Finset.univ.filter fun ℓ => (u ℓ).isRight).card = k)
    (hv : (Finset.univ.filter fun ℓ => (v ℓ).isRight).card = k)
    (hw : (Finset.univ.filter fun ℓ => (w ℓ).isRight).card = k) :
    (∏ ℓ : Fin (10 * k),
      ((rectMMBaseTensor ℤ (u ℓ) (v ℓ) (w ℓ)) +
        (Polynomial.eval 1 (baseError ℤ (u ℓ) (v ℓ) (w ℓ))))) =
      ∏ ℓ : Fin (10 * k), rectMMBaseTensor ℤ (u ℓ) (v ℓ) (w ℓ) := by
  set Su := Finset.univ.filter fun ℓ : Fin (10 * k) => (u ℓ).isRight
  set Sv := Finset.univ.filter fun ℓ : Fin (10 * k) => (v ℓ).isRight
  set Sw := Finset.univ.filter fun ℓ : Fin (10 * k) => (w ℓ).isRight
  by_cases hsub : Sw ⊆ Su ∧ Sw ⊆ Sv
  · have hSu : Sw = Su := Finset.eq_of_subset_of_card_le hsub.1 (by omega)
    have hSv : Sw = Sv := Finset.eq_of_subset_of_card_le hsub.2 (by omega)
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    by_cases hℓ : (w ℓ).isRight = true
    · rw [baseError_eq_zero_of_isRight_out _ _ _ hℓ, Polynomial.eval_zero, add_zero]
    · have hnotW : ℓ ∉ Sw := by
        intro hm
        exact hℓ (Finset.mem_filter.mp hm).2
      have hnotU : ℓ ∉ Su := hSu ▸ hnotW
      have hnotV : ℓ ∉ Sv := hSv ▸ hnotW
      have huF : (u ℓ).isRight = false := by
        cases h : (u ℓ).isRight
        · rfl
        · exfalso; exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
      have hvF : (v ℓ).isRight = false := by
        cases h : (v ℓ).isRight
        · rfl
        · exfalso; exact hnotV (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
      rw [baseError_eq_zero_of_isLeft_inputs _ _ _ huF hvF,
        Polynomial.eval_zero, add_zero]
  · have hzero : ∃ ℓ : Fin (10 * k),
        rectMMBaseTensor ℤ (u ℓ) (v ℓ) (w ℓ) = 0 ∧
        baseError ℤ (u ℓ) (v ℓ) (w ℓ) = 0 := by
      by_cases h1 : Sw ⊆ Su
      · have h2 : ¬ Sw ⊆ Sv := fun h => hsub ⟨h1, h⟩
        obtain ⟨ℓ, hℓW, hℓV⟩ := Finset.not_subset.mp h2
        have hwT : (w ℓ).isRight = true := (Finset.mem_filter.mp hℓW).2
        have hvF : (v ℓ).isRight = false := by
          cases h : (v ℓ).isRight
          · rfl
          · exfalso; exact hℓV (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
        exact ⟨ℓ, rectMMBaseTensor_eq_zero_of_inr_out_inl_right _ _ _ hvF hwT,
          baseError_eq_zero_of_isRight_out _ _ _ hwT⟩
      · obtain ⟨ℓ, hℓW, hℓU⟩ := Finset.not_subset.mp h1
        have hwT : (w ℓ).isRight = true := (Finset.mem_filter.mp hℓW).2
        have huF : (u ℓ).isRight = false := by
          cases h : (u ℓ).isRight
          · rfl
          · exfalso; exact hℓU (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h⟩)
        exact ⟨ℓ, rectMMBaseTensor_eq_zero_of_inr_out_inl_left _ _ _ huF hwT,
          baseError_eq_zero_of_isRight_out _ _ _ hwT⟩
    obtain ⟨ℓ, ht, he⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by rw [ht, he, Polynomial.eval_zero, add_zero]),
      Finset.prod_eq_zero (Finset.mem_univ ℓ) ht]

/-! ### Pure `ℤ`-bilinear butterfly model -/

private def inputOfDigit (d : Fin 7) : RectMMInput :=
  match d.val with
  | 0 => Sum.inl ⟨0, by decide⟩
  | 1 => Sum.inl ⟨1, by decide⟩
  | 2 => Sum.inl ⟨2, by decide⟩
  | 3 => Sum.inr (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 4 => Sum.inr (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 5 => Sum.inr (⟨1, by decide⟩, ⟨0, by decide⟩)
  | _ => Sum.inr (⟨1, by decide⟩, ⟨1, by decide⟩)

private def outputOfDigit (d : Fin 10) : RectMMOutput :=
  match d.val with
  | 0 => Sum.inl (⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1 => Sum.inl (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2 => Sum.inl (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 3 => Sum.inl (⟨1, by decide⟩, ⟨0, by decide⟩)
  | 4 => Sum.inl (⟨1, by decide⟩, ⟨1, by decide⟩)
  | 5 => Sum.inl (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 6 => Sum.inl (⟨2, by decide⟩, ⟨0, by decide⟩)
  | 7 => Sum.inl (⟨2, by decide⟩, ⟨1, by decide⟩)
  | 8 => Sum.inl (⟨2, by decide⟩, ⟨2, by decide⟩)
  | _ => Sum.inr ()

private def baseLeftVal (t : Fin 10) (d : Fin 7) : ℤ :=
  match t.val, d.val with
  | 0, 0 | 0, 3 => 1
  | 1, 0 | 1, 4 => 1
  | 2, 0 => 1
  | 3, 1 | 3, 5 => 1
  | 4, 1 | 4, 6 => 1
  | 5, 1 => 1
  | 6, 2 => 1
  | 6, 3 | 6, 5 => -1
  | 7, 2 => 1
  | 7, 4 | 7, 6 => -1
  | 8, 2 => 1
  | 9, 0 | 9, 1 | 9, 2 => 1
  | _, _ => 0

private def baseRightVal (t : Fin 10) (d : Fin 7) : ℤ :=
  match t.val, d.val with
  | 0, 0 | 0, 3 => 1
  | 1, 1 | 1, 4 => 1
  | 2, 2 => 1
  | 2, 3 | 2, 4 => -1
  | 3, 0 | 3, 5 => 1
  | 4, 1 | 4, 6 => 1
  | 5, 2 => 1
  | 5, 5 | 5, 6 => -1
  | 6, 0 => 1
  | 7, 1 => 1
  | 8, 2 => 1
  | 9, 0 | 9, 1 | 9, 2 => 1
  | _, _ => 0

private def baseOutVal (w t : Fin 10) : ℤ :=
  if w.val < 9 then
    if w = t then 1 else 0
  else
    if t.val < 9 then 1 else -1

private theorem eval_one_baseError (a b : Fin 7) (c : Fin 10) :
    Polynomial.eval 1
      (baseError ℤ (inputOfDigit a) (inputOfDigit b) (outputOfDigit c)) =
      match inputOfDigit a, inputOfDigit b, outputOfDigit c with
      | Sum.inl i', Sum.inr rs, Sum.inl (i, j) => if i' = i then vCoeff ℤ i j rs else 0
      | Sum.inr rs, Sum.inl j', Sum.inl (i, j) => if j' = j then uCoeff ℤ i j rs else 0
      | Sum.inr x, Sum.inr y, Sum.inl (i, j) => uCoeff ℤ i j x * vCoeff ℤ i j y
      | _, _, _ => 0 := by
  cases ha : inputOfDigit a <;> cases hb : inputOfDigit b <;> cases hc : outputOfDigit c <;>
    simp only [baseError, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, one_mul]
  · split_ifs <;> simp only [Polynomial.eval_C, Polynomial.eval_zero]
  · split_ifs <;> simp only [Polynomial.eval_C, Polynomial.eval_zero]

private theorem baseAtOne_sum_eq (a b : Fin 7) (c : Fin 10) :
    ∑ t : Fin 10, baseLeftVal t a * baseRightVal t b * baseOutVal c t =
      rectMMBaseTensor ℤ (inputOfDigit a) (inputOfDigit b) (outputOfDigit c) +
        Polynomial.eval 1
          (baseError ℤ (inputOfDigit a) (inputOfDigit b) (outputOfDigit c)) := by
  rw [eval_one_baseError]
  revert a b c
  decide

private theorem sum_fin7_eq (g : Fin 7 → ℤ) :
    ∑ d : Fin 7, g d =
      g ⟨0, by decide⟩ + (g ⟨1, by decide⟩ + (g ⟨2, by decide⟩ +
      (g ⟨3, by decide⟩ + (g ⟨4, by decide⟩ + (g ⟨5, by decide⟩ + g ⟨6, by decide⟩))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private theorem baseLeftStep_formula (v : Fin 7 → ℤ) (t : Fin 10) :
    ∑ d : Fin 7, baseLeftVal t d * v d =
      match t.val with
      | 0 => v ⟨0, by decide⟩ + v ⟨3, by decide⟩
      | 1 => v ⟨0, by decide⟩ + v ⟨4, by decide⟩
      | 2 => v ⟨0, by decide⟩
      | 3 => v ⟨1, by decide⟩ + v ⟨5, by decide⟩
      | 4 => v ⟨1, by decide⟩ + v ⟨6, by decide⟩
      | 5 => v ⟨1, by decide⟩
      | 6 => v ⟨2, by decide⟩ - v ⟨3, by decide⟩ - v ⟨5, by decide⟩
      | 7 => v ⟨2, by decide⟩ - v ⟨4, by decide⟩ - v ⟨6, by decide⟩
      | 8 => v ⟨2, by decide⟩
      | _ => v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩ := by
  rw [sum_fin7_eq]
  fin_cases t <;> simp only [baseLeftVal, zero_mul, one_mul, neg_mul, add_zero, zero_add] <;> ring

private theorem baseRightStep_formula (v : Fin 7 → ℤ) (t : Fin 10) :
    ∑ d : Fin 7, baseRightVal t d * v d =
      match t.val with
      | 0 => v ⟨0, by decide⟩ + v ⟨3, by decide⟩
      | 1 => v ⟨1, by decide⟩ + v ⟨4, by decide⟩
      | 2 => v ⟨2, by decide⟩ - v ⟨3, by decide⟩ - v ⟨4, by decide⟩
      | 3 => v ⟨0, by decide⟩ + v ⟨5, by decide⟩
      | 4 => v ⟨1, by decide⟩ + v ⟨6, by decide⟩
      | 5 => v ⟨2, by decide⟩ - v ⟨5, by decide⟩ - v ⟨6, by decide⟩
      | 6 => v ⟨0, by decide⟩
      | 7 => v ⟨1, by decide⟩
      | 8 => v ⟨2, by decide⟩
      | _ => v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩ := by
  rw [sum_fin7_eq]
  fin_cases t <;> simp only [baseRightVal, zero_mul, one_mul, neg_mul, add_zero, zero_add] <;> ring

private theorem baseOutStep_formula (v : Fin 10 → ℤ) (w : Fin 10) :
    ∑ t : Fin 10, baseOutVal w t * v t =
      if w.val < 9 then v w
      else
        ((((((((v ⟨0, by decide⟩ + v ⟨1, by decide⟩) + v ⟨2, by decide⟩) + v ⟨3, by decide⟩) +
          v ⟨4, by decide⟩) + v ⟨5, by decide⟩) + v ⟨6, by decide⟩) + v ⟨7, by decide⟩) +
          v ⟨8, by decide⟩) - v ⟨9, by decide⟩ := by
  have hsum :
      ∑ t : Fin 10, baseOutVal w t * v t =
        baseOutVal w ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
        (baseOutVal w ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
        (baseOutVal w ⟨2, by decide⟩ * v ⟨2, by decide⟩ +
        (baseOutVal w ⟨3, by decide⟩ * v ⟨3, by decide⟩ +
        (baseOutVal w ⟨4, by decide⟩ * v ⟨4, by decide⟩ +
        (baseOutVal w ⟨5, by decide⟩ * v ⟨5, by decide⟩ +
        (baseOutVal w ⟨6, by decide⟩ * v ⟨6, by decide⟩ +
        (baseOutVal w ⟨7, by decide⟩ * v ⟨7, by decide⟩ +
        (baseOutVal w ⟨8, by decide⟩ * v ⟨8, by decide⟩ +
        baseOutVal w ⟨9, by decide⟩ * v ⟨9, by decide⟩)))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hsum]
  by_cases hw9 : w.val < 9
  · fin_cases w
    all_goals
      simp only [baseOutVal, zero_mul, one_mul, add_zero, zero_add, ↓reduceIte,
        Nat.reduceLT, Fin.mk_eq_mk, Nat.reduceEqDiff] at hw9 ⊢
  · have hw9' : w = ⟨9, by decide⟩ := Fin.ext (show w.val = 9 by have := w.isLt; omega)
    subst hw9'
    simp only [baseOutVal, one_mul, neg_mul, ↓reduceIte, Nat.reduceLT]
    ring

/-! ### Bitmask popcount, subset ranking, and base-7 / base-10 digit coding -/

private theorem exists_of_lt_prefixCount {L k M c : ℕ} (hc : c < prefixCount L k M) :
    ∃ m < M, population L m = k ∧ prefixCount L k m = c := by
  induction M with
  | zero =>
      rw [prefixCount_zero] at hc
      omega
  | succ M ih =>
      rw [prefixCount_succ] at hc
      by_cases hlt : c < prefixCount L k M
      · obtain ⟨m, hm, hp, hr⟩ := ih hlt
        exact ⟨m, by omega, hp, hr⟩
      · split_ifs at hc with hp
        · exact ⟨M, by omega, hp, by omega⟩
        · omega

private structure Dec7 where
  wt : ℕ
  mask : ℕ
  bitPow : ℕ
  i0 : ℕ
  pow3 : ℕ
  q : ℕ
  pow4 : ℕ

private def dec7Step (st : Dec7) (dig : ℕ) : Dec7 :=
  if dig < 3 then
    { st with
      i0 := st.i0 + dig * st.pow3
      pow3 := st.pow3 * 3
      bitPow := st.bitPow * 2 }
  else
    { st with
      wt := st.wt + 1
      mask := st.mask + st.bitPow
      q := st.q + (dig - 3) * st.pow4
      pow4 := st.pow4 * 4
      bitPow := st.bitPow * 2 }

private def dec7Loop : ℕ → ℕ → Dec7 → Dec7
  | 0, _, st => st
  | r + 1, tmp, st => dec7Loop r (tmp / 7) (dec7Step st (tmp % 7))

private def decode7 (L idx : ℕ) : Dec7 :=
  dec7Loop L idx ⟨0, 0, 1, 0, 1, 0, 1⟩

private def encode7 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, m, i0, q =>
      if m % 2 = 0 then
        (i0 % 3) + 7 * encode7 L (m / 2) (i0 / 3) q
      else
        (3 + q % 4) + 7 * encode7 L (m / 2) i0 (q / 4)

private theorem dec7Loop_shift (r tmp : ℕ) (st : Dec7) :
    dec7Loop r tmp st =
      let d := decode7 r tmp
      ⟨st.wt + d.wt,
       st.mask + st.bitPow * d.mask,
       st.bitPow * d.bitPow,
       st.i0 + st.pow3 * d.i0,
       st.pow3 * d.pow3,
       st.q + st.pow4 * d.q,
       st.pow4 * d.pow4⟩ := by
  induction r generalizing tmp st with
  | zero =>
      simp only [dec7Loop, decode7, Nat.add_zero, Nat.mul_zero, Nat.mul_one]
  | succ r ih =>
      simp only [dec7Loop, decode7]
      rw [ih (tmp / 7) (dec7Step st (tmp % 7)),
        ih (tmp / 7) (dec7Step ⟨0, 0, 1, 0, 1, 0, 1⟩ (tmp % 7))]
      unfold dec7Step
      split_ifs <;>
        · simp only [Dec7.mk.injEq]
          refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem decode7_succ (L idx : ℕ) :
    decode7 (L + 1) idx =
      let d := decode7 L (idx / 7)
      if idx % 7 < 3 then
        ⟨d.wt, 2 * d.mask, 2 * d.bitPow, idx % 7 + 3 * d.i0, 3 * d.pow3, d.q, d.pow4⟩
      else
        ⟨1 + d.wt, 1 + 2 * d.mask, 2 * d.bitPow, d.i0, d.pow3,
          (idx % 7 - 3) + 4 * d.q, 4 * d.pow4⟩ := by
  change dec7Loop L (idx / 7) (dec7Step ⟨0, 0, 1, 0, 1, 0, 1⟩ (idx % 7)) = _
  rw [dec7Loop_shift]
  unfold dec7Step
  dsimp only
  split_ifs <;>
    simp only [Nat.zero_add, Nat.one_mul, Nat.mul_one]

private theorem decode7_props (L idx : ℕ) :
    let d := decode7 L idx
    d.wt = population L d.mask ∧
    d.mask < 2 ^ L ∧
    d.bitPow = 2 ^ L ∧
    d.pow3 = 3 ^ (L - d.wt) ∧
    d.i0 < d.pow3 ∧
    d.pow4 = 4 ^ d.wt ∧
    d.q < d.pow4 := by
  induction L generalizing idx with
  | zero =>
      simp only [decode7, dec7Loop, population_zero, Nat.pow_zero, Nat.sub_zero, Nat.zero_lt_one,
        and_self]
  | succ L ih =>
      have h := ih (idx / 7)
      simp only at h ⊢
      rw [decode7_succ]
      dsimp only
      set d := decode7 L (idx / 7)
      have hwt_le : d.wt ≤ L := by rw [h.1]; exact population_le L d.mask
      split_ifs with hlt <;> dsimp only
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [population_succ, show 2 * d.mask % 2 = 0 by omega,
            show 2 * d.mask / 2 = d.mask by omega, Nat.zero_add, h.1]
        · rw [Nat.pow_succ]; omega
        · rw [h.2.2.1, Nat.pow_succ]; ring
        · rw [h.2.2.2.1, show L + 1 - d.wt = (L - d.wt) + 1 by omega, Nat.pow_succ]; ring
        · have := h.2.2.2.2.1; omega
        · exact h.2.2.2.2.2.1
        · exact h.2.2.2.2.2.2
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [population_succ, show (1 + 2 * d.mask) % 2 = 1 by omega,
            show (1 + 2 * d.mask) / 2 = d.mask by omega, h.1]
        · rw [Nat.pow_succ]; omega
        · rw [h.2.2.1, Nat.pow_succ]; ring
        · rw [h.2.2.2.1, show L + 1 - (1 + d.wt) = L - d.wt by omega]
        · exact h.2.2.2.2.1
        · rw [h.2.2.2.2.2.1, show 1 + d.wt = d.wt + 1 by omega, Nat.pow_succ]; ring
        · have := h.2.2.2.2.2.2; have h7 : idx % 7 < 7 := Nat.mod_lt _ (by decide); omega

private theorem encode7_lt (L m i0 q : ℕ) : encode7 L m i0 q < 7 ^ L := by
  induction L generalizing m i0 q with
  | zero => simp only [encode7, Nat.pow_zero, Nat.zero_lt_one]
  | succ L ih =>
      simp only [encode7]
      split_ifs
      · have h1 := ih (m / 2) (i0 / 3) q
        have h2 : i0 % 3 < 3 := Nat.mod_lt _ (by decide)
        rw [Nat.pow_succ]; omega
      · have h1 := ih (m / 2) i0 (q / 4)
        have h2 : q % 4 < 4 := Nat.mod_lt _ (by decide)
        rw [Nat.pow_succ]; omega

private theorem encode7_decode7 (L idx : ℕ) (hidx : idx < 7 ^ L) :
    let d := decode7 L idx
    encode7 L d.mask d.i0 d.q = idx := by
  induction L generalizing idx with
  | zero =>
      simp only [Nat.pow_zero] at hidx
      simp only [encode7]; omega
  | succ L ih =>
      have hdiv : idx / 7 < 7 ^ L := by rw [Nat.pow_succ] at hidx; omega
      have hrec := ih (idx / 7) hdiv
      simp only at hrec ⊢
      rw [decode7_succ]
      set d := decode7 L (idx / 7)
      split_ifs with hlt
      · simp only [encode7, show 2 * d.mask % 2 = 0 by omega, ↓reduceIte,
          show 2 * d.mask / 2 = d.mask by omega,
          show (idx % 7 + 3 * d.i0) % 3 = idx % 7 by omega,
          show (idx % 7 + 3 * d.i0) / 3 = d.i0 by omega, hrec]
        omega
      · have h7 : idx % 7 < 7 := Nat.mod_lt _ (by decide)
        simp only [encode7, show (1 + 2 * d.mask) % 2 = 1 by omega, Nat.one_ne_zero, ↓reduceIte,
          show (1 + 2 * d.mask) / 2 = d.mask by omega,
          show ((idx % 7 - 3) + 4 * d.q) % 4 = idx % 7 - 3 by omega,
          show ((idx % 7 - 3) + 4 * d.q) / 4 = d.q by omega, hrec]
        omega

private theorem div_three_lt_pow_sub {L m x : ℕ} (hmod : m % 2 = 0)
    (hx : x < 3 ^ (L + 1 - population (L + 1) m)) :
    x / 3 < 3 ^ (L - population L (m / 2)) := by
  have hpop : population (L + 1) m = population L (m / 2) := by
    simp only [population_succ, hmod, Nat.zero_add]
  have hle := population_le L (m / 2)
  rw [hpop, show L + 1 - population L (m / 2) = (L - population L (m / 2)) + 1 by omega,
    Nat.pow_succ] at hx
  omega

private theorem lt_pow_sub_of_odd {L m x : ℕ} (hm1 : m % 2 = 1)
    (hx : x < 3 ^ (L + 1 - population (L + 1) m)) :
    x < 3 ^ (L - population L (m / 2)) := by
  have hpop : population (L + 1) m = 1 + population L (m / 2) := by
    simp only [population_succ, hm1]
  rw [hpop, show L + 1 - (1 + population L (m / 2)) = L - population L (m / 2) by omega] at hx
  exact hx

private theorem decode7_encode7 (L m i0 q : ℕ)
    (hm : m < 2 ^ L) (hi0 : i0 < 3 ^ (L - population L m)) (hq : q < 4 ^ population L m) :
    let d := decode7 L (encode7 L m i0 q)
    d.wt = population L m ∧ d.mask = m ∧ d.i0 = i0 ∧ d.q = q := by
  induction L generalizing m i0 q with
  | zero =>
      simp only [Nat.pow_zero, population_zero, Nat.sub_zero] at hm hi0 hq
      simp only [decode7, dec7Loop, population_zero]
      exact ⟨trivial, by omega, by omega, by omega⟩
  | succ L ih =>
      simp only [encode7, decode7_succ]
      have hmdiv : m / 2 < 2 ^ L := by rw [Nat.pow_succ] at hm; omega
      by_cases hmod : m % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hi0m : i0 % 3 < 3 := Nat.mod_lt _ (by decide)
        have hpop : population (L + 1) m = population L (m / 2) := by
          simp only [population_succ, hmod, Nat.zero_add]
        have hrec := ih (m / 2) (i0 / 3) q hmdiv (div_three_lt_pow_sub hmod hi0) (hpop ▸ hq)
        simp only at hrec
        rw [show (i0 % 3 + 7 * encode7 L (m / 2) (i0 / 3) q) % 7 = i0 % 3 by omega,
          show (i0 % 3 + 7 * encode7 L (m / 2) (i0 / 3) q) / 7 = encode7 L (m / 2) (i0 / 3) q
            by omega]
        simp only [hi0m, ↓reduceIte, hpop]
        exact ⟨hrec.1, by omega, by omega, hrec.2.2.2⟩
      · simp only [hmod, ↓reduceIte]
        have hm1 : m % 2 = 1 := by omega
        have hqm : q % 4 < 4 := Nat.mod_lt _ (by decide)
        have hpop : population (L + 1) m = 1 + population L (m / 2) := by
          simp only [population_succ, hm1]
        have hqdiv : q / 4 < 4 ^ population L (m / 2) := by
          rw [hpop, show 1 + population L (m / 2) = population L (m / 2) + 1 by omega,
            Nat.pow_succ] at hq
          omega
        have hrec := ih (m / 2) i0 (q / 4) hmdiv (lt_pow_sub_of_odd hm1 hi0) hqdiv
        simp only at hrec
        rw [show (3 + q % 4 + 7 * encode7 L (m / 2) i0 (q / 4)) % 7 = 3 + q % 4 by omega,
          show (3 + q % 4 + 7 * encode7 L (m / 2) i0 (q / 4)) / 7 = encode7 L (m / 2) i0 (q / 4)
            by omega]
        simp only [show ¬ (3 + q % 4 < 3) by omega, ↓reduceIte, hpop]
        exact ⟨by omega, by omega, hrec.2.2.1, by omega⟩

private structure Dec10 where
  wt : ℕ
  mask : ℕ
  bitPow : ℕ
  i0 : ℕ
  j0 : ℕ
  pow3 : ℕ

private def dec10Step (st : Dec10) (dig : ℕ) : Dec10 :=
  if dig < 9 then
    { st with
      i0 := st.i0 + (dig / 3) * st.pow3
      j0 := st.j0 + (dig % 3) * st.pow3
      pow3 := st.pow3 * 3
      bitPow := st.bitPow * 2 }
  else
    { st with
      wt := st.wt + 1
      mask := st.mask + st.bitPow
      bitPow := st.bitPow * 2 }

private def dec10Loop : ℕ → ℕ → Dec10 → Dec10
  | 0, _, st => st
  | r + 1, tmp, st => dec10Loop r (tmp / 10) (dec10Step st (tmp % 10))

private def decode10 (L idx : ℕ) : Dec10 :=
  dec10Loop L idx ⟨0, 0, 1, 0, 0, 1⟩

private def encode10 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, m, i0, j0 =>
      if m % 2 = 0 then
        (3 * (i0 % 3) + (j0 % 3)) + 10 * encode10 L (m / 2) (i0 / 3) (j0 / 3)
      else
        9 + 10 * encode10 L (m / 2) i0 j0

private theorem dec10Loop_shift (r tmp : ℕ) (st : Dec10) :
    dec10Loop r tmp st =
      let d := decode10 r tmp
      ⟨st.wt + d.wt,
       st.mask + st.bitPow * d.mask,
       st.bitPow * d.bitPow,
       st.i0 + st.pow3 * d.i0,
       st.j0 + st.pow3 * d.j0,
       st.pow3 * d.pow3⟩ := by
  induction r generalizing tmp st with
  | zero =>
      simp only [dec10Loop, decode10, Nat.add_zero, Nat.mul_zero, Nat.mul_one]
  | succ r ih =>
      simp only [dec10Loop, decode10]
      rw [ih (tmp / 10) (dec10Step st (tmp % 10)),
        ih (tmp / 10) (dec10Step ⟨0, 0, 1, 0, 0, 1⟩ (tmp % 10))]
      unfold dec10Step
      split_ifs <;>
        · simp only [Dec10.mk.injEq]
          refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem decode10_succ (L idx : ℕ) :
    decode10 (L + 1) idx =
      let d := decode10 L (idx / 10)
      if idx % 10 < 9 then
        ⟨d.wt, 2 * d.mask, 2 * d.bitPow,
          idx % 10 / 3 + 3 * d.i0, idx % 10 % 3 + 3 * d.j0, 3 * d.pow3⟩
      else
        ⟨1 + d.wt, 1 + 2 * d.mask, 2 * d.bitPow, d.i0, d.j0, d.pow3⟩ := by
  change dec10Loop L (idx / 10) (dec10Step ⟨0, 0, 1, 0, 0, 1⟩ (idx % 10)) = _
  rw [dec10Loop_shift]
  unfold dec10Step
  dsimp only
  split_ifs <;>
    simp only [Nat.zero_add, Nat.one_mul, Nat.mul_one]

private theorem decode10_props (L idx : ℕ) :
    let d := decode10 L idx
    d.wt = population L d.mask ∧
    d.mask < 2 ^ L ∧
    d.bitPow = 2 ^ L ∧
    d.pow3 = 3 ^ (L - d.wt) ∧
    d.i0 < d.pow3 ∧
    d.j0 < d.pow3 := by
  induction L generalizing idx with
  | zero =>
      simp only [decode10, dec10Loop, population_zero, Nat.pow_zero, Nat.sub_zero, Nat.zero_lt_one,
        and_self]
  | succ L ih =>
      have h := ih (idx / 10)
      simp only at h ⊢
      rw [decode10_succ]
      dsimp only
      set d := decode10 L (idx / 10)
      have hwt_le : d.wt ≤ L := by rw [h.1]; exact population_le L d.mask
      split_ifs with hlt <;> dsimp only
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [population_succ, show 2 * d.mask % 2 = 0 by omega,
            show 2 * d.mask / 2 = d.mask by omega, Nat.zero_add, h.1]
        · rw [Nat.pow_succ]; omega
        · rw [h.2.2.1, Nat.pow_succ]; ring
        · rw [h.2.2.2.1, show L + 1 - d.wt = (L - d.wt) + 1 by omega, Nat.pow_succ]; ring
        · have := h.2.2.2.2.1; omega
        · have := h.2.2.2.2.2; omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [population_succ, show (1 + 2 * d.mask) % 2 = 1 by omega,
            show (1 + 2 * d.mask) / 2 = d.mask by omega, h.1]
        · rw [Nat.pow_succ]; omega
        · rw [h.2.2.1, Nat.pow_succ]; ring
        · rw [h.2.2.2.1, show L + 1 - (1 + d.wt) = L - d.wt by omega]
        · exact h.2.2.2.2.1
        · exact h.2.2.2.2.2

private theorem encode10_lt (L m i0 j0 : ℕ) : encode10 L m i0 j0 < 10 ^ L := by
  induction L generalizing m i0 j0 with
  | zero => simp only [encode10, Nat.pow_zero, Nat.zero_lt_one]
  | succ L ih =>
      simp only [encode10]
      split_ifs
      · have h1 := ih (m / 2) (i0 / 3) (j0 / 3)
        have h2 : i0 % 3 < 3 := Nat.mod_lt _ (by decide)
        have h3 : j0 % 3 < 3 := Nat.mod_lt _ (by decide)
        rw [Nat.pow_succ]; omega
      · have h1 := ih (m / 2) i0 j0
        rw [Nat.pow_succ]; omega

private theorem decode10_encode10 (L m i0 j0 : ℕ)
    (hm : m < 2 ^ L) (hi0 : i0 < 3 ^ (L - population L m)) (hj0 : j0 < 3 ^ (L - population L m)) :
    let d := decode10 L (encode10 L m i0 j0)
    d.wt = population L m ∧ d.mask = m ∧ d.i0 = i0 ∧ d.j0 = j0 := by
  induction L generalizing m i0 j0 with
  | zero =>
      simp only [Nat.pow_zero, population_zero, Nat.sub_zero] at hm hi0 hj0
      simp only [decode10, dec10Loop, population_zero]
      exact ⟨trivial, by omega, by omega, by omega⟩
  | succ L ih =>
      simp only [encode10, decode10_succ]
      have hmdiv : m / 2 < 2 ^ L := by rw [Nat.pow_succ] at hm; omega
      by_cases hmod : m % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hi0m : i0 % 3 < 3 := Nat.mod_lt _ (by decide)
        have hj0m : j0 % 3 < 3 := Nat.mod_lt _ (by decide)
        have hpop : population (L + 1) m = population L (m / 2) := by
          simp only [population_succ, hmod, Nat.zero_add]
        have hrec := ih (m / 2) (i0 / 3) (j0 / 3) hmdiv
          (div_three_lt_pow_sub hmod hi0) (div_three_lt_pow_sub hmod hj0)
        simp only at hrec
        have hdig : 3 * (i0 % 3) + j0 % 3 < 9 := by omega
        rw [show (3 * (i0 % 3) + j0 % 3 + 10 * encode10 L (m / 2) (i0 / 3) (j0 / 3)) % 10 =
              3 * (i0 % 3) + j0 % 3 by omega,
          show (3 * (i0 % 3) + j0 % 3 + 10 * encode10 L (m / 2) (i0 / 3) (j0 / 3)) / 10 =
              encode10 L (m / 2) (i0 / 3) (j0 / 3) by omega]
        simp only [hdig, ↓reduceIte, hpop]
        exact ⟨hrec.1, by omega, by omega, by omega⟩
      · simp only [hmod, ↓reduceIte]
        have hm1 : m % 2 = 1 := by omega
        have hpop : population (L + 1) m = 1 + population L (m / 2) := by
          simp only [population_succ, hm1]
        have hrec := ih (m / 2) i0 j0 hmdiv
          (lt_pow_sub_of_odd hm1 hi0) (lt_pow_sub_of_odd hm1 hj0)
        simp only at hrec
        rw [show (9 + 10 * encode10 L (m / 2) i0 j0) % 10 = 9 by omega,
          show (9 + 10 * encode10 L (m / 2) i0 j0) / 10 = encode10 L (m / 2) i0 j0 by omega]
        simp only [show ¬ (9 < 9) by omega, ↓reduceIte, hpop]
        exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2⟩

private def digit7Input (idx : ℕ) (ℓ : ℕ) : RectMMInput :=
  inputOfDigit ⟨(idx / 7 ^ ℓ) % 7, Nat.mod_lt _ (by decide)⟩

private def digit10Output (idx : ℕ) (ℓ : ℕ) : RectMMOutput :=
  outputOfDigit ⟨(idx / 10 ^ ℓ) % 10, Nat.mod_lt _ (by decide)⟩

private theorem decode7_wt_eq_card_isRight (L idx : ℕ) :
    (decode7 L idx).wt =
      (Finset.univ.filter fun ℓ : Fin L => (digit7Input idx ℓ.val).isRight).card := by
  induction L generalizing idx with
  | zero =>
      simp only [decode7, dec7Loop, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  | succ L ih =>
      rw [decode7_succ]
      dsimp only
      have hcard :
          (Finset.univ.filter fun ℓ : Fin (L + 1) => (digit7Input idx ℓ.val).isRight).card =
            (if (digit7Input idx 0).isRight then 1 else 0) +
              (Finset.univ.filter fun ℓ : Fin L => (digit7Input (idx / 7) ℓ.val).isRight).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have hdig : digit7Input idx a.succ.val = digit7Input (idx / 7) a.val := by
          simp only [digit7Input, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hdig]
      rw [hcard, ← ih (idx / 7)]
      have h0eq : (digit7Input idx 0).isRight = decide (¬ idx % 7 < 3) := by
        simp only [digit7Input, Nat.pow_zero, Nat.div_one]
        have haux : ∀ r (hr : r < 7), (inputOfDigit ⟨r, hr⟩).isRight = decide (¬ r < 3) := by
          intro r hr
          interval_cases r <;> rfl
        exact haux (idx % 7) (Nat.mod_lt _ (by decide))
      simp only [h0eq, decide_eq_true_eq]
      by_cases h : idx % 7 < 3
      · simp only [h, ↓reduceIte, not_true_eq_false, Nat.zero_add]
      · simp only [h, ↓reduceIte, not_false_eq_true]

private theorem decode10_wt_eq_card_isRight (L idx : ℕ) :
    (decode10 L idx).wt =
      (Finset.univ.filter fun ℓ : Fin L => (digit10Output idx ℓ.val).isRight).card := by
  induction L generalizing idx with
  | zero =>
      simp only [decode10, dec10Loop, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  | succ L ih =>
      rw [decode10_succ]
      dsimp only
      have hcard :
          (Finset.univ.filter fun ℓ : Fin (L + 1) => (digit10Output idx ℓ.val).isRight).card =
            (if (digit10Output idx 0).isRight then 1 else 0) +
              (Finset.univ.filter fun ℓ : Fin L =>
                (digit10Output (idx / 10) ℓ.val).isRight).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        have hdig : digit10Output idx a.succ.val = digit10Output (idx / 10) a.val := by
          simp only [digit10Output, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hdig]
      rw [hcard, ← ih (idx / 10)]
      have h0eq : (digit10Output idx 0).isRight = decide (¬ idx % 10 < 9) := by
        simp only [digit10Output, Nat.pow_zero, Nat.div_one]
        have haux : ∀ r (hr : r < 10), (outputOfDigit ⟨r, hr⟩).isRight = decide (¬ r < 9) := by
          intro r hr
          interval_cases r <;> rfl
        exact haux (idx % 10) (Nat.mod_lt _ (by decide))
      simp only [h0eq, decide_eq_true_eq]
      by_cases h : idx % 10 < 9
      · simp only [h, ↓reduceIte, not_true_eq_false, Nat.zero_add]
      · simp only [h, ↓reduceIte, not_false_eq_true]

private theorem rectMMBaseTensor_digits (a b : Fin 7) (c : Fin 10) :
    rectMMBaseTensor ℤ (inputOfDigit a) (inputOfDigit b) (outputOfDigit c) =
      if c.val < 9 then
        if a.val = c.val / 3 ∧ b.val = c.val % 3 then 1 else 0
      else
        if 3 ≤ a.val ∧ 3 ≤ b.val ∧ a.val = b.val then 1 else 0 := by
  revert a b c
  decide

private theorem prod_rectMMBaseTensor_digits (L idxA idxB idxC : ℕ) :
    (∏ ℓ : Fin L,
      rectMMBaseTensor ℤ (digit7Input idxA ℓ.val) (digit7Input idxB ℓ.val)
        (digit10Output idxC ℓ.val)) =
      if (decode7 L idxA).mask = (decode10 L idxC).mask ∧
          (decode7 L idxB).mask = (decode10 L idxC).mask ∧
          (decode7 L idxA).i0 = (decode10 L idxC).i0 ∧
          (decode7 L idxB).i0 = (decode10 L idxC).j0 ∧
          (decode7 L idxA).q = (decode7 L idxB).q then 1 else 0 := by
  induction L generalizing idxA idxB idxC with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, decode7, decode10, dec7Loop, dec10Loop,
        and_self, ↓reduceIte]
  | succ L ih =>
      rw [Fin.prod_univ_succ]
      have htail :
          (∏ i : Fin L,
            rectMMBaseTensor ℤ (digit7Input idxA i.succ.val) (digit7Input idxB i.succ.val)
              (digit10Output idxC i.succ.val)) =
            ∏ i : Fin L,
              rectMMBaseTensor ℤ (digit7Input (idxA / 7) i.val) (digit7Input (idxB / 7) i.val)
                (digit10Output (idxC / 10) i.val) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [digit7Input, digit10Output, Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [htail, ih (idxA / 7) (idxB / 7) (idxC / 10)]
      have hhead :
          rectMMBaseTensor ℤ (digit7Input idxA 0) (digit7Input idxB 0) (digit10Output idxC 0) =
            if idxC % 10 < 9 then
              if idxA % 7 = idxC % 10 / 3 ∧ idxB % 7 = idxC % 10 % 3 then 1 else 0
            else
              if 3 ≤ idxA % 7 ∧ 3 ≤ idxB % 7 ∧ idxA % 7 = idxB % 7 then 1 else 0 := by
        simpa only [digit7Input, digit10Output, Nat.pow_zero, Nat.div_one] using
          rectMMBaseTensor_digits ⟨idxA % 7, Nat.mod_lt _ (by decide)⟩
            ⟨idxB % 7, Nat.mod_lt _ (by decide)⟩ ⟨idxC % 10, Nat.mod_lt _ (by decide)⟩
      simp only [Fin.val_zero]
      rw [hhead]
      set da := decode7 L (idxA / 7)
      set db := decode7 L (idxB / 7)
      set dc := decode10 L (idxC / 10)
      have ha7 : idxA % 7 < 7 := Nat.mod_lt _ (by decide)
      have hb7 : idxB % 7 < 7 := Nat.mod_lt _ (by decide)
      have hc10 : idxC % 10 < 10 := Nat.mod_lt _ (by decide)
      have hiff :
          ((if idxC % 10 < 9 then idxA % 7 = idxC % 10 / 3 ∧ idxB % 7 = idxC % 10 % 3
            else 3 ≤ idxA % 7 ∧ 3 ≤ idxB % 7 ∧ idxA % 7 = idxB % 7) ∧
           (da.mask = dc.mask ∧ db.mask = dc.mask ∧ da.i0 = dc.i0 ∧ db.i0 = dc.j0 ∧
            da.q = db.q)) ↔
          ((decode7 (L + 1) idxA).mask = (decode10 (L + 1) idxC).mask ∧
           (decode7 (L + 1) idxB).mask = (decode10 (L + 1) idxC).mask ∧
           (decode7 (L + 1) idxA).i0 = (decode10 (L + 1) idxC).i0 ∧
           (decode7 (L + 1) idxB).i0 = (decode10 (L + 1) idxC).j0 ∧
           (decode7 (L + 1) idxA).q = (decode7 (L + 1) idxB).q) := by
        rw [decode7_succ, decode7_succ, decode10_succ]
        dsimp only [da, db, dc]
        by_cases hc : idxC % 10 < 9 <;>
          by_cases ha : idxA % 7 < 3 <;>
          by_cases hb : idxB % 7 < 3 <;>
          simp only [hc, ha, hb, ↓reduceIte] <;>
          constructor
        · intro h; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        · intro h; exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega⟩
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        · intro h; exact ⟨⟨by omega, by omega, by omega⟩,
            by omega, by omega, by omega, by omega, by omega⟩
      by_cases h1 : (if idxC % 10 < 9 then idxA % 7 = idxC % 10 / 3 ∧ idxB % 7 = idxC % 10 % 3
          else 3 ≤ idxA % 7 ∧ 3 ≤ idxB % 7 ∧ idxA % 7 = idxB % 7)
      · by_cases h2 : da.mask = dc.mask ∧ db.mask = dc.mask ∧ da.i0 = dc.i0 ∧ db.i0 = dc.j0 ∧
            da.q = db.q
        · have h3 := hiff.mp ⟨h1, h2⟩
          simp only [h2, h3, and_self, ↓reduceIte]
          by_cases hc : idxC % 10 < 9
          · simp only [hc, ↓reduceIte] at h1 ⊢; simp only [h1, and_self, ↓reduceIte, mul_one]
          · simp only [hc, ↓reduceIte] at h1 ⊢; simp only [h1, and_self, ↓reduceIte, mul_one]
        · have h3 : ¬ ((decode7 (L + 1) idxA).mask = (decode10 (L + 1) idxC).mask ∧
              (decode7 (L + 1) idxB).mask = (decode10 (L + 1) idxC).mask ∧
              (decode7 (L + 1) idxA).i0 = (decode10 (L + 1) idxC).i0 ∧
              (decode7 (L + 1) idxB).i0 = (decode10 (L + 1) idxC).j0 ∧
              (decode7 (L + 1) idxA).q = (decode7 (L + 1) idxB).q) := fun h => h2 (hiff.mpr h).2
          simp only [h2, h3, ↓reduceIte, mul_zero]
      · have h3 : ¬ ((decode7 (L + 1) idxA).mask = (decode10 (L + 1) idxC).mask ∧
            (decode7 (L + 1) idxB).mask = (decode10 (L + 1) idxC).mask ∧
            (decode7 (L + 1) idxA).i0 = (decode10 (L + 1) idxC).i0 ∧
            (decode7 (L + 1) idxB).i0 = (decode10 (L + 1) idxC).j0 ∧
            (decode7 (L + 1) idxA).q = (decode7 (L + 1) idxB).q) := fun h => h1 (hiff.mpr h).1
        simp only [h3, ↓reduceIte]
        by_cases hc : idxC % 10 < 9
        · simp only [hc, ↓reduceIte] at h1 ⊢; simp only [h1, ↓reduceIte, zero_mul]
        · simp only [hc, ↓reduceIte] at h1 ⊢; simp only [h1, ↓reduceIte, zero_mul]

/-! ### Generic multi-stage Kronecker butterfly and exact matrix-product identity -/

private def kronStage (inR outR : ℕ) (M : Fin outR → Fin inR → ℤ)
    (t : ℕ) (a : ℕ → ℤ) (idx : ℕ) : ℤ :=
  let stride := outR ^ t
  let lo := idx % stride
  let q := idx / stride
  let d' := q % outR
  let hi := q / outR
  if h : d' < outR then
    ∑ d : Fin inR, M ⟨d', h⟩ d * a ((hi * inR + d.val) * stride + lo)
  else 0

private def kronStages (inR outR : ℕ) (M : Fin outR → Fin inR → ℤ) :
    ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, a => a
  | t + 1, a => kronStage inR outR M t (kronStages inR outR M t a)

private theorem kronStages_spec (inR outR : ℕ) (hin : 0 < inR) (hout : 0 < outR)
    (M : Fin outR → Fin inR → ℤ) (t : ℕ) (a : ℕ → ℤ) (hi lo : ℕ) (hlo : lo < outR ^ t) :
    kronStages inR outR M t a (hi * outR ^ t + lo) =
      ∑ u ∈ Finset.range (inR ^ t),
        (∏ r : Fin t,
          M ⟨(lo / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
            ⟨(u / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩) *
        a (hi * inR ^ t + u) := by
  induction t generalizing hi lo with
  | zero =>
      simp only [Nat.pow_zero] at hlo
      have hlo0 : lo = 0 := by omega
      subst hlo0
      simp only [kronStages, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Finset.range_one,
        Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  | succ t ih =>
      simp only [kronStages, kronStage]
      have hpow : 0 < outR ^ t := Nat.pow_pos hout
      set d' := lo / outR ^ t
      set lo0 := lo % outR ^ t
      have hd'_lt : d' < outR := by
        rw [Nat.pow_succ] at hlo
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hlo0_lt : lo0 < outR ^ t := Nat.mod_lt _ hpow
      have hdecomp : hi * outR ^ (t + 1) + lo = (hi * outR + d') * outR ^ t + lo0 := by
        rw [Nat.pow_succ]
        have := Nat.div_add_mod lo (outR ^ t)
        dsimp only [d', lo0]
        linarith
      have hmod : (hi * outR ^ (t + 1) + lo) % outR ^ t = lo0 := by
        rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo0_lt]
      have hdiv : (hi * outR ^ (t + 1) + lo) / outR ^ t = hi * outR + d' := by
        rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hlo0_lt,
          Nat.zero_add]
      have hdiv_mod : (hi * outR + d') % outR = d' := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd'_lt]
      have hdiv_div : (hi * outR + d') / outR = hi := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hout, Nat.div_eq_of_lt hd'_lt, Nat.zero_add]
      simp only [hmod, hdiv, hdiv_mod, hdiv_div, hd'_lt, ↓reduceDIte]
      have hstep :
          ∑ d : Fin inR,
            M ⟨d', hd'_lt⟩ d *
              kronStages inR outR M t a ((hi * inR + d.val) * outR ^ t + lo0) =
          ∑ d : Fin inR, ∑ u ∈ Finset.range (inR ^ t),
            M ⟨d', hd'_lt⟩ d *
              ((∏ r : Fin t,
                M ⟨(lo0 / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
                  ⟨(u / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩) *
                a ((hi * inR + d.val) * inR ^ t + u)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [ih (hi * inR + d.val) lo0 hlo0_lt, Finset.mul_sum]
      rw [hstep]
      have hbij :
          ∑ d : Fin inR, ∑ u ∈ Finset.range (inR ^ t),
            M ⟨d', hd'_lt⟩ d *
              ((∏ r : Fin t,
                M ⟨(lo0 / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
                  ⟨(u / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩) *
                a ((hi * inR + d.val) * inR ^ t + u)) =
          ∑ w ∈ Finset.range (inR ^ (t + 1)),
            (∏ r : Fin (t + 1),
              M ⟨(lo / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
                ⟨(w / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩) *
              a (hi * inR ^ (t + 1) + w) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => p.1.val * inR ^ t + p.2) ?_ ?_ ?_ ?_
        · intro ⟨d, u⟩ hp
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hp ⊢
          rw [Nat.pow_succ]
          have : (d.val + 1) * inR ^ t ≤ inR * inR ^ t := Nat.mul_le_mul_right _ d.isLt
          linarith
        · intro ⟨d₁, u₁⟩ hp₁ ⟨d₂, u₂⟩ hp₂ heq
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hp₁ hp₂
          have hpin : 0 < inR ^ t := Nat.pow_pos hin
          have hd_eq : d₁.val = d₂.val := by
            have h1 := congrArg (· / inR ^ t) heq
            rw [Nat.add_comm (d₁.val * _), Nat.add_mul_div_right _ _ hpin, Nat.div_eq_of_lt hp₁,
              Nat.zero_add, Nat.add_comm (d₂.val * _), Nat.add_mul_div_right _ _ hpin,
              Nat.div_eq_of_lt hp₂, Nat.zero_add] at h1
            exact h1
          have hu_eq : u₁ = u₂ := by
            have := congrArg (· % inR ^ t) heq
            simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁,
              Nat.mod_eq_of_lt hp₂] at this
            exact this
          exact Prod.ext (Fin.ext hd_eq) hu_eq
        · intro w hw
          simp only [Finset.mem_range] at hw
          have hpin : 0 < inR ^ t := Nat.pow_pos hin
          have hdw : w / inR ^ t < inR := by
            rw [Nat.pow_succ] at hw
            exact Nat.div_lt_of_lt_mul (by linarith)
          refine ⟨(⟨w / inR ^ t, hdw⟩, w % inR ^ t), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            exact Nat.mod_lt _ hpin
          · dsimp only
            rw [Nat.mul_comm]
            exact Nat.div_add_mod w (inR ^ t)
        · intro ⟨d, u⟩ hp
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hp
          have hpin : 0 < inR ^ t := Nat.pow_pos hin
          rw [Fin.prod_univ_castSucc]
          have hlast_lo : (lo / outR ^ t) % outR = d' := Nat.mod_eq_of_lt hd'_lt
          have hlast_w : ((d.val * inR ^ t + u) / inR ^ t) % inR = d.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpin, Nat.div_eq_of_lt hp, Nat.zero_add,
              Nat.mod_eq_of_lt d.isLt]
          have hinit :
              ∏ r : Fin t,
                M ⟨(lo0 / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
                  ⟨(u / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩ =
              ∏ r : Fin t,
                M ⟨(lo / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
                  ⟨((d.val * inR ^ t + u) / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩ := by
            refine Finset.prod_congr rfl fun r _ => ?_
            have hlo_dig : (lo0 / outR ^ r.val) % outR = (lo / outR ^ r.val) % outR := by
              have hsplit : outR ^ t = outR ^ r.val * outR ^ (t - r.val) := by
                rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt r.isLt)]
              have hdiv_r : lo = lo0 + (d' * outR ^ (t - r.val)) * outR ^ r.val := by
                calc lo = outR ^ t * d' + lo0 := (Nat.div_add_mod lo (outR ^ t)).symm
                  _ = lo0 + (d' * outR ^ (t - r.val)) * outR ^ r.val := by
                    rw [hsplit]; ring
              have hpos_r : 0 < outR ^ r.val := Nat.pow_pos hout
              have hdvd : outR ∣ outR ^ (t - r.val) := dvd_pow_self outR (by omega)
              rcases hdvd with ⟨m, hm⟩
              rw [hdiv_r, Nat.add_mul_div_right _ _ hpos_r, hm,
                show lo0 / outR ^ r.val + d' * (outR * m) =
                  (d' * m) * outR + lo0 / outR ^ r.val by ring, Nat.mul_add_mod_self_right]
            have hw_dig :
                (u / inR ^ r.val) % inR = ((d.val * inR ^ t + u) / inR ^ r.val) % inR := by
              have hsplit : inR ^ t = inR ^ r.val * inR ^ (t - r.val) := by
                rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt r.isLt)]
              have hpos_r : 0 < inR ^ r.val := Nat.pow_pos hin
              have hdvd : inR ∣ inR ^ (t - r.val) := dvd_pow_self inR (by omega)
              rcases hdvd with ⟨m, hm⟩
              rw [hsplit, show d.val * (inR ^ r.val * inR ^ (t - r.val)) + u =
                  u + (d.val * inR ^ (t - r.val)) * inR ^ r.val by ring,
                Nat.add_mul_div_right _ _ hpos_r, hm,
                show u / inR ^ r.val + d.val * (inR * m) =
                  (d.val * m) * inR + u / inR ^ r.val by ring, Nat.mul_add_mod_self_right]
            congr 1
            · exact Fin.ext hlo_dig
            · exact Fin.ext hw_dig
          have haddr : (hi * inR + d.val) * inR ^ t + u =
              hi * inR ^ (t + 1) + (d.val * inR ^ t + u) := by
            rw [Nat.pow_succ]; ring
          rw [hinit, haddr]
          have hMlast : M ⟨(lo / outR ^ t) % outR, Nat.mod_lt _ hout⟩
              ⟨((d.val * inR ^ t + u) / inR ^ t) % inR, Nat.mod_lt _ hin⟩ =
              M ⟨d', hd'_lt⟩ d := by
            congr 1
            · exact Fin.ext hlast_lo
            · exact Fin.ext hlast_w
          simp only [Fin.val_castSucc, Fin.val_last, hMlast]
          ring
      exact hbij

private theorem kronStages_full (inR outR : ℕ) (hin : 0 < inR) (hout : 0 < outR)
    (M : Fin outR → Fin inR → ℤ) (L : ℕ) (a : ℕ → ℤ) (idx : ℕ) (hidx : idx < outR ^ L) :
    kronStages inR outR M L a idx =
      ∑ u ∈ Finset.range (inR ^ L),
        (∏ r : Fin L,
          M ⟨(idx / outR ^ r.val) % outR, Nat.mod_lt _ hout⟩
            ⟨(u / inR ^ r.val) % inR, Nat.mod_lt _ hin⟩) * a u := by
  simpa only [Nat.zero_mul, Nat.zero_add] using kronStages_spec inR outR hin hout M L a 0 idx hidx

private theorem kronStages_natAbs_le (inR outR : ℕ) (M : Fin outR → Fin inR → ℤ)
    (R1 : ℕ) (hR1 : ∀ t : Fin outR, ∑ d : Fin inR, (M t d).natAbs ≤ R1)
    (L t : ℕ) (a : ℕ → ℤ) (B : ℕ)
    (ha : ∀ i, i < inR ^ L → (a i).natAbs ≤ B)
    (ht : t ≤ L) (idx : ℕ) (hidx : idx < inR ^ (L - t) * outR ^ t) :
    (kronStages inR outR M t a idx).natAbs ≤ R1 ^ t * B := by
  induction t generalizing idx with
  | zero =>
      simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one] at hidx
      simpa only [kronStages, Nat.pow_zero, Nat.one_mul] using ha idx hidx
  | succ t ih =>
      simp only [kronStages, kronStage]
      split_ifs with hd'
      · have hsum_le :
            (∑ d : Fin inR,
              M ⟨(idx / outR ^ t) % outR, hd'⟩ d *
                kronStages inR outR M t a
                  (((idx / outR ^ t) / outR * inR + d.val) * outR ^ t + idx % outR ^ t)).natAbs ≤
              ∑ d : Fin inR,
                (M ⟨(idx / outR ^ t) % outR, hd'⟩ d).natAbs * (R1 ^ t * B) := by
          refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [Int.natAbs_mul]
          refine Nat.mul_le_mul_left _ (ih (by omega) _ ?_)
          have hout : 0 < outR := Nat.lt_of_le_of_lt (Nat.zero_le _) hd'
          have hpow : 0 < outR ^ t := Nat.pow_pos hout
          have hq : idx / outR ^ t < inR ^ (L - (t + 1)) * outR := by
            rw [Nat.pow_succ] at hidx
            exact Nat.div_lt_of_lt_mul (by linarith)
          have hhi : (idx / outR ^ t) / outR < inR ^ (L - (t + 1)) :=
            Nat.div_lt_of_lt_mul (by linarith)
          have hhi_in : (idx / outR ^ t) / outR * inR + d.val < inR ^ (L - t) := by
            have hsub : L - t = (L - (t + 1)) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            have : ((idx / outR ^ t) / outR + 1) * inR ≤ inR ^ (L - (t + 1)) * inR :=
              Nat.mul_le_mul_right _ hhi
            linarith [d.isLt]
          have hlo : idx % outR ^ t < outR ^ t := Nat.mod_lt _ hpow
          have : (((idx / outR ^ t) / outR * inR + d.val) + 1) * outR ^ t ≤
              inR ^ (L - t) * outR ^ t := Nat.mul_le_mul_right _ hhi_in
          linarith
        refine hsum_le.trans ?_
        rw [← Finset.sum_mul, Nat.pow_succ, Nat.mul_comm (R1 ^ t) R1, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (hR1 _)
      · simp only [Int.natAbs_zero, Nat.zero_le]

private theorem baseLeftVal_rowL1 (t : Fin 10) :
    ∑ d : Fin 7, (baseLeftVal t d).natAbs ≤ 3 := by
  revert t; decide

private theorem baseRightVal_rowL1 (t : Fin 10) :
    ∑ d : Fin 7, (baseRightVal t d).natAbs ≤ 3 := by
  revert t; decide

private theorem baseOutVal_rowL1 (w : Fin 10) :
    ∑ t : Fin 10, (baseOutVal w t).natAbs ≤ 10 := by
  revert w; decide

private def packLeft {n d : ℕ} (k : ℕ) (X : Fin n → Fin d → ℤ) (idx : ℕ) : ℤ :=
  let L := 10 * k
  let s := Nat.sqrt ((10 * k).choose k)
  let p := 3 ^ (9 * k)
  let dec := decode7 L idx
  let c := prefixCount L k dec.mask
  if dec.wt = k ∧ c < s * s then
    let i := (c / s) * p + dec.i0
    if hi : i < n then
      if hq : dec.q < d then X ⟨i, hi⟩ ⟨dec.q, hq⟩ else 0
    else 0
  else 0

private def packRight {n d : ℕ} (k : ℕ) (Y : Fin d → Fin n → ℤ) (idx : ℕ) : ℤ :=
  let L := 10 * k
  let s := Nat.sqrt ((10 * k).choose k)
  let p := 3 ^ (9 * k)
  let dec := decode7 L idx
  let c := prefixCount L k dec.mask
  if dec.wt = k ∧ c < s * s then
    let j := (c % s) * p + dec.i0
    if hj : j < n then
      if hq : dec.q < d then Y ⟨dec.q, hq⟩ ⟨j, hj⟩ else 0
    else 0
  else 0

private theorem packLeft_natAbs_le {n d : ℕ} (k M : ℕ) (X : Fin n → Fin d → ℤ)
    (hX : ∀ i q, (X i q).natAbs ≤ M) (idx : ℕ) :
    (packLeft k X idx).natAbs ≤ M := by
  unfold packLeft
  dsimp only
  split_ifs
  · exact hX _ _
  · simp only [Int.natAbs_zero, Nat.zero_le]
  · simp only [Int.natAbs_zero, Nat.zero_le]
  · simp only [Int.natAbs_zero, Nat.zero_le]

private theorem packRight_natAbs_le {n d : ℕ} (k M : ℕ) (Y : Fin d → Fin n → ℤ)
    (hY : ∀ q j, (Y q j).natAbs ≤ M) (idx : ℕ) :
    (packRight k Y idx).natAbs ≤ M := by
  unfold packRight
  dsimp only
  split_ifs
  · exact hY _ _
  · simp only [Int.natAbs_zero, Nat.zero_le]
  · simp only [Int.natAbs_zero, Nat.zero_le]
  · simp only [Int.natAbs_zero, Nat.zero_le]

private theorem pureButterfly_eq_matmul {n d k : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hd : d ≤ 4 ^ k) (idxC : ℕ) (hidxC : idxC < 10 ^ (10 * k))
    (hwtC : (decode10 (10 * k) idxC).wt = k)
    (hc : prefixCount (10 * k) k (decode10 (10 * k) idxC).mask <
      Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k))
    (hi : (prefixCount (10 * k) k (decode10 (10 * k) idxC).mask / Nat.sqrt ((10 * k).choose k)) *
      3 ^ (9 * k) + (decode10 (10 * k) idxC).i0 < n)
    (hj : (prefixCount (10 * k) k (decode10 (10 * k) idxC).mask % Nat.sqrt ((10 * k).choose k)) *
      3 ^ (9 * k) + (decode10 (10 * k) idxC).j0 < n) :
    let L := 10 * k
    let s := Nat.sqrt ((10 * k).choose k)
    let p := 3 ^ (9 * k)
    let decC := decode10 L idxC
    let c := prefixCount L k decC.mask
    let leftOut := kronStages 7 10 baseLeftVal L (packLeft k X)
    let rightOut := kronStages 7 10 baseRightVal L (packRight k Y)
    let prodOut := fun t => leftOut t * rightOut t
    kronStages 10 10 baseOutVal L prodOut idxC =
      ∑ q : Fin d, X ⟨(c / s) * p + decC.i0, hi⟩ q * Y q ⟨(c % s) * p + decC.j0, hj⟩ := by
  intro L s p decC c leftOut rightOut prodOut
  rw [kronStages_full 10 10 (by decide) (by decide) baseOutVal L prodOut idxC hidxC]
  let triple (idxA idxB : ℕ) (r : Fin L) (t : Fin 10) : ℤ :=
    baseLeftVal t ⟨(idxA / 7 ^ r.val) % 7, Nat.mod_lt _ (by decide)⟩ *
    baseRightVal t ⟨(idxB / 7 ^ r.val) % 7, Nat.mod_lt _ (by decide)⟩ *
    baseOutVal ⟨(idxC / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ t
  have hexpand :
      ∑ t ∈ Finset.range (10 ^ L),
        (∏ r : Fin L, baseOutVal ⟨(idxC / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩
          ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩) *
        (leftOut t * rightOut t) =
      ∑ idxA ∈ Finset.range (7 ^ L), ∑ idxB ∈ Finset.range (7 ^ L),
        packLeft k X idxA * packRight k Y idxB *
          ∑ t ∈ Finset.range (10 ^ L),
            ∏ r : Fin L, triple idxA idxB r ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ := by
    have hterm : ∀ t ∈ Finset.range (10 ^ L),
        (∏ r : Fin L, baseOutVal ⟨(idxC / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩
          ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩) *
        (leftOut t * rightOut t) =
        ∑ idxA ∈ Finset.range (7 ^ L), ∑ idxB ∈ Finset.range (7 ^ L),
          packLeft k X idxA * packRight k Y idxB *
            ∏ r : Fin L, triple idxA idxB r ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ := by
      intro t ht
      have ht' : t < 10 ^ L := Finset.mem_range.mp ht
      dsimp only [leftOut, rightOut, triple]
      rw [kronStages_full 7 10 (by decide) (by decide) baseLeftVal L (packLeft k X) t ht',
        kronStages_full 7 10 (by decide) (by decide) baseRightVal L (packRight k Y) t ht',
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idxA _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idxB _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idxA _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idxB _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  have hfactor : ∀ idxA idxB : ℕ,
      ∑ t ∈ Finset.range (10 ^ L),
        (∏ r : Fin L, triple idxA idxB r ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩) =
      ∏ r : Fin L,
        (rectMMBaseTensor ℤ (digit7Input idxA r.val) (digit7Input idxB r.val)
            (digit10Output idxC r.val) +
          Polynomial.eval 1
            (baseError ℤ (digit7Input idxA r.val) (digit7Input idxB r.val)
              (digit10Output idxC r.val))) := by
    intro idxA idxB
    have hprod_sum :
        ∏ r : Fin L, (∑ t : Fin 10, triple idxA idxB r t) =
        ∑ t ∈ Finset.range (10 ^ L),
          ∏ r : Fin L, triple idxA idxB r ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ := by
      have hgen : ∀ (m : ℕ) (f : Fin m → Fin 10 → ℤ),
          ∏ r : Fin m, ∑ t : Fin 10, f r t =
            ∑ w ∈ Finset.range (10 ^ m),
              ∏ r : Fin m, f r ⟨(w / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ := by
        intro m
        induction m with
        | zero =>
            intro f
            simp only [Nat.pow_zero, Finset.univ_eq_empty, Finset.prod_empty, Finset.range_one,
              Finset.sum_singleton]
        | succ m ihm =>
            intro f
            rw [Fin.prod_univ_succ, ihm (fun r => f r.succ), Finset.sum_mul]
            have hstep :
                ∑ d : Fin 10,
                  f 0 d * ∑ w ∈ Finset.range (10 ^ m),
                    ∏ r : Fin m, f r.succ ⟨(w / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ =
                ∑ p ∈ (Finset.univ : Finset (Fin 10)) ×ˢ Finset.range (10 ^ m),
                  f 0 p.1 * ∏ r : Fin m,
                    f r.succ ⟨(p.2 / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩ := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
            rw [hstep]
            refine Finset.sum_bij (fun p _ => p.1.val + 10 * p.2) ?_ ?_ ?_ ?_
            · intro ⟨d, w⟩ hp
              simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hp ⊢
              rw [Nat.pow_succ]; omega
            · intro ⟨d₁, w₁⟩ _ ⟨d₂, w₂⟩ _ heq
              exact Prod.ext (Fin.ext (by omega)) (by omega)
            · intro x hx
              simp only [Finset.mem_range] at hx
              refine ⟨(⟨x % 10, Nat.mod_lt _ (by decide)⟩, x / 10), ?_, by dsimp only; omega⟩
              simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
              rw [Nat.pow_succ] at hx; omega
            · intro ⟨d, w⟩ _
              rw [Fin.prod_univ_succ]
              congr 1
              · congr 1
                exact Fin.ext (by simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]; omega)
              · refine Finset.prod_congr rfl fun r _ => ?_
                congr 1
                exact Fin.ext (by
                  simp only [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
                  rw [show (d.val + 10 * w) / 10 = w by omega])
      exact hgen L _
    rw [← hprod_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact baseAtOne_sum_eq _ _ _
  have hcancel :
      ∑ idxA ∈ Finset.range (7 ^ L), ∑ idxB ∈ Finset.range (7 ^ L),
        packLeft k X idxA * packRight k Y idxB *
          ∑ t ∈ Finset.range (10 ^ L),
            (∏ r : Fin L,
              baseLeftVal ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩
                ⟨(idxA / 7 ^ r.val) % 7, Nat.mod_lt _ (by decide)⟩ *
              baseRightVal ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩
                ⟨(idxB / 7 ^ r.val) % 7, Nat.mod_lt _ (by decide)⟩ *
              baseOutVal ⟨(idxC / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩
                ⟨(t / 10 ^ r.val) % 10, Nat.mod_lt _ (by decide)⟩) =
      ∑ idxA ∈ Finset.range (7 ^ L), ∑ idxB ∈ Finset.range (7 ^ L),
        packLeft k X idxA * packRight k Y idxB *
          (if (decode7 L idxA).mask = decC.mask ∧
              (decode7 L idxB).mask = decC.mask ∧
              (decode7 L idxA).i0 = decC.i0 ∧
              (decode7 L idxB).i0 = decC.j0 ∧
              (decode7 L idxA).q = (decode7 L idxB).q then 1 else 0) := by
    refine Finset.sum_congr rfl fun idxA _ => Finset.sum_congr rfl fun idxB _ => ?_
    rw [hfactor idxA idxB]
    by_cases hwtA : (decode7 L idxA).wt = k
    · by_cases hwtB : (decode7 L idxB).wt = k
      · have hA : (Finset.univ.filter fun ℓ : Fin L => (digit7Input idxA ℓ.val).isRight).card =
            k := by rw [← decode7_wt_eq_card_isRight L idxA, hwtA]
        have hB : (Finset.univ.filter fun ℓ : Fin L => (digit7Input idxB ℓ.val).isRight).card =
            k := by rw [← decode7_wt_eq_card_isRight L idxB, hwtB]
        have hC : (Finset.univ.filter fun ℓ : Fin L => (digit10Output idxC ℓ.val).isRight).card =
            k := by rw [← decode10_wt_eq_card_isRight L idxC, hwtC]
        rw [hammingShell_restrict_at_one_eq k (fun ℓ => digit7Input idxA ℓ.val)
            (fun ℓ => digit7Input idxB ℓ.val) (fun ℓ => digit10Output idxC ℓ.val) hA hB hC,
          prod_rectMMBaseTensor_digits]
      · have hR0 : packRight k Y idxB = 0 := by
          unfold packRight
          dsimp only
          change (if (decode7 L idxB).wt = k ∧ _ then _ else 0) = 0
          simp only [hwtB, false_and, ↓reduceIte]
        simp only [hR0, mul_zero, zero_mul]
    · have hL0 : packLeft k X idxA = 0 := by
        unfold packLeft
        dsimp only
        change (if (decode7 L idxA).wt = k ∧ _ then _ else 0) = 0
        simp only [hwtA, false_and, ↓reduceIte]
      simp only [hL0, zero_mul]
  rw [hcancel]
  have hdecC_props := decode10_props L idxC
  simp only at hdecC_props
  have hmC_lt : decC.mask < 2 ^ L := hdecC_props.2.1
  have hpopC : population L decC.mask = k := by rw [← hdecC_props.1]; exact hwtC
  have hi0C_lt : decC.i0 < 3 ^ (L - population L decC.mask) := by
    rw [hpopC, ← hwtC, ← hdecC_props.2.2.2.1]; exact hdecC_props.2.2.2.2.1
  have hj0C_lt : decC.j0 < 3 ^ (L - population L decC.mask) := by
    rw [hpopC, ← hwtC, ← hdecC_props.2.2.2.1]; exact hdecC_props.2.2.2.2.2
  have hcollapse :
      ∑ idxA ∈ Finset.range (7 ^ L), ∑ idxB ∈ Finset.range (7 ^ L),
        packLeft k X idxA * packRight k Y idxB *
          (if (decode7 L idxA).mask = decC.mask ∧
              (decode7 L idxB).mask = decC.mask ∧
              (decode7 L idxA).i0 = decC.i0 ∧
              (decode7 L idxB).i0 = decC.j0 ∧
              (decode7 L idxA).q = (decode7 L idxB).q then 1 else 0) =
      ∑ q ∈ Finset.range (4 ^ k),
        packLeft k X (encode7 L decC.mask decC.i0 q) *
          packRight k Y (encode7 L decC.mask decC.j0 q) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij_ne_zero
      (fun q _ _ => (encode7 L decC.mask decC.i0 q, encode7 L decC.mask decC.j0 q))
      ?_ ?_ ?_ ?_
    · intro q hq _
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨encode7_lt _ _ _ _, encode7_lt _ _ _ _⟩
    · intro q₁ hq₁ _ q₂ hq₂ _ heq
      have hq1_lt : q₁ < 4 ^ population L decC.mask := hpopC ▸ Finset.mem_range.mp hq₁
      have hq2_lt : q₂ < 4 ^ population L decC.mask := hpopC ▸ Finset.mem_range.mp hq₂
      have hd1 := decode7_encode7 L decC.mask decC.i0 q₁ hmC_lt hi0C_lt hq1_lt
      have hd2 := decode7_encode7 L decC.mask decC.i0 q₂ hmC_lt hi0C_lt hq2_lt
      have heq1 := congrArg Prod.fst heq
      have := congrArg (fun z => (decode7 L z).q) heq1
      simp only at hd1 hd2
      rw [hd1.2.2.2, hd2.2.2.2] at this
      exact this
    · intro ⟨idxA, idxB⟩ hmem hne
      simp only [Finset.mem_product, Finset.mem_range] at hmem
      have hcond :
          (decode7 L idxA).mask = decC.mask ∧
          (decode7 L idxB).mask = decC.mask ∧
          (decode7 L idxA).i0 = decC.i0 ∧
          (decode7 L idxB).i0 = decC.j0 ∧
          (decode7 L idxA).q = (decode7 L idxB).q := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, mul_zero] at hne
        exact hne rfl
      have hpropsA := decode7_props L idxA
      simp only at hpropsA
      have hq_lt : (decode7 L idxA).q < 4 ^ k := by
        have hwtA : (decode7 L idxA).wt = k := by
          rw [hpropsA.1, hcond.1, hpopC]
        rw [← hwtA, ← hpropsA.2.2.2.2.2.1]
        exact hpropsA.2.2.2.2.2.2
      refine ⟨(decode7 L idxA).q, Finset.mem_range.mpr hq_lt, ?_, ?_⟩
      · have hA_eq : encode7 L decC.mask decC.i0 (decode7 L idxA).q = idxA := by
          rw [← hcond.1, ← hcond.2.2.1]
          exact encode7_decode7 L idxA hmem.1
        have hB_eq : encode7 L decC.mask decC.j0 (decode7 L idxA).q = idxB := by
          rw [← hcond.2.1, ← hcond.2.2.2.1, hcond.2.2.2.2]
          exact encode7_decode7 L idxB hmem.2
        rw [hA_eq, hB_eq]
        intro hzero
        exact hne (by simp only [hcond, and_self, ↓reduceIte, mul_one, hzero])
      · refine Prod.ext ?_ ?_
        · rw [← hcond.1, ← hcond.2.2.1]
          exact encode7_decode7 L idxA hmem.1
        · rw [← hcond.2.1, ← hcond.2.2.2.1, hcond.2.2.2.2]
          exact encode7_decode7 L idxB hmem.2
    · intro q hq _
      have hq_lt : q < 4 ^ population L decC.mask := hpopC ▸ Finset.mem_range.mp hq
      have hdA := decode7_encode7 L decC.mask decC.i0 q hmC_lt hi0C_lt hq_lt
      have hdB := decode7_encode7 L decC.mask decC.j0 q hmC_lt hj0C_lt hq_lt
      simp only at hdA hdB
      simp only [hdA.2.1, hdB.2.1, hdA.2.2.1, hdB.2.2.1, hdA.2.2.2, hdB.2.2.2, and_self,
        ↓reduceIte, mul_one]
  rw [hcollapse]
  have hsum_d :
      ∑ q ∈ Finset.range (4 ^ k),
        packLeft k X (encode7 L decC.mask decC.i0 q) *
          packRight k Y (encode7 L decC.mask decC.j0 q) =
      ∑ q ∈ Finset.range d,
        packLeft k X (encode7 L decC.mask decC.i0 q) *
          packRight k Y (encode7 L decC.mask decC.j0 q) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hd) fun q hq4 hqd => ?_
    have hq_lt : q < 4 ^ population L decC.mask := hpopC ▸ Finset.mem_range.mp hq4
    have hdA := decode7_encode7 L decC.mask decC.i0 q hmC_lt hi0C_lt hq_lt
    simp only at hdA
    have hnotd : ¬ q < d := fun h => hqd (Finset.mem_range.mpr h)
    have hL0 : packLeft k X (encode7 L decC.mask decC.i0 q) = 0 := by
      unfold packLeft
      dsimp only
      have hq' : (decode7 (10 * k) (encode7 L decC.mask decC.i0 q)).q = q := hdA.2.2.2
      simp only [hq', hnotd, ↓reduceDIte]
      split_ifs <;> rfl
    simp only [hL0, zero_mul]
  rw [hsum_d, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq_lt : q.val < 4 ^ population L decC.mask := hpopC ▸ lt_of_lt_of_le q.isLt hd
  have hdA := decode7_encode7 L decC.mask decC.i0 q.val hmC_lt hi0C_lt hq_lt
  have hdB := decode7_encode7 L decC.mask decC.j0 q.val hmC_lt hj0C_lt hq_lt
  simp only at hdA hdB
  have hLval : packLeft k X (encode7 L decC.mask decC.i0 q.val) =
      X ⟨(c / s) * p + decC.i0, hi⟩ q := by
    unfold packLeft; dsimp only
    rw [hdA.1.trans hpopC, hdA.2.1, hdA.2.2.1, hdA.2.2.2]
    have hc' : prefixCount (10 * k) k decC.mask <
        Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k) := hc
    have hi' : prefixCount (10 * k) k decC.mask / Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k) +
        decC.i0 < n := hi
    simp only [hc', hi', q.isLt, and_self, ↓reduceIte, ↓reduceDIte]; rfl
  have hRval : packRight k Y (encode7 L decC.mask decC.j0 q.val) =
      Y q ⟨(c % s) * p + decC.j0, hj⟩ := by
    unfold packRight; dsimp only
    rw [hdB.1.trans hpopC, hdB.2.1, hdB.2.2.1, hdB.2.2.2]
    have hc' : prefixCount (10 * k) k decC.mask <
        Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k) := hc
    have hj' : prefixCount (10 * k) k decC.mask % Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k) +
        decC.j0 < n := hj
    simp only [hc', hj', q.isLt, and_self, ↓reduceIte, ↓reduceDIte]; rfl
  rw [hLval, hRval]

/-! ### Register layout and `Basis.standard` structured butterfly subroutine -/

/-- Matrix dimension `n` argument register. -/
abbrev rN : Fin 48 := ⟨9, by decide⟩
/-- Inner dimension `d` argument register. -/
abbrev rD : Fin 48 := ⟨10, by decide⟩
/-- Tensor-power level `k` argument register. -/
abbrev rLevel : Fin 48 := ⟨11, by decide⟩
/-- Base address of row-major `n × d` left input matrix. -/
abbrev rLeftPtr : Fin 48 := ⟨12, by decide⟩
/-- Base address of row-major `d × n` right input matrix. -/
abbrev rRightPtr : Fin 48 := ⟨13, by decide⟩
/-- Base address of row-major `n × n` output matrix. -/
abbrev rOutPtr : Fin 48 := ⟨14, by decide⟩
/-- Base address of contiguous scratch region. -/
abbrev rScratchPtr : Fin 48 := ⟨15, by decide⟩

/-! Internal register aliases and structured phase blocks for `code`. -/
end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
end

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Tensor
namespace Internal

/-- Register `16`: total stage count `L = 10 * level`. -/
abbrev rL : Fin 48 := ⟨16, by decide⟩
/-- Register `17`: `2 ^ L`. -/
abbrev rPow2 : Fin 48 := ⟨17, by decide⟩
/-- Register `18`: `7 ^ L`. -/
abbrev rPow7 : Fin 48 := ⟨18, by decide⟩
/-- Register `19`: `10 ^ L`. -/
abbrev rPow10 : Fin 48 := ⟨19, by decide⟩
/-- Register `20`: `3 ^ (9 * level)`. -/
abbrev rPow3 : Fin 48 := ⟨20, by decide⟩
/-- Register `21`: base pointer of scratch buffer `0`. -/
abbrev rBuf0 : Fin 48 := ⟨21, by decide⟩
/-- Register `22`: base pointer of scratch buffer `1`. -/
abbrev rBuf1 : Fin 48 := ⟨22, by decide⟩
/-- Register `23`: base pointer of scratch buffer `2`. -/
abbrev rBuf2 : Fin 48 := ⟨23, by decide⟩
/-- Register `24`: base pointer of the Hamming-shell mask lookup table. -/
abbrev rMaskTbl : Fin 48 := ⟨24, by decide⟩
/-- Register `25`: integer square root `s` of the shell count. -/
abbrev rS : Fin 48 := ⟨25, by decide⟩
/-- Register `26`: `s ^ 2`. -/
abbrev rS2 : Fin 48 := ⟨26, by decide⟩

/-- Register `27`: outer loop index `i`. -/
abbrev rI : Fin 48 := ⟨27, by decide⟩
/-- Register `28`: inner loop index `j`. -/
abbrev rJ : Fin 48 := ⟨28, by decide⟩
/-- Register `29`: primary temporary register. -/
abbrev rTmp : Fin 48 := ⟨29, by decide⟩
/-- Register `30`: secondary temporary register. -/
abbrev rTmp2 : Fin 48 := ⟨30, by decide⟩
/-- Register `31`: tertiary temporary register. -/
abbrev rTmp3 : Fin 48 := ⟨31, by decide⟩
/-- Register `32`: primary memory address register. -/
abbrev rAddr : Fin 48 := ⟨32, by decide⟩
/-- Register `33`: secondary memory address register. -/
abbrev rAddr2 : Fin 48 := ⟨33, by decide⟩
/-- Register `34`: Hamming-weight accumulator. -/
abbrev rWt : Fin 48 := ⟨34, by decide⟩
/-- Register `35`: bitmask accumulator. -/
abbrev rMask : Fin 48 := ⟨35, by decide⟩
/-- Register `36`: current bit-power `2 ^ j`. -/
abbrev rBitPow : Fin 48 := ⟨36, by decide⟩
/-- Register `37`: base-3 row-digit accumulator. -/
abbrev rI0 : Fin 48 := ⟨37, by decide⟩
/-- Register `38`: base-3 place-value accumulator. -/
abbrev rPow3Acc : Fin 48 := ⟨38, by decide⟩
/-- Register `39`: inner-index / column-digit accumulator. -/
abbrev rQ : Fin 48 := ⟨39, by decide⟩
/-- Register `40`: base-4 place-value accumulator. -/
abbrev rPow4Acc : Fin 48 := ⟨40, by decide⟩
/-- Register `41`: current extracted radix digit. -/
abbrev rDig : Fin 48 := ⟨41, by decide⟩
/-- Register `42`: loaded/packed signed matrix entry. -/
abbrev rVal : Fin 48 := ⟨42, by decide⟩
/-- Register `43`: scratch constant/temp register `0`. -/
abbrev rT0 : Fin 48 := ⟨43, by decide⟩
/-- Register `44`: scratch constant/temp register `1`. -/
abbrev rT1 : Fin 48 := ⟨44, by decide⟩
/-- Register `45`: scratch constant/temp register `2`. -/
abbrev rT2 : Fin 48 := ⟨45, by decide⟩
/-- Register `46`: scratch constant/temp register `3`. -/
abbrev rT3 : Fin 48 := ⟨46, by decide⟩
/-- Register `47`: scratch constant/temp register `4`. -/
abbrev rT4 : Fin 48 := ⟨47, by decide⟩

/-- Butterfly alias for stage counter (`rI`). -/
abbrev rStage : Fin 48 := rI
/-- Butterfly alias for stride register (`rJ`). -/
abbrev rStride : Fin 48 := rJ
/-- Butterfly alias for high-block count (`rTmp`). -/
abbrev rNumHi : Fin 48 := rTmp
/-- Butterfly alias for high-block index (`rTmp2`). -/
abbrev rHi : Fin 48 := rTmp2
/-- Butterfly alias for low-offset index (`rTmp3`). -/
abbrev rLo : Fin 48 := rTmp3
/-- Butterfly alias for current source buffer pointer (`rAddr`). -/
abbrev rSrc : Fin 48 := rAddr
/-- Butterfly alias for current destination buffer pointer (`rAddr2`). -/
abbrev rDst : Fin 48 := rAddr2
/-- Butterfly alias for slice input cursor (`rWt`). -/
abbrev rInAddr : Fin 48 := rWt
/-- Butterfly alias for slice output cursor (`rMask`). -/
abbrev rOutAddr : Fin 48 := rMask
/-- Butterfly alias for slice lane `0` (`rBitPow`). -/
abbrev rV0 : Fin 48 := rBitPow
/-- Butterfly alias for slice lane `1` (`rI0`). -/
abbrev rV1 : Fin 48 := rI0
/-- Butterfly alias for slice lane `2` (`rPow3Acc`). -/
abbrev rV2 : Fin 48 := rPow3Acc
/-- Butterfly alias for slice lane `3` (`rQ`). -/
abbrev rV3 : Fin 48 := rQ
/-- Butterfly alias for slice lane `4` (`rPow4Acc`). -/
abbrev rV4 : Fin 48 := rPow4Acc
/-- Butterfly alias for slice lane `5` (`rDig`). -/
abbrev rV5 : Fin 48 := rDig
/-- Butterfly alias for slice lane `6` (`rVal`). -/
abbrev rV6 : Fin 48 := rVal
/-- Butterfly alias for slice signed accumulator (`rT0`). -/
abbrev rAcc : Fin 48 := rT0
/-- Butterfly alias for constant `1` (`rT1`). -/
abbrev rC1 : Fin 48 := rT1
/-- Butterfly alias for radix constant `7` (`rT2`). -/
abbrev rC2 : Fin 48 := rT2
/-- Butterfly alias for radix constant `10` (`rT3`). -/
abbrev rC3 : Fin 48 := rT3
/-- Butterfly alias for buffer-swap temporary (`rT4`). -/
abbrev rC4 : Fin 48 := rT4

/-- Signed Word-RAM addition `dst := a + b` via `Signed.add`. -/
def signedAdd (dst a b : Fin 48) : Code .standard 48 := ram[
  left ← a; right ← b; ⟪Signed.add (r := 39)⟫; dst ← result ]

/-- Signed Word-RAM subtraction `dst := a - b` via `Signed.subtract`. -/
def signedSub (dst a b : Fin 48) : Code .standard 48 := ram[
  left ← a; right ← b; ⟪Signed.subtract (r := 39)⟫; dst ← result ]

/-- Signed Word-RAM multiplication `dst := a * b` via `Signed.multiply`. -/
def signedMul (dst a b : Fin 48) : Code .standard 48 := ram[
  left ← a; right ← b; ⟪Signed.multiply (r := 39)⟫; dst ← result ]

/-- Phase 0 code: compute `L, 2^L, 7^L, 10^L, 3^(9*level)` and scratch buffer pointers. -/
def setupCode : Code .standard 48 := ram[
  rT0 ← #10; rL ← rLevel * rT0;
  rPow2 ← #1; rPow7 ← #1; rPow10 ← #1;
  rT1 ← #2; rT2 ← #7; rT3 ← #1;
  rI ← #0;
  while rI < rL do [
    rPow2 ← rPow2 * rT1;
    rPow7 ← rPow7 * rT2;
    rPow10 ← rPow10 * rT0;
    rI ← rI + rT3 ];
  rT0 ← #9; rTmp ← rLevel * rT0;
  rT1 ← #3; rPow3 ← #1; rI ← #0;
  while rI < rTmp do [
    rPow3 ← rPow3 * rT1;
    rI ← rI + rT3 ];
  rBuf0 ← rScratchPtr;
  rBuf1 ← rBuf0 + rPow10;
  rBuf2 ← rBuf1 + rPow10;
  rMaskTbl ← rBuf2 + rPow10 ]

/-- Phase 1 code: populate the Hamming-shell table `maskTbl[0..2^L)` and compute `s, s^2`. -/
def phase1MaskCode : Code .standard 48 := ram[
  rI ← #0; rVal ← #0;
  rT0 ← #2; rT1 ← #1;
  while rI < rPow2 do [
    rJ ← #0; rTmp ← rI; rWt ← #0;
    while rJ < rL do [
      rTmp2 ← rTmp % rT0;
      rWt ← rWt + rTmp2;
      rTmp ← rTmp / rT0;
      rJ ← rJ + rT1 ];
    rAddr ← rMaskTbl + rI;
    if rWt = rLevel then [
      *rAddr ← rVal;
      rVal ← rVal + rT1 ]
    else [
      *rAddr ← rPow2 ];
    rI ← rI + rT1 ];
  rS ← #0; rTmp ← #1; rTmp2 ← rVal + rT1;
  while rTmp < rTmp2 do [
    rS ← rS + rT1;
    rTmp3 ← rS + rT1;
    rTmp ← rTmp3 * rTmp3 ];
  rS2 ← rS * rS ]

/-- Initialize base-7 digit decoder accumulators (part A). -/
def decode7InitA : Code .standard 48 := ram[
  rJ ← #0; rTmp ← rI;
  rWt ← #0; rMask ← #0; rBitPow ← #1;
  rI0 ← #0; rPow3Acc ← #1 ]

/-- Initialize base-7 digit decoder constants (part B). -/
def decode7InitB : Code .standard 48 := ram[
  rQ ← #0; rPow4Acc ← #1;
  rT0 ← #7; rT1 ← #3; rT2 ← #4; rT3 ← #1 ]

/-- Process one base-7 digit into either `(i0, pow3)` or `(wt, mask, q, pow4)`. -/
def decode7BranchCode : Code .standard 48 := ram[
  if rDig < rT1 then [
    rTmp2 ← rDig * rPow3Acc;
    rI0 ← rI0 + rTmp2;
    rPow3Acc ← rPow3Acc * rT1 ]
  else [
    rWt ← rWt + rT3;
    rMask ← rMask + rBitPow;
    rTmp2 ← rDig - rT1;
    rTmp2 ← rTmp2 * rPow4Acc;
    rQ ← rQ + rTmp2;
    rPow4Acc ← rPow4Acc * rT2 ] ]

/-- Decode a radix-7 index `rI < 7^L` into `(wt, mask, i0, q)`. -/
def decode7Code : Code .standard 48 := ram[
  ⟪decode7InitA⟫;
  ⟪decode7InitB⟫;
  while rJ < rL do [
    rDig ← rTmp % rT0;
    rTmp ← rTmp / rT0;
    ⟪decode7BranchCode⟫;
    rBitPow ← rBitPow + rBitPow;
    rJ ← rJ + rT3 ] ]

/-- Look up left entry `X[row, q]` (or `0` outside the valid shell) for `phase2PackLeftCode`. -/
def packLeftLookupCode : Code .standard 48 := ram[
  rVal ← #0;
  if rWt = rLevel then [
    rAddr ← rMaskTbl + rMask;
    rTmp ← *rAddr;
    if rTmp < rS2 then [
      rTmp2 ← rTmp / rS;
      rTmp2 ← rTmp2 * rPow3;
      rTmp2 ← rTmp2 + rI0;
      if rTmp2 < rN then [
        if rQ < rD then [
          rAddr ← rTmp2 * rD;
          rAddr ← rAddr + rQ;
          rAddr ← rLeftPtr + rAddr;
          rVal ← *rAddr ]
        else [ rVal ← rVal ] ]
      else [ rVal ← rVal ] ]
    else [ rVal ← rVal ] ]
  else [ rVal ← rVal ] ]

/-- Phase 2 code: pack the left input matrix `X` into radix-7 buffer `buf0[0..7^L)`. -/
def phase2PackLeftCode : Code .standard 48 := ram[
  rI ← #0;
  while rI < rPow7 do [
    ⟪decode7Code⟫;
    ⟪packLeftLookupCode⟫;
    rAddr ← rBuf0 + rI;
    *rAddr ← rVal;
    rT3 ← #1;
    rI ← rI + rT3 ] ]

/-- Look up right entry `Y[q, col]` (or `0` outside the valid shell) for `phase3PackRightCode`. -/
def packRightLookupCode : Code .standard 48 := ram[
  rVal ← #0;
  if rWt = rLevel then [
    rAddr ← rMaskTbl + rMask;
    rTmp ← *rAddr;
    if rTmp < rS2 then [
      rTmp2 ← rTmp % rS;
      rTmp2 ← rTmp2 * rPow3;
      rTmp2 ← rTmp2 + rI0;
      if rTmp2 < rN then [
        if rQ < rD then [
          rAddr ← rQ * rN;
          rAddr ← rAddr + rTmp2;
          rAddr ← rRightPtr + rAddr;
          rVal ← *rAddr ]
        else [ rVal ← rVal ] ]
      else [ rVal ← rVal ] ]
    else [ rVal ← rVal ] ]
  else [ rVal ← rVal ] ]

/-- Phase 3 code: pack the right input matrix `Y` into radix-7 buffer `buf2[0..7^L)`. -/
def phase3PackRightCode : Code .standard 48 := ram[
  rI ← #0;
  while rI < rPow7 do [
    ⟪decode7Code⟫;
    ⟪packRightLookupCode⟫;
    rAddr ← rBuf2 + rI;
    *rAddr ← rVal;
    rT3 ← #1;
    rI ← rI + rT3 ] ]

/-- Load 7 strided entries starting at `rInAddr` into `rV0..rV6`. -/
def load7Code : Code .standard 48 := ram[
  rV0 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV1 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV2 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV3 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV4 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV5 ← *rInAddr; rInAddr ← rInAddr + rStride;
  rV6 ← *rInAddr ]

/-- Store `reg` at `rOutAddr` and advance `rOutAddr` by `rStride`. -/
def storeBump (reg : Fin 48) : Code .standard 48 := ram[
  *rOutAddr ← reg; rOutAddr ← rOutAddr + rStride ]

/-- Left `7 → 10` signed slice map for the Kronecker butterfly. -/
def leftSliceCode : Code .standard 48 := ram[
  ⟪load7Code⟫;
  ⟪signedAdd rAcc rV0 rV3⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV0 rV4⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV0⟫;
  ⟪signedAdd rAcc rV1 rV5⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV1 rV6⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV1⟫;
  ⟪signedSub rAcc rV2 rV3⟫; ⟪signedSub rAcc rAcc rV5⟫; ⟪storeBump rAcc⟫;
  ⟪signedSub rAcc rV2 rV4⟫; ⟪signedSub rAcc rAcc rV6⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV2⟫;
  ⟪signedAdd rAcc rV0 rV1⟫; ⟪signedAdd rAcc rAcc rV2⟫;
  *rOutAddr ← rAcc ]

/-- Right `7 → 10` signed slice map for the Kronecker butterfly. -/
def rightSliceCode : Code .standard 48 := ram[
  ⟪load7Code⟫;
  ⟪signedAdd rAcc rV0 rV3⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV1 rV4⟫; ⟪storeBump rAcc⟫;
  ⟪signedSub rAcc rV2 rV3⟫; ⟪signedSub rAcc rAcc rV4⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV0 rV5⟫; ⟪storeBump rAcc⟫;
  ⟪signedAdd rAcc rV1 rV6⟫; ⟪storeBump rAcc⟫;
  ⟪signedSub rAcc rV2 rV5⟫; ⟪signedSub rAcc rAcc rV6⟫; ⟪storeBump rAcc⟫;
  ⟪storeBump rV0⟫;
  ⟪storeBump rV1⟫;
  ⟪storeBump rV2⟫;
  ⟪signedAdd rAcc rV0 rV1⟫; ⟪signedAdd rAcc rAcc rV2⟫;
  *rOutAddr ← rAcc ]

/-- `L`-stage `7 → 10` Kronecker butterfly applying `slice` from `initSrc` using `rBuf1`. -/
def kron7to10Code (slice : Code .standard 48) (initSrc : Fin 48) : Code .standard 48 := ram[
  rSrc ← initSrc; rDst ← rBuf1;
  rStage ← #0; rStride ← #1; rNumHi ← rPow7;
  rC1 ← #1; rC2 ← #7; rC3 ← #10;
  while rStage < rL do [
    rNumHi ← rNumHi / rC2;
    rHi ← #0;
    while rHi < rNumHi do [
      rLo ← #0;
      while rLo < rStride do [
        rInAddr ← rHi * rC2;
        rInAddr ← rInAddr * rStride;
        rInAddr ← rInAddr + rLo;
        rInAddr ← rSrc + rInAddr;
        rOutAddr ← rHi * rC3;
        rOutAddr ← rOutAddr * rStride;
        rOutAddr ← rOutAddr + rLo;
        rOutAddr ← rDst + rOutAddr;
        ⟪slice⟫;
        rLo ← rLo + rC1 ];
      rHi ← rHi + rC1 ];
    rC4 ← rSrc; rSrc ← rDst; rDst ← rC4;
    rStride ← rStride * rC3;
    rStage ← rStage + rC1 ] ]

/-- Phase 4 code: left `7 → 10` Kronecker butterfly on `buf0`. -/
def phase4LeftButterflyCode : Code .standard 48 :=
  kron7to10Code leftSliceCode rBuf0

/-- Phase 5 code: right `7 → 10` Kronecker butterfly on `buf2`. -/
def phase5RightButterflyCode : Code .standard 48 :=
  kron7to10Code rightSliceCode rBuf2

/-- Phase 6 code: pointwise signed multiplication `buf0[i] := buf0[i] * buf2[i]` over `0..10^L`. -/
def phase6PointwiseMulCode : Code .standard 48 := ram[
  rI ← #0; rT3 ← #1;
  while rI < rPow10 do [
    rAddr ← rBuf0 + rI; rV0 ← *rAddr;
    rAddr2 ← rBuf2 + rI; rV1 ← *rAddr2;
    ⟪signedMul rAcc rV0 rV1⟫;
    *rAddr ← rAcc;
    rI ← rI + rT3 ] ]

/-- Single output-butterfly accumulation step `rAcc += *(rInAddr += rStride)`. -/
def outAddStep : Code .standard 48 := ram[
  rInAddr ← rInAddr + rStride; rV0 ← *rInAddr; ⟪signedAdd rAcc rAcc rV0⟫ ]

/-- In-place `10 → 10` output slice combining lanes `0..8` minus lane `9` into lane `9`. -/
def outSliceCode : Code .standard 48 := ram[
  rAcc ← *rInAddr;
  ⟪outAddStep⟫; ⟪outAddStep⟫; ⟪outAddStep⟫; ⟪outAddStep⟫;
  ⟪outAddStep⟫; ⟪outAddStep⟫; ⟪outAddStep⟫; ⟪outAddStep⟫;
  rInAddr ← rInAddr + rStride; rV0 ← *rInAddr; ⟪signedSub rAcc rAcc rV0⟫;
  *rInAddr ← rAcc ]

/-- Phase 7 code: `L`-stage in-place `10 → 10` output Kronecker butterfly on `buf0`. -/
def phase7OutButterflyCode : Code .standard 48 := ram[
  rStage ← #0; rStride ← #1; rNumHi ← rPow10;
  rC1 ← #1; rC3 ← #10;
  while rStage < rL do [
    rNumHi ← rNumHi / rC3;
    rHi ← #0;
    while rHi < rNumHi do [
      rLo ← #0;
      while rLo < rStride do [
        rInAddr ← rHi * rC3;
        rInAddr ← rInAddr * rStride;
        rInAddr ← rInAddr + rLo;
        rInAddr ← rBuf0 + rInAddr;
        ⟪outSliceCode⟫;
        rLo ← rLo + rC1 ];
      rHi ← rHi + rC1 ];
    rStride ← rStride * rC3;
    rStage ← rStage + rC1 ] ]

/-- Initialize base-10 digit decoder accumulators (part A). -/
def decode10InitA : Code .standard 48 := ram[
  rJ ← #0; rTmp ← rI;
  rWt ← #0; rMask ← #0; rBitPow ← #1;
  rI0 ← #0; rQ ← #0; rPow3Acc ← #1 ]

/-- Initialize base-10 digit decoder constants (part B). -/
def decode10InitB : Code .standard 48 := ram[
  rT0 ← #10; rT1 ← #9; rT2 ← #3; rT3 ← #1 ]

/-- Process one base-10 digit into either `(i0, q, pow3)` or `(wt, mask)`. -/
def decode10BranchCode : Code .standard 48 := ram[
  if rDig < rT1 then [
    rTmp2 ← rDig / rT2;
    rTmp2 ← rTmp2 * rPow3Acc;
    rI0 ← rI0 + rTmp2;
    rTmp2 ← rDig % rT2;
    rTmp2 ← rTmp2 * rPow3Acc;
    rQ ← rQ + rTmp2;
    rPow3Acc ← rPow3Acc * rT2 ]
  else [
    rWt ← rWt + rT3;
    rMask ← rMask + rBitPow ] ]

/-- Decode a radix-10 index `rI < 10^L` into `(wt, mask, i0, q)`. -/
def decode10Code : Code .standard 48 := ram[
  ⟪decode10InitA⟫;
  ⟪decode10InitB⟫;
  while rJ < rL do [
    rDig ← rTmp % rT0;
    rTmp ← rTmp / rT0;
    ⟪decode10BranchCode⟫;
    rBitPow ← rBitPow + rBitPow;
    rJ ← rJ + rT3 ] ]

/-- Write the unpacked signed output entry from `buf0[rI]` into `outPtr[row, col]` if in range. -/
def unpackWriteCode : Code .standard 48 := ram[
  if rWt = rLevel then [
    rAddr ← rMaskTbl + rMask;
    rTmp ← *rAddr;
    if rTmp < rS2 then [
      rTmp2 ← rTmp / rS;
      rTmp2 ← rTmp2 * rPow3;
      rTmp2 ← rTmp2 + rI0;
      rTmp3 ← rTmp % rS;
      rTmp3 ← rTmp3 * rPow3;
      rTmp3 ← rTmp3 + rQ;
      if rTmp2 < rN then [
        if rTmp3 < rN then [
          rAddr ← rBuf0 + rI;
          rVal ← *rAddr;
          rAddr2 ← rTmp2 * rN;
          rAddr2 ← rAddr2 + rTmp3;
          rAddr2 ← rOutPtr + rAddr2;
          *rAddr2 ← rVal ]
        else [ rVal ← rVal ] ]
      else [ rVal ← rVal ] ]
    else [ rVal ← rVal ] ]
  else [ rVal ← rVal ] ]

/-- Phase 8 code: unpack valid Hamming-shell entries from `buf0[0..10^L)` into `outPtr`. -/
def phase8UnpackCode : Code .standard 48 := ram[
  rI ← #0;
  while rI < rPow10 do [
    ⟪decode10Code⟫;
    ⟪unpackWriteCode⟫;
    rT3 ← #1;
    rI ← rI + rT3 ] ]

end Internal
end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Tensor
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population population_zero population_succ population_le
   prefixCount prefixCount_zero prefixCount_succ prefixCount_le prefixCount_full)
open scoped Polynomial

/-- Register precondition passing a `RectCallFrame` in registers `9..15`. -/
@[expose] def HoldsRectArgs (f : RectCallFrame) (x : Data 48) : Prop :=
  x.regs rN = f.n ∧
  x.regs rD = f.d ∧
  x.regs rLevel = f.level ∧
  x.regs rLeftPtr = f.leftPtr ∧
  x.regs rRightPtr = f.rightPtr ∧
  x.regs rOutPtr = f.outPtr ∧
  x.regs rScratchPtr = f.scratchPtr

/-- Deterministic (`Code.IsRandFree`), width-oblivious (`¬Code.ReadsWidth`) structured
`Basis.standard` rectangular signed matrix multiplication butterfly on `48` registers. -/
def code : Code Basis.standard 48 := ram[
  ⟪Internal.setupCode⟫;
  ⟪Internal.phase1MaskCode⟫;
  ⟪Internal.phase2PackLeftCode⟫;
  ⟪Internal.phase3PackRightCode⟫;
  ⟪Internal.phase4LeftButterflyCode⟫;
  ⟪Internal.phase5RightButterflyCode⟫;
  ⟪Internal.phase6PointwiseMulCode⟫;
  ⟪Internal.phase7OutButterflyCode⟫;
  ⟪Internal.phase8UnpackCode⟫ ]

private theorem isRandFree_setupCode : Internal.setupCode.IsRandFree := by decide
private theorem isRandFree_phase1MaskCode : Internal.phase1MaskCode.IsRandFree := by decide
private theorem isRandFree_phase2PackLeftCode : Internal.phase2PackLeftCode.IsRandFree := by decide
private theorem isRandFree_phase3PackRightCode : Internal.phase3PackRightCode.IsRandFree := by
  decide
private theorem isRandFree_phase4LeftButterflyCode :
    Internal.phase4LeftButterflyCode.IsRandFree := by decide
private theorem isRandFree_phase5RightButterflyCode :
    Internal.phase5RightButterflyCode.IsRandFree := by decide
private theorem isRandFree_phase6PointwiseMulCode :
    Internal.phase6PointwiseMulCode.IsRandFree := by decide
private theorem isRandFree_phase7OutButterflyCode :
    Internal.phase7OutButterflyCode.IsRandFree := by decide
private theorem isRandFree_phase8UnpackCode : Internal.phase8UnpackCode.IsRandFree := by decide

theorem isRandFree_code : code.IsRandFree :=
  ⟨isRandFree_setupCode, isRandFree_phase1MaskCode, isRandFree_phase2PackLeftCode,
   isRandFree_phase3PackRightCode, isRandFree_phase4LeftButterflyCode,
   isRandFree_phase5RightButterflyCode, isRandFree_phase6PointwiseMulCode,
   isRandFree_phase7OutButterflyCode, isRandFree_phase8UnpackCode⟩

private theorem not_readsWidth_setupCode : ¬Internal.setupCode.ReadsWidth := by decide
private theorem not_readsWidth_phase1MaskCode : ¬Internal.phase1MaskCode.ReadsWidth := by decide
private theorem not_readsWidth_phase2PackLeftCode : ¬Internal.phase2PackLeftCode.ReadsWidth := by
  decide
private theorem not_readsWidth_phase3PackRightCode : ¬Internal.phase3PackRightCode.ReadsWidth := by
  decide
private theorem not_readsWidth_phase4LeftButterflyCode :
    ¬Internal.phase4LeftButterflyCode.ReadsWidth := by decide
private theorem not_readsWidth_phase5RightButterflyCode :
    ¬Internal.phase5RightButterflyCode.ReadsWidth := by decide
private theorem not_readsWidth_phase6PointwiseMulCode :
    ¬Internal.phase6PointwiseMulCode.ReadsWidth := by decide
private theorem not_readsWidth_phase7OutButterflyCode :
    ¬Internal.phase7OutButterflyCode.ReadsWidth := by decide
private theorem not_readsWidth_phase8UnpackCode : ¬Internal.phase8UnpackCode.ReadsWidth := by
  decide

theorem not_readsWidth_code : ¬code.ReadsWidth := by
  unfold code
  simp only [Code.ReadsWidth, not_or]
  exact ⟨not_readsWidth_setupCode, not_readsWidth_phase1MaskCode,
    not_readsWidth_phase2PackLeftCode, not_readsWidth_phase3PackRightCode,
    not_readsWidth_phase4LeftButterflyCode, not_readsWidth_phase5RightButterflyCode,
    not_readsWidth_phase6PointwiseMulCode, not_readsWidth_phase7OutButterflyCode,
    not_readsWidth_phase8UnpackCode⟩

/-! ### Width envelopes, signed arithmetic wrappers, and phase verification -/

private def widthEnv (f : RectCallFrame) : ℕ :=
  f.leftPtr + f.rightPtr + f.outPtr + f.scratchPtr + rectButterflySpace f.n f.level +
    7 ^ (20 * f.level) * 10 ^ (10 * f.level) * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) + 4

private theorem widthEnv_lt_two_pow_sub_three {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) :
    16 * widthEnv f < 2 ^ (w - 3) := by
  have hw64 : 64 ≤ w := by
    unfold rectButterflyWidth at hw; omega
  have hclog : widthEnv f ≤ 2 ^ Nat.clog 2 (widthEnv f) := Nat.le_pow_clog (by decide) _
  have hexp : Nat.clog 2 (widthEnv f) + 5 ≤ w - 3 := by
    unfold rectButterflyWidth at hw
    change 64 + 2 * Nat.clog 2 (widthEnv f) ≤ w at hw
    omega
  have hpow : 2 ^ (Nat.clog 2 (widthEnv f) + 5) ≤ 2 ^ (w - 3) :=
    Nat.pow_le_pow_right (by decide) hexp
  have hpos : 0 < 2 ^ Nat.clog 2 (widthEnv f) := Nat.two_pow_pos _
  rw [Nat.pow_add] at hpow
  have h32 : 2 ^ 5 = 32 := by decide
  rw [h32] at hpow
  omega

private theorem fits_of_le_widthEnv {f : RectCallFrame} {w v : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hv : v ≤ 16 * widthEnv f) : Fits w v := by
  have hlt := widthEnv_lt_two_pow_sub_three hw
  have hpow : 2 ^ (w - 3) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt hv (lt_of_lt_of_le hlt hpow)

private theorem signedFits_of_natAbs_le_widthEnv {f : RectCallFrame} {w : ℕ} {z : ℤ}
    (hw : rectButterflyWidth f ≤ w) (hz : z.natAbs ≤ widthEnv f) :
    GenericRAM.Signed.Fits (w - 2) z := by
  have hw64 : 64 ≤ w := by unfold rectButterflyWidth at hw; omega
  have hlt := widthEnv_lt_two_pow_sub_three hw
  have hfitB : GenericRAM.Signed.Fits (w - 2) (widthEnv f : ℤ) := by
    refine ⟨by omega, ?_, ?_⟩
    · have : (0 : ℤ) ≤ 2 ^ (w - 2 - 1) := by positivity
      omega
    · have hsub : w - 2 - 1 = w - 3 := by omega
      rw [hsub]
      have hcast : ((widthEnv f : ℕ) : ℤ) < ((2 ^ (w - 3) : ℕ) : ℤ) := by
        exact_mod_cast (show widthEnv f < 2 ^ (w - 3) by omega)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  exact GenericRAM.Signed.Fits.of_natAbs_le hfitB hz

private theorem fits_const {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {c : ℕ} (hc : c ≤ 64) : Fits w c :=
  fits_of_le_widthEnv hw (by unfold widthEnv; omega)

private theorem pow_le_ten_pow_of_le {b e L : ℕ} (hb0 : 0 < b) (hb : b ≤ 10) (he : e ≤ L) :
    b ^ e ≤ 10 ^ L :=
  (Nat.pow_le_pow_right hb0 he).trans (Nat.pow_le_pow_left hb L)

private theorem rowMajor_div_mod {i q d : ℕ} (hq : q < d) :
    (i * d + q) / d = i ∧ (i * d + q) % d = q := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hq, Nat.zero_add],
    by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]⟩

private theorem mat_idx_mem_footprint {base rows cols : ℕ} {i : Fin rows} {j : Fin cols} :
    base + i.val * cols + j.val ∈ (Block.mk base (rows * cols)).footprint := by
  simp only [Block.mem_footprint, Block.Owns]
  have h1 : (i.val + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols i.isLt
  have h2 : i.val * cols + j.val < rows * cols := by linarith [j.isLt]
  exact ⟨by omega, by omega⟩

private theorem modifies_trans_sub {A B : Finset ℕ} {m0 m1 m2 : ℕ → ℕ}
    (h1 : Modifies A m0 m1) (h2 : Modifies B m1 m2) (hsub : B ⊆ A) : Modifies A m0 m2 :=
  fun a ha => by rw [h2 a (fun hb => ha (hsub hb)), h1 a ha]

private theorem exec_signedBinOp {f : RectCallFrame} {w T : ℕ} (hw : rectButterflyWidth f ≤ w)
    (inner : Code .standard 48) {dst a b : Fin 48} (hb9 : 9 ≤ b.val) {u v res : ℤ}
    (hinner : ∀ z : Data 48, z.regs left = Signed.encode u → z.regs right = Signed.encode v →
      ∃ y, ExecWithin (w - 2 + 2) inner z y T ∧ y.regs result = Signed.encode res ∧
        Signed.Frame z y)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w ram[ left ← a; right ← b; ⟪inner⟫; dst ← result ] x y (T + 3) ∧
      y.regs dst = Signed.encode res ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r := by
  have hw64 : 64 ≤ w := by unfold rectButterflyWidth at hw; omega
  have hw_eq : w - 2 + 2 = w := by omega
  have hinner' : ∀ z : Data 48, z.regs left = Signed.encode u → z.regs right = Signed.encode v →
      ∃ y, ExecWithin w inner z y T ∧ y.regs result = Signed.encode res ∧ Signed.Frame z y := by
    intro z hzl hzr; obtain ⟨y, hy, hr, hfr⟩ := hinner z hzl hzr
    rw [hw_eq] at hy; exact ⟨y, hy, hr, hfr⟩
  have hbleft : b ≠ left := fun h => by rw [h] at hb9; exact absurd hb9 (by decide)
  refine (WP.seq ?_).exists_execWithin
  wram_exec [ha, hbleft, hb]
  wram_call (hinner' _ (by wram_simp) (by wram_simp)) with z ⟨hzres, hzfr⟩
  wram_exec [hzres]
  refine ⟨by wram_simp, hzfr.1, fun r hr hne => ?_⟩
  rw [Data.set_regs_of_ne hne, hzfr.2 r (Or.inr hr),
    Data.set_regs_of_ne (fun h => by rw [h] at hr; exact absurd hr (by decide)),
    Data.set_regs_of_ne (fun h => by rw [h] at hr; exact absurd hr (by decide))]

private theorem exec_signedAdd {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {dst a b : Fin 48} (hb9 : 9 ≤ b.val)
    {u v : ℤ} (hu : u.natAbs ≤ widthEnv f) (hv : v.natAbs ≤ widthEnv f)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w (Internal.signedAdd dst a b) x y 18 ∧
      y.regs dst = Signed.encode (u + v) ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r :=
  exec_signedBinOp hw (Signed.add (r := 39)) hb9
    (Signed.exec_add (r := 39) (signedFits_of_natAbs_le_widthEnv hw hu)
      (signedFits_of_natAbs_le_widthEnv hw hv)) x ha hb

private theorem exec_signedSub {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {dst a b : Fin 48} (hb9 : 9 ≤ b.val)
    {u v : ℤ} (hu : u.natAbs ≤ widthEnv f) (hv : v.natAbs ≤ widthEnv f)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w (Internal.signedSub dst a b) x y 20 ∧
      y.regs dst = Signed.encode (u - v) ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r :=
  exec_signedBinOp hw (Signed.subtract (r := 39)) hb9
    (Signed.exec_subtract (r := 39) (signedFits_of_natAbs_le_widthEnv hw hu)
      (signedFits_of_natAbs_le_widthEnv hw hv)) x ha hb

private theorem exec_signedMul {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {dst a b : Fin 48} (hb9 : 9 ≤ b.val)
    {u v : ℤ} (hu : u.natAbs ≤ widthEnv f) (hv : v.natAbs ≤ widthEnv f)
    (huv : (u * v).natAbs ≤ widthEnv f)
    (x : Data 48) (ha : x.regs a = Signed.encode u) (hb : x.regs b = Signed.encode v) :
    ∃ y, ExecWithin w (Internal.signedMul dst a b) x y 17 ∧
      y.regs dst = Signed.encode (u * v) ∧ y.mem = x.mem ∧
      ∀ r : Fin 48, 9 ≤ r.val → r ≠ dst → y.regs r = x.regs r :=
  exec_signedBinOp hw (Signed.multiply (r := 39)) hb9
    (Signed.exec_multiply (r := 39) (signedFits_of_natAbs_le_widthEnv hw hu)
      (signedFits_of_natAbs_le_widthEnv hw hv) (signedFits_of_natAbs_le_widthEnv hw huv)) x ha hb

private structure HoldsPows (f : RectCallFrame) (x : Data 48) : Prop where
  args : HoldsRectArgs f x
  rL_eq : x.regs Internal.rL = 10 * f.level
  rPow2_eq : x.regs Internal.rPow2 = 2 ^ (10 * f.level)
  rPow7_eq : x.regs Internal.rPow7 = 7 ^ (10 * f.level)
  rPow10_eq : x.regs Internal.rPow10 = 10 ^ (10 * f.level)
  rPow3_eq : x.regs Internal.rPow3 = 3 ^ (9 * f.level)
  rBuf0_eq : x.regs Internal.rBuf0 = f.scratchPtr
  rBuf1_eq : x.regs Internal.rBuf1 = f.scratchPtr + 10 ^ (10 * f.level)
  rBuf2_eq : x.regs Internal.rBuf2 = f.scratchPtr + 2 * 10 ^ (10 * f.level)
  rMaskTbl_eq : x.regs Internal.rMaskTbl = f.scratchPtr + 3 * 10 ^ (10 * f.level)

private structure HoldsSession (f : RectCallFrame) (x : Data 48) : Prop extends HoldsPows f x where
  rS_eq : x.regs Internal.rS = Nat.sqrt ((10 * f.level).choose f.level)
  rS2_eq : x.regs Internal.rS2 =
    Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)

private theorem holdsSession_of_eq {f : RectCallFrame} {x y : Data 48}
    (hx : HoldsSession f x) (heq : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → y.regs r = x.regs r) :
    HoldsSession f y := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [heq rN (by decide) (by decide)]; exact hx.args.1
  · rw [heq rD (by decide) (by decide)]; exact hx.args.2.1
  · rw [heq rLevel (by decide) (by decide)]; exact hx.args.2.2.1
  · rw [heq rLeftPtr (by decide) (by decide)]; exact hx.args.2.2.2.1
  · rw [heq rRightPtr (by decide) (by decide)]; exact hx.args.2.2.2.2.1
  · rw [heq rOutPtr (by decide) (by decide)]; exact hx.args.2.2.2.2.2.1
  · rw [heq rScratchPtr (by decide) (by decide)]; exact hx.args.2.2.2.2.2.2
  · rw [heq Internal.rL (by decide) (by decide)]; exact hx.rL_eq
  · rw [heq Internal.rPow2 (by decide) (by decide)]; exact hx.rPow2_eq
  · rw [heq Internal.rPow7 (by decide) (by decide)]; exact hx.rPow7_eq
  · rw [heq Internal.rPow10 (by decide) (by decide)]; exact hx.rPow10_eq
  · rw [heq Internal.rPow3 (by decide) (by decide)]; exact hx.rPow3_eq
  · rw [heq Internal.rBuf0 (by decide) (by decide)]; exact hx.rBuf0_eq
  · rw [heq Internal.rBuf1 (by decide) (by decide)]; exact hx.rBuf1_eq
  · rw [heq Internal.rBuf2 (by decide) (by decide)]; exact hx.rBuf2_eq
  · rw [heq Internal.rMaskTbl (by decide) (by decide)]; exact hx.rMaskTbl_eq
  · rw [heq Internal.rS (by decide) (by decide)]; exact hx.rS_eq
  · rw [heq Internal.rS2 (by decide) (by decide)]; exact hx.rS2_eq

private def buf0Block (f : RectCallFrame) : Block :=
  Block.mk f.scratchPtr (10 ^ (10 * f.level))

private def buf1Block (f : RectCallFrame) : Block :=
  Block.mk (f.scratchPtr + 10 ^ (10 * f.level)) (10 ^ (10 * f.level))

private def buf2Block (f : RectCallFrame) : Block :=
  Block.mk (f.scratchPtr + 2 * 10 ^ (10 * f.level)) (10 ^ (10 * f.level))

private def maskBlock (f : RectCallFrame) : Block :=
  Block.mk (f.scratchPtr + 3 * 10 ^ (10 * f.level)) (2 ^ (10 * f.level))

private def scratchBlock (f : RectCallFrame) : Block :=
  Block.mk f.scratchPtr (rectButterflySpace f.n f.level)

private theorem two_pow_le_ten_pow (m : ℕ) : 2 ^ m ≤ 10 ^ m :=
  Nat.pow_le_pow_left (by decide) m

private theorem seven_pow_le_ten_pow (m : ℕ) : 7 ^ m ≤ 10 ^ m :=
  Nat.pow_le_pow_left (by decide) m

private theorem three_pow_nine_le_ten_pow (k : ℕ) : 3 ^ (9 * k) ≤ 10 ^ (10 * k) := by
  calc 3 ^ (9 * k) ≤ 3 ^ (10 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 10 ^ (10 * k) := Nat.pow_le_pow_left (by decide) _

private theorem ten_mul_le_ten_pow (k : ℕ) : 10 * k ≤ 10 ^ (10 * k) := by
  have h1 : 10 * k < 2 ^ (10 * k) := Nat.lt_two_pow_self
  exact h1.le.trans (two_pow_le_ten_pow _)

private theorem buf_subset_scratch (f : RectCallFrame) :
    (buf0Block f).footprint ⊆ (scratchBlock f).footprint ∧
    (buf1Block f).footprint ⊆ (scratchBlock f).footprint ∧
    (buf2Block f).footprint ⊆ (scratchBlock f).footprint ∧
    (maskBlock f).footprint ⊆ (scratchBlock f).footprint := by
  have h2 := two_pow_le_ten_pow (10 * f.level)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro a ha
      simp only [Block.mem_footprint, Block.Owns, buf0Block, buf1Block, buf2Block, maskBlock,
        scratchBlock, rectButterflySpace] at ha ⊢
      omega

private theorem le_widthEnv_basic (f : RectCallFrame) :
    f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f ∧
    f.leftPtr + f.n * f.d ≤ widthEnv f + f.n * f.d ∧
    f.outPtr + f.n * f.n ≤ widthEnv f ∧
    10 ^ (10 * f.level) ≤ widthEnv f := by
  have hsq : f.n * f.n = f.n ^ 2 := (sq f.n).symm
  unfold widthEnv rectButterflySpace
  omega

private theorem exec_setupCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hargs : HoldsRectArgs f x) :
    ∃ y, ExecWithin w Internal.setupCode x y (18 * (10 * f.level) + 32) ∧
      y.mem = x.mem ∧ HoldsPows f y := by
  have hL_le : 10 * f.level ≤ 10 ^ (10 * f.level) := ten_mul_le_ten_pow f.level
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit_all : ∀ v, v ≤ 16 * widthEnv f → Fits w v := fun v hv => fits_of_le_widthEnv hw hv
  have hfit10 : Fits w 10 := hfit_all 10 (by unfold widthEnv; omega)
  have hfitL : Fits w (10 * f.level) := hfit_all _ (by omega)
  have hfit9 : Fits w 9 := hfit_all 9 (by unfold widthEnv; omega)
  have hfit9k : Fits w (9 * f.level) := hfit_all _ (by omega)
  have hfit2 : Fits w 2 := hfit_all 2 (by unfold widthEnv; omega)
  have hfit3 : Fits w 3 := hfit_all 3 (by unfold widthEnv; omega)
  have hfit7 : Fits w 7 := hfit_all 7 (by unfold widthEnv; omega)
  have hfit1 : Fits w 1 := hfit_all 1 (by unfold widthEnv; omega)
  have hfit0 : Fits w 0 := hfit_all 0 (by omega)
  have hfitB1 : Fits w (f.scratchPtr + 10 ^ (10 * f.level)) := hfit_all _ (by omega)
  have hfitB2 : Fits w (f.scratchPtr + 2 * 10 ^ (10 * f.level)) := hfit_all _ (by omega)
  have hfitMT : Fits w (f.scratchPtr + 3 * 10 ^ (10 * f.level)) := hfit_all _ (by omega)
  have hfitL' : Fits w (f.level * 10) := by simpa only [Nat.mul_comm] using hfitL
  unfold Internal.setupCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hargs.2.2.1, hfit10, hfitL', hfit1, hfit2, hfit7, hfit0]
  -- Loop 1: compute 2^L, 7^L, 10^L
  have hloop1 : ∀ z : Data 48,
      z.mem = x.mem →
      HoldsRectArgs f z →
      z.regs Internal.rL = 10 * f.level →
      z.regs Internal.rPow2 = 1 →
      z.regs Internal.rPow7 = 1 →
      z.regs Internal.rPow10 = 1 →
      z.regs Internal.rT0 = 10 →
      z.regs Internal.rT1 = 2 →
      z.regs Internal.rT2 = 7 →
      z.regs Internal.rT3 = 1 →
      z.regs Internal.rI = 0 →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rI Internal.rL) ram[
            Internal.rPow2 ← Internal.rPow2 * Internal.rT1;
            Internal.rPow7 ← Internal.rPow7 * Internal.rT2;
            Internal.rPow10 ← Internal.rPow10 * Internal.rT0;
            Internal.rI ← Internal.rI + Internal.rT3 ])
          z y (10 * f.level * 6 + 2) ∧
        y.mem = x.mem ∧ HoldsRectArgs f y ∧
        y.regs Internal.rL = 10 * f.level ∧
        y.regs Internal.rPow2 = 2 ^ (10 * f.level) ∧
        y.regs Internal.rPow7 = 7 ^ (10 * f.level) ∧
        y.regs Internal.rPow10 = 10 ^ (10 * f.level) ∧
        y.regs Internal.rT3 = 1 := by
    intro z hzm hza hzL hz2 hz7 hz10 hzT0 hzT1 hzT2 hzT3 hzI
    let I : ℕ → Data 48 → Prop := fun i s =>
      i ≤ 10 * f.level ∧ s.mem = x.mem ∧ HoldsRectArgs f s ∧
      s.regs Internal.rL = 10 * f.level ∧
      s.regs Internal.rPow2 = 2 ^ i ∧
      s.regs Internal.rPow7 = 7 ^ i ∧
      s.regs Internal.rPow10 = 10 ^ i ∧
      s.regs Internal.rT0 = 10 ∧ s.regs Internal.rT1 = 2 ∧
      s.regs Internal.rT2 = 7 ∧ s.regs Internal.rT3 = 1 ∧
      s.regs Internal.rI = i
    obtain ⟨i', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 4) (cond := .lt Internal.rI Internal.rL)
        I (fun i => 10 * f.level - i)
        (fun i s hI hc => by
          rcases hI with ⟨hi, hsm, hsa, hsL, hs2, hs7, hs10, hsT0, hsT1, hsT2, hsT3, hsI⟩
          have hilt : i < 10 * f.level := by
            simp only [Cond.Holds, hsI, hsL] at hc; exact hc
          have hp10 : 10 ^ (i + 1) ≤ 10 ^ (10 * f.level) :=
            Nat.pow_le_pow_right (by decide) hilt
          have hfp2 : Fits w (2 ^ i * 2) := hfit_all _ (by
            have := two_pow_le_ten_pow (i + 1); rw [Nat.pow_succ] at this; omega)
          have hfp7 : Fits w (7 ^ i * 7) := hfit_all _ (by
            have := seven_pow_le_ten_pow (i + 1); rw [Nat.pow_succ] at this; omega)
          have hfp10 : Fits w (10 ^ i * 10) := hfit_all _ (by rw [← Nat.pow_succ]; omega)
          have hfi1 : Fits w (i + 1) := hfit_all _ (by omega)
          refine ⟨i + 1, ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rPow2 ← Internal.rPow2 * Internal.rT1;
              Internal.rPow7 ← Internal.rPow7 * Internal.rT2;
              Internal.rPow10 ← Internal.rPow10 * Internal.rT0;
              Internal.rI ← Internal.rI + Internal.rT3 ] s y' 4 ∧ I (i + 1) y' := by
            wram_exec [hs2, hs7, hs10, hsT0, hsT1, hsT2, hsT3, hsI, hfp2, hfp7, hfp10, hfi1]
            refine ⟨hilt, hsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
              · exact hsa.1
              · exact hsa.2.1
              · exact hsa.2.2.1
              · exact hsa.2.2.2.1
              · exact hsa.2.2.2.2.1
              · exact hsa.2.2.2.2.2.1
              · exact hsa.2.2.2.2.2.2
            · wram_simp [hsL]
            · wram_simp [Nat.pow_succ]
            · wram_simp [Nat.pow_succ]
            · wram_simp [Nat.pow_succ]
            · wram_simp [hsT0]
            · wram_simp [hsT1]
            · wram_simp [hsT2]
            · wram_simp [hsT3]
            · wram_simp
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := 0) (x := z)
        ⟨Nat.zero_le _, hzm, hza, hzL, by simpa only [Nat.pow_zero] using hz2,
          by simpa only [Nat.pow_zero] using hz7, by simpa only [Nat.pow_zero] using hz10,
          hzT0, hzT1, hzT2, hzT3, hzI⟩
    rcases hIy with ⟨hi', hym, hya, hyL, hy2, hy7, hy10, _, _, _, hyT3, hyI⟩
    have hi_eq : i' = 10 * f.level := by
      dsimp only [Cond.Holds] at hexit
      rw [hyI, hyL] at hexit
      omega
    subst hi_eq
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hym, hya, hyL, hy2, hy7, hy10, hyT3⟩
  wram_call (hloop1 _ rfl
      ⟨by wram_simp [hargs.1], by wram_simp [hargs.2.1], by wram_simp [hargs.2.2.1],
       by wram_simp [hargs.2.2.2.1], by wram_simp [hargs.2.2.2.2.1],
       by wram_simp [hargs.2.2.2.2.2.1], by wram_simp [hargs.2.2.2.2.2.2]⟩
      (by wram_simp; ring) (by wram_simp) (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with y1 ⟨hy1m, hy1a, hy1L, hy1p2, hy1p7, hy1p10, hy1T3⟩
  have hfit9k' : Fits w (f.level * 9) := by simpa only [Nat.mul_comm] using hfit9k
  wram_exec [hy1a.2.2.1, hfit9, hfit9k', hfit3, hfit1, hfit0]
  -- Loop 2: compute 3^(9*k)
  have hloop2 : ∀ z : Data 48,
      z.mem = x.mem →
      HoldsRectArgs f z →
      z.regs Internal.rL = 10 * f.level →
      z.regs Internal.rPow2 = 2 ^ (10 * f.level) →
      z.regs Internal.rPow7 = 7 ^ (10 * f.level) →
      z.regs Internal.rPow10 = 10 ^ (10 * f.level) →
      z.regs Internal.rTmp = 9 * f.level →
      z.regs Internal.rT1 = 3 →
      z.regs Internal.rT3 = 1 →
      z.regs Internal.rPow3 = 1 →
      z.regs Internal.rI = 0 →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rI Internal.rTmp) ram[
            Internal.rPow3 ← Internal.rPow3 * Internal.rT1;
            Internal.rI ← Internal.rI + Internal.rT3 ])
          z y (9 * f.level * 4 + 2) ∧
        y.mem = x.mem ∧ HoldsRectArgs f y ∧
        y.regs Internal.rL = 10 * f.level ∧
        y.regs Internal.rPow2 = 2 ^ (10 * f.level) ∧
        y.regs Internal.rPow7 = 7 ^ (10 * f.level) ∧
        y.regs Internal.rPow10 = 10 ^ (10 * f.level) ∧
        y.regs Internal.rPow3 = 3 ^ (9 * f.level) := by
    intro z hzm hza hzL hz2 hz7 hz10 hzTmp hzT1 hzT3 hz3 hzI
    let I : ℕ → Data 48 → Prop := fun i s =>
      i ≤ 9 * f.level ∧ s.mem = x.mem ∧ HoldsRectArgs f s ∧
      s.regs Internal.rL = 10 * f.level ∧
      s.regs Internal.rPow2 = 2 ^ (10 * f.level) ∧
      s.regs Internal.rPow7 = 7 ^ (10 * f.level) ∧
      s.regs Internal.rPow10 = 10 ^ (10 * f.level) ∧
      s.regs Internal.rTmp = 9 * f.level ∧
      s.regs Internal.rT1 = 3 ∧ s.regs Internal.rT3 = 1 ∧
      s.regs Internal.rPow3 = 3 ^ i ∧ s.regs Internal.rI = i
    obtain ⟨i', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 2) (cond := .lt Internal.rI Internal.rTmp)
        I (fun i => 9 * f.level - i)
        (fun i s hI hc => by
          rcases hI with ⟨hi, hsm, hsa, hsL, hs2, hs7, hs10, hsTmp, hsT1, hsT3, hs3, hsI⟩
          have hilt : i < 9 * f.level := by
            dsimp only [Cond.Holds] at hc; rw [hsI, hsTmp] at hc; exact hc
          have hp3 : 3 ^ (i + 1) ≤ 10 ^ (10 * f.level) :=
            (Nat.pow_le_pow_right (by decide) hilt).trans (three_pow_nine_le_ten_pow f.level)
          have hfp3 : Fits w (3 ^ i * 3) := hfit_all _ (by rw [← Nat.pow_succ]; omega)
          have hfi1 : Fits w (i + 1) := hfit_all _ (by omega)
          refine ⟨i + 1, ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rPow3 ← Internal.rPow3 * Internal.rT1;
              Internal.rI ← Internal.rI + Internal.rT3 ] s y' 2 ∧ I (i + 1) y' := by
            wram_exec [hs3, hsT1, hsT3, hsI, hfp3, hfi1]
            refine ⟨hilt, hsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp
              · exact hsa.1
              · exact hsa.2.1
              · exact hsa.2.2.1
              · exact hsa.2.2.2.1
              · exact hsa.2.2.2.2.1
              · exact hsa.2.2.2.2.2.1
              · exact hsa.2.2.2.2.2.2
            · wram_simp [hsL]
            · wram_simp [hs2]
            · wram_simp [hs7]
            · wram_simp [hs10]
            · wram_simp [hsTmp]
            · wram_simp [hsT1]
            · wram_simp [hsT3]
            · wram_simp [Nat.pow_succ]
            · wram_simp
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := 0) (x := z)
        ⟨Nat.zero_le _, hzm, hza, hzL, hz2, hz7, hz10, hzTmp, hzT1, hzT3,
          by simpa only [Nat.pow_zero] using hz3, hzI⟩
    rcases hIy with ⟨hi', hym, hya, hyL, hy2, hy7, hy10, hyTmp, _, _, hy3, hyI⟩
    have hi_eq : i' = 9 * f.level := by
      dsimp only [Cond.Holds] at hexit
      rw [hyI, hyTmp] at hexit
      omega
    subst hi_eq
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hym, hya, hyL, hy2, hy7, hy10, hy3⟩
  wram_call (hloop2 _ hy1m
      ⟨by wram_simp [hy1a.1], by wram_simp [hy1a.2.1], by wram_simp [hy1a.2.2.1],
       by wram_simp [hy1a.2.2.2.1], by wram_simp [hy1a.2.2.2.2.1],
       by wram_simp [hy1a.2.2.2.2.2.1], by wram_simp [hy1a.2.2.2.2.2.2]⟩
      (by wram_simp [hy1L]) (by wram_simp [hy1p2]) (by wram_simp [hy1p7])
      (by wram_simp [hy1p10]) (by wram_simp; ring) (by wram_simp) (by wram_simp [hy1T3])
      (by wram_simp) (by wram_simp))
    with y2 ⟨hy2m, hy2a, hy2L, hy2p2, hy2p7, hy2p10, hy2p3⟩
  have hfitB2' : Fits w (f.scratchPtr + 10 ^ (10 * f.level) + 10 ^ (10 * f.level)) :=
    hfit_all _ (by omega)
  have hfitMT' :
      Fits w (f.scratchPtr + 10 ^ (10 * f.level) + 10 ^ (10 * f.level) + 10 ^ (10 * f.level)) :=
    hfit_all _ (by omega)
  wram_exec [hy2a.2.2.2.2.2.2, hy2p10, hfitB1, hfitB2', hfitMT']
  refine ⟨hy2m, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · wram_simp [hy2a.1]
  · wram_simp [hy2a.2.1]
  · wram_simp [hy2a.2.2.1]
  · wram_simp [hy2a.2.2.2.1]
  · wram_simp [hy2a.2.2.2.2.1]
  · wram_simp [hy2a.2.2.2.2.2.1]
  · wram_simp [hy2a.2.2.2.2.2.2]
  · wram_simp [hy2L]
  · wram_simp [hy2p2]
  · wram_simp [hy2p7]
  · wram_simp [hy2p10]
  · wram_simp [hy2p3]
  · wram_simp
  · wram_simp
  · wram_simp; ring
  · wram_simp; ring

private theorem set_regs_of_le24 {x : Data 48} {d r : Fin 48} {v : ℕ}
    (hd : 25 ≤ d.val) (hr : r.val ≤ 24) : (x.set d v).regs r = x.regs r :=
  Data.set_regs_of_ne (fun h : r = d => by rw [h] at hr; omega) v

private theorem set_regs_of_le26 {x : Data 48} {d r : Fin 48} {v : ℕ}
    (hd : 27 ≤ d.val) (hr : r.val ≤ 26) : (x.set d v).regs r = x.regs r :=
  Data.set_regs_of_ne (fun h : r = d => by rw [h] at hr; omega) v

private theorem holdsPows_of_eq {f : RectCallFrame} {x y : Data 48}
    (hx : HoldsPows f x) (heq : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 24 → y.regs r = x.regs r) :
    HoldsPows f y := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq rN (by decide) (by decide)]; exact hx.args.1
  · rw [heq rD (by decide) (by decide)]; exact hx.args.2.1
  · rw [heq rLevel (by decide) (by decide)]; exact hx.args.2.2.1
  · rw [heq rLeftPtr (by decide) (by decide)]; exact hx.args.2.2.2.1
  · rw [heq rRightPtr (by decide) (by decide)]; exact hx.args.2.2.2.2.1
  · rw [heq rOutPtr (by decide) (by decide)]; exact hx.args.2.2.2.2.2.1
  · rw [heq rScratchPtr (by decide) (by decide)]; exact hx.args.2.2.2.2.2.2
  · rw [heq Internal.rL (by decide) (by decide)]; exact hx.rL_eq
  · rw [heq Internal.rPow2 (by decide) (by decide)]; exact hx.rPow2_eq
  · rw [heq Internal.rPow7 (by decide) (by decide)]; exact hx.rPow7_eq
  · rw [heq Internal.rPow10 (by decide) (by decide)]; exact hx.rPow10_eq
  · rw [heq Internal.rPow3 (by decide) (by decide)]; exact hx.rPow3_eq
  · rw [heq Internal.rBuf0 (by decide) (by decide)]; exact hx.rBuf0_eq
  · rw [heq Internal.rBuf1 (by decide) (by decide)]; exact hx.rBuf1_eq
  · rw [heq Internal.rBuf2 (by decide) (by decide)]; exact hx.rBuf2_eq
  · rw [heq Internal.rMaskTbl (by decide) (by decide)]; exact hx.rMaskTbl_eq

private theorem exec_phase1MaskCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hp : HoldsPows f x) :
    ∃ y, ExecWithin w Internal.phase1MaskCode x y
        (26 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 32) ∧
      HoldsSession f y ∧
      Modifies (maskBlock f).footprint x.mem y.mem ∧
      ∀ m < 2 ^ (10 * f.level),
        y.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
          if population (10 * f.level) m = f.level then
            prefixCount (10 * f.level) f.level m
          else 2 ^ (10 * f.level) := by
  set L := 10 * f.level
  set k := f.level
  set mtBase := f.scratchPtr + 3 * 10 ^ L
  have h2le10 : 2 ^ L ≤ 10 ^ L := two_pow_le_ten_pow L
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow k
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit_all : ∀ v, v ≤ 16 * widthEnv f → Fits w v := fun v hv => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := hfit_all 0 (by omega)
  have hfit1 : Fits w 1 := hfit_all 1 (by unfold widthEnv; omega)
  have hfit2 : Fits w 2 := hfit_all 2 (by unfold widthEnv; omega)
  unfold Internal.phase1MaskCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hfit0, hfit1, hfit2]
  -- Inner popcount loop helper
  have hpopLoop : ∀ (z : Data 48) (m : ℕ),
      m < 2 ^ L →
      HoldsPows f z →
      z.regs Internal.rI = m →
      z.regs Internal.rJ = 0 →
      z.regs Internal.rTmp = m →
      z.regs Internal.rWt = 0 →
      z.regs Internal.rT0 = 2 →
      z.regs Internal.rT1 = 1 →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rJ Internal.rL) ram[
            Internal.rTmp2 ← Internal.rTmp % Internal.rT0;
            Internal.rWt ← Internal.rWt + Internal.rTmp2;
            Internal.rTmp ← Internal.rTmp / Internal.rT0;
            Internal.rJ ← Internal.rJ + Internal.rT1 ])
          z y (L * 6 + 2) ∧
        y.mem = z.mem ∧ HoldsPows f y ∧
        y.regs Internal.rI = m ∧ y.regs Internal.rVal = z.regs Internal.rVal ∧
        y.regs Internal.rWt = population L m ∧
        y.regs Internal.rT0 = 2 ∧ y.regs Internal.rT1 = 1 := by
    intro z m hm hzp hzI hzJ hzTmp hzWt hzT0 hzT1
    let I : ℕ × ℕ → Data 48 → Prop := fun st s =>
      st.1 ≤ L ∧ st.2 ≤ m ∧ s.mem = z.mem ∧ HoldsPows f s ∧
      s.regs Internal.rI = m ∧ s.regs Internal.rVal = z.regs Internal.rVal ∧
      s.regs Internal.rJ = st.1 ∧ s.regs Internal.rTmp = st.2 ∧
      s.regs Internal.rWt + population (L - st.1) st.2 = population L m ∧
      s.regs Internal.rWt ≤ st.1 ∧
      s.regs Internal.rT0 = 2 ∧ s.regs Internal.rT1 = 1
    obtain ⟨st', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 4) (cond := .lt Internal.rJ Internal.rL)
        I (fun st => L - st.1)
        (fun st s hI hc => by
          rcases hI with ⟨hjle, htle, hsm, hsp, hsI, hsVal, hsJ, hsTmp, hpopInv, hwtLe, hsT0, hsT1⟩
          have hjlt : st.1 < L := by
            dsimp only [Cond.Holds] at hc; rw [hsJ, hsp.rL_eq] at hc; exact hc
          have hfmod : Fits w (st.2 % 2) := hfit_all _ (by unfold widthEnv; omega)
          have hfwt : Fits w (s.regs Internal.rWt + st.2 % 2) := hfit_all _ (by omega)
          have hfdiv : Fits w (st.2 / 2) := hfit_all _ (by omega)
          have hfj : Fits w (st.1 + 1) := hfit_all _ (by omega)
          refine ⟨(st.1 + 1, st.2 / 2), ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rTmp2 ← Internal.rTmp % Internal.rT0;
              Internal.rWt ← Internal.rWt + Internal.rTmp2;
              Internal.rTmp ← Internal.rTmp / Internal.rT0;
              Internal.rJ ← Internal.rJ + Internal.rT1 ] s y' 4 ∧ I (st.1 + 1, st.2 / 2) y' := by
            wram_exec [hsTmp, hsT0, hsT1, hsJ, hfmod, hfwt, hfdiv, hfj]
            refine ⟨hjlt, by omega, hsm, holdsPows_of_eq hsp (fun r _ hr2 => by
              rw [set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2,
                set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2]),
              by wram_simp [hsI], by wram_simp [hsVal], by wram_simp, by wram_simp, ?_, ?_,
              by wram_simp [hsT0], by wram_simp [hsT1]⟩
            · wram_simp
              have hsub : L - st.1 = (L - (st.1 + 1)) + 1 := by omega
              rw [hsub, population_succ] at hpopInv
              omega
            · wram_simp; omega
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := (0, m)) (x := z)
        ⟨Nat.zero_le _, le_refl _, rfl, hzp, hzI, rfl, hzJ, hzTmp,
          by rw [hzWt, Nat.zero_add, Nat.sub_zero], by rw [hzWt], hzT0, hzT1⟩
    rcases hIy with ⟨hjle, _, hym, hyp, hyI, hyVal, hyJ, _, hpopInv, _, hyT0, hyT1⟩
    have hj_eq : st'.1 = L := by
      dsimp only [Cond.Holds] at hexit; rw [hyJ, hyp.rL_eq] at hexit; omega
    have hwt_eq : y.regs Internal.rWt = population L m := by
      rw [hj_eq, Nat.sub_self, population_zero, Nat.add_zero] at hpopInv; exact hpopInv
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hym, hyp, hyI, hyVal, hwt_eq, hyT0, hyT1⟩
  -- Outer loop: populate maskTbl[0..2^L-1]
  have hmaskLoop : ∀ z : Data 48,
      z.mem = x.mem → HoldsPows f z →
      z.regs Internal.rI = 0 → z.regs Internal.rVal = 0 →
      z.regs Internal.rT0 = 2 → z.regs Internal.rT1 = 1 →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rI Internal.rPow2) ram[
            Internal.rJ ← #0; Internal.rTmp ← Internal.rI; Internal.rWt ← #0;
            while Internal.rJ < Internal.rL do [
              Internal.rTmp2 ← Internal.rTmp % Internal.rT0;
              Internal.rWt ← Internal.rWt + Internal.rTmp2;
              Internal.rTmp ← Internal.rTmp / Internal.rT0;
              Internal.rJ ← Internal.rJ + Internal.rT1 ];
            Internal.rAddr ← Internal.rMaskTbl + Internal.rI;
            if Internal.rWt = rLevel then [
              *Internal.rAddr ← Internal.rVal;
              Internal.rVal ← Internal.rVal + Internal.rT1 ]
            else [
              *Internal.rAddr ← Internal.rPow2 ];
            Internal.rI ← Internal.rI + Internal.rT1 ])
          z y (2 ^ L * (L * 6 + 15) + 2) ∧
        HoldsPows f y ∧ Modifies (maskBlock f).footprint x.mem y.mem ∧
        y.regs Internal.rVal = (10 * k).choose k ∧ y.regs Internal.rT1 = 1 ∧
        ∀ m < 2 ^ L, y.mem (mtBase + m) =
          if population L m = k then prefixCount L k m else 2 ^ L := by
    intro z hzm hzp hzI hzVal hzT0 hzT1
    let I : ℕ → Data 48 → Prop := fun m s =>
      m ≤ 2 ^ L ∧ HoldsPows f s ∧ Modifies (maskBlock f).footprint x.mem s.mem ∧
      s.regs Internal.rI = m ∧ s.regs Internal.rVal = prefixCount L k m ∧
      s.regs Internal.rT0 = 2 ∧ s.regs Internal.rT1 = 1 ∧
      ∀ j < m, s.mem (mtBase + j) = if population L j = k then prefixCount L k j else 2 ^ L
    obtain ⟨m', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := L * 6 + 13) (cond := .lt Internal.rI Internal.rPow2)
        I (fun m => 2 ^ L - m)
        (fun m s hI hc => by
          rcases hI with ⟨hmle, hsp, hmod, hsI, hsVal, hsT0, hsT1, htbl⟩
          have hmlt : m < 2 ^ L := by
            dsimp only [Cond.Holds] at hc; rw [hsI, hsp.rPow2_eq] at hc; exact hc
          have hmr_le : prefixCount L k m ≤ m := prefixCount_le L k m
          have hfaddr : Fits w (mtBase + m) := hfit_all _ (by omega)
          have hfm1 : Fits w (m + 1) := hfit_all _ (by omega)
          have hfc1 : Fits w (prefixCount L k m + 1) := hfit_all _ (by omega)
          refine ⟨m + 1, ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rJ ← #0; Internal.rTmp ← Internal.rI; Internal.rWt ← #0;
              while Internal.rJ < Internal.rL do [
                Internal.rTmp2 ← Internal.rTmp % Internal.rT0;
                Internal.rWt ← Internal.rWt + Internal.rTmp2;
                Internal.rTmp ← Internal.rTmp / Internal.rT0;
                Internal.rJ ← Internal.rJ + Internal.rT1 ];
              Internal.rAddr ← Internal.rMaskTbl + Internal.rI;
              if Internal.rWt = rLevel then [
                *Internal.rAddr ← Internal.rVal;
                Internal.rVal ← Internal.rVal + Internal.rT1 ]
              else [
                *Internal.rAddr ← Internal.rPow2 ];
              Internal.rI ← Internal.rI + Internal.rT1 ] s y' (L * 6 + 13) ∧
              I (m + 1) y' := by
            refine (WP.seq ?_).exists_execWithin
            wram_exec [hsI, hfit0]
            wram_call (hpopLoop _ m hmlt
              (holdsPows_of_eq hsp (fun r _ hr2 => by
                rw [set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2,
                  set_regs_of_le24 (by decide) hr2]))
              (by wram_simp [hsI]) (by wram_simp) (by wram_simp) (by wram_simp)
              (by wram_simp [hsT0]) (by wram_simp [hsT1]))
              with z1 ⟨hz1m, hz1p, hz1I, hz1Val, hz1Wt, hz1T0, hz1T1⟩
            have hz1Val' : z1.regs Internal.rVal = prefixCount L k m := by
              rw [hz1Val]; wram_simp [hsVal]
            have hmt_mem : mtBase + m ∈ (maskBlock f).footprint := by
              simp only [Block.mem_footprint, Block.Owns, maskBlock]
              dsimp only [mtBase, L] at hmlt ⊢
              exact ⟨by omega, by omega⟩
            wram_exec [hz1p.rMaskTbl_eq, hz1I, hz1Wt, hz1p.args.2.2.1, hz1Val', hz1T1,
              hz1p.rPow2_eq, hfaddr, hfc1, hfm1]
            · -- population L m = k
              refine ⟨hmlt, holdsPows_of_eq hz1p (fun r _ hr2 => by
                rw [set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2,
                  Data.write_regs, set_regs_of_le24 (by decide) hr2]),
                ?_, by wram_simp, ?_, by wram_simp [hz1T0], by wram_simp [hz1T1], ?_⟩
              · intro a ha
                have hne : a ≠ mtBase + m := fun heq => ha (heq ▸ hmt_mem)
                wram_simp [hne, hz1m]
                exact hmod a ha
              · wram_simp [prefixCount_succ]; dsimp only [k] at *; simp only [hc, ↓reduceIte]
              · intro j hj
                by_cases hjm : j = m
                · subst hjm; wram_simp; dsimp only [k] at *; simp only [hc, ↓reduceIte]
                · have hne : mtBase + j ≠ mtBase + m := by omega
                  wram_simp [hne, hz1m]
                  exact htbl j (by omega)
            · -- population L m ≠ k
              refine ⟨hmlt, holdsPows_of_eq hz1p (fun r _ hr2 => by
                rw [set_regs_of_le24 (by decide) hr2, Data.write_regs,
                  set_regs_of_le24 (by decide) hr2]),
                ?_, by wram_simp, ?_, by wram_simp [hz1T0], by wram_simp [hz1T1], ?_⟩
              · intro a ha
                have hne : a ≠ mtBase + m := fun heq => ha (heq ▸ hmt_mem)
                wram_simp [hne, hz1m]
                exact hmod a ha
              · wram_simp [hz1Val', prefixCount_succ]
                dsimp only [k] at *
                simp only [hc, ↓reduceIte, Nat.add_zero]
              · intro j hj
                by_cases hjm : j = m
                · subst hjm; wram_simp; dsimp only [L, k] at *; simp only [hc, ↓reduceIte]
                · have hne : mtBase + j ≠ mtBase + m := by omega
                  wram_simp [hne, hz1m]
                  exact htbl j (by omega)
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := 0) (x := z)
        ⟨Nat.zero_le _, hzp, hzm ▸ Modifies.refl _ _, hzI,
          by rw [hzVal, prefixCount_zero], hzT0, hzT1, fun _ hj => by omega⟩
    rcases hIy with ⟨hmle, hyp, hmod, hyI, hyVal, _, hyT1, htbl⟩
    have hm_eq : m' = 2 ^ L := by
      dsimp only [Cond.Holds] at hexit; rw [hyI, hyp.rPow2_eq] at hexit; dsimp only [L] at *; omega
    subst hm_eq
    rw [prefixCount_full] at hyVal
    dsimp only [Cslib.Algorithms.MatrixMultiplication.Schonhage.K] at hyVal
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hyp, hmod, hyVal, hyT1, htbl⟩
  wram_call (hmaskLoop _ rfl
      (holdsPows_of_eq hp (fun r _ hr2 => by
        rw [set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2,
          set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2]))
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp))
    with y1 ⟨hy1p, hy1mod, hy1Val, hy1T1, hy1tbl⟩
  have hch_le : (10 * k).choose k ≤ 2 ^ L := by
    simpa only [prefixCount_full, Cslib.Algorithms.MatrixMultiplication.Schonhage.K] using
      prefixCount_le L k (2 ^ L)
  have hwe4 : 4 ≤ widthEnv f := by unfold widthEnv; omega
  have hfch1 : Fits w ((10 * k).choose k + 1) := hfit_all _ (by omega)
  wram_exec [hy1Val, hy1T1, hfit0, hfit1, hfch1]
  -- Sqrt loop: compute s = Nat.sqrt ((10 * k).choose k)
  set C := (10 * k).choose k
  set sTarget := Nat.sqrt C
  have hsTarget_le : sTarget ≤ 2 ^ L := (Nat.sqrt_le_self C).trans hch_le
  have hsqrtLoop : ∀ z : Data 48,
      z.mem = y1.mem → HoldsPows f z →
      z.regs Internal.rS = 0 → z.regs Internal.rTmp = 1 →
      z.regs Internal.rTmp2 = C + 1 → z.regs Internal.rT1 = 1 →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rTmp Internal.rTmp2) ram[
            Internal.rS ← Internal.rS + Internal.rT1;
            Internal.rTmp3 ← Internal.rS + Internal.rT1;
            Internal.rTmp ← Internal.rTmp3 * Internal.rTmp3 ])
          z y (sTarget * 5 + 2) ∧
        y.mem = y1.mem ∧ HoldsPows f y ∧ y.regs Internal.rS = sTarget := by
    intro z hzm hzp hzS hzTmp hzTmp2 hzT1
    let I : ℕ → Data 48 → Prop := fun s st =>
      s ≤ sTarget ∧ st.mem = y1.mem ∧ HoldsPows f st ∧
      st.regs Internal.rS = s ∧ st.regs Internal.rTmp = (s + 1) * (s + 1) ∧
      st.regs Internal.rTmp2 = C + 1 ∧ st.regs Internal.rT1 = 1
    obtain ⟨s', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 3) (cond := .lt Internal.rTmp Internal.rTmp2)
        I (fun s => sTarget - s)
        (fun s st hI hc => by
          rcases hI with ⟨hsle, hsm, hsp, hsS, hsTmp, hsTmp2, hsT1⟩
          have hlt : (s + 1) * (s + 1) ≤ C := by
            dsimp only [Cond.Holds] at hc; rw [hsTmp, hsTmp2] at hc; omega
          have hs1_le : s + 1 ≤ sTarget := Nat.le_sqrt.mpr hlt
          have hfs1 : Fits w (s + 1) := hfit_all _ (by omega)
          have hfs2 : Fits w (s + 1 + 1) := hfit_all _ (by omega)
          have hfsq : Fits w ((s + 1 + 1) * (s + 1 + 1)) := by
            have hbound : (s + 1 + 1) * (s + 1 + 1) ≤ 4 * (C + 1) := by
              have hss : s * s ≤ C := by
                have hsqC : sTarget * sTarget ≤ C := Nat.sqrt_le C
                have : s * s ≤ sTarget * sTarget := Nat.mul_le_mul hsle hsle
                omega
              nlinarith
            have hC2 : C ≤ 2 ^ L := hch_le
            exact hfit_all _ (by omega)
          refine ⟨s + 1, ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rS ← Internal.rS + Internal.rT1;
              Internal.rTmp3 ← Internal.rS + Internal.rT1;
              Internal.rTmp ← Internal.rTmp3 * Internal.rTmp3 ] st y' 3 ∧ I (s + 1) y' := by
            wram_exec [hsS, hsT1, hfs1, hfs2, hfsq]
            refine ⟨hs1_le, hsm, holdsPows_of_eq hsp (fun r _ hr2 => by
              rw [set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2,
                set_regs_of_le24 (by decide) hr2]),
              by wram_simp, by wram_simp, by wram_simp [hsTmp2], by wram_simp [hsT1]⟩
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := 0) (x := z)
        ⟨Nat.zero_le _, hzm, hzp, hzS, hzTmp, hzTmp2, hzT1⟩
    rcases hIy with ⟨hsle, hym, hyp, hyS, hyTmp, hyTmp2, _⟩
    have hs_eq : s' = sTarget := by
      dsimp only [Cond.Holds] at hexit; rw [hyTmp, hyTmp2] at hexit
      have hgt : C < (s' + 1) * (s' + 1) := by omega
      by_contra hne
      have hle : s' + 1 ≤ sTarget := by omega
      have hsq1 : (s' + 1) * (s' + 1) ≤ sTarget * sTarget := Nat.mul_le_mul hle hle
      have hsq2 : sTarget * sTarget ≤ C := Nat.sqrt_le C
      omega
    subst hs_eq
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hym, hyp, hyS⟩
  wram_call (hsqrtLoop _ rfl
      (holdsPows_of_eq hy1p (fun r _ hr2 => by
        rw [set_regs_of_le24 (by decide) hr2, set_regs_of_le24 (by decide) hr2,
          set_regs_of_le24 (by decide) hr2]))
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp [hy1T1]))
    with y2 ⟨hy2m, hy2p, hy2S⟩
  have hfs2 : Fits w (sTarget * sTarget) := hfit_all _ (by
    have hsq : sTarget * sTarget ≤ C := Nat.sqrt_le C
    have hC2 : C ≤ 2 ^ L := hch_le
    omega)
  wram_exec [hy2S, hfs2]
  refine ⟨?_, ⟨holdsPows_of_eq hy2p (fun r _ hr2 => by
      rw [set_regs_of_le24 (by decide) hr2]),
    by wram_simp [hy2S]; rfl, by wram_simp; rfl⟩, ?_, ?_⟩
  · have hbound1 : 2 ^ L * (L * 6 + 15) + sTarget * 5 ≤ 26 * (L + 1) * 10 ^ L := by
      have h1 : 2 ^ L * (L * 6 + 15) ≤ 10 ^ L * (L * 6 + 15) := Nat.mul_le_mul_right _ h2le10
      have h2 : sTarget * 5 ≤ 10 ^ L * 5 := Nat.mul_le_mul_right _ (hsTarget_le.trans h2le10)
      nlinarith
    omega
  · simpa only [Data.set_mem, hy2m] using hy1mod
  · intro m hm
    simpa only [Data.set_mem, hy2m] using hy1tbl m hm

private theorem preserves_decode7Code :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → Internal.decode7Code.Preserves r := by
  decide

private theorem preserves_packLeftLookupCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → Internal.packLeftLookupCode.Preserves r := by
  decide

private theorem preserves_packRightLookupCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → Internal.packRightLookupCode.Preserves r := by
  decide

private theorem preserves_phase2PackLeftCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → Internal.phase2PackLeftCode.Preserves r := by
  decide

private theorem preserves_phase3PackRightCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → Internal.phase3PackRightCode.Preserves r := by
  decide

private def DecInitBase (L idx : ℕ) (m : ℕ → ℕ) (z : Data 48) : Prop :=
  z.mem = m ∧ z.regs Internal.rL = L ∧ z.regs Internal.rJ = 0 ∧ z.regs Internal.rTmp = idx ∧
  z.regs Internal.rWt = 0 ∧ z.regs Internal.rMask = 0 ∧ z.regs Internal.rBitPow = 1 ∧
  z.regs Internal.rI0 = 0 ∧ z.regs Internal.rPow3Acc = 1

private theorem exec_decode7BranchCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {j dig : ℕ} {d : Dec7} (x : Data 48)
    (hjlt : j < 10 * f.level) (hdig : dig < 7)
    (hwtLe : d.wt ≤ j) (hmaskLt : d.mask < 2 ^ j) (hbpEq : d.bitPow = 2 ^ j)
    (hp3Eq : d.pow3 = 3 ^ (j - d.wt)) (hi0Lt : d.i0 < d.pow3)
    (hp4Eq : d.pow4 = 4 ^ d.wt) (hqLt : d.q < d.pow4)
    (hxDig : x.regs Internal.rDig = dig) (hxWt : x.regs Internal.rWt = d.wt)
    (hxMask : x.regs Internal.rMask = d.mask) (hxBP : x.regs Internal.rBitPow = d.bitPow)
    (hxI0 : x.regs Internal.rI0 = d.i0) (hxP3 : x.regs Internal.rPow3Acc = d.pow3)
    (hxQ : x.regs Internal.rQ = d.q) (hxP4 : x.regs Internal.rPow4Acc = d.pow4)
    (hxT1 : x.regs Internal.rT1 = 3) (hxT2 : x.regs Internal.rT2 = 4)
    (hxT3 : x.regs Internal.rT3 = 1) :
    ∃ y, ExecWithin w Internal.decode7BranchCode x y 8 ∧
      y.mem = x.mem ∧
      y.regs Internal.rL = x.regs Internal.rL ∧
      y.regs Internal.rJ = x.regs Internal.rJ ∧
      y.regs Internal.rTmp = x.regs Internal.rTmp ∧
      y.regs Internal.rT0 = x.regs Internal.rT0 ∧
      y.regs Internal.rT1 = 3 ∧ y.regs Internal.rT2 = 4 ∧ y.regs Internal.rT3 = 1 ∧
      y.regs Internal.rBitPow = d.bitPow ∧
      y.regs Internal.rWt = (dec7Step d dig).wt ∧
      y.regs Internal.rMask = (dec7Step d dig).mask ∧
      y.regs Internal.rI0 = (dec7Step d dig).i0 ∧
      y.regs Internal.rPow3Acc = (dec7Step d dig).pow3 ∧
      y.regs Internal.rQ = (dec7Step d dig).q ∧
      y.regs Internal.rPow4Acc = (dec7Step d dig).pow4 := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have h2j : 2 ^ j ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have h3j : 3 ^ (j - d.wt) ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have h4j : 4 ^ d.wt ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  by_cases hlt : dig < 3
  · have hdig_p3 : dig * d.pow3 ≤ 2 * 10 ^ L := Nat.mul_le_mul (by omega) (hp3Eq ▸ h3j)
    have hfp3m : Fits w (dig * d.pow3) := hfit_all _ (by omega)
    have hfi0n : Fits w (d.i0 + dig * d.pow3) := hfit_all _ (by
      have : d.i0 < 10 ^ L := lt_of_lt_of_le hi0Lt (hp3Eq ▸ h3j); omega)
    have hfp3n : Fits w (d.pow3 * 3) := hfit_all _ (by
      have : d.pow3 ≤ 10 ^ L := hp3Eq ▸ h3j; omega)
    unfold dec7Step; simp only [hlt, ↓reduceIte]
    wram_exec [Internal.decode7BranchCode, hxDig, hxT1, hlt, hxP3, hxI0, hfp3m, hfi0n, hfp3n]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hxT1], by wram_simp [hxT2], by wram_simp [hxT3], by wram_simp [hxBP],
      by wram_simp [hxWt], by wram_simp [hxMask], by wram_simp, by wram_simp,
      by wram_simp [hxQ], by wram_simp [hxP4]⟩
  · have hfwt1 : Fits w (d.wt + 1) := hfit_all _ (by omega)
    have hfm1 : Fits w (d.mask + d.bitPow) := hfit_all _ (by omega)
    have hfd3 : Fits w (dig - 3) := hfit_all _ (by omega)
    have hdig_p4 : (dig - 3) * d.pow4 ≤ 3 * 10 ^ L :=
      Nat.mul_le_mul (by omega) (hp4Eq ▸ h4j)
    have hfp4m : Fits w ((dig - 3) * d.pow4) := hfit_all _ (by omega)
    have hfqn : Fits w (d.q + (dig - 3) * d.pow4) := hfit_all _ (by
      have : d.q < 10 ^ L := lt_of_lt_of_le hqLt (hp4Eq ▸ h4j); omega)
    have hfp4n : Fits w (d.pow4 * 4) := hfit_all _ (by
      have : d.pow4 ≤ 10 ^ L := hp4Eq ▸ h4j; omega)
    unfold dec7Step; simp only [hlt, ↓reduceIte]
    wram_exec [Internal.decode7BranchCode, hxDig, hxT1, hlt, hxWt, hxT3, hxMask, hxBP, hxP4, hxQ,
      hxT2, hfwt1, hfm1, hfd3, hfp4m, hfqn, hfp4n]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hxT1], by wram_simp [hxT2], by wram_simp [hxT3], by wram_simp [hxBP],
      by wram_simp, by wram_simp, by wram_simp [hxI0], by wram_simp [hxP3],
      by wram_simp, by wram_simp⟩

private theorem dec7Step_props {j dig : ℕ} {d : Dec7} (hdig : dig < 7)
    (hwtLe : d.wt ≤ j) (hmaskLt : d.mask < 2 ^ j) (hbpEq : d.bitPow = 2 ^ j)
    (hp3Eq : d.pow3 = 3 ^ (j - d.wt)) (hi0Lt : d.i0 < d.pow3)
    (hp4Eq : d.pow4 = 4 ^ d.wt) (hqLt : d.q < d.pow4) :
    let d' := dec7Step d dig
    d'.bitPow = d.bitPow + d.bitPow ∧
    d'.wt ≤ j + 1 ∧ d'.mask < 2 ^ (j + 1) ∧ d'.bitPow = 2 ^ (j + 1) ∧
    d'.pow3 = 3 ^ (j + 1 - d'.wt) ∧ d'.i0 < d'.pow3 ∧
    d'.pow4 = 4 ^ d'.wt ∧ d'.q < d'.pow4 := by
  by_cases hlt : dig < 3
  · unfold dec7Step; simp only [hlt, ↓reduceIte]
    have hmul : dig * d.pow3 ≤ 2 * d.pow3 := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - d.wt = (j - d.wt) + 1 by omega, Nat.pow_succ],
      by omega, hp4Eq, hqLt⟩
  · unfold dec7Step; simp only [hlt, ↓reduceIte]
    have hmul : (dig - 3) * d.pow4 ≤ 3 * d.pow4 := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - (d.wt + 1) = j - d.wt by omega],
      hi0Lt, by rw [hp4Eq, Nat.pow_succ], by omega⟩

private theorem exec_decode7Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hs : HoldsSession f x) {idx : ℕ}
    (hidx : idx < 7 ^ (10 * f.level)) (hxI : x.regs Internal.rI = idx) :
    ∃ y, ExecWithin w Internal.decode7Code x y (16 * (10 * f.level) + 18) ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs Internal.rI = idx ∧
      y.regs Internal.rWt = (decode7 (10 * f.level) idx).wt ∧
      y.regs Internal.rMask = (decode7 (10 * f.level) idx).mask ∧
      y.regs Internal.rI0 = (decode7 (10 * f.level) idx).i0 ∧
      y.regs Internal.rQ = (decode7 (10 * f.level) idx).q := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have h7le10 : 7 ^ L ≤ 10 ^ L := seven_pow_le_ten_pow L
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hinitA : ∃ z1, ExecWithin w Internal.decode7InitA x z1 7 ∧ DecInitBase L idx x.mem z1 := by
    wram_exec [Internal.decode7InitA, hxI, fits_const hw (c := 0) (by decide),
      fits_const hw (c := 1) (by decide)]
    exact ⟨rfl, by wram_simp [hs.rL_eq]; rfl, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  have hinitB : ∀ z1 : Data 48, DecInitBase L idx x.mem z1 →
      ∃ z2, ExecWithin w Internal.decode7InitB z1 z2 6 ∧ DecInitBase L idx x.mem z2 ∧
        z2.regs Internal.rQ = 0 ∧ z2.regs Internal.rPow4Acc = 1 ∧ z2.regs Internal.rT0 = 7 ∧
        z2.regs Internal.rT1 = 3 ∧ z2.regs Internal.rT2 = 4 ∧ z2.regs Internal.rT3 = 1 := by
    rintro z1 ⟨hm, hL, hJ, hTmp, hWt, hMask, hBP, hI0, hP3⟩
    wram_exec [Internal.decode7InitB, fits_const hw (c := 0) (by decide),
      fits_const hw (c := 1) (by decide), fits_const hw (c := 3) (by decide),
      fits_const hw (c := 4) (by decide), fits_const hw (c := 7) (by decide)]
    exact ⟨⟨hm, by wram_simp [hL], by wram_simp [hJ], by wram_simp [hTmp], by wram_simp [hWt],
      by wram_simp [hMask], by wram_simp [hBP], by wram_simp [hI0], by wram_simp [hP3]⟩,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  let I : ℕ × ℕ × Dec7 → Data 48 → Prop := fun st s =>
    st.1 ≤ L ∧ st.2.1 ≤ idx ∧ s.mem = x.mem ∧ s.regs Internal.rL = L ∧
    s.regs Internal.rJ = st.1 ∧ s.regs Internal.rTmp = st.2.1 ∧
    s.regs Internal.rWt = st.2.2.wt ∧ s.regs Internal.rMask = st.2.2.mask ∧
    s.regs Internal.rBitPow = st.2.2.bitPow ∧ s.regs Internal.rI0 = st.2.2.i0 ∧
    s.regs Internal.rPow3Acc = st.2.2.pow3 ∧ s.regs Internal.rQ = st.2.2.q ∧
    s.regs Internal.rPow4Acc = st.2.2.pow4 ∧
    s.regs Internal.rT0 = 7 ∧ s.regs Internal.rT1 = 3 ∧
    s.regs Internal.rT2 = 4 ∧ s.regs Internal.rT3 = 1 ∧
    dec7Loop (L - st.1) st.2.1 st.2.2 = decode7 L idx ∧
    st.2.2.wt ≤ st.1 ∧ st.2.2.mask < 2 ^ st.1 ∧ st.2.2.bitPow = 2 ^ st.1 ∧
    st.2.2.pow3 = 3 ^ (st.1 - st.2.2.wt) ∧ st.2.2.i0 < st.2.2.pow3 ∧
    st.2.2.pow4 = 4 ^ st.2.2.wt ∧ st.2.2.q < st.2.2.pow4
  have hloop : ∀ z : Data 48, I (0, idx, ⟨0, 0, 1, 0, 1, 0, 1⟩) z →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rJ Internal.rL) ram[
            Internal.rDig ← Internal.rTmp % Internal.rT0;
            Internal.rTmp ← Internal.rTmp / Internal.rT0;
            ⟪Internal.decode7BranchCode⟫;
            Internal.rBitPow ← Internal.rBitPow + Internal.rBitPow;
            Internal.rJ ← Internal.rJ + Internal.rT3 ])
          z y (L * 14 + 2) ∧
        y.mem = x.mem ∧
        y.regs Internal.rWt = (decode7 L idx).wt ∧
        y.regs Internal.rMask = (decode7 L idx).mask ∧
        y.regs Internal.rI0 = (decode7 L idx).i0 ∧
        y.regs Internal.rQ = (decode7 L idx).q := by
    intro z hIz
    obtain ⟨st', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 12) (cond := .lt Internal.rJ Internal.rL)
        I (fun st => L - st.1)
        (fun ⟨j, tmp, d⟩ s hI hc => by
          rcases hI with ⟨hjle, htle, hsm, hsL, hsJ, hsTmp, hsWt, hsMask, hsBP, hsI0, hsP3,
            hsQ, hsP4, hsT0, hsT1, hsT2, hsT3, hloopEq, hwtLe, hmaskLt, hbpEq, hp3Eq, hi0Lt,
            hp4Eq, hqLt⟩
          have hjlt : j < L := by
            dsimp only [Cond.Holds] at hc; rw [hsJ, hsL] at hc; exact hc
          have h2j : 2 ^ j ≤ 10 ^ L :=
            (Nat.pow_le_pow_right (by decide) hjle).trans (two_pow_le_ten_pow L)
          have h7d : tmp % 7 < 7 := Nat.mod_lt _ (by decide)
          have hdiv_le : tmp / 7 ≤ tmp := Nat.div_le_self _ _
          have hidx10 : idx < 10 ^ L := lt_of_lt_of_le hidx h7le10
          have hfmod : Fits w (tmp % 7) := hfit_all _ (by omega)
          have hfdiv : Fits w (tmp / 7) := hfit_all _ (by
            have h1 : tmp / 7 ≤ widthEnv f :=
              hdiv_le.trans (htle.trans (hidx10.le.trans h10_le))
            omega)
          have hbp_le : d.bitPow ≤ 10 ^ L := hbpEq ▸ h2j
          have hfbp2 : Fits w (d.bitPow + d.bitPow) := hfit_all _ (by omega)
          have hfj1 : Fits w (j + 1) := hfit_all _ (by omega)
          have hloopNext : dec7Loop (L - (j + 1)) (tmp / 7) (dec7Step d (tmp % 7)) =
              decode7 L idx := by
            have hsub : L - j = (L - (j + 1)) + 1 := by omega
            rw [hsub, dec7Loop] at hloopEq
            exact hloopEq
          have hdp := dec7Step_props h7d hwtLe hmaskLt hbpEq hp3Eq hi0Lt hp4Eq hqLt
          simp only at hdp
          refine ⟨(j + 1, tmp / 7, dec7Step d (tmp % 7)), ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rDig ← Internal.rTmp % Internal.rT0;
              Internal.rTmp ← Internal.rTmp / Internal.rT0;
              ⟪Internal.decode7BranchCode⟫;
              Internal.rBitPow ← Internal.rBitPow + Internal.rBitPow;
              Internal.rJ ← Internal.rJ + Internal.rT3 ] s y' 12 ∧
              I (j + 1, tmp / 7, dec7Step d (tmp % 7)) y' := by
            refine (WP.seq ?_).exists_execWithin
            wram_exec [hsTmp, hsT0, hfmod, hfdiv]
            wram_call (exec_decode7BranchCode hw _ hjlt h7d hwtLe hmaskLt hbpEq hp3Eq hi0Lt
              hp4Eq hqLt (by wram_simp) (by wram_simp [hsWt]) (by wram_simp [hsMask])
              (by wram_simp [hsBP]) (by wram_simp [hsI0]) (by wram_simp [hsP3])
              (by wram_simp [hsQ]) (by wram_simp [hsP4]) (by wram_simp [hsT1])
              (by wram_simp [hsT2]) (by wram_simp [hsT3]))
              with z1 ⟨hz1m, hz1L, hz1J, hz1Tmp, hz1T0, hz1T1, hz1T2, hz1T3, hz1BP, hz1Wt,
                hz1Mask, hz1I0, hz1P3, hz1Q, hz1P4⟩
            have hz1L' : z1.regs Internal.rL = L := by rw [hz1L]; wram_simp [hsL]
            have hz1J' : z1.regs Internal.rJ = j := by rw [hz1J]; wram_simp [hsJ]
            have hz1Tmp' : z1.regs Internal.rTmp = tmp / 7 := by rw [hz1Tmp]; wram_simp
            have hz1T0' : z1.regs Internal.rT0 = 7 := by rw [hz1T0]; wram_simp [hsT0]
            wram_exec [hz1BP, hfbp2, hz1J', hz1T3, hfj1]
            exact ⟨hjlt, Nat.le_trans hdiv_le htle, by wram_simp [hz1m, hsm], by wram_simp [hz1L'],
              by wram_simp, by wram_simp [hz1Tmp'], by wram_simp [hz1Wt], by wram_simp [hz1Mask],
              by wram_simp; exact hdp.1.symm, by wram_simp [hz1I0], by wram_simp [hz1P3],
              by wram_simp [hz1Q], by wram_simp [hz1P4], by wram_simp [hz1T0'],
              by wram_simp [hz1T1], by wram_simp [hz1T2], by wram_simp [hz1T3], hloopNext,
              hdp.2.1, hdp.2.2.1, hdp.2.2.2.1, hdp.2.2.2.2.1, hdp.2.2.2.2.2.1,
              hdp.2.2.2.2.2.2.1, hdp.2.2.2.2.2.2.2⟩
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := (0, idx, ⟨0, 0, 1, 0, 1, 0, 1⟩)) (x := z) hIz
    rcases hIy with ⟨hjle, _, hym, hyL, hyJ, _, hyWt, hyMask, _, hyI0, _, hyQ, _, _, _, _, _,
      hloopEq, _, _, _, _, _, _, _⟩
    have hj_eq : st'.1 = L := by
      dsimp only [Cond.Holds] at hexit; rw [hyJ, hyL] at hexit; omega
    rw [hj_eq, Nat.sub_self, dec7Loop] at hloopEq
    rw [← hloopEq]
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hym, hyWt, hyMask, hyI0, hyQ⟩
  have hcore : ∃ y, ExecWithin w Internal.decode7Code x y (16 * L + 18) ∧
      y.mem = x.mem ∧
      y.regs Internal.rWt = (decode7 L idx).wt ∧
      y.regs Internal.rMask = (decode7 L idx).mask ∧
      y.regs Internal.rI0 = (decode7 L idx).i0 ∧
      y.regs Internal.rQ = (decode7 L idx).q := by
    obtain ⟨z1, hz1, hz1B⟩ := hinitA
    obtain ⟨z2, hz2, ⟨hz2m, hz2L, hz2J, hz2Tmp, hz2Wt, hz2Mask, hz2BP, hz2I0, hz2P3⟩, hz2Q,
      hz2P4, hz2T0, hz2T1, hz2T2, hz2T3⟩ := hinitB z1 hz1B
    obtain ⟨y, hy, hym, hyWt, hyMask, hyI0, hyQ⟩ := hloop z2
      ⟨Nat.zero_le _, le_refl _, hz2m, hz2L, hz2J, hz2Tmp, hz2Wt, hz2Mask, hz2BP, hz2I0, hz2P3,
        hz2Q, hz2P4, hz2T0, hz2T1, hz2T2, hz2T3, by rw [Nat.sub_zero]; rfl, le_refl _,
        Nat.zero_lt_one, rfl, rfl, Nat.zero_lt_one, rfl, Nat.zero_lt_one⟩
    exact ⟨y, (hz1.seq (hz2.seq hy)).mono (by omega), hym, hyWt, hyMask, hyI0, hyQ⟩
  obtain ⟨y, he, hym, hyWt, hyMask, hyI0, hyQ⟩ := hcore
  refine ⟨y, he, hym,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_decode7Code r hr1 (by omega))),
    by rw [ExecWithin.regs_eq he (preserves_decode7Code Internal.rI (by decide) (by decide)), hxI],
    hyWt, hyMask, hyI0, hyQ⟩

private theorem mat_nd_le_space {n d k : ℕ} (hd : d ≤ 4 ^ k) :
    n * d ≤ rectButterflySpace n k := by
  unfold rectButterflySpace
  have h1 : n * d ≤ n * 4 ^ k := Nat.mul_le_mul_left n hd
  have h2 : 1 * (n * 4 ^ k) ≤ 3 * (n * 4 ^ k) := Nat.mul_le_mul_right _ (by decide)
  have h3 : 3 * (n * 4 ^ k) = 3 * n * 4 ^ k := by ring
  omega

private theorem fits_mat_entry {f : RectCallFrame} {w ptr rows cols i j : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hptr : ptr + rows * cols ≤ widthEnv f)
    (hi : i < rows) (hj : j < cols) :
    i * cols + j < rows * cols ∧ Fits w (i * cols) ∧ Fits w (i * cols + j) ∧
    Fits w (ptr + (i * cols + j)) := by
  have hlt : i * cols + j < rows * cols := by
    have h1 := Nat.mul_le_mul_right cols hi; linarith
  exact ⟨hlt, fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega)⟩

private theorem fits_maskTbl_addr {f : RectCallFrame} {w mask : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hmask : mask < 2 ^ (10 * f.level)) :
    Fits w (f.scratchPtr + 3 * 10 ^ (10 * f.level) + mask) := by
  have hsc_le := (le_widthEnv_basic f).1
  have h2le10 := two_pow_le_ten_pow (10 * f.level)
  exact fits_of_le_widthEnv hw (by omega)

private theorem maskTbl_read_eq {f : RectCallFrame} {mem : ℕ → ℕ} {wt mask : ℕ}
    (hpop : population (10 * f.level) mask = wt) (hwt : wt = f.level)
    (hmask : mask < 2 ^ (10 * f.level))
    (hmt : ∀ m < 2 ^ (10 * f.level), mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
      if population (10 * f.level) m = f.level then prefixCount (10 * f.level) f.level m
      else 2 ^ (10 * f.level)) :
    mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + mask) =
      prefixCount (10 * f.level) f.level mask := by
  rw [hmt mask hmask]; simp only [hpop, hwt, ↓reduceIte]

private theorem packLookup_prefix_fits {f : RectCallFrame} {w mask wt pow3 idx0 : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hwt : wt = f.level)
    (hp3 : pow3 = 3 ^ (10 * f.level - wt)) (hi0 : idx0 < pow3)
    (hmr : prefixCount (10 * f.level) f.level mask <
      Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)) :
    let s := Nat.sqrt ((10 * f.level).choose f.level)
    let p := 3 ^ (9 * f.level)
    let mr := prefixCount (10 * f.level) f.level mask
    s ≠ 0 ∧
    Fits w (mr / s) ∧ Fits w (mr % s) ∧
    Fits w (mr / s * p) ∧ Fits w (mr % s * p) ∧
    Fits w (mr / s * p + idx0) ∧ Fits w (mr % s * p + idx0) := by
  intro s p mr
  set L := 10 * f.level; set k := f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have h2le10 : 2 ^ L ≤ 10 ^ L := two_pow_le_ten_pow L
  have h3le10 : p ≤ 10 ^ L := three_pow_nine_le_ten_pow k
  have hi0_lt : idx0 < p := by
    have hsub : L - wt = 9 * k := by dsimp only [L, k]; omega
    rw [hp3, hsub] at hi0; exact hi0
  have hs_pos : 0 < s := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
  have hs_le_2L : s ≤ 2 ^ L := by
    have hsq : s * s ≤ (10 * k).choose k := Nat.sqrt_le _
    have hch : (10 * k).choose k ≤ 2 ^ L := by
      simpa only [prefixCount_full, Cslib.Algorithms.MatrixMultiplication.Schonhage.K] using
        prefixCount_le L k (2 ^ L)
    have : s ≤ s * s := Nat.le_mul_of_pos_right s hs_pos
    omega
  have hu_lt : mr / s < s := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hmr)
  have hv_lt : mr % s < s := Nat.mod_lt _ hs_pos
  have hsp_le : s * p ≤ 10 ^ L :=
    (rectMMBlockSize_le_ten_pow k).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hup_le : mr / s * p ≤ 10 ^ L := (Nat.mul_le_mul_right p hu_lt.le).trans hsp_le
  have hvp_le : mr % s * p ≤ 10 ^ L := (Nat.mul_le_mul_right p hv_lt.le).trans hsp_le
  refine ⟨Nat.ne_of_gt hs_pos,
    fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega)⟩

private theorem exec_packPhase_loop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (lookupCode : Code .standard 48) (bufReg : Fin 48) (bufBase : ℕ) (bufBlk : Block)
    (packFn : ℕ → ℤ) (x : Data 48) (hs : HoldsSession f x)
    (hbufReg : ∀ s : Data 48, HoldsSession f s → s.regs bufReg = bufBase)
    (hbufMem : ∀ idx < 10 ^ (10 * f.level), bufBase + idx ∈ bufBlk.footprint)
    (hbufRange : bufBase + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hpres : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 →
      (ram[ Internal.rI ← #0;
        while Internal.rI < Internal.rPow7 do [
          ⟪Internal.decode7Code⟫;
          ⟪lookupCode⟫;
          Internal.rAddr ← bufReg + Internal.rI;
          *Internal.rAddr ← Internal.rVal;
          Internal.rT3 ← #1;
          Internal.rI ← Internal.rI + Internal.rT3 ] ] : Code .standard 48).Preserves r)
    (hlookup : ∀ (idx : ℕ) (z1 : Data 48), idx < 7 ^ (10 * f.level) → HoldsSession f z1 →
      Modifies bufBlk.footprint x.mem z1.mem →
      z1.regs Internal.rWt = (decode7 (10 * f.level) idx).wt →
      z1.regs Internal.rMask = (decode7 (10 * f.level) idx).mask →
      z1.regs Internal.rI0 = (decode7 (10 * f.level) idx).i0 →
      z1.regs Internal.rQ = (decode7 (10 * f.level) idx).q →
      ∃ z2, ExecWithin w lookupCode z1 z2 20 ∧ z2.mem = z1.mem ∧ HoldsSession f z2 ∧
        z2.regs Internal.rI = z1.regs Internal.rI ∧
        z2.regs Internal.rVal = Signed.encode (packFn idx)) :
    ∃ y, ExecWithin w
        ram[ Internal.rI ← #0;
          while Internal.rI < Internal.rPow7 do [
            ⟪Internal.decode7Code⟫;
            ⟪lookupCode⟫;
            Internal.rAddr ← bufReg + Internal.rI;
            *Internal.rAddr ← Internal.rVal;
            Internal.rT3 ← #1;
            Internal.rI ← Internal.rI + Internal.rT3 ] ] x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies bufBlk.footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level), y.mem (bufBase + idx) = Signed.encode (packFn idx) := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have h7le10 : 7 ^ L ≤ 10 ^ L := seven_pow_le_ten_pow L
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hfit1 : Fits w 1 := fits_const hw (by decide)
  have hcore : ∃ y, ExecWithin w
      ram[ Internal.rI ← #0;
        while Internal.rI < Internal.rPow7 do [
          ⟪Internal.decode7Code⟫;
          ⟪lookupCode⟫;
          Internal.rAddr ← bufReg + Internal.rI;
          *Internal.rAddr ← Internal.rVal;
          Internal.rT3 ← #1;
          Internal.rI ← Internal.rI + Internal.rT3 ] ] x y (60 * (L + 1) * 10 ^ L + 20) ∧
      Modifies bufBlk.footprint x.mem y.mem ∧
      ∀ idx < 7 ^ L, y.mem (bufBase + idx) = Signed.encode (packFn idx) := by
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hfit0]
    let I : ℕ → Data 48 → Prop := fun idx st =>
      idx ≤ 7 ^ L ∧ HoldsSession f st ∧ Modifies bufBlk.footprint x.mem st.mem ∧
      st.regs Internal.rI = idx ∧ ∀ j < idx, st.mem (bufBase + j) = Signed.encode (packFn j)
    have hloop : ∀ z : Data 48, I 0 z →
        ∃ y, ExecWithin w
            (.loop (.lt Internal.rI Internal.rPow7) ram[
              ⟪Internal.decode7Code⟫;
              ⟪lookupCode⟫;
              Internal.rAddr ← bufReg + Internal.rI;
              *Internal.rAddr ← Internal.rVal;
              Internal.rT3 ← #1;
              Internal.rI ← Internal.rI + Internal.rT3 ])
            z y (7 ^ L * (16 * L + 44) + 2) ∧
          Modifies bufBlk.footprint x.mem y.mem ∧
          ∀ j < 7 ^ L, y.mem (bufBase + j) = Signed.encode (packFn j) := by
      intro z hIz
      obtain ⟨idx', y, he, hIy, hexit⟩ :=
        ExecWithin.loop_invariant_state (T := 16 * L + 42) (cond := .lt Internal.rI Internal.rPow7)
          I (fun idx => 7 ^ L - idx)
          (fun idx st hI hc => by
            rcases hI with ⟨hidxle, hss, hmod, hsI, hbuf⟩
            have hidxlt : idx < 7 ^ L := by
              dsimp only [Cond.Holds] at hc; rw [hsI, hss.rPow7_eq] at hc; exact hc
            have hidx10 : idx < 10 ^ L := lt_of_lt_of_le hidxlt h7le10
            have hbuf_mem : bufBase + idx ∈ bufBlk.footprint := hbufMem idx hidx10
            have hfba : Fits w (bufBase + idx) := fits_of_le_widthEnv hw (by omega)
            have hfidx1 : Fits w (idx + 1) := fits_of_le_widthEnv hw (by omega)
            refine ⟨idx + 1, ?_⟩
            have hstep : ∃ y', ExecWithin w ram[
                ⟪Internal.decode7Code⟫;
                ⟪lookupCode⟫;
                Internal.rAddr ← bufReg + Internal.rI;
                *Internal.rAddr ← Internal.rVal;
                Internal.rT3 ← #1;
                Internal.rI ← Internal.rI + Internal.rT3 ] st y' (16 * L + 42) ∧
                I (idx + 1) y' := by
              refine (WP.seq ?_).exists_execWithin
              wram_call (exec_decode7Code hw st hss hidxlt hsI)
                with z1 ⟨hz1m, hz1s, hz1I, hz1Wt, hz1Mask, hz1I0, hz1Q⟩
              wram_call (hlookup idx z1 hidxlt hz1s (by simpa only [hz1m] using hmod)
                hz1Wt hz1Mask hz1I0 hz1Q) with z2 ⟨hz2m, hz2s, hz2I, hz2Val⟩
              have hz2I' : z2.regs Internal.rI = idx := hz2I.trans hz1I
              wram_exec [hbufReg z2 hz2s, hz2I', hz2Val, hfba, hfit1, hfidx1]
              refine ⟨hidxlt, holdsSession_of_eq hz2s (fun r _ hr2 => by
                rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
                  Data.write_regs, set_regs_of_le26 (by decide) hr2]), ?_, by wram_simp, ?_⟩
              · intro a ha
                have hne : a ≠ bufBase + idx := fun heq => ha (heq ▸ hbuf_mem)
                wram_simp [hne, hz2m, hz1m]; exact hmod a ha
              · intro j hj
                by_cases hjeq : j = idx
                · subst hjeq; wram_simp
                · have hne : bufBase + j ≠ bufBase + idx := by omega
                  wram_simp [hne, hz2m, hz1m]; exact hbuf j (by omega)
            obtain ⟨y', hy', hIy'⟩ := hstep
            exact ⟨y', hy', hIy', by omega⟩)
          (s := 0) (x := z) hIz
      rcases hIy with ⟨_, hys, hmod, hyI, hbuf⟩
      have hidx_eq : idx' = 7 ^ L := by
        dsimp only [Cond.Holds] at hexit; rw [hyI, hys.rPow7_eq] at hexit
        dsimp only [L] at *; omega
      subst hidx_eq
      exact ⟨y, by simpa only [Nat.sub_zero] using he, hmod, hbuf⟩
    wram_call (hloop _ ⟨Nat.zero_le _, holdsSession_of_eq hs (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2]),
      Modifies.refl _ _, by wram_simp, fun _ hj => by omega⟩) with y ⟨hmod, hbuf⟩
    refine ⟨?_, hmod, hbuf⟩
    have h1 : 7 ^ L * (16 * L + 44) ≤ 10 ^ L * (16 * L + 44) := Nat.mul_le_mul_right _ h7le10
    have h2 : 10 ^ L * (16 * L + 44) ≤ 10 ^ L * (60 * (L + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 10 ^ L * (60 * (L + 1)) = 60 * (L + 1) * 10 ^ L := by ring
    omega
  obtain ⟨y, he, hmod, hbuf⟩ := hcore
  exact ⟨y, he, holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he (hpres r hr1 hr2)),
    hmod, hbuf⟩

private theorem exec_packLeftLookupCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level) (hs : HoldsSession f x)
    {idx : ℕ}
    (hxWt : x.regs Internal.rWt = (decode7 (10 * f.level) idx).wt)
    (hxMask : x.regs Internal.rMask = (decode7 (10 * f.level) idx).mask)
    (hxI0 : x.regs Internal.rI0 = (decode7 (10 * f.level) idx).i0)
    (hxQ : x.regs Internal.rQ = (decode7 (10 * f.level) idx).q)
    (hX : ∀ i q, x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w Internal.packLeftLookupCode x y 20 ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs Internal.rI = x.regs Internal.rI ∧
      y.regs Internal.rVal = Signed.encode (packLeft f.level X idx) := by
  set L := 10 * f.level
  set k := f.level
  set s := Nat.sqrt ((10 * k).choose k)
  set p := 3 ^ (9 * k)
  set mtBase := f.scratchPtr + 3 * 10 ^ L
  set dec := decode7 L idx
  have hdecP := decode7_props L idx
  simp only at hdecP
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hleft_le : f.leftPtr + f.n * f.d ≤ widthEnv f := by
    have := mat_nd_le_space (n := f.n) (k := f.level) hd; unfold widthEnv; omega
  have hfmta := fits_maskTbl_addr hw hdecP.2.1
  have hcore : ∃ y, ExecWithin w Internal.packLeftLookupCode x y 20 ∧
      y.mem = x.mem ∧ y.regs Internal.rVal = Signed.encode (packLeft k X idx) := by
    by_cases hwt : dec.wt = k
    · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) =
          prefixCount (10 * f.level) f.level dec.mask :=
        maskTbl_read_eq hdecP.1.symm hwt hdecP.2.1 hmt
      have hwt' : (decode7 (10 * f.level) idx).wt = f.level := hwt
      by_cases hmr : prefixCount (10 * f.level) f.level dec.mask < s * s
      · have hmr' : prefixCount (10 * f.level) f.level dec.mask <
            Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level) :=
          hmr
        obtain ⟨hs_ne0', hfdiv_s, _, hfup, _, hfi, _⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.1 hmr'
        by_cases hi : prefixCount (10 * f.level) f.level dec.mask /
            Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) + dec.i0 < f.n
        · by_cases hq : dec.q < f.d
          · obtain ⟨_, hfid, hfidq, hfladdr⟩ := fits_mat_entry hw hleft_le hi hq
            have hx_eq : x.mem
                (f.leftPtr +
                  ((prefixCount (10 * f.level) f.level dec.mask /
                    Nat.sqrt ((10 * f.level).choose f.level) *
                    3 ^ (9 * f.level) + dec.i0) * f.d + dec.q)) =
                Signed.encode (X ⟨_, hi⟩ ⟨dec.q, hq⟩) := by
              rw [← Nat.add_assoc]; exact hX ⟨_, hi⟩ ⟨dec.q, hq⟩
            wram_exec [Internal.packLeftLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
              hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0', hfdiv_s,
              hs.rPow3_eq, hfup, hxI0, hfi, hs.args.1, hi, hxQ, hs.args.2.1, hq,
              hfid, hfidq, hs.args.2.2.2.1, hfladdr, hx_eq]
            refine ⟨rfl, ?_⟩
            wram_simp
            have hpk : packLeft k X idx = X ⟨_, hi⟩ ⟨dec.q, hq⟩ := by
              unfold packLeft; dsimp only
              split_ifs with h1
              · rfl
              · exact absurd ⟨hwt, hmr⟩ h1
            rw [hpk]
          · wram_exec [Internal.packLeftLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
              hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0', hfdiv_s,
              hs.rPow3_eq, hfup, hxI0, hfi, hs.args.1, hi, hxQ, hs.args.2.1, hq]
            refine ⟨rfl, ?_⟩
            wram_simp
            have hpk : packLeft k X idx = 0 := by
              unfold packLeft; dsimp only
              simp only [show ¬ (decode7 (10 * k) idx).q < f.d from hq, ↓reduceDIte]
              split_ifs <;> rfl
            rw [hpk]; rfl
        · wram_exec [Internal.packLeftLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
            hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0', hfdiv_s,
            hs.rPow3_eq, hfup, hxI0, hfi, hs.args.1, hi]
          refine ⟨rfl, ?_⟩
          wram_simp
          have hpk : packLeft k X idx = 0 := by
            unfold packLeft; dsimp only
            simp only [show ¬ (prefixCount (10 * k) k (decode7 (10 * k) idx).mask /
                Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k) + (decode7 (10 * k) idx).i0 < f.n)
              from hi, ↓reduceDIte]
            split_ifs <;> rfl
          rw [hpk]; rfl
      · have hmr' : ¬ (prefixCount (10 * f.level) f.level dec.mask <
            Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)) :=
          hmr
        wram_exec [Internal.packLeftLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
          hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr']
        refine ⟨rfl, ?_⟩
        wram_simp
        have hpk : packLeft k X idx = 0 := by
          unfold packLeft; dsimp only
          have hmr'' : ¬ (prefixCount (10 * k) k (decode7 (10 * k) idx).mask <
              Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k)) := hmr
          simp only [hmr'', and_false, ↓reduceIte]
        rw [hpk]; rfl
    · have hwt' : ¬ ((decode7 (10 * f.level) idx).wt = f.level) := hwt
      wram_exec [Internal.packLeftLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt']
      refine ⟨rfl, ?_⟩
      wram_simp
      have hpk : packLeft k X idx = 0 := by
        unfold packLeft; dsimp only
        have hwt'' : ¬ ((decode7 (10 * k) idx).wt = k) := hwt
        simp only [hwt'', false_and, ↓reduceIte]
      rw [hpk]; rfl
  obtain ⟨y, he, hym, hyVal⟩ := hcore
  exact ⟨y, he, hym,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_packLeftLookupCode r hr1 (by omega))),
    ExecWithin.regs_eq he (preserves_packLeftLookupCode Internal.rI (by decide) (by decide)),
    hyVal⟩

private theorem exec_phase2PackLeftCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint (scratchBlock f).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w Internal.phase2PackLeftCode x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) = Signed.encode (packLeft f.level X idx) := by
  have hsc_le : f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).1
  exact exec_packPhase_loop hw Internal.packLeftLookupCode Internal.rBuf0 f.scratchPtr (buf0Block f)
    (packLeft f.level X) x hs (fun _ h => h.rBuf0_eq)
    (fun idx hidx => by
      simp only [Block.mem_footprint, Block.Owns, buf0Block]; exact ⟨by omega, by omega⟩)
    (by omega) preserves_phase2PackLeftCode fun idx z1 _ hz1s hmod hz1Wt hz1Mask hz1I0 hz1Q =>
      exec_packLeftLookupCode X z1 hw hd hz1s hz1Wt hz1Mask hz1I0 hz1Q
        (fun i q => by
          rw [hmod _ (fun hm =>
            Finset.disjoint_left.mp hdisjLeft mat_idx_mem_footprint ((buf_subset_scratch f).1 hm))]
          exact (hX i q).2)
        (fun m hm => by
          rw [hmod _ (by simp only [Block.mem_footprint, Block.Owns, buf0Block]; omega)]
          exact hmt m hm)

private theorem exec_packRightLookupCode {f : RectCallFrame} {w : ℕ}
    (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level) (hs : HoldsSession f x)
    {idx : ℕ}
    (hxWt : x.regs Internal.rWt = (decode7 (10 * f.level) idx).wt)
    (hxMask : x.regs Internal.rMask = (decode7 (10 * f.level) idx).mask)
    (hxI0 : x.regs Internal.rI0 = (decode7 (10 * f.level) idx).i0)
    (hxQ : x.regs Internal.rQ = (decode7 (10 * f.level) idx).q)
    (hY : ∀ q j, x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w Internal.packRightLookupCode x y 20 ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs Internal.rI = x.regs Internal.rI ∧
      y.regs Internal.rVal = Signed.encode (packRight f.level Y idx) := by
  set L := 10 * f.level
  set k := f.level
  set s := Nat.sqrt ((10 * k).choose k)
  set p := 3 ^ (9 * k)
  set dec := decode7 L idx
  have hdecP := decode7_props L idx
  simp only at hdecP
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hright_le : f.rightPtr + f.d * f.n ≤ widthEnv f := by
    have := Nat.mul_comm f.d f.n ▸ mat_nd_le_space (n := f.n) (k := f.level) hd
    unfold widthEnv; omega
  have hfmta := fits_maskTbl_addr hw hdecP.2.1
  have hcore : ∃ y, ExecWithin w Internal.packRightLookupCode x y 20 ∧
      y.mem = x.mem ∧ y.regs Internal.rVal = Signed.encode (packRight k Y idx) := by
    by_cases hwt : dec.wt = k
    · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) =
          prefixCount (10 * f.level) f.level dec.mask :=
        maskTbl_read_eq hdecP.1.symm hwt hdecP.2.1 hmt
      have hwt' : (decode7 (10 * f.level) idx).wt = f.level := hwt
      by_cases hmr : prefixCount (10 * f.level) f.level dec.mask < s * s
      · have hmr' : prefixCount (10 * f.level) f.level dec.mask <
            Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level) :=
          hmr
        obtain ⟨hs_ne0', _, hfmod_s, _, hfvp, _, hfj⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.1 hmr'
        by_cases hj : prefixCount (10 * f.level) f.level dec.mask %
            Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) + dec.i0 < f.n
        · by_cases hq : dec.q < f.d
          · obtain ⟨_, hfqn, hfqnj, hfraddr⟩ := fits_mat_entry hw hright_le hq hj
            have hy_eq : x.mem
                (f.rightPtr +
                  (dec.q * f.n +
                    (prefixCount (10 * f.level) f.level dec.mask %
                      Nat.sqrt ((10 * f.level).choose f.level) *
                      3 ^ (9 * f.level) + dec.i0))) =
                Signed.encode (Y ⟨dec.q, hq⟩ ⟨_, hj⟩) := by
              rw [← Nat.add_assoc]; exact hY ⟨dec.q, hq⟩ ⟨_, hj⟩
            wram_exec [Internal.packRightLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
              hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0', hfmod_s,
              hs.rPow3_eq, hfvp, hxI0, hfj, hs.args.1, hj, hxQ, hs.args.2.1, hq,
              hfqn, hfqnj, hs.args.2.2.2.2.1, hfraddr, hy_eq]
            refine ⟨rfl, ?_⟩
            wram_simp
            have hpk : packRight k Y idx = Y ⟨dec.q, hq⟩ ⟨_, hj⟩ := by
              unfold packRight; dsimp only
              split_ifs with h1
              · rfl
              · exact absurd ⟨hwt, hmr⟩ h1
            rw [hpk]
          · wram_exec [Internal.packRightLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
              hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0', hfmod_s,
              hs.rPow3_eq, hfvp, hxI0, hfj, hs.args.1, hj, hxQ, hs.args.2.1, hq]
            refine ⟨rfl, ?_⟩
            wram_simp
            have hpk : packRight k Y idx = 0 := by
              unfold packRight; dsimp only
              simp only [show ¬ (decode7 (10 * k) idx).q < f.d from hq, ↓reduceDIte]
              split_ifs <;> rfl
            rw [hpk]; rfl
        · wram_exec [Internal.packRightLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
            hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0', hfmod_s,
            hs.rPow3_eq, hfvp, hxI0, hfj, hs.args.1, hj]
          refine ⟨rfl, ?_⟩
          wram_simp
          have hpk : packRight k Y idx = 0 := by
            unfold packRight; dsimp only
            simp only [show ¬ (prefixCount (10 * k) k (decode7 (10 * k) idx).mask %
                Nat.sqrt ((10 * k).choose k) * 3 ^ (9 * k) + (decode7 (10 * k) idx).i0 < f.n)
              from hj, ↓reduceDIte]
            split_ifs <;> rfl
          rw [hpk]; rfl
      · have hmr' : ¬ (prefixCount (10 * f.level) f.level dec.mask <
            Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)) :=
          hmr
        wram_exec [Internal.packRightLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt',
          hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr']
        refine ⟨rfl, ?_⟩
        wram_simp
        have hpk : packRight k Y idx = 0 := by
          unfold packRight; dsimp only
          have hmr'' : ¬ (prefixCount (10 * k) k (decode7 (10 * k) idx).mask <
              Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k)) := hmr
          simp only [hmr'', and_false, ↓reduceIte]
        rw [hpk]; rfl
    · have hwt' : ¬ ((decode7 (10 * f.level) idx).wt = f.level) := hwt
      wram_exec [Internal.packRightLookupCode, hfit0, hxWt, hs.args.2.2.1, hwt']
      refine ⟨rfl, ?_⟩
      wram_simp
      have hpk : packRight k Y idx = 0 := by
        unfold packRight; dsimp only
        have hwt'' : ¬ ((decode7 (10 * k) idx).wt = k) := hwt
        simp only [hwt'', false_and, ↓reduceIte]
      rw [hpk]; rfl
  obtain ⟨y, he, hym, hyVal⟩ := hcore
  exact ⟨y, he, hym,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_packRightLookupCode r hr1 (by omega))),
    ExecWithin.regs_eq he (preserves_packRightLookupCode Internal.rI (by decide) (by decide)),
    hyVal⟩

private theorem exec_phase3PackRightCode {f : RectCallFrame} {w : ℕ}
    (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint (scratchBlock f).footprint)
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w Internal.phase3PackRightCode x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf2Block f).footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level),
        y.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) =
          Signed.encode (packRight f.level Y idx) := by
  have hsc_le : f.scratchPtr + 4 * 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).1
  exact exec_packPhase_loop hw Internal.packRightLookupCode Internal.rBuf2
    (f.scratchPtr + 2 * 10 ^ (10 * f.level)) (buf2Block f)
    (packRight f.level Y) x hs (fun _ h => h.rBuf2_eq)
    (fun idx hidx => by
      simp only [Block.mem_footprint, Block.Owns, buf2Block]; exact ⟨by omega, by omega⟩)
    (by omega) preserves_phase3PackRightCode fun idx z1 _ hz1s hmod hz1Wt hz1Mask hz1I0 hz1Q =>
      exec_packRightLookupCode Y z1 hw hd hz1s hz1Wt hz1Mask hz1I0 hz1Q
        (fun q j => by
          rw [hmod _ (fun hm => Finset.disjoint_left.mp hdisjRight mat_idx_mem_footprint
            ((buf_subset_scratch f).2.2.1 hm))]
          exact (hY q j).2)
        (fun m hm => by
          rw [hmod _ (by simp only [Block.mem_footprint, Block.Owns, buf2Block]; omega)]
          exact hmt m hm)

/-! ### Phases 4–6: Left/right `7 → 10` Kronecker butterflies and pointwise multiply -/

private theorem preserves_leftSliceCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → Internal.leftSliceCode.Preserves r := by
  decide

private theorem preserves_rightSliceCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → Internal.rightSliceCode.Preserves r := by
  decide

private theorem preserves_leftSliceCode_consts :
    ∀ r ∈ ([Internal.rC1, Internal.rC2, Internal.rC3, Internal.rC4] : List (Fin 48)),
      Internal.leftSliceCode.Preserves r := by
  decide

private theorem preserves_rightSliceCode_consts :
    ∀ r ∈ ([Internal.rC1, Internal.rC2, Internal.rC3, Internal.rC4] : List (Fin 48)),
      Internal.rightSliceCode.Preserves r := by
  decide

private theorem exec_load7Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {base stride : ℕ} (hbound : base + 6 * stride ≤ 16 * widthEnv f)
    (hxIn : x.regs Internal.rInAddr = base) (hxSt : x.regs Internal.rStride = stride) :
    ∃ y, ExecWithin w Internal.load7Code x y 13 ∧ y.mem = x.mem ∧
      y.regs Internal.rOutAddr = x.regs Internal.rOutAddr ∧
      y.regs Internal.rStride = stride ∧
      y.regs Internal.rV0 = x.mem base ∧
      y.regs Internal.rV1 = x.mem (base + stride) ∧
      y.regs Internal.rV2 = x.mem (base + 2 * stride) ∧
      y.regs Internal.rV3 = x.mem (base + 3 * stride) ∧
      y.regs Internal.rV4 = x.mem (base + 4 * stride) ∧
      y.regs Internal.rV5 = x.mem (base + 5 * stride) ∧
      y.regs Internal.rV6 = x.mem (base + 6 * stride) := by
  have hfit_all : ∀ v, v ≤ 16 * widthEnv f → Fits w v := fun v hv => fits_of_le_widthEnv hw hv
  have hf1 : Fits w (base + stride) := hfit_all _ (by omega)
  have hf2 : Fits w (base + stride + stride) := hfit_all _ (by omega)
  have hf3 : Fits w (base + stride + stride + stride) := hfit_all _ (by omega)
  have hf4 : Fits w (base + stride + stride + stride + stride) := hfit_all _ (by omega)
  have hf5 : Fits w (base + stride + stride + stride + stride + stride) := hfit_all _ (by omega)
  have hf6 : Fits w (base + stride + stride + stride + stride + stride + stride) :=
    hfit_all _ (by omega)
  wram_exec [Internal.load7Code, hxIn, hxSt, hf1, hf2, hf3, hf4, hf5, hf6]
  refine ⟨rfl, by wram_simp, by wram_simp [hxSt], by wram_simp, by wram_simp,
    by wram_simp; congr 1; omega, by wram_simp; congr 1; omega,
    by wram_simp; congr 1; omega, by wram_simp; congr 1; omega,
    by wram_simp; congr 1; omega⟩

private structure SliceRegs (stride : ℕ) (v : Fin 7 → ℤ) (s : Data 48) : Prop where
  st : s.regs Internal.rStride = stride
  v0 : s.regs Internal.rV0 = Signed.encode (v ⟨0, by decide⟩)
  v1 : s.regs Internal.rV1 = Signed.encode (v ⟨1, by decide⟩)
  v2 : s.regs Internal.rV2 = Signed.encode (v ⟨2, by decide⟩)
  v3 : s.regs Internal.rV3 = Signed.encode (v ⟨3, by decide⟩)
  v4 : s.regs Internal.rV4 = Signed.encode (v ⟨4, by decide⟩)
  v5 : s.regs Internal.rV5 = Signed.encode (v ⟨5, by decide⟩)
  v6 : s.regs Internal.rV6 = Signed.encode (v ⟨6, by decide⟩)

private theorem SliceRegs.of_acc {stride : ℕ} {v : Fin 7 → ℤ} {s1 s2 : Data 48}
    (h : SliceRegs stride v s1)
    (heq : ∀ r : Fin 48, 9 ≤ r.val → r ≠ Internal.rAcc → s2.regs r = s1.regs r) :
    SliceRegs stride v s2 :=
  ⟨by rw [heq _ (by decide) (by decide)]; exact h.st,
   by rw [heq _ (by decide) (by decide)]; exact h.v0,
   by rw [heq _ (by decide) (by decide)]; exact h.v1,
   by rw [heq _ (by decide) (by decide)]; exact h.v2,
   by rw [heq _ (by decide) (by decide)]; exact h.v3,
   by rw [heq _ (by decide) (by decide)]; exact h.v4,
   by rw [heq _ (by decide) (by decide)]; exact h.v5,
   by rw [heq _ (by decide) (by decide)]; exact h.v6⟩

private theorem SliceRegs.of_out {stride : ℕ} {v : Fin 7 → ℤ} {s1 s2 : Data 48}
    (h : SliceRegs stride v s1)
    (heq : ∀ r : Fin 48, r ≠ Internal.rOutAddr → s2.regs r = s1.regs r) :
    SliceRegs stride v s2 :=
  ⟨by rw [heq _ (by decide)]; exact h.st,
   by rw [heq _ (by decide)]; exact h.v0,
   by rw [heq _ (by decide)]; exact h.v1,
   by rw [heq _ (by decide)]; exact h.v2,
   by rw [heq _ (by decide)]; exact h.v3,
   by rw [heq _ (by decide)]; exact h.v4,
   by rw [heq _ (by decide)]; exact h.v5,
   by rw [heq _ (by decide)]; exact h.v6⟩

private theorem exec_storeBump {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {outBase stride val : ℕ} (step : ℕ) (reg : Fin 48) (z : Data 48)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (hreg : z.regs reg = val) (hout : z.regs Internal.rOutAddr = outBase + step * stride)
    (hst : z.regs Internal.rStride = stride) :
    ∃ z', ExecWithin w (Internal.storeBump reg) z z' 2 ∧
      z'.mem = Function.update z.mem (outBase + step * stride) val ∧
      z'.regs Internal.rOutAddr = outBase + (step + 1) * stride ∧
      ∀ r : Fin 48, r ≠ Internal.rOutAddr → z'.regs r = z.regs r := by
  have hf : Fits w (outBase + step * stride + stride) := fits_of_le_widthEnv hw (by
    have : (step + 1) * stride ≤ 9 * stride := Nat.mul_le_mul_right stride hstep
    linarith)
  wram_exec [Internal.storeBump, hreg, hout, hst, hf]
  refine ⟨rfl, by wram_simp; ring, fun r hr => ?_⟩
  exact Data.set_regs_of_ne hr _

private theorem exec_storeFinal {w : ℕ} {addr val : ℕ} (z : Data 48)
    (ha : z.regs Internal.rOutAddr = addr) (hv : z.regs Internal.rAcc = val) :
    ∃ z', ExecWithin w (Code.op (B := .standard) (.store Internal.rOutAddr Internal.rAcc)) z z' 1 ∧
      z'.mem = Function.update z.mem addr val := by
  wram_exec [ha, hv]
  rfl

private theorem exec_load7_sliceRegs {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride : ℕ} {v : Fin 7 → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (hxIn : x.regs Internal.rInAddr = inBase) (hxOut : x.regs Internal.rOutAddr = outBase)
    (hxSt : x.regs Internal.rStride = stride)
    (hmem : ∀ d : Fin 7, x.mem (inBase + d.val * stride) = Signed.encode (v d)) :
    ∃ z0, ExecWithin w Internal.load7Code x z0 13 ∧ z0.mem = x.mem ∧
      SliceRegs stride v z0 ∧ z0.regs Internal.rOutAddr = outBase + 0 * stride := by
  obtain ⟨z0, hz0, hz0m, hz0Out, hz0St, hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ :=
    exec_load7Code hw x hinB hxIn hxSt
  exact ⟨z0, hz0, hz0m,
    ⟨hz0St, by rw [hv0]; simpa only [Nat.zero_mul, Nat.add_zero] using hmem ⟨0, by decide⟩,
      by rw [hv1]; simpa only [Nat.one_mul] using hmem ⟨1, by decide⟩,
      by rw [hv2]; exact hmem ⟨2, by decide⟩, by rw [hv3]; exact hmem ⟨3, by decide⟩,
      by rw [hv4]; exact hmem ⟨4, by decide⟩, by rw [hv5]; exact hmem ⟨5, by decide⟩,
      by rw [hv6]; exact hmem ⟨6, by decide⟩⟩,
    by rw [hz0Out, hxOut, Nat.zero_mul, Nat.add_zero]⟩

private theorem exec_slice_add_bump {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) (rA rB : Fin 48) {u1 u2 : ℤ} {v : Fin 7 → ℤ}
    (z : Data 48) (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (hrB : 9 ≤ rB.val) (hB : 3 * B ≤ widthEnv f)
    (hu1 : u1.natAbs ≤ B) (hu2 : u2.natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs Internal.rOutAddr = outBase + step * stride)
    (hA : z.regs rA = Signed.encode u1) (hB' : z.regs rB = Signed.encode u2) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride) (Signed.encode (u1 + u2)) ∧
      b.regs Internal.rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (Internal.signedAdd Internal.rAcc rA rB)
          (.seq (Internal.storeBump Internal.rAcc) tail)) z y (20 + T) := by
  obtain ⟨a, ha, har, ham, hak⟩ := exec_signedAdd hw (dst := Internal.rAcc) hrB
    (hu1.trans (by omega)) (hu2.trans (by omega)) z hA hB'
  have sr_a := sr.of_acc hak
  obtain ⟨b, hb, hbm, hbo, hbk⟩ := exec_storeBump hw step Internal.rAcc a houtB hstep har
    (by rw [hak _ (by decide) (by decide), ho]) sr_a.st
  exact ⟨b, by rw [hbm, ham], hbo, sr_a.of_out hbk,
    fun _ _ _ ht => (ha.seq (hb.seq ht)).mono (by omega)⟩

private theorem exec_slice_sub2_bump {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) (step : ℕ) (rA rB rC : Fin 48) {u1 u2 u3 : ℤ} {v : Fin 7 → ℤ}
    (z : Data 48) (houtB : outBase + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (hrB : 9 ≤ rB.val) (hrC : 9 ≤ rC.val) (hrC_ne : rC ≠ Internal.rAcc) (hB : 3 * B ≤ widthEnv f)
    (hu1 : u1.natAbs ≤ B) (hu2 : u2.natAbs ≤ B) (hu3 : u3.natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs Internal.rOutAddr = outBase + step * stride)
    (hA : z.regs rA = Signed.encode u1) (hB' : z.regs rB = Signed.encode u2)
    (hC : z.regs rC = Signed.encode u3) :
    ∃ b, b.mem = Function.update z.mem (outBase + step * stride) (Signed.encode (u1 - u2 - u3)) ∧
      b.regs Internal.rOutAddr = outBase + (step + 1) * stride ∧ SliceRegs stride v b ∧
      ∀ (tail : Code .standard 48) (y : Data 48) (T : ℕ), ExecWithin w tail b y T →
        ExecWithin w (.seq (Internal.signedSub Internal.rAcc rA rB)
          (.seq (Internal.signedSub Internal.rAcc Internal.rAcc rC)
            (.seq (Internal.storeBump Internal.rAcc) tail))) z y (42 + T) := by
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedSub hw (dst := Internal.rAcc) hrB
    (hu1.trans (by omega)) (hu2.trans (by omega)) z hA hB'
  have sr_a1 := sr.of_acc ha1k
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedSub hw (dst := Internal.rAcc) hrC
    ((Int.natAbs_sub_le u1 u2).trans (by omega)) (hu3.trans (by omega)) a1 ha1r
    (by rw [ha1k _ hrC hrC_ne, hC])
  have sr_a2 := sr_a1.of_acc ha2k
  obtain ⟨b, hb, hbm, hbo, hbk⟩ := exec_storeBump hw step Internal.rAcc a2 houtB hstep ha2r
    (by rw [ha2k _ (by decide) (by decide), ha1k _ (by decide) (by decide), ho]) sr_a2.st
  exact ⟨b, by rw [hbm, ha2m, ha1m], hbo, sr_a2.of_out hbk,
    fun _ _ _ ht => (ha1.seq (ha2.seq (hb.seq ht))).mono (by omega)⟩

private theorem exec_slice_add2_final {f : RectCallFrame} {w outBase stride B : ℕ}
    (hw : rectButterflyWidth f ≤ w) {v : Fin 7 → ℤ} (z : Data 48) (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d : Fin 7, (v d).natAbs ≤ B)
    (sr : SliceRegs stride v z) (ho : z.regs Internal.rOutAddr = outBase + 9 * stride) :
    ∃ b, ExecWithin w
        (.seq (Internal.signedAdd Internal.rAcc Internal.rV0 Internal.rV1)
          (.seq (Internal.signedAdd Internal.rAcc Internal.rAcc Internal.rV2)
            (Code.op (B := .standard) (.store Internal.rOutAddr Internal.rAcc)))) z b 37 ∧
      b.mem = Function.update z.mem (outBase + 9 * stride)
        (Signed.encode (v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩)) := by
  obtain ⟨a1, ha1, ha1r, ha1m, ha1k⟩ := exec_signedAdd hw (dst := Internal.rAcc) (by decide)
    ((hvB _).trans (by omega)) ((hvB _).trans (by omega)) z sr.v0 sr.v1
  have sr_a1 := sr.of_acc ha1k
  have hv01 : (v ⟨0, by decide⟩ + v ⟨1, by decide⟩).natAbs ≤ widthEnv f :=
    (Int.natAbs_add_le _ _).trans (by have := hvB ⟨0, by decide⟩; have := hvB ⟨1, by decide⟩; omega)
  obtain ⟨a2, ha2, ha2r, ha2m, ha2k⟩ := exec_signedAdd hw (dst := Internal.rAcc) (by decide)
    hv01 ((hvB _).trans (by omega)) a1 ha1r sr_a1.v2
  obtain ⟨b, hb, hbm⟩ := exec_storeFinal a2
    (by rw [ha2k _ (by decide) (by decide), ha1k _ (by decide) (by decide), ho]) ha2r
  exact ⟨b, (ha1.seq (ha2.seq hb)).mono (by omega), by rw [hbm, ha2m, ha1m]⟩

private theorem mem_update10_spec {outBase stride : ℕ} {m0 m : ℕ → ℕ}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ} (hstride : 0 < stride)
    (hm : m = Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
        m0 (outBase + 0 * stride) c0) (outBase + 1 * stride) c1) (outBase + 2 * stride) c2)
        (outBase + 3 * stride) c3) (outBase + 4 * stride) c4) (outBase + 5 * stride) c5)
        (outBase + 6 * stride) c6) (outBase + 7 * stride) c7) (outBase + 8 * stride) c8)
        (outBase + 9 * stride) c9) :
    (∀ d' : Fin 10, m (outBase + d'.val * stride) = match d'.val with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
      | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | _ => c9) ∧
    (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → m a = m0 a) := by
  have hne : ∀ i j : ℕ, i ≠ j → outBase + i * stride ≠ outBase + j * stride := fun i j hij heq =>
    hij (Nat.eq_of_mul_eq_mul_right hstride (Nat.add_left_cancel heq))
  refine ⟨fun d' => ?_, fun a ha => ?_⟩
  · rw [hm]
    fin_cases d' <;>
      (dsimp only; repeat rw [Function.update_of_ne (hne _ _ (by decide))]
       exact Function.update_self ..)
  · rw [hm]
    simp only [Function.update_of_ne (ha ⟨9, by decide⟩), Function.update_of_ne (ha ⟨8, by decide⟩),
      Function.update_of_ne (ha ⟨7, by decide⟩), Function.update_of_ne (ha ⟨6, by decide⟩),
      Function.update_of_ne (ha ⟨5, by decide⟩), Function.update_of_ne (ha ⟨4, by decide⟩),
      Function.update_of_ne (ha ⟨3, by decide⟩), Function.update_of_ne (ha ⟨2, by decide⟩),
      Function.update_of_ne (ha ⟨1, by decide⟩), Function.update_of_ne (ha ⟨0, by decide⟩)]

private theorem exec_leftSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride B : ℕ} {v : Fin 7 → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (hstride : 0 < stride)
    (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d : Fin 7, (v d).natAbs ≤ B)
    (hxIn : x.regs Internal.rInAddr = inBase)
    (hxOut : x.regs Internal.rOutAddr = outBase)
    (hxSt : x.regs Internal.rStride = stride)
    (hmem : ∀ d : Fin 7, x.mem (inBase + d.val * stride) = Signed.encode (v d)) :
    ∃ y, ExecWithin w Internal.leftSliceCode x y 225 ∧
      (∀ d' : Fin 10,
        y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d : Fin 7, baseLeftVal d' d * v d)) ∧
      (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = x.mem a) := by
  obtain ⟨z0, hz0, hz0m, sr0, hz0o⟩ := exec_load7_sliceRegs hw x hinB hxIn hxOut hxSt hmem
  obtain ⟨b0, hb0m, hb0o, sr_b0, k0⟩ := exec_slice_add_bump hw 0 Internal.rV0 Internal.rV3 z0 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr0 hz0o sr0.v0 sr0.v3
  obtain ⟨b1, hb1m, hb1o, sr_b1, k1⟩ := exec_slice_add_bump hw 1 Internal.rV0 Internal.rV4 b0 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr_b0 hb0o sr_b0.v0 sr_b0.v4
  obtain ⟨b2, hb2, hb2m, hb2o, hb2k⟩ :=
    exec_storeBump hw 2 Internal.rV0 b1 houtB (by decide) sr_b1.v0 hb1o sr_b1.st
  have sr_b2 := sr_b1.of_out hb2k
  obtain ⟨b3, hb3m, hb3o, sr_b3, k3⟩ := exec_slice_add_bump hw 3 Internal.rV1 Internal.rV5 b2 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr_b2 hb2o sr_b2.v1 sr_b2.v5
  obtain ⟨b4, hb4m, hb4o, sr_b4, k4⟩ := exec_slice_add_bump hw 4 Internal.rV1 Internal.rV6 b3 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr_b3 hb3o sr_b3.v1 sr_b3.v6
  obtain ⟨b5, hb5, hb5m, hb5o, hb5k⟩ :=
    exec_storeBump hw 5 Internal.rV1 b4 houtB (by decide) sr_b4.v1 hb4o sr_b4.st
  have sr_b5 := sr_b4.of_out hb5k
  obtain ⟨b6, hb6m, hb6o, sr_b6, k6⟩ := exec_slice_sub2_bump hw 6 Internal.rV2 Internal.rV3
    Internal.rV5 b5 houtB (by decide) (by decide) (by decide) (by decide) hB (hvB _) (hvB _)
    (hvB _) sr_b5 hb5o sr_b5.v2 sr_b5.v3 sr_b5.v5
  obtain ⟨b7, hb7m, hb7o, sr_b7, k7⟩ := exec_slice_sub2_bump hw 7 Internal.rV2 Internal.rV4
    Internal.rV6 b6 houtB (by decide) (by decide) (by decide) (by decide) hB (hvB _) (hvB _)
    (hvB _) sr_b6 hb6o sr_b6.v2 sr_b6.v4 sr_b6.v6
  obtain ⟨b8, hb8, hb8m, hb8o, hb8k⟩ :=
    exec_storeBump hw 8 Internal.rV2 b7 houtB (by decide) sr_b7.v2 hb7o sr_b7.st
  obtain ⟨b9, hb9, hb9m⟩ := exec_slice_add2_final hw b8 hB hvB (sr_b7.of_out hb8k) hb8o
  have hspec := mem_update10_spec (m := b9.mem) hstride (by
    rw [hb9m, hb8m, hb7m, hb6m, hb5m, hb4m, hb3m, hb2m, hb1m, hb0m, hz0m])
  refine ⟨b9, ?_, fun d' => ?_, hspec.2⟩
  · unfold Internal.leftSliceCode
    exact (hz0.seq (k0 _ _ _ (k1 _ _ _ (hb2.seq (k3 _ _ _ (k4 _ _ _ (hb5.seq
      (k6 _ _ _ (k7 _ _ _ (hb8.seq hb9)))))))))).mono (by omega)
  · rw [hspec.1 d', baseLeftStep_formula]; fin_cases d' <;> rfl

private theorem exec_rightSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {inBase outBase stride B : ℕ} {v : Fin 7 → ℤ}
    (hinB : inBase + 6 * stride ≤ 16 * widthEnv f)
    (houtB : outBase + 9 * stride ≤ 16 * widthEnv f)
    (hstride : 0 < stride)
    (hB : 3 * B ≤ widthEnv f)
    (hvB : ∀ d : Fin 7, (v d).natAbs ≤ B)
    (hxIn : x.regs Internal.rInAddr = inBase)
    (hxOut : x.regs Internal.rOutAddr = outBase)
    (hxSt : x.regs Internal.rStride = stride)
    (hmem : ∀ d : Fin 7, x.mem (inBase + d.val * stride) = Signed.encode (v d)) :
    ∃ y, ExecWithin w Internal.rightSliceCode x y 225 ∧
      (∀ d' : Fin 10,
        y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d : Fin 7, baseRightVal d' d * v d)) ∧
      (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = x.mem a) := by
  obtain ⟨z0, hz0, hz0m, sr0, hz0o⟩ := exec_load7_sliceRegs hw x hinB hxIn hxOut hxSt hmem
  obtain ⟨b0, hb0m, hb0o, sr_b0, k0⟩ := exec_slice_add_bump hw 0 Internal.rV0 Internal.rV3 z0 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr0 hz0o sr0.v0 sr0.v3
  obtain ⟨b1, hb1m, hb1o, sr_b1, k1⟩ := exec_slice_add_bump hw 1 Internal.rV1 Internal.rV4 b0 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr_b0 hb0o sr_b0.v1 sr_b0.v4
  obtain ⟨b2, hb2m, hb2o, sr_b2, k2⟩ := exec_slice_sub2_bump hw 2 Internal.rV2 Internal.rV3
    Internal.rV4 b1 houtB (by decide) (by decide) (by decide) (by decide) hB (hvB _) (hvB _)
    (hvB _) sr_b1 hb1o sr_b1.v2 sr_b1.v3 sr_b1.v4
  obtain ⟨b3, hb3m, hb3o, sr_b3, k3⟩ := exec_slice_add_bump hw 3 Internal.rV0 Internal.rV5 b2 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr_b2 hb2o sr_b2.v0 sr_b2.v5
  obtain ⟨b4, hb4m, hb4o, sr_b4, k4⟩ := exec_slice_add_bump hw 4 Internal.rV1 Internal.rV6 b3 houtB
    (by decide) (by decide) hB (hvB _) (hvB _) sr_b3 hb3o sr_b3.v1 sr_b3.v6
  obtain ⟨b5, hb5m, hb5o, sr_b5, k5⟩ := exec_slice_sub2_bump hw 5 Internal.rV2 Internal.rV5
    Internal.rV6 b4 houtB (by decide) (by decide) (by decide) (by decide) hB (hvB _) (hvB _)
    (hvB _) sr_b4 hb4o sr_b4.v2 sr_b4.v5 sr_b4.v6
  obtain ⟨b6, hb6, hb6m, hb6o, hb6k⟩ :=
    exec_storeBump hw 6 Internal.rV0 b5 houtB (by decide) sr_b5.v0 hb5o sr_b5.st
  have sr_b6 := sr_b5.of_out hb6k
  obtain ⟨b7, hb7, hb7m, hb7o, hb7k⟩ :=
    exec_storeBump hw 7 Internal.rV1 b6 houtB (by decide) sr_b6.v1 hb6o sr_b6.st
  have sr_b7 := sr_b6.of_out hb7k
  obtain ⟨b8, hb8, hb8m, hb8o, hb8k⟩ :=
    exec_storeBump hw 8 Internal.rV2 b7 houtB (by decide) sr_b7.v2 hb7o sr_b7.st
  obtain ⟨b9, hb9, hb9m⟩ := exec_slice_add2_final hw b8 hB hvB (sr_b7.of_out hb8k) hb8o
  have hspec := mem_update10_spec (m := b9.mem) hstride (by
    rw [hb9m, hb8m, hb7m, hb6m, hb5m, hb4m, hb3m, hb2m, hb1m, hb0m, hz0m])
  refine ⟨b9, ?_, fun d' => ?_, hspec.2⟩
  · unfold Internal.rightSliceCode
    exact (hz0.seq (k0 _ _ _ (k1 _ _ _ (k2 _ _ _ (k3 _ _ _ (k4 _ _ _ (k5 _ _ _
      (hb6.seq (hb7.seq (hb8.seq hb9)))))))))).mono (by omega)
  · rw [hspec.1 d', baseRightStep_formula]; fin_cases d' <;> rfl

private theorem ten_pow_pred_mul_ten {L : ℕ} (hL : 0 < L) : 10 * 10 ^ (L - 1) = 10 ^ L := by
  have hsub : L = (L - 1) + 1 := by omega
  calc 10 * 10 ^ (L - 1) = 10 ^ (L - 1) * 10 := by ring
    _ = 10 ^ ((L - 1) + 1) := (Nat.pow_succ 10 (L - 1)).symm
    _ = 10 ^ L := by rw [← hsub]

private theorem kron_stage_bounds {b c L t M0 W : ℕ} (hb0 : 0 < b) (hb : b ≤ 10) (hc : 0 < c)
    (ht : t < L) (hM0 : c ^ L * M0 ≤ W) :
    b ^ (L - (t + 1)) * 10 * 10 ^ t ≤ 10 ^ L ∧
    b ^ (L - (t + 1)) * 10 ^ t ≤ 10 ^ (L - 1) ∧
    c * (c ^ t * M0) ≤ W ∧
    b ^ (L - t) / b = b ^ (L - (t + 1)) := by
  have htot : b ^ (L - (t + 1)) * 10 * 10 ^ t ≤ 10 ^ L := by
    calc b ^ (L - (t + 1)) * 10 * 10 ^ t = b ^ (L - (t + 1)) * 10 ^ (t + 1) := by
          rw [Nat.pow_succ]; ring
      _ ≤ 10 ^ (L - (t + 1)) * 10 ^ (t + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have h10 : 10 * 10 ^ (L - 1) = 10 ^ L := ten_pow_pred_mul_ten (by omega)
  have hnh : b ^ (L - (t + 1)) * 10 ^ t ≤ 10 ^ (L - 1) := by
    have : 10 * (b ^ (L - (t + 1)) * 10 ^ t) ≤ 10 * 10 ^ (L - 1) := by
      rw [h10]; linarith [htot]
    omega
  have hB : c * (c ^ t * M0) ≤ W := by
    have h1 : c * (c ^ t * M0) = c ^ (t + 1) * M0 := by rw [Nat.pow_succ]; ring
    rw [h1]
    exact (Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right hc ht)).trans hM0
  have hdiv : b ^ (L - t) / b = b ^ (L - (t + 1)) := by
    rw [show L - t = (L - (t + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ hb0]
  exact ⟨htot, hnh, hB, hdiv⟩

private theorem exec_kron7to10LoLoop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (slice : Code .standard 48) (M : Fin 10 → Fin 7 → ℤ)
    (srcCur dstCur : ℕ) (a0 : ℕ → ℤ) (M0 t hi : ℕ) (F : Finset ℕ) (mem0 : ℕ → ℕ)
    (htlt : t < 10 * f.level) (hhi : hi < 7 ^ (10 * f.level - (t + 1)))
    (hRowL1 : ∀ d' : Fin 10, ∑ d : Fin 7, (M d' d).natAbs ≤ 3)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hB_le : 3 * (3 ^ t * M0) ≤ widthEnv f)
    (hsrcW : srcCur + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdstW : dstCur + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdisj : Disjoint (Block.mk srcCur (10 ^ (10 * f.level))).footprint
      (Block.mk dstCur (10 ^ (10 * f.level))).footprint)
    (hdstSub : (Block.mk dstCur (10 ^ (10 * f.level))).footprint ⊆ F)
    (hpres33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → slice.Preserves r)
    (hpresC : ∀ r ∈ ([Internal.rC1, Internal.rC2, Internal.rC3, Internal.rC4] : List (Fin 48)),
      slice.Preserves r)
    (hslice : ∀ (s : Data 48) (inBase outBase stride B : ℕ) (v : Fin 7 → ℤ),
      inBase + 6 * stride ≤ 16 * widthEnv f → outBase + 9 * stride ≤ 16 * widthEnv f →
      0 < stride → 3 * B ≤ widthEnv f → (∀ d : Fin 7, (v d).natAbs ≤ B) →
      s.regs Internal.rInAddr = inBase → s.regs Internal.rOutAddr = outBase →
      s.regs Internal.rStride = stride →
      (∀ d : Fin 7, s.mem (inBase + d.val * stride) = Signed.encode (v d)) →
      ∃ y, ExecWithin w slice s y 225 ∧
        (∀ d' : Fin 10, y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d : Fin 7, M d' d * v d)) ∧
        (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = s.mem a))
    (z : Data 48) (hzs : HoldsSession f z) (hzmod : Modifies F mem0 z.mem)
    (hzStg : z.regs Internal.rStage = t) (hzStr : z.regs Internal.rStride = 10 ^ t)
    (hzNH : z.regs Internal.rNumHi = 7 ^ (10 * f.level - (t + 1)))
    (hzHi : z.regs Internal.rHi = hi) (hzLo : z.regs Internal.rLo = 0)
    (hzSrc : z.regs Internal.rSrc = srcCur) (hzDst : z.regs Internal.rDst = dstCur)
    (hzC1 : z.regs Internal.rC1 = 1) (hzC2 : z.regs Internal.rC2 = 7)
    (hzC3 : z.regs Internal.rC3 = 10)
    (hzSrcM : ∀ idx < 7 ^ (10 * f.level - t) * 10 ^ t,
      z.mem (srcCur + idx) = Signed.encode (kronStages 7 10 M t a0 idx))
    (hzPrev : ∀ hi' < hi, ∀ d' < 10, ∀ lo' < 10 ^ t,
      z.mem (dstCur + ((hi' * 10 + d') * 10 ^ t + lo')) =
        Signed.encode (kronStages 7 10 M (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo'))) :
    ∃ y, ExecWithin w
        (.loop (.lt Internal.rLo Internal.rStride) ram[
          Internal.rInAddr ← Internal.rHi * Internal.rC2;
          Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
          Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
          Internal.rInAddr ← Internal.rSrc + Internal.rInAddr;
          Internal.rOutAddr ← Internal.rHi * Internal.rC3;
          Internal.rOutAddr ← Internal.rOutAddr * Internal.rStride;
          Internal.rOutAddr ← Internal.rOutAddr + Internal.rLo;
          Internal.rOutAddr ← Internal.rDst + Internal.rOutAddr;
          ⟪slice⟫;
          Internal.rLo ← Internal.rLo + Internal.rC1 ])
        z y (10 ^ t * 236 + 2) ∧
      HoldsSession f y ∧ Modifies F mem0 y.mem ∧
      y.regs Internal.rStage = t ∧ y.regs Internal.rStride = 10 ^ t ∧
      y.regs Internal.rNumHi = 7 ^ (10 * f.level - (t + 1)) ∧ y.regs Internal.rHi = hi ∧
      y.regs Internal.rSrc = srcCur ∧ y.regs Internal.rDst = dstCur ∧
      y.regs Internal.rC1 = 1 ∧ y.regs Internal.rC2 = 7 ∧ y.regs Internal.rC3 = 10 ∧
      (∀ idx < 7 ^ (10 * f.level - t) * 10 ^ t,
        y.mem (srcCur + idx) = Signed.encode (kronStages 7 10 M t a0 idx)) ∧
      (∀ hi' < hi, ∀ d' < 10, ∀ lo' < 10 ^ t,
        y.mem (dstCur + ((hi' * 10 + d') * 10 ^ t + lo')) =
          Signed.encode (kronStages 7 10 M (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo'))) ∧
      (∀ d' < 10, ∀ lo' < 10 ^ t,
        y.mem (dstCur + ((hi * 10 + d') * 10 ^ t + lo')) =
          Signed.encode (kronStages 7 10 M (t + 1) a0 ((hi * 10 + d') * 10 ^ t + lo'))) := by
  set L := 10 * f.level
  set stride := 10 ^ t
  set numHi := 7 ^ (L - (t + 1))
  have htle : t ≤ L := htlt.le
  have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
  have hsub : L - t = (L - (t + 1)) + 1 := by omega
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit_all : ∀ u, u ≤ 16 * widthEnv f → Fits w u := fun u hu => fits_of_le_widthEnv hw hu
  have htot_in : 7 ^ (L - t) * stride ≤ 10 ^ L := by
    calc 7 ^ (L - t) * 10 ^ t ≤ 10 ^ (L - t) * 10 ^ t :=
          Nat.mul_le_mul_right _ (seven_pow_le_ten_pow _)
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel htle]
  have htot_out : numHi * 10 * stride ≤ 10 ^ L :=
    (kron_stage_bounds (b := 7) (c := 1) (M0 := 0) (W := 0) (by decide) (by decide) (by decide) htlt
      (by simp)).1
  have hhi7_stride : (hi * 7 + 7) * stride ≤ 7 ^ (L - t) * stride := by
    have h1 : (hi + 1) * 7 ≤ numHi * 7 := Nat.mul_le_mul_right 7 hhi
    have h2 : numHi * 7 = 7 ^ (L - t) := by dsimp only [numHi]; rw [hsub, Nat.pow_succ]
    exact Nat.mul_le_mul_right stride (by omega)
  have hhi10_stride : (hi * 10 + 10) * stride ≤ 10 ^ L := by
    have h1 : (hi + 1) * 10 ≤ numHi * 10 := Nat.mul_le_mul_right 10 hhi
    exact (Nat.mul_le_mul_right stride (by omega)).trans htot_out
  let I : ℕ → Data 48 → Prop := fun lo st =>
    lo ≤ stride ∧ HoldsSession f st ∧ Modifies F mem0 st.mem ∧
    st.regs Internal.rStage = t ∧ st.regs Internal.rStride = stride ∧
    st.regs Internal.rNumHi = numHi ∧ st.regs Internal.rHi = hi ∧ st.regs Internal.rLo = lo ∧
    st.regs Internal.rSrc = srcCur ∧ st.regs Internal.rDst = dstCur ∧
    st.regs Internal.rC1 = 1 ∧ st.regs Internal.rC2 = 7 ∧ st.regs Internal.rC3 = 10 ∧
    (∀ idx < 7 ^ (L - t) * stride,
      st.mem (srcCur + idx) = Signed.encode (kronStages 7 10 M t a0 idx)) ∧
    (∀ hi' < hi, ∀ d' < 10, ∀ lo' < stride,
      st.mem (dstCur + ((hi' * 10 + d') * stride + lo')) =
        Signed.encode (kronStages 7 10 M (t + 1) a0 ((hi' * 10 + d') * stride + lo'))) ∧
    (∀ d' < 10, ∀ lo' < lo,
      st.mem (dstCur + ((hi * 10 + d') * stride + lo')) =
        Signed.encode (kronStages 7 10 M (t + 1) a0 ((hi * 10 + d') * stride + lo')))
  obtain ⟨lo', y, he, hIy, hexit⟩ :=
    ExecWithin.loop_invariant_state (T := 234) (cond := .lt Internal.rLo Internal.rStride)
      I (fun lo => stride - lo)
      (fun lo st hIlo hc => by
        rcases hIlo with ⟨hlole, hss1, hmod1, hStg1, hStr1, hNH1, hHi1, hLo1, hSrc1, hDst1,
          hC11, hC21, hC31, hSrcM, hPrevHi, hCurrHi⟩
        have hlol : lo < stride := by
          dsimp only [Cond.Holds] at hc; rw [hLo1, hStr1] at hc; exact hc
        have hhi7_le : hi * 7 * stride + 6 * stride + lo < 7 ^ (L - t) * stride := by
          have : (hi * 7 + 7) * stride = hi * 7 * stride + 6 * stride + stride := by ring
          omega
        have hhi10_le : hi * 10 * stride + 9 * stride + lo < 10 ^ L := by
          have : (hi * 10 + 10) * stride = hi * 10 * stride + 9 * stride + stride := by ring
          omega
        have hfi1 : Fits w (hi * 7) := hfit_all _ (by
          have : hi * 7 ≤ hi * 7 * stride := Nat.le_mul_of_pos_right _ hstride_pos; omega)
        have hfi2 : Fits w (hi * 7 * stride) := hfit_all _ (by omega)
        have hfi3 : Fits w (hi * 7 * stride + lo) := hfit_all _ (by omega)
        have hfi4 : Fits w (srcCur + (hi * 7 * stride + lo)) := hfit_all _ (by omega)
        have hfo1 : Fits w (hi * 10) := hfit_all _ (by
          have : hi * 10 ≤ hi * 10 * stride := Nat.le_mul_of_pos_right _ hstride_pos; omega)
        have hfo2 : Fits w (hi * 10 * stride) := hfit_all _ (by omega)
        have hfo3 : Fits w (hi * 10 * stride + lo) := hfit_all _ (by omega)
        have hfo4 : Fits w (dstCur + (hi * 10 * stride + lo)) := hfit_all _ (by omega)
        have hflo1 : Fits w (lo + 1) := hfit_all _ (by
          have hst : stride ≤ 10 ^ L := by
            dsimp only [stride]; exact Nat.pow_le_pow_right (by decide) htle
          have h1 : lo + 1 ≤ 10 ^ L := by omega
          omega)
        let v : Fin 7 → ℤ := fun d => kronStages 7 10 M t a0 ((hi * 7 + d.val) * stride + lo)
        have hvB : ∀ d : Fin 7, (v d).natAbs ≤ 3 ^ t * M0 := by
          intro d
          refine kronStages_natAbs_le 7 10 M 3 hRowL1 L t a0 M0 ha0B htle _ ?_
          have h1 : d.val * stride ≤ 6 * stride := Nat.mul_le_mul_right stride (by omega)
          have h2 : (hi * 7 + d.val) * stride + lo = hi * 7 * stride + d.val * stride + lo := by
            ring
          change (hi * 7 + d.val) * stride + lo < 7 ^ (L - t) * stride
          omega
        refine ⟨lo + 1, ?_⟩
        have hstep : ∃ y', ExecWithin w ram[
            Internal.rInAddr ← Internal.rHi * Internal.rC2;
            Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
            Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
            Internal.rInAddr ← Internal.rSrc + Internal.rInAddr;
            Internal.rOutAddr ← Internal.rHi * Internal.rC3;
            Internal.rOutAddr ← Internal.rOutAddr * Internal.rStride;
            Internal.rOutAddr ← Internal.rOutAddr + Internal.rLo;
            Internal.rOutAddr ← Internal.rDst + Internal.rOutAddr;
            ⟪slice⟫;
            Internal.rLo ← Internal.rLo + Internal.rC1 ] st y' 234 ∧ I (lo + 1) y' := by
          refine (WP.seq ?_).exists_execWithin
          wram_exec [hHi1, hC21, hStr1, hLo1, hSrc1, hC31, hDst1,
            hfi1, hfi2, hfi3, hfi4, hfo1, hfo2, hfo3, hfo4]
          wram_call (hslice _ (srcCur + (hi * 7 * stride + lo))
            (dstCur + (hi * 10 * stride + lo)) stride (3 ^ t * M0) v
            (by omega) (by omega) hstride_pos hB_le hvB
            (by wram_simp) (by wram_simp) (by wram_simp [hStr1])
            (fun d => by
              wram_simp
              have haddr : srcCur + (hi * 7 * stride + lo) + d.val * stride =
                  srcCur + ((hi * 7 + d.val) * stride + lo) := by ring
              rw [haddr]
              refine hSrcM _ ?_
              have h1 : d.val * stride ≤ 6 * stride := Nat.mul_le_mul_right stride (by omega)
              have h2 : (hi * 7 + d.val) * stride + lo = hi * 7 * stride + d.val * stride + lo := by
                ring
              omega)) with z1 ⟨hz1Out, hz1Frame⟩
          have hreg33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → z1.regs r = st.regs r := by
            intro r hr1 hr2
            rw [ExecWithin.regs_eq ‹ExecWithin w slice _ z1 225› (hpres33 r hr1 hr2)]
            have hneOut : r ≠ Internal.rOutAddr := fun h => by
              rw [h] at hr2; exact absurd hr2 (by decide)
            have hneIn : r ≠ Internal.rInAddr := fun h => by
              rw [h] at hr2; exact absurd hr2 (by decide)
            simp only [Data.set_regs_of_ne hneOut, Data.set_regs_of_ne hneIn]
          have hregC : ∀ r ∈ ([Internal.rC1, Internal.rC2, Internal.rC3] : List (Fin 48)),
              z1.regs r = st.regs r := by
            intro r hr
            rw [ExecWithin.regs_eq ‹ExecWithin w slice _ z1 225›
              (hpresC r (by simp only [List.mem_cons] at hr ⊢; tauto))]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> wram_simp
          have hz1Lo : z1.regs Internal.rLo = lo := by
            rw [hreg33 Internal.rLo (by decide) (by decide), hLo1]
          have hz1C1 : z1.regs Internal.rC1 = 1 := by
            rw [hregC Internal.rC1 (by decide), hC11]
          wram_exec [hz1Lo, hz1C1, hflo1]
          have hz1_writes_dst : ∀ d' : Fin 10,
              dstCur + (hi * 10 * stride + lo) + d'.val * stride ∈
                (Block.mk dstCur (10 ^ L)).footprint := by
            intro d'
            simp only [Block.mem_footprint, Block.Owns]
            have h1 : d'.val * stride ≤ 9 * stride := Nat.mul_le_mul_right stride (by omega)
            omega
          refine ⟨hlol, holdsSession_of_eq hss1 (fun r hr1 hr2 => by
              rw [set_regs_of_le26 (by decide) hr2]
              exact hreg33 r hr1 (by omega)), ?_,
            by wram_simp [hreg33 Internal.rStage (by decide) (by decide), hStg1],
            by wram_simp [hreg33 Internal.rStride (by decide) (by decide), hStr1],
            by wram_simp [hreg33 Internal.rNumHi (by decide) (by decide), hNH1],
            by wram_simp [hreg33 Internal.rHi (by decide) (by decide), hHi1],
            by wram_simp,
            by wram_simp [hreg33 Internal.rSrc (by decide) (by decide), hSrc1],
            by wram_simp [hreg33 Internal.rDst (by decide) (by decide), hDst1],
            by wram_simp [hz1C1],
            by wram_simp [hregC Internal.rC2 (by decide), hC21],
            by wram_simp [hregC Internal.rC3 (by decide), hC31], ?_, ?_, ?_⟩
          · intro a ha
            rw [Data.set_mem, hz1Frame a (fun d' heq => ha (hdstSub (heq ▸ hz1_writes_dst d')))]
            exact hmod1 a ha
          · intro idx hidx_in
            have hidx_lt : idx < 10 ^ L := lt_of_lt_of_le hidx_in htot_in
            have hsrc_in : srcCur + idx ∈ (Block.mk srcCur (10 ^ L)).footprint := by
              simp only [Block.mem_footprint, Block.Owns]; exact ⟨by omega, by omega⟩
            rw [Data.set_mem, hz1Frame _ (fun d' heq => by
              have hmem_dst : srcCur + idx ∈ (Block.mk dstCur (10 ^ L)).footprint := by
                rw [heq]; exact hz1_writes_dst d'
              exact Finset.disjoint_left.mp hdisj hsrc_in hmem_dst)]
            exact hSrcM idx hidx_in
          · intro hi' hhi' d' hd' lo' hlo'
            rw [Data.set_mem, hz1Frame _ (fun d'' heq => by
              have h1 : (hi' * 10 + d') * stride + lo' = (hi * 10 + d''.val) * stride + lo := by
                linarith
              have hdiv := congrArg (· / stride) h1
              rw [Nat.add_comm ((hi' * 10 + d') * _), Nat.add_mul_div_right _ _ hstride_pos,
                Nat.div_eq_of_lt hlo', Nat.zero_add,
                Nat.add_comm ((hi * 10 + d''.val) * _), Nat.add_mul_div_right _ _ hstride_pos,
                Nat.div_eq_of_lt hlol, Nat.zero_add] at hdiv
              omega)]
            exact hPrevHi hi' hhi' d' hd' lo' hlo'
          · intro d' hd' lo' hlo'
            by_cases hlo_eq : lo' = lo
            · rcases hlo_eq with rfl
              have haddr : dstCur + ((hi * 10 + d') * stride + lo') =
                  dstCur + (hi * 10 * stride + lo') + d' * stride := by ring
              rw [Data.set_mem, haddr, hz1Out ⟨d', hd'⟩]
              congr 1
              simp only [kronStages, kronStage]
              have hmod_s : ((hi * 10 + d') * stride + lo') % stride = lo' := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlol]
              have hdiv_s : ((hi * 10 + d') * stride + lo') / stride = hi * 10 + d' := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hstride_pos,
                  Nat.div_eq_of_lt hlol, Nat.zero_add]
              have hmod10 : (hi * 10 + d') % 10 = d' := by
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd']
              have hdiv10 : (hi * 10 + d') / 10 = hi := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 10),
                  Nat.div_eq_of_lt hd', Nat.zero_add]
              simp only [stride, hmod_s, hdiv_s, hmod10, hdiv10, hd', ↓reduceDIte]
              rfl
            · rw [Data.set_mem, hz1Frame _ (fun d'' heq => by
                have h1 : (hi * 10 + d') * stride + lo' = (hi * 10 + d''.val) * stride + lo := by
                  linarith
                have hmod := congrArg (· % stride) h1
                simp only [Nat.mul_add_mod_self_right,
                  Nat.mod_eq_of_lt (show lo' < stride by omega),
                  Nat.mod_eq_of_lt hlol] at hmod
                exact hlo_eq hmod)]
              exact hCurrHi d' hd' lo' (by omega)
        obtain ⟨y', hy', hIy'⟩ := hstep
        exact ⟨y', hy', hIy', by omega⟩)
      (s := 0) (x := z)
      ⟨Nat.zero_le _, hzs, hzmod, hzStg, hzStr, hzNH, hzHi, hzLo, hzSrc, hzDst, hzC1, hzC2, hzC3,
        hzSrcM, hzPrev, fun _ _ _ hlo' => by omega⟩
  have hlo_eq : lo' = stride := by
    dsimp only [Cond.Holds] at hexit
    rw [hIy.2.2.2.2.2.2.2.1, hIy.2.2.2.2.1] at hexit
    omega
  subst hlo_eq
  rcases hIy with ⟨_, hys, hymod, hyStg, hyStr, hyNH, hyHi, _, hySrc, hyDst, hyC1, hyC2, hyC3,
    hySrcM, hyPrev, hyCurr⟩
  exact ⟨y, by simpa only [Nat.sub_zero] using he, hys, hymod, hyStg, hyStr, hyNH, hyHi, hySrc,
    hyDst, hyC1, hyC2, hyC3, hySrcM, hyPrev, hyCurr⟩

private theorem exec_stageLoop {f : RectCallFrame} {w T : ℕ} (body : Code .standard 48)
    (stageInv : ℕ → Data 48 → Prop)
    (hinv : ∀ t s, stageInv t s → t ≤ 10 * f.level ∧ HoldsSession f s ∧ s.regs Internal.rStage = t)
    (hbody : ∀ t s, stageInv t s → t < 10 * f.level →
      ∃ y, ExecWithin w body s y T ∧ stageInv (t + 1) y)
    (z : Data 48) (hIz : stageInv 0 z) :
    ∃ y, ExecWithin w (.loop (.lt Internal.rStage Internal.rL) body) z y
        (10 * f.level * (T + 2) + 2) ∧ stageInv (10 * f.level) y := by
  set L := 10 * f.level
  obtain ⟨t', y, he, hIy, hexit⟩ :=
    ExecWithin.loop_invariant_state (T := T) (cond := .lt Internal.rStage Internal.rL)
      stageInv (fun t => L - t)
      (fun t st hIt hc => by
        have hi := hinv t st hIt
        have htlt : t < L := by
          dsimp only [Cond.Holds] at hc; rw [hi.2.2, hi.2.1.rL_eq] at hc; exact hc
        obtain ⟨y', hy', hIy'⟩ := hbody t st hIt htlt
        exact ⟨t + 1, y', hy', hIy', by omega⟩) (s := 0) (x := z) hIz
  have hi := hinv t' y hIy
  have ht_eq : t' = L := by
    dsimp only [Cond.Holds] at hexit; rw [hi.2.2, hi.2.1.rL_eq] at hexit; dsimp only [L] at *; omega
  subst ht_eq; exact ⟨y, by simpa only [Nat.sub_zero] using he, hIy⟩

private theorem stage_time_le (L c : ℕ) :
    L * (c * 10 ^ L + 2) ≤ (c + 4) * (L + 1) * 10 ^ L := by
  have hpos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have h1 : L * (c * 10 ^ L + 2) ≤ L * ((c + 2) * 10 ^ L) :=
    Nat.mul_le_mul_left L (by nlinarith)
  have h2 : L * ((c + 2) * 10 ^ L) ≤ (L + 1) * ((c + 4) * 10 ^ L) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  linarith

private theorem exec_kron7to10Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (slice : Code .standard 48) (M : Fin 10 → Fin 7 → ℤ) (initSrc : Fin 48)
    (srcBase : ℕ) (a0 : ℕ → ℤ) (M0 : ℕ)
    (hRowL1 : ∀ t : Fin 10, ∑ d : Fin 7, (M t d).natAbs ≤ 3)
    (ha0B : ∀ i < 7 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hM0B : 3 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (hpres33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → slice.Preserves r)
    (hpresC : ∀ r ∈ ([Internal.rC1, Internal.rC2, Internal.rC3, Internal.rC4] : List (Fin 48)),
      slice.Preserves r)
    (hslice : ∀ (s : Data 48) (inBase outBase stride B : ℕ) (v : Fin 7 → ℤ),
      inBase + 6 * stride ≤ 16 * widthEnv f → outBase + 9 * stride ≤ 16 * widthEnv f →
      0 < stride → 3 * B ≤ widthEnv f → (∀ d : Fin 7, (v d).natAbs ≤ B) →
      s.regs Internal.rInAddr = inBase → s.regs Internal.rOutAddr = outBase →
      s.regs Internal.rStride = stride →
      (∀ d : Fin 7, s.mem (inBase + d.val * stride) = Signed.encode (v d)) →
      ∃ y, ExecWithin w slice s y 225 ∧
        (∀ d' : Fin 10, y.mem (outBase + d'.val * stride) =
          Signed.encode (∑ d : Fin 7, M d' d * v d)) ∧
        (∀ a, (∀ d' : Fin 10, a ≠ outBase + d'.val * stride) → y.mem a = s.mem a))
    (x : Data 48) (hs : HoldsSession f x) (hinitSrc : x.regs initSrc = srcBase)
    (hsrcRange : srcBase + 10 ^ (10 * f.level) ≤ f.scratchPtr + 4 * 10 ^ (10 * f.level))
    (hdisjBuf1 : Disjoint (Block.mk srcBase (10 ^ (10 * f.level))).footprint
      (buf1Block f).footprint)
    (hxMem : ∀ idx < 7 ^ (10 * f.level), x.mem (srcBase + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w (Internal.kron7to10Code slice initSrc) x y
        (40 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧
      Modifies ((Block.mk srcBase (10 ^ (10 * f.level))).footprint ∪ (buf1Block f).footprint)
        x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (srcBase + idx) = Signed.encode (kronStages 7 10 M (10 * f.level) a0 idx) := by
  set L := 10 * f.level
  set buf1Base := f.scratchPtr + 10 ^ L
  set F := (Block.mk srcBase (10 ^ L)).footprint ∪ (buf1Block f).footprint
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hsrc_le_w : srcBase + 10 ^ L ≤ widthEnv f := by omega
  have hbuf1_le_w : buf1Base + 10 ^ L ≤ widthEnv f := by dsimp only [buf1Base]; omega
  let srcOf : ℕ → ℕ := fun t => if t % 2 = 0 then srcBase else buf1Base
  let dstOf : ℕ → ℕ := fun t => if t % 2 = 0 then buf1Base else srcBase
  have hdisj_sd : ∀ t : ℕ,
      Disjoint (Block.mk (srcOf t) (10 ^ L)).footprint (Block.mk (dstOf t) (10 ^ L)).footprint := by
    intro t; dsimp only [srcOf, dstOf]
    split_ifs
    · exact hdisjBuf1
    · exact hdisjBuf1.symm
  have hdst_sub : ∀ t : ℕ, (Block.mk (dstOf t) (10 ^ L)).footprint ⊆ F := by
    intro t; dsimp only [dstOf, F]
    split_ifs
    · exact Finset.subset_union_right
    · exact Finset.subset_union_left
  have hsrc_bound : ∀ t : ℕ, srcOf t + 10 ^ L ≤ widthEnv f := by
    intro t; dsimp only [srcOf]; split_ifs <;> omega
  have hdst_bound : ∀ t : ℕ, dstOf t + 10 ^ L ≤ widthEnv f := by
    intro t; dsimp only [dstOf]; split_ifs <;> omega
  let stageInv : ℕ → Data 48 → Prop := fun t s =>
    t ≤ L ∧ HoldsSession f s ∧ Modifies F x.mem s.mem ∧
    s.regs Internal.rStage = t ∧ s.regs Internal.rStride = 10 ^ t ∧
    s.regs Internal.rNumHi = 7 ^ (L - t) ∧
    s.regs Internal.rSrc = srcOf t ∧ s.regs Internal.rDst = dstOf t ∧
    s.regs Internal.rC1 = 1 ∧ s.regs Internal.rC2 = 7 ∧ s.regs Internal.rC3 = 10 ∧
    ∀ idx < 7 ^ (L - t) * 10 ^ t,
      s.mem (srcOf t + idx) = Signed.encode (kronStages 7 10 M t a0 idx)
  have hstageBody : ∀ (t : ℕ) (s : Data 48), stageInv t s → t < L →
      ∃ y, ExecWithin w ram[
        Internal.rNumHi ← Internal.rNumHi / Internal.rC2;
        Internal.rHi ← #0;
        while Internal.rHi < Internal.rNumHi do [
          Internal.rLo ← #0;
          while Internal.rLo < Internal.rStride do [
            Internal.rInAddr ← Internal.rHi * Internal.rC2;
            Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
            Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
            Internal.rInAddr ← Internal.rSrc + Internal.rInAddr;
            Internal.rOutAddr ← Internal.rHi * Internal.rC3;
            Internal.rOutAddr ← Internal.rOutAddr * Internal.rStride;
            Internal.rOutAddr ← Internal.rOutAddr + Internal.rLo;
            Internal.rOutAddr ← Internal.rDst + Internal.rOutAddr;
            ⟪slice⟫;
            Internal.rLo ← Internal.rLo + Internal.rC1 ];
          Internal.rHi ← Internal.rHi + Internal.rC1 ];
        Internal.rC4 ← Internal.rSrc; Internal.rSrc ← Internal.rDst; Internal.rDst ← Internal.rC4;
        Internal.rStride ← Internal.rStride * Internal.rC3;
        Internal.rStage ← Internal.rStage + Internal.rC1 ] s y (36 * 10 ^ L) ∧
        stageInv (t + 1) y := by
    intro t s hI htlt
    rcases hI with ⟨htle, hss, hmod, hsStg, hsStr, hsNH, hsSrc, hsDst, hsC1, hsC2, hsC3, hsMem⟩
    set stride := 10 ^ t
    set numHi := 7 ^ (L - (t + 1))
    have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
    obtain ⟨htot_out, hnh_stride, hB_le, hnh_div⟩ :=
      kron_stage_bounds (b := 7) (c := 3) (by decide) (by decide) (by decide) htlt hM0B
    change numHi * stride ≤ 10 ^ (L - 1) at hnh_stride
    change 7 ^ (L - t) / 7 = numHi at hnh_div
    have h10_sub : 10 * 10 ^ (L - 1) = 10 ^ L := ten_pow_pred_mul_ten (by omega)
    let hiInv : ℕ → Data 48 → Prop := fun hi st =>
      hi ≤ numHi ∧ HoldsSession f st ∧ Modifies F x.mem st.mem ∧
      st.regs Internal.rStage = t ∧ st.regs Internal.rStride = stride ∧
      st.regs Internal.rNumHi = numHi ∧ st.regs Internal.rHi = hi ∧
      st.regs Internal.rSrc = srcOf t ∧ st.regs Internal.rDst = dstOf t ∧
      st.regs Internal.rC1 = 1 ∧ st.regs Internal.rC2 = 7 ∧ st.regs Internal.rC3 = 10 ∧
      (∀ idx < 7 ^ (L - t) * stride,
        st.mem (srcOf t + idx) = Signed.encode (kronStages 7 10 M t a0 idx)) ∧
      (∀ hi' < hi, ∀ d' < 10, ∀ lo' < stride,
        st.mem (dstOf t + ((hi' * 10 + d') * stride + lo')) =
          Signed.encode (kronStages 7 10 M (t + 1) a0 ((hi' * 10 + d') * stride + lo')))
    have hhiLoop : ∀ z : Data 48, hiInv 0 z →
        ∃ y, ExecWithin w
            (.loop (.lt Internal.rHi Internal.rNumHi) ram[
              Internal.rLo ← #0;
              while Internal.rLo < Internal.rStride do [
                Internal.rInAddr ← Internal.rHi * Internal.rC2;
                Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
                Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
                Internal.rInAddr ← Internal.rSrc + Internal.rInAddr;
                Internal.rOutAddr ← Internal.rHi * Internal.rC3;
                Internal.rOutAddr ← Internal.rOutAddr * Internal.rStride;
                Internal.rOutAddr ← Internal.rOutAddr + Internal.rLo;
                Internal.rOutAddr ← Internal.rDst + Internal.rOutAddr;
                ⟪slice⟫;
                Internal.rLo ← Internal.rLo + Internal.rC1 ];
              Internal.rHi ← Internal.rHi + Internal.rC1 ])
            z y (numHi * (stride * 236 + 6) + 2) ∧
          hiInv numHi y := by
      intro z hIz
      obtain ⟨hi', y, he, hIy, hexit⟩ :=
        ExecWithin.loop_invariant_state (T := stride * 236 + 4)
          (cond := .lt Internal.rHi Internal.rNumHi) hiInv (fun hi => numHi - hi)
          (fun hi st hIhi hc => by
            rcases hIhi with ⟨hhile, hss1, hmod1, hStg1, hStr1, hNH1, hHi1, hSrc1, hDst1,
              hC11, hC21, hC31, hSrcM, hPrevHi⟩
            have hhilt : hi < numHi := by
              dsimp only [Cond.Holds] at hc; rw [hHi1, hNH1] at hc; exact hc
            have hfhi1 : Fits w (hi + 1) := hfit_all _ (by
              have : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ hstride_pos; omega)
            refine ⟨hi + 1, ?_⟩
            have hstep : ∃ y', ExecWithin w ram[
                Internal.rLo ← #0;
                while Internal.rLo < Internal.rStride do [
                  Internal.rInAddr ← Internal.rHi * Internal.rC2;
                  Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
                  Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
                  Internal.rInAddr ← Internal.rSrc + Internal.rInAddr;
                  Internal.rOutAddr ← Internal.rHi * Internal.rC3;
                  Internal.rOutAddr ← Internal.rOutAddr * Internal.rStride;
                  Internal.rOutAddr ← Internal.rOutAddr + Internal.rLo;
                  Internal.rOutAddr ← Internal.rDst + Internal.rOutAddr;
                  ⟪slice⟫;
                  Internal.rLo ← Internal.rLo + Internal.rC1 ];
                Internal.rHi ← Internal.rHi + Internal.rC1 ] st y' (stride * 236 + 4) ∧
                hiInv (hi + 1) y' := by
              refine (WP.seq ?_).exists_execWithin
              wram_exec [hfit0]
              wram_call (exec_kron7to10LoLoop hw slice M (srcOf t) (dstOf t) a0 M0 t hi F x.mem
                htlt hhilt hRowL1 ha0B hB_le (hsrc_bound t) (hdst_bound t) (hdisj_sd t)
                (hdst_sub t) hpres33 hpresC hslice _
                (holdsSession_of_eq hss1 (fun r _ hr2 => by rw [set_regs_of_le26 (by decide) hr2]))
                hmod1 (by wram_simp [hStg1]) (by wram_simp [hStr1]; rfl)
                (by wram_simp [hNH1]; rfl)
                (by wram_simp [hHi1]) (by wram_simp) (by wram_simp [hSrc1]) (by wram_simp [hDst1])
                (by wram_simp [hC11]) (by wram_simp [hC21]) (by wram_simp [hC31]) hSrcM hPrevHi)
                with z1 ⟨hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, hz1Hi, hz1Src, hz1Dst,
                  hz1C1, hz1C2, hz1C3, hz1SrcM, hz1Prev, hz1Curr⟩
              wram_exec [hz1Hi, hz1C1, hfhi1]
              refine ⟨hhilt, holdsSession_of_eq hz1s (fun r _ hr2 => by
                  rw [set_regs_of_le26 (by decide) hr2]),
                hz1mod, by wram_simp [hz1Stg], by wram_simp [hz1Str]; rfl,
                by wram_simp [hz1NH]; rfl,
                by wram_simp, by wram_simp [hz1Src], by wram_simp [hz1Dst], by wram_simp [hz1C1],
                by wram_simp [hz1C2], by wram_simp [hz1C3], hz1SrcM, ?_⟩
              intro hi'' hhi'' d' hd' lo' hlo'
              by_cases heq : hi'' = hi
              · subst heq; exact hz1Curr d' hd' lo' hlo'
              · exact hz1Prev hi'' (by omega) d' hd' lo' hlo'
            obtain ⟨y', hy', hIy'⟩ := hstep
            exact ⟨y', hy', hIy', by omega⟩)
          (s := 0) (x := z) hIz
      have hhi_eq : hi' = numHi := by
        dsimp only [Cond.Holds] at hexit; rw [hIy.2.2.2.2.2.2.1, hIy.2.2.2.2.2.1] at hexit; omega
      subst hhi_eq
      exact ⟨y, by simpa only [Nat.sub_zero] using he, hIy⟩
    have hfnh : Fits w numHi := hfit_all _ (by
      have : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ hstride_pos; omega)
    have hfstr10 : Fits w (stride * 10) := hfit_all _ (by
      have : stride * 10 = 10 ^ (t + 1) := by dsimp only [stride]; rw [Nat.pow_succ]
      have : 10 ^ (t + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) htlt
      omega)
    have hft1 : Fits w (t + 1) := hfit_all _ (by omega)
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hsNH, hsC2, hnh_div, hfnh, hfit0]
    wram_call (hhiLoop _ ⟨Nat.zero_le _,
      holdsSession_of_eq hss (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
      hmod, by wram_simp [hsStg], by wram_simp [hsStr], by wram_simp, by wram_simp,
      by wram_simp [hsSrc], by wram_simp [hsDst], by wram_simp [hsC1], by wram_simp [hsC2],
      by wram_simp [hsC3], hsMem, fun _ h0 => by omega⟩)
      with z1 ⟨_, hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, _, hz1Src, hz1Dst,
        hz1C1, hz1C2, hz1C3, _, hz1DstM⟩
    wram_exec [hz1Src, hz1Dst, hz1Str, hz1C3, hfstr10, hz1Stg, hz1C1, hft1]
    have htime_stage :
        numHi * (stride * 236 + 6) + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 36 * 10 ^ L := by
      have h1 : numHi * (stride * 236 + 6) = numHi * stride * 236 + numHi * 6 := by ring
      have h2 : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ hstride_pos
      have h3 : 1 ≤ 10 ^ (L - 1) := Nat.pow_pos (by decide)
      omega
    have hsrc_swap : dstOf t = srcOf (t + 1) := by
      dsimp only [srcOf, dstOf]
      by_cases hpar : t % 2 = 0
      · simp only [hpar, ↓reduceIte, show (t + 1) % 2 = 1 by omega, Nat.one_ne_zero]
      · simp only [hpar, ↓reduceIte, show (t + 1) % 2 = 0 by omega]
    have hdst_swap : srcOf t = dstOf (t + 1) := by
      dsimp only [srcOf, dstOf]
      by_cases hpar : t % 2 = 0
      · simp only [hpar, ↓reduceIte, show (t + 1) % 2 = 1 by omega, Nat.one_ne_zero]
      · simp only [hpar, ↓reduceIte, show (t + 1) % 2 = 0 by omega]
    refine ⟨by omega, ⟨htlt,
      holdsSession_of_eq hz1s (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2]),
      hz1mod, by wram_simp, by wram_simp; dsimp only [stride]; rw [Nat.pow_succ],
      by wram_simp [hz1NH]; rfl, by wram_simp [hsrc_swap], by wram_simp [hdst_swap],
      by wram_simp [hz1C1], by wram_simp [hz1C2], by wram_simp [hz1C3], ?_⟩⟩
    intro idx hidx
    rw [← hsrc_swap]
    set lo' := idx % stride
    set q' := idx / stride
    set d' := q' % 10
    set hi' := q' / 10
    have hlo'_lt : lo' < stride := Nat.mod_lt _ hstride_pos
    have hd'_lt : d' < 10 := Nat.mod_lt _ (by decide)
    have hq'_lt : q' < numHi * 10 := by
      have hidx' : idx < numHi * 10 * stride := by
        have : 7 ^ (L - (t + 1)) * 10 ^ (t + 1) = numHi * 10 * stride := by
          dsimp only [numHi, stride]; rw [Nat.pow_succ]; ring
        linarith
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hhi'_lt : hi' < numHi := Nat.div_lt_of_lt_mul (by linarith)
    have hidx_eq : idx = (hi' * 10 + d') * stride + lo' := by
      calc idx = stride * q' + lo' := (Nat.div_add_mod idx stride).symm
        _ = stride * (10 * hi' + d') + lo' := by rw [Nat.div_add_mod q' 10]
        _ = (hi' * 10 + d') * stride + lo' := by ring
    rw [hidx_eq]
    exact hz1DstM hi' hhi'_lt d' hd'_lt lo' hlo'_lt
  unfold Internal.kron7to10Code
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hinitSrc, hs.rBuf1_eq, hfit0, fits_const hw (c := 1) (by decide), hs.rPow7_eq,
    fits_const hw (c := 7) (by decide), fits_const hw (c := 10) (by decide)]
  have hstageLoop := exec_stageLoop (f := f) (w := w) (T := 36 * 10 ^ L) _ stageInv
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) hstageBody
  have hI0 : stageInv 0
      ((((((((x.set Internal.rSrc srcBase).set Internal.rDst
        (f.scratchPtr + 10 ^ (10 * f.level))).set Internal.rStage 0).set Internal.rStride 1).set
        Internal.rNumHi (7 ^ (10 * f.level))).set Internal.rC1 1).set Internal.rC2 7).set
        Internal.rC3 10) := by
    refine ⟨Nat.zero_le _,
      holdsSession_of_eq hs (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
      Modifies.refl _ _, by wram_simp, by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp; dsimp only [srcOf]; simp only [Nat.zero_mod, ↓reduceIte],
      by wram_simp; dsimp only [dstOf, buf1Base, L]; simp only [Nat.zero_mod, ↓reduceIte],
      by wram_simp, by wram_simp, by wram_simp,
      fun idx hidx => by
        simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one] at hidx
        dsimp only [srcOf]
        simp only [Nat.zero_mod, ↓reduceIte, kronStages]
        exact hxMem idx hidx⟩
  wram_call (hstageLoop _ hI0) with y ⟨_, hys, hymod, _, _, _, _, _, _, _, _, hyMem⟩
  have hLeven : srcOf L = srcBase := by
    dsimp only [srcOf, L]; simp only [show 10 * f.level % 2 = 0 by omega, ↓reduceIte]
  refine ⟨?_, hys, hymod, fun idx hidx => ?_⟩
  · have : 10 * f.level * (36 * 10 ^ (10 * f.level) + 2) ≤
        40 * (10 * f.level + 1) * 10 ^ (10 * f.level) := stage_time_le (10 * f.level) 36
    dsimp only [L] at *; omega
  · rw [← hLeven]
    exact hyMem idx (by simpa only [L, Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)

private theorem exec_phase6PointwiseMulCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (x : Data 48) (hs : HoldsSession f x)
    (a b : ℕ → ℤ) (Ba Bb : ℕ)
    (haB : ∀ idx < 10 ^ (10 * f.level), (a idx).natAbs ≤ Ba)
    (hbB : ∀ idx < 10 ^ (10 * f.level), (b idx).natAbs ≤ Bb)
    (hBaW : Ba ≤ widthEnv f) (hBbW : Bb ≤ widthEnv f) (hProdW : Ba * Bb ≤ widthEnv f)
    (hMemA : ∀ idx < 10 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a idx))
    (hMemB : ∀ idx < 10 ^ (10 * f.level),
      x.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) = Signed.encode (b idx)) :
    ∃ y, ExecWithin w Internal.phase6PointwiseMulCode x y (30 * 10 ^ (10 * f.level) + 12) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) = Signed.encode (a idx * b idx) := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hfit1 : Fits w 1 := fits_const hw (by decide)
  unfold Internal.phase6PointwiseMulCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hfit0, hfit1]
  let I : ℕ → Data 48 → Prop := fun idx s =>
    idx ≤ 10 ^ L ∧ HoldsSession f s ∧ Modifies (buf0Block f).footprint x.mem s.mem ∧
    s.regs Internal.rI = idx ∧ s.regs Internal.rT3 = 1 ∧
    (∀ j < idx, s.mem (f.scratchPtr + j) = Signed.encode (a j * b j)) ∧
    (∀ j, idx ≤ j → j < 10 ^ L → s.mem (f.scratchPtr + j) = Signed.encode (a j))
  have hloop : ∀ z : Data 48, I 0 z →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rI Internal.rPow10) ram[
            Internal.rAddr ← Internal.rBuf0 + Internal.rI;
            Internal.rV0 ← *Internal.rAddr;
            Internal.rAddr2 ← Internal.rBuf2 + Internal.rI;
            Internal.rV1 ← *Internal.rAddr2;
            ⟪Internal.signedMul Internal.rAcc Internal.rV0 Internal.rV1⟫;
            *Internal.rAddr ← Internal.rAcc;
            Internal.rI ← Internal.rI + Internal.rT3 ])
          z y (10 ^ L * 25 + 2) ∧
        HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
        ∀ j < 10 ^ L, y.mem (f.scratchPtr + j) = Signed.encode (a j * b j) := by
    intro z hIz
    obtain ⟨idx', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 23) (cond := .lt Internal.rI Internal.rPow10)
        I (fun idx => 10 ^ L - idx)
        (fun idx s hI hc => by
          rcases hI with ⟨hidxle, hss, hmod, hsI, hsT3, hdone, hrem⟩
          have hidxlt : idx < 10 ^ L := by
            dsimp only [Cond.Holds] at hc; rw [hsI, hss.rPow10_eq] at hc; exact hc
          have hbuf0_mem : f.scratchPtr + idx ∈ (buf0Block f).footprint := by
            simp only [Block.mem_footprint, Block.Owns, buf0Block]; dsimp only [L] at hidxlt ⊢
            exact ⟨by omega, by omega⟩
          have hnot_buf0 : f.scratchPtr + 2 * 10 ^ L + idx ∉ (buf0Block f).footprint := by
            simp only [Block.mem_footprint, Block.Owns, buf0Block]; dsimp only [L]; omega
          have hfa : Fits w (f.scratchPtr + idx) := hfit_all _ (by omega)
          have hfb : Fits w (f.scratchPtr + 2 * 10 ^ L + idx) := hfit_all _ (by omega)
          have hfi1 : Fits w (idx + 1) := hfit_all _ (by omega)
          have hmA : s.mem (f.scratchPtr + idx) = Signed.encode (a idx) :=
            hrem idx (le_refl _) hidxlt
          have hmB : s.mem (f.scratchPtr + 2 * 10 ^ L + idx) = Signed.encode (b idx) := by
            rw [hmod _ hnot_buf0]; exact hMemB idx hidxlt
          have haW : (a idx).natAbs ≤ widthEnv f := (haB idx hidxlt).trans hBaW
          have hbW : (b idx).natAbs ≤ widthEnv f := (hbB idx hidxlt).trans hBbW
          have habW : (a idx * b idx).natAbs ≤ widthEnv f := by
            rw [Int.natAbs_mul]
            exact (Nat.mul_le_mul (haB idx hidxlt) (hbB idx hidxlt)).trans hProdW
          have hmB' : s.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) =
              Signed.encode (b idx) := hmB
          refine ⟨idx + 1, ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rAddr ← Internal.rBuf0 + Internal.rI;
              Internal.rV0 ← *Internal.rAddr;
              Internal.rAddr2 ← Internal.rBuf2 + Internal.rI;
              Internal.rV1 ← *Internal.rAddr2;
              ⟪Internal.signedMul Internal.rAcc Internal.rV0 Internal.rV1⟫;
              *Internal.rAddr ← Internal.rAcc;
              Internal.rI ← Internal.rI + Internal.rT3 ] s y' 23 ∧
              I (idx + 1) y' := by
            refine (WP.seq ?_).exists_execWithin
            wram_exec [hss.rBuf0_eq, hsI, hfa, hmA, hss.rBuf2_eq, hfb, hmB']
            wram_call (exec_signedMul hw (dst := Internal.rAcc) (by decide) haW hbW habW _
              (by wram_simp) (by wram_simp)) with z1 ⟨hz1r, hz1m, hz1k⟩
            have hz1Addr : z1.regs Internal.rAddr = f.scratchPtr + idx := by
              rw [hz1k _ (by decide) (by decide)]; wram_simp
            have hz1I : z1.regs Internal.rI = idx := by
              rw [hz1k _ (by decide) (by decide)]; wram_simp [hsI]
            have hz1T3 : z1.regs Internal.rT3 = 1 := by
              rw [hz1k _ (by decide) (by decide)]; wram_simp [hsT3]
            wram_exec [hz1Addr, hz1r, hz1I, hz1T3, hfi1]
            refine ⟨hidxlt, holdsSession_of_eq hss (fun r hr1 hr2 => by
                rw [set_regs_of_le26 (by decide) hr2, Data.write_regs,
                  hz1k r hr1 (fun h => by rw [h] at hr2; exact absurd hr2 (by decide)),
                  set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
                  set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
              ?_, by wram_simp, by wram_simp [hz1T3], ?_, ?_⟩
            · intro addr haddr
              have hne : addr ≠ f.scratchPtr + idx := fun heq => haddr (heq ▸ hbuf0_mem)
              wram_simp [hne, hz1m]
              exact hmod addr haddr
            · intro j hj
              by_cases hjeq : j = idx
              · subst hjeq; wram_simp
              · have hne : f.scratchPtr + j ≠ f.scratchPtr + idx := by omega
                wram_simp [hne, hz1m]
                exact hdone j (by omega)
            · intro j hj1 hj2
              have hne : f.scratchPtr + j ≠ f.scratchPtr + idx := by omega
              wram_simp [hne, hz1m]
              exact hrem j (by omega) hj2
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := 0) (x := z) hIz
    rcases hIy with ⟨_, hys, hmod, hyI, _, hdone, _⟩
    have hidx_eq : idx' = 10 ^ L := by
      dsimp only [Cond.Holds] at hexit; rw [hyI, hys.rPow10_eq] at hexit; dsimp only [L] at *; omega
    subst hidx_eq
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hys, hmod, hdone⟩
  wram_call (hloop _ ⟨Nat.zero_le _, holdsSession_of_eq hs (fun r _ hr2 => by
      rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
    Modifies.refl _ _, by wram_simp, by wram_simp, fun _ h0 => by omega,
    fun j _ hj => hMemA j hj⟩) with y ⟨hys, hmod, hdone⟩
  refine ⟨by omega, hys, hmod, hdone⟩

/-! ### Phase 7: In-place `10 → 10` output Kronecker butterfly -/

private theorem preserves_outSliceCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → Internal.outSliceCode.Preserves r := by
  decide

private theorem preserves_outSliceCode_consts :
    ∀ r ∈ ([Internal.rC1, Internal.rC3] : List (Fin 48)), Internal.outSliceCode.Preserves r := by
  decide

private theorem exec_outAddStep {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {base stride step : ℕ} {acc val : ℤ} (z : Data 48)
    (hbound : base + 9 * stride ≤ 16 * widthEnv f) (hstep : step < 9)
    (haccB : acc.natAbs ≤ widthEnv f) (hvalB : val.natAbs ≤ widthEnv f)
    (hzIn : z.regs Internal.rInAddr = base + step * stride)
    (hzSt : z.regs Internal.rStride = stride)
    (hzAcc : z.regs Internal.rAcc = Signed.encode acc)
    (hzMem : z.mem (base + (step + 1) * stride) = Signed.encode val) :
    ∃ z', ExecWithin w Internal.outAddStep z z' 20 ∧ z'.mem = z.mem ∧
      z'.regs Internal.rInAddr = base + (step + 1) * stride ∧
      z'.regs Internal.rStride = stride ∧
      z'.regs Internal.rAcc = Signed.encode (acc + val) := by
  have hnext : base + step * stride + stride = base + (step + 1) * stride := by ring
  have hf : Fits w (base + step * stride + stride) := fits_of_le_widthEnv hw (by
    have h1 : (step + 1) * stride ≤ 9 * stride := Nat.mul_le_mul_right stride hstep
    omega)
  unfold Internal.outAddStep
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hzIn, hzSt, hf, hnext, hzMem]
  wram_call (exec_signedAdd hw (dst := Internal.rAcc) (by decide) haccB hvalB _
    (by wram_simp [hzAcc]) (by wram_simp)) with z' ⟨hz'r, hz'm, hz'k⟩
  refine ⟨by omega, hz'm, ?_, ?_, hz'r⟩
  · rw [hz'k _ (by decide) (by decide)]; wram_simp
  · rw [hz'k _ (by decide) (by decide)]; wram_simp [hzSt]

private theorem exec_outSliceCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) {base stride B : ℕ} {v : Fin 10 → ℤ}
    (hbound : base + 9 * stride ≤ 16 * widthEnv f)
    (hB : 10 * B ≤ widthEnv f) (hvB : ∀ t : Fin 10, (v t).natAbs ≤ B)
    (hxIn : x.regs Internal.rInAddr = base) (hxSt : x.regs Internal.rStride = stride)
    (hmem : ∀ t : Fin 10, x.mem (base + t.val * stride) = Signed.encode (v t)) :
    ∃ y, ExecWithin w Internal.outSliceCode x y 186 ∧
      y.mem = Function.update x.mem (base + 9 * stride)
        (Signed.encode (∑ t : Fin 10, baseOutVal ⟨9, by decide⟩ t * v t)) := by
  have hle : ∀ (c : ℕ) (z : ℤ), c ≤ 10 → z.natAbs ≤ c * B → z.natAbs ≤ widthEnv f := by
    intro c z hc hz
    exact hz.trans ((Nat.mul_le_mul_right B hc).trans hB)
  have hstepB : ∀ (c : ℕ) (a b : ℤ), a.natAbs ≤ c * B → b.natAbs ≤ B →
      (a + b).natAbs ≤ (c + 1) * B := by
    intro c a b ha hb
    have h1 := Int.natAbs_add_le a b
    have h2 : (c + 1) * B = c * B + B := by ring
    omega
  have hb0 : (v ⟨0, by decide⟩).natAbs ≤ 1 * B := by rw [Nat.one_mul]; exact hvB _
  have hb1 := hstepB 1 _ _ hb0 (hvB ⟨1, by decide⟩)
  have hb2 := hstepB 2 _ _ hb1 (hvB ⟨2, by decide⟩)
  have hb3 := hstepB 3 _ _ hb2 (hvB ⟨3, by decide⟩)
  have hb4 := hstepB 4 _ _ hb3 (hvB ⟨4, by decide⟩)
  have hb5 := hstepB 5 _ _ hb4 (hvB ⟨5, by decide⟩)
  have hb6 := hstepB 6 _ _ hb5 (hvB ⟨6, by decide⟩)
  have hb7 := hstepB 7 _ _ hb6 (hvB ⟨7, by decide⟩)
  have hb8 := hstepB 8 _ _ hb7 (hvB ⟨8, by decide⟩)
  have hvW : ∀ t : Fin 10, (v t).natAbs ≤ widthEnv f := fun t =>
    (hvB t).trans (by omega)
  have hm0 : x.mem base = Signed.encode (v ⟨0, by decide⟩) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using hmem ⟨0, by decide⟩
  have hload0 : ∃ z0, ExecWithin w (Code.op (B := .standard) (.load Internal.rAcc Internal.rInAddr))
      x z0 1 ∧ z0.mem = x.mem ∧ z0.regs Internal.rInAddr = base + 0 * stride ∧
      z0.regs Internal.rStride = stride ∧
      z0.regs Internal.rAcc = Signed.encode (v ⟨0, by decide⟩) := by
    wram_exec [hxIn, hm0]
    exact ⟨rfl, by wram_simp [hxIn]; ring, by wram_simp [hxSt], by wram_simp⟩
  obtain ⟨z0, hz0, hz0m, hz0i, hz0s, hz0a⟩ := hload0
  obtain ⟨z1, hz1, hz1m, hz1i, hz1s, hz1a⟩ := exec_outAddStep hw z0 hbound (by decide)
    (hle 1 _ (by decide) hb0) (hvW _) hz0i hz0s hz0a (by rw [hz0m]; exact hmem ⟨1, by decide⟩)
  obtain ⟨z2, hz2, hz2m, hz2i, hz2s, hz2a⟩ := exec_outAddStep hw z1 hbound (by decide)
    (hle 2 _ (by decide) hb1) (hvW _) hz1i hz1s hz1a (by rw [hz1m, hz0m]; exact hmem ⟨2, by decide⟩)
  obtain ⟨z3, hz3, hz3m, hz3i, hz3s, hz3a⟩ := exec_outAddStep hw z2 hbound (by decide)
    (hle 3 _ (by decide) hb2) (hvW _) hz2i hz2s hz2a
    (by rw [hz2m, hz1m, hz0m]; exact hmem ⟨3, by decide⟩)
  obtain ⟨z4, hz4, hz4m, hz4i, hz4s, hz4a⟩ := exec_outAddStep hw z3 hbound (by decide)
    (hle 4 _ (by decide) hb3) (hvW _) hz3i hz3s hz3a
    (by rw [hz3m, hz2m, hz1m, hz0m]; exact hmem ⟨4, by decide⟩)
  obtain ⟨z5, hz5, hz5m, hz5i, hz5s, hz5a⟩ := exec_outAddStep hw z4 hbound (by decide)
    (hle 5 _ (by decide) hb4) (hvW _) hz4i hz4s hz4a
    (by rw [hz4m, hz3m, hz2m, hz1m, hz0m]; exact hmem ⟨5, by decide⟩)
  obtain ⟨z6, hz6, hz6m, hz6i, hz6s, hz6a⟩ := exec_outAddStep hw z5 hbound (by decide)
    (hle 6 _ (by decide) hb5) (hvW _) hz5i hz5s hz5a
    (by rw [hz5m, hz4m, hz3m, hz2m, hz1m, hz0m]; exact hmem ⟨6, by decide⟩)
  obtain ⟨z7, hz7, hz7m, hz7i, hz7s, hz7a⟩ := exec_outAddStep hw z6 hbound (by decide)
    (hle 7 _ (by decide) hb6) (hvW _) hz6i hz6s hz6a
    (by rw [hz6m, hz5m, hz4m, hz3m, hz2m, hz1m, hz0m]; exact hmem ⟨7, by decide⟩)
  obtain ⟨z8, hz8, hz8m, hz8i, hz8s, hz8a⟩ := exec_outAddStep hw z7 hbound (by decide)
    (hle 8 _ (by decide) hb7) (hvW _) hz7i hz7s hz7a
    (by rw [hz7m, hz6m, hz5m, hz4m, hz3m, hz2m, hz1m, hz0m]; exact hmem ⟨8, by decide⟩)
  have hz8_eq : z8.mem = x.mem := by
    rw [hz8m, hz7m, hz6m, hz5m, hz4m, hz3m, hz2m, hz1m, hz0m]
  have htail : ∃ y, ExecWithin w ram[
      Internal.rInAddr ← Internal.rInAddr + Internal.rStride;
      Internal.rV0 ← *Internal.rInAddr;
      ⟪Internal.signedSub Internal.rAcc Internal.rAcc Internal.rV0⟫;
      *Internal.rInAddr ← Internal.rAcc ] z8 y 23 ∧
      y.mem = Function.update x.mem (base + 9 * stride)
        (Signed.encode (∑ t : Fin 10, baseOutVal ⟨9, by decide⟩ t * v t)) := by
    have hnext9 : base + 8 * stride + stride = base + 9 * stride := by ring
    have hf9 : Fits w (base + 8 * stride + stride) := fits_of_le_widthEnv hw (by omega)
    have hm9 : z8.mem (base + 9 * stride) = Signed.encode (v ⟨9, by decide⟩) := by
      rw [hz8_eq]; exact hmem ⟨9, by decide⟩
    have hpre : ∃ z8a, ExecWithin w ram[
        Internal.rInAddr ← Internal.rInAddr + Internal.rStride;
        Internal.rV0 ← *Internal.rInAddr ] z8 z8a 2 ∧
        z8a.mem = x.mem ∧ z8a.regs Internal.rInAddr = base + 9 * stride ∧
        z8a.regs Internal.rAcc = z8.regs Internal.rAcc ∧
        z8a.regs Internal.rV0 = Signed.encode (v ⟨9, by decide⟩) := by
      wram_exec [hz8i, hz8s, hf9, hnext9, hm9]
      exact ⟨hz8_eq, by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨z8a, hz8a_e, hz8am, hz8ai, hz8a_acc, hz8a_v0⟩ := hpre
    obtain ⟨z9, hz9_e, hz9r, hz9m, hz9k⟩ :=
      exec_signedSub hw (dst := Internal.rAcc) (a := Internal.rAcc) (b := Internal.rV0)
        (by decide) (hle 9 _ (by decide) hb8) (hvW _) z8a (hz8a_acc.trans hz8a) hz8a_v0
    have hz9i : z9.regs Internal.rInAddr = base + 9 * stride := by
      rw [hz9k _ (by decide) (by decide), hz8ai]
    have hst : ∃ y, ExecWithin w (Code.op (B := .standard) (.store Internal.rInAddr Internal.rAcc))
        z9 y 1 ∧ y.mem = Function.update x.mem (base + 9 * stride)
          (Signed.encode (∑ t : Fin 10, baseOutVal ⟨9, by decide⟩ t * v t)) := by
      wram_exec [hz9i, hz9r]
      rw [Data.write_mem, hz9m, hz8am, baseOutStep_formula]
      simp only [Nat.reduceLT, ↓reduceIte]
    obtain ⟨y, hy_e, hym⟩ := hst
    have hseq : ExecWithin w ram[
        Internal.rInAddr ← Internal.rInAddr + Internal.rStride;
        Internal.rV0 ← *Internal.rInAddr;
        ⟪Internal.signedSub Internal.rAcc Internal.rAcc Internal.rV0⟫;
        *Internal.rInAddr ← Internal.rAcc ] z8 y 23 := by
      exact match hz8a_e with
      | ⟨_, hn, Cslib.Program.Exec.seq he1 he2⟩ =>
        ((Exec.within he1).seq ((Exec.within he2).seq (hz9_e.seq hy_e))).mono (by omega)
    exact ⟨y, hseq, hym⟩
  obtain ⟨y, hy, hym⟩ := htail
  refine ⟨y, ?_, hym⟩
  unfold Internal.outSliceCode
  exact (hz0.seq (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq (hz6.seq (hz7.seq
    (hz8.seq hy))))))))) |>.mono (by omega)

private theorem exec_phase7OutLoLoop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (a0 : ℕ → ℤ) (M0 t hi : ℕ) (mem0 : ℕ → ℕ)
    (htlt : t < 10 * f.level) (hhi : hi < 10 ^ (10 * f.level - (t + 1)))
    (ha0B : ∀ i < 10 ^ (10 * f.level), (a0 i).natAbs ≤ M0)
    (hB_le : 10 * (10 ^ t * M0) ≤ widthEnv f)
    (z : Data 48) (hzs : HoldsSession f z) (hzmod : Modifies (buf0Block f).footprint mem0 z.mem)
    (hzStg : z.regs Internal.rStage = t) (hzStr : z.regs Internal.rStride = 10 ^ t)
    (hzNH : z.regs Internal.rNumHi = 10 ^ (10 * f.level - (t + 1)))
    (hzHi : z.regs Internal.rHi = hi) (hzLo : z.regs Internal.rLo = 0)
    (hzC1 : z.regs Internal.rC1 = 1) (hzC3 : z.regs Internal.rC3 = 10)
    (hzPrev : ∀ hi' < hi, ∀ d' < 10, ∀ lo' < 10 ^ t,
      z.mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) =
        Signed.encode (kronStages 10 10 baseOutVal (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo')))
    (hzRem : ∀ hi', hi ≤ hi' → hi' < 10 ^ (10 * f.level - (t + 1)) → ∀ d' < 10, ∀ lo' < 10 ^ t,
      z.mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) =
        Signed.encode (kronStages 10 10 baseOutVal t a0 ((hi' * 10 + d') * 10 ^ t + lo'))) :
    ∃ y, ExecWithin w
        (.loop (.lt Internal.rLo Internal.rStride) ram[
          Internal.rInAddr ← Internal.rHi * Internal.rC3;
          Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
          Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
          Internal.rInAddr ← Internal.rBuf0 + Internal.rInAddr;
          ⟪Internal.outSliceCode⟫;
          Internal.rLo ← Internal.rLo + Internal.rC1 ])
        z y (10 ^ t * 194 + 2) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint mem0 y.mem ∧
      y.regs Internal.rStage = t ∧ y.regs Internal.rStride = 10 ^ t ∧
      y.regs Internal.rNumHi = 10 ^ (10 * f.level - (t + 1)) ∧ y.regs Internal.rHi = hi ∧
      y.regs Internal.rC1 = 1 ∧ y.regs Internal.rC3 = 10 ∧
      (∀ hi' < hi + 1, ∀ d' < 10, ∀ lo' < 10 ^ t,
        y.mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) =
          Signed.encode (kronStages 10 10 baseOutVal (t + 1) a0 ((hi' * 10 + d') * 10 ^ t + lo'))) ∧
      (∀ hi', hi + 1 ≤ hi' → hi' < 10 ^ (10 * f.level - (t + 1)) → ∀ d' < 10, ∀ lo' < 10 ^ t,
        y.mem (f.scratchPtr + ((hi' * 10 + d') * 10 ^ t + lo')) =
          Signed.encode (kronStages 10 10 baseOutVal t a0 ((hi' * 10 + d') * 10 ^ t + lo'))) := by
  set L := 10 * f.level
  set stride := 10 ^ t
  set numHi := 10 ^ (L - (t + 1))
  have htle : t ≤ L := htlt.le
  have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfit_all : ∀ u, u ≤ 16 * widthEnv f → Fits w u := fun u hu => fits_of_le_widthEnv hw hu
  have htot : numHi * 10 * stride = 10 ^ L := by
    dsimp only [numHi, stride]
    calc 10 ^ (L - (t + 1)) * 10 * 10 ^ t = 10 ^ (L - (t + 1)) * 10 ^ (t + 1) := by
          rw [Nat.pow_succ]; ring
      _ = 10 ^ L := by rw [← Nat.pow_add, Nat.sub_add_cancel htlt]
  have hhi10_stride : (hi * 10 + 10) * stride ≤ 10 ^ L := by
    have h1 : (hi + 1) * 10 ≤ numHi * 10 := Nat.mul_le_mul_right 10 hhi
    rw [← htot]; exact Nat.mul_le_mul_right stride (by omega)
  have hkron_lt9 : ∀ (hi' d' lo' : ℕ), d' < 9 → lo' < stride →
      kronStages 10 10 baseOutVal (t + 1) a0 ((hi' * 10 + d') * stride + lo') =
        kronStages 10 10 baseOutVal t a0 ((hi' * 10 + d') * stride + lo') := by
    intro hi' d' lo' hd' hlo'
    simp only [kronStages, kronStage]
    have hmod_s : ((hi' * 10 + d') * stride + lo') % stride = lo' := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo']
    have hdiv_s : ((hi' * 10 + d') * stride + lo') / stride = hi' * 10 + d' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hstride_pos, Nat.div_eq_of_lt hlo', Nat.zero_add]
    have hmod10 : (hi' * 10 + d') % 10 = d' := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv10 : (hi' * 10 + d') / 10 = hi' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 10),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hd10 : d' < 10 := by omega
    simp only [stride, hmod_s, hdiv_s, hmod10, hdiv10, hd10, ↓reduceDIte]
    rw [baseOutStep_formula]
    simp only [hd', ↓reduceIte]
  let I : ℕ → Data 48 → Prop := fun lo st =>
    lo ≤ stride ∧ HoldsSession f st ∧ Modifies (buf0Block f).footprint mem0 st.mem ∧
    st.regs Internal.rStage = t ∧ st.regs Internal.rStride = stride ∧
    st.regs Internal.rNumHi = numHi ∧ st.regs Internal.rHi = hi ∧ st.regs Internal.rLo = lo ∧
    st.regs Internal.rC1 = 1 ∧ st.regs Internal.rC3 = 10 ∧
    (∀ hi' < hi, ∀ d' < 10, ∀ lo' < stride,
      st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) =
        Signed.encode (kronStages 10 10 baseOutVal (t + 1) a0 ((hi' * 10 + d') * stride + lo'))) ∧
    (∀ d' < 10, ∀ lo' < lo,
      st.mem (f.scratchPtr + ((hi * 10 + d') * stride + lo')) =
        Signed.encode (kronStages 10 10 baseOutVal (t + 1) a0 ((hi * 10 + d') * stride + lo'))) ∧
    (∀ d' < 10, ∀ lo', lo ≤ lo' → lo' < stride →
      st.mem (f.scratchPtr + ((hi * 10 + d') * stride + lo')) =
        Signed.encode (kronStages 10 10 baseOutVal t a0 ((hi * 10 + d') * stride + lo'))) ∧
    (∀ hi', hi + 1 ≤ hi' → hi' < numHi → ∀ d' < 10, ∀ lo' < stride,
      st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) =
        Signed.encode (kronStages 10 10 baseOutVal t a0 ((hi' * 10 + d') * stride + lo')))
  obtain ⟨lo', y, he, hIy, hexit⟩ :=
    ExecWithin.loop_invariant_state (T := 192) (cond := .lt Internal.rLo Internal.rStride)
      I (fun lo => stride - lo)
      (fun lo st hIlo hc => by
        rcases hIlo with ⟨hlole, hss1, hmod1, hStg1, hStr1, hNH1, hHi1, hLo1, hC11, hC31,
          hPrev, hDone, hCurRem, hNextRem⟩
        have hlol : lo < stride := by
          dsimp only [Cond.Holds] at hc; rw [hLo1, hStr1] at hc; exact hc
        have hhi10_le : hi * 10 * stride + 9 * stride + lo < 10 ^ L := by
          have : (hi * 10 + 10) * stride = hi * 10 * stride + 9 * stride + stride := by ring
          omega
        have hf1 : Fits w (hi * 10) := hfit_all _ (by
          have : hi * 10 ≤ hi * 10 * stride := Nat.le_mul_of_pos_right _ hstride_pos; omega)
        have hf2 : Fits w (hi * 10 * stride) := hfit_all _ (by omega)
        have hf3 : Fits w (hi * 10 * stride + lo) := hfit_all _ (by omega)
        have hf4 : Fits w (f.scratchPtr + (hi * 10 * stride + lo)) := hfit_all _ (by omega)
        have hflo1 : Fits w (lo + 1) := hfit_all _ (by
          have hst : stride ≤ 10 ^ L := by
            dsimp only [stride]; exact Nat.pow_le_pow_right (by decide) htle
          have : lo + 1 ≤ widthEnv f := by omega
          omega)
        let v : Fin 10 → ℤ := fun d =>
          kronStages 10 10 baseOutVal t a0 ((hi * 10 + d.val) * stride + lo)
        have hvB : ∀ d : Fin 10, (v d).natAbs ≤ 10 ^ t * M0 := by
          intro d
          refine kronStages_natAbs_le 10 10 baseOutVal 10 baseOutVal_rowL1 L t a0 M0 ha0B htle _ ?_
          rw [← Nat.pow_add, Nat.sub_add_cancel htle]
          have h1 : d.val * stride ≤ 9 * stride := Nat.mul_le_mul_right stride (by omega)
          have h2 : (hi * 10 + d.val) * stride + lo = hi * 10 * stride + d.val * stride + lo := by
            ring
          omega
        refine ⟨lo + 1, ?_⟩
        have hstep : ∃ y', ExecWithin w ram[
            Internal.rInAddr ← Internal.rHi * Internal.rC3;
            Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
            Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
            Internal.rInAddr ← Internal.rBuf0 + Internal.rInAddr;
            ⟪Internal.outSliceCode⟫;
            Internal.rLo ← Internal.rLo + Internal.rC1 ] st y' 192 ∧ I (lo + 1) y' := by
          refine (WP.seq ?_).exists_execWithin
          wram_exec [hHi1, hC31, hStr1, hLo1, hss1.rBuf0_eq, hf1, hf2, hf3, hf4]
          wram_call (exec_outSliceCode hw _ (base := f.scratchPtr + (hi * 10 * stride + lo))
            (stride := stride) (B := 10 ^ t * M0) (v := v)
            (by omega) hB_le hvB (by wram_simp) (by wram_simp [hStr1])
            (fun d => by
              wram_simp
              have haddr : f.scratchPtr + (hi * 10 * stride + lo) + d.val * stride =
                  f.scratchPtr + ((hi * 10 + d.val) * stride + lo) := by ring
              rw [haddr]
              exact hCurRem d.val d.isLt lo (le_refl _) hlol))
            with z1 hz1m
          have hreg33 : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 33 → z1.regs r = st.regs r := by
            intro r hr1 hr2
            rw [ExecWithin.regs_eq ‹ExecWithin w Internal.outSliceCode _ z1 186›
              (preserves_outSliceCode r hr1 hr2)]
            have hneIn : r ≠ Internal.rInAddr := fun h => by
              rw [h] at hr2; exact absurd hr2 (by decide)
            simp only [Data.set_regs_of_ne hneIn]
          have hregC : ∀ r ∈ ([Internal.rC1, Internal.rC3] : List (Fin 48)),
              z1.regs r = st.regs r := by
            intro r hr
            rw [ExecWithin.regs_eq ‹ExecWithin w Internal.outSliceCode _ z1 186›
              (preserves_outSliceCode_consts r hr)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> wram_simp
          have hz1Lo : z1.regs Internal.rLo = lo := by
            rw [hreg33 Internal.rLo (by decide) (by decide), hLo1]
          have hz1C1 : z1.regs Internal.rC1 = 1 := by
            rw [hregC Internal.rC1 (by decide), hC11]
          wram_exec [hz1Lo, hz1C1, hflo1]
          have haddr9 : f.scratchPtr + (hi * 10 * stride + lo) + 9 * stride =
              f.scratchPtr + ((hi * 10 + 9) * stride + lo) := by ring
          have hmem9_in : f.scratchPtr + ((hi * 10 + 9) * stride + lo) ∈
              (buf0Block f).footprint := by
            simp only [Block.mem_footprint, Block.Owns, buf0Block]
            have : (hi * 10 + 9) * stride + lo = hi * 10 * stride + 9 * stride + lo := by ring
            dsimp only [L] at hhi10_le ⊢; omega
          refine ⟨hlol, holdsSession_of_eq hss1 (fun r hr1 hr2 => by
              rw [set_regs_of_le26 (by decide) hr2]; exact hreg33 r hr1 (by omega)), ?_,
            by wram_simp [hreg33 Internal.rStage (by decide) (by decide), hStg1],
            by wram_simp [hreg33 Internal.rStride (by decide) (by decide), hStr1],
            by wram_simp [hreg33 Internal.rNumHi (by decide) (by decide), hNH1],
            by wram_simp [hreg33 Internal.rHi (by decide) (by decide), hHi1],
            by wram_simp, by wram_simp [hz1C1],
            by wram_simp [hregC Internal.rC3 (by decide), hC31], ?_, ?_, ?_, ?_⟩
          · intro a ha
            rw [Data.set_mem, hz1m, haddr9,
              Function.update_of_ne (fun heq => ha (by rw [heq]; exact hmem9_in))]
            wram_simp; exact hmod1 a ha
          · intro hi' hhi' d' hd' lo' hlo'
            have hne : f.scratchPtr + ((hi' * 10 + d') * stride + lo') ≠
                f.scratchPtr + ((hi * 10 + 9) * stride + lo) := by
              intro heq
              have h1 : (hi' * 10 + d') * stride + lo' = (hi * 10 + 9) * stride + lo := by omega
              have hdiv := congrArg (· / stride) h1
              rw [Nat.add_comm ((hi' * 10 + d') * _), Nat.add_mul_div_right _ _ hstride_pos,
                Nat.div_eq_of_lt hlo', Nat.zero_add,
                Nat.add_comm ((hi * 10 + 9) * _), Nat.add_mul_div_right _ _ hstride_pos,
                Nat.div_eq_of_lt hlol, Nat.zero_add] at hdiv
              omega
            rw [Data.set_mem, hz1m, haddr9, Function.update_of_ne hne]
            wram_simp; exact hPrev hi' hhi' d' hd' lo' hlo'
          · intro d' hd' lo' hlo'
            by_cases hlo_eq : lo' = lo
            · rcases hlo_eq with rfl
              by_cases hd9 : d' = 9
              · rcases hd9 with rfl
                rw [Data.set_mem, hz1m, haddr9, Function.update_self]
                congr 1
                simp only [kronStages, kronStage]
                have hmod_s : ((hi * 10 + 9) * stride + lo') % stride = lo' := by
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlol]
                have hdiv_s : ((hi * 10 + 9) * stride + lo') / stride = hi * 10 + 9 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hstride_pos,
                    Nat.div_eq_of_lt hlol, Nat.zero_add]
                have hmod10 : (hi * 10 + 9) % 10 = 9 := by
                  rw [Nat.mul_add_mod_self_right]
                have hdiv10 : (hi * 10 + 9) / 10 = hi := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 10)]
                  simp only [Nat.reduceDiv, Nat.zero_add]
                simp only [stride, hmod_s, hdiv_s, hmod10, hdiv10, Nat.reduceLT, ↓reduceDIte]
                rfl
              · have hne : f.scratchPtr + ((hi * 10 + d') * stride + lo') ≠
                    f.scratchPtr + ((hi * 10 + 9) * stride + lo') := by
                  intro heq
                  have h1 : (hi * 10 + d') * stride = (hi * 10 + 9) * stride := by omega
                  have h2 := Nat.eq_of_mul_eq_mul_right hstride_pos h1
                  omega
                rw [Data.set_mem, hz1m, haddr9, Function.update_of_ne hne]
                wram_simp
                rw [hkron_lt9 hi d' lo' (by omega) hlol]
                exact hCurRem d' hd' lo' (le_refl _) hlol
            · have hne : f.scratchPtr + ((hi * 10 + d') * stride + lo') ≠
                  f.scratchPtr + ((hi * 10 + 9) * stride + lo) := by
                intro heq
                have h1 : (hi * 10 + d') * stride + lo' = (hi * 10 + 9) * stride + lo := by omega
                have hmod := congrArg (· % stride) h1
                simp only [Nat.mul_add_mod_self_right,
                  Nat.mod_eq_of_lt (show lo' < stride by omega),
                  Nat.mod_eq_of_lt hlol] at hmod
                exact hlo_eq hmod
              rw [Data.set_mem, hz1m, haddr9, Function.update_of_ne hne]
              wram_simp; exact hDone d' hd' lo' (by omega)
          · intro d' hd' lo' hlo1 hlo2
            have hne : f.scratchPtr + ((hi * 10 + d') * stride + lo') ≠
                f.scratchPtr + ((hi * 10 + 9) * stride + lo) := by
              intro heq
              have h1 : (hi * 10 + d') * stride + lo' = (hi * 10 + 9) * stride + lo := by omega
              have hmod := congrArg (· % stride) h1
              simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo2,
                Nat.mod_eq_of_lt hlol] at hmod
              omega
            rw [Data.set_mem, hz1m, haddr9, Function.update_of_ne hne]
            wram_simp; exact hCurRem d' hd' lo' (by omega) hlo2
          · intro hi' hhi1 hhi2 d' hd' lo' hlo'
            have hne : f.scratchPtr + ((hi' * 10 + d') * stride + lo') ≠
                f.scratchPtr + ((hi * 10 + 9) * stride + lo) := by
              intro heq
              have h1 : (hi' * 10 + d') * stride + lo' = (hi * 10 + 9) * stride + lo := by omega
              have hdiv := congrArg (· / stride) h1
              rw [Nat.add_comm ((hi' * 10 + d') * _), Nat.add_mul_div_right _ _ hstride_pos,
                Nat.div_eq_of_lt hlo', Nat.zero_add,
                Nat.add_comm ((hi * 10 + 9) * _), Nat.add_mul_div_right _ _ hstride_pos,
                Nat.div_eq_of_lt hlol, Nat.zero_add] at hdiv
              omega
            rw [Data.set_mem, hz1m, haddr9, Function.update_of_ne hne]
            wram_simp; exact hNextRem hi' hhi1 hhi2 d' hd' lo' hlo'
        obtain ⟨y', hy', hIy'⟩ := hstep
        exact ⟨y', hy', hIy', by omega⟩)
      (s := 0) (x := z)
      ⟨Nat.zero_le _, hzs, hzmod, hzStg, hzStr, hzNH, hzHi, hzLo, hzC1, hzC3, hzPrev,
        fun _ _ _ h0 => by omega,
        fun d' hd' lo' _ hlo' => hzRem hi (le_refl _) hhi d' hd' lo' hlo',
        fun hi' h1 h2 d' hd' lo' hlo' => hzRem hi' (by omega) h2 d' hd' lo' hlo'⟩
  have hlo_eq : lo' = stride := by
    dsimp only [Cond.Holds] at hexit
    rw [hIy.2.2.2.2.2.2.2.1, hIy.2.2.2.2.1] at hexit
    omega
  subst hlo_eq
  rcases hIy with
    ⟨_, hys, hymod, hyStg, hyStr, hyNH, hyHi, _, hyC1, hyC3, hyPrev, hyDone, _, hyNext⟩
  refine ⟨y, by simpa only [Nat.sub_zero] using he, hys, hymod, hyStg, hyStr, hyNH, hyHi, hyC1,
    hyC3, ?_, hyNext⟩
  intro hi' hhi' d' hd' lo' hlo'
  by_cases heq : hi' = hi
  · rcases heq with rfl; exact hyDone d' hd' lo' hlo'
  · exact hyPrev hi' (by omega) d' hd' lo' hlo'

private theorem exec_phase7OutButterflyCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (x : Data 48) (hs : HoldsSession f x)
    (a0 : ℕ → ℤ) (M0 : ℕ)
    (ha0B : ∀ idx < 10 ^ (10 * f.level), (a0 idx).natAbs ≤ M0)
    (hM0B : 10 ^ (10 * f.level) * M0 ≤ widthEnv f)
    (hxMem : ∀ idx < 10 ^ (10 * f.level), x.mem (f.scratchPtr + idx) = Signed.encode (a0 idx)) :
    ∃ y, ExecWithin w Internal.phase7OutButterflyCode x y
        (26 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 10 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) =
          Signed.encode (kronStages 10 10 baseOutVal (10 * f.level) a0 idx) := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  let stageInv : ℕ → Data 48 → Prop := fun t s =>
    t ≤ L ∧ HoldsSession f s ∧ Modifies (buf0Block f).footprint x.mem s.mem ∧
    s.regs Internal.rStage = t ∧ s.regs Internal.rStride = 10 ^ t ∧
    s.regs Internal.rNumHi = 10 ^ (L - t) ∧
    s.regs Internal.rC1 = 1 ∧ s.regs Internal.rC3 = 10 ∧
    ∀ idx < 10 ^ L,
      s.mem (f.scratchPtr + idx) = Signed.encode (kronStages 10 10 baseOutVal t a0 idx)
  have hstageBody : ∀ (t : ℕ) (s : Data 48), stageInv t s → t < L →
      ∃ y, ExecWithin w ram[
        Internal.rNumHi ← Internal.rNumHi / Internal.rC3;
        Internal.rHi ← #0;
        while Internal.rHi < Internal.rNumHi do [
          Internal.rLo ← #0;
          while Internal.rLo < Internal.rStride do [
            Internal.rInAddr ← Internal.rHi * Internal.rC3;
            Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
            Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
            Internal.rInAddr ← Internal.rBuf0 + Internal.rInAddr;
            ⟪Internal.outSliceCode⟫;
            Internal.rLo ← Internal.rLo + Internal.rC1 ];
          Internal.rHi ← Internal.rHi + Internal.rC1 ];
        Internal.rStride ← Internal.rStride * Internal.rC3;
        Internal.rStage ← Internal.rStage + Internal.rC1 ] s y (22 * 10 ^ L) ∧
        stageInv (t + 1) y := by
    intro t s hI htlt
    rcases hI with ⟨htle, hss, hmod, hsStg, hsStr, hsNH, hsC1, hsC3, hsMem⟩
    set stride := 10 ^ t
    set numHi := 10 ^ (L - (t + 1))
    have hstride_pos : 0 < stride := Nat.pow_pos (by decide)
    obtain ⟨_, _, hB_le, hnh_div⟩ :=
      kron_stage_bounds (b := 10) (c := 10) (by decide) (by decide) (by decide) htlt hM0B
    change 10 ^ (L - t) / 10 = numHi at hnh_div
    have h10_sub : 10 * 10 ^ (L - 1) = 10 ^ L := ten_pow_pred_mul_ten (by omega)
    have hnh_stride : numHi * stride = 10 ^ (L - 1) := by
      dsimp only [numHi, stride]; rw [← Nat.pow_add, show L - (t + 1) + t = L - 1 by omega]
    have htot : numHi * 10 * stride = 10 ^ L := by
      rw [show numHi * 10 * stride = 10 * (numHi * stride) by ring, hnh_stride, h10_sub]
    let hiInv : ℕ → Data 48 → Prop := fun hi st =>
      hi ≤ numHi ∧ HoldsSession f st ∧ Modifies (buf0Block f).footprint x.mem st.mem ∧
      st.regs Internal.rStage = t ∧ st.regs Internal.rStride = stride ∧
      st.regs Internal.rNumHi = numHi ∧ st.regs Internal.rHi = hi ∧
      st.regs Internal.rC1 = 1 ∧ st.regs Internal.rC3 = 10 ∧
      (∀ hi' < hi, ∀ d' < 10, ∀ lo' < stride,
        st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) =
          Signed.encode (kronStages 10 10 baseOutVal (t + 1) a0 ((hi' * 10 + d') * stride + lo'))) ∧
      (∀ hi', hi ≤ hi' → hi' < numHi → ∀ d' < 10, ∀ lo' < stride,
        st.mem (f.scratchPtr + ((hi' * 10 + d') * stride + lo')) =
          Signed.encode (kronStages 10 10 baseOutVal t a0 ((hi' * 10 + d') * stride + lo')))
    have hhiLoop : ∀ z : Data 48, hiInv 0 z →
        ∃ y, ExecWithin w
            (.loop (.lt Internal.rHi Internal.rNumHi) ram[
              Internal.rLo ← #0;
              while Internal.rLo < Internal.rStride do [
                Internal.rInAddr ← Internal.rHi * Internal.rC3;
                Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
                Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
                Internal.rInAddr ← Internal.rBuf0 + Internal.rInAddr;
                ⟪Internal.outSliceCode⟫;
                Internal.rLo ← Internal.rLo + Internal.rC1 ];
              Internal.rHi ← Internal.rHi + Internal.rC1 ])
            z y (numHi * (stride * 194 + 6) + 2) ∧
          hiInv numHi y := by
      intro z hIz
      obtain ⟨hi', y, he, hIy, hexit⟩ :=
        ExecWithin.loop_invariant_state (T := stride * 194 + 4)
          (cond := .lt Internal.rHi Internal.rNumHi) hiInv (fun hi => numHi - hi)
          (fun hi st hIhi hc => by
            rcases hIhi with ⟨hhile, hss1, hmod1, hStg1, hStr1, hNH1, hHi1, hC11, hC31,
              hPrev, hRem⟩
            have hhilt : hi < numHi := by
              dsimp only [Cond.Holds] at hc; rw [hHi1, hNH1] at hc; exact hc
            have hfhi1 : Fits w (hi + 1) := hfit_all _ (by
              have : numHi ≤ 10 ^ L := by
                dsimp only [numHi]; exact Nat.pow_le_pow_right (by decide) (by omega)
              omega)
            refine ⟨hi + 1, ?_⟩
            have hstep : ∃ y', ExecWithin w ram[
                Internal.rLo ← #0;
                while Internal.rLo < Internal.rStride do [
                  Internal.rInAddr ← Internal.rHi * Internal.rC3;
                  Internal.rInAddr ← Internal.rInAddr * Internal.rStride;
                  Internal.rInAddr ← Internal.rInAddr + Internal.rLo;
                  Internal.rInAddr ← Internal.rBuf0 + Internal.rInAddr;
                  ⟪Internal.outSliceCode⟫;
                  Internal.rLo ← Internal.rLo + Internal.rC1 ];
                Internal.rHi ← Internal.rHi + Internal.rC1 ] st y' (stride * 194 + 4) ∧
                hiInv (hi + 1) y' := by
              refine (WP.seq ?_).exists_execWithin
              wram_exec [hfit0]
              wram_call (exec_phase7OutLoLoop hw a0 M0 t hi x.mem htlt hhilt ha0B hB_le _
                (holdsSession_of_eq hss1 (fun r _ hr2 => by rw [set_regs_of_le26 (by decide) hr2]))
                hmod1 (by wram_simp [hStg1]) (by wram_simp [hStr1]; rfl)
                (by wram_simp [hNH1]; rfl) (by wram_simp [hHi1]) (by wram_simp)
                (by wram_simp [hC11]) (by wram_simp [hC31]) hPrev hRem)
                with z1 ⟨hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, hz1Hi, hz1C1, hz1C3, hz1Prev, hz1Rem⟩
              wram_exec [hz1Hi, hz1C1, hfhi1]
              exact ⟨hhilt, holdsSession_of_eq hz1s (fun r _ hr2 => by
                  rw [set_regs_of_le26 (by decide) hr2]),
                hz1mod, by wram_simp [hz1Stg], by wram_simp [hz1Str]; rfl,
                by wram_simp [hz1NH]; rfl, by wram_simp, by wram_simp [hz1C1],
                by wram_simp [hz1C3], hz1Prev, hz1Rem⟩
            obtain ⟨y', hy', hIy'⟩ := hstep
            exact ⟨y', hy', hIy', by omega⟩)
          (s := 0) (x := z) hIz
      have hhi_eq : hi' = numHi := by
        dsimp only [Cond.Holds] at hexit
        rw [hIy.2.2.2.2.2.2.1, hIy.2.2.2.2.2.1] at hexit; omega
      subst hhi_eq
      exact ⟨y, by simpa only [Nat.sub_zero] using he, hIy⟩
    have hfnh : Fits w numHi := hfit_all _ (by
      have : numHi ≤ 10 ^ L := by
        dsimp only [numHi]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega)
    have hfstr10 : Fits w (stride * 10) := hfit_all _ (by
      have : stride * 10 = 10 ^ (t + 1) := by dsimp only [stride]; rw [Nat.pow_succ]
      have : 10 ^ (t + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) htlt
      omega)
    have hft1 : Fits w (t + 1) := hfit_all _ (by omega)
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hsNH, hsC3, hnh_div, hfnh, hfit0]
    wram_call (hhiLoop _ ⟨Nat.zero_le _,
      holdsSession_of_eq hss (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
      hmod, by wram_simp [hsStg], by wram_simp [hsStr], by wram_simp, by wram_simp,
      by wram_simp [hsC1], by wram_simp [hsC3], fun _ h0 => by omega,
      fun hi' _ hhi' d' hd' lo' hlo' => hsMem _ (by
        have h1 : hi' * 10 + d' + 1 ≤ numHi * 10 := by omega
        have h2 : (hi' * 10 + d' + 1) * stride ≤ numHi * 10 * stride :=
          Nat.mul_le_mul_right stride h1
        rw [htot] at h2; nlinarith)⟩)
      with z1 ⟨_, hz1s, hz1mod, hz1Stg, hz1Str, hz1NH, _, hz1C1, hz1C3, hz1Done, _⟩
    wram_exec [hz1Str, hz1C3, hfstr10, hz1Stg, hz1C1, hft1]
    have htime : numHi * (stride * 194 + 6) + 2 + 1 + 1 + 1 + 1 ≤ 22 * 10 ^ L := by
      have h1 : numHi * (stride * 194 + 6) = numHi * stride * 194 + numHi * 6 := by ring
      have h2 : numHi ≤ numHi * stride := Nat.le_mul_of_pos_right _ hstride_pos
      have h3 : 1 ≤ 10 ^ (L - 1) := Nat.pow_pos (by decide)
      omega
    refine ⟨by omega, ⟨htlt,
      holdsSession_of_eq hz1s (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
      hz1mod, by wram_simp, by wram_simp; dsimp only [stride]; rw [Nat.pow_succ],
      by wram_simp [hz1NH]; rfl, by wram_simp [hz1C1], by wram_simp [hz1C3], ?_⟩⟩
    intro idx hidx
    set lo' := idx % stride
    set q' := idx / stride
    set d' := q' % 10
    set hi' := q' / 10
    have hlo'_lt : lo' < stride := Nat.mod_lt _ hstride_pos
    have hd'_lt : d' < 10 := Nat.mod_lt _ (by decide)
    have hq'_lt : q' < numHi * 10 := by
      have hidx' : idx < numHi * 10 * stride := by rw [htot]; exact hidx
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hhi'_lt : hi' < numHi := Nat.div_lt_of_lt_mul (by linarith)
    have hidx_eq : idx = (hi' * 10 + d') * stride + lo' := by
      calc idx = stride * q' + lo' := (Nat.div_add_mod idx stride).symm
        _ = stride * (10 * hi' + d') + lo' := by rw [Nat.div_add_mod q' 10]
        _ = (hi' * 10 + d') * stride + lo' := by ring
    rw [hidx_eq]
    exact hz1Done hi' hhi'_lt d' hd'_lt lo' hlo'_lt
  unfold Internal.phase7OutButterflyCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hfit0, fits_const hw (c := 1) (by decide), hs.rPow10_eq,
    fits_const hw (c := 10) (by decide)]
  have hstageLoop := exec_stageLoop (f := f) (w := w) (T := 22 * 10 ^ L) _ stageInv
    (fun _ _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) hstageBody
  have hI0 : stageInv 0
      (((((x.set Internal.rStage 0).set Internal.rStride 1).set Internal.rNumHi
        (10 ^ (10 * f.level))).set Internal.rC1 1).set Internal.rC3 10) := by
    refine ⟨Nat.zero_le _,
      holdsSession_of_eq hs (fun r _ hr2 => by
        rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2,
          set_regs_of_le26 (by decide) hr2]),
      Modifies.refl _ _, by wram_simp, by wram_simp; rfl, by wram_simp; rfl,
      by wram_simp, by wram_simp, fun idx hidx => by
        dsimp only [L] at hidx
        wram_simp [kronStages]
        exact hxMem idx hidx⟩
  wram_call (hstageLoop _ hI0) with y ⟨_, hys, hymod, _, _, _, _, _, hyMem⟩
  refine ⟨?_, hys, hymod, hyMem⟩
  have : 10 * f.level * (22 * 10 ^ (10 * f.level) + 2) ≤
      26 * (10 * f.level + 1) * 10 ^ (10 * f.level) := stage_time_le (10 * f.level) 22
  dsimp only [L] at *; omega

/-! ### Phase 8: Base-10 Hamming-shell unpack and main `exec_rectSignedButterfly` theorem -/

private theorem preserves_decode10Code :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → Internal.decode10Code.Preserves r := by
  decide

private theorem preserves_unpackWriteCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 → Internal.unpackWriteCode.Preserves r := by
  decide

private theorem preserves_phase8UnpackCode :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 → Internal.phase8UnpackCode.Preserves r := by
  decide

private theorem preserves_setupCode_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → Internal.setupCode.Preserves r := by decide
private theorem preserves_phase1_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → Internal.phase1MaskCode.Preserves r := by decide
private theorem preserves_phase4_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → Internal.phase4LeftButterflyCode.Preserves r := by decide
private theorem preserves_phase5_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → Internal.phase5RightButterflyCode.Preserves r := by
  decide
private theorem preserves_phase6_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → Internal.phase6PointwiseMulCode.Preserves r := by decide
private theorem preserves_phase7_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → Internal.phase7OutButterflyCode.Preserves r := by decide

private theorem preserves_code_args :
    ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 15 → code.Preserves r := by
  intro r hr1 hr2
  exact ⟨preserves_setupCode_args r hr1 hr2, preserves_phase1_args r hr1 hr2,
    preserves_phase2PackLeftCode r hr1 (by omega),
    preserves_phase3PackRightCode r hr1 (by omega),
    preserves_phase4_args r hr1 hr2, preserves_phase5_args r hr1 hr2,
    preserves_phase6_args r hr1 hr2, preserves_phase7_args r hr1 hr2,
    preserves_phase8UnpackCode r hr1 (by omega)⟩

private theorem exec_decode10BranchCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    {j dig : ℕ} {d : Dec10} (x : Data 48)
    (hjlt : j < 10 * f.level) (hdig : dig < 10)
    (hwtLe : d.wt ≤ j) (hmaskLt : d.mask < 2 ^ j) (hbpEq : d.bitPow = 2 ^ j)
    (hp3Eq : d.pow3 = 3 ^ (j - d.wt)) (hi0Lt : d.i0 < d.pow3) (hj0Lt : d.j0 < d.pow3)
    (hxDig : x.regs Internal.rDig = dig) (hxWt : x.regs Internal.rWt = d.wt)
    (hxMask : x.regs Internal.rMask = d.mask) (hxBP : x.regs Internal.rBitPow = d.bitPow)
    (hxI0 : x.regs Internal.rI0 = d.i0) (hxJ0 : x.regs Internal.rQ = d.j0)
    (hxP3 : x.regs Internal.rPow3Acc = d.pow3)
    (hxT1 : x.regs Internal.rT1 = 9) (hxT2 : x.regs Internal.rT2 = 3)
    (hxT3 : x.regs Internal.rT3 = 1) :
    ∃ y, ExecWithin w Internal.decode10BranchCode x y 9 ∧
      y.mem = x.mem ∧
      y.regs Internal.rL = x.regs Internal.rL ∧
      y.regs Internal.rJ = x.regs Internal.rJ ∧
      y.regs Internal.rTmp = x.regs Internal.rTmp ∧
      y.regs Internal.rT0 = x.regs Internal.rT0 ∧
      y.regs Internal.rT1 = 9 ∧ y.regs Internal.rT2 = 3 ∧ y.regs Internal.rT3 = 1 ∧
      y.regs Internal.rBitPow = d.bitPow ∧
      y.regs Internal.rWt = (dec10Step d dig).wt ∧
      y.regs Internal.rMask = (dec10Step d dig).mask ∧
      y.regs Internal.rI0 = (dec10Step d dig).i0 ∧
      y.regs Internal.rQ = (dec10Step d dig).j0 ∧
      y.regs Internal.rPow3Acc = (dec10Step d dig).pow3 := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have h2j : 2 ^ j ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have h3j : 3 ^ (j - d.wt) ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  by_cases hlt : dig < 9
  · have hd3 : dig / 3 ≤ 2 := by omega
    have hm3 : dig % 3 ≤ 2 := by omega
    have hdiv_p3 : dig / 3 * d.pow3 ≤ 2 * 10 ^ L := Nat.mul_le_mul hd3 (hp3Eq ▸ h3j)
    have hmod_p3 : dig % 3 * d.pow3 ≤ 2 * 10 ^ L := Nat.mul_le_mul hm3 (hp3Eq ▸ h3j)
    have hfdiv : Fits w (dig / 3) := hfit_all _ (by omega)
    have hfmod : Fits w (dig % 3) := hfit_all _ (by omega)
    have hfp3m1 : Fits w (dig / 3 * d.pow3) := hfit_all _ (by omega)
    have hfp3m2 : Fits w (dig % 3 * d.pow3) := hfit_all _ (by omega)
    have hfi0n : Fits w (d.i0 + dig / 3 * d.pow3) := hfit_all _ (by
      have : d.i0 < 10 ^ L := lt_of_lt_of_le hi0Lt (hp3Eq ▸ h3j); omega)
    have hfj0n : Fits w (d.j0 + dig % 3 * d.pow3) := hfit_all _ (by
      have : d.j0 < 10 ^ L := lt_of_lt_of_le hj0Lt (hp3Eq ▸ h3j); omega)
    have hfp3n : Fits w (d.pow3 * 3) := hfit_all _ (by
      have : d.pow3 ≤ 10 ^ L := hp3Eq ▸ h3j; omega)
    unfold dec10Step; simp only [hlt, ↓reduceIte]
    wram_exec [Internal.decode10BranchCode, hxDig, hxT1, hlt, hxT2, hxP3, hxI0, hxJ0,
      hfdiv, hfmod, hfp3m1, hfp3m2, hfi0n, hfj0n, hfp3n]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hxT1], by wram_simp [hxT2], by wram_simp [hxT3], by wram_simp [hxBP],
      by wram_simp [hxWt], by wram_simp [hxMask], by wram_simp, by wram_simp, by wram_simp⟩
  · have hfwt1 : Fits w (d.wt + 1) := hfit_all _ (by omega)
    have hfm1 : Fits w (d.mask + d.bitPow) := hfit_all _ (by omega)
    unfold dec10Step; simp only [hlt, ↓reduceIte]
    wram_exec [Internal.decode10BranchCode, hxDig, hxT1, hlt, hxWt, hxT3, hxMask, hxBP,
      hfwt1, hfm1]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [hxT1], by wram_simp [hxT2], by wram_simp [hxT3], by wram_simp [hxBP],
      by wram_simp, by wram_simp, by wram_simp [hxI0], by wram_simp [hxJ0], by wram_simp [hxP3]⟩

private theorem dec10Step_props {j dig : ℕ} {d : Dec10} (hdig : dig < 10)
    (hwtLe : d.wt ≤ j) (hmaskLt : d.mask < 2 ^ j) (hbpEq : d.bitPow = 2 ^ j)
    (hp3Eq : d.pow3 = 3 ^ (j - d.wt)) (hi0Lt : d.i0 < d.pow3) (hj0Lt : d.j0 < d.pow3) :
    let d' := dec10Step d dig
    d'.bitPow = d.bitPow + d.bitPow ∧
    d'.wt ≤ j + 1 ∧ d'.mask < 2 ^ (j + 1) ∧ d'.bitPow = 2 ^ (j + 1) ∧
    d'.pow3 = 3 ^ (j + 1 - d'.wt) ∧ d'.i0 < d'.pow3 ∧ d'.j0 < d'.pow3 := by
  by_cases hlt : dig < 9
  · unfold dec10Step; simp only [hlt, ↓reduceIte]
    have hmul1 : dig / 3 * d.pow3 ≤ 2 * d.pow3 := Nat.mul_le_mul_right _ (by omega)
    have hmul2 : dig % 3 * d.pow3 ≤ 2 * d.pow3 := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - d.wt = (j - d.wt) + 1 by omega, Nat.pow_succ],
      by omega, by omega⟩
  · unfold dec10Step; simp only [hlt, ↓reduceIte]
    refine ⟨by ring, by omega, by rw [Nat.pow_succ]; omega, by rw [hbpEq, Nat.pow_succ],
      by rw [hp3Eq, show j + 1 - (d.wt + 1) = j - d.wt by omega], hi0Lt, hj0Lt⟩

private theorem exec_decode10Code {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hs : HoldsSession f x) {idx : ℕ}
    (hidx : idx < 10 ^ (10 * f.level)) (hxI : x.regs Internal.rI = idx) :
    ∃ y, ExecWithin w Internal.decode10Code x y (18 * (10 * f.level) + 18) ∧
      y.mem = x.mem ∧ HoldsSession f y ∧ y.regs Internal.rI = idx ∧
      y.regs Internal.rWt = (decode10 (10 * f.level) idx).wt ∧
      y.regs Internal.rMask = (decode10 (10 * f.level) idx).mask ∧
      y.regs Internal.rI0 = (decode10 (10 * f.level) idx).i0 ∧
      y.regs Internal.rQ = (decode10 (10 * f.level) idx).j0 := by
  set L := 10 * f.level
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hL_le : L ≤ 10 ^ L := ten_mul_le_ten_pow f.level
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hinitA : ∃ z1, ExecWithin w Internal.decode10InitA x z1 8 ∧
      DecInitBase L idx x.mem z1 ∧ z1.regs Internal.rQ = 0 := by
    wram_exec [Internal.decode10InitA, hxI, fits_const hw (c := 0) (by decide),
      fits_const hw (c := 1) (by decide)]
    exact ⟨⟨rfl, by wram_simp [hs.rL_eq]; rfl, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩, by wram_simp⟩
  have hinitB : ∀ z1 : Data 48, DecInitBase L idx x.mem z1 → z1.regs Internal.rQ = 0 →
      ∃ z2, ExecWithin w Internal.decode10InitB z1 z2 4 ∧ DecInitBase L idx x.mem z2 ∧
        z2.regs Internal.rQ = 0 ∧ z2.regs Internal.rT0 = 10 ∧ z2.regs Internal.rT1 = 9 ∧
        z2.regs Internal.rT2 = 3 ∧ z2.regs Internal.rT3 = 1 := by
    rintro z1 ⟨hm, hL, hJ, hTmp, hWt, hMask, hBP, hI0, hP3⟩ hJ0
    wram_exec [Internal.decode10InitB, fits_const hw (c := 10) (by decide),
      fits_const hw (c := 9) (by decide), fits_const hw (c := 3) (by decide),
      fits_const hw (c := 1) (by decide)]
    exact ⟨⟨hm, by wram_simp [hL], by wram_simp [hJ], by wram_simp [hTmp], by wram_simp [hWt],
      by wram_simp [hMask], by wram_simp [hBP], by wram_simp [hI0], by wram_simp [hP3]⟩,
      by wram_simp [hJ0], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  let I : ℕ × ℕ × Dec10 → Data 48 → Prop := fun st s =>
    st.1 ≤ L ∧ st.2.1 ≤ idx ∧ s.mem = x.mem ∧ s.regs Internal.rL = L ∧
    s.regs Internal.rJ = st.1 ∧ s.regs Internal.rTmp = st.2.1 ∧
    s.regs Internal.rWt = st.2.2.wt ∧ s.regs Internal.rMask = st.2.2.mask ∧
    s.regs Internal.rBitPow = st.2.2.bitPow ∧ s.regs Internal.rI0 = st.2.2.i0 ∧
    s.regs Internal.rQ = st.2.2.j0 ∧ s.regs Internal.rPow3Acc = st.2.2.pow3 ∧
    s.regs Internal.rT0 = 10 ∧ s.regs Internal.rT1 = 9 ∧
    s.regs Internal.rT2 = 3 ∧ s.regs Internal.rT3 = 1 ∧
    dec10Loop (L - st.1) st.2.1 st.2.2 = decode10 L idx ∧
    st.2.2.wt ≤ st.1 ∧ st.2.2.mask < 2 ^ st.1 ∧ st.2.2.bitPow = 2 ^ st.1 ∧
    st.2.2.pow3 = 3 ^ (st.1 - st.2.2.wt) ∧ st.2.2.i0 < st.2.2.pow3 ∧ st.2.2.j0 < st.2.2.pow3
  have hloop : ∀ z : Data 48, I (0, idx, ⟨0, 0, 1, 0, 0, 1⟩) z →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rJ Internal.rL) ram[
            Internal.rDig ← Internal.rTmp % Internal.rT0;
            Internal.rTmp ← Internal.rTmp / Internal.rT0;
            ⟪Internal.decode10BranchCode⟫;
            Internal.rBitPow ← Internal.rBitPow + Internal.rBitPow;
            Internal.rJ ← Internal.rJ + Internal.rT3 ])
          z y (L * 15 + 2) ∧
        y.mem = x.mem ∧
        y.regs Internal.rWt = (decode10 L idx).wt ∧
        y.regs Internal.rMask = (decode10 L idx).mask ∧
        y.regs Internal.rI0 = (decode10 L idx).i0 ∧
        y.regs Internal.rQ = (decode10 L idx).j0 := by
    intro z hIz
    obtain ⟨st', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 13) (cond := .lt Internal.rJ Internal.rL)
        I (fun st => L - st.1)
        (fun ⟨j, tmp, d⟩ s hI hc => by
          rcases hI with ⟨hjle, htle, hsm, hsL, hsJ, hsTmp, hsWt, hsMask, hsBP, hsI0, hsJ0, hsP3,
            hsT0, hsT1, hsT2, hsT3, hloopEq, hwtLe, hmaskLt, hbpEq, hp3Eq, hi0Lt, hj0Lt⟩
          have hjlt : j < L := by
            dsimp only [Cond.Holds] at hc; rw [hsJ, hsL] at hc; exact hc
          have h2j : 2 ^ j ≤ 10 ^ L :=
            (Nat.pow_le_pow_right (by decide) hjle).trans (two_pow_le_ten_pow L)
          have h10d : tmp % 10 < 10 := Nat.mod_lt _ (by decide)
          have hdiv_le : tmp / 10 ≤ tmp := Nat.div_le_self _ _
          have hfmod : Fits w (tmp % 10) := hfit_all _ (by omega)
          have hfdiv : Fits w (tmp / 10) := hfit_all _ (by
            have h1 : tmp / 10 ≤ widthEnv f :=
              hdiv_le.trans (htle.trans (hidx.le.trans h10_le))
            omega)
          have hbp_le : d.bitPow ≤ 10 ^ L := hbpEq ▸ h2j
          have hfbp2 : Fits w (d.bitPow + d.bitPow) := hfit_all _ (by omega)
          have hfj1 : Fits w (j + 1) := hfit_all _ (by omega)
          have hloopNext : dec10Loop (L - (j + 1)) (tmp / 10) (dec10Step d (tmp % 10)) =
              decode10 L idx := by
            have hsub : L - j = (L - (j + 1)) + 1 := by omega
            rw [hsub, dec10Loop] at hloopEq
            exact hloopEq
          have hdp := dec10Step_props h10d hwtLe hmaskLt hbpEq hp3Eq hi0Lt hj0Lt
          simp only at hdp
          refine ⟨(j + 1, tmp / 10, dec10Step d (tmp % 10)), ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              Internal.rDig ← Internal.rTmp % Internal.rT0;
              Internal.rTmp ← Internal.rTmp / Internal.rT0;
              ⟪Internal.decode10BranchCode⟫;
              Internal.rBitPow ← Internal.rBitPow + Internal.rBitPow;
              Internal.rJ ← Internal.rJ + Internal.rT3 ] s y' 13 ∧
              I (j + 1, tmp / 10, dec10Step d (tmp % 10)) y' := by
            refine (WP.seq ?_).exists_execWithin
            wram_exec [hsTmp, hsT0, hfmod, hfdiv]
            wram_call (exec_decode10BranchCode hw _ hjlt h10d hwtLe hmaskLt hbpEq hp3Eq hi0Lt
              hj0Lt (by wram_simp) (by wram_simp [hsWt]) (by wram_simp [hsMask])
              (by wram_simp [hsBP]) (by wram_simp [hsI0]) (by wram_simp [hsJ0])
              (by wram_simp [hsP3]) (by wram_simp [hsT1]) (by wram_simp [hsT2])
              (by wram_simp [hsT3]))
              with z1 ⟨hz1m, hz1L, hz1J, hz1Tmp, hz1T0, hz1T1, hz1T2, hz1T3, hz1BP, hz1Wt,
                hz1Mask, hz1I0, hz1J0, hz1P3⟩
            have hz1L' : z1.regs Internal.rL = L := by rw [hz1L]; wram_simp [hsL]
            have hz1J' : z1.regs Internal.rJ = j := by rw [hz1J]; wram_simp [hsJ]
            have hz1Tmp' : z1.regs Internal.rTmp = tmp / 10 := by rw [hz1Tmp]; wram_simp
            have hz1T0' : z1.regs Internal.rT0 = 10 := by rw [hz1T0]; wram_simp [hsT0]
            wram_exec [hz1BP, hfbp2, hz1J', hz1T3, hfj1]
            exact ⟨hjlt, Nat.le_trans hdiv_le htle, by wram_simp [hz1m, hsm], by wram_simp [hz1L'],
              by wram_simp, by wram_simp [hz1Tmp'], by wram_simp [hz1Wt], by wram_simp [hz1Mask],
              by wram_simp; exact hdp.1.symm, by wram_simp [hz1I0], by wram_simp [hz1J0],
              by wram_simp [hz1P3], by wram_simp [hz1T0'], by wram_simp [hz1T1],
              by wram_simp [hz1T2], by wram_simp [hz1T3], hloopNext,
              hdp.2.1, hdp.2.2.1, hdp.2.2.2.1, hdp.2.2.2.2.1, hdp.2.2.2.2.2.1, hdp.2.2.2.2.2.2⟩
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := (0, idx, ⟨0, 0, 1, 0, 0, 1⟩)) (x := z) hIz
    rcases hIy with ⟨hjle, _, hym, hyL, hyJ, _, hyWt, hyMask, _, hyI0, hyJ0, _, _, _, _, _,
      hloopEq, _, _, _, _, _, _⟩
    have hj_eq : st'.1 = L := by
      dsimp only [Cond.Holds] at hexit; rw [hyJ, hyL] at hexit; omega
    rw [hj_eq, Nat.sub_self, dec10Loop] at hloopEq
    rw [← hloopEq]
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hym, hyWt, hyMask, hyI0, hyJ0⟩
  have hcore : ∃ y, ExecWithin w Internal.decode10Code x y (18 * L + 18) ∧
      y.mem = x.mem ∧
      y.regs Internal.rWt = (decode10 L idx).wt ∧
      y.regs Internal.rMask = (decode10 L idx).mask ∧
      y.regs Internal.rI0 = (decode10 L idx).i0 ∧
      y.regs Internal.rQ = (decode10 L idx).j0 := by
    obtain ⟨z1, hz1, hz1B, hz1J0⟩ := hinitA
    obtain ⟨z2, hz2, ⟨hz2m, hz2L, hz2J, hz2Tmp, hz2Wt, hz2Mask, hz2BP, hz2I0, hz2P3⟩, hz2J0,
      hz2T0, hz2T1, hz2T2, hz2T3⟩ := hinitB z1 hz1B hz1J0
    obtain ⟨y, hy, hym, hyWt, hyMask, hyI0, hyJ0⟩ := hloop z2
      ⟨Nat.zero_le _, le_refl _, hz2m, hz2L, hz2J, hz2Tmp, hz2Wt, hz2Mask, hz2BP, hz2I0, hz2J0,
        hz2P3, hz2T0, hz2T1, hz2T2, hz2T3, by rw [Nat.sub_zero]; rfl, le_refl _,
        Nat.zero_lt_one, rfl, rfl, Nat.zero_lt_one, Nat.zero_lt_one⟩
    exact ⟨y, (hz1.seq (hz2.seq hy)).mono (by omega), hym, hyWt, hyMask, hyI0, hyJ0⟩
  obtain ⟨y, he, hym, hyWt, hyMask, hyI0, hyJ0⟩ := hcore
  refine ⟨y, he, hym,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_decode10Code r hr1 (by omega))),
    by rw [ExecWithin.regs_eq he (preserves_decode10Code Internal.rI (by decide) (by decide)), hxI],
    hyWt, hyMask, hyI0, hyJ0⟩

private theorem exec_unpackWriteCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ)
    (x : Data 48) (hw : rectButterflyWidth f ≤ w) (hd : f.d ≤ 4 ^ f.level)
    (hs : HoldsSession f x) {idx : ℕ} (hidx : idx < 10 ^ (10 * f.level))
    (hxI : x.regs Internal.rI = idx)
    (hxWt : x.regs Internal.rWt = (decode10 (10 * f.level) idx).wt)
    (hxMask : x.regs Internal.rMask = (decode10 (10 * f.level) idx).mask)
    (hxI0 : x.regs Internal.rI0 = (decode10 (10 * f.level) idx).i0)
    (hxJ0 : x.regs Internal.rQ = (decode10 (10 * f.level) idx).j0)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level))
    (hbuf0 : x.mem (f.scratchPtr + idx) =
      Signed.encode (kronStages 10 10 baseOutVal (10 * f.level)
        (fun t => kronStages 7 10 baseLeftVal (10 * f.level) (packLeft f.level X) t *
          kronStages 7 10 baseRightVal (10 * f.level) (packRight f.level Y) t) idx)) :
    ∃ y, ExecWithin w Internal.unpackWriteCode x y 26 ∧
      HoldsSession f y ∧ y.regs Internal.rI = idx ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      (∀ (i j : Fin f.n),
        (decode10 (10 * f.level) idx).wt = f.level →
        prefixCount (10 * f.level) f.level (decode10 (10 * f.level) idx).mask <
          Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level) →
        prefixCount (10 * f.level) f.level (decode10 (10 * f.level) idx).mask /
          Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) +
          (decode10 (10 * f.level) idx).i0 = i.val →
        prefixCount (10 * f.level) f.level (decode10 (10 * f.level) idx).mask %
          Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) +
          (decode10 (10 * f.level) idx).j0 = j.val →
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ i j : Fin f.n,
        x.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j) →
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) := by
  set L := 10 * f.level
  set k := f.level
  set s := Nat.sqrt ((10 * k).choose k)
  set p := 3 ^ (9 * k)
  set dec := decode10 L idx
  have hdecP := decode10_props L idx
  simp only at hdecP
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hout_le : f.outPtr + f.n * f.n ≤ widthEnv f := (le_widthEnv_basic f).2.2.1
  have hfmta := fits_maskTbl_addr hw hdecP.2.1
  have hcore : ∃ y, ExecWithin w Internal.unpackWriteCode x y 26 ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      (∀ (i j : Fin f.n),
        dec.wt = k → prefixCount L k dec.mask < s * s →
        prefixCount L k dec.mask / s * p + dec.i0 = i.val →
        prefixCount L k dec.mask % s * p + dec.j0 = j.val →
        y.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ i j : Fin f.n,
        x.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j) →
        y.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)) := by
    by_cases hwt : dec.wt = k
    · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) =
          prefixCount (10 * f.level) f.level dec.mask :=
        maskTbl_read_eq hdecP.1.symm hwt hdecP.2.1 hmt
      have hwt' : (decode10 (10 * f.level) idx).wt = f.level := hwt
      by_cases hmr : prefixCount (10 * f.level) f.level dec.mask < s * s
      · have hmr' : prefixCount (10 * f.level) f.level dec.mask <
            Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level) :=
          hmr
        obtain ⟨hs_ne0', hfdiv_s, hfmod_s, hfup, hfvp, hfi, _⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.1 hmr'
        obtain ⟨_, _, _, _, _, _, hfj⟩ :=
          packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.2 hmr'
        by_cases hi : prefixCount (10 * f.level) f.level dec.mask /
            Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) + dec.i0 < f.n
        · by_cases hj : prefixCount (10 * f.level) f.level dec.mask %
              Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) + dec.j0 < f.n
          · set iV := prefixCount (10 * f.level) f.level dec.mask /
              Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) + dec.i0
            set jV := prefixCount (10 * f.level) f.level dec.mask %
              Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) + dec.j0
            obtain ⟨hin_lt, hfin, hfinj, hfout⟩ := fits_mat_entry hw hout_le hi hj
            have hfb0a : Fits w (f.scratchPtr + idx) := fits_of_le_widthEnv hw (by omega)
            have hout_in : f.outPtr + (iV * f.n + jV) ∈
                (Block.mk f.outPtr (f.n * f.n)).footprint := by
              simp only [Block.mem_footprint, Block.Owns]; exact ⟨by omega, by omega⟩
            have hval_eq : x.mem (f.scratchPtr + idx) =
                Signed.encode (∑ q : Fin f.d, X ⟨iV, hi⟩ q * Y q ⟨jV, hj⟩) := by
              rw [hbuf0]
              congr 1
              exact pureButterfly_eq_matmul X Y hd idx hidx hwt hmr hi hj
            wram_exec [Internal.unpackWriteCode, hxWt, hs.args.2.2.1, hwt',
              hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0',
              hfdiv_s, hfmod_s, hs.rPow3_eq, hfup, hfvp, hxI0, hxJ0, hfi, hfj,
              hs.args.1, hi, hj, hs.rBuf0_eq, hxI, hfb0a, hval_eq, hfin, hfinj,
              hs.args.2.2.2.2.2.1, hfout]
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              have hne : a ≠ f.outPtr + (iV * f.n + jV) := fun heq => ha (heq ▸ hout_in)
              wram_simp [hne]
            · intro i j _ _ hiEq hjEq
              have hi' : i = ⟨iV, hi⟩ := Fin.ext hiEq.symm
              have hj' : j = ⟨jV, hj⟩ := Fin.ext hjEq.symm
              subst hi'; subst hj'
              rw [Nat.add_assoc]
              wram_simp
            · intro i j hprev
              by_cases hij : i.val * f.n + j.val = iV * f.n + jV
              · have hiEq : i.val = iV := by
                  have h1 := congrArg (· / f.n) hij
                  rw [(rowMajor_div_mod j.isLt).1, (rowMajor_div_mod hj).1] at h1; exact h1
                have hjEq : j.val = jV := by
                  have h1 := congrArg (· % f.n) hij
                  rw [(rowMajor_div_mod j.isLt).2, (rowMajor_div_mod hj).2] at h1; exact h1
                have hi' : i = ⟨iV, hi⟩ := Fin.ext hiEq
                have hj' : j = ⟨jV, hj⟩ := Fin.ext hjEq
                subst hi'; subst hj'
                rw [Nat.add_assoc]; wram_simp
              · have hne : f.outPtr + i.val * f.n + j.val ≠ f.outPtr + (iV * f.n + jV) := by omega
                wram_simp [hne, hprev]
          · wram_exec [Internal.unpackWriteCode, hxWt, hs.args.2.2.1, hwt',
              hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0',
              hfdiv_s, hfmod_s, hs.rPow3_eq, hfup, hfvp, hxI0, hxJ0, hfi, hfj,
              hs.args.1, hi, hj]
            exact ⟨Modifies.refl _ _, fun _ j _ _ _ hjEq => absurd (hjEq ▸ j.isLt) hj,
              fun _ _ hp => hp⟩
        · wram_exec [Internal.unpackWriteCode, hxWt, hs.args.2.2.1, hwt',
            hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr', hs.rS_eq, hs_ne0',
            hfdiv_s, hfmod_s, hs.rPow3_eq, hfup, hfvp, hxI0, hxJ0, hfi, hfj,
            hs.args.1, hi]
          exact ⟨Modifies.refl _ _, fun i _ _ _ hiEq _ => absurd (hiEq ▸ i.isLt) hi,
            fun _ _ hp => hp⟩
      · have hmr' : ¬ (prefixCount (10 * f.level) f.level dec.mask <
            Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)) :=
          hmr
        wram_exec [Internal.unpackWriteCode, hxWt, hs.args.2.2.1, hwt',
          hs.rMaskTbl_eq, hxMask, hfmta, hmt_eq, hs.rS2_eq, hmr']
        exact ⟨Modifies.refl _ _, fun _ _ _ hmrIn _ _ => absurd hmrIn hmr, fun _ _ hp => hp⟩
    · have hwt' : ¬ ((decode10 (10 * f.level) idx).wt = f.level) := hwt
      wram_exec [Internal.unpackWriteCode, hxWt, hs.args.2.2.1, hwt']
      exact ⟨Modifies.refl _ _, fun _ _ hwtIn _ _ _ => absurd hwtIn hwt, fun _ _ hp => hp⟩
  obtain ⟨y, he, hmod, hhit, hpres⟩ := hcore
  exact ⟨y, he,
    holdsSession_of_eq hs (fun r hr1 hr2 => ExecWithin.regs_eq he
      (preserves_unpackWriteCode r hr1 (by omega))),
    by rw [ExecWithin.regs_eq he (preserves_unpackWriteCode Internal.rI (by decide) (by decide)),
      hxI],
    hmod, hhit, hpres⟩

private theorem exec_phase8UnpackCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ)
    (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint (scratchBlock f).footprint)
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level))
    (hbuf0 : ∀ idx < 10 ^ (10 * f.level),
      x.mem (f.scratchPtr + idx) =
        Signed.encode (kronStages 10 10 baseOutVal (10 * f.level)
          (fun t => kronStages 7 10 baseLeftVal (10 * f.level) (packLeft f.level X) t *
            kronStages 7 10 baseRightVal (10 * f.level) (packRight f.level Y) t) idx)) :
    ∃ y, ExecWithin w Internal.phase8UnpackCode x y
        (80 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      ∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j) := by
  set L := 10 * f.level
  set k := f.level
  set s := Nat.sqrt ((10 * k).choose k)
  set p := 3 ^ (9 * k)
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2.2
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hfit0 : Fits w 0 := fits_const hw (by decide)
  have hfit1 : Fits w 1 := fits_const hw (by decide)
  unfold Internal.phase8UnpackCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec [hfit0]
  let I : ℕ → Data 48 → Prop := fun idx st =>
    idx ≤ 10 ^ L ∧ HoldsSession f st ∧
    Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem st.mem ∧
    st.regs Internal.rI = idx ∧
    ∀ m < idx, ∀ i j : Fin f.n,
      (decode10 L m).wt = k → prefixCount L k (decode10 L m).mask < s * s →
      prefixCount L k (decode10 L m).mask / s * p + (decode10 L m).i0 = i.val →
      prefixCount L k (decode10 L m).mask % s * p + (decode10 L m).j0 = j.val →
      st.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)
  have hloop : ∀ z : Data 48, I 0 z →
      ∃ y, ExecWithin w
          (.loop (.lt Internal.rI Internal.rPow10) ram[
            ⟪Internal.decode10Code⟫;
            ⟪Internal.unpackWriteCode⟫;
            Internal.rT3 ← #1;
            Internal.rI ← Internal.rI + Internal.rT3 ])
          z y (10 ^ L * (18 * L + 50) + 2) ∧
        Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
        ∀ m < 10 ^ L, ∀ i j : Fin f.n,
          (decode10 L m).wt = k → prefixCount L k (decode10 L m).mask < s * s →
          prefixCount L k (decode10 L m).mask / s * p + (decode10 L m).i0 = i.val →
          prefixCount L k (decode10 L m).mask % s * p + (decode10 L m).j0 = j.val →
          y.mem (f.outPtr + i.val * f.n + j.val) =
            Signed.encode (∑ q : Fin f.d, X i q * Y q j) := by
    intro z hIz
    obtain ⟨idx', y, he, hIy, hexit⟩ :=
      ExecWithin.loop_invariant_state (T := 18 * L + 48) (cond := .lt Internal.rI Internal.rPow10)
        I (fun idx => 10 ^ L - idx)
        (fun idx st hI hc => by
          rcases hI with ⟨hidxle, hss, hmod, hsI, hdone⟩
          have hidxlt : idx < 10 ^ L := by
            dsimp only [Cond.Holds] at hc; rw [hsI, hss.rPow10_eq] at hc; exact hc
          have hfidx1 : Fits w (idx + 1) := hfit_all _ (by omega)
          have hmt_st : ∀ m < 2 ^ L, st.mem (f.scratchPtr + 3 * 10 ^ L + m) =
              if population L m = k then prefixCount L k m else 2 ^ L := by
            intro m hm
            have hmin : f.scratchPtr + 3 * 10 ^ L + m ∈ (maskBlock f).footprint := by
              simp only [Block.mem_footprint, Block.Owns, maskBlock]
              dsimp only [L] at hm ⊢; exact ⟨by omega, by omega⟩
            have hnot : f.scratchPtr + 3 * 10 ^ L + m ∉ (Block.mk f.outPtr (f.n * f.n)).footprint :=
              fun ho => Finset.disjoint_left.mp hdisjOut ho ((buf_subset_scratch f).2.2.2 hmin)
            rw [hmod _ hnot]; exact hmt m hm
          have hbuf0_st : st.mem (f.scratchPtr + idx) =
              Signed.encode (kronStages 10 10 baseOutVal L
                (fun t => kronStages 7 10 baseLeftVal L (packLeft k X) t *
                  kronStages 7 10 baseRightVal L (packRight k Y) t) idx) := by
            have hbin : f.scratchPtr + idx ∈ (buf0Block f).footprint := by
              simp only [Block.mem_footprint, Block.Owns, buf0Block]
              dsimp only [L] at hidxlt ⊢; exact ⟨by omega, by omega⟩
            have hnot : f.scratchPtr + idx ∉ (Block.mk f.outPtr (f.n * f.n)).footprint :=
              fun ho => Finset.disjoint_left.mp hdisjOut ho ((buf_subset_scratch f).1 hbin)
            rw [hmod _ hnot]; exact hbuf0 idx hidxlt
          refine ⟨idx + 1, ?_⟩
          have hstep : ∃ y', ExecWithin w ram[
              ⟪Internal.decode10Code⟫;
              ⟪Internal.unpackWriteCode⟫;
              Internal.rT3 ← #1;
              Internal.rI ← Internal.rI + Internal.rT3 ] st y' (18 * L + 48) ∧
              I (idx + 1) y' := by
            refine (WP.seq ?_).exists_execWithin
            wram_call (exec_decode10Code hw st hss hidxlt hsI)
              with z1 ⟨hz1m, hz1s, hz1I, hz1Wt, hz1Mask, hz1I0, hz1J0⟩
            wram_call (exec_unpackWriteCode X Y z1 hw hd hz1s hidxlt hz1I hz1Wt hz1Mask hz1I0 hz1J0
              (by simpa only [hz1m] using hmt_st) (by simpa only [hz1m] using hbuf0_st))
              with z2 ⟨hz2s, hz2I, hz2mod, hz2hit, hz2pres⟩
            wram_exec [hz2I, hfit1, hfidx1]
            refine ⟨hidxlt, holdsSession_of_eq hz2s (fun r _ hr2 => by
                rw [set_regs_of_le26 (by decide) hr2, set_regs_of_le26 (by decide) hr2]),
              ?_, by wram_simp, ?_⟩
            · intro a ha
              rw [Data.set_mem, Data.set_mem, hz2mod a ha, hz1m]; exact hmod a ha
            · intro m hm i j hwtm hmrm him hjm
              rw [Data.set_mem, Data.set_mem]
              by_cases hmeq : m = idx
              · subst hmeq; exact hz2hit i j hwtm hmrm him hjm
              · exact hz2pres i j (by rw [hz1m]; exact hdone m (by omega) i j hwtm hmrm him hjm)
          obtain ⟨y', hy', hIy'⟩ := hstep
          exact ⟨y', hy', hIy', by omega⟩)
        (s := 0) (x := z) hIz
    rcases hIy with ⟨_, hys, hmod, hyI, hdone⟩
    have hidx_eq : idx' = 10 ^ L := by
      dsimp only [Cond.Holds] at hexit
      rw [hyI, hys.rPow10_eq] at hexit
      dsimp only [L] at *; omega
    subst hidx_eq
    exact ⟨y, by simpa only [Nat.sub_zero] using he, hmod, hdone⟩
  wram_call (hloop _ ⟨Nat.zero_le _, holdsSession_of_eq hs (fun r _ hr2 => by
      rw [set_regs_of_le26 (by decide) hr2]),
    Modifies.refl _ _, by wram_simp, fun _ h0 => by omega⟩) with y ⟨hmod, hdone⟩
  refine ⟨?_, hmod, ?_⟩
  · have h1 : 10 ^ L * (18 * L + 50) ≤ 10 ^ L * (80 * (L + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 10 ^ L * (80 * (L + 1)) = 80 * (L + 1) * 10 ^ L := by ring
    omega
  · intro i j
    have hp_pos : 0 < p := Nat.pow_pos (by decide)
    have hs_pos : 0 < s := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
    have hu_lt : i.val / p < s := Nat.div_lt_of_lt_mul (by
      have h1 : i.val < s * p := lt_of_lt_of_le i.isLt hn
      linarith)
    have hv_lt : j.val / p < s := Nat.div_lt_of_lt_mul (by
      have h1 : j.val < s * p := lt_of_lt_of_le j.isLt hn
      linarith)
    set u := i.val / p
    set i0 := i.val % p
    set v := j.val / p
    set j0 := j.val % p
    set c := u * s + v
    have hc_lt_s2 : c < s * s := by
      have h1 : (u + 1) * s ≤ s * s := Nat.mul_le_mul_right s hu_lt
      have h2 : (u + 1) * s = u * s + s := by ring
      dsimp only [c]; omega
    have hc_lt_ch : c < prefixCount L k (2 ^ L) := by
      rw [prefixCount_full]
      exact lt_of_lt_of_le hc_lt_s2 (Nat.sqrt_le _)
    obtain ⟨m, hm_lt, hpop_m, hrank_m⟩ := exists_of_lt_prefixCount hc_lt_ch
    have hi0_lt : i0 < 3 ^ (L - population L m) := by
      rw [hpop_m, show L - k = 9 * k by dsimp only [L, k]; omega]
      exact Nat.mod_lt _ hp_pos
    have hj0_lt : j0 < 3 ^ (L - population L m) := by
      rw [hpop_m, show L - k = 9 * k by dsimp only [L, k]; omega]
      exact Nat.mod_lt _ hp_pos
    set idx0 := encode10 L m i0 j0
    have hdec := decode10_encode10 L m i0 j0 hm_lt hi0_lt hj0_lt
    simp only at hdec
    have hwt0 : (decode10 L idx0).wt = k := hdec.1.trans hpop_m
    have hmask0 : (decode10 L idx0).mask = m := hdec.2.1
    have hi00 : (decode10 L idx0).i0 = i0 := hdec.2.2.1
    have hj00 : (decode10 L idx0).j0 = j0 := hdec.2.2.2
    have hdiv_c : c / s = u := by
      dsimp only [c]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos,
        Nat.div_eq_of_lt hv_lt, Nat.zero_add]
    have hmod_c : c % s = v := by
      dsimp only [c]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
    refine hdone idx0 (encode10_lt L m i0 j0) i j hwt0 (by rw [hmask0, hrank_m]; exact hc_lt_s2)
      ?_ ?_
    · rw [hmask0, hrank_m, hdiv_c, hi00]
      dsimp only [u, i0]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val p
    · rw [hmask0, hrank_m, hmod_c, hj00]
      dsimp only [v, j0]; rw [Nat.mul_comm]; exact Nat.div_add_mod j.val p

/-- Relocated caller-safe execution computing exact signed matrix multiplication in
`O(N ^ 2 * (log₂ N + 1) ^ 2)` instructions without modifying memory outside
`outPtr.footprint ∪ scratchPtr.footprint`. -/
theorem exec_rectSignedButterfly {w : ℕ} (f : RectCallFrame)
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hw : rectButterflyWidth f ≤ w) (hregs : HoldsRectArgs f x) :
    ∃ y : Data 48,
      ExecWithin w code x y (rectButterflyTime f.n f.level) ∧
      (∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ a, a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint →
        y.mem a = x.mem a) := by
  set L := 10 * f.level
  set k := f.level
  have hsub := buf_subset_scratch f
  have h10_pos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have h3_le_7 : 3 ^ L ≤ 7 ^ L := Nat.pow_le_pow_left (by decide) L
  have hleafW : 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) ≤ widthEnv f := by
    have h2L : 2 * L = 20 * f.level := by dsimp only [L]; ring
    have hL' : L = 10 * f.level := rfl
    rw [h2L, hL']; unfold widthEnv; omega
  have h3L_le : 3 ^ L ≤ 7 ^ (2 * L) * 10 ^ L := by
    have ha : 3 ^ L ≤ 7 ^ (2 * L) :=
      (Nat.pow_le_pow_left (by decide) L).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact ha.trans (Nat.le_mul_of_pos_right _ h10_pos)
  have hsideW : ∀ a b : ℕ, 3 ^ L * a ≤ 7 ^ (2 * L) * 10 ^ L * (a + 1) * (b + 1) := fun a b =>
    (Nat.mul_le_mul h3L_le (Nat.le_succ a)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos b))
  have hBaW : 3 ^ L * f.maxAbsLeft ≤ widthEnv f := (hsideW _ _).trans hleafW
  have hBbW : 3 ^ L * f.maxAbsRight ≤ widthEnv f :=
    (by linarith [hsideW f.maxAbsRight f.maxAbsLeft] :
      3 ^ L * f.maxAbsRight ≤ 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1)).trans
      hleafW
  have hOutW : 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight)) ≤ widthEnv f := by
    have h3sq : 3 ^ L * 3 ^ L ≤ 7 ^ (2 * L) := by
      calc 3 ^ L * 3 ^ L ≤ 7 ^ L * 7 ^ L := Nat.mul_le_mul h3_le_7 h3_le_7
        _ = 7 ^ (2 * L) := by rw [← Nat.pow_add, show L + L = 2 * L by ring]
    have hprod : 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight)) ≤
        7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) := by
      calc 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight))
          = (3 ^ L * 3 ^ L) * 10 ^ L * f.maxAbsLeft * f.maxAbsRight := by ring
        _ ≤ 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) := by
            have h1 := Nat.mul_le_mul_right (10 ^ L) h3sq
            have h2 := Nat.mul_le_mul h1 (show f.maxAbsLeft ≤ f.maxAbsLeft + 1 by omega)
            exact Nat.mul_le_mul h2 (show f.maxAbsRight ≤ f.maxAbsRight + 1 by omega)
    exact hprod.trans hleafW
  have hProdW : (3 ^ L * f.maxAbsLeft) * (3 ^ L * f.maxAbsRight) ≤ widthEnv f :=
    (Nat.le_mul_of_pos_left _ h10_pos).trans hOutW
  -- Phase 0: setup
  obtain ⟨y0, hy0, hy0m, hy0p⟩ := exec_setupCode hw x hregs
  have hmt_pres : ∀ {S : Finset ℕ} {m1 m2 : ℕ → ℕ}, Modifies S m1 m2 →
      (∀ m < 2 ^ L, f.scratchPtr + 3 * 10 ^ L + m ∉ S) →
      (∀ m < 2 ^ L, m1 (f.scratchPtr + 3 * 10 ^ L + m) =
        if population L m = k then prefixCount L k m else 2 ^ L) →
      ∀ m < 2 ^ L, m2 (f.scratchPtr + 3 * 10 ^ L + m) =
        if population L m = k then prefixCount L k m else 2 ^ L :=
    fun hmod hnot hprev m hm => by rw [hmod _ (hnot m hm)]; exact hprev m hm
  have hmt_nb0 : ∀ m < 2 ^ L, f.scratchPtr + 3 * 10 ^ L + m ∉ (buf0Block f).footprint :=
    fun _ _ => by simp only [Block.mem_footprint, Block.Owns, buf0Block]; dsimp only [L]; omega
  have hmt_nb2 : ∀ m < 2 ^ L, f.scratchPtr + 3 * 10 ^ L + m ∉ (buf2Block f).footprint :=
    fun _ _ => by simp only [Block.mem_footprint, Block.Owns, buf2Block]; dsimp only [L]; omega
  -- Phase 1: maskTbl + s + s^2
  obtain ⟨y1, hy1, hy1s, hy1mod, hy1mt⟩ := exec_phase1MaskCode hw y0 hy0p
  have hy1_modS : Modifies (scratchBlock f).footprint x.mem y1.mem :=
    modifies_trans_sub (hy0m ▸ Modifies.refl _ _) hy1mod hsub.2.2.2
  -- Phase 2: packLeft into buf0
  have hX_y1 : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      y1.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q) := fun i q =>
    ⟨(hX i q).1, by rw [hy1_modS _ (Finset.disjoint_left.mp hdisjLeft mat_idx_mem_footprint)]
                    exact (hX i q).2⟩
  obtain ⟨y2, hy2, hy2s, hy2mod, hy2b0⟩ :=
    exec_phase2PackLeftCode X y1 hw hd hdisjLeft hX_y1 hy1s hy1mt
  have hy2_modS := modifies_trans_sub hy1_modS hy2mod hsub.1
  have hy2_mt := hmt_pres hy2mod hmt_nb0 hy1mt
  -- Phase 3: packRight into buf2
  have hY_y2 : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      y2.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j) := fun q j =>
    ⟨(hY q j).1, by rw [hy2_modS _ (Finset.disjoint_left.mp hdisjRight mat_idx_mem_footprint)]
                    exact (hY q j).2⟩
  obtain ⟨y3, hy3, hy3s, hy3mod, hy3b2⟩ :=
    exec_phase3PackRightCode Y y2 hw hd hdisjRight hY_y2 hy2s hy2_mt
  have hy3_modS := modifies_trans_sub hy2_modS hy3mod hsub.2.2.1
  have hy3_b0 : ∀ idx < 7 ^ L, y3.mem (f.scratchPtr + idx) = Signed.encode (packLeft k X idx) := by
    intro idx hidx
    have hnot : f.scratchPtr + idx ∉ (buf2Block f).footprint := by
      simp only [Block.mem_footprint, Block.Owns, buf2Block]
      have h1 : idx < 10 ^ L := lt_of_lt_of_le hidx (seven_pow_le_ten_pow L)
      dsimp only [L] at h1 ⊢; omega
    rw [hy3mod _ hnot]; exact hy2b0 idx hidx
  have hy3_mt := hmt_pres hy3mod hmt_nb2 hy2_mt
  -- Phase 4: left Kronecker butterfly on buf0 ↔ buf1
  have hdisj_b0_b1 : Disjoint (buf0Block f).footprint (buf1Block f).footprint :=
    Finset.disjoint_left.mpr fun _ ha hb => by
      simp only [Block.mem_footprint, Block.Owns, buf0Block, buf1Block] at ha hb; omega
  obtain ⟨y4, hy4, hy4s, hy4mod, hy4b0⟩ :=
    exec_kron7to10Code hw Internal.leftSliceCode baseLeftVal Internal.rBuf0 f.scratchPtr
      (packLeft k X) f.maxAbsLeft baseLeftVal_rowL1
      (fun i _ => packLeft_natAbs_le k f.maxAbsLeft X (fun a b => (hX a b).1) i)
      hBaW preserves_leftSliceCode preserves_leftSliceCode_consts
      (fun s inB outB st B v hi ho hst hB hvB hI hO hS hm =>
        exec_leftSliceCode hw s hi ho hst hB hvB hI hO hS hm)
      y3 hy3s hy3s.rBuf0_eq (by omega) hdisj_b0_b1 hy3_b0
  have hy4_modS := modifies_trans_sub hy3_modS hy4mod (Finset.union_subset hsub.1 hsub.2.1)
  have hy4_b2 : ∀ idx < 7 ^ L,
      y4.mem (f.scratchPtr + 2 * 10 ^ L + idx) = Signed.encode (packRight k Y idx) := by
    intro idx hidx
    rw [hy4mod _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, buf1Block]
      dsimp only [L]; omega)]
    exact hy3b2 idx hidx
  have hy4_mt := hmt_pres hy4mod (fun _ _ => by
    simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, buf1Block]
    dsimp only [L]; omega) hy3_mt
  -- Phase 5: right Kronecker butterfly on buf2 ↔ buf1
  have hdisj_b2_b1 : Disjoint (buf2Block f).footprint (buf1Block f).footprint :=
    Finset.disjoint_left.mpr fun _ ha hb => by
      simp only [Block.mem_footprint, Block.Owns, buf2Block, buf1Block] at ha hb; omega
  obtain ⟨y5, hy5, hy5s, hy5mod, hy5b2⟩ :=
    exec_kron7to10Code hw Internal.rightSliceCode baseRightVal Internal.rBuf2
      (f.scratchPtr + 2 * 10 ^ L) (packRight k Y) f.maxAbsRight baseRightVal_rowL1
      (fun i _ => packRight_natAbs_le k f.maxAbsRight Y (fun a b => (hY a b).1) i)
      hBbW preserves_rightSliceCode preserves_rightSliceCode_consts
      (fun s inB outB st B v hi ho hst hB hvB hI hO hS hm =>
        exec_rightSliceCode hw s hi ho hst hB hvB hI hO hS hm)
      y4 hy4s hy4s.rBuf2_eq (by dsimp only [L]; omega) hdisj_b2_b1 hy4_b2
  have hy5_modS := modifies_trans_sub hy4_modS hy5mod (Finset.union_subset hsub.2.2.1 hsub.2.1)
  have hy5_b0 : ∀ idx < 10 ^ L,
      y5.mem (f.scratchPtr + idx) =
        Signed.encode (kronStages 7 10 baseLeftVal L (packLeft k X) idx) := fun idx hidx => by
    rw [hy5mod _ (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, buf1Block]
      dsimp only [L] at hidx ⊢; omega)]
    exact hy4b0 idx hidx
  have hy5_mt := hmt_pres hy5mod (fun _ _ => by
    simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, buf1Block]
    dsimp only [L]; omega) hy4_mt
  -- Phase 6: pointwise signed multiply
  set leftOut := kronStages 7 10 baseLeftVal L (packLeft k X)
  set rightOut := kronStages 7 10 baseRightVal L (packRight k Y)
  have hLeftB : ∀ idx < 10 ^ L, (leftOut idx).natAbs ≤ 3 ^ L * f.maxAbsLeft := fun idx hidx =>
    kronStages_natAbs_le 7 10 baseLeftVal 3 baseLeftVal_rowL1 L L (packLeft k X) f.maxAbsLeft
      (fun i _ => packLeft_natAbs_le k f.maxAbsLeft X (fun a b => (hX a b).1) i) (le_refl _) idx
      (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)
  have hRightB : ∀ idx < 10 ^ L, (rightOut idx).natAbs ≤ 3 ^ L * f.maxAbsRight := fun idx hidx =>
    kronStages_natAbs_le 7 10 baseRightVal 3 baseRightVal_rowL1 L L (packRight k Y) f.maxAbsRight
      (fun i _ => packRight_natAbs_le k f.maxAbsRight Y (fun a b => (hY a b).1) i) (le_refl _) idx
      (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)
  obtain ⟨y6, hy6, hy6s, hy6mod, hy6b0⟩ :=
    exec_phase6PointwiseMulCode hw y5 hy5s leftOut rightOut (3 ^ L * f.maxAbsLeft)
      (3 ^ L * f.maxAbsRight) hLeftB hRightB hBaW hBbW hProdW hy5_b0 hy5b2
  have hy6_modS := modifies_trans_sub hy5_modS hy6mod hsub.1
  have hy6_mt := hmt_pres hy6mod hmt_nb0 hy5_mt
  -- Phase 7: output Kronecker butterfly in-place on buf0
  obtain ⟨y7, hy7, hy7s, hy7mod, hy7b0⟩ :=
    exec_phase7OutButterflyCode hw y6 hy6s (fun t => leftOut t * rightOut t)
      (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight))
      (fun idx hidx => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hLeftB idx hidx) (hRightB idx hidx))
      hOutW hy6b0
  have hy7_modS := modifies_trans_sub hy6_modS hy7mod hsub.1
  have hy7_mt := hmt_pres hy7mod hmt_nb0 hy6_mt
  -- Phase 8: unpack Hamming shell to outPtr
  obtain ⟨y8, hy8, hy8mod, hy8out⟩ :=
    exec_phase8UnpackCode X Y y7 hw hn hd hdisjOut hy7s hy7_mt hy7b0
  -- Compose all 9 phases
  have htime_all :
      (18 * L + 32) +
      ((26 * (L + 1) * 10 ^ L + 32) +
      ((60 * (L + 1) * 10 ^ L + 20) +
      ((60 * (L + 1) * 10 ^ L + 20) +
      ((40 * (L + 1) * 10 ^ L + 20) +
      ((40 * (L + 1) * 10 ^ L + 20) +
      ((30 * 10 ^ L + 12) +
      ((26 * (L + 1) * 10 ^ L + 20) +
      (80 * (L + 1) * 10 ^ L + 20)))))))) ≤ rectButterflyTime f.n f.level := by
    unfold rectButterflyTime
    have hL10 : 18 * L ≤ 18 * (L + 1) * 10 ^ L := by
      have h1 : 18 * L ≤ 18 * (L + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ h10_pos)
    have h30 : 30 * 10 ^ L ≤ 30 * (L + 1) * 10 ^ L := by
      have h1 : 30 ≤ 30 * (L + 1) := by omega
      exact Nat.mul_le_mul_right _ h1
    set U := (L + 1) * 10 ^ L
    have hU : (10 * f.level + 1) * 10 ^ (10 * f.level) = U := rfl
    have hcoef : ∀ c : ℕ, c * (L + 1) * 10 ^ L = c * U := fun c => Nat.mul_assoc c (L + 1) (10 ^ L)
    rw [hcoef 26, hcoef 60, hcoef 40, hcoef 80]
    rw [show 1840 * (10 * f.level + 1) * 10 ^ (10 * f.level) = 1840 * U from hcoef 1840]
    rw [hcoef 18] at hL10
    rw [hcoef 30] at h30
    omega
  refine ⟨y8, ?_, hy8out, ?_⟩
  · unfold code
    exact (hy0.seq (hy1.seq (hy2.seq (hy3.seq (hy4.seq (hy5.seq (hy6.seq (hy7.seq hy8)))))))).mono
      htime_all
  · intro a ha
    have ha' := Finset.notMem_union.mp ha
    rw [hy8mod a ha'.1, hy7_modS a ha'.2]

/-! ### General-`N` `O(N ^ 2 * (log₂ N + 1) ^ 2)` bound and `ExecutesList` driver -/

/-- Existence of a tensor-power level covering any dimension `n`. -/
theorem rectLevelFor_exists (n : ℕ) : ∃ k : ℕ, n ≤ rectMMBlockSize k :=
  ⟨n, by
    calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (13 * n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ rectMMBlockSize n := two_pow_thirteen_mul_le_rectMMBlockSize n⟩

/-- Least tensor-power level `k` such that `n ≤ rectMMBlockSize k`. -/
@[expose] noncomputable def rectLevelFor (n : ℕ) : ℕ :=
  Nat.find (rectLevelFor_exists n)

theorem le_rectMMBlockSize_rectLevelFor (n : ℕ) : n ≤ rectMMBlockSize (rectLevelFor n) :=
  Nat.find_spec (rectLevelFor_exists n)

theorem rectLevelFor_le_log (n : ℕ) : rectLevelFor n ≤ Nat.log 2 n / 13 + 1 := by
  by_cases hn : n ≤ 1
  · have h0 : rectLevelFor n = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.find_min' (rectLevelFor_exists n) (by rw [rectMMBlockSize_zero]; omega)
    omega
  · have hpos : 1 ≤ rectLevelFor n := by
      by_contra h0
      have hle := le_rectMMBlockSize_rectLevelFor n
      rw [show rectLevelFor n = 0 by omega, rectMMBlockSize_zero] at hle
      omega
    set k0 := rectLevelFor n - 1
    have hk0_lt : rectMMBlockSize k0 < n :=
      Nat.lt_of_not_ge (Nat.find_min (rectLevelFor_exists n)
        (show k0 < Nat.find (rectLevelFor_exists n) by
          change k0 < rectLevelFor n; omega))
    have hlog : 13 * k0 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide)
        ((two_pow_thirteen_mul_le_rectMMBlockSize k0).trans hk0_lt.le)
    omega

theorem nthRoot_nine_add_one_le_four_pow_rectLevelFor {n : ℕ} (hn : 2 ≤ n) :
    Nat.nthRoot 9 n + 1 ≤ 4 ^ rectLevelFor n := by
  have hpos : 1 ≤ rectLevelFor n := by
    by_contra h0
    have hle := le_rectMMBlockSize_rectLevelFor n
    rw [show rectLevelFor n = 0 by omega, rectMMBlockSize_zero] at hle
    omega
  have hlt : n < (4 ^ rectLevelFor n) ^ 9 := by
    calc n ≤ rectMMBlockSize (rectLevelFor n) := le_rectMMBlockSize_rectLevelFor n
      _ < 4 ^ (9 * rectLevelFor n) := rectMMBlockSize_lt_four_pow hpos
      _ = (4 ^ rectLevelFor n) ^ 9 := by rw [← pow_mul, mul_comm]
  by_contra hge
  have hle : 4 ^ rectLevelFor n ≤ Nat.nthRoot 9 n := by omega
  have hpow : (4 ^ rectLevelFor n) ^ 9 ≤ (Nat.nthRoot 9 n) ^ 9 := Nat.pow_le_pow_left hle 9
  have hroot : (Nat.nthRoot 9 n) ^ 9 ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  omega

/-- Explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` instruction bound for `rectButterflyTime` at
`level = rectLevelFor n`. -/
theorem rectButterflyTime_le_n_sq_log_sq {n : ℕ} (hn : 1 ≤ n) :
    rectButterflyTime n (rectLevelFor n) ≤ 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
  unfold rectButterflyTime
  by_cases hn1 : n = 1
  · subst hn1
    have h0 : rectLevelFor 1 = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (rectLevelFor_exists 1) (by rw [rectMMBlockSize_zero]))
    rw [h0]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    set k := rectLevelFor n
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hle : n ≤ rectMMBlockSize k := le_rectMMBlockSize_rectLevelFor n
      rw [show k = 0 by omega, rectMMBlockSize_zero] at hle
      omega
    set k0 := k - 1
    have hk_eq : k = k0 + 1 := by omega
    have hk0_lt : rectMMBlockSize k0 < n :=
      Nat.lt_of_not_ge (Nat.find_min (rectLevelFor_exists n)
        (show k0 < Nat.find (rectLevelFor_exists n) by change k0 < k; omega))
    have hM_le : rectMMBlockSize k ≤ 2 * 10 ^ 5 * n := by
      rw [hk_eq]
      exact (rectMMBlockSize_succ_le k0).trans (Nat.mul_le_mul_left _ hk0_lt.le)
    have hk_le : k ≤ Nat.log 2 n + 1 :=
      (rectLevelFor_le_log n).trans (by omega)
    have h10k : 10 ^ (10 * k) ≤ (40 * k + 4) * (rectMMBlockSize k) ^ 2 :=
      ten_pow_le_rectMMBlockSize_sq k
    have hMsq : (rectMMBlockSize k) ^ 2 ≤ (2 * 10 ^ 5 * n) ^ 2 := Nat.pow_le_pow_left hM_le 2
    have h1 : 10 * k + 1 ≤ 11 * (Nat.log 2 n + 1) := by omega
    have h2 : 40 * k + 4 ≤ 44 * (Nat.log 2 n + 1) := by omega
    have hmain : 1840 * (10 * k + 1) * 10 ^ (10 * k) ≤
        1840 * (11 * (Nat.log 2 n + 1)) * ((44 * (Nat.log 2 n + 1)) * (2 * 10 ^ 5 * n) ^ 2) := by
      have hA := Nat.mul_le_mul (Nat.mul_le_mul_left 1840 h1) (h10k.trans (Nat.mul_le_mul h2 hMsq))
      exact hA
    have hlow : 64 * n ^ 2 + 256 ≤ 320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
      have hnsq : 1 ≤ n ^ 2 := by nlinarith
      have hlsq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
      have h1 : 320 * n ^ 2 ≤ 320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 :=
        Nat.le_mul_of_pos_right _ hlsq
      omega
    have hbig :
        1840 * (11 * (Nat.log 2 n + 1)) * ((44 * (Nat.log 2 n + 1)) * (2 * 10 ^ 5 * n) ^ 2) +
          320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 ≤
        4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
      have hcoef :
          1840 * 11 * 44 * (2 * 10 ^ 5) ^ 2 + 320 ≤ 4 * 10 ^ 16 := by decide
      calc 1840 * (11 * (Nat.log 2 n + 1)) * ((44 * (Nat.log 2 n + 1)) * (2 * 10 ^ 5 * n) ^ 2) +
            320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2
          = (1840 * 11 * 44 * (2 * 10 ^ 5) ^ 2 + 320) * (n ^ 2 * (Nat.log 2 n + 1) ^ 2) := by
              ring
        _ ≤ (4 * 10 ^ 16) * (n ^ 2 * (Nat.log 2 n + 1) ^ 2) := Nat.mul_le_mul_right _ hcoef
        _ = 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by ring
    omega

/-- Flat word input `[n, d, level, X₀₀, …, X_{n-1,d-1}, Y₀₀, …, Y_{d-1,n-1}]` for
`rectMMProgram`. -/
@[expose] def encodeRectMMInput (n d level : ℕ)
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) : List ℕ :=
  [n, d, level] ++
    (List.ofFn fun q : Fin (n * d) =>
      Signed.encode (X ⟨q.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ q.isLt)⟩
        ⟨q.val % d, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have hq : q.val < n * d := q.isLt
          have h0 : n * d = 0 := by rw [h, Nat.mul_zero]
          omega)⟩)) ++
    (List.ofFn fun q : Fin (d * n) =>
      Signed.encode (Y ⟨q.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm d n ▸ q.isLt)⟩
        ⟨q.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
          have hq : q.val < d * n := q.isLt
          have h0 : d * n = 0 := by rw [h, Nat.mul_zero]
          omega)⟩))

/-- Flat row-major signed word output `[encode (C₀₀), …, encode (C_{n-1,n-1})]`. -/
@[expose] def encodeRectMMOutput (n : ℕ) (C : Fin n → Fin n → ℤ) : List ℕ :=
  List.ofFn fun q : Fin (n * n) =>
    Signed.encode (C ⟨q.val / n, Nat.div_lt_of_lt_mul q.isLt⟩
      ⟨q.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by
        have hq : q.val < n * n := q.isLt
        have h0 : n * n = 0 := by rw [h, Nat.mul_zero]
        omega)⟩)

/-- Structured list-output driver wrapping `code`. -/
private def driverCode : Code Basis.standard 48 := ram[
  Internal.rT0 ← #1; rN ← *Internal.rT0;
  Internal.rT0 ← #2; rD ← *Internal.rT0;
  Internal.rT0 ← #3; rLevel ← *Internal.rT0;
  rLeftPtr ← #4;
  Internal.rTmp ← rN * rD;
  rRightPtr ← rLeftPtr + Internal.rTmp;
  Internal.rTmp2 ← rRightPtr + Internal.rTmp;
  Internal.rTmp3 ← rN * rN;
  *Internal.rTmp2 ← Internal.rTmp3;
  Internal.rT0 ← #1;
  rOutPtr ← Internal.rTmp2 + Internal.rT0;
  rScratchPtr ← rOutPtr + Internal.rTmp3;
  ⟪code⟫;
  Internal.rT0 ← #1;
  Internal.rTmp2 ← rOutPtr - Internal.rT0 ]

/-- Standalone deterministic, width-oblivious flat `Basis.standard` Word-RAM program computing
the full signed matrix product `X * Y` as a length-prefixed output list (`ExecutesList`). -/
def rectMMProgram : Program Basis.standard 48 :=
  driverCode.program Internal.rTmp2

theorem isRandFree_rectMMProgram : Program.IsRandFree rectMMProgram := by
  unfold rectMMProgram
  rw [Code.isRandFree_program]
  unfold driverCode
  simp only [Code.IsRandFree, true_and, and_true]
  exact isRandFree_code

theorem not_readsWidth_rectMMProgram : ¬rectMMProgram.ReadsWidth := by
  refine Code.not_readsWidth_program ?_ Internal.rTmp2
  unfold driverCode
  simp only [Code.ReadsWidth, Op.ReadsWidth, Op.bin, reduceCtorEq, false_or, or_false]
  exact not_readsWidth_code

/-- Canonical `RectCallFrame` allocated by `rectMMProgram` past its flat input list. -/
@[expose] def driverFrame (n d level maxAbsLeft maxAbsRight : ℕ) : RectCallFrame where
  n := n
  d := d
  level := level
  leftPtr := 4
  rightPtr := 4 + n * d
  outPtr := 5 + 2 * (n * d)
  scratchPtr := 5 + 2 * (n * d) + n * n
  maxAbsLeft := maxAbsLeft
  maxAbsRight := maxAbsRight

/-- End-to-end `ExecutesList` certificate for `rectMMProgram` on canonical `Cslib.WordRAM`. -/
theorem executesList_rectMMProgram {w n d level maxAbsLeft maxAbsRight : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hn : n ≤ rectMMBlockSize level) (hd : d ≤ 4 ^ level)
    (hX : ∀ i q, (X i q).natAbs ≤ maxAbsLeft) (hY : ∀ q j, (Y q j).natAbs ≤ maxAbsRight)
    (hw : rectButterflyWidth (driverFrame n d level maxAbsLeft maxAbsRight) ≤ w) :
    ∃ steps : ℕ,
      ExecutesList w rectMMProgram (.init (encodeRectMMInput n d level X Y))
        (encodeRectMMOutput n fun i j => ∑ q : Fin d, X i q * Y q j) steps ∧
      steps ≤ rectButterflyTime n level + 18 := by
  set f := driverFrame n d level maxAbsLeft maxAbsRight
  set inp := encodeRectMMInput n d level X Y
  have hnd_le : n * d ≤ rectButterflySpace n level := mat_nd_le_space hd
  have hnn_le : n * n ≤ rectButterflySpace n level := by
    unfold rectButterflySpace; have : n * n = n ^ 2 := (sq n).symm; omega
  have hfit_all := fun v (hv : v ≤ 16 * widthEnv f) => fits_of_le_widthEnv hw hv
  have hf1 : Fits w 1 := fits_const hw (by decide)
  have hf2 : Fits w 2 := fits_const hw (by decide)
  have hf3 : Fits w 3 := fits_const hw (by decide)
  have hf4 : Fits w 4 := fits_const hw (by decide)
  have hfnd : Fits w (n * d) := hfit_all _ (by unfold widthEnv f driverFrame; dsimp only; omega)
  have hfrp : Fits w (4 + n * d) := hfit_all _ (by unfold widthEnv f driverFrame; dsimp only; omega)
  have hfoh : Fits w (4 + n * d + n * d) := hfit_all _ (by
    unfold widthEnv f driverFrame; dsimp only; omega)
  have hfnn : Fits w (n * n) := hfit_all _ (by unfold widthEnv f driverFrame; dsimp only; omega)
  have hfop : Fits w (4 + n * d + n * d + 1) := hfit_all _ (by
    unfold widthEnv f driverFrame; dsimp only; omega)
  have hfsp : Fits w (4 + n * d + n * d + 1 + n * n) := hfit_all _ (by
    unfold widthEnv f driverFrame; dsimp only; omega)
  have hInit := Block.holdsList_init (r := 48) inp
  have hmem_at : ∀ (j : ℕ) (hj : j < inp.length),
      (Data.init inp : Data 48).mem (1 + j) = inp[j] := fun j hj => hInit.get j hj
  have hlen_inp : inp.length = 3 + n * d + d * n := by
    simp only [inp, encodeRectMMInput, List.length_append, List.length_cons, List.length_nil,
      List.length_ofFn]
  have hm1 : (Data.init inp : Data 48).mem 1 = n := by
    have h := hmem_at 0 (by rw [hlen_inp]; omega)
    simpa only [Nat.add_zero, inp, encodeRectMMInput, List.cons_append, List.nil_append,
      List.getElem_cons_zero] using h
  have hm2 : (Data.init inp : Data 48).mem 2 = d := by
    have h := hmem_at 1 (by rw [hlen_inp]; omega)
    simpa only [inp, encodeRectMMInput, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_cons_zero] using h
  have hm3 : (Data.init inp : Data 48).mem 3 = level := by
    have h := hmem_at 2 (by rw [hlen_inp]; omega)
    simpa only [inp, encodeRectMMInput, List.cons_append, List.nil_append,
      List.getElem_cons_succ, List.getElem_cons_zero] using h
  have hmX : ∀ (i : Fin n) (q : Fin d),
      (Data.init inp : Data 48).mem (4 + i.val * d + q.val) = Signed.encode (X i q) := by
    intro i q
    have hiq : i.val * d + q.val < n * d := by
      have h1 := Nat.mul_le_mul_right d i.isLt; linarith [q.isLt]
    have hidx : 3 + (i.val * d + q.val) < inp.length := by rw [hlen_inp]; omega
    have hget := hmem_at (3 + (i.val * d + q.val)) hidx
    have ha : 1 + (3 + (i.val * d + q.val)) = 4 + i.val * d + q.val := by omega
    rw [ha] at hget
    rw [hget]
    simp only [inp, encodeRectMMInput]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn]; omega),
      List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, show 3 + (i.val * d + q.val) - 3 =
      i.val * d + q.val by omega, List.getElem_ofFn]
    congr 1; congr 1
    · exact Fin.ext (rowMajor_div_mod q.isLt).1
    · exact Fin.ext (rowMajor_div_mod q.isLt).2
  have hmY : ∀ (q : Fin d) (j : Fin n),
      (Data.init inp : Data 48).mem (4 + n * d + q.val * n + j.val) = Signed.encode (Y q j) := by
    intro q j
    have hqj : q.val * n + j.val < d * n := by
      have h1 := Nat.mul_le_mul_right n q.isLt; linarith [j.isLt]
    have hidx : 3 + n * d + (q.val * n + j.val) < inp.length := by rw [hlen_inp]; omega
    have hget := hmem_at (3 + n * d + (q.val * n + j.val)) hidx
    have ha : 1 + (3 + n * d + (q.val * n + j.val)) = 4 + n * d + q.val * n + j.val := by omega
    rw [ha] at hget
    rw [hget]
    simp only [inp, encodeRectMMInput]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
      show 3 + n * d + (q.val * n + j.val) - (3 + n * d) = q.val * n + j.val by omega,
      List.getElem_ofFn]
    congr 1; congr 1
    · exact Fin.ext (rowMajor_div_mod j.isLt).1
    · exact Fin.ext (rowMajor_div_mod j.isLt).2
  have hrun : ∃ y, ExecWithin w driverCode (.init inp) y (rectButterflyTime n level + 17) ∧
      outputList y.mem (y.regs Internal.rTmp2) =
        encodeRectMMOutput n (fun i j => ∑ q : Fin d, X i q * Y q j) ∧
      Fits w (y.regs Internal.rTmp2 + (encodeRectMMOutput n
        (fun i j => ∑ q : Fin d, X i q * Y q j)).length) := by
    unfold driverCode
    refine (WP.seq ?_).exists_execWithin
    wram_exec [hf1, hf2, hf3, hf4, hm1, hm2, hm3, hfnd, hfrp, hfoh, hfnn, hfop, hfsp]
    have hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Block.mem_footprint, Block.Owns, f, driverFrame] at ha hb; omega
    have hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Block.mem_footprint, Block.Owns, f, driverFrame] at ha hb; omega
    have hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Block.mem_footprint, Block.Owns, f, driverFrame] at ha hb
      have : d * n = n * d := Nat.mul_comm d n; omega
    wram_call (exec_rectSignedButterfly f X Y _ hn hd hdisjOut hdisjLeft hdisjRight
      (fun i q => ⟨hX i q, by
        have hne : f.leftPtr + i.val * f.d + q.val ≠ 4 + n * d + n * d := by
          have h1 : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
          have h2 : (i.val + 1) * d = i.val * d + d := by ring
          have h3 : q.val < d := q.isLt
          dsimp only [f, driverFrame]
          omega
        wram_simp [hne]; exact hmX i q⟩)
      (fun q j => ⟨hY q j, by
        have hne : f.rightPtr + q.val * f.n + j.val ≠ 4 + n * d + n * d := by
          have h1 : (q.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n q.isLt
          have h2 : (q.val + 1) * n = q.val * n + n := by ring
          have h3 : d * n = n * d := Nat.mul_comm d n
          have h4 : j.val < n := j.isLt
          dsimp only [f, driverFrame]
          omega
        wram_simp [hne]; exact hmY q j⟩)
      hw ⟨by dsimp only [f, driverFrame]; wram_simp,
        by dsimp only [f, driverFrame]; wram_simp,
        by dsimp only [f, driverFrame]; wram_simp,
        by dsimp only [f, driverFrame]; wram_simp,
        by dsimp only [f, driverFrame]; wram_simp,
        by dsimp only [f, driverFrame]; wram_simp; omega,
        by dsimp only [f, driverFrame]; wram_simp; omega⟩)
      with z1 ⟨hz1out, hz1frame⟩
    have hz1OutPtr : z1.regs rOutPtr = 5 + 2 * (n * d) := by
      rw [ExecWithin.regs_eq ‹ExecWithin w code _ z1 (rectButterflyTime f.n f.level)›
        (preserves_code_args rOutPtr (by decide) (by decide))]
      wram_simp; omega
    have hfsub : Fits w (5 + 2 * (n * d) - 1) := hfit_all _ (by
      unfold widthEnv f driverFrame; dsimp only; omega)
    wram_exec [hf1, hz1OutPtr, hfsub]
    have hhdr_not : 4 + 2 * (n * d) ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint := by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, f, driverFrame]; omega
    have hhdr_eq : z1.mem (4 + 2 * (n * d)) = n * n := by
      rw [hz1frame _ hhdr_not]
      have heq : 4 + 2 * (n * d) = 4 + n * d + n * d := by omega
      rw [heq]; wram_simp
    refine ⟨by dsimp only [f, driverFrame]; omega, ?_, ?_⟩
    · rw [outputList_eq_iff]
      have hreg : ((z1.set Internal.rT0 1).set Internal.rTmp2 (5 + 2 * (n * d) - 1)).regs
          Internal.rTmp2 = 4 + 2 * (n * d) := by wram_simp; omega
      rw [hreg, Data.set_mem, Data.set_mem]
      refine ⟨by rw [hhdr_eq, encodeRectMMOutput, List.length_ofFn], fun q => ?_⟩
      change z1.mem (4 + 2 * (n * d) + 1 + q.val) =
        (encodeRectMMOutput n (fun i j => ∑ q : Fin d, X i q * Y q j))[q.val]
      have hq_lt : q.val < n * n := by
        simpa only [encodeRectMMOutput, List.length_ofFn] using q.isLt
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by
        have h0 : n * n = 0 := by rw [h, Nat.mul_zero]
        omega
      have hdiv_lt : q.val / n < n := Nat.div_lt_of_lt_mul hq_lt
      have hmod_lt : q.val % n < n := Nat.mod_lt _ hn_pos
      have haddr : 4 + 2 * (n * d) + 1 + q.val =
          f.outPtr + (q.val / n) * n + q.val % n := by
        dsimp only [f, driverFrame]
        have hdm := Nat.div_add_mod q.val n
        linarith
      rw [haddr]
      have hout_get :
          (encodeRectMMOutput n (fun i j => ∑ q : Fin d, X i q * Y q j))[q.val] =
            Signed.encode (∑ r : Fin d, X ⟨q.val / n, hdiv_lt⟩ r * Y r ⟨q.val % n, hmod_lt⟩) := by
        simp only [encodeRectMMOutput, List.getElem_ofFn]
      rw [hout_get]
      exact hz1out ⟨q.val / n, hdiv_lt⟩ ⟨q.val % n, hmod_lt⟩
    · have hreg : ((z1.set Internal.rT0 1).set Internal.rTmp2 (5 + 2 * (n * d) - 1)).regs
          Internal.rTmp2 = 4 + 2 * (n * d) := by wram_simp; omega
      rw [hreg, encodeRectMMOutput, List.length_ofFn]
      exact hfit_all _ (by unfold widthEnv f driverFrame; dsimp only; omega)
  obtain ⟨y, ⟨m, hm, hex⟩, hout, hfit⟩ := hrun
  exact ⟨m + 1, hout ▸ hex.executesList Internal.rTmp2 (by rwa [hout]), by omega⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
