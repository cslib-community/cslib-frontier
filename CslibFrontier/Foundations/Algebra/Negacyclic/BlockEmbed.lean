/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Negacyclic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# `Y = X^K` Block-Matrix Embedding for Negacyclic Rings

For any commutative ring `R` and natural numbers `K, d`, grouping a degree-`< K * d` polynomial
`a : Fin (K * d) → R` by residue classes modulo `K` (`a(X) = ∑_{r < K} X^r · A_r(Y)` with
`Y = X^K`, `Y^d = -1`) gives a linear equivalence
`blockSplitLinearEquiv K d S R : (Fin (K * d) → R) ≃ₗ[S] (Fin K → Negacyclic R d)`.
This bijection preserves arbitrary coordinatewise additive sums (`sum_blockSplit`, in particular
`ℓ₁` and squared `ℓ₂` norms) and converts degree-`K * d` negacyclic multiplication into the
`K × K` `Y`-anticirculant matrix-vector product `blockRotMatrix K d a *ᵥ blockSplit K d b` over
`Negacyclic R d`, with `blockRotMatrix` multiplicative (`blockRotMatrix_negacyclicMul`).

## Main definitions

* `Cslib.Negacyclic.negacyclicGenY`: monomial generator `Y` in `Negacyclic R d` (`-1` when `d = 1`,
  `X` when `d ≥ 2`).
* `Cslib.Negacyclic.blockSplit`, `Cslib.Negacyclic.blockUnsplit`,
  `Cslib.Negacyclic.blockSplitEquiv`, `Cslib.Negacyclic.blockSplitLinearEquiv`: residue-class
  bijection and linear equivalence between `Fin (K * d) → R` and `Fin K → Negacyclic R d`.
* `Cslib.Negacyclic.blockRotMatrix`: `K × K` `Y`-anticirculant block matrix over `Negacyclic R d`.

## Main results

* `Cslib.Negacyclic.mul_negacyclicGenY_coeffs`: coefficient shift law for left multiplication by
  `negacyclicGenY R d` for every `d : ℕ`.
* `Cslib.Negacyclic.sum_blockSplit`: `blockSplit` preserves arbitrary coordinatewise sums
  `∑ r, ∑ q, f ((blockSplit K d a r).coeffs q) = ∑ i, f (a i)`.
* `Cslib.Negacyclic.blockSplit_negacyclicMul`: exact `Y = X^K` block-matrix multiplication law.
* `Cslib.Negacyclic.blockRotMatrix_negacyclicMul`: multiplicativity of `blockRotMatrix`.
-/

public section

namespace Cslib.Negacyclic

open Cslib Finset
open scoped BigOperators Matrix

/-- Generator `Y` (the degree-`1` monomial, equal to `-1` when `d = 1` so `Y^d = -1` holds for all
`d ≥ 1`) in `Negacyclic R d`. -/
@[expose] def negacyclicGenY (R : Type*) [Ring R] (d : ℕ) : Negacyclic R d :=
  if d = 1 then
    -1
  else
    Negacyclic.ofCoeffs fun j : Fin d => if j.val = 1 then (1 : R) else 0

/-- Coefficient formula for left multiplication by `Y` in `Negacyclic R d` for any `d : ℕ`:
`(Y * p)_0 = -p_{d - 1}` and `(Y * p)_q = p_{q - 1}` for `q > 0`. -/
theorem mul_negacyclicGenY_coeffs {R : Type*} [CommRing R] {d : ℕ}
    (p : Negacyclic R d) (q : Fin d) :
    (negacyclicGenY R d * p).coeffs q =
      if q.val = 0 then -p.coeffs ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt q.isLt) Nat.zero_lt_one⟩
      else p.coeffs ⟨q.val - 1, by omega⟩ := by
  by_cases hd1 : d = 1
  · subst hd1
    have hq0 : q.val = 0 := by omega
    rw [negacyclicGenY, ite_eq_left rfl, neg_one_mul, Negacyclic.coeffs_neg, Pi.neg_apply,
      ite_eq_left hq0]
    exact congrArg (fun j => -p.coeffs j) (Fin.ext hq0)
  · have hd2 : 2 ≤ d := by
      have := q.isLt
      omega
    rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, rotMatrix_mulVec]
    change (∑ u : Fin d, rotMatrix p.coeffs q u * (negacyclicGenY R d).coeffs u) = _
    have hY : ∀ u : Fin d, (negacyclicGenY R d).coeffs u =
        if u = ⟨1, by omega⟩ then (1 : R) else 0 := fun u => by
      rw [negacyclicGenY, ite_eq_right hd1, Negacyclic.coeffs_ofCoeffs]
      by_cases hu : u.val = 1
      · rw [ite_eq_left hu, ite_eq_left (Fin.ext hu)]
      · rw [ite_eq_right hu, ite_eq_right (fun h => hu (congrArg Fin.val h))]
    simp_rw [hY, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rotMatrix, Matrix.of_apply]
    by_cases h0 : q.val = 0
    · rw [dite_eq_right (by omega : ¬ 1 ≤ q.val), ite_eq_left h0]
      exact congrArg (fun x => -p.coeffs x) (Fin.ext (by simp only [h0, add_zero]))
    · rw [dite_eq_left (by omega : 1 ≤ q.val), ite_eq_right h0]

/-- Residue-class decomposition `a(X) = ∑_{r < K} X^r · A_r(Y)` (`Y = X^K`) mapping
`Fin (K * d) → R` to `Fin K → Negacyclic R d`. -/
@[expose] def blockSplit (K d : ℕ) {R : Type*} (a : Fin (K * d) → R) : Fin K → Negacyclic R d :=
  fun r => Negacyclic.ofCoeffs fun q : Fin d =>
    a ⟨q.val * K + r.val, by nlinarith [q.isLt, r.isLt]⟩

/-- Inverse recombination `Fin K → Negacyclic R d` back to `Fin (K * d) → R`. -/
@[expose] def blockUnsplit (K d : ℕ) {R : Type*} (v : Fin K → Negacyclic R d) :
    Fin (K * d) → R :=
  fun i =>
    have hK : 0 < K := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt i.isLt)
    (v ⟨i.val % K, Nat.mod_lt _ hK⟩).coeffs ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩

/-- `blockUnsplit` is a left inverse to `blockSplit`. -/
@[simp] theorem blockUnsplit_blockSplit {K d : ℕ} {R : Type*} (a : Fin (K * d) → R) :
    blockUnsplit K d (blockSplit K d a) = a := by
  funext i
  simp only [blockUnsplit, blockSplit, Negacyclic.coeffs_ofCoeffs]
  congr 1
  apply Fin.ext
  have hdm := Nat.div_add_mod i.val K
  dsimp only
  nlinarith

/-- `blockSplit` is a left inverse to `blockUnsplit`. -/
@[simp] theorem blockSplit_blockUnsplit {K d : ℕ} {R : Type*} (v : Fin K → Negacyclic R d) :
    blockSplit K d (blockUnsplit K d v) = v := by
  funext r
  have hK : 0 < K := Nat.zero_lt_of_lt r.isLt
  apply Negacyclic.ext
  funext q
  simp only [blockSplit, blockUnsplit, Negacyclic.coeffs_ofCoeffs]
  have hr : (⟨(q.val * K + r.val) % K, Nat.mod_lt _ hK⟩ : Fin K) = r := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hq : (⟨(q.val * K + r.val) / K,
      Nat.div_lt_of_lt_mul (show q.val * K + r.val < K * d by nlinarith [q.isLt, r.isLt])⟩ :
      Fin d) = q := by
    apply Fin.ext
    dsimp only
    rw [mul_comm q.val K, Nat.mul_add_div hK, Nat.div_eq_of_lt r.isLt, add_zero]
  rw [hr, hq]

/-- Residue-class bijection `(Fin (K * d) → R) ≃ (Fin K → Negacyclic R d)`. -/
@[expose, simps] def blockSplitEquiv (K d : ℕ) (R : Type*) :
    (Fin (K * d) → R) ≃ (Fin K → Negacyclic R d) where
  toFun := blockSplit K d
  invFun := blockUnsplit K d
  left_inv := blockUnsplit_blockSplit
  right_inv := blockSplit_blockUnsplit

/-- Residue-class `S`-linear equivalence `(Fin (K * d) → R) ≃ₗ[S] (Fin K → Negacyclic R d)`. -/
@[expose, simps] def blockSplitLinearEquiv (K d : ℕ) (S R : Type*)
    [Semiring S] [AddCommGroup R] [Module S R] :
    (Fin (K * d) → R) ≃ₗ[S] (Fin K → Negacyclic R d) where
  toFun := blockSplit K d
  invFun := blockUnsplit K d
  map_add' _ _ := funext fun _ => Negacyclic.ext (funext fun _ => rfl)
  map_smul' _ _ := funext fun _ => Negacyclic.ext (funext fun _ => rfl)
  left_inv := blockUnsplit_blockSplit
  right_inv := blockSplit_blockUnsplit

private def blockIndexEquiv (K d : ℕ) : Fin K × Fin d ≃ Fin (K * d) :=
  ((Equiv.prodComm (Fin K) (Fin d)).trans finProdFinEquiv).trans (finCongr (mul_comm d K))

private theorem blockIndexEquiv_apply (K d : ℕ) (r : Fin K) (q : Fin d) :
    blockIndexEquiv K d (r, q) = ⟨q.val * K + r.val, by nlinarith [q.isLt, r.isLt]⟩ := by
  apply Fin.ext
  change r.val + K * q.val = q.val * K + r.val
  ring

/-- `blockSplit` preserves arbitrary coordinatewise sums (in particular `ℓ₁` and squared `ℓ₂`
norms). -/
theorem sum_blockSplit {K d : ℕ} {R M : Type*} [AddCommMonoid M] (f : R → M)
    (a : Fin (K * d) → R) :
    (∑ r : Fin K, ∑ q : Fin d, f ((blockSplit K d a r).coeffs q)) =
      ∑ i : Fin (K * d), f (a i) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (blockIndexEquiv K d) _ _ fun ⟨r, q⟩ => by
    rw [blockIndexEquiv_apply]
    rfl

/-- The `K × K` `Y`-anticirculant block matrix over `Negacyclic R d` representing multiplication by
`a : Fin (K * d) → R` in `R[X] / (X^{K d} + 1)` via `Y = X^K`. -/
@[expose] def blockRotMatrix (K d : ℕ) {R : Type*} [CommRing R]
    (a : Fin (K * d) → R) : Matrix (Fin K) (Fin K) (Negacyclic R d) :=
  Matrix.of fun t s =>
    if h : s.val ≤ t.val then
      blockSplit K d a ⟨t.val - s.val, by omega⟩
    else
      negacyclicGenY R d * blockSplit K d a ⟨K + t.val - s.val, by omega⟩

/-- **Main `Y = X^K` Block-Matrix Embedding Theorem**:
for any commutative ring `R`, `K d : ℕ`, and `a, b : Fin (K * d) → R`, degree-`K * d` negacyclic
multiplication `negacyclicMul a b` splits identically into the `K × K` block-negacyclic
matrix-vector product `blockRotMatrix K d a *ᵥ blockSplit K d b` over `Negacyclic R d`. -/
theorem blockSplit_negacyclicMul {K d : ℕ} {R : Type*} [CommRing R] (a b : Fin (K * d) → R) :
    blockSplit K d (negacyclicMul a b) =
      blockRotMatrix K d a *ᵥ blockSplit K d b := by
  funext t
  apply Negacyclic.ext
  funext q
  change (∑ j : Fin (K * d),
      rotMatrix a ⟨q.val * K + t.val, by nlinarith [q.isLt, t.isLt]⟩ j * b j) =
    (∑ s : Fin K, blockRotMatrix K d a t s * blockSplit K d b s).coeffs q
  rw [Negacyclic.coeffs_sum, Finset.sum_apply, ← (blockIndexEquiv K d).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Negacyclic.coeffs_mul, negacyclicMul, rotMatrix_mulVec]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [blockIndexEquiv_apply]
  refine congrArg (· * b _) ?_
  dsimp only [blockRotMatrix, Matrix.of_apply]
  by_cases hst : s.val ≤ t.val
  · rw [dite_eq_left hst]
    simp only [rotMatrix, Matrix.of_apply, blockSplit, Negacyclic.coeffs_ofCoeffs]
    by_cases huq : u.val ≤ q.val
    · rw [dite_eq_left (by nlinarith), dite_eq_left huq]
      refine congrArg a (Fin.ext ?_)
      zify [huq, hst, (by nlinarith : u.val * K + s.val ≤ q.val * K + t.val)]
      ring
    · rw [dite_eq_right (by nlinarith [t.isLt, s.isLt]), dite_eq_right huq]
      refine congrArg (fun j => -a j) (Fin.ext ?_)
      zify [hst, (by omega : u.val ≤ d + q.val),
        (by nlinarith [u.isLt, s.isLt] : u.val * K + s.val ≤ K * d + (q.val * K + t.val))]
      ring
  · rw [dite_eq_right hst]
    simp only [rotMatrix, Matrix.of_apply]
    by_cases huq : u.val < q.val
    · rw [dite_eq_left (by nlinarith [t.isLt, s.isLt]), dite_eq_left (le_of_lt huq),
        mul_negacyclicGenY_coeffs, ite_eq_right (by omega : ¬ q.val - u.val = 0)]
      simp only [blockSplit, Negacyclic.coeffs_ofCoeffs]
      refine congrArg a (Fin.ext ?_)
      zify [(by omega : 1 ≤ q.val - u.val), le_of_lt huq, (by omega : s.val ≤ K + t.val),
        (by nlinarith [t.isLt, s.isLt] : u.val * K + s.val ≤ q.val * K + t.val)]
      ring
    · rw [dite_eq_right (by nlinarith [t.isLt, s.isLt])]
      by_cases heq : u.val = q.val
      · rw [dite_eq_left (le_of_eq heq), mul_negacyclicGenY_coeffs,
          ite_eq_left (by omega : q.val - u.val = 0)]
        simp only [blockSplit, Negacyclic.coeffs_ofCoeffs]
        refine congrArg (fun j => -a j) (Fin.ext ?_)
        zify [(by omega : 1 ≤ d), (by omega : s.val ≤ K + t.val),
          (by nlinarith [u.isLt, s.isLt] : u.val * K + s.val ≤ K * d + (q.val * K + t.val))]
        rw [heq]
        ring
      · rw [dite_eq_right (by omega : ¬ u.val ≤ q.val), mul_negacyclicGenY_coeffs,
          ite_eq_right (by omega : ¬ d + q.val - u.val = 0)]
        simp only [blockSplit, Negacyclic.coeffs_ofCoeffs]
        refine congrArg (fun j => -a j) (Fin.ext ?_)
        zify [(by omega : 1 ≤ d + q.val - u.val), (by omega : u.val ≤ d + q.val),
          (by omega : s.val ≤ K + t.val),
          (by nlinarith [u.isLt, s.isLt] : u.val * K + s.val ≤ K * d + (q.val * K + t.val))]
        ring

/-- **Multiplicativity of `blockRotMatrix`**: the `Y`-anticirculant block matrix of
`negacyclicMul a b` is the matrix product `blockRotMatrix K d a * blockRotMatrix K d b`. -/
theorem blockRotMatrix_negacyclicMul {K d : ℕ} {R : Type*} [CommRing R] (a b : Fin (K * d) → R) :
    blockRotMatrix K d (negacyclicMul a b) = blockRotMatrix K d a * blockRotMatrix K d b := by
  classical
  have hmv : ∀ v : Fin K → Negacyclic R d,
      blockRotMatrix K d (negacyclicMul a b) *ᵥ v =
        (blockRotMatrix K d a * blockRotMatrix K d b) *ᵥ v := fun v => by
    rw [← Matrix.mulVec_mulVec, ← blockSplit_blockUnsplit v, ← blockSplit_negacyclicMul b,
      ← blockSplit_negacyclicMul a, ← blockSplit_negacyclicMul (negacyclicMul a b),
      negacyclicMul_assoc]
  refine Matrix.ext fun i j => ?_
  have h := congrFun (hmv (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

-- Concrete non-trivial `K = 2, d = 2` multiplication and `Y^2 = -1` wraparound witness over `ℤ`.
private example :
    let a : Fin (2 * 2) → ℤ := ![1, 2, 3, 4]
    let b : Fin (2 * 2) → ℤ := ![5, 6, 7, 8]
    blockSplit 2 2 (negacyclicMul a b) = blockRotMatrix 2 2 a *ᵥ blockSplit 2 2 b ∧
    (blockSplit 2 2 (negacyclicMul a b) 0).coeffs 0 ≠ 0 := by
  refine ⟨blockSplit_negacyclicMul _ _, ?_⟩
  decide

-- Concrete boundary `d = 1, K = 3` witness: `negacyclicGenY ℤ 1 = -1` and `blockRotMatrix 3 1`
-- reproduces degree-3 negacyclic multiplication on `Fin (3 * 1) → ℤ`.
private example :
    let a : Fin (3 * 1) → ℤ := ![1, 2, 3]
    let b : Fin (3 * 1) → ℤ := ![4, 5, 6]
    blockSplit 3 1 (negacyclicMul a b) = blockRotMatrix 3 1 a *ᵥ blockSplit 3 1 b ∧
    (blockRotMatrix 3 1 a * blockRotMatrix 3 1 b) 0 1 =
      blockRotMatrix 3 1 (negacyclicMul a b) 0 1 := by
  exact ⟨blockSplit_negacyclicMul _ _,
    (congrFun (congrFun (blockRotMatrix_negacyclicMul _ _) 0) 1).symm⟩

end Cslib.Negacyclic
