/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Char-`p` Lucas Hadamard-power rank, Alon perturbed-identity, and `I_N = A ⊕ B` splitting

Matrix rank bounds via Hadamard powers, Frobenius digit factorization, trace–Frobenius geometry,
and Boolean XOR-splittings of the identity matrix:

* Over any field `K`, entrywise `k`-th powers satisfy the symmetric-power rank bound
  `(M.map (· ^ k)).rank ≤ (M.rank + k - 1).choose k`, and in characteristic `p` this factors
  multiplicatively across the base-`p` digits of `k`.
* Applying the char-`p` digit-product bound at `k = p ^ f - 1` yields finite-field zero-diagonal,
  off-diagonal-nonzero dimension bounds `N ≤ C(r + p - 2, p - 1) ^ f + 1` (and `N ≤ r ^ f + 1`
  over `𝔽_{2^f}`), attained with equality at rank `2` and `N = |K| + 1` by the alternating
  bilinear form on `ℙ¹(K)`.
* Over `ℝ`, combining the trace–Frobenius inequality
  (`Cslib.Matrix.PartialTransposeCrossing.norm_trace_sq_le_rank_mul_frobSq`) with the
  Hadamard-power rank bound formalizes the perturbed-identity rank lower bound of N. Alon
  (*Perturbed identity matrices have high rank: proof and applications*, Combin. Probab. Comput.
  18 (2009), 3–15; exact paper locators unverified offline) on the explicit non-vacuous regime
  `64 ≤ N` and `1 / √N ≤ ε ≤ 1 / 8`, with explicit constant `1 / 384` (versus Alon's `ε ≤ 1 / 4`
  upper endpoint).
* For Boolean XOR-splittings `I_N = A ⊕ B` with at most `b₀` diagonal ones in `B` and row
  codegree at most `d`, every field `F` satisfies the sharp rank bound `N ≤ b₀ + (d + 2) * r ^ 2`
  without assuming symmetry, complemented by symmetric symplectic polar-space `W(2d - 1, 2 ^ m)`
  constructions with sublinear `ZMod 2`-rank at most `1 + (2 * d) ^ m`.

## Main results

* `Matrix.rank_hadamardPow_le_choose`: over any field `K`,
  `(M.map (· ^ k)).rank ≤ (M.rank + k - 1).choose k` for all `k : ℕ`.
* `Matrix.rank_hadamardPow_charP_le_prod_digits`: in characteristic `p`, the Hadamard-power rank
  factors across base-`p` digits of `k` for all `k : ℕ`.
* `Matrix.card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero` and
  `Matrix.card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo`: sharp finite-field
  zero-diagonal, off-diagonal-nonzero dimension bounds `N ≤ C(r + p - 2, p - 1) ^ f + 1` and
  `N ≤ r ^ f + 1` over `𝔽_{2^f}`.
* `Matrix.exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ`: exact `ℙ¹(K)` rank-`2` attainment
  of `N = |K| + 1` over every finite field `K`.
* `Matrix.alon_perturbed_identity_choose_ge` and `Matrix.alon_perturbed_identity_rank_gt`: Alon's
  perturbed-identity binomial and asymptotic rank lower bounds for `64 ≤ N`.
* `Matrix.identity_xor_codegree_card_le`: sharp all-field `I_N = A ⊕ B` codegree rank lower
  bound `N ≤ b₀ + (d + 2) * r ^ 2`.
* `Matrix.exists_symplectic_identity_xor_zmodTwo_rank_le`: symplectic `W(2d - 1, 2 ^ m)` Boolean
  XOR-splitting of `I_N` with `ZMod 2` rank at most `1 + (2 * d) ^ m`.
-/

public section

namespace Matrix

open Finset
open scoped BigOperators Matrix

/-! ### Section 1: Hadamard-power rank bounds and finite-field zero-diagonal laws -/

/-- Over any field, entrywise `k`-th powers satisfy
`(M.map (· ^ k)).rank ≤ (M.rank + k - 1).choose k`. -/
theorem rank_hadamardPow_le_choose {K α β : Type*} [Field K] [Finite β]
    (M : Matrix α β K) {k : ℕ} :
    (M.map fun x => x ^ k).rank ≤ (M.rank + k - 1).choose k := by
  classical
  obtain ⟨C, D, hM⟩ := Matrix.exists_eq_mul_rank M
  let r := M.rank
  let φ : (Fin k → Fin r) → Sym (Fin r) k :=
    fun f => ⟨Finset.univ.val.map f, by
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]⟩
  let u : Sym (Fin r) k → α → K := fun s i =>
    (#(univ.filter fun f : Fin k → Fin r => φ f = s) : K) * (s.val.map fun t => C i t).prod
  let v : Sym (Fin r) k → β → K := fun s j =>
    (s.val.map fun t => D t j).prod
  have hdecomp : M.map (fun x => x ^ k) =
      ∑ s : Sym (Fin r) k, Matrix.of fun i j => u s i * v s j := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply, hM, Matrix.mul_apply]
    rw [Fintype.sum_pow]
    have hterm : ∀ f : Fin k → Fin r,
        ∏ a : Fin k, (C i (f a) * D (f a) j) =
          ((φ f).val.map fun t => C i t).prod * ((φ f).val.map fun t => D t j).prod := by
      intro f
      rw [Finset.prod_mul_distrib]
      simp only [φ, Multiset.map_map, Finset.prod_eq_multiset_prod, Function.comp_def]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Sym (Fin r) k)))
      (g := φ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hconst : ∀ f ∈ univ.filter (fun f : Fin k → Fin r => φ f = s),
        ((φ f).val.map fun t => C i t).prod * ((φ f).val.map fun t => D t j).prod =
          (s.val.map fun t => C i t).prod * (s.val.map fun t => D t j).prod := by
      intro f hf
      rw [(Finset.mem_filter.mp hf).right]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [hdecomp]
  calc
    (∑ s : Sym (Fin r) k, Matrix.of fun i j => u s i * v s j).rank
      ≤ ∑ s : Sym (Fin r) k, (Matrix.of fun i j => u s i * v s j).rank :=
        Matrix.rank_finset_sum_le univ _
    _ ≤ ∑ _s : Sym (Fin r) k, 1 :=
        Finset.sum_le_sum fun s _ => Matrix.rank_outer_le_one (u s) (v s)
    _ = Fintype.card (Sym (Fin r) k) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = (r + k - 1).choose k := by
        rw [Sym.card_sym_eq_choose, Fintype.card_fin]

private theorem digits_pow_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ f : ℕ, Nat.digits p (p ^ f - 1) = List.replicate f (p - 1)
  | 0 => by simp only [pow_zero, Nat.sub_self, Nat.digits_zero, List.replicate_zero]
  | f + 1 => by
    have hpf : 1 ≤ p ^ f := Nat.one_le_pow f p (by omega)
    have hmul_pow : p ^ (f + 1) = p * p ^ f := by rw [pow_succ, mul_comm]
    have hge2 : 2 ≤ p ^ (f + 1) := by nlinarith
    have hpos : 0 < p ^ (f + 1) - 1 := by omega
    have heq : p ^ (f + 1) - 1 = (p - 1) + p * (p ^ f - 1) := by
      have hdist : p * (p ^ f - 1) = p * p ^ f - p := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : p ≤ p * p ^ f := Nat.le_mul_of_pos_right p (by omega)
      omega
    rw [Nat.digits_def' (by omega) hpos]
    have hmod : (p ^ (f + 1) - 1) % p = p - 1 := by
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (p ^ (f + 1) - 1) / p = p ^ f - 1 := by
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hmod, hdiv, digits_pow_sub_one hp f, List.replicate_succ]

/-- In characteristic `p`, the rank of the `k`-th Hadamard power is bounded by the product of
`(M.rank + d - 1).choose d` over the base-`p` digits `d` of `k` (for all `k : ℕ`). -/
theorem rank_hadamardPow_charP_le_prod_digits {K α β : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Finite α] [Finite β] (M : Matrix α β K) {k : ℕ} :
    (M.map fun x => x ^ k).rank ≤
      ((Nat.digits p k).map fun d => (M.rank + d - 1).choose d).prod := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hstrong : ∀ k : ℕ, 1 ≤ k → ∀ (A : Matrix α β K),
      (A.map fun x => x ^ k).rank ≤
        ((Nat.digits p k).map fun d => (A.rank + d - 1).choose d).prod := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk A
      rw [Nat.digits_def' (by omega) (by omega)]
      simp only [List.map_cons, List.prod_cons]
      set d := k % p
      set q := k / p
      have hkq : k = d + p * q := by
        rw [add_comm]
        exact (Nat.div_add_mod k p).symm
      by_cases hq : q = 0
      · have hkd : k = d := by rw [hkq, hq, mul_zero, add_zero]
        simp only [hq, Nat.digits_zero, List.map_nil, List.prod_nil, mul_one]
        rw [← hkd]
        exact rank_hadamardPow_le_choose A
      · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
        have hqlt : q < k := Nat.div_lt_self (by omega) (by omega)
        let Af : Matrix α β K := A.map (frobenius K p)
        have hAfrank : Af.rank = A.rank := Matrix.rank_map_of_field (frobenius K p) A
        have hih := ih q hqlt hq1 Af
        rw [hAfrank] at hih
        have hhad : A.map (fun x => x ^ k) =
            Matrix.of fun i j => (A.map fun x => x ^ d) i j * (Af.map fun x => x ^ q) i j := by
          ext i j
          simp only [Af, Matrix.map_apply, Matrix.of_apply, frobenius_def, ← pow_mul, hkq, pow_add]
        rw [hhad]
        exact (Cslib.ForMathlib.Matrix.rank_hadamard_le _ _).trans
          (Nat.mul_le_mul (rank_hadamardPow_le_choose A) hih)
  by_cases hk0 : k = 0
  · subst hk0
    simpa only [Nat.digits_zero, List.map_nil, List.prod_nil, Nat.choose_zero_right] using
      rank_hadamardPow_le_choose (k := 0) M
  · exact hstrong k (Nat.one_le_iff_ne_zero.mpr hk0) M

private theorem rank_allOnes_le_one (K : Type*) [Field K] (N : ℕ) :
    (Matrix.of fun (_ _ : Fin N) => (1 : K)).rank ≤ 1 := by
  have hJeq : (Matrix.of fun (_ _ : Fin N) => (1 : K)) =
      Matrix.of fun (_ _ : Fin N) => (1 : K) * (1 : K) := by
    ext i j; simp only [Matrix.of_apply, mul_one]
  rw [hJeq]
  exact Matrix.rank_outer_le_one (fun _ => (1 : K)) (fun _ => (1 : K))

/-- Any `N × N` matrix over a finite field `K` of cardinality `p ^ f` with zero diagonal and
nonzero off-diagonal entries satisfies `N ≤ ((M.rank + p - 2).choose (p - 1)) ^ f + 1`. -/
theorem card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero {K : Type*} [Field K] [Fintype K]
    {p f N : ℕ} [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ f)
    (M : Matrix (Fin N) (Fin N) K) (hdiag : ∀ i, M i i = 0) (hoff : ∀ i j, i ≠ j → M i j ≠ 0) :
    N ≤ ((M.rank + p - 2).choose (p - 1)) ^ f + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hf1 : 1 ≤ f := by
    by_contra hf0
    have hf' : f = 0 := by omega
    rw [hf', pow_zero] at hcard
    omega
  set k := p ^ f - 1
  have hk1 : 1 ≤ k := by
    have : p ≤ p ^ f := le_self_pow₀ (by omega) (by omega)
    omega
  let J : Matrix (Fin N) (Fin N) K := Matrix.of fun _ _ => (1 : K)
  have hJI : J - (1 : Matrix (Fin N) (Fin N) K) = M.map (fun x => x ^ k) := by
    ext i j
    simp only [J, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, sub_self, hdiag i, zero_pow (by omega : k ≠ 0)]
    · simp only [Matrix.one_apply_ne hij, sub_zero]
      have hpow := FiniteField.pow_card_sub_one_eq_one (M i j) (hoff i j hij)
      rw [hcard] at hpow
      exact hpow.symm
  have hNle : N ≤ (M.map fun x => x ^ k).rank + 1 := by
    have h1 : (1 : Matrix (Fin N) (Fin N) K) = J - (J - 1) := by abel
    have hr1 : (1 : Matrix (Fin N) (Fin N) K).rank = N := by
      rw [Matrix.rank_one, Fintype.card_fin]
    have hsub := Matrix.rank_sub_le J (J - (1 : Matrix (Fin N) (Fin N) K))
    rw [← h1, hr1, hJI] at hsub
    have hJ : J.rank ≤ 1 := rank_allOnes_le_one K N
    omega
  have hdig := rank_hadamardPow_charP_le_prod_digits (k := k) M
  rw [digits_pow_sub_one hp2 f, List.map_replicate, List.prod_replicate] at hdig
  have hsubeq : M.rank + (p - 1) - 1 = M.rank + p - 2 := by omega
  rw [hsubeq] at hdig
  omega

/-- Over a finite field `K` of cardinality `2 ^ f`, any `N × N` zero-diagonal, off-diagonal-nonzero
matrix satisfies `N ≤ M.rank ^ f + 1`. -/
theorem card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo {K : Type*} [Field K]
    [Fintype K] {f N : ℕ} (hcard : Fintype.card K = 2 ^ f)
    (M : Matrix (Fin N) (Fin N) K) (hdiag : ∀ i, M i i = 0) (hoff : ∀ i j, i ≠ j → M i j ≠ 0) :
    N ≤ M.rank ^ f + 1 := by
  have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hf1 : 1 ≤ f := by
    by_contra hf0
    have hf' : f = 0 := by omega
    rw [hf', pow_zero] at hcard
    omega
  have heven : Fintype.card K % 2 = 0 := by
    rw [hcard]
    have : 2 ∣ 2 ^ f := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd this
  have hrc : ringChar K = 2 := (FiniteField.even_card_iff_char_two).mpr heven
  have : CharP K 2 := hrc ▸ ringChar.charP K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero (p := 2) hcard M hdiag hoff
  have h21 : 2 - 1 = 1 := rfl
  simpa only [Nat.add_sub_cancel, h21, Nat.choose_one_right] using h

/-- Exact rank-`2` attainment via `ℙ¹(K)`: over every finite field `K`, there exists a
`(|K| + 1) × (|K| + 1)` matrix of rank `2` with zero diagonal and nonzero off-diagonal entries. -/
theorem exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ (K : Type*) [Field K] [Fintype K] :
    ∃ M : Matrix (Fin (Fintype.card K + 1)) (Fin (Fintype.card K + 1)) K,
      M.rank = 2 ∧ (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j ≠ 0) := by
  let q := Fintype.card K
  let e : Fin q ≃ K := (Fintype.equivFin K).symm
  let a : Fin (q + 1) → K := fun i => if i.val < q then 1 else 0
  let b : Fin (q + 1) → K := fun i => if h : i.val < q then e ⟨i.val, h⟩ else 1
  let M : Matrix (Fin (q + 1)) (Fin (q + 1)) K := Matrix.of fun i j => a i * b j - b i * a j
  refine ⟨M, ?_, ?_, ?_⟩
  · apply le_antisymm
    · let A : Matrix (Fin (q + 1)) (Fin 2) K :=
        Matrix.of fun i t => if t = 0 then a i else -b i
      let B : Matrix (Fin 2) (Fin (q + 1)) K :=
        Matrix.of fun t j => if t = 0 then b j else a j
      have hAB : M = A * B := by
        ext i j
        simp only [M, A, B, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      rw [hAB]
      exact (Matrix.rank_mul_le_left A B).trans
        ((Matrix.rank_le_card_width A).trans (by simp only [Fintype.card_fin, le_refl]))
    · have hqpos : 0 < q := Fintype.card_pos
      let idx : Fin 2 → Fin (q + 1) := ![⟨0, by omega⟩, ⟨q, by omega⟩]
      let S : Matrix (Fin 2) (Fin 2) K := M.submatrix idx idx
      have hSdet : S.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp only [S, M, idx, a, b, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hqpos, lt_irrefl, ↓reduceIte, ↓reduceDIte]
        ring_nf
        exact one_ne_zero
      have hSrk : S.rank = 2 := by
        have hmul := Matrix.rank_mul_eq_right_of_det_ne_zero S
          (1 : Matrix (Fin 2) (Fin 2) K) hSdet
        rw [Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at hmul
        exact hmul
      have hle : S.rank ≤ M.rank := Matrix.rank_submatrix_le M idx idx
      omega
  · intro i
    simp only [M, Matrix.of_apply]
    ring
  · intro i j hij
    simp only [M, a, b, Matrix.of_apply]
    by_cases hi : i.val < q <;> by_cases hj : j.val < q
    · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, one_mul, mul_one]
      intro hsub
      have heq : e ⟨j.val, hj⟩ = e ⟨i.val, hi⟩ := sub_eq_zero.mp hsub
      have hfin := e.injective heq
      have hval : j.val = i.val := congrArg (fun x : Fin q => x.val) hfin
      exact hij (Fin.ext hval.symm)
    · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, mul_one, mul_zero, sub_zero]
      exact one_ne_zero
    · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, zero_mul, one_mul, zero_sub, neg_ne_zero]
      exact one_ne_zero
    · exfalso
      have hi_eq : i.val = q := by have := i.isLt; omega
      have hj_eq : j.val = q := by have := j.isLt; omega
      exact hij (Fin.ext (hi_eq.trans hj_eq.symm))

/-! ### Section 2: Alon's perturbed-identity rank lower bounds -/

/-- Alon's polynomial-method binomial bound for real perturbed-identity matrices: if
`|M i i| ≥ 1/2`, `|M i j| ≤ ε` off-diagonal, and `(m - 1) * (2 * ε) ^ (2 * k) ≤ 1`, then
`m ≤ 2 * (M.rank + k - 1).choose k`. -/
theorem alon_perturbed_identity_choose_ge {N m k : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (M : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ}
    (hdiag : ∀ i, (1 : ℝ) / 2 ≤ |M i i|) (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε)
    (hbal : ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) ≤ 1) :
    m ≤ 2 * (M.rank + k - 1).choose k := by
  let emb : Fin m → Fin N := Fin.castLE hmN
  let A : Matrix (Fin m) (Fin m) ℝ := M.submatrix emb emb
  let A' : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => (A i i)⁻¹) * A
  have hArank : A'.rank ≤ M.rank :=
    (Matrix.rank_mul_le_right _ A).trans (Matrix.rank_submatrix_le M emb emb)
  have hAdiag_ne : ∀ i : Fin m, A i i ≠ 0 := by
    intro i
    have h := hdiag (emb i)
    intro h0
    have : (1 : ℝ) / 2 ≤ 0 := by
      have hA : A i i = M (emb i) (emb i) := rfl
      rw [← hA, h0, abs_zero] at h
      exact h
    linarith
  have hA'diag : ∀ i : Fin m, A' i i = 1 := by
    intro i
    simp only [A', Matrix.diagonal_mul]
    exact inv_mul_cancel₀ (hAdiag_ne i)
  have hA'off : ∀ i j : Fin m, i ≠ j → |A' i j| ≤ 2 * ε := by
    intro i j hij
    simp only [A', Matrix.diagonal_mul, abs_mul, abs_inv]
    have h1 : (1 : ℝ) / 2 ≤ |A i i| := hdiag (emb i)
    have h2 : |A i j| ≤ ε := hoff (emb i) (emb j) (fun h => hij (Fin.castLE_injective hmN h))
    have hinv : |A i i|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact mul_le_mul hinv h2 (abs_nonneg _) (by norm_num)
  let B : Matrix (Fin m) (Fin m) ℝ := A'.map fun x => x ^ k
  have hBtr : B.trace = (m : ℝ) := by
    rw [Matrix.trace]
    have h1 : ∀ i : Fin m, B i i = 1 := fun i => by
      simp only [B, Matrix.map_apply, hA'diag i, one_pow]
    simp only [Matrix.diag_apply, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hBfrob : ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 ≤ 2 * (m : ℝ) := by
    have hrow : ∀ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 ≤ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hbi : (B i i) ^ 2 = 1 := by
        simp only [B, Matrix.map_apply, hA'diag i, one_pow]
      rw [hbi]
      have hoff_sum : ∑ j ∈ univ.erase i, (B i j) ^ 2 ≤
          ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) := by
        calc
          ∑ j ∈ univ.erase i, (B i j) ^ 2
            ≤ ∑ _j ∈ univ.erase i, (2 * ε) ^ (2 * k) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hji : i ≠ j := (Finset.mem_erase.mp hj).left.symm
              simp only [B, Matrix.map_apply, ← pow_mul, mul_comm k 2]
              have hsq : (A' i j) ^ (2 * k) = |A' i j| ^ (2 * k) := by
                rw [pow_mul, pow_mul, sq_abs]
              rw [hsq]
              exact pow_le_pow_left₀ (abs_nonneg _) (hA'off i j hji) (2 * k)
          _ = ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    calc
      ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 ≤ ∑ _i : Fin m, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = 2 * (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have htf : (m : ℝ) ^ 2 ≤ (B.rank : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 := by
    simpa only [hBtr, Cslib.Matrix.PartialTransposeCrossing.frobSq, Real.norm_eq_abs, sq_abs]
      using Cslib.Matrix.PartialTransposeCrossing.norm_trace_sq_le_rank_mul_frobSq B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_2r : (m : ℝ) ≤ 2 * (B.rank : ℝ) := by
    have h1 : (m : ℝ) ^ 2 ≤ (B.rank : ℝ) * (2 * (m : ℝ)) :=
      htf.trans (mul_le_mul_of_nonneg_left hBfrob (Nat.cast_nonneg _))
    nlinarith
  have hm_le_nat : m ≤ 2 * B.rank := by exact_mod_cast hm_le_2r
  have hBrk : B.rank ≤ (M.rank + k - 1).choose k :=
    (rank_hadamardPow_le_choose A').trans (Nat.choose_le_choose k (by omega))
  omega

/-- Alon's perturbed-identity rank lower bound (non-vacuous across all `64 ≤ N`, where
`[1 / √N, 1 / 8]` is nonempty): `Real.log N / (384 * ε ^ 2 * Real.log (1 / ε)) < M.rank`. -/
theorem alon_perturbed_identity_rank_gt {N : ℕ} (hN : 64 ≤ N) (M : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε_lo : 1 / √(N : ℝ) ≤ ε) (hε_hi : ε ≤ 1 / 8)
    (hdiag : ∀ i, (1 : ℝ) / 2 ≤ |M i i|) (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε) :
    Real.log (N : ℝ) / (384 * ε ^ 2 * Real.log (1 / ε)) < (M.rank : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrtN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hinv_ge8 : (8 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos]; linarith
  have hinv2_ge4 : (4 : ℝ) ≤ 1 / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hlog2_pos : 0 < Real.log (1 / (2 * ε)) := Real.log_pos (by linarith)
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by linarith)
  have hlog2_lt : Real.log (1 / (2 * ε)) < Real.log (1 / ε) := by
    apply Real.log_lt_log (by positivity)
    rw [div_lt_div_iff₀ (by positivity) hεpos]
    linarith
  -- Step 1: `k = 1` lower bound gives `1 / (8 * ε ^ 2) < M.rank`.
  have hr_gt_inv : 1 / (8 * ε ^ 2) < (M.rank : ℝ) := by
    let m₁ : ℕ := ⌊1 / (4 * ε ^ 2)⌋₊ + 1
    have hεsq : 1 / (N : ℝ) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hε_lo 2
      rwa [div_pow, one_pow, Real.sq_sqrt hNpos.le] at hsq
    have h4ε : 1 / (4 * ε ^ 2) ≤ (N : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (1 : ℝ) ≤ ε ^ 2 * (N : ℝ) := (div_le_iff₀ hNpos).mp hεsq
      linarith
    have hm₁N : m₁ ≤ N := by
      have hfl : (⌊1 / (4 * ε ^ 2)⌋₊ : ℝ) ≤ (N : ℝ) / 4 :=
        (Nat.floor_le (by positivity)).trans h4ε
      have h4fl : (4 * ⌊1 / (4 * ε ^ 2)⌋₊ : ℕ) ≤ N := by
        have : ((4 * ⌊1 / (4 * ε ^ 2)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have hbal₁ : ((m₁ - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * 1) ≤ 1 := by
      have hsub : m₁ - 1 = ⌊1 / (4 * ε ^ 2)⌋₊ := by omega
      rw [hsub]
      have hfl : (⌊1 / (4 * ε ^ 2)⌋₊ : ℝ) ≤ 1 / (4 * ε ^ 2) := Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ (2 * ε) ^ (2 * 1))
      have heq : 1 / (4 * ε ^ 2) * (2 * ε) ^ (2 * 1) = 1 := by
        field_simp
        ring
      linarith
    have hch₁ := alon_perturbed_identity_choose_ge (by omega : 1 ≤ m₁) hm₁N M hdiag hoff hbal₁
    simp only [Nat.add_sub_cancel, Nat.choose_one_right] at hch₁
    have hm₁_gt : 1 / (4 * ε ^ 2) < (m₁ : ℝ) := by
      simp only [m₁, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hm₁_le : (m₁ : ℝ) ≤ 2 * (M.rank : ℝ) := by exact_mod_cast hch₁
    have h1 : 1 / (4 * ε ^ 2) < 2 * (M.rank : ℝ) := lt_of_lt_of_le hm₁_gt hm₁_le
    have h2 : 1 / (8 * ε ^ 2) = (1 / (4 * ε ^ 2)) / 2 := by ring
    linarith
  -- Step 2: Split on `Real.log N ≤ 48 * Real.log (1 / ε)`.
  by_cases hsmall : Real.log (N : ℝ) ≤ 48 * Real.log (1 / ε)
  · have hbound : Real.log (N : ℝ) / (384 * ε ^ 2 * Real.log (1 / ε)) ≤ 1 / (8 * ε ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hεpos]
    exact lt_of_le_of_lt hbound hr_gt_inv
  · push Not at hsmall
    by_contra hle
    push Not at hle
    let r := M.rank
    let L : ℝ := Real.log (N : ℝ) / (2 * Real.log (1 / (2 * ε)))
    have hL24 : 24 < L := by
      have h1 : 24 < Real.log (N : ℝ) / (2 * Real.log (1 / ε)) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have h2 : Real.log (N : ℝ) / (2 * Real.log (1 / ε)) < L := by
        apply div_lt_div_of_pos_left (Real.log_pos (by linarith)) (by positivity)
        linarith
      exact h1.trans h2
    let k : ℕ := ⌊L⌋₊
    have hk24 : 24 ≤ k := Nat.le_floor hL24.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_gt : (23 / 24 : ℝ) * L < (k : ℝ) := by
      have h1 : L - 1 < (k : ℝ) := Nat.sub_one_lt_floor L
      linarith
    have hk_gt_log : (23 / 48 : ℝ) * (Real.log (N : ℝ) / Real.log (1 / ε)) < (k : ℝ) := by
      have hL_gt : Real.log (N : ℝ) / (2 * Real.log (1 / ε)) < L :=
        div_lt_div_of_pos_left (Real.log_pos (by linarith)) (by positivity) (by linarith)
      have h1 : (23 / 24 : ℝ) * (Real.log (N : ℝ) / (2 * Real.log (1 / ε))) < (k : ℝ) :=
        (mul_lt_mul_of_pos_left hL_gt (by norm_num)).trans hk_gt
      have h2 : (23 / 48 : ℝ) * (Real.log (N : ℝ) / Real.log (1 / ε)) =
          (23 / 24 : ℝ) * (Real.log (N : ℝ) / (2 * Real.log (1 / ε))) := by ring
      linarith
    let X : ℝ := (1 / (2 * ε)) ^ (2 * k)
    have hXpos : 0 < X := by positivity
    have hXleN : X ≤ (N : ℝ) := by
      rw [← Real.log_le_log_iff hXpos hNpos]
      have hkL : (k : ℝ) ≤ L := Nat.floor_le (by linarith)
      have hmul : (k : ℝ) * (2 * Real.log (1 / (2 * ε))) ≤ Real.log (N : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hkL
      have hlogX : Real.log X = (k : ℝ) * (2 * Real.log (1 / (2 * ε))) := by
        simp only [X, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hlogX]
      exact hmul
    let m : ℕ := min N (⌊X⌋₊ + 1)
    have hm1 : 1 ≤ m := le_min (by omega) (by omega)
    have hmN : m ≤ N := min_le_left _ _
    have hbal : ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) ≤ 1 := by
      have hm_sub : m - 1 ≤ ⌊X⌋₊ := by
        have : m ≤ ⌊X⌋₊ + 1 := min_le_right _ _
        omega
      have hcast : ((m - 1 : ℕ) : ℝ) ≤ X :=
        (Nat.cast_le.mpr hm_sub).trans (Nat.floor_le hXpos.le)
      have hmul := mul_le_mul_of_nonneg_right hcast (by positivity : (0 : ℝ) ≤ (2 * ε) ^ (2 * k))
      have hXinv : X * (2 * ε) ^ (2 * k) = 1 := by
        simp only [X, ← mul_pow]
        have : 1 / (2 * ε) * (2 * ε) = 1 := by field_simp
        rw [this, one_pow]
      linarith
    have hXlem : X ≤ (m : ℝ) := by
      by_cases hcase : N ≤ ⌊X⌋₊ + 1
      · have hm_eq : m = N := min_eq_left hcase
        rw [hm_eq]
        exact hXleN
      · have hm_eq : m = ⌊X⌋₊ + 1 := min_eq_right (by omega)
        rw [hm_eq, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one X).le
    have hch := alon_perturbed_identity_choose_ge hm1 hmN M hdiag hoff hbal
    have hXle2ch : X ≤ 2 * (((r + k - 1).choose k : ℕ) : ℝ) :=
      hXlem.trans (by exact_mod_cast hch)
    -- Upper bound `((r + k - 1).choose k : ℝ) ≤ (1 / (15 * ε ^ 2)) ^ k`.
    have hr_lt_k : (r : ℝ) < (k : ℝ) / (184 * ε ^ 2) := by
      have h1 : (r : ℝ) ≤ (1 / (384 * ε ^ 2)) * (Real.log (N : ℝ) / Real.log (1 / ε)) := by
        have heq : Real.log (N : ℝ) / (384 * ε ^ 2 * Real.log (1 / ε)) =
            (1 / (384 * ε ^ 2)) * (Real.log (N : ℝ) / Real.log (1 / ε)) := by ring
        rwa [← heq]
      have h2 : Real.log (N : ℝ) / Real.log (1 / ε) < (48 / 23 : ℝ) * (k : ℝ) := by linarith
      have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 1 / (384 * ε ^ 2))
      have heq : 1 / (384 * ε ^ 2) * ((48 / 23 : ℝ) * (k : ℝ)) = (k : ℝ) / (184 * ε ^ 2) := by
        ring
      linarith
    have hk_le_eps : (k : ℝ) ≤ (k : ℝ) / (64 * ε ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h64 : 64 * ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hrk_lt : ((r + k - 1 : ℕ) : ℝ) < (k : ℝ) * (31 / (1472 * ε ^ 2)) := by
      have hle_sum : ((r + k - 1 : ℕ) : ℝ) ≤ (r : ℝ) + (k : ℝ) := by
        have : r + k - 1 ≤ r + k := by omega
        exact_mod_cast this
      have heq : (k : ℝ) / (184 * ε ^ 2) + (k : ℝ) / (64 * ε ^ 2) =
          (k : ℝ) * (31 / (1472 * ε ^ 2)) := by ring
      linarith
    have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hbase : Real.exp 1 * ((r + k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / (15 * ε ^ 2) := by
      rw [div_le_iff₀ hk_pos]
      have h1 : Real.exp 1 * ((r + k - 1 : ℕ) : ℝ) ≤
          3 * ((k : ℝ) * (31 / (1472 * ε ^ 2))) :=
        mul_le_mul hexp_lt3.le hrk_lt.le (Nat.cast_nonneg _) (by norm_num)
      have h2 : 3 * ((k : ℝ) * (31 / (1472 * ε ^ 2))) ≤ 1 / (15 * ε ^ 2) * (k : ℝ) := by
        have hcoeff : (93 : ℝ) / 1472 ≤ 1 / 15 := by norm_num
        have hscale := mul_le_mul_of_nonneg_right hcoeff
          (by positivity : (0 : ℝ) ≤ (k : ℝ) / ε ^ 2)
        have heq1 : 3 * ((k : ℝ) * (31 / (1472 * ε ^ 2))) =
            (93 / 1472 : ℝ) * ((k : ℝ) / ε ^ 2) := by ring
        have heq2 : 1 / (15 * ε ^ 2) * (k : ℝ) = (1 / 15 : ℝ) * ((k : ℝ) / ε ^ 2) := by ring
        linarith
      exact h1.trans h2
    have hch_ub : (((r + k - 1).choose k : ℕ) : ℝ) ≤ (1 / (15 * ε ^ 2)) ^ k :=
      (Nat.choose_le_exp_mul_div_pow (r + k - 1) k).trans
        (pow_le_pow_left₀ (by positivity) hbase k)
    have hX_eq : X = (1 / (4 * ε ^ 2)) ^ k := by
      simp only [X, pow_mul]
      congr 1
      ring
    have hfinal : (1 / (4 * ε ^ 2)) ^ k ≤ 2 * (1 / (15 * ε ^ 2)) ^ k := by
      rw [← hX_eq]
      exact hXle2ch.trans (mul_le_mul_of_nonneg_left hch_ub (by norm_num))
    have hmul15 := mul_le_mul_of_nonneg_right hfinal
      (by positivity : (0 : ℝ) ≤ (15 * ε ^ 2) ^ k)
    have hlhs : (1 / (4 * ε ^ 2)) ^ k * (15 * ε ^ 2) ^ k = (15 / 4 : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hrhs : 2 * (1 / (15 * ε ^ 2)) ^ k * (15 * ε ^ 2) ^ k = 2 := by
      rw [mul_assoc, ← mul_pow]
      have : 1 / (15 * ε ^ 2) * (15 * ε ^ 2) = 1 := by field_simp
      rw [this, one_pow, mul_one]
    rw [hlhs, hrhs] at hmul15
    have hpow_ge : (15 / 4 : ℝ) ≤ (15 / 4 : ℝ) ^ k :=
      le_self_pow₀ (by norm_num) (by omega)
    linarith

/-! ### Section 3: All-field `I_N = A ⊕ B` codegree bounds and symplectic `W(2d - 1, 2^m)` -/

private theorem card_le_add_two_of_subset_pair_union {α : Type*} [DecidableEq α]
    {S T : Finset α} {a b : α} {d : ℕ} (hsub : S ⊆ {a, b} ∪ T) (hT : #T ≤ d) : #S ≤ d + 2 := by
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le {a, b} T
  have h3 : #({a, b} : Finset α) ≤ 2 := Finset.card_le_two
  omega

/-- All-field rank lower bound for Boolean XOR-splittings `I_N = A ⊕ B` with at most `b₀` diagonal
ones in `B` and row codegree at most `d`: `N ≤ b₀ + (d + 2) * r ^ 2`. -/
theorem identity_xor_codegree_card_le (F : Type*) [Field F] {N b₀ d : ℕ}
    (A B : Matrix (Fin N) (Fin N) Bool)
    (hx : ∀ i j, xor (A i j) (B i j) = decide (i = j))
    (hdiag : #(univ.filter fun i : Fin N => B i i = true) ≤ b₀)
    (hcodeg : ∀ i j, i ≠ j → #(univ.filter fun c : Fin N => B i c = true ∧ B j c = true) ≤ d) :
    let r := (A.map fun b => if b then (1 : F) else 0).rank
    N ≤ b₀ + (d + 2) * r ^ 2 := by
  classical
  let AF : Matrix (Fin N) (Fin N) F := A.map fun b => if b then (1 : F) else 0
  let r := AF.rank
  change N ≤ b₀ + (d + 2) * r ^ 2
  let S : Finset (Fin N) := univ.filter fun i : Fin N => B i i = false
  have hNS : N ≤ b₀ + #S := by
    have hpart : #S + #(univ.filter fun i : Fin N => B i i = true) = N := by
      have h1 : ∀ i : Fin N, B i i = false ↔ ¬ (B i i = true) := by
        intro i; cases B i i <;> decide
      have hSeq : S = univ.filter (fun i : Fin N => ¬ (B i i = true)) := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h1]
      rw [hSeq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fin]
    omega
  have hdiagA : ∀ i ∈ S, AF i i = 1 := by
    intro i hi
    have hBi : B i i = false := (Finset.mem_filter.mp hi).right
    have hxi := hx i i
    rw [hBi] at hxi
    have hAi : A i i = true := by
      cases h : A i i
      · simp only [h, Bool.false_xor, decide_true, Bool.false_eq_true] at hxi
      · rfl
    simp only [AF, Matrix.map_apply, hAi, ↓reduceIte]
  have hoffAB : ∀ i j : Fin N, i ≠ j → A i j = B i j := by
    intro i j hij
    have hxij := hx i j
    simp only [hij, decide_false] at hxij
    cases hA : A i j <;> cases hB : B i j
    · rfl
    · rw [hA, hB] at hxij; exact absurd hxij (by decide)
    · rw [hA, hB] at hxij; exact absurd hxij (by decide)
    · rfl
  have hAF_eq_one : ∀ i j : Fin N, AF i j ≠ 0 → AF i j = 1 := by
    intro i j hne
    simp only [AF, Matrix.map_apply] at hne ⊢
    cases hA : A i j
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hne
    · simp only [↓reduceIte]
  have hAF_off_B : ∀ i j : Fin N, i ≠ j → AF i j ≠ 0 → B i j = true := by
    intro i j hij hne
    rw [← hoffAB i j hij]
    simp only [AF, Matrix.map_apply] at hne
    cases hA : A i j
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hne
    · rfl
  -- Pick a subset `I ⊆ S` whose rows form a basis of `span {AF i | i ∈ S}`.
  have hexistsI : ∃ I : Finset (Fin N), I ⊆ S ∧ #I ≤ r ∧
      ∀ c ∈ S, AF c ∈ Submodule.span F ((fun i => AF i) '' (I : Set (Fin N))) := by
    obtain ⟨t, htSub, htBasis⟩ :=
      exists_linearIndependent F ((fun i => AF i) '' (S : Set (Fin N)))
    have htFin : t.Finite := (S.finite_toSet.image _).subset htSub
    let tFinset : Finset (Fin N → F) := htFin.toFinset
    have hpick : ∀ v ∈ tFinset, ∃ i ∈ S, AF i = v := by
      intro v hv
      have : v ∈ (fun i => AF i) '' (S : Set (Fin N)) := htSub (htFin.mem_toFinset.mp hv)
      simpa only [Set.mem_image, Finset.mem_coe] using this
    choose f hfS hfEq using hpick
    let I : Finset (Fin N) := tFinset.attach.image fun v => f v.val v.property
    have hIS : I ⊆ S := by
      intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      exact hfS v.val v.property
    have hImg : (fun i => AF i) '' (I : Set (Fin N)) = t := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
        dsimp only
        rw [hfEq w.val w.property]
        exact htFin.mem_toFinset.mp w.property
      · intro hv
        have hw : v ∈ tFinset := htFin.mem_toFinset.mpr hv
        refine ⟨f v hw, ?_, hfEq v hw⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨v, hw⟩, Finset.mem_attach _ _, rfl⟩)
    have hcardI : #I ≤ #tFinset := Finset.card_image_le.trans (by rw [Finset.card_attach])
    have ht_le_r : #tFinset ≤ r := by
      have hrow_rk : Module.finrank F (Submodule.span F (Set.range AF)) = r := by
        have htr := Matrix.rank_transpose AF
        have hcol : Set.range AFᵀ.col = Set.range AF := by
          ext v
          simp only [Set.mem_range, Matrix.col_transpose]
          rfl
        rw [← hcol]
        exact (AFᵀ.finrank_span_range_col).trans htr
      have hsub_span : Submodule.span F t ≤ Submodule.span F (Set.range AF) := by
        refine Submodule.span_mono fun v hv => ?_
        obtain ⟨i, _, rfl⟩ := htSub hv
        exact ⟨i, rfl⟩
      have : Fintype t := htFin.fintype
      have hcard_t : #tFinset = Module.finrank F (Submodule.span F t) := by
        have hli := finrank_span_eq_card htBasis.right
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hli
        rw [hli, Set.Finite.card_toFinset]
      rw [hcard_t, ← hrow_rk]
      exact Submodule.finrank_mono hsub_span
    refine ⟨I, hIS, hcardI.trans ht_le_r, fun c hc => ?_⟩
    rw [hImg, htBasis.left]
    exact Submodule.subset_span ⟨c, Finset.mem_coe.mpr hc, rfl⟩
  obtain ⟨I, _, hIr, hIspan⟩ := hexistsI
  -- Express every `AF c` (`c ∈ S`) as a linear combination of `{AF u | u ∈ I}`.
  have hlincomb : ∀ c ∈ S, ∃ lam : Fin N → F, ∀ j : Fin N, AF c j = ∑ u ∈ I, lam u * AF u j := by
    intro c hc
    have hmem := hIspan c hc
    rw [Set.image_eq_range, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨g, hg⟩ := hmem
    refine ⟨fun u => if hu : u ∈ I then g ⟨u, hu⟩ else 0, fun j => ?_⟩
    have hgj : (∑ x : I, g x • AF x.val) = AF c := by
      rw [← hg]
      symm
      exact Finsupp.sum_fintype g (fun (x : I) (a : F) => a • AF x.val) (fun _ => zero_smul _ _)
    rw [← congrFun hgj j, Finset.sum_apply]
    have hsum : (∑ x : I, (g x • AF x.val) j) =
        ∑ u ∈ I, (if hu : u ∈ I then g ⟨u, hu⟩ else 0) * AF u j := by
      rw [← Finset.sum_coe_sort I (fun u => (if hu : u ∈ I then g ⟨u, hu⟩ else 0) * AF u j)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, x.property, ↓reduceDIte]
      rfl
    exact hsum
  -- Overlap set for two distinct rows `u, v ∈ I`: at most `d + 2` columns in `S`.
  let O : Fin N → Fin N → Finset (Fin N) := fun u v =>
    S.filter fun c => AF u c ≠ 0 ∧ AF v c ≠ 0
  have hO_card : ∀ u v : Fin N, u ≠ v → #(O u v) ≤ d + 2 := by
    intro u v huv
    have hsub : O u v ⊆ {u, v} ∪ univ.filter fun c : Fin N => B u c = true ∧ B v c = true := by
      intro c hc
      obtain ⟨_, huc, hvc⟩ := Finset.mem_filter.mp hc
      by_cases hcu : c = u
      · exact Finset.mem_union_left _ (by simp only [hcu, Finset.mem_insert, true_or])
      · by_cases hcv : c = v
        · exact Finset.mem_union_left _ (by simp only [hcv, Finset.mem_insert, Finset.mem_singleton,
            or_true])
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, ?_⟩)
          · exact hAF_off_B u c (Ne.symm hcu) huc
          · exact hAF_off_B v c (Ne.symm hcv) hvc
    exact card_le_add_two_of_subset_pair_union hsub (hcodeg u v huv)
  -- Private-support set `P u` for `u ∈ I`: forms a clique in `B`, so `#(P u) ≤ d + 2`.
  let P : Fin N → Finset (Fin N) := fun u =>
    S.filter fun c => AF u c ≠ 0 ∧ ∀ v ∈ I, v ≠ u → AF v c = 0
  have hP_card : ∀ u ∈ I, #(P u) ≤ d + 2 := by
    intro u hu
    by_cases hle1 : #(P u) ≤ 1
    · omega
    · have hgt1 : 1 < #(P u) := by omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hgt1
      have hBedge : ∀ c ∈ P u, ∀ c' ∈ P u, c ≠ c' → B c c' = true := by
        intro c hc c' hc' hcc'
        obtain ⟨hcS, hcu_ne, hcv_zero⟩ := Finset.mem_filter.mp hc
        obtain ⟨_, hc'u_ne, hc'v_zero⟩ := Finset.mem_filter.mp hc'
        obtain ⟨lam, hlam⟩ := hlincomb c hcS
        have hlam_u : lam u = 1 := by
          have hc_diag := hlam c
          rw [hdiagA c hcS] at hc_diag
          have hsum_c : ∑ v ∈ I, lam v * AF v c = lam u * AF u c := by
            rw [Finset.sum_eq_single u]
            · intro v hv hvu; rw [hcv_zero v hv hvu, mul_zero]
            · intro hnu; exact absurd hu hnu
          rw [hsum_c, hAF_eq_one u c hcu_ne, mul_one] at hc_diag
          exact hc_diag.symm
        have hAFcc' : AF c c' = 1 := by
          rw [hlam c']
          have hsum_c' : ∑ v ∈ I, lam v * AF v c' = lam u * AF u c' := by
            rw [Finset.sum_eq_single u]
            · intro v hv hvu; rw [hc'v_zero v hv hvu, mul_zero]
            · intro hnu; exact absurd hu hnu
          rw [hsum_c', hlam_u, hAF_eq_one u c' hc'u_ne, mul_one]
        exact hAF_off_B c c' hcc' (by rw [hAFcc']; exact one_ne_zero)
      have hsub : P u ⊆ {c₁, c₂} ∪
          univ.filter fun c : Fin N => B c₁ c = true ∧ B c₂ c = true := by
        intro c hc
        by_cases h1 : c = c₁
        · exact Finset.mem_union_left _ (by simp only [h1, Finset.mem_insert, true_or])
        · by_cases h2 : c = c₂
          · exact Finset.mem_union_left _ (by simp only [h2, Finset.mem_insert,
              Finset.mem_singleton, or_true])
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, ?_⟩)
            · exact hBedge c₁ hc₁ c hc (Ne.symm h1)
            · exact hBedge c₂ hc₂ c hc (Ne.symm h2)
      exact card_le_add_two_of_subset_pair_union hsub (hcodeg c₁ c₂ hne)
  -- Every `c ∈ S` lies either in `P u` for some `u ∈ I` or in `O u v` for `u < v` in `I`.
  let pairs : Finset (Fin N × Fin N) := (I ×ˢ I).filter fun p => p.fst < p.snd
  have hcover : S ⊆ I.biUnion P ∪ pairs.biUnion (fun p => O p.fst p.snd) := by
    intro c hc
    obtain ⟨lam, hlam⟩ := hlincomb c hc
    have hex : ∃ u ∈ I, AF u c ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : AF c c = 0 := by
        rw [hlam c]
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [hall u hu, mul_zero]
      rw [hdiagA c hc] at h0
      exact one_ne_zero h0
    obtain ⟨u, hu, huc⟩ := hex
    by_cases huniq : ∀ v ∈ I, v ≠ u → AF v c = 0
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_filter.mpr ⟨hc, huc, huniq⟩⟩)
    · push Not at huniq
      obtain ⟨v, hv, hvu, hvc⟩ := huniq
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      rcases lt_or_gt_of_ne hvu with hlt | hgt
      · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hlt⟩,
          Finset.mem_filter.mpr ⟨hc, hvc, huc⟩⟩
      · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hgt⟩,
          Finset.mem_filter.mpr ⟨hc, huc, hvc⟩⟩
  have hpairs_card : #I + #pairs * 2 ≤ #I * #I := by
    let diagI : Finset (Fin N × Fin N) := I.image fun u => (u, u)
    let swapPairs : Finset (Fin N × Fin N) := (I ×ˢ I).filter fun p => p.snd < p.fst
    have hdisj1 : Disjoint pairs swapPairs := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hdisj2 : Disjoint diagI (pairs ∪ swapPairs) := by
      rw [Finset.disjoint_left]
      intro p hp hps
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_union.mp hps with h1 | h2
      · exact lt_irrefl u (Finset.mem_filter.mp h1).right
      · exact lt_irrefl u (Finset.mem_filter.mp h2).right
    have hcard_diag : #diagI = #I :=
      Finset.card_image_of_injective I (fun _ _ h => (Prod.mk.injEq ..).mp h |>.left)
    have hcard_swap : #swapPairs = #pairs := by
      refine Finset.card_bij (fun p _ => (p.snd, p.fst)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpm_in, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm_in
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩
      · intro p₁ _ p₂ _ heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.right heq.left
      · intro q hq
        obtain ⟨hqm_in, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqm_in
        exact ⟨(q.snd, q.fst), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hlt⟩,
          by cases q; rfl⟩
    have hdiag_sub : diagI ⊆ I ×ˢ I := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨hu, hu⟩
    have hunion : diagI ∪ (pairs ∪ swapPairs) ⊆ I ×ˢ I :=
      Finset.union_subset hdiag_sub
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      hcard_diag, hcard_swap, Finset.card_product] at hle
    omega
  have hS_le : #S ≤ (d + 2) * r ^ 2 := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 : #(I.biUnion P) ≤ #I * (d + 2) :=
      (Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun u hu => hP_card u hu).trans_eq (by
          rw [Finset.sum_const, smul_eq_mul]))
    have h3 : #(pairs.biUnion fun p => O p.fst p.snd) ≤ #pairs * (d + 2) :=
      (Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun p hp =>
          hO_card p.fst p.snd (ne_of_lt (Finset.mem_filter.mp hp).right)).trans_eq (by
          rw [Finset.sum_const, smul_eq_mul]))
    have hquad : #I + #pairs ≤ r ^ 2 := by
      have hsq : #I * #I ≤ r ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hIr hIr
      have hself : #I ≤ #I * #I := Nat.le_mul_self #I
      omega
    have hcomb : (#I + #pairs) * (d + 2) ≤ (d + 2) * r ^ 2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (d + 2) hquad
    nlinarith
  omega

private def sympPartner {d : ℕ} (t : Fin (2 * d)) : Fin (2 * d) :=
  if h : t.val % 2 = 0 then ⟨t.val + 1, by omega⟩ else ⟨t.val - 1, by omega⟩

private theorem sympPartner_invol {d : ℕ} (t : Fin (2 * d)) :
    sympPartner (sympPartner t) = t := by
  unfold sympPartner
  split_ifs with h1 h2 h3
  · dsimp only at h2; omega
  · ext; dsimp only; omega
  · ext; dsimp only; omega
  · dsimp only at h3; omega

private def sympForm {E : Type*} [Field E] {d : ℕ} (x y : Fin (2 * d) → E) : E :=
  ∑ t : Fin (2 * d), x t * y (sympPartner t)

private theorem sympForm_symm {E : Type*} [Field E] {d : ℕ} (x y : Fin (2 * d) → E) :
    sympForm x y = sympForm y x := by
  unfold sympForm
  let e : Fin (2 * d) ≃ Fin (2 * d) :=
    ⟨sympPartner, sympPartner, sympPartner_invol, sympPartner_invol⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [e, Equiv.coe_fn_mk, sympPartner_invol, mul_comm]

private theorem sympForm_self_eq_zero {E : Type*} [Field E] [CharP E 2] {d : ℕ}
    (x : Fin (2 * d) → E) : sympForm x x = 0 := by
  unfold sympForm
  let e : Fin d × Fin 2 ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.fst.val + p.snd.val, by
        have := p.fst.isLt; have := p.snd.isLt; omega⟩
      invFun := fun t => (⟨t.val / 2, by have := t.isLt; omega⟩, ⟨t.val % 2, by omega⟩)
      left_inv := fun p => by
        cases p with | mk k b =>
        have hk := k.isLt; have hb := b.isLt
        ext <;> dsimp only <;> omega
      right_inv := fun t => by ext; dsimp only; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Fin.sum_univ_two]
  have h0 : sympPartner (e (k, 0)) = e (k, 1) := by
    have hk := k.isLt
    ext
    simp only [e, sympPartner, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one]
    split_ifs with h
    · rfl
    · omega
  have h1 : sympPartner (e (k, 1)) = e (k, 0) := by
    rw [← h0, sympPartner_invol]
  rw [h0, h1, mul_comm (x (e (k, 1))) (x (e (k, 0)))]
  exact CharTwo.add_self_eq_zero _

private theorem sympForm_single_one {E : Type*} [Field E] {d : ℕ}
    (x : Fin (2 * d) → E) (t : Fin (2 * d)) :
    sympForm x (Pi.single (sympPartner t) 1) = x t := by
  unfold sympForm
  rw [Finset.sum_eq_single t]
  · simp only [Pi.single_eq_same, mul_one]
  · intro s _ hst
    have hne : sympPartner s ≠ sympPartner t := fun h => hst (by
      have := congrArg sympPartner h
      simpa only [sympPartner_invol] using this)
    simp only [Pi.single_eq_of_ne hne, mul_zero]
  · intro ht; exact absurd (Finset.mem_univ t) ht

private def IsMonicVec {E : Type*} [Field E] {n : ℕ} (v : Fin n → E) : Prop :=
  ∃ i : Fin n, v i = 1 ∧ ∀ j : Fin n, j < i → v j = 0

private theorem isMonicVec_ne_zero {E : Type*} [Field E] {n : ℕ} {v : Fin n → E}
    (hv : IsMonicVec v) : v ≠ 0 := by
  obtain ⟨i, hi, _⟩ := hv
  intro h0
  rw [h0] at hi
  exact zero_ne_one hi

private theorem isMonicVec_smul_eq {E : Type*} [Field E] {n : ℕ} {u v : Fin n → E}
    (hu : IsMonicVec u) (hv : IsMonicVec v) {c : E} (hc : c ≠ 0) (heq : c • u = v) :
    c = 1 ∧ u = v := by
  obtain ⟨i, hi1, hi0⟩ := hu
  obtain ⟨j, hj1, hj0⟩ := hv
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := congrFun heq i
      simp only [Pi.smul_apply, smul_eq_mul, hi1, mul_one, hj0 i hlt] at h1
      exact absurd h1 hc
    · rfl
    · have h1 := congrFun heq j
      simp only [Pi.smul_apply, smul_eq_mul, hi0 j hgt, mul_zero, hj1] at h1
      exact absurd h1 zero_ne_one
  subst hij
  have h1 := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul, hi1, mul_one, hj1] at h1
  refine ⟨h1, ?_⟩
  rw [h1, one_smul] at heq
  exact heq

private theorem isMonicVec_linear_dep_eq {E : Type*} [Field E] {n : ℕ} {u v : Fin n → E}
    (hu : IsMonicVec u) (hv : IsMonicVec v) {a b : E} (ha : a ≠ 0) (h0 : a • u + b • v = 0) :
    u = v := by
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_smul, add_zero] at h0
    exact isMonicVec_ne_zero hu ((smul_eq_zero.mp h0).resolve_left ha)
  have hsmul : (-(b⁻¹ * a)) • u = v := by
    have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right h0
    have h2 := congrArg (fun z => b⁻¹ • z) h1
    simp only [inv_smul_smul₀ hb0, smul_neg, smul_smul] at h2
    rw [h2, neg_smul]
  have hne_c : -(b⁻¹ * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb0) ha)
  exact (isMonicVec_smul_eq hu hv hne_c hsmul).right

private theorem exists_monic_decomp {E : Type*} [Field E] {n : ℕ} {w : Fin n → E} (hw : w ≠ 0) :
    ∃ c : Eˣ, ∃ v : {v : Fin n → E // IsMonicVec v}, (c : E) • v.val = w := by
  classical
  let supp : Finset (Fin n) := univ.filter fun i => w i ≠ 0
  have hne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hw
    ext i
    by_contra hwi
    have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩
    rw [hempty] at this
    exact Finset.notMem_empty i this
  let i₀ := supp.min' hne
  have hi₀_mem : i₀ ∈ supp := Finset.min'_mem supp hne
  have hwi₀ : w i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).right
  let c : Eˣ := Units.mk0 (w i₀) hwi₀
  let v : Fin n → E := (c⁻¹ : Eˣ) • w
  have hv : IsMonicVec v := by
    refine ⟨i₀, ?_, ?_⟩
    · simp only [v, Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
        c, Units.val_mk0]
      exact inv_mul_cancel₀ hwi₀
    · intro j hj
      have hj0 : w j = 0 := by
        by_contra hjne
        have hjmem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
        exact not_le_of_gt hj (Finset.min'_le supp j hjmem)
      simp only [v, Units.smul_def, Pi.smul_apply, smul_eq_mul, hj0, mul_zero]
  refine ⟨c, ⟨v, hv⟩, ?_⟩
  simp only [v, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, c, Units.val_mk0,
    mul_inv_cancel₀ hwi₀, one_smul]

private theorem card_monic_in_submodule {E : Type*} [Field E] [Fintype E] {n : ℕ}
    [Fintype {v : Fin n → E // IsMonicVec v}]
    (W : Submodule E (Fin n → E)) [DecidablePred fun p : {v : Fin n → E // IsMonicVec v} =>
      p.val ∈ W] :
    (Fintype.card E - 1) *
        #(univ.filter fun p : {v : Fin n → E // IsMonicVec v} => p.val ∈ W) =
      Fintype.card E ^ Module.finrank E W - 1 := by
  classical
  let PW := {p : {v : Fin n → E // IsMonicVec v} // p.val ∈ W}
  let Wne := {w : W // w.val ≠ 0}
  have hcardPW : Fintype.card PW =
      #(univ.filter fun p : {v : Fin n → E // IsMonicVec v} => p.val ∈ W) :=
    Fintype.card_subtype _
  let fwd : Eˣ × PW → Wne := fun x =>
    ⟨⟨(x.fst : E) • x.snd.val.val, W.smul_mem (x.fst : E) x.snd.property⟩,
      smul_ne_zero x.fst.ne_zero (isMonicVec_ne_zero x.snd.val.property)⟩
  have hbij : Function.Bijective fwd := by
    constructor
    · intro x₁ x₂ heq
      have hval : (x₁.fst : E) • x₁.snd.val.val = (x₂.fst : E) • x₂.snd.val.val := by
        have := congrArg (fun z : Wne => z.val.val) heq
        exact this
      have hsmul : ((x₂.fst : E)⁻¹ * (x₁.fst : E)) • x₁.snd.val.val = x₂.snd.val.val := by
        rw [mul_smul, hval, inv_smul_smul₀ x₂.fst.ne_zero]
      have hne : (x₂.fst : E)⁻¹ * (x₁.fst : E) ≠ 0 :=
        mul_ne_zero (inv_ne_zero x₂.fst.ne_zero) x₁.fst.ne_zero
      obtain ⟨hc, hv⟩ := isMonicVec_smul_eq x₁.snd.val.property x₂.snd.val.property hne hsmul
      have hf : x₁.fst = x₂.fst := by
        ext
        have : (x₁.fst : E) = (x₂.fst : E) := by
          have := congrArg (fun z => (x₂.fst : E) * z) hc
          simp only [← mul_assoc, mul_inv_cancel₀ x₂.fst.ne_zero, one_mul, mul_one] at this
          exact this
        exact this
      have hs : x₁.snd = x₂.snd := Subtype.ext (Subtype.ext hv)
      exact Prod.ext hf hs
    · intro z
      obtain ⟨c, v, hcv⟩ := exists_monic_decomp z.property
      have hvW : v.val ∈ W := by
        have : v.val = (c : E)⁻¹ • z.val.val := by
          rw [← hcv, inv_smul_smul₀ c.ne_zero]
        rw [this]
        exact W.smul_mem _ z.val.property
      refine ⟨(c, ⟨v, hvW⟩), ?_⟩
      exact Subtype.ext (Subtype.ext hcv)
  have hcard_eq : Fintype.card (Eˣ × PW) = Fintype.card Wne :=
    Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_units, hcardPW] at hcard_eq
  have hWne : Fintype.card Wne = Fintype.card W - 1 := by
    have h1 : Fintype.card {w : W // w ≠ 0} = Fintype.card W - 1 := by
      have hcompl := Fintype.card_subtype_compl (fun w : W => w = 0)
      have hzero : Fintype.card {w : W // w = 0} = 1 := Fintype.card_unique
      rw [hzero] at hcompl
      exact hcompl
    have heq : Fintype.card Wne = Fintype.card {w : W // w ≠ 0} := by
      refine Fintype.card_congr
        { toFun := fun z => ⟨z.val, fun h0 => z.property (by rw [h0]; rfl)⟩
          invFun := fun z => ⟨z.val, fun h0 => z.property (Subtype.ext h0)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, h1]
  have hWcard : Fintype.card W = Fintype.card E ^ Module.finrank E W :=
    Module.card_eq_pow_finrank (K := E) (V := W)
  rw [hcard_eq, hWne, hWcard]

/-- Symplectic polar-space `W(2d - 1, 2 ^ m)` construction of a symmetric Boolean XOR-splitting
`I_N = A ⊕ B` with zero diagonal in `B`, codegree at most
`(2 ^ ((2 * d - 2) * m) - 1) / (2 ^ m - 1)`, and `ZMod 2`-rank of `A` at most `1 + (2 * d) ^ m`. -/
theorem exists_symplectic_identity_xor_zmodTwo_rank_le (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    let N := (2 ^ (2 * d * m) - 1) / (2 ^ m - 1)
    let dco := (2 ^ ((2 * d - 2) * m) - 1) / (2 ^ m - 1)
    ∃ A B : Matrix (Fin N) (Fin N) Bool,
      A.IsSymm ∧ B.IsSymm ∧
      (∀ i j, xor (A i j) (B i j) = decide (i = j)) ∧
      (∀ i, B i i = false) ∧
      (∀ i j, i ≠ j → #(univ.filter fun c : Fin N => B i c = true ∧ B j c = true) ≤ dco) ∧
      (A.map fun b => if b then (1 : ZMod 2) else 0).rank ≤ 1 + (2 * d) ^ m := by
  classical
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 m
  have : Fintype E := Fintype.ofFinite E
  have hEcard : Fintype.card E = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (by omega)
  have : CharP E 2 := by
    have heven : Fintype.card E % 2 = 0 := by
      rw [hEcard]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have hrc : ringChar E = 2 := FiniteField.even_card_iff_char_two.mpr heven
    have hcp : CharP E (ringChar E) := ringChar.charP E
    rwa [hrc] at hcp
  have hqpos : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := le_self_pow₀ (by norm_num) (by omega)
    omega
  let P := {v : Fin (2 * d) → E // IsMonicVec v}
  have hPcard : Fintype.card P = (2 ^ (2 * d * m) - 1) / (2 ^ m - 1) := by
    have htop := card_monic_in_submodule (⊤ : Submodule E (Fin (2 * d) → E))
    have hfilt : #(univ.filter fun p : P => p.val ∈ (⊤ : Submodule E (Fin (2 * d) → E))) =
        Fintype.card P := by
      simp only [Submodule.mem_top, Finset.filter_true, Finset.card_univ]
    rw [hfilt, hEcard, finrank_top, Module.finrank_fin_fun, ← pow_mul, mul_comm m (2 * d)] at htop
    have hdiv := congrArg (fun x => x / (2 ^ m - 1)) htop
    simpa only [Nat.mul_div_cancel_left _ hqpos] using hdiv
  let eP : Fin ((2 ^ (2 * d * m) - 1) / (2 ^ m - 1)) ≃ P :=
    (finCongr hPcard.symm).trans (Fintype.equivFin P).symm
  let v : Fin ((2 ^ (2 * d * m) - 1) / (2 ^ m - 1)) → (Fin (2 * d) → E) := fun i => (eP i).val
  let A : Matrix (Fin ((2 ^ (2 * d * m) - 1) / (2 ^ m - 1)))
      (Fin ((2 ^ (2 * d * m) - 1) / (2 ^ m - 1))) Bool :=
    Matrix.of fun i j => decide (sympForm (v i) (v j) = 0)
  let B : Matrix (Fin ((2 ^ (2 * d * m) - 1) / (2 ^ m - 1)))
      (Fin ((2 ^ (2 * d * m) - 1) / (2 ^ m - 1))) Bool :=
    Matrix.of fun i j => decide (i ≠ j ∧ sympForm (v i) (v j) = 0)
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, sympForm_symm (v j) (v i)]
  · ext i j
    simp only [B, Matrix.transpose_apply, Matrix.of_apply, ne_comm (a := j),
      sympForm_symm (v j) (v i)]
  · intro i j
    simp only [A, B, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [sympForm_self_eq_zero, decide_true, ne_eq, not_true_eq_false, false_and,
        decide_false, Bool.xor_false]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, decide_false, Bool.xor_self]
  · intro i
    simp only [B, Matrix.of_apply, ne_eq, not_true_eq_false, false_and, decide_false]
  · intro i j hij
    -- Common orthogonal complement `W = {x | ω(v i, x) = 0 ∧ ω(v j, x) = 0}` has dim `2 * d - 2`.
    let Ψ : (Fin (2 * d) → E) →ₗ[E] (Fin 2 → E) :=
      { toFun := fun x => ![sympForm (v i) x, sympForm (v j) x]
        map_add' := fun x y => by
          ext t
          fin_cases t
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, sympForm, mul_add,
              Finset.sum_add_distrib]
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
              sympForm, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          ext t
          fin_cases t
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, sympForm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply, sympForm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring }
    have hsurj : Function.Surjective Ψ := by
      rw [← LinearMap.range_eq_top]
      by_contra hne_top
      have hfin_lt : Module.finrank E (LinearMap.range Ψ) < Module.finrank E (Fin 2 → E) :=
        Submodule.finrank_lt hne_top
      rw [Module.finrank_fin_fun] at hfin_lt
      have hex_ab : ∃ a b : E, (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ x : Fin (2 * d) → E, a * sympForm (v i) x + b * sympForm (v j) x = 0 := by
        by_cases hbot : LinearMap.range Ψ = ⊥
        · refine ⟨1, 0, Or.inl one_ne_zero, fun x => ?_⟩
          have hx0 : Ψ x = 0 := by
            have : Ψ x ∈ (⊥ : Submodule E (Fin 2 → E)) := hbot ▸ ⟨x, rfl⟩
            exact (Submodule.mem_bot E).mp this
          have h0 := congrFun hx0 0
          simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Pi.zero_apply] at h0
          simp only [one_mul, zero_mul, add_zero, h0]
        · have hpos : 0 < Module.finrank E (LinearMap.range Ψ) := by
            have : Nontrivial (LinearMap.range Ψ) :=
              Submodule.nontrivial_iff_ne_bot.mpr hbot
            exact Module.finrank_pos_iff.mpr this
          have h1 : Module.finrank E (LinearMap.range Ψ) = 1 := by omega
          obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
          have hspan : Submodule.span E ({y} : Set (Fin 2 → E)) = LinearMap.range Ψ := by
            apply Submodule.eq_of_le_of_finrank_eq
            · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy_mem)
            · rw [finrank_span_singleton hy_ne, h1]
          refine ⟨y 1, -(y 0), ?_, fun x => ?_⟩
          · by_contra hboth
            push Not at hboth
            apply hy_ne
            ext t; fin_cases t
            · exact neg_eq_zero.mp hboth.right
            · exact hboth.left
          · have hxmem : Ψ x ∈ Submodule.span E ({y} : Set (Fin 2 → E)) := hspan ▸ ⟨x, rfl⟩
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxmem
            have h0 := congrFun hc 0
            have h1' := congrFun hc 1
            simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
            rw [← h0, ← h1']
            ring
      obtain ⟨a, b, hab, hkill⟩ := hex_ab
      have hcomb_zero : a • v i + b • v j = 0 := by
        ext t
        have h1 := hkill (Pi.single (sympPartner t) 1)
        simp only [sympForm_single_one] at h1
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h1
      have hne_ij : eP i ≠ eP j := fun h => hij (eP.injective h)
      rcases hab with ha | hb
      · exact hne_ij (Subtype.ext
          (isMonicVec_linear_dep_eq (eP i).property (eP j).property ha hcomb_zero))
      · exact hne_ij (Subtype.ext
          (isMonicVec_linear_dep_eq (eP j).property (eP i).property hb
            (by rwa [add_comm])).symm)
    let W := LinearMap.ker Ψ
    have hWdim : Module.finrank E W = 2 * d - 2 := by
      have hrn : Module.finrank E (LinearMap.range Ψ) + Module.finrank E W =
          Module.finrank E (Fin (2 * d) → E) := LinearMap.finrank_range_add_finrank_ker Ψ
      have hrg : Module.finrank E (LinearMap.range Ψ) = 2 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
      have hdom : Module.finrank E (Fin (2 * d) → E) = 2 * d := Module.finrank_fin_fun E
      omega
    have hWcard := card_monic_in_submodule W
    rw [hEcard, hWdim, ← pow_mul, mul_comm m (2 * d - 2)] at hWcard
    have hWfilt : #(univ.filter fun p : P => p.val ∈ W) =
        (2 ^ ((2 * d - 2) * m) - 1) / (2 ^ m - 1) := by
      have hdiv := congrArg (fun x => x / (2 ^ m - 1)) hWcard
      simpa only [Nat.mul_div_cancel_left _ hqpos] using hdiv
    rw [← hWfilt]
    refine Finset.card_le_card_of_injOn (fun c => eP c) ?_ ?_
    · intro c hc
      have hcf := (Finset.mem_filter.mp hc).right
      simp only [B, Matrix.of_apply, decide_eq_true_eq] at hcf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change Ψ (v c) = 0
      ext t; fin_cases t
      · simp only [Fin.zero_eta, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
          Pi.zero_apply]
        exact hcf.left.right
      · simp only [Fin.mk_one, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
          Pi.zero_apply]
        exact hcf.right.right
    · intro c₁ _ c₂ _ heq
      exact eP.injective heq
  · -- `ZMod 2` rank bound via `algebraMap (ZMod 2) E`, `AE = J + W_mat ^ (2 ^ m - 1)`, and Thm 2.
    let AZ := A.map fun b => if b then (1 : ZMod 2) else 0
    have hmap : AZ.rank = (AZ.map (algebraMap (ZMod 2) E)).rank :=
      (Matrix.rank_map_of_field (algebraMap (ZMod 2) E) AZ).symm
    rw [hmap]
    let N := (2 ^ (2 * d * m) - 1) / (2 ^ m - 1)
    let J : Matrix (Fin N) (Fin N) E := Matrix.of fun _ _ => (1 : E)
    let Wmat : Matrix (Fin N) (Fin N) E := Matrix.of fun i j => sympForm (v i) (v j)
    have hAE_eq : AZ.map (algebraMap (ZMod 2) E) = J + Wmat.map (fun x => x ^ (2 ^ m - 1)) := by
      ext i j
      simp only [AZ, A, J, Wmat, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply]
      by_cases h0 : sympForm (v i) (v j) = 0
      · simp only [h0, decide_true, ↓reduceIte, map_one, zero_pow hqpos.ne', add_zero]
      · have hpow := FiniteField.pow_card_sub_one_eq_one (sympForm (v i) (v j)) h0
        rw [hEcard] at hpow
        simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, map_zero, hpow]
        exact (CharTwo.add_self_eq_zero (1 : E)).symm
    rw [hAE_eq]
    have hJ : J.rank ≤ 1 := rank_allOnes_le_one E N
    have hWrank : Wmat.rank ≤ 2 * d := by
      let C : Matrix (Fin N) (Fin (2 * d)) E := Matrix.of fun i t => v i t
      let D : Matrix (Fin (2 * d)) (Fin N) E := Matrix.of fun t j => v j (sympPartner t)
      have hCD : Wmat = C * D := by
        ext i j
        simp only [Wmat, C, D, Matrix.of_apply, Matrix.mul_apply, sympForm]
      rw [hCD]
      exact (Matrix.rank_mul_le_left C D).trans
        ((Matrix.rank_le_card_width C).trans (by simp only [Fintype.card_fin, le_refl]))
    have hpow_rk := rank_hadamardPow_charP_le_prod_digits (p := 2) (k := 2 ^ m - 1) Wmat
    rw [digits_pow_sub_one le_rfl m, List.map_replicate, List.prod_replicate] at hpow_rk
    have h21 : 2 - 1 = 1 := rfl
    simp only [Nat.add_sub_cancel, h21, Nat.choose_one_right] at hpow_rk
    have hle : Wmat.rank ^ m ≤ (2 * d) ^ m := Nat.pow_le_pow_left hWrank m
    exact (Cslib.ForMathlib.Matrix.rank_add_le J _).trans (by omega)

end Matrix
end
