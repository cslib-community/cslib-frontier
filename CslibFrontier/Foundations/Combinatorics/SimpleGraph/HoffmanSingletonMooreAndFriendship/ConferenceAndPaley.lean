/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularKrein
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tier 3 Conference Graph Two-Square Obstruction, Three-Tier Witnesses, and Paley SRGs

Pure-`ℚ`/`ℤ` (`assert_not_exists Real`) proof of the Belevitch (1950) / van Lint–Seidel (1966)
conference graph two-square theorem, concrete nonexistence witnesses across all three strongly
regular graph obstruction tiers, and the finite-field Paley strongly regular graph construction.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.paleySRGGraph`: quadratic-residue Paley graph on a finite
  field `F` with `Fintype.card F % 4 = 1`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.conference_exists_sq_add_sq`: every
  conference graph `SRG(4μ + 1, 2μ, μ - 1, μ)` (`1 ≤ μ`) has order `4μ + 1 = a ^ 2 + b ^ 2`.
* `Cslib.Combinatorics.MooreAndFriendship.not_exists_isStronglyRegular_obstruction_witnesses`:
  concrete nonexistence witnesses `(22, 7, 0, 3)` and `(9, 4, 0, 3)` (Tier 1), `(28, 9, 0, 4)` and
  `(28, 18, 12, 10)` (Tier 2 Krein), and `(21, 10, 4, 5)` and `(33, 16, 7, 8)` (Tier 3 conference).
* `Cslib.Combinatorics.MooreAndFriendship.isStronglyRegular_paleySRGGraph`: every finite field `F`
  with `|F| % 4 = 1` realizes `SRG(q, (q - 1) / 2, (q - 5) / 4, (q - 1) / 4)`.

## Implementation notes

* The conference two-square theorem borders the Seidel matrix `S = J - I - 2 A` to obtain a
  `(4μ + 2) × (4μ + 2)` rational orthogonal matrix with `Mᵀ M = (4μ + 1) I`, reduces dimension `4`
  at a time via Lagrange's four-square matrix `L` and a `16`-sign determinant averaging argument
  (`exists_sign_det_ne_zero`, `bruck_ryser_reduce_four`), and finishes with Aubry's integer descent
  (`aubry_two_squares_of_rat_sq_add_sq`).
* Common neighbor counting in `paleySRGGraph` uses the `4`-to-`1` algebraic bijection
  `(x, y) ↦ x + y` on nonzero solutions of `x² - y² = w - u` (`paley_four_mul_commonNeighborCard`).

## References

* V. Belevitch, *Theorem of 2n-terminal networks with application to conference telephony* (1950).
* J. H. van Lint and J. J. Seidel, *Equilateral point sets in elliptic geometry* (1966).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

/-! ### 1. Bruck–Ryser four-variable reduction and Aubry two-square descent -/

/-- Given an invertible `4 × 4` rational matrix `L` and any `A`, some diagonal sign matrix `D_ε`
makes `D_ε L - A` invertible, proved by averaging the determinant over all `16` sign choices. -/
private theorem exists_sign_det_ne_zero (L A : Matrix (Fin 4) (Fin 4) ℚ) (hL : L.det ≠ 0) :
    ∃ b : Fin 4 → Bool,
      (Matrix.diagonal (fun i => if b i then (1 : ℚ) else -1) * L - A).det ≠ 0 := by
  let sgn : Bool → ℚ := fun b => if b then 1 else -1
  let M : ℕ → (Fin 4 → Bool) → Matrix (Fin 4) (Fin 4) ℚ := fun k b i j =>
    if i.val < k then L i j - sgn (b i) * A i j else L i j
  -- Flipping row `k`'s sign pairs matrices whose determinants average to fixing row `k` at `L`.
  have hstep : ∀ k : ℕ, (hk : k < 4) →
      ∑ b : Fin 4 → Bool, (M (k + 1) b).det = ∑ b : Fin 4 → Bool, (M k b).det := by
    intro k hk
    let i₀ : Fin 4 := ⟨k, hk⟩
    let flip : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun b => Function.update b i₀ (!b i₀)
        invFun := fun b => Function.update b i₀ (!b i₀)
        left_inv := fun b => by
          ext i
          by_cases h : i = i₀
          · subst h
            simp
          · simp [h]
        right_inv := fun b => by
          ext i
          by_cases h : i = i₀
          · subst h
            simp
          · simp [h] }
    have hpair : ∀ b : Fin 4 → Bool,
        (M (k + 1) b).det + (M (k + 1) (flip b)).det = 2 * (M k b).det := by
      intro b
      have hb : M (k + 1) b = (M k b).updateRow i₀ (L i₀ - sgn (b i₀) • A i₀) := by
        ext i j
        rw [Matrix.updateRow_apply]
        by_cases h : i = i₀
        · subst h
          simp [M, i₀]
        · have hne : i.val ≠ k := fun hv => h (Fin.ext hv)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [M, h, hiff]
      have hfb : M (k + 1) (flip b) = (M k b).updateRow i₀ (L i₀ + sgn (b i₀) • A i₀) := by
        ext i j
        rw [Matrix.updateRow_apply]
        by_cases h : i = i₀
        · subst h
          have hlt : i₀.val < k + 1 := Nat.lt_succ_self k
          have hfb0 : flip b i₀ = !b i₀ := Function.update_self i₀ (!b i₀) b
          dsimp only [M, Pi.add_apply, Pi.smul_apply]
          simp only [hlt, ↓reduceIte, hfb0, smul_eq_mul]
          cases b i₀
          · simp only [sgn, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            ring
          · simp only [sgn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            ring
        · have hne : i.val ≠ k := fun hv => h (Fin.ext hv)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [M, flip, h, hiff]
      have h0 : (M k b).updateRow i₀ (L i₀) = M k b := by
        ext i j
        rw [Matrix.updateRow_apply]
        by_cases h : i = i₀
        · subst h
          simp [M, i₀]
        · simp [h]
      have h2 : (L i₀ - sgn (b i₀) • A i₀) + (L i₀ + sgn (b i₀) • A i₀) = (2 : ℚ) • L i₀ := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hb, hfb, ← Matrix.det_updateRow_add, h2, Matrix.det_updateRow_smul, h0]
    have hflip_sum : ∑ b : Fin 4 → Bool, (M (k + 1) (flip b)).det =
        ∑ b : Fin 4 → Bool, (M (k + 1) b).det :=
      Equiv.sum_comp flip fun b => (M (k + 1) b).det
    have hdouble : 2 * ∑ b : Fin 4 → Bool, (M (k + 1) b).det =
        2 * ∑ b : Fin 4 → Bool, (M k b).det := by
      calc
        2 * ∑ b : Fin 4 → Bool, (M (k + 1) b).det
          = ∑ b : Fin 4 → Bool, (M (k + 1) b).det +
              ∑ b : Fin 4 → Bool, (M (k + 1) (flip b)).det := by
              rw [hflip_sum, two_mul]
        _ = ∑ b : Fin 4 → Bool, ((M (k + 1) b).det + (M (k + 1) (flip b)).det) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ b : Fin 4 → Bool, 2 * (M k b).det := Finset.sum_congr rfl fun b _ => hpair b
        _ = 2 * ∑ b : Fin 4 → Bool, (M k b).det := by rw [← Finset.mul_sum]
    linarith
  have hsum16 : ∑ b : Fin 4 → Bool, (M 4 b).det = 16 * L.det := by
    rw [hstep 3 (by omega), hstep 2 (by omega), hstep 1 (by omega), hstep 0 (by omega)]
    have hM0 : ∀ b : Fin 4 → Bool, M 0 b = L := fun b => by
      ext i j
      simp [M]
    simp_rw [hM0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  -- Since `16 * L.det ≠ 0`, at least one summand `D * (D * L - A)` has nonzero determinant.
  have hne16 : (16 : ℚ) * L.det ≠ 0 := mul_ne_zero (by norm_num) hL
  rw [← hsum16] at hne16
  by_contra hall
  push Not at hall
  refine hne16 (Finset.sum_eq_zero fun b _ => ?_)
  let D : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal fun i => sgn (b i)
  have hDD : D * D = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sgn]
      cases b i <;> norm_num
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hprod : D * (D * L - A) = M 4 b := by
    rw [mul_sub, ← mul_assoc, hDD, one_mul]
    ext i j
    simp [M, D, i.isLt]
  rw [← hprod, Matrix.det_mul, hall b, mul_zero]

private theorem reindex_orth {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) {q : ℚ} {M : Matrix I I ℚ} (hM : Mᵀ * M = q • 1) :
    (Matrix.reindex e e M)ᵀ * Matrix.reindex e e M = q • 1 := by
  ext i j
  have h0 := congrFun (congrFun hM (e.symm i)) (e.symm j)
  have hmul : ((Matrix.reindex e e M)ᵀ * Matrix.reindex e e M) i j =
      (Mᵀ * M) (e.symm i) (e.symm j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => M k (e.symm i) * M k (e.symm j))
  rw [hmul, h0]
  simp only [Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem bruck_ryser_reduce_four {m : ℕ} {q : ℚ}
    (L : Matrix (Fin 4) (Fin 4) ℚ) (hL_orth : Lᵀ * L = q • 1) (hL_det : L.det ≠ 0)
    (M : Matrix (Fin (4 + m)) (Fin (4 + m)) ℚ) (hM : Mᵀ * M = q • 1) :
    ∃ M' : Matrix (Fin m) (Fin m) ℚ, M'ᵀ * M' = q • 1 := by
  let M_sum : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℚ :=
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M
  have hMs : M_sumᵀ * M_sum = q • 1 := reindex_orth finSumFinEquiv.symm hM
  let A : Matrix (Fin 4) (Fin 4) ℚ := M_sum.toBlocks₁₁
  let B : Matrix (Fin 4) (Fin m) ℚ := M_sum.toBlocks₁₂
  let C : Matrix (Fin m) (Fin 4) ℚ := M_sum.toBlocks₂₁
  let D : Matrix (Fin m) (Fin m) ℚ := M_sum.toBlocks₂₂
  obtain ⟨b, hdet⟩ := exists_sign_det_ne_zero L A hL_det
  let D_eps : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal fun i => if b i then (1 : ℚ) else -1
  let P : Matrix (Fin 4) (Fin 4) ℚ := D_eps * L - A
  have hP_unit : IsUnit P.det := Ne.isUnit hdet
  let K : Matrix (Fin 4) (Fin m) ℚ := P⁻¹ * B
  have hPK : P * K = B := by
    dsimp only [K]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
  have hAK : A * K + B = D_eps * L * K := by
    have h1 : D_eps * L * K - A * K = B := by rw [← Matrix.sub_mul, hPK]
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at h2 ⊢
    linarith
  have hDeps_orth : D_epsᵀ * D_eps = 1 := by
    ext i j
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      cases b i <;> norm_num
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  -- Eliminate the first four variables by restricting `M_sum` to the column block `W = [K; I_m]`.
  let M' : Matrix (Fin m) (Fin m) ℚ := C * K + D
  refine ⟨M', ?_⟩
  let W : Matrix (Fin 4 ⊕ Fin m) (Fin m) ℚ :=
    Matrix.of fun i j =>
      match i with | .inl i₄ => K i₄ j | .inr iₘ => (1 : Matrix (Fin m) (Fin m) ℚ) iₘ j
  have hW_eq : (M_sum * W)ᵀ * (M_sum * W) = q • (Wᵀ * W) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M_sumᵀ), hMs,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hMW : M_sum * W = Matrix.of fun i j =>
      match i with | .inl i₄ => (D_eps * L * K) i₄ j | .inr iₘ => M' iₘ j := by
    ext i j
    cases i with
    | inl i₄ =>
      have h1 : (M_sum * W) (.inl i₄) j = (A * K + B) i₄ j := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [W, A, B, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Matrix.one_apply]
      rw [h1, hAK]
      rfl
    | inr iₘ =>
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [W, M', C, D, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.one_apply]
  have hLHS : (M_sum * W)ᵀ * (M_sum * W) = q • (Kᵀ * K) + M'ᵀ * M' := by
    have hDK : (D_eps * L * K)ᵀ * (D_eps * L * K) = q • (Kᵀ * K) := by
      calc
        (D_eps * L * K)ᵀ * (D_eps * L * K)
          = Kᵀ * (Lᵀ * ((D_epsᵀ * D_eps) * (L * K))) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Kᵀ * ((Lᵀ * L) * K) := by
              rw [hDeps_orth, Matrix.one_mul, ← Matrix.mul_assoc (Lᵀ)]
        _ = q • (Kᵀ * K) := by
              rw [hL_orth, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    rw [hMW, ← hDK]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  have hRHS : q • (Wᵀ * W) = q • (Kᵀ * K) + q • (1 : Matrix (Fin m) (Fin m) ℚ) := by
    have hWW : Wᵀ * W = Kᵀ * K + (1 : Matrix (Fin m) (Fin m) ℚ) := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [W, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.one_apply]
      congr 1
      simp [eq_comm]
    rw [hWW, smul_add]
  exact add_left_cancel (hLHS.symm.trans (hW_eq.trans hRHS))

/-- Aubry's circle-reflection descent: any natural number representable as a sum of two rational
squares is a sum of two natural squares. -/
private theorem aubry_two_squares_of_rat_sq_add_sq {n : ℕ}
    {r₀ r₁ : ℚ} (hr : r₀ ^ 2 + r₁ ^ 2 = (n : ℚ)) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  suffices ∀ z : ℕ, 1 ≤ z → ∀ x y : ℤ, x ^ 2 + y ^ 2 = (n : ℤ) * (z : ℤ) ^ 2 →
      ∃ a b : ℕ, a ^ 2 + b ^ 2 = n by
    let z : ℕ := r₀.den * r₁.den
    have hz : 1 ≤ z := Nat.mul_pos r₀.pos r₁.pos
    let x : ℤ := r₀.num * (r₁.den : ℤ)
    let y : ℤ := r₁.num * (r₀.den : ℤ)
    have hx_eq : (x : ℚ) = r₀ * (z : ℚ) := by
      have hnum : (r₀.num : ℚ) = r₀ * (r₀.den : ℚ) := r₀.mul_den_eq_num.symm
      dsimp only [x, z]
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum]
      ring
    have hy_eq : (y : ℚ) = r₁ * (z : ℚ) := by
      have hnum : (r₁.num : ℚ) = r₁ * (r₁.den : ℚ) := r₁.mul_den_eq_num.symm
      dsimp only [y, z]
      simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum]
      ring
    have hxy_rat : ((x ^ 2 + y ^ 2 : ℤ) : ℚ) = (((n : ℤ) * (z : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hx_eq, hy_eq, ← hr]
      ring
    exact this z hz x y (Int.cast_injective hxy_rat)
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro hz1 x y hxy
    by_cases hz_eq1 : z = 1
    · subst hz_eq1
      refine ⟨x.natAbs, y.natAbs, ?_⟩
      zify
      simpa only [sq_abs, Nat.cast_one, one_pow, mul_one] using hxy
    · have hz2 : 2 ≤ z := by omega
      let zℤ : ℤ := (z : ℤ)
      have hzℤ2 : (2 : ℤ) ≤ zℤ := by
        dsimp only [zℤ]
        omega
      let m : ℤ := (2 * x + zℤ) / (2 * zℤ)
      let q : ℤ := (2 * y + zℤ) / (2 * zℤ)
      let r : ℤ := x - m * zℤ
      let s : ℤ := y - q * zℤ
      have hrem_bd : ∀ a : ℤ, 4 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) ^ 2 ≤ zℤ ^ 2 := by
        intro a
        have h1 := Int.emod_add_mul_ediv (2 * a + zℤ) (2 * zℤ)
        have h2 := Int.emod_nonneg (2 * a + zℤ) (by omega : 2 * zℤ ≠ 0)
        have h3 := Int.emod_lt_of_pos (2 * a + zℤ) (by omega : 0 < 2 * zℤ)
        have h4 : -zℤ ≤ 2 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) ∧
            2 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) < zℤ := ⟨by linarith, by linarith⟩
        nlinarith
      have hr_bd : 4 * r ^ 2 ≤ zℤ ^ 2 := hrem_bd x
      have hs_bd : 4 * s ^ 2 ≤ zℤ ^ 2 := hrem_bd y
      let t : ℤ := ((n : ℤ) + m ^ 2 + q ^ 2) * zℤ - 2 * (m * x + q * y)
      have hzt : zℤ * t = r ^ 2 + s ^ 2 := by
        dsimp only [t, r, s]
        linear_combination -hxy
      have ht_nn : 0 ≤ t := by nlinarith
      have ht_lt : t < zℤ := by nlinarith
      by_cases ht0 : t = 0
      · rw [ht0, mul_zero] at hzt
        have hr0 : r = 0 := by nlinarith
        have hs0 : s = 0 := by nlinarith
        have hx_m : x = m * zℤ := by
          dsimp only [r] at hr0
          linarith
        have hy_q : y = q * zℤ := by
          dsimp only [s] at hs0
          linarith
        rw [hx_m, hy_q] at hxy
        have hmq : m ^ 2 + q ^ 2 = (n : ℤ) := by nlinarith
        refine ⟨m.natAbs, q.natAbs, ?_⟩
        zify
        simpa only [sq_abs] using hmq
      · have ht1 : 1 ≤ t := by omega
        let tℕ : ℕ := t.toNat
        have ht_cast : (tℕ : ℤ) = t := Int.toNat_of_nonneg ht_nn
        have htℕ1 : 1 ≤ tℕ := by omega
        have htℕ_lt : tℕ < z := by
          dsimp only [zℤ] at ht_lt
          omega
        let x' : ℤ := m * t + (m ^ 2 + q ^ 2 - (n : ℤ)) * r
        let y' : ℤ := q * t + (m ^ 2 + q ^ 2 - (n : ℤ)) * s
        have ht2 : 2 * (m * r + q * s) = ((n : ℤ) - m ^ 2 - q ^ 2) * zℤ - t := by
          dsimp only [r, s, t]
          ring
        have hxy' : x' ^ 2 + y' ^ 2 = (n : ℤ) * (tℕ : ℤ) ^ 2 := by
          rw [ht_cast]
          dsimp only [x', y']
          linear_combination
            t * (m ^ 2 + q ^ 2 - (n : ℤ)) * ht2 -
              (m ^ 2 + q ^ 2 - (n : ℤ)) ^ 2 * hzt
        exact ih tℕ htℕ_lt htℕ1 x' y' hxy'

/-- Lagrange's four-square theorem packaged as a `4 × 4` rational matrix `L` satisfying
`Lᵀ * L = n • 1` and `L.det ≠ 0` whenever `1 ≤ n`. -/
private theorem sum_four_squares_orth_matrix {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℚ, Lᵀ * L = (n : ℚ) • 1 ∧ L.det ≠ 0 := by
  obtain ⟨a₄, b₄, c₄, d₄, habcd⟩ := Nat.sum_four_squares n
  let L : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
    match i, j with
    | 0, 0 => (a₄ : ℚ) | 0, 1 => -(b₄ : ℚ) | 0, 2 => -(c₄ : ℚ) | 0, 3 => -(d₄ : ℚ)
    | 1, 0 => (b₄ : ℚ) | 1, 1 =>  (a₄ : ℚ) | 1, 2 => -(d₄ : ℚ) | 1, 3 =>  (c₄ : ℚ)
    | 2, 0 => (c₄ : ℚ) | 2, 1 =>  (d₄ : ℚ) | 2, 2 =>  (a₄ : ℚ) | 2, 3 => -(b₄ : ℚ)
    | 3, 0 => (d₄ : ℚ) | 3, 1 => -(c₄ : ℚ) | 3, 2 =>  (b₄ : ℚ) | 3, 3 =>  (a₄ : ℚ)
  have hnq : (a₄ : ℚ) ^ 2 + (b₄ : ℚ) ^ 2 + (c₄ : ℚ) ^ 2 + (d₄ : ℚ) ^ 2 = (n : ℚ) := by
    exact_mod_cast habcd
  have hL_orth : Lᵀ * L = (n : ℚ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      fin_cases i
      all_goals
        dsimp only [L, Fin.isValue]
        linear_combination hnq
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (dsimp only [L, Fin.isValue]
           ring)
  have hL_det : L.det ≠ 0 := by
    have hdet_sq : L.det * L.det = (n : ℚ) ^ 4 := by
      have h1 := congrArg Matrix.det hL_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_one, mul_one] at h1
      exact h1
    intro h0
    rw [h0, zero_mul] at hdet_sq
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    linarith [pow_pos hn_pos 4]
  exact ⟨L, hL_orth, hL_det⟩

/-! ### 2. Tier 3 conference two-square theorem and concrete obstruction witnesses -/

/-- For a conference graph `SRG(4μ + 1, 2μ, μ - 1, μ)`, its Seidel matrix `S = J - I - 2 A`
satisfies `S² = (4μ + 1) I - J` and has zero row sums. -/
private theorem conference_seidel_sq_and_row_sum {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {mu : ℕ}
    (hmu : 1 ≤ mu) (hG : IsStronglyRegular G (4 * mu + 1) (2 * mu) (mu - 1) mu) :
    ((Matrix.of fun _ _ : V => (1 : ℚ)) - 1 - (2 : ℚ) • G.adjMatrix ℚ) *
        ((Matrix.of fun _ _ : V => (1 : ℚ)) - 1 - (2 : ℚ) • G.adjMatrix ℚ) =
      ((4 * mu + 1 : ℕ) : ℚ) • 1 - (Matrix.of fun _ _ : V => (1 : ℚ)) ∧
    ∀ u : V, ∑ w : V,
      ((Matrix.of fun _ _ : V => (1 : ℚ)) - 1 - (2 : ℚ) • G.adjMatrix ℚ) u w = 0 := by
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let S : Matrix V V ℚ := J - 1 - (2 : ℚ) • G.adjMatrix ℚ
  change S * S = ((4 * mu + 1 : ℕ) : ℚ) • 1 - J ∧ ∀ u : V, ∑ w : V, S u w = 0
  let n : ℕ := 4 * mu + 1
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  have hAJ : A * J = (2 * (mu : ℚ)) • J := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using MooreAndFriendship.adjMatrix_mul_ones hG.regular
  have hJA : J * A = (2 * (mu : ℚ)) • J := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using MooreAndFriendship.ones_mul_adjMatrix hG.regular
  have hJJ : J * J = (n : ℚ) • J := MooreAndFriendship.ones_mul_ones hG.card_eq
  refine ⟨?_, ?_⟩
  · have hAsq : A * A = ((2 * mu : ℕ) - (mu : ℚ)) • 1 + (((mu - 1 : ℕ) : ℚ) - (mu : ℚ)) • A +
        (mu : ℚ) • J := hG.adjMatrix_sq_eq ℚ
    have hJ2A : J * ((2 : ℚ) • A) = (4 * (mu : ℚ)) • J := by
      rw [mul_smul_comm, hJA, smul_smul]
      ring_nf
    have h2AJ : ((2 : ℚ) • A) * J = (4 * (mu : ℚ)) • J := by
      rw [smul_mul_assoc, hAJ, smul_smul]
      ring_nf
    have h2A2A : ((2 : ℚ) • A) * ((2 : ℚ) • A) = (4 : ℚ) • (A * A) := by
      rw [smul_mul_smul_comm]
      norm_num
    have hSY : S * S =
        (J - 1) * (J - 1) - (J - 1) * ((2 : ℚ) • A) -
          (((2 : ℚ) • A) * (J - 1) - ((2 : ℚ) • A) * ((2 : ℚ) • A)) := by
      dsimp only [S]
      generalize J - (1 : Matrix V V ℚ) = Y
      rw [sub_mul, mul_sub, mul_sub]
    have hp1 : (J - 1) * (J - 1) = (n : ℚ) • J - J - (J - 1) := by
      rw [sub_mul, mul_sub, mul_sub, hJJ, mul_one, one_mul, one_mul]
    have hp2 : (J - 1) * ((2 : ℚ) • A) = (4 * (mu : ℚ)) • J - (2 : ℚ) • A := by
      rw [sub_mul, hJ2A, one_mul]
    have hp3 : ((2 : ℚ) • A) * (J - 1) = (4 * (mu : ℚ)) • J - (2 : ℚ) • A := by
      rw [mul_sub, h2AJ, mul_one]
    rw [hSY, hp1, hp2, hp3, h2A2A, hAsq]
    ext u w
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, n,
      Nat.cast_sub hmu]
    push_cast
    ring
  · intro u
    have hArow : ∑ w : V, A u w = 2 * (mu : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        MooreAndFriendship.adjMatrix_row_sum hG.regular u
    simp only [S, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul, mul_one, hArow]
    simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast
    ring

/-- **Tier 3 — Belevitch (1950) / van Lint–Seidel (1966) conference two-square theorem:** every
conference graph `SRG(4 * mu + 1, 2 * mu, mu - 1, mu)` (`1 ≤ mu`) has order `v = a ^ 2 + b ^ 2`. -/
theorem IsStronglyRegular.conference_exists_sq_add_sq {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {mu : ℕ}
    (hmu : 1 ≤ mu) (hG : IsStronglyRegular G (4 * mu + 1) (2 * mu) (mu - 1) mu) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = 4 * mu + 1 := by
  classical
  let n : ℕ := 4 * mu + 1
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let S : Matrix V V ℚ := J - 1 - (2 : ℚ) • G.adjMatrix ℚ
  obtain ⟨hSS, hSrow⟩ := conference_seidel_sq_and_row_sum hmu hG
  have hJT : Jᵀ = J := rfl
  have hSSymm : Sᵀ = S := by
    simp only [S, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      SimpleGraph.transpose_adjMatrix, hJT]
  -- Border `S` to build a `(4μ + 2) × (4μ + 2)` matrix with `M_optᵀ * M_opt = n I`.
  let M_opt : Matrix (Option V) (Option V) ℚ := Matrix.of fun x y =>
    match x, y with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some u, some w => S u w
  have hMopt_symm : M_optᵀ = M_opt := by
    ext x y
    cases x <;> cases y <;> simp only [M_opt, Matrix.transpose_apply, Matrix.of_apply]
    exact congrFun (congrFun hSSymm _) _
  have hMopt_orth : M_optᵀ * M_opt = (n : ℚ) • 1 := by
    rw [hMopt_symm]
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases x with
    | none =>
      cases y with
      | none =>
        simp [M_opt, hG.card_eq, n]
      | some w =>
        have hcol : ∑ u : V, S u w = 0 := by
          have ht : ∑ u : V, S u w = ∑ u : V, S w u :=
            Finset.sum_congr rfl fun u _ => congrFun (congrFun hSSymm w) u
          exact ht.trans (hSrow w)
        simp [M_opt, hcol]
    | some u =>
      cases y with
      | none =>
        have hu : ∑ w : V, S u w = 0 := hSrow u
        simp [M_opt, hu]
      | some w =>
        have h1 : 1 * (1 : ℚ) + ∑ z : V, S u z * S z w = 1 + (S * S) u w := by
          rw [one_mul, Matrix.mul_apply]
        simp only [M_opt, Matrix.of_apply]
        rw [h1, hSS]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
          Option.some.injEq, smul_eq_mul]
        split_ifs <;> ring
  -- Descend by `4` dimensions `mu` times using Lagrange's four-square matrix, then apply Aubry.
  obtain ⟨L, hL_orth, hL_det⟩ := sum_four_squares_orth_matrix (n := n) (by omega)
  have hcard_opt : Fintype.card (Option V) = 2 + 4 * mu := by
    rw [Fintype.card_option, hG.card_eq]
    omega
  let eOpt : Option V ≃ Fin (2 + 4 * mu) := Fintype.equivFinOfCardEq hcard_opt
  let M₀ : Matrix (Fin (2 + 4 * mu)) (Fin (2 + 4 * mu)) ℚ := Matrix.reindex eOpt eOpt M_opt
  have hM₀ : M₀ᵀ * M₀ = (n : ℚ) • 1 := reindex_orth eOpt hMopt_orth
  have hdesc :
      ∀ t : ℕ, (∃ M : Matrix (Fin (2 + 4 * t)) (Fin (2 + 4 * t)) ℚ, Mᵀ * M = (n : ℚ) • 1) →
        ∃ M₂ : Matrix (Fin 2) (Fin 2) ℚ, M₂ᵀ * M₂ = (n : ℚ) • 1 := by
    intro t
    induction t with
    | zero => exact id
    | succ t iht =>
      rintro ⟨Mt, hMt⟩
      let eRe : Fin (2 + 4 * (t + 1)) ≃ Fin (4 + (2 + 4 * t)) := finCongr (by omega)
      exact iht (bruck_ryser_reduce_four L hL_orth hL_det
        (Matrix.reindex eRe eRe Mt) (reindex_orth eRe hMt))
  obtain ⟨M₂, hM₂⟩ := hdesc mu ⟨M₀, hM₀⟩
  have h00 := congrFun (congrFun hM₂ 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, ← sq] at h00
  exact aubry_two_squares_of_rat_sq_add_sq h00

/-- Concrete nonexistence witnesses across all three tiers: `(22, 7, 0, 3)` and `(9, 4, 0, 3)`
(Tier 1), `(28, 9, 0, 4)` and `(28, 18, 12, 10)` (Tier 2 Krein), and `(21, 10, 4, 5)` and
`(33, 16, 7, 8)` (Tier 3 conference two-square). -/
theorem not_exists_isStronglyRegular_obstruction_witnesses :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsStronglyRegular G 22 7 0 3 ∧
      ¬ IsStronglyRegular G 9 4 0 3 ∧
      ¬ IsStronglyRegular G 28 9 0 4 ∧
      ¬ IsStronglyRegular G 28 18 12 10 ∧
      ¬ IsStronglyRegular G 21 10 4 5 ∧
      ¬ IsStronglyRegular G 33 16 7 8 := by
  intro V _ G _
  have h28_9 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ¬ IsStronglyRegular H 28 9 0 4 := by
    intro W _ H _ hH
    have hk := hH.scott_krein_bounds (by decide) (by decide) (by decide) (d := 6) (by decide)
    norm_num at hk
  refine ⟨?_, ?_, h28_9 V G, ?_, ?_, ?_⟩
  · intro hG
    obtain ⟨_, hcases⟩ := hG.rationality_and_multiplicity_integrality (by decide) (by decide)
      (by decide)
    rcases hcases with ⟨_, _, hv, _⟩ | ⟨d, mp, mm, hd1, _, _, hdsq, _, htr⟩
    · omega
    · norm_num [srgDiscriminant] at hdsq
      have hdsq_nat : d ^ 2 = 25 := by exact_mod_cast hdsq
      have hd5 : d = 5 := by nlinarith
      rw [hd5] at htr
      norm_num [srgTraceOrth] at htr
      omega
  · intro hG
    obtain ⟨_, hcases⟩ := hG.rationality_and_multiplicity_integrality (by decide) (by decide)
      (by decide)
    rcases hcases with ⟨_, htr0, _⟩ | ⟨d, _, _, hd1, _, _, hdsq, _⟩
    · norm_num [srgTraceOrth] at htr0
    · norm_num [srgDiscriminant] at hdsq
      have hdsq_nat : d ^ 2 = 13 := by exact_mod_cast hdsq
      have hd4 : d ≤ 4 := by nlinarith
      interval_cases d <;> omega
  · intro hG
    classical
    obtain ⟨_, _, _, _, hcompl⟩ := hG.degree_mul_eq_and_compl (by decide) (by decide)
    exact h28_9 V Gᶜ hcompl
  · intro hG
    obtain ⟨a, b, hab⟩ := hG.conference_exists_sq_add_sq (mu := 5) (by decide)
    have ha : a ≤ 4 := by nlinarith
    have hb : b ≤ 4 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · intro hG
    obtain ⟨a, b, hab⟩ := hG.conference_exists_sq_add_sq (mu := 8) (by decide)
    have ha : a ≤ 5 := by nlinarith
    have hb : b ≤ 5 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega

/-! ### 3. Finite-field Paley strongly regular graphs -/

/-- Quadratic-residue Paley graph on a finite field `F` with `Fintype.card F % 4 = 1`. -/
@[expose] def paleySRGGraph (F : Type u) [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : SimpleGraph F where
  Adj u w := u ≠ w ∧ ∃ r : F, r ≠ 0 ∧ r ^ 2 = w - u
  symm := ⟨fun u w h => by
    obtain ⟨hne, r, hr0, hr⟩ := h
    obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
    have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
    have hι0 : ι ≠ 0 := left_ne_zero_of_mul (hι ▸ neg_ne_zero.mpr one_ne_zero)
    refine ⟨hne.symm, ι * r, mul_ne_zero hι0 hr0, ?_⟩
    rw [mul_pow, hι2, hr, neg_one_mul, neg_sub]⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `paleySRGGraph`. -/
instance instDecidableRelPaleySRGGraphAdj (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) : DecidableRel (paleySRGGraph F hq).Adj :=
  fun u w => inferInstanceAs (Decidable (u ≠ w ∧ ∃ r : F, r ≠ 0 ∧ r ^ 2 = w - u))

private theorem paley_two_ne_zero (F : Type u) [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : (2 : F) ≠ 0 := by
  have hchar2 : ringChar F ≠ 2 := fun hc => by
    have heven := FiniteField.even_card_of_char_two hc
    omega
  intro h20
  have hdvd : ringChar F ∣ 2 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa only [Nat.cast_ofNat] using h20)
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hp.ne_one h1
  · exact hchar2 h2

private theorem paley_sq_fiber_eq_pair (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (h2ne0 : (2 : F) ≠ 0) {r : F} (hr0 : r ≠ 0) :
    (Finset.univ.filter fun x : F => x ≠ 0 ∧ x ^ 2 = r ^ 2) = {r, -r} ∧
      ({r, -r} : Finset F).card = 2 := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_sq_iff_eq_or_eq_neg,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => h.right, fun h => ⟨?_, h⟩⟩
    rcases h with rfl | rfl
    · exact hr0
    · exact neg_ne_zero.mpr hr0
  · refine Finset.card_pair fun h => ?_
    have h2r : (2 : F) * r = 0 := by linear_combination h
    exact mul_ne_zero h2ne0 hr0 h2r

/-- Exact `4`-to-`1` count of common neighbors in `paleySRGGraph` via the bijection
`(x, y) ↦ x + y` from nonzero solutions of `x² - y² = w - u` to `{a ≠ 0 | a² ≠ ±(w - u)}`. -/
private theorem paley_four_mul_commonNeighborCard (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 1) {u w : F} (hne : u ≠ w) :
    4 * commonNeighborCard (paleySRGGraph F hq) u w =
      ((Finset.univ.erase (0 : F)).filter fun a => a ^ 2 ≠ w - u ∧ a ^ 2 ≠ -(w - u)).card := by
  have h2ne0 : (2 : F) ≠ 0 := paley_two_ne_zero F hq
  let nz : Finset F := Finset.univ.erase 0
  let d : F := w - u
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
  let P : Finset (F × F) := (nz ×ˢ nz).filter fun p => p.fst ^ 2 - p.snd ^ 2 = d
  let CN : Finset F := Finset.univ.filter fun z =>
    (paleySRGGraph F hq).Adj u z ∧ (paleySRGGraph F hq).Adj w z
  -- Each common neighbor `z` lifts to `4` sign choices `(±x₀, ±y₀)` in `P`.
  have h4CN : 4 * CN.card = P.card := by
    have hfib : P.card = ∑ z ∈ CN, (P.filter fun p => u + p.fst ^ 2 = z).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
      have hp' : p ∈ P := hp
      dsimp only [P, nz] at hp'
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at hp'
      obtain ⟨⟨hx0, hy0⟩, hxy⟩ := hp'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, p.fst, hx0, ?_⟩,
        ⟨?_, p.snd, hy0, ?_⟩⟩
      · intro h
        have h0 : p.fst ^ 2 = 0 := by linear_combination -h
        exact pow_ne_zero 2 hx0 h0
      · ring
      · intro h
        have hw_eq : w = u + p.fst ^ 2 := h
        have hy2 : p.snd ^ 2 = 0 := by
          dsimp only [d] at hxy
          linear_combination -hxy - hw_eq
        exact pow_ne_zero 2 hy0 hy2
      · dsimp only [d] at hxy
        linear_combination -hxy
    have hterm : ∀ z ∈ CN, (P.filter fun p => u + p.fst ^ 2 = z).card = 4 := by
      intro z hz
      have hz' : z ∈ CN := hz
      dsimp only [CN] at hz'
      rw [Finset.mem_filter] at hz'
      obtain ⟨_, ⟨_, x₀, hx₀, hx₀_sq⟩, ⟨_, y₀, hy₀, hy₀_sq⟩⟩ := hz'
      obtain ⟨hpair_x, hcard_x⟩ := paley_sq_fiber_eq_pair F h2ne0 hx₀
      obtain ⟨hpair_y, hcard_y⟩ := paley_sq_fiber_eq_pair F h2ne0 hy₀
      have hset : (P.filter fun p => u + p.fst ^ 2 = z) =
          ({x₀, -x₀} : Finset F) ×ˢ ({y₀, -y₀} : Finset F) := by
        ext ⟨x, y⟩
        dsimp only [P, nz]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        have hpx := Finset.ext_iff.mp hpair_x x
        have hpy := Finset.ext_iff.mp hpair_y y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpx hpy
        rw [← hpx, ← hpy, hx₀_sq, hy₀_sq]
        refine ⟨fun ⟨⟨⟨hx, hy⟩, hdiff⟩, hux⟩ =>
          ⟨⟨hx, by linear_combination hux⟩,
            ⟨hy, by
              dsimp only [d] at hdiff
              linear_combination hux - hdiff⟩⟩,
          fun ⟨⟨hx, hzx⟩, ⟨hy, hzw⟩⟩ =>
            ⟨⟨⟨hx, hy⟩, by
              dsimp only [d]
              linear_combination hzx - hzw⟩,
              by linear_combination hzx⟩⟩
      rw [hset, Finset.card_product, hcard_x, hcard_y]
    rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Biject `P` onto `Aset = {a ≠ 0 | a² ≠ ±d}` via `(x, y) ↦ x + y`.
  let Aset : Finset F := nz.filter fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d
  have hPA : P.card = Aset.card := by
    refine Finset.card_bij (fun p _ => p.fst + p.snd) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      dsimp only [P, nz] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at hp
      obtain ⟨⟨hx0, hy0⟩, hxy⟩ := hp
      have hprod : (x + y) * (x - y) = d := by linear_combination hxy
      have ha0 : x + y ≠ 0 := left_ne_zero_of_mul (hprod ▸ hd0)
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩, ?_, ?_⟩
      · intro had
        have hsub : x - y = x + y :=
          mul_left_cancel₀ ha0 (by linear_combination hprod - had)
        exact mul_ne_zero h2ne0 hy0 (by linear_combination -hsub)
      · intro hand
        have hsub : x - y = -(x + y) :=
          mul_left_cancel₀ ha0 (by linear_combination hprod + hand)
        exact mul_ne_zero h2ne0 hx0 (by linear_combination hsub)
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hsum_eq
      dsimp only [P, nz] at hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, and_true] at hp₁ hp₂
      have hp1 : (x₁ + y₁) * (x₁ - y₁) = d := by linear_combination hp₁.right
      have hp2 : (x₂ + y₂) * (x₂ - y₂) = d := by linear_combination hp₂.right
      have ha0 : x₁ + y₁ ≠ 0 := left_ne_zero_of_mul (hp1 ▸ hd0)
      have hdiff_eq : x₁ - y₁ = x₂ - y₂ :=
        mul_left_cancel₀ ha0 (hp1.trans (hp2.symm.trans (by rw [hsum_eq])))
      exact Prod.ext
        (mul_left_cancel₀ h2ne0 (by linear_combination hsum_eq + hdiff_eq))
        (mul_left_cancel₀ h2ne0 (by linear_combination hsum_eq - hdiff_eq))
    · intro a ha
      dsimp only [Aset, nz] at ha
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha
      obtain ⟨ha0, had, hand⟩ := ha
      let x := (2 : F)⁻¹ * (a + d * a⁻¹)
      let y := (2 : F)⁻¹ * (a - d * a⁻¹)
      refine ⟨(x, y), ?_, ?_⟩
      · dsimp only [P, nz]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro hx0
          have h2x : a * ((2 : F) * x) = a ^ 2 + d := by
            dsimp only [x]
            field_simp [h2ne0, ha0]
          rw [hx0, mul_zero] at h2x
          exact hand (by linear_combination -h2x)
        · intro hy0
          have h2y : a * ((2 : F) * y) = a ^ 2 - d := by
            dsimp only [y]
            field_simp [h2ne0, ha0]
          rw [hy0, mul_zero] at h2y
          exact had (by linear_combination -h2y)
        · dsimp only [x, y]
          field_simp [h2ne0, ha0]
          ring
      · dsimp only [x, y]
        field_simp [h2ne0]
        ring
  exact h4CN.trans hPA

/-- Every Paley graph on a finite field `F` with `|F| % 4 = 1` (automatically `|F| ≥ 5`) is
strongly regular with conference parameters `(q, (q - 1) / 2, (q - 5) / 4, (q - 1) / 4)`. -/
theorem isStronglyRegular_paleySRGGraph (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    IsStronglyRegular (paleySRGGraph F hq) (Fintype.card F)
      ((Fintype.card F - 1) / 2) ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) := by
  have hq5 : 5 ≤ Fintype.card F := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have h2ne0 : (2 : F) ≠ 0 := paley_two_ne_zero F hq
  let SqSet : Finset F := Finset.univ.filter fun a : F => ∃ r : F, r ≠ 0 ∧ r ^ 2 = a
  let nz : Finset F := Finset.univ.erase 0
  have hSq_card : 2 * SqSet.card = Fintype.card F - 1 := by
    have hnz : nz.card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hfib : nz.card = ∑ a ∈ SqSet, (nz.filter fun x => x ^ 2 = a).card := by
      refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
      have hx' : x ∈ nz := hx
      rw [Finset.mem_erase] at hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx'.left, rfl⟩
    have hterm : ∀ a ∈ SqSet, (nz.filter fun x => x ^ 2 = a).card = 2 := by
      intro a ha
      obtain ⟨_, r, hr0, rfl⟩ := Finset.mem_filter.mp ha
      obtain ⟨hpair, hcard⟩ := paley_sq_fiber_eq_pair F h2ne0 hr0
      have heq : (nz.filter fun x => x ^ 2 = r ^ 2) = {r, -r} := by
        rw [← hpair]
        ext x
        simp [nz]
      rw [heq, hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hfib
    rw [hfib] at hnz
    omega
  obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
  have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
  have hι0 : ι ≠ 0 := left_ne_zero_of_mul (hι ▸ neg_ne_zero.mpr one_ne_zero)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- Degree regularity: `N(u) = u + SqSet`.
    intro u
    have hnb : (paleySRGGraph F hq).neighborFinset u =
        SqSet.map ⟨fun a => u + a, add_right_injective u⟩ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      dsimp only [SqSet]
      simp only [paleySRGGraph, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, r, hr0, hr⟩ => ⟨w - u, ⟨r, hr0, hr⟩, add_sub_cancel u w⟩, ?_⟩
      rintro ⟨a, ⟨r, hr0, rfl⟩, rfl⟩
      refine ⟨fun h => ?_, r, hr0, by ring⟩
      have h0 : r ^ 2 = 0 := by linear_combination -h
      exact pow_ne_zero 2 hr0 h0
    rw [← (paleySRGGraph F hq).card_neighborFinset_eq_degree, hnb, Finset.card_map]
    omega
  · -- Adjacent vertices: exactly four roots `{±r₀, ±ι r₀}` satisfy `a² = ±(w - u)`.
    intro u w hadj
    obtain ⟨hne, r₀, hr₀, hr₀_sq⟩ := hadj
    let d : F := w - u
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
    have h4 := paley_four_mul_commonNeighborCard F hq hne
    let Aset : Finset F := nz.filter fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d
    let Bad : Finset F := nz.filter fun a => a ^ 2 = d ∨ a ^ 2 = -d
    have hpartA : Aset.card + Bad.card = Fintype.card F - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := nz) (p := fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d)
      have h2 : (nz.filter fun a => ¬(a ^ 2 ≠ d ∧ a ^ 2 ≠ -d)) = Bad := by
        ext a
        simp only [Bad, Finset.mem_filter, not_and_or, Classical.not_not]
      rw [h2, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at h1
      exact h1
    have hBad4 : Bad.card = 4 := by
      obtain ⟨hpair1, hcard1⟩ := paley_sq_fiber_eq_pair F h2ne0 hr₀
      obtain ⟨hpair2, hcard2⟩ := paley_sq_fiber_eq_pair F h2ne0 (mul_ne_zero hι0 hr₀)
      have hBunion : Bad = {r₀, -r₀} ∪ {ι * r₀, -(ι * r₀)} := by
        ext a
        have hp1 := Finset.ext_iff.mp hpair1 a
        have hp2 := Finset.ext_iff.mp hpair2 a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_pow, hι2, hr₀_sq,
          neg_one_mul] at hp1 hp2
        dsimp only [Bad, nz, d]
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_union, ← hp1, ← hp2]
        tauto
      have hdisj : Disjoint ({r₀, -r₀} : Finset F) {ι * r₀, -(ι * r₀)} := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        have hs1 : a ^ 2 = d := by
          rcases Finset.mem_insert.mp ha₁ with rfl | h
          · exact hr₀_sq
          · rw [Finset.mem_singleton.mp h, neg_sq]
            exact hr₀_sq
        have hs2 : a ^ 2 = -d := by
          rcases Finset.mem_insert.mp ha₂ with rfl | h
          · rw [mul_pow, hι2, hr₀_sq, neg_one_mul]
          · rw [Finset.mem_singleton.mp h, neg_sq, mul_pow, hι2, hr₀_sq, neg_one_mul]
        exact mul_ne_zero h2ne0 hd0 (by linear_combination -hs1 + hs2)
      rw [hBunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
    have h4A : 4 * commonNeighborCard (paleySRGGraph F hq) u w = Aset.card := h4
    omega
  · -- Non-adjacent distinct vertices: neither `w - u` nor `-(w - u)` is a nonzero square.
    intro u w hne hnadj
    have h4 := paley_four_mul_commonNeighborCard F hq hne
    have hA_eq : (nz.filter fun a => a ^ 2 ≠ w - u ∧ a ^ 2 ≠ -(w - u)) = nz := by
      refine Finset.filter_eq_self.mpr fun a ha => ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).left
      refine ⟨fun had => hnadj ⟨hne, a, ha0, had⟩, fun hand => hnadj ⟨hne, ι * a,
        mul_ne_zero hι0 ha0, by rw [mul_pow, hι2, hand, neg_one_mul, neg_neg]⟩⟩
    rw [hA_eq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at h4
    omega

end Cslib.Combinatorics.MooreAndFriendship
