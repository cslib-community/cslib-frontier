/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/Matrix/AbsoluteValue.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TwoErrorMinor
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Determinants of a low-rank matrix plus a small error, and of a unit modulo two

Two estimates on determinants used to compare tensor powers under a norm error and a divisible
error [OpenAI2026ArithmeticTensorGeometry, proof of Lemma 5.2, *Flattening ranks*].

* If `P` has rank at most `k`, its entries are at most `a` in absolute value, and the entries of
  `L` are at most `b ≤ a`, then `|det (P + L)| ≤ 2 ^ N * N! * a ^ k * b ^ (N - k)` for `N` rows.
  Expand the determinant over the choice of rows from `P` or `L`. More than `k` rows of `P` are
  linearly dependent, and the remaining terms are bounded by Leibniz's formula with row weights.
* If `W' * W = 2 ^ v * u` with `u` odd and `v < e`, then `W + 2 ^ e N` is nonsingular for every
  integral `N`. Indeed `W' (W + 2 ^ e N) = 2 ^ v (u + 2 ^ (e - v) W' N)`, and the second factor
  reduces to the identity modulo two.

The paper bounds the determinant through singular values. Leibniz's formula, applied after the
row expansion, gives the same exponential rate.

## Main results

* `Cslib.ForMathlib.Matrix.abs_det_le_factorial_mul_prod`: Leibniz's bound with one weight per
  row.
* `Cslib.ForMathlib.Matrix.abs_det_add_le_of_rank_le`: the bound for a low-rank matrix plus a
  small error.
* `Cslib.ForMathlib.Matrix.det_add_two_pow_smul_ne_zero`: nonsingularity of `W + 2 ^ e N`.
* `Cslib.ForMathlib.Matrix.exists_rate_forall_eventually_not_kroneckerPow_approx`: a Kronecker
  power of a nonsingular integer matrix is not a low-rank matrix plus a small error plus a
  multiple of a large power of two.

## References

* [OpenAI2026ArithmeticTensorGeometry], Lemma 5.2 and its proof.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Leibniz's bound with row weights.** If every entry in row `i` is at most `w i` in absolute
value, then `|det A| ≤ N! * ∏ i, w i` for `N` rows. -/
theorem abs_det_le_factorial_mul_prod {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} {w : ι → R} (h : ∀ i j, |A i j| ≤ w i) :
    |A.det| ≤ (Fintype.card ι).factorial * ∏ i, w i := by
  rw [det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Perm ι, |Perm.sign σ • ∏ i, A (σ i) i| ≤ ∑ _σ : Perm ι, ∏ i, w i :=
        sum_le_sum fun σ _ => by
          have habs : |Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
            rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
          rw [habs, abs_prod, ← Equiv.prod_comp σ w]
          exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h _ _
    _ = (Fintype.card ι).factorial * ∏ i, w i := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- **A low-rank matrix plus a small error.** If `P` has rank at most `k ≤ N` for `N` rows, the
entries of `P` are at most `a` and those of `L` at most `b`, with `0 ≤ b ≤ a`, then
`|det (P + L)| ≤ 2 ^ N * N! * a ^ k * b ^ (N - k)`. -/
theorem abs_det_add_le_of_rank_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P L : Matrix ι ι K} {k : ℕ} {a b : K} (hk : P.rank ≤ k) (hkN : k ≤ Fintype.card ι)
    (hb : 0 ≤ b) (hba : b ≤ a) (hP : ∀ i j, |P i j| ≤ a) (hL : ∀ i j, |L i j| ≤ b) :
    |(P + L).det| ≤
      2 ^ Fintype.card ι * (Fintype.card ι).factorial * a ^ k * b ^ (Fintype.card ι - k) := by
  have hterm (s : Finset ι) : |(Matrix.of (s.piecewise P L)).det| ≤
      (Fintype.card ι).factorial * (a ^ k * b ^ (Fintype.card ι - k)) := by
    rcases lt_or_ge k s.card with hs | hs
    · rw [det_piecewise_eq_zero_of_rank_lt P L (hk.trans_lt hs), abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (hb.trans hba) _) (pow_nonneg hb _))
    refine (abs_det_le_factorial_mul_prod (w := fun i => if i ∈ s then a else b)
      fun i j => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, hP, hL]
    have hprod : ∏ i, (if i ∈ s then a else b) = a ^ s.card * b ^ (Fintype.card ι - s.card) := by
      rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
        filter_mem_eq_inter, univ_inter, card_sdiff_of_subset s.subset_univ, card_univ]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    have ha : 0 ≤ a := hb.trans hba
    calc ∏ i, (if i ∈ s then a else b)
        = a ^ s.card * (b ^ t * b ^ (Fintype.card ι - (s.card + t))) := by
          rw [hprod, ← pow_add]
          congr 2
          omega
      _ ≤ a ^ s.card * (a ^ t * b ^ (Fintype.card ι - (s.card + t))) := by gcongr
      _ = a ^ (s.card + t) * b ^ (Fintype.card ι - (s.card + t)) := by ring
  rw [det_add_eq_sum_piecewise]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => hterm s).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- **Nonsingularity modulo two.** If `W' * W = 2 ^ v * u` with `u` odd and `v < e`, then
`W + 2 ^ e N` is nonsingular for every integral matrix `N`. -/
theorem det_add_two_pow_smul_ne_zero {W W' N : Matrix ι ι ℤ} {u : ℤ} {v e : ℕ} (hu : Odd u)
    (hW : W' * W = (2 ^ v * u) • (1 : Matrix ι ι ℤ)) (he : v < e) :
    (W + (2 : ℤ) ^ e • N).det ≠ 0 := by
  set Q : Matrix ι ι ℤ := u • 1 + (2 : ℤ) ^ (e - v) • (W' * N) with hQ
  have hfac : W' * (W + (2 : ℤ) ^ e • N) = (2 : ℤ) ^ v • Q := by
    rw [Matrix.mul_add, hW, Matrix.mul_smul, hQ, smul_add, smul_smul, smul_smul, ← pow_add,
      Nat.add_sub_cancel' he.le, mul_smul]
  have hQ2 : (Int.castRingHom (ZMod 2)).mapMatrix Q = 1 := by
    have hfu : Int.castRingHom (ZMod 2) u = 1 := (ZMod.intCast_eq_one_iff_odd).2 hu
    have hf2 : Int.castRingHom (ZMod 2) 2 = 0 := rfl
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, hQ, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
      _root_.Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, map_pow, hfu, hf2,
      zero_pow (Nat.sub_ne_zero_of_lt he), zero_mul, add_zero, one_mul]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  have hdetQ : Q.det ≠ 0 := fun h0 => by
    have := (Int.castRingHom (ZMod 2)).map_det Q
    rw [h0, map_zero, hQ2, det_one] at this
    exact zero_ne_one this
  have hprod : W'.det * (W + (2 : ℤ) ^ e • N).det ≠ 0 := by
    rw [← det_mul, hfac, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)) hdetQ
  exact right_ne_zero_of_mul hprod

/-! ### Kronecker powers -/

/-- A nonzero integer is a power of two times an odd integer. -/
private theorem exists_eq_two_pow_mul_odd {z : ℤ} (hz : z ≠ 0) :
    ∃ (v : ℕ) (u : ℤ), Odd u ∧ z = 2 ^ v * u := by
  obtain ⟨v, m, hm, hz'⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hz)
  rcases Int.natAbs_eq z with h | h
  · exact ⟨v, m, hm.natCast, by rw [h, hz']; push_cast; ring⟩
  · exact ⟨v, -m, hm.natCast.neg, by rw [h, hz']; push_cast; ring⟩

/-- If `det A = 2 ^ v * u` with `u` odd and `n * v < e`, then the `n`-th Kronecker power of `A`
stays nonsingular after adding any integral multiple of `2 ^ e`. -/
theorem det_kroneckerPow_add_two_pow_smul_ne_zero {A : Matrix ι ι ℤ} {u : ℤ} {v n e : ℕ}
    (hu : Odd u) (hA : A.det = 2 ^ v * u) (he : n * v < e) (N : Matrix (Fin n → ι) (Fin n → ι) ℤ) :
    (kroneckerPow A n + (2 : ℤ) ^ e • N).det ≠ 0 :=
  det_add_two_pow_smul_ne_zero (W' := kroneckerPow (adjugate A) n) hu.pow
    (by rw [← kroneckerPow_mul, adjugate_mul, hA, kroneckerPow_smul, kroneckerPow_one_matrix,
      mul_pow, ← pow_mul, mul_comm v n])
    he

/-- **Kronecker powers of a nonsingular integral matrix resist low-rank approximation modulo high
powers of two.** Let `A` be a nonsingular integral `r × r` matrix, `D` a natural number and
`0 ≤ β` with `β s < r`. For some rate `c > 0` and every `Q`, the following fails for all large
`n`: `A^{⊗n} = P + L + 2 ^ (c n) N` with `N` integral, `rank P ≤ β ^ n s ^ n`, the entries of `P`
at most `Q ^ n` and those of `L` at most `D ^ n / 2 ^ (c n)` in absolute value.

This is the flattening argument in [OpenAI2026ArithmeticTensorGeometry, proof of Lemma 5.2]. -/
theorem exists_rate_forall_eventually_not_kroneckerPow_approx {r s : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) {β : ℚ} (hβ0 : 0 ≤ β) (hβ : β * s < r)
    (D : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ Q : ℚ, ∀ᶠ n in Filter.atTop,
      ∀ (P L : Matrix (Fin n → Fin r) (Fin n → Fin r) ℚ) (N : Matrix _ _ ℤ),
        (∀ i j, (kroneckerPow A n i j : ℚ) = P i j + L i j + 2 ^ (c * n) * N i j) →
        (P.rank : ℚ) ≤ β ^ n * s ^ n → (∀ i j, |P i j| ≤ Q ^ n) →
        (∀ i j, |L i j| ≤ D ^ n / 2 ^ (c * n)) → False := by
  obtain ⟨v, u, hu, hdet⟩ := exists_eq_two_pow_mul_odd hA
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    exact absurd hβ (not_lt.2 (by simpa using mul_nonneg hβ0 s.cast_nonneg))
  set c := v + 4 * r * (D + 1) with hc
  have h2c : (4 * r * (D + 1) : ℝ) ≤ 2 ^ c := by
    exact_mod_cast ((Nat.le_add_left _ v).trans_lt Nat.lt_two_pow_self).le
  refine ⟨c, Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos four_pos hr) D.succ_pos), fun Q => ?_⟩
  set Q1 : ℚ := max |Q| 1
  set ρ : ℝ := β * s / r
  have hρ1 : ρ < 1 := (div_lt_one (by exact_mod_cast hr)).2 (by exact_mod_cast hβ)
  have hlim : ∀ᶠ n in Filter.atTop, ρ ^ n * Real.log (4 * r * Q1) < Real.log 2 := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ1).mul_const
      (Real.log (4 * r * Q1))
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (Real.log_pos one_lt_two))
  filter_upwards [hlim, Filter.eventually_ge_atTop 1] with n hn hn1
  intro P L N hPLN hrank hP hL
  have hM := det_kroneckerPow_add_two_pow_smul_ne_zero hu hdet (e := c * n)
    (by rw [hc]; nlinarith [Nat.mul_pos (Nat.mul_pos four_pos hr) D.succ_pos]) (-N)
  have hcast :
      (Int.castRingHom ℚ).mapMatrix (kroneckerPow A n + (2 : ℤ) ^ (c * n) • -N) = P + L := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, _root_.Matrix.add_apply,
      _root_.Matrix.smul_apply, _root_.Matrix.neg_apply, smul_eq_mul, eq_intCast, Int.cast_add,
      Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, hPLN]
    ring
  set b : ℚ := ((D + 1) / 2 ^ c) ^ n with hb
  have hb1 : b ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by
    exact_mod_cast (show (D + 1 : ℝ) ≤ 2 ^ c by nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr])))
  have hQ1 : 1 ≤ Q1 ^ n := one_le_pow₀ (le_max_right _ _)
  have hbound := abs_det_add_le_of_rank_le (k := P.rank) le_rfl (rank_le_card_height P)
    (by positivity) (hb1.trans hQ1) (fun i j => (hP i j).trans ((le_abs_self _).trans
      (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n)))
    fun i j => (hL i j).trans (by
      calc (D : ℚ) ^ n / 2 ^ (c * n) ≤ (D + 1) ^ n / 2 ^ (c * n) := by gcongr; linarith
        _ = b := by rw [hb, div_pow, ← pow_mul])
  have h1 : (1 : ℚ) ≤ |(P + L).det| := by
    rw [← hcast, ← RingHom.map_det, eq_intCast]
    exact_mod_cast Int.one_le_abs hM
  have hcard : Fintype.card (Fin n → Fin r) = r ^ n := by simp
  have hkR : P.rank ≤ r ^ n := hcard ▸ rank_le_card_height P
  rw [hcard] at hbound
  have hX : (1 : ℝ) ≤ 2 ^ (r ^ n) * ((r ^ n).factorial : ℝ) * ((Q1 : ℝ) ^ n) ^ P.rank *
      (((D + 1) / 2 ^ c) ^ n) ^ (r ^ n - P.rank) := by
    have h := h1.trans hbound
    rw [hb] at h
    have h' := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h'
    exact h'
  have hQ1r : (1 : ℝ) ≤ Q1 := by exact_mod_cast le_max_right |Q| 1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog := Real.log_nonneg hX
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Nat.cast_sub hkR] at hlog
  have hfact : Real.log ((r ^ n).factorial : ℝ) ≤ (r ^ n : ℕ) * (n * Real.log r) := by
    rw [← Real.log_pow, ← Nat.cast_pow, ← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow _)
  have hDc : Real.log ((D + 1) / 2 ^ c) ≤ -(2 * Real.log 2 + Real.log r) := by
    have h4 : Real.log (4 * r) = 2 * Real.log 2 + Real.log r := by
      rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Nat.cast_ofNat]
    rw [← h4, ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [h2c, show ((D : ℝ) + 1) * (4 * r) = 4 * r * (D + 1) by ring]
  have hQ2 : Real.log (4 * r * Q1) = 2 * Real.log 2 + Real.log r + Real.log Q1 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hRk : (0 : ℝ) ≤ ((r ^ n : ℕ) - P.rank) * n := mul_nonneg
    (sub_nonneg.2 (by exact_mod_cast hkR)) (by positivity)
  have key : (n : ℝ) * ((r ^ n : ℕ) * Real.log 2) ≤ n * (P.rank * Real.log (4 * r * Q1)) := by
    rw [hQ2]
    nlinarith [mul_le_mul_of_nonneg_left hDc hRk, mul_le_mul_of_nonneg_right hn1'
      (mul_nonneg (Nat.cast_nonneg (r ^ n)) hL2)]
  have hrank' : (P.rank : ℝ) ≤ β ^ n * s ^ n := by exact_mod_cast hrank
  have hlogQ : 0 ≤ Real.log (4 * r * Q1) := Real.log_nonneg (by nlinarith)
  have hfin : (r : ℝ) ^ n * Real.log 2 ≤ r ^ n * (ρ ^ n * Real.log (4 * r * Q1)) := by
    rw [div_pow, mul_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    calc (r : ℝ) ^ n * Real.log 2 ≤ P.rank * Real.log (4 * r * Q1) := by
          exact_mod_cast le_of_mul_le_mul_left key (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hrank' hlogQ
  exact absurd (le_of_mul_le_mul_left hfin (by positivity)) (not_le.2 hn)

end Cslib.ForMathlib.Matrix
