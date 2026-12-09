/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Fundamental Imaginary Quadratic Orders, HNF Ideals, and Ideal Class Group

Strictly computable (`0 noncomputable`), zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) foundation for the zero-Dirichlet proof of Legendre–Gauss's
three-square theorem:

* Gauss–Serret–Brahmagupta pigeonhole solver for `X^2 + n Y^2 = a₀ W^2`.
* Fundamental imaginary quadratic order `QuadOrder n = ℤ[ω]` (`ω² = qT n * ω - qM0 n`).
* Hermite normal form ideals `span {s} * primIdeal n a r`, ideal invertibility and cancellation,
  coprime/bounded class representatives, and the finite abelian ideal class group `QuadClassGrp`.

## Main definitions

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal.QuadOrder`,
  `primIdeal`, `conjIdeal`, `QuadNZ`, `QuadClassGrp`, `quadClassCommGroup`.

## Main results

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal.gauss_serret_brahmagupta_solve`,
  `exists_hnf_of_ne_bot`, `primIdeal_mul_conjIdeal`, `exists_coprime_primIdeal_in_class`,
  `exists_bounded_primIdeal_in_class`, `quadClassGrp_finite`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal

open scoped BigOperators Pointwise

/-! ### 1. Squarefree decomposition, CRT squares, and Gauss–Serret–Brahmagupta box -/

/-- A squarefree natural number `> 1` is not a perfect square. -/
theorem not_isSquare_of_squarefree_gt_one {k : ℕ} (hk : 1 < k) (hsf : Squarefree k) :
    ¬ IsSquare k := by
  rintro ⟨r, rfl⟩
  have hr1 : r = 1 := Nat.isUnit_iff.mp (hsf r dvd_rfl)
  subst hr1; omega

/-- Every positive natural number factors as `m = s^2 * m₀` with `m₀` squarefree. -/
theorem exists_sq_mul_squarefree {m : ℕ} (hm : 1 ≤ m) :
    ∃ s m₀ : ℕ, 1 ≤ s ∧ 1 ≤ m₀ ∧ Squarefree m₀ ∧ m = s * s * m₀ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hsf : Squarefree m
    · exact ⟨1, m, le_rfl, hm, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, k, rfl⟩ := hsf
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
      have hk_lt : k < p * p * k := by
        have hp2' : 2 ≤ p := hp.two_le
        have hpp : 4 ≤ p * p := by nlinarith
        have hmul : 4 * k ≤ p * p * k := Nat.mul_le_mul_right k hpp
        omega
      obtain ⟨s, m₀, hs1, hm₀1, hsf₀, hk_eq⟩ := ih k hk_lt hk1
      exact ⟨p * s, m₀, Nat.mul_pos hp.pos hs1, hm₀1, hsf₀, by rw [hk_eq]; ring⟩

/-- Integer Bézout identity for coprime natural numbers. -/
theorem int_bezout_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (1 : ℤ) = (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) := by
  have h := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
  rwa [show Int.gcd (a : ℤ) (b : ℤ) = 1 from by exact_mod_cast hcop.gcd_eq_one] at h

/-- CRT helper: for any squarefree `m ≥ 1`, if `a : ℤ` is a square modulo every prime `p ∣ m`,
then there exists `z : ℤ` with `(m : ℤ) ∣ z ^ 2 - a`. -/
theorem exists_sq_mod_of_squarefree {m : ℕ} (hm : 1 ≤ m) (hsf : Squarefree m) {a : ℤ}
    (hloc : ∀ p : ℕ, p.Prime → p ∣ m → ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 - a) :
    ∃ z : ℤ, (m : ℤ) ∣ z ^ 2 - a := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, one_dvd _⟩
    obtain ⟨p, hp, m', rfl⟩ := Nat.exists_prime_and_dvd hm1
    have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm; omega)
    have hcop : Nat.Coprime p m' :=
      hp.coprime_iff_not_dvd.mpr fun hdvd => hp.not_isUnit (hsf p (mul_dvd_mul_left p hdvd))
    have hm'_lt : m' < p * m' := by have := hp.two_le; nlinarith
    obtain ⟨z₁, hz₁⟩ := hloc p hp (dvd_mul_right p m')
    obtain ⟨z₂, hz₂⟩ := ih m' hm'_lt hm'1 hsf.of_mul_right fun q hq hqm' =>
      hloc q hq (hqm'.trans (dvd_mul_left m' p))
    have hbez := int_bezout_coprime hcop
    let z : ℤ := z₁ * ((m' : ℤ) * Int.gcdB (p : ℤ) (m' : ℤ)) +
      z₂ * ((p : ℤ) * Int.gcdA (p : ℤ) (m' : ℤ))
    have hzp : (p : ℤ) ∣ z - z₁ :=
      ⟨Int.gcdA (p : ℤ) (m' : ℤ) * (z₂ - z₁), by dsimp only [z]; linear_combination -z₁ * hbez⟩
    have hzm' : (m' : ℤ) ∣ z - z₂ :=
      ⟨Int.gcdB (p : ℤ) (m' : ℤ) * (z₁ - z₂), by dsimp only [z]; linear_combination -z₂ * hbez⟩
    have hp_sq : (p : ℤ) ∣ z ^ 2 - a := by
      rw [show z ^ 2 - a = (z - z₁) * (z + z₁) + (z₁ ^ 2 - a) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hzp _) hz₁
    have hm'_sq : (m' : ℤ) ∣ z ^ 2 - a := by
      rw [show z ^ 2 - a = (z - z₂) * (z + z₂) + (z₂ ^ 2 - a) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hzm' _) hz₂
    have hcopZ : IsCoprime (p : ℤ) (m' : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hcop.gcd_eq_one
    exact ⟨z, by rw [Nat.cast_mul]; exact hcopZ.mul_dvd hp_sq hm'_sq⟩

private theorem fin_diff_sq_lt_of_squarefree {k : ℕ} (hk : 1 < k) (hsf : Squarefree k)
    (i j : Fin (Nat.sqrt k + 1)) : ((i.val : ℤ) - j.val) ^ 2 < (k : ℤ) := by
  have h1 : -((Nat.sqrt k : ℤ)) ≤ (i.val : ℤ) - j.val ∧
      (i.val : ℤ) - j.val ≤ (Nat.sqrt k : ℤ) := by
    have := i.isLt; have := j.isLt; omega
  have hlt : (Nat.sqrt k) ^ 2 < k :=
    lt_of_le_of_ne (by simpa [sq] using Nat.sqrt_le k) fun heq =>
      not_isSquare_of_squarefree_gt_one hk hsf ⟨Nat.sqrt k, by rw [← sq]; exact heq.symm⟩
  have h3 : ((Nat.sqrt k : ℤ) ^ 2) < (k : ℤ) := by exact_mod_cast hlt
  nlinarith

private theorem gauss_serret_pigeonhole {n a₀ : ℕ} (hn5 : 5 ≤ n) (hsf_n : Squarefree n)
    (ha_gt1 : 1 < a₀) (hsf_a₀ : Squarefree a₀) (hcop : Nat.Coprime n a₀) (lam mu : ℤ) :
    ∃ X Y W : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ W ≠ 0) ∧
      (a₀ : ℤ) ∣ X - lam * Y ∧ (n : ℤ) ∣ X - mu * W ∧
      X ^ 2 < (n * a₀ : ℤ) ∧ Y ^ 2 < (a₀ : ℤ) ∧ W ^ 2 < (n : ℤ) := by
  have hsf_prod : Squarefree (n * a₀) := (Nat.squarefree_mul hcop).mpr ⟨hsf_n, hsf_a₀⟩
  let bx := Nat.sqrt (n * a₀); let by_ := Nat.sqrt a₀; let bw := Nat.sqrt n
  have hbx : n * a₀ < (bx + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n * a₀)
  have hby : a₀ < (by_ + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt a₀
  have hbw : n < (bw + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have : NeZero a₀ := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  have hcard_lt : Fintype.card (ZMod a₀ × ZMod n) <
      Fintype.card (Fin (bx + 1) × Fin (by_ + 1) × Fin (bw + 1)) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    have hsq : (a₀ * n) ^ 2 < ((bx + 1) * ((by_ + 1) * (bw + 1))) ^ 2 := by
      rw [show (a₀ * n) ^ 2 = (n * a₀) * a₀ * n by ring,
        show ((bx + 1) * ((by_ + 1) * (bw + 1))) ^ 2 =
          (bx + 1) ^ 2 * (by_ + 1) ^ 2 * (bw + 1) ^ 2 by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hbx hby) hbw
    by_contra hge; push Not at hge; have := Nat.pow_le_pow_left hge 2; omega
  let φ : Fin (bx + 1) × Fin (by_ + 1) × Fin (bw + 1) → ZMod a₀ × ZMod n :=
    fun p => (((p.fst.val : ZMod a₀) - (lam : ZMod a₀) * (p.snd.fst.val : ZMod a₀)),
      ((p.fst.val : ZMod n) - (mu : ZMod n) * (p.snd.snd.val : ZMod n)))
  obtain ⟨p₁, p₂, hp_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  refine ⟨(p₁.fst.val : ℤ) - p₂.fst.val, (p₁.snd.fst.val : ℤ) - p₂.snd.fst.val,
    (p₁.snd.snd.val : ℤ) - p₂.snd.snd.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hall; push Not at hall
    exact hp_ne (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congrArg Prod.fst hφ_eq; dsimp only [φ] at h1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]; linear_combination h1
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := congrArg Prod.snd hφ_eq; dsimp only [φ] at h1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]; linear_combination h1
  · simpa [Nat.cast_mul] using fin_diff_sq_lt_of_squarefree (by nlinarith) hsf_prod p₁.fst p₂.fst
  · exact fin_diff_sq_lt_of_squarefree ha_gt1 hsf_a₀ p₁.snd.fst p₂.snd.fst
  · exact fin_diff_sq_lt_of_squarefree (by omega) hsf_n p₁.snd.snd p₂.snd.snd

/-- Gauss–Serret–Brahmagupta pigeonhole solver for `X^2 + n * Y^2 = a₀ * W^2`. -/
theorem gauss_serret_brahmagupta_solve {n a₀ : ℕ} (hn5 : 5 ≤ n) (hsf_n : Squarefree n)
    (ha₀_pos : 1 ≤ a₀) (hsf_a₀ : Squarefree a₀) (hcop : Nat.Coprime n a₀)
    {lam mu : ℤ} (hlam : (a₀ : ℤ) ∣ lam ^ 2 + (n : ℤ))
    (hmu : (n : ℤ) ∣ mu ^ 2 - (a₀ : ℤ)) :
    ∃ X Y W : ℤ, W ≠ 0 ∧ X ^ 2 + (n : ℤ) * Y ^ 2 = (a₀ : ℤ) * W ^ 2 := by
  by_cases ha1 : a₀ = 1
  · subst ha1; exact ⟨1, 0, 1, one_ne_zero, by ring⟩
  obtain ⟨X, Y, W, hXYZ_ne, ha0_dvd, hn_dvd, hX2, hY2, hW2⟩ :=
    gauss_serret_pigeonhole hn5 hsf_n (by omega) hsf_a₀ hcop lam mu
  have hL_a0 : (a₀ : ℤ) ∣ X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 := by
    rw [show X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 =
        (X - lam * Y) * (X + lam * Y) + (lam ^ 2 + (n : ℤ)) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 by ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left ha0_dvd _) (dvd_mul_of_dvd_left hlam _))
      (dvd_mul_right _ _)
  have hL_n : (n : ℤ) ∣ X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 := by
    rw [show X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 =
        (X - mu * W) * (X + mu * W) + (mu ^ 2 - (a₀ : ℤ)) * W ^ 2 + (n : ℤ) * Y ^ 2 by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hn_dvd _) (dvd_mul_of_dvd_left hmu _))
      (dvd_mul_right _ _)
  have hcopZ : IsCoprime (n : ℤ) (a₀ : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hcop.gcd_eq_one
  obtain ⟨k, hk⟩ : ((n * a₀ : ℕ) : ℤ) ∣ X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 := by
    rw [Nat.cast_mul]; exact hcopZ.mul_dvd hL_n hL_a0
  have hlow : -((n * a₀ : ℕ) : ℤ) < X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 := by
    push_cast; nlinarith [sq_nonneg X, sq_nonneg Y]
  have hhigh : X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 < 2 * ((n * a₀ : ℕ) : ℤ) := by
    push_cast; nlinarith [sq_nonneg W]
  have hk01 : k = 0 ∨ k = 1 := by
    have hpos : (0 : ℤ) < ((n * a₀ : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (by omega) ha₀_pos
    rw [hk] at hlow hhigh
    have : -1 < k := by nlinarith
    have : k < 2 := by nlinarith
    omega
  rcases hk01 with rfl | rfl
  · rw [mul_zero] at hk
    have hW_ne : W ≠ 0 := fun hW0 => by
      rw [hW0, zero_pow (by decide), mul_zero, sub_zero] at hk
      rcases hXYZ_ne with hX | hY | hW
      · nlinarith [sq_pos_of_ne_zero hX, sq_nonneg Y]
      · nlinarith [sq_pos_of_ne_zero hY, sq_nonneg X]
      · exact hW hW0
    exact ⟨X, Y, W, hW_ne, by linarith⟩
  · rw [mul_one, Nat.cast_mul] at hk
    refine ⟨X * W + (n : ℤ) * Y, X - Y * W, W ^ 2 + (n : ℤ), by nlinarith [sq_nonneg W], ?_⟩
    linear_combination (W ^ 2 + (n : ℤ)) * hk

/-! ### 2. Fundamental imaginary quadratic order `QuadOrder n` -/

/-- Trace parameter `t ∈ {0, 1}` of the fundamental quadratic order for `-n`. -/
@[expose] def qT (n : ℕ) : ℤ := if n % 8 = 3 then 1 else 0

/-- Norm parameter `m₀` of the generator `ω` of `QuadOrder n`. -/
@[expose] def qM0 (n : ℕ) : ℤ := if n % 8 = 3 then ((n + 1) / 4 : ℕ) else (n : ℕ)

/-- Discriminant `t² - 4 m₀` of `QuadOrder n`. -/
@[expose] def qDisc (n : ℕ) : ℤ := qT n ^ 2 - 4 * qM0 n

/-- Case split for the trace, generator norm, and discriminant of `QuadOrder n`. -/
theorem qDisc_eq {n : ℕ}
    (_hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    (n % 8 = 3 → qT n = 1 ∧ 4 * qM0 n = (n : ℤ) + 1 ∧ qDisc n = -(n : ℤ)) ∧
      (n % 8 ≠ 3 → qT n = 0 ∧ qM0 n = (n : ℤ) ∧ qDisc n = -4 * (n : ℤ)) := by
  constructor
  · intro h3; simp only [qT, qM0, qDisc, h3, ↓reduceIte]; refine ⟨trivial, ?_, ?_⟩ <;> omega
  · intro hn3; simp only [qT, qM0, qDisc, hn3, ↓reduceIte]; exact ⟨trivial, trivial, by ring⟩

/-- Fundamental imaginary quadratic order `ℤ[ω]` (`ω² = qT n * ω - qM0 n`) represented computably
as pairs `(u, v) : ℤ × ℤ` standing for `u + v * ω`. -/
@[ext]
structure QuadOrder (n : ℕ) where
  /-- Rational integer coordinate `u` in `u + v * ω`. -/
  u : ℤ
  /-- Coefficient `v` of `ω` in `u + v * ω`. -/
  v : ℤ
  deriving DecidableEq

/-- Zero element of `QuadOrder n`. -/
instance instZeroQuadOrder (n : ℕ) : Zero (QuadOrder n) := ⟨⟨0, 0⟩⟩
/-- Multiplicative identity of `QuadOrder n`. -/
instance instOneQuadOrder (n : ℕ) : One (QuadOrder n) := ⟨⟨1, 0⟩⟩
/-- Addition on `QuadOrder n`. -/
instance instAddQuadOrder (n : ℕ) : Add (QuadOrder n) :=
  ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
/-- Negation on `QuadOrder n`. -/
instance instNegQuadOrder (n : ℕ) : Neg (QuadOrder n) :=
  ⟨fun x => ⟨-x.u, -x.v⟩⟩
/-- Subtraction on `QuadOrder n`. -/
instance instSubQuadOrder (n : ℕ) : Sub (QuadOrder n) :=
  ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
/-- Multiplication on `QuadOrder n` using `ω² = qT n * ω - qM0 n`. -/
instance instMulQuadOrder (n : ℕ) : Mul (QuadOrder n) :=
  ⟨fun x y => ⟨x.u * y.u - qM0 n * x.v * y.v, x.u * y.v + x.v * y.u + qT n * x.v * y.v⟩⟩

/-- First coordinate of `0 : QuadOrder n`. -/
theorem qo_zero_u {n : ℕ} : (0 : QuadOrder n).u = 0 := rfl
/-- Second coordinate of `0 : QuadOrder n`. -/
theorem qo_zero_v {n : ℕ} : (0 : QuadOrder n).v = 0 := rfl
/-- First coordinate of `1 : QuadOrder n`. -/
theorem qo_one_u {n : ℕ} : (1 : QuadOrder n).u = 1 := rfl
/-- Second coordinate of `1 : QuadOrder n`. -/
theorem qo_one_v {n : ℕ} : (1 : QuadOrder n).v = 0 := rfl
/-- First coordinate of `x + y` in `QuadOrder n`. -/
theorem qo_add_u {n : ℕ} (x y : QuadOrder n) : (x + y).u = x.u + y.u := rfl
/-- Second coordinate of `x + y` in `QuadOrder n`. -/
theorem qo_add_v {n : ℕ} (x y : QuadOrder n) : (x + y).v = x.v + y.v := rfl
/-- First coordinate of `-x` in `QuadOrder n`. -/
theorem qo_neg_u {n : ℕ} (x : QuadOrder n) : (-x).u = -x.u := rfl
/-- Second coordinate of `-x` in `QuadOrder n`. -/
theorem qo_neg_v {n : ℕ} (x : QuadOrder n) : (-x).v = -x.v := rfl
/-- First coordinate of `x - y` in `QuadOrder n`. -/
theorem qo_sub_u {n : ℕ} (x y : QuadOrder n) : (x - y).u = x.u - y.u := rfl
/-- Second coordinate of `x - y` in `QuadOrder n`. -/
theorem qo_sub_v {n : ℕ} (x y : QuadOrder n) : (x - y).v = x.v - y.v := rfl
/-- First coordinate of `x * y` in `QuadOrder n`. -/
theorem qo_mul_u {n : ℕ} (x y : QuadOrder n) :
    (x * y).u = x.u * y.u - qM0 n * x.v * y.v := rfl
/-- Second coordinate of `x * y` in `QuadOrder n`. -/
theorem qo_mul_v {n : ℕ} (x y : QuadOrder n) :
    (x * y).v = x.u * y.v + x.v * y.u + qT n * x.v * y.v := rfl

/-- Commutative ring structure on `QuadOrder n`. -/
instance instCommRingQuadOrder (n : ℕ) : CommRing (QuadOrder n) where
  add_assoc x y z := by ext <;> simp only [qo_add_u, qo_add_v] <;> ring
  zero_add x := by ext <;> simp only [qo_add_u, qo_add_v, qo_zero_u, qo_zero_v] <;> ring
  add_zero x := by ext <;> simp only [qo_add_u, qo_add_v, qo_zero_u, qo_zero_v] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := by
    ext <;> simp only [qo_sub_u, qo_sub_v, qo_add_u, qo_add_v, qo_neg_u, qo_neg_v] <;> ring
  neg_add_cancel x := by
    ext <;> simp only [qo_add_u, qo_add_v, qo_neg_u, qo_neg_v, qo_zero_u, qo_zero_v] <;> ring
  add_comm x y := by ext <;> simp only [qo_add_u, qo_add_v] <;> ring
  mul_assoc x y z := by ext <;> simp only [qo_mul_u, qo_mul_v] <;> ring
  one_mul x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_one_u, qo_one_v] <;> ring
  mul_one x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_one_u, qo_one_v] <;> ring
  mul_comm x y := by ext <;> simp only [qo_mul_u, qo_mul_v] <;> ring
  left_distrib x y z := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_add_u, qo_add_v] <;> ring
  right_distrib x y z := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_add_u, qo_add_v] <;> ring
  zero_mul x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_zero_u, qo_zero_v] <;> ring
  mul_zero x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_zero_u, qo_zero_v] <;> ring

/-- Galois conjugation `u + v ω ↦ (u + t v) - v ω` on `QuadOrder n`. -/
@[expose] def qConj {n : ℕ} (x : QuadOrder n) : QuadOrder n :=
  ⟨x.u + qT n * x.v, -x.v⟩

/-- Galois conjugation as a ring endomorphism of `QuadOrder n`. -/
@[expose] def qConjHom (n : ℕ) : QuadOrder n →+* QuadOrder n where
  toFun := qConj
  map_one' := by ext <;> simp [qConj, qo_one_u, qo_one_v]
  map_mul' x y := by
    ext
    · change (x.u * y.u - qM0 n * x.v * y.v) + qT n * (x.u * y.v + x.v * y.u + qT n * x.v * y.v) =
        (x.u + qT n * x.v) * (y.u + qT n * y.v) - qM0 n * (-x.v) * (-y.v); ring
    · change -(x.u * y.v + x.v * y.u + qT n * x.v * y.v) =
        (x.u + qT n * x.v) * (-y.v) + (-x.v) * (y.u + qT n * y.v) + qT n * (-x.v) * (-y.v); ring
  map_zero' := by ext <;> simp [qConj, qo_zero_u, qo_zero_v]
  map_add' x y := by
    ext
    · change (x.u + y.u) + qT n * (x.v + y.v) = (x.u + qT n * x.v) + (y.u + qT n * y.v); ring
    · change -(x.v + y.v) = -x.v + -y.v; ring

/-- Conjugation is an involution on `QuadOrder n`. -/
theorem qConj_qConj {n : ℕ} (x : QuadOrder n) : qConj (qConj x) = x := by
  ext <;> dsimp only [qConj] <;> ring

/-- `QuadOrder n` is nontrivial. -/
instance instNontrivialQuadOrder (n : ℕ) : Nontrivial (QuadOrder n) :=
  ⟨⟨0, 1, fun h => Int.zero_ne_one (by simpa [qo_zero_u, qo_one_u] using congrArg QuadOrder.u h)⟩⟩

/-- Conjugation fixes `0`. -/
theorem qConj_zero {n : ℕ} : qConj (0 : QuadOrder n) = 0 := by
  ext <;> simp [qConj, qo_zero_u, qo_zero_v]

/-- Integer norm `N(u + v ω) = u² + t u v + m₀ v²`. -/
@[expose] def qNormZ {n : ℕ} (x : QuadOrder n) : ℤ :=
  x.u ^ 2 + qT n * x.u * x.v + qM0 n * x.v ^ 2

/-- The norm of `0` is `0`. -/
theorem qNormZ_zero {n : ℕ} : qNormZ (0 : QuadOrder n) = 0 := by
  simp [qNormZ, qo_zero_u, qo_zero_v]

/-- Multiplicativity of the integer norm `qNormZ`. -/
theorem qNormZ_mul {n : ℕ} (x y : QuadOrder n) :
    qNormZ (x * y) = qNormZ x * qNormZ y := by
  change (x.u * y.u - qM0 n * x.v * y.v) ^ 2 +
      qT n * (x.u * y.u - qM0 n * x.v * y.v) * (x.u * y.v + x.v * y.u + qT n * x.v * y.v) +
      qM0 n * (x.u * y.v + x.v * y.u + qT n * x.v * y.v) ^ 2 =
    (x.u ^ 2 + qT n * x.u * x.v + qM0 n * x.v ^ 2) *
      (y.u ^ 2 + qT n * y.u * y.v + qM0 n * y.v ^ 2)
  ring

/-- Product of an element with its conjugate equals its scalar norm. -/
theorem mul_qConj_eq {n : ℕ} (x : QuadOrder n) : x * qConj x = ⟨qNormZ x, 0⟩ := by
  ext
  · change x.u * (x.u + qT n * x.v) - qM0 n * x.v * (-x.v) =
      x.u ^ 2 + qT n * x.u * x.v + qM0 n * x.v ^ 2; ring
  · change x.u * (-x.v) + x.v * (x.u + qT n * x.v) + qT n * x.v * (-x.v) = 0; ring

/-- Completing the square for `4 * qNormZ x`. -/
theorem four_mul_qNormZ {n : ℕ} (x : QuadOrder n) :
    4 * qNormZ x = (2 * x.u + qT n * x.v) ^ 2 - qDisc n * x.v ^ 2 := by
  unfold qNormZ qDisc; ring

/-- Positivity of `qNormZ` on nonzero elements when `qDisc n < 0`. -/
theorem qNormZ_pos {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {x : QuadOrder n} (hx : x ≠ 0) : 0 < qNormZ x := by
  have hDneg : qDisc n < 0 := by
    obtain ⟨h3, hn3⟩ := qDisc_eq hmod
    by_cases h : n % 8 = 3
    · rw [(h3 h).right.right]; omega
    · rw [(hn3 h).right.right]; omega
  have h4 := four_mul_qNormZ x
  by_cases hv : x.v = 0
  · have hu : x.u ≠ 0 := fun hu0 => hx (QuadOrder.ext hu0 hv)
    rw [hv] at h4; nlinarith [sq_pos_of_ne_zero hu]
  · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg (2 * x.u + qT n * x.v)]

/-- Nonnegativity of `qNormZ` on `QuadOrder n`. -/
theorem qNormZ_nonneg {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (x : QuadOrder n) :
    0 ≤ qNormZ x := by
  by_cases hx : x = 0
  · subst hx; simp [qNormZ, qo_zero_u, qo_zero_v]
  · exact (qNormZ_pos hn5 hmod hx).le

/-- `QuadOrder n` has no zero divisors. -/
theorem quadOrder_mul_eq_zero {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {x y : QuadOrder n} (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra h; push Not at h
  have h1 := qNormZ_pos hn5 hmod h.left
  have h2 := qNormZ_pos hn5 hmod h.right
  have h0 : qNormZ (x * y) = 0 := by rw [hxy, qNormZ_zero]
  rw [qNormZ_mul] at h0; nlinarith

/-- Embedding of `ℤ` as scalar elements `⟨c, 0⟩` of `QuadOrder n`. -/
@[expose] def qScalar {n : ℕ} (c : ℤ) : QuadOrder n := ⟨c, 0⟩

/-- Scalar multiplication formula in `QuadOrder n`. -/
theorem qScalar_mul {n : ℕ} (c : ℤ) (x : QuadOrder n) :
    qScalar c * x = ⟨c * x.u, c * x.v⟩ := by
  ext <;> simp [qScalar, qo_mul_u, qo_mul_v]

/-- Product of two integer scalars in `QuadOrder n`. -/
theorem qScalar_mul_qScalar {n : ℕ} (a b : ℤ) :
    qScalar (n := n) a * qScalar b = qScalar (a * b) := by
  rw [qScalar_mul]; ext <;> simp [qScalar]

/-- Ideal four-way rearrangement `(A * B) * (C * D) = (A * C) * (B * D)`. -/
theorem ideal_mul_rearr4 {R : Type*} [CommRing R] (A B C D : Ideal R) :
    (A * B) * (C * D) = (A * C) * (B * D) := by
  rw [mul_assoc, ← mul_assoc B, mul_comm B C, mul_assoc, ← mul_assoc]

/-! ### 3. Primitive ideals, Hermite normal form, and invertibility -/

/-- Primitive ideal `⟨a, r + ω⟩` of `QuadOrder n`. -/
@[expose] def primIdeal (n : ℕ) (a : ℕ) (r : ℤ) : Ideal (QuadOrder n) :=
  Ideal.span ({qScalar (a : ℤ), ⟨r, 1⟩} : Set (QuadOrder n))

/-- A primitive ideal with `a ≥ 1` is nonzero. -/
theorem primIdeal_ne_bot {n a : ℕ} {r : ℤ} (ha : 1 ≤ a) : primIdeal n a r ≠ ⊥ := by
  intro h0
  have hmem : qScalar (a : ℤ) ∈ primIdeal n a r := Ideal.subset_span (Set.mem_insert _ _)
  rw [h0] at hmem
  have hq0 := Ideal.mem_bot.mp hmem
  have := congrArg QuadOrder.u hq0; change (a : ℤ) = 0 at this; omega

/-- Quotient ideal `{y | c * y ∈ J}` by a scalar `c : ℤ`. -/
@[expose] def idealDivScalar {n : ℕ} (c : ℤ) (J : Ideal (QuadOrder n)) : Ideal (QuadOrder n) where
  carrier := {y | qScalar c * y ∈ J}
  add_mem' {a b} ha hb := by
    change qScalar c * (a + b) ∈ J; rw [mul_add]; exact J.add_mem ha hb
  zero_mem' := by change qScalar c * 0 ∈ J; rw [mul_zero]; exact J.zero_mem
  smul_mem' w {y} hy := by
    change qScalar c * (w * y) ∈ J
    rw [show qScalar c * (w * y) = w * (qScalar c * y) by ring]
    exact J.mul_mem_left w hy

/-- Conjugate ideal `I.map (qConjHom n)`. -/
@[expose] def conjIdeal {n : ℕ} (I : Ideal (QuadOrder n)) : Ideal (QuadOrder n) :=
  I.map (qConjHom n)

/-- Ideal conjugation is an involution. -/
theorem conjIdeal_conjIdeal {n : ℕ} (I : Ideal (QuadOrder n)) :
    conjIdeal (conjIdeal I) = I := by
  unfold conjIdeal
  rw [Ideal.map_map, show (qConjHom n).comp (qConjHom n) = RingHom.id _ from
    RingHom.ext qConj_qConj, Ideal.map_id]

/-- Norm-ideal identity for a principal ideal: `span {γ} * conjIdeal (span {γ}) = span {N(γ)}`. -/
theorem span_singleton_mul_conjIdeal_eq_norm {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (γ : QuadOrder n) :
    Ideal.span ({γ} : Set (QuadOrder n)) * conjIdeal (Ideal.span ({γ} : Set (QuadOrder n))) =
      Ideal.span ({qScalar ((qNormZ γ).toNat : ℤ)} : Set (QuadOrder n)) := by
  unfold conjIdeal
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
  apply congrArg (fun z : QuadOrder n => Ideal.span ({z} : Set (QuadOrder n)))
  have hnn := qNormZ_nonneg hn5 hmod γ
  change γ * qConj γ = _; rw [mul_qConj_eq]
  ext <;> simp [qScalar, Int.toNat_of_nonneg hnn]

/-- Membership criterion for `primIdeal n a r` when `a ∣ r² + t r + m₀`. -/
theorem mem_primIdeal_iff {n a : ℕ} {r : ℤ}
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) (x : QuadOrder n) :
    x ∈ primIdeal n a r ↔ (a : ℤ) ∣ x.u - r * x.v := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · simp [qScalar]
      · simp
    · simp [qo_zero_u, qo_zero_v]
    · intro y z _ _ hy hz
      rw [show (y + z).u - r * (y + z).v = (y.u - r * y.v) + (z.u - r * z.v) by
        change (y.u + z.u) - r * (y.v + z.v) = _; ring]
      exact dvd_add hy hz
    · intro w y _ hy
      have hsub : (w * y).u - r * (w * y).v =
          (w.u - r * w.v) * (y.u - r * y.v) - (r ^ 2 + qT n * r + qM0 n) * w.v * y.v := by
        change (w.u * y.u - qM0 n * w.v * y.v) -
            r * (w.u * y.v + w.v * y.u + qT n * w.v * y.v) = _; ring
      rw [smul_eq_mul, hsub]
      exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _)
  · rintro ⟨k, hk⟩
    have hx_eq : x = qScalar k * qScalar (a : ℤ) + qScalar x.v * ⟨r, 1⟩ := by
      ext
      · change x.u = k * (a : ℤ) - qM0 n * 0 * 0 + (x.v * r - qM0 n * 0 * 1); linarith
      · change x.v = k * 0 + 0 * (a : ℤ) + qT n * 0 * 0 + (x.v * 1 + 0 * r + qT n * 0 * 1); ring
    rw [hx_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem scale_primIdeal_eq_span {n s a : ℕ} {r : ℤ} :
    Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r =
      Ideal.span ({qScalar ((s * a : ℕ) : ℤ), ⟨(s : ℤ) * r, (s : ℤ)⟩} : Set (QuadOrder n)) := by
  unfold primIdeal; rw [Ideal.span_mul_span]; congr 1; ext y
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨_, rfl, _, rfl | rfl, rfl⟩
    · left; rw [qScalar_mul]; ext <;> simp [qScalar]
    · right; rw [qScalar_mul]; ext <;> simp
  · rintro (rfl | rfl)
    · exact ⟨qScalar (s : ℤ), rfl, qScalar (a : ℤ), Or.inl rfl, by
        rw [qScalar_mul]; ext <;> simp [qScalar]⟩
    · exact ⟨qScalar (s : ℤ), rfl, ⟨r, 1⟩, Or.inr rfl, by rw [qScalar_mul]; ext <;> simp⟩

private theorem quadOrder_eq_hnf_comb {n s a : ℕ} {r kv ku : ℤ} {x : QuadOrder n}
    (hkv : x.v = (s : ℤ) * kv) (hku : x.u - r * x.v = ((s * a : ℕ) : ℤ) * ku) :
    x = qScalar ku * qScalar ((s * a : ℕ) : ℤ) + qScalar kv * ⟨(s : ℤ) * r, (s : ℤ)⟩ := by
  ext <;> rw [qScalar_mul, qScalar_mul]
  · change x.u = ku * ((s * a : ℕ) : ℤ) + kv * ((s : ℤ) * r); rw [hkv] at hku; linarith
  · change x.v = ku * 0 + kv * (s : ℤ); linarith

/-- Membership criterion for a scaled primitive ideal `span {s} * primIdeal n a r`. -/
theorem mem_scale_primIdeal_iff {n s a : ℕ} {r : ℤ}
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) (x : QuadOrder n) :
    x ∈ Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r ↔
      (s : ℤ) ∣ x.v ∧ ((s * a : ℕ) : ℤ) ∣ x.u - r * x.v := by
  rw [scale_primIdeal_eq_span]
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact ⟨dvd_zero _, by simp [qScalar]⟩
      · exact ⟨dvd_rfl, by simp [mul_comm]⟩
    · exact ⟨by simp [qo_zero_v], by simp [qo_zero_u, qo_zero_v]⟩
    · intro y z _ _ hy hz
      refine ⟨dvd_add hy.left hz.left, ?_⟩
      rw [show (y + z).u - r * (y + z).v = (y.u - r * y.v) + (z.u - r * z.v) by
        change (y.u + z.u) - r * (y.v + z.v) = _; ring]
      exact dvd_add hy.right hz.right
    · intro w y _ hy
      rcases hy.left with ⟨kv, hkv⟩
      have hsd : (s : ℤ) ∣ ((s * a : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right _ _
      have hsu : (s : ℤ) ∣ y.u - r * y.v := hsd.trans hy.right
      refine ⟨?_, ?_⟩
      · rw [smul_eq_mul, show (w * y).v =
            w.u * y.v + w.v * (y.u - r * y.v) + (r + qT n) * w.v * y.v by
          change w.u * y.v + w.v * y.u + qT n * w.v * y.v = _; ring]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hy.left _) (dvd_mul_of_dvd_right hsu _))
          (dvd_mul_of_dvd_right hy.left _)
      · rw [smul_eq_mul, show (w * y).u - r * (w * y).v =
            (w.u - r * w.v) * (y.u - r * y.v) - (r ^ 2 + qT n * r + qM0 n) * w.v * y.v by
          change (w.u * y.u - qM0 n * w.v * y.v) -
              r * (w.u * y.v + w.v * y.u + qT n * w.v * y.v) = _; ring]
        rcases hdiv with ⟨c, hc⟩
        exact dvd_sub (dvd_mul_of_dvd_right hy.right _)
          ⟨c * w.v * kv, by rw [hc, hkv, Nat.cast_mul]; ring⟩
  · rintro ⟨⟨kv, hkv⟩, ⟨ku, hku⟩⟩
    rw [quadOrder_eq_hnf_comb hkv hku]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem hnf_min_v {n : ℕ} {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (s : ℕ) (β : QuadOrder n), 1 ≤ s ∧ β ∈ I ∧ β.v = (s : ℤ) ∧
      (∀ x ∈ I, (s : ℤ) ∣ x.v) ∧ (∀ u : ℤ, (⟨u, 0⟩ : QuadOrder n) ∈ I → (s : ℤ) ∣ u) := by
  have hex_nz : ∃ x ∈ I, x ≠ 0 := by
    by_contra hall; push Not at hall; apply hI; ext x
    exact ⟨fun hx => Ideal.mem_bot.mpr (hall x hx), fun hx => (Ideal.mem_bot.mp hx) ▸ I.zero_mem⟩
  have hex_v : ∃ k : ℕ, 1 ≤ k ∧ ∃ x ∈ I, x.v = (k : ℤ) := by
    obtain ⟨x, hxI, hx0⟩ := hex_nz
    by_cases hv : x.v = 0
    · have hu : x.u ≠ 0 := fun hu0 => hx0 (QuadOrder.ext hu0 hv)
      let y := (⟨0, 1⟩ : QuadOrder n) * x
      have hyI : y ∈ I := I.mul_mem_left _ hxI
      have hyv : y.v = x.u := by change 0 * x.v + 1 * x.u + qT n * 1 * x.v = x.u; rw [hv]; ring
      by_cases hpos : 0 < x.u
      · exact ⟨x.u.toNat, by omega, y, hyI, by omega⟩
      · exact ⟨(-x.u).toNat, by omega, -y, I.neg_mem hyI, by change -y.v = _; omega⟩
    · by_cases hpos : 0 < x.v
      · exact ⟨x.v.toNat, by omega, x, hxI, by omega⟩
      · exact ⟨(-x.v).toNat, by omega, -x, I.neg_mem hxI, by change -x.v = _; omega⟩
  let _ := Classical.decPred fun k : ℕ => 1 ≤ k ∧ ∃ x ∈ I, x.v = (k : ℤ)
  set s := Nat.find hex_v
  obtain ⟨hs1, β, hβI, hβv⟩ := Nat.find_spec hex_v
  have hs_dvd_v : ∀ x ∈ I, (s : ℤ) ∣ x.v := fun x hxI => by
    let q := x.v / (s : ℤ); let rem := x.v % (s : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
    have hrem_lt : rem < (s : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let y := x - qScalar q * β
    have hyv : y.v = rem := by
      change x.v - (q * β.v + 0 * β.u + qT n * 0 * β.v) = rem
      rw [hβv]; have := Int.mul_ediv_add_emod x.v (s : ℤ); dsimp only [q, rem]; linarith
    have hrem0 : rem = 0 := by
      by_contra hne
      exact Nat.find_min hex_v (by omega : rem.toNat < s)
        ⟨by omega, y, I.sub_mem hxI (I.mul_mem_left _ hβI), by omega⟩
    exact Int.dvd_of_emod_eq_zero hrem0
  refine ⟨s, β, hs1, hβI, hβv, hs_dvd_v, fun u huI => ?_⟩
  have hγv : ((⟨0, 1⟩ : QuadOrder n) * ⟨u, 0⟩).v = u := by
    change 0 * 0 + 1 * u + qT n * 1 * 0 = u; ring
  exact hγv ▸ hs_dvd_v _ (I.mul_mem_left _ huI)

private theorem hnf_min_a {n s : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} {β : QuadOrder n} (hs1 : 1 ≤ s) (hβI : β ∈ I) (hβv : β.v = (s : ℤ))
    (hs_dvd_u0 : ∀ u : ℤ, (⟨u, 0⟩ : QuadOrder n) ∈ I → (s : ℤ) ∣ u) :
    ∃ a : ℕ, 1 ≤ a ∧ (qScalar ((s * a : ℕ) : ℤ) : QuadOrder n) ∈ I ∧
      ∀ u : ℤ, (⟨u, 0⟩ : QuadOrder n) ∈ I → ((s * a : ℕ) : ℤ) ∣ u := by
  have hex_a : ∃ a : ℕ, 1 ≤ a ∧ (qScalar ((s * a : ℕ) : ℤ) : QuadOrder n) ∈ I := by
    have hβ0 : β ≠ 0 := fun h0 => by rw [h0] at hβv; change (0 : ℤ) = (s : ℤ) at hβv; omega
    have hN_pos : 0 < qNormZ β := qNormZ_pos hn5 hmod hβ0
    have hN_mem : (⟨qNormZ β, 0⟩ : QuadOrder n) ∈ I := by
      rw [← mul_qConj_eq β]; exact I.mul_mem_right _ hβI
    obtain ⟨aZ, haZ⟩ := hs_dvd_u0 (qNormZ β) hN_mem
    have ha_pos : 0 < aZ := by nlinarith
    exact ⟨aZ.toNat, by omega, by
      have : ((s * aZ.toNat : ℕ) : ℤ) = qNormZ β := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; exact haZ.symm
      simpa [qScalar, this] using hN_mem⟩
  let _ := Classical.decPred fun a : ℕ => 1 ≤ a ∧ (qScalar ((s * a : ℕ) : ℤ) : QuadOrder n) ∈ I
  set a := Nat.find hex_a
  obtain ⟨ha1, haI⟩ := Nat.find_spec hex_a
  refine ⟨a, ha1, haI, fun u huI => ?_⟩
  obtain ⟨k, rfl⟩ := hs_dvd_u0 u huI
  let q := k / (a : ℤ); let rem := k % (a : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have hrem_lt : rem < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
  let y : QuadOrder n := ⟨(s : ℤ) * k, 0⟩ - qScalar q * qScalar ((s * a : ℕ) : ℤ)
  have hy_eq : y = qScalar ((s : ℤ) * rem) := by
    dsimp only [y]; ext <;> rw [qScalar_mul]
    · change (s : ℤ) * k - q * ((s * a : ℕ) : ℤ) = (s : ℤ) * rem
      rw [Nat.cast_mul]; have := Int.mul_ediv_add_emod k (a : ℤ); dsimp only [q, rem]; nlinarith
    · change (0 : ℤ) - q * 0 = 0; ring
  have hrem0 : rem = 0 := by
    by_contra hne
    exact Nat.find_min hex_a (by omega : rem.toNat < a) ⟨by omega, by
      have : ((s * rem.toNat : ℕ) : ℤ) = (s : ℤ) * rem := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hrem_nn]
      rw [this, ← hy_eq]; exact I.sub_mem huI (I.mul_mem_left _ haI)⟩
  rw [Nat.cast_mul]; exact mul_dvd_mul_left (s : ℤ) (Int.dvd_of_emod_eq_zero hrem0)

/-- Every nonzero ideal `I` of `QuadOrder n` has a Hermite normal form
`I = span {s} * primIdeal n a r` (`1 ≤ s`, `1 ≤ a`, `0 ≤ r < a`, `a ∣ r^2 + t r + m₀`). -/
theorem exists_hnf_of_ne_bot {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (s a : ℕ) (r : ℤ), 1 ≤ s ∧ 1 ≤ a ∧ 0 ≤ r ∧ r < (a : ℤ) ∧
      (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n ∧
      I = Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r := by
  obtain ⟨s, β, hs1, hβI, hβv, hs_dvd_v, hs_dvd_u0⟩ := hnf_min_v hI
  obtain ⟨r₀, hr₀⟩ : (s : ℤ) ∣ β.u := by
    have hγv : ((⟨0, 1⟩ : QuadOrder n) * β).v = β.u + qT n * (s : ℤ) := by
      change 0 * β.v + 1 * β.u + qT n * 1 * β.v = _; rw [hβv]; ring
    exact (dvd_add_left (dvd_mul_left (s : ℤ) (qT n))).mp (hγv ▸ hs_dvd_v _ (I.mul_mem_left _ hβI))
  obtain ⟨a, ha1, haI, hsa_dvd⟩ := hnf_min_a hn5 hmod hs1 hβI hβv hs_dvd_u0
  let r : ℤ := r₀ % (a : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hsr_mem : (⟨(s : ℤ) * r, (s : ℤ)⟩ : QuadOrder n) ∈ I := by
    have heq : (⟨(s : ℤ) * r, (s : ℤ)⟩ : QuadOrder n) =
        β - qScalar (r₀ / (a : ℤ)) * qScalar ((s * a : ℕ) : ℤ) := by
      ext <;> rw [qScalar_mul]
      · change (s : ℤ) * r = β.u - (r₀ / (a : ℤ)) * ((s * a : ℕ) : ℤ)
        rw [hr₀, Nat.cast_mul]; have := Int.mul_ediv_add_emod r₀ (a : ℤ); nlinarith
      · change (s : ℤ) = β.v - (r₀ / (a : ℤ)) * 0; rw [hβv]; ring
    rw [heq]; exact I.sub_mem hβI (I.mul_mem_left _ haI)
  have ha_dvd_poly : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n := by
    let δ : QuadOrder n :=
      qScalar (r + qT n) * ⟨(s : ℤ) * r, (s : ℤ)⟩ - (⟨0, 1⟩ : QuadOrder n) * ⟨(s : ℤ) * r, (s : ℤ)⟩
    have hδ_eq : δ = ⟨(s : ℤ) * (r ^ 2 + qT n * r + qM0 n), 0⟩ := by
      ext
      · change ((r + qT n) * ((s : ℤ) * r) - qM0 n * 0 * (s : ℤ)) -
          (0 * ((s : ℤ) * r) - qM0 n * 1 * (s : ℤ)) = _; ring
      · change ((r + qT n) * (s : ℤ) + 0 * ((s : ℤ) * r) + qT n * 0 * (s : ℤ)) -
          (0 * (s : ℤ) + 1 * ((s : ℤ) * r) + qT n * 1 * (s : ℤ)) = 0; ring
    have hδI : δ ∈ I := I.sub_mem (I.mul_mem_left _ hsr_mem) (I.mul_mem_left _ hsr_mem)
    rw [hδ_eq] at hδI
    have hd := hsa_dvd _ hδI
    rw [Nat.cast_mul] at hd
    exact (mul_dvd_mul_iff_left (by omega : (s : ℤ) ≠ 0)).mp hd
  refine ⟨s, a, r, hs1, ha1, hr_nn, hr_lt, ha_dvd_poly, ?_⟩
  ext x; rw [mem_scale_primIdeal_iff ha_dvd_poly]
  constructor
  · intro hxI
    obtain ⟨kv, hkv⟩ := hs_dvd_v x hxI
    refine ⟨⟨kv, hkv⟩, hsa_dvd _ ?_⟩
    have hz_eq : x - qScalar kv * ⟨(s : ℤ) * r, (s : ℤ)⟩ = ⟨x.u - r * x.v, 0⟩ := by
      ext <;> rw [qScalar_mul]
      · change x.u - kv * ((s : ℤ) * r) = x.u - r * x.v; rw [hkv]; ring
      · change x.v - kv * (s : ℤ) = 0; rw [hkv]; ring
    exact hz_eq ▸ I.sub_mem hxI (I.mul_mem_left _ hsr_mem)
  · rintro ⟨⟨kv, hkv⟩, ⟨ku, hku⟩⟩
    rw [quadOrder_eq_hnf_comb hkv hku]
    exact I.add_mem (I.mul_mem_left _ haI) (I.mul_mem_left _ hsr_mem)

private theorem primIdeal_triple_gcd_one {n a : ℕ} {r c : ℤ} (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (hc : r ^ 2 + qT n * r + qM0 n = (a : ℤ) * c) :
    Int.gcd (a : ℤ) (Int.gcd (2 * r + qT n) c) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (hpd.trans (by
    simpa using Nat.gcd_dvd_left a (Int.gcd (2 * r + qT n) c)))
  have hpb : (p : ℤ) ∣ 2 * r + qT n :=
    Int.natCast_dvd.mpr ((hpd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _))
  have hpc : (p : ℤ) ∣ c :=
    Int.natCast_dvd.mpr ((hpd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _))
  have hp2_D : ((p * p : ℕ) : ℤ) ∣ qDisc n := by
    have hD : qDisc n = (2 * r + qT n) ^ 2 - 4 * (a : ℤ) * c := by
      unfold qDisc; linear_combination -4 * hc
    rw [hD, Nat.cast_mul]
    exact dvd_sub (by rw [sq]; exact mul_dvd_mul hpb hpb)
      (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul hpa hpc) 4)
  obtain ⟨h3, hn3⟩ := qDisc_eq hmod
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hn8 : n % 8 = 3
    · rw [(h3 hn8).left] at hpb; omega
    · obtain ⟨ht0, hm0, _⟩ := hn3 hn8
      rw [ht0, hm0, zero_mul, add_zero] at hc
      have hmod4 : (r ^ 2 + (n : ℤ)) % 4 = 0 :=
        Int.emod_eq_zero_of_dvd (hc ▸ mul_dvd_mul hpa hpc)
      have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      have hn4 : (n : ℤ) % 4 = 1 ∨ (n : ℤ) % 4 = 2 := by omega
      rcases hr4 with hr | hr | hr | hr <;> rcases hn4 with hn' | hn' <;>
        (have hsq : r ^ 2 % 4 = (r % 4) ^ 2 % 4 := by rw [sq, Int.mul_emod, ← sq]
         rw [Int.add_emod, hsq, hr, hn'] at hmod4; norm_num at hmod4)
  · have hcop2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).symm
    have hp_odd : Nat.Coprime (p * p) 4 := (hcop2.mul_left hcop2).mul_right (hcop2.mul_left hcop2)
    have hp2_n : p * p ∣ n := by
      by_cases hn8 : n % 8 = 3
      · rw [(h3 hn8).right.right, dvd_neg] at hp2_D; exact Int.natCast_dvd_natCast.mp hp2_D
      · rw [(hn3 hn8).right.right, show -4 * (n : ℤ) = -((4 * n : ℕ) : ℤ) by push_cast; ring,
          dvd_neg] at hp2_D
        exact hp_odd.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hp2_D)
    exact hp.not_isUnit (hsf p hp2_n)

private theorem conjIdeal_primIdeal_eq {n a : ℕ} {r : ℤ} :
    conjIdeal (primIdeal n a r) =
      Ideal.span ({qScalar (a : ℤ), qConj ⟨r, 1⟩} : Set (QuadOrder n)) := by
  unfold conjIdeal primIdeal; rw [Ideal.map_span, Set.image_pair]
  have hqa : qConjHom n (qScalar (a : ℤ)) = qScalar (a : ℤ) := by
    ext <;> simp [qConjHom, qConj, qScalar]
  rw [hqa]; rfl

private theorem primIdeal_mul_conjIdeal_ge {n a : ℕ} {r c : ℤ}
    (hc : r ^ 2 + qT n * r + qM0 n = (a : ℤ) * c)
    (hgcd1 : Int.gcd (a : ℤ) (Int.gcd (2 * r + qT n) c) = 1) :
    Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) ≤
      Ideal.span (({qScalar (a : ℤ), ⟨r, 1⟩} : Set (QuadOrder n)) *
        ({qScalar (a : ℤ), qConj ⟨r, 1⟩} : Set (QuadOrder n))) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  let J := Ideal.span (({qScalar (a : ℤ), ⟨r, 1⟩} : Set (QuadOrder n)) *
    ({qScalar (a : ℤ), qConj ⟨r, 1⟩} : Set (QuadOrder n)))
  have ha2 : qScalar ((a : ℤ) * (a : ℤ)) ∈ J :=
    (qScalar_mul_qScalar (n := n) _ _).symm ▸ Ideal.subset_span ⟨_, Or.inl rfl, _, Or.inl rfl, rfl⟩
  have hac : qScalar ((a : ℤ) * c) ∈ J := by
    have : qScalar ((a : ℤ) * c) = (⟨r, 1⟩ : QuadOrder n) * qConj ⟨r, 1⟩ := by
      rw [mul_qConj_eq]; ext <;> simp [qScalar, qNormZ, hc]
    rw [this]; exact Ideal.subset_span ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩
  have hab : qScalar ((a : ℤ) * (2 * r + qT n)) ∈ J := by
    have hsum : (qScalar ((a : ℤ) * (2 * r + qT n)) : QuadOrder n) =
        qScalar (a : ℤ) * ⟨r, 1⟩ + qScalar (a : ℤ) * qConj ⟨r, 1⟩ := by
      rw [qScalar_mul, qScalar_mul]; ext
      · change (a : ℤ) * (2 * r + qT n) = (a : ℤ) * r + (a : ℤ) * (r + qT n * 1); ring
      · change (0 : ℤ) = (a : ℤ) * 1 + (a : ℤ) * (-1); ring
    rw [hsum]
    exact Ideal.add_mem _
      (Ideal.subset_span ⟨⟨r, 1⟩, Or.inr rfl, qScalar (a : ℤ), Or.inl rfl, mul_comm _ _⟩)
      (Ideal.subset_span ⟨qScalar (a : ℤ), Or.inl rfl, qConj ⟨r, 1⟩, Or.inr rfl, rfl⟩)
  let g := Int.gcd (2 * r + qT n) c
  have hbez1 := Int.gcd_eq_gcd_ab (2 * r + qT n) c
  have hbez2 : (1 : ℤ) = (a : ℤ) * Int.gcdA (a : ℤ) (g : ℤ) +
      (g : ℤ) * Int.gcdB (a : ℤ) (g : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (a : ℤ) (g : ℤ)
    rwa [show Int.gcd (a : ℤ) (g : ℤ) = 1 from hgcd1] at h
  let xA := Int.gcdA (a : ℤ) (g : ℤ)
  let xB := Int.gcdB (a : ℤ) (g : ℤ) * Int.gcdA (2 * r + qT n) c
  let xC := Int.gcdB (a : ℤ) (g : ℤ) * Int.gcdB (2 * r + qT n) c
  have hq_eq : (qScalar (a : ℤ) : QuadOrder n) =
      qScalar xA * qScalar ((a : ℤ) * (a : ℤ)) +
      qScalar xB * qScalar ((a : ℤ) * (2 * r + qT n)) +
      qScalar xC * qScalar ((a : ℤ) * c) := by
    rw [qScalar_mul, qScalar_mul, qScalar_mul]; ext
    · change (a : ℤ) = xA * ((a : ℤ) * (a : ℤ)) + xB * ((a : ℤ) * (2 * r + qT n)) +
        xC * ((a : ℤ) * c)
      dsimp only [xA, xB, xC]
      linear_combination (a : ℤ) * hbez2 + (a : ℤ) * Int.gcdB (a : ℤ) (g : ℤ) * hbez1
    · change (0 : ℤ) = xA * 0 + xB * 0 + xC * 0; ring
  change qScalar (a : ℤ) ∈ J; rw [hq_eq]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha2)
    (Ideal.mul_mem_left _ _ hab)) (Ideal.mul_mem_left _ _ hac)

/-- Fundamental invertibility of every primitive ideal:
`primIdeal n a r * conjIdeal (primIdeal n a r) = span {a}`. -/
theorem primIdeal_mul_conjIdeal {n a : ℕ} {r : ℤ} (_hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (_ha : 1 ≤ a)
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) :
    primIdeal n a r * conjIdeal (primIdeal n a r) =
      Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) := by
  obtain ⟨c, hc⟩ := hdiv
  have hgcd1 : Int.gcd (a : ℤ) (Int.gcd (2 * r + qT n) c) = 1 :=
    primIdeal_triple_gcd_one hsf hmod hc
  rw [conjIdeal_primIdeal_eq]; unfold primIdeal; rw [Ideal.span_mul_span]
  refine le_antisymm ?_ (primIdeal_mul_conjIdeal_ge hc hgcd1)
  rw [Ideal.span_le]
  rintro y ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
  change x₁ * x₂ ∈ Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n))
  rw [Ideal.mem_span_singleton]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · exact ⟨qScalar (a : ℤ), rfl⟩
  · exact ⟨qConj ⟨r, 1⟩, rfl⟩
  · exact ⟨⟨r, 1⟩, mul_comm _ _⟩
  · refine ⟨qScalar c, ?_⟩
    rw [mul_qConj_eq, qScalar_mul]; ext
    · change qNormZ ⟨r, 1⟩ = (a : ℤ) * c; simpa [qNormZ] using hc
    · change (0 : ℤ) = (a : ℤ) * 0; ring

/-- Norm-ideal identity for a scaled primitive ideal. -/
theorem scale_primIdeal_mul_conjIdeal {n s a : ℕ} {r : ℤ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (ha : 1 ≤ a)
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) :
    (Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r) *
        conjIdeal (Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r) =
      Ideal.span ({qScalar ((s * s * a : ℕ) : ℤ)} : Set (QuadOrder n)) := by
  have hconj_mul : conjIdeal (Ideal.span
    ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r) =
      Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * conjIdeal (primIdeal n a r) := by
    unfold conjIdeal; rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    have hs_fix : qConjHom n (qScalar (s : ℤ)) = qScalar (s : ℤ) := by
      ext <;> simp [qConjHom, qConj, qScalar]
    rw [hs_fix]
  rw [hconj_mul, ideal_mul_rearr4, primIdeal_mul_conjIdeal hn5 hsf hmod ha hdiv,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    qScalar_mul_qScalar, qScalar_mul_qScalar]
  simp only [Nat.cast_mul]

/-- General ideal invertibility: every nonzero ideal `I` of `QuadOrder n` satisfies
`I * conjIdeal I = span {N}` for some `N ≥ 1`. -/
theorem ideal_mul_conjIdeal_eq_span_norm {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ N : ℕ, 1 ≤ N ∧ I * conjIdeal I = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) := by
  obtain ⟨s, a, r, hs1, ha1, _, _, hdiv, rfl⟩ := exists_hnf_of_ne_bot hn5 hmod hI
  exact ⟨s * s * a, Nat.mul_pos (Nat.mul_pos hs1 hs1) ha1,
    scale_primIdeal_mul_conjIdeal hn5 hsf hmod ha1 hdiv⟩

/-- Conjugate of a nonzero ideal is nonzero. -/
theorem conjIdeal_ne_bot {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) : conjIdeal I ≠ ⊥ := fun h0 => by
  obtain ⟨N, hN1, hIN⟩ := ideal_mul_conjIdeal_eq_span_norm hn5 hsf hmod hI
  rw [h0, Ideal.mul_bot] at hIN
  have := congrArg QuadOrder.u (Ideal.mem_bot.mp (hIN ▸ Ideal.subset_span rfl))
  change (N : ℤ) = 0 at this; omega

/-- Principal-ideal cancellation in `QuadOrder n`. -/
theorem ideal_span_singleton_mul_cancel {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {α : QuadOrder n} (hα : α ≠ 0) {I J : Ideal (QuadOrder n)}
    (heq : Ideal.span ({α} : Set (QuadOrder n)) * I = Ideal.span ({α} : Set (QuadOrder n)) * J) :
    I = J := by
  have hmem : ∀ (K : Ideal (QuadOrder n)) (x : QuadOrder n),
      α * x ∈ Ideal.span ({α} : Set (QuadOrder n)) * K ↔ x ∈ K := fun K x => by
    constructor
    · intro h
      have hsub : Ideal.span ({α} : Set (QuadOrder n)) * K ≤
          { carrier := {y | ∃ z ∈ K, y = α * z}
            add_mem' := by
              rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
              exact ⟨z₁ + z₂, K.add_mem hz₁ hz₂, by ring⟩
            zero_mem' := ⟨0, K.zero_mem, by ring⟩
            smul_mem' := by rintro w _ ⟨z, hz, rfl⟩; exact ⟨w * z, K.mul_mem_left w hz, by
              change w * (α * z) = α * (w * z); ring⟩ } := by
        rw [Ideal.mul_le]; intro a ha b hb
        rcases Ideal.mem_span_singleton.mp ha with ⟨w, rfl⟩
        exact ⟨w * b, K.mul_mem_left w hb, by ring⟩
      obtain ⟨z, hzK, hxz⟩ := hsub h
      have hxz' : x = z := sub_eq_zero.mp
        ((quadOrder_mul_eq_zero hn5 hmod (by linear_combination hxz)).resolve_left hα)
      exact hxz' ▸ hzK
    · intro hxK; exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hxK
  ext x; rw [← hmem I x, heq, hmem J x]

/-- Product of nonzero ideals in `QuadOrder n` is nonzero. -/
theorem ideal_mul_ne_bot {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I J : Ideal (QuadOrder n)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  intro hbot
  have hex : ∀ {K : Ideal (QuadOrder n)}, K ≠ ⊥ → ∃ x ∈ K, x ≠ 0 := fun {K} hK => by
    by_contra hall; push Not at hall; apply hK; ext x
    exact ⟨fun hx => Ideal.mem_bot.mpr (hall x hx), fun hx => (Ideal.mem_bot.mp hx) ▸ K.zero_mem⟩
  obtain ⟨x, hxI, hx0⟩ := hex hI
  obtain ⟨y, hyJ, hy0⟩ := hex hJ
  have hmem : x * y = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mul_mem_mul hxI hyJ)
  rcases quadOrder_mul_eq_zero hn5 hmod hmem with h | h
  · exact hx0 h
  · exact hy0 h

/-- Two positive integer scalars generate the same ideal in `QuadOrder n` iff they are equal. -/
theorem span_qScalar_eq_iff {n a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) =
      Ideal.span ({qScalar (b : ℤ)} : Set (QuadOrder n)) ↔ a = b := by
  constructor
  · intro heq
    obtain ⟨w₁, hw₁⟩ := Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span rfl)
    obtain ⟨w₂, hw₂⟩ := Ideal.mem_span_singleton.mp (heq.symm ▸ Ideal.subset_span rfl)
    have hba : (b : ℤ) ∣ (a : ℤ) := ⟨w₁.u, by
      have := congrArg QuadOrder.u hw₁; rw [qScalar_mul] at this; simpa [qScalar] using this⟩
    have hab : (a : ℤ) ∣ (b : ℤ) := ⟨w₂.u, by
      have := congrArg QuadOrder.u hw₂; rw [qScalar_mul] at this; simpa [qScalar] using this⟩
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hab) (Int.natCast_dvd_natCast.mp hba)
  · rintro rfl; rfl

private theorem span_qScalar_mul_idealDivScalar {n : ℕ} (c : ℤ) {J : Ideal (QuadOrder n)}
    (hle : J ≤ Ideal.span ({qScalar c} : Set (QuadOrder n))) :
    Ideal.span ({qScalar c} : Set (QuadOrder n)) * idealDivScalar c J = J := by
  apply le_antisymm
  · rw [Ideal.mul_le]; intro a ha b hb
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [show qScalar c * w * b = w * (qScalar c * b) by ring]
    exact Ideal.mul_mem_left _ w hb
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (show y ∈ idealDivScalar c J from hx)

/-- If `I ≤ J` are ideals with the same positive scalar norm `N`, then `I = J`. -/
theorem eq_of_le_of_same_norm {n N : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (hN : 1 ≤ N)
    {I J : Ideal (QuadOrder n)} (hIJ : I ≤ J)
    (hIN : I * conjIdeal I = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)))
    (hJN : J * conjIdeal J = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n))) :
    I = J := by
  let K : Ideal (QuadOrder n) := idealDivScalar (N : ℤ) (I * conjIdeal J)
  have hNK : Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * K = I * conjIdeal J :=
    span_qScalar_mul_idealDivScalar (N : ℤ) (hJN ▸ Ideal.mul_mono_left hIJ)
  have hIK : I = J * K := by
    have hNne : (qScalar (N : ℤ) : QuadOrder n) ≠ 0 := fun h0 => by
      have := congrArg QuadOrder.u h0; change (N : ℤ) = 0 at this; omega
    apply ideal_span_singleton_mul_cancel hn5 hmod hNne
    calc Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * I
        = (J * conjIdeal J) * I := by rw [hJN]
      _ = J * (I * conjIdeal J) := by rw [mul_assoc, mul_comm (conjIdeal J) I]
      _ = J * (Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * K) := by rw [hNK]
      _ = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * (J * K) := by rw [mul_left_comm]
  have hK_ne : K ≠ ⊥ := fun hK0 => by
    rw [hK0, Ideal.mul_bot] at hIK; rw [hIK, Ideal.bot_mul] at hIN
    have hN0 := Ideal.mem_bot.mp (hIN ▸ Ideal.subset_span rfl)
    have := congrArg QuadOrder.u hN0; change (N : ℤ) = 0 at this; omega
  obtain ⟨M, hM1, hKM⟩ := ideal_mul_conjIdeal_eq_span_norm hn5 hsf hmod hK_ne
  have hNM : Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) =
      Ideal.span ({qScalar ((N * M : ℕ) : ℤ)} : Set (QuadOrder n)) := by
    rw [← hIN, hIK, show conjIdeal (J * K) = conjIdeal J * conjIdeal K from Ideal.map_mul _ _ _,
      ideal_mul_rearr4, hJN, hKM, Ideal.span_singleton_mul_span_singleton, qScalar_mul_qScalar]
    simp only [Nat.cast_mul]
  have hNM_eq : N = N * M := (span_qScalar_eq_iff hN (Nat.mul_pos hN hM1)).mp hNM
  have hM_eq1 : M = 1 := by nlinarith
  rw [hM_eq1] at hKM
  have h1K : (1 : QuadOrder n) ∈ K :=
    Ideal.mul_le_left (hKM.symm ▸ (Ideal.subset_span rfl :
      (1 : QuadOrder n) ∈ Ideal.span ({qScalar (1 : ℤ)} : Set (QuadOrder n))))
  rw [hIK, Ideal.eq_top_of_isUnit_mem K h1K isUnit_one, Ideal.mul_top]

/-- Product factorization of primitive ideals: if `a₁ * a₂ ∣ r^2 + t r + m₀`, then
`primIdeal n (a₁ * a₂) r = primIdeal n a₁ r * primIdeal n a₂ r`. -/
theorem primIdeal_mul_of_dvd {n a₁ a₂ : ℕ} {r : ℤ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hdiv : ((a₁ * a₂ : ℕ) : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) :
    primIdeal n (a₁ * a₂) r = primIdeal n a₁ r * primIdeal n a₂ r := by
  have hd1 : (a₁ : ℤ) ∣ r ^ 2 + qT n * r + qM0 n :=
    (Int.ofNat_dvd.mpr (dvd_mul_right a₁ a₂)).trans hdiv
  have hd2 : (a₂ : ℤ) ∣ r ^ 2 + qT n * r + qM0 n :=
    (Int.ofNat_dvd.mpr (dvd_mul_left a₂ a₁)).trans hdiv
  have hle : primIdeal n a₁ r * primIdeal n a₂ r ≤ primIdeal n (a₁ * a₂) r := by
    rw [Ideal.mul_le]; intro x hx y hy
    rw [mem_primIdeal_iff hd1] at hx; rw [mem_primIdeal_iff hd2] at hy; rw [mem_primIdeal_iff hdiv]
    rw [show (x * y).u - r * (x * y).v =
        (x.u - r * x.v) * (y.u - r * y.v) - (r ^ 2 + qT n * r + qM0 n) * x.v * y.v by
      change (x.u * y.u - qM0 n * x.v * y.v) -
          r * (x.u * y.v + x.v * y.u + qT n * x.v * y.v) = _; ring]
    exact dvd_sub (by rw [Nat.cast_mul]; exact mul_dvd_mul hx hy)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _)
  have hN1 := primIdeal_mul_conjIdeal hn5 hsf hmod ha₁ hd1
  have hN2 := primIdeal_mul_conjIdeal hn5 hsf hmod ha₂ hd2
  have hN12 := primIdeal_mul_conjIdeal hn5 hsf hmod (Nat.mul_pos ha₁ ha₂) hdiv
  have hNprod : (primIdeal n a₁ r * primIdeal n a₂ r) *
      conjIdeal (primIdeal n a₁ r * primIdeal n a₂ r) =
      Ideal.span ({qScalar ((a₁ * a₂ : ℕ) : ℤ)} : Set (QuadOrder n)) := by
    rw [show conjIdeal (primIdeal n a₁ r * primIdeal n a₂ r) =
        conjIdeal (primIdeal n a₁ r) * conjIdeal (primIdeal n a₂ r) from Ideal.map_mul _ _ _,
      ideal_mul_rearr4, hN1, hN2, Ideal.span_singleton_mul_span_singleton, qScalar_mul_qScalar]
    simp only [Nat.cast_mul]
  exact (eq_of_le_of_same_norm hn5 hsf hmod (Nat.mul_pos ha₁ ha₂) hle hNprod hN12).symm

/-- Two primitive ideals of the same prime norm `q` are either equal or conjugates. -/
theorem primIdeal_prime_eq_or_conj {n q : ℕ} {r₁ r₂ : ℤ} (hq : q.Prime)
    (hdiv1 : (q : ℤ) ∣ r₁ ^ 2 + qT n * r₁ + qM0 n)
    (hdiv2 : (q : ℤ) ∣ r₂ ^ 2 + qT n * r₂ + qM0 n) :
    primIdeal n q r₁ = primIdeal n q r₂ ∨ primIdeal n q r₁ = conjIdeal (primIdeal n q r₂) := by
  have hdiff : (q : ℤ) ∣ (r₁ - r₂) * (r₁ + r₂ + qT n) := by
    rw [show (r₁ - r₂) * (r₁ + r₂ + qT n) =
        (r₁ ^ 2 + qT n * r₁ + qM0 n) - (r₂ ^ 2 + qT n * r₂ + qM0 n) by ring]
    exact dvd_sub hdiv1 hdiv2
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdiff with h1 | h2
  · left; ext x; rw [mem_primIdeal_iff hdiv1, mem_primIdeal_iff hdiv2]
    rw [show x.u - r₁ * x.v = (x.u - r₂ * x.v) - (r₁ - r₂) * x.v by ring]
    exact ⟨fun h => by simpa using dvd_add h (dvd_mul_of_dvd_left h1 x.v),
      fun h => dvd_sub h (dvd_mul_of_dvd_left h1 x.v)⟩
  · right
    have hdiv_c : (q : ℤ) ∣ (-(r₂ + qT n)) ^ 2 + qT n * (-(r₂ + qT n)) + qM0 n := by
      convert hdiv2 using 1; ring
    have hconj : conjIdeal (primIdeal n q r₂) = primIdeal n q (-(r₂ + qT n)) := by
      rw [conjIdeal_primIdeal_eq]; unfold primIdeal
      apply le_antisymm <;> rw [Ideal.span_le]
      · rintro y (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · have heq : qConj (⟨r₂, 1⟩ : QuadOrder n) = -(⟨-(r₂ + qT n), 1⟩ : QuadOrder n) := by
            ext <;> simp [qConj, qo_neg_u, qo_neg_v]
          rw [heq]; exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      · rintro y (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · have heq : (⟨-(r₂ + qT n), 1⟩ : QuadOrder n) = -qConj ⟨r₂, 1⟩ := by
            ext <;> simp [qConj, qo_neg_u, qo_neg_v]
          rw [heq]; exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [hconj]; ext x; rw [mem_primIdeal_iff hdiv1, mem_primIdeal_iff hdiv_c]
    rw [show x.u - r₁ * x.v = (x.u - (-(r₂ + qT n)) * x.v) - (r₁ + r₂ + qT n) * x.v by ring]
    exact ⟨fun h => by simpa using dvd_add h (dvd_mul_of_dvd_left h2 x.v),
      fun h => dvd_sub h (dvd_mul_of_dvd_left h2 x.v)⟩

/-! ### 4. Coprime and bounded ideal-class representatives -/

private theorem binary_quad_avoid_primes {a b c : ℤ} (hgcd1 : Int.gcd a (Int.gcd b c) = 1)
    (S : Finset ℕ) (hprimes : ∀ p ∈ S, p.Prime) :
    ∃ x y : ℤ, ∀ p ∈ S, ¬ ((p : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2) := by
  let Q : ℤ → ℤ → ℤ := fun x y => a * x ^ 2 + b * x * y + c * y ^ 2
  have hloc : ∀ p : ℕ, p.Prime → ∃ x y : ℤ, ¬ ((p : ℤ) ∣ Q x y) := fun p hp => by
    by_cases h1 : ¬ ((p : ℤ) ∣ a)
    · exact ⟨1, 0, by simpa [Q] using h1⟩
    push Not at h1
    by_cases h2 : ¬ ((p : ℤ) ∣ c)
    · exact ⟨0, 1, by simpa [Q] using h2⟩
    push Not at h2
    have h3 : ¬ ((p : ℤ) ∣ b) := fun hpb => by
      have hp_dvd : p ∣ Int.gcd a (Int.gcd b c) :=
        Nat.dvd_gcd (Int.natCast_dvd.mp h1)
          (Nat.dvd_gcd (Int.natCast_dvd.mp hpb) (Int.natCast_dvd.mp h2))
      rw [hgcd1] at hp_dvd
      exact hp.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one hp_dvd))
    refine ⟨1, 1, fun hdvd => h3 ?_⟩
    rw [show Q 1 1 = a + b + c by dsimp [Q]; ring] at hdvd
    rw [show b = (a + b + c) - a - c by ring]; exact dvd_sub (dvd_sub hdvd h1) h2
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | @insert p T hpT ih =>
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p T)
    obtain ⟨x₁, y₁, hxy₁⟩ := hloc p hp
    obtain ⟨x₂, y₂, hxy₂⟩ := ih fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    let M : ℕ := ∏ q ∈ T, q
    have hcop : Nat.Coprime p M := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hprimes q (Finset.mem_insert_of_mem hq))).mpr
        (fun heq => hpT (heq ▸ hq))
    have hbez := int_bezout_coprime hcop
    let e₁ := (M : ℤ) * Int.gcdB (p : ℤ) (M : ℤ); let e₂ := (p : ℤ) * Int.gcdA (p : ℤ) (M : ℤ)
    let x := x₁ * e₁ + x₂ * e₂; let y := y₁ * e₁ + y₂ * e₂
    have hQdiff : ∀ u₁ v₁ u₂ v₂ d : ℤ, d ∣ u₁ - u₂ → d ∣ v₁ - v₂ → d ∣ Q u₁ v₁ - Q u₂ v₂ :=
      fun u₁ v₁ u₂ v₂ d hu hv => by
        rw [show Q u₁ v₁ - Q u₂ v₂ = (u₁ - u₂) * (a * (u₁ + u₂) + b * v₁) +
            (v₁ - v₂) * (b * u₂ + c * (v₁ + v₂)) by dsimp [Q]; ring]
        exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
    have hmod_p : (p : ℤ) ∣ Q x y - Q x₁ y₁ := hQdiff x y x₁ y₁ p
      ⟨Int.gcdA (p : ℤ) (M : ℤ) * (x₂ - x₁),
        by dsimp only [x, e₁, e₂]; linear_combination -x₁ * hbez⟩
      ⟨Int.gcdA (p : ℤ) (M : ℤ) * (y₂ - y₁),
        by dsimp only [y, e₁, e₂]; linear_combination -y₁ * hbez⟩
    have hmod_M : (M : ℤ) ∣ Q x y - Q x₂ y₂ := hQdiff x y x₂ y₂ M
      ⟨Int.gcdB (p : ℤ) (M : ℤ) * (x₁ - x₂),
        by dsimp only [x, e₁, e₂]; linear_combination -x₂ * hbez⟩
      ⟨Int.gcdB (p : ℤ) (M : ℤ) * (y₁ - y₂),
        by dsimp only [y, e₁, e₂]; linear_combination -y₂ * hbez⟩
    refine ⟨x, y, fun q hq hdvd => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · have hsub := dvd_sub hdvd hmod_p
      exact hxy₁ (by simpa [Q] using hsub)
    · have hsub := dvd_sub hdvd ((Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hqT)).trans hmod_M)
      exact hxy₂ q hqT (by simpa [Q] using hsub)

private theorem coprime_primIdeal_norm_eq {n a₀ sJ aJ : ℕ} {r₀ rJ Qval : ℤ} (hn5 : 5 ≤ n)
    (hsf : Squarefree n) (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hsJ1 : 1 ≤ sJ) (haJ1 : 1 ≤ aJ)
    (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n) (hdivJ : (aJ : ℤ) ∣ rJ ^ 2 + qT n * rJ + qM0 n)
    {γ : QuadOrder n} {J : Ideal (QuadOrder n)}
    (ha0J : Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J =
      Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀)
    (hJ_eq : J = Ideal.span ({qScalar (sJ : ℤ)} : Set (QuadOrder n)) * primIdeal n aJ rJ)
    (hNγ : qNormZ γ = (a₀ : ℤ) * Qval) (hQ_pos : 0 < Qval) :
    sJ * sJ * aJ = Qval.toNat := by
  have hI₀_mul := primIdeal_mul_conjIdeal hn5 hsf hmod ha₀1 hdiv₀
  have hJ_norm : J * conjIdeal J =
      Ideal.span ({qScalar ((sJ * sJ * aJ : ℕ) : ℤ)} : Set (QuadOrder n)) := by
    rw [hJ_eq]; exact scale_primIdeal_mul_conjIdeal hn5 hsf hmod haJ1 hdivJ
  have hconj_a0 : conjIdeal (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n))) =
      Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) := by
    unfold conjIdeal; rw [Ideal.map_span, Set.image_singleton]
    have : qConjHom n (qScalar (a₀ : ℤ)) = qScalar (a₀ : ℤ) := by
      ext <;> simp [qConjHom, qConj, qScalar]
    rw [this]
  have hmul_both : (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J) *
      conjIdeal (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J) =
      (Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀) *
        conjIdeal (Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀) := by rw [ha0J]
  rw [show conjIdeal (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J) =
      conjIdeal (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n))) * conjIdeal J from
      Ideal.map_mul _ _ _,
    show conjIdeal (Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀) =
      conjIdeal (Ideal.span ({γ} : Set (QuadOrder n))) * conjIdeal (primIdeal n a₀ r₀) from
      Ideal.map_mul _ _ _,
    hconj_a0,
    ideal_mul_rearr4 (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n))) J,
    ideal_mul_rearr4 (Ideal.span ({γ} : Set (QuadOrder n))) (primIdeal n a₀ r₀),
    hJ_norm,
    span_singleton_mul_conjIdeal_eq_norm hn5 hmod γ, hI₀_mul,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, qScalar_mul_qScalar, qScalar_mul_qScalar,
    qScalar_mul_qScalar] at hmul_both
  have hNcast : ((qNormZ γ).toNat : ℤ) * (a₀ : ℤ) = ((a₀ * a₀ * Qval.toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (qNormZ_nonneg hn5 hmod γ), hNγ]; push_cast
    rw [Int.toNat_of_nonneg hQ_pos.le]; ring
  rw [hNcast] at hmul_both
  have hcastL : (a₀ : ℤ) * (a₀ : ℤ) * ((sJ * sJ * aJ : ℕ) : ℤ) =
      ((a₀ * a₀ * (sJ * sJ * aJ) : ℕ) : ℤ) := by push_cast; ring
  rw [hcastL] at hmul_both
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha₀1 ha₀1) ((span_qScalar_eq_iff
    (Nat.mul_pos (Nat.mul_pos ha₀1 ha₀1) (Nat.mul_pos (Nat.mul_pos hsJ1 hsJ1) haJ1))
    (Nat.mul_pos (Nat.mul_pos ha₀1 ha₀1) (by omega))).mp hmul_both)

private theorem coprime_primIdeal_from_element {n a₀ : ℕ} {r₀ : ℤ} (hn5 : 5 ≤ n)
    (hsf : Squarefree n) (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n)
    {γ : QuadOrder n} {Qval : ℤ} (hγ_mem : γ ∈ conjIdeal (primIdeal n a₀ r₀))
    (hNγ : qNormZ γ = (a₀ : ℤ) * Qval) (hQ_pos : 0 < Qval)
    (hQ_cop : ∀ p ∈ (2 * n).primeFactors, ¬ ((p : ℤ) ∣ Qval)) :
    ∃ (aJ sJ : ℕ) (rJ : ℤ), 1 ≤ aJ ∧ 1 ≤ sJ ∧ Nat.Coprime aJ (4 * n) ∧
      (aJ : ℤ) ∣ rJ ^ 2 + qT n * rJ + qM0 n ∧
      Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀ =
        Ideal.span ({qScalar ((a₀ * sJ : ℕ) : ℤ)} : Set (QuadOrder n)) * primIdeal n aJ rJ := by
  let I₀ := primIdeal n a₀ r₀
  have hI₀_mul := primIdeal_mul_conjIdeal hn5 hsf hmod ha₀1 hdiv₀
  have hγ_ne0 : γ ≠ 0 := fun h0 => by
    have : qNormZ γ = 0 := by rw [h0, qNormZ_zero]
    rw [hNγ] at this; nlinarith
  let J := idealDivScalar (a₀ : ℤ) (Ideal.span ({γ} : Set (QuadOrder n)) * I₀)
  have ha0J : Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J =
      Ideal.span ({γ} : Set (QuadOrder n)) * I₀ :=
    span_qScalar_mul_idealDivScalar (a₀ : ℤ) (by
      rw [← hI₀_mul, Ideal.mul_comm I₀]
      exact Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hγ_mem)))
  have hJ_ne : J ≠ ⊥ := fun hJ0 => by
    rw [hJ0, Ideal.mul_bot] at ha0J
    exact ideal_mul_ne_bot hn5 hmod
      (fun h => hγ_ne0 (Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl))) (primIdeal_ne_bot ha₀1)
      ha0J.symm
  obtain ⟨sJ, aJ, rJ, hsJ1, haJ1, _, _, hdivJ, hJ_eq⟩ := exists_hnf_of_ne_bot hn5 hmod hJ_ne
  have hNJ_eq : sJ * sJ * aJ = Qval.toNat :=
    coprime_primIdeal_norm_eq hn5 hsf hmod ha₀1 hsJ1 haJ1 hdiv₀ hdivJ ha0J hJ_eq hNγ hQ_pos
  have haJ_cop : Nat.Coprime aJ (4 * n) := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp2n : p ∣ 2 * n := by
      rcases hp.dvd_mul.mp (hpd.trans (Nat.gcd_dvd_right _ _)) with hp4 | hpn
      · exact (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)).trans (dvd_mul_right 2 n)
      · exact hpn.trans (dvd_mul_left n 2)
    have hpQ : (p : ℤ) ∣ Qval := by
      have h2 := Int.ofNat_dvd.mpr
        (hNJ_eq ▸ (hpd.trans (Nat.gcd_dvd_left _ _)).trans (dvd_mul_left aJ (sJ * sJ)))
      rwa [Int.toNat_of_nonneg hQ_pos.le] at h2
    exact hQ_cop p ((Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hp, hp2n⟩) hpQ
  refine ⟨aJ, sJ, rJ, haJ1, hsJ1, haJ_cop, hdivJ, ?_⟩
  rw [← ha0J, hJ_eq, ← mul_assoc, Ideal.span_singleton_mul_span_singleton, qScalar_mul_qScalar]
  simp only [Nat.cast_mul]

/-- Every nonzero ideal class in `QuadOrder n` contains a primitive ideal `primIdeal n a r`
with `1 ≤ a` and `Nat.Coprime a (4 * n)`. -/
theorem exists_coprime_primIdeal_in_class {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (r : ℤ) (α β : QuadOrder n),
      1 ≤ a ∧ Nat.Coprime a (4 * n) ∧ (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n ∧
      α ≠ 0 ∧ β ≠ 0 ∧
      Ideal.span ({α} : Set (QuadOrder n)) * I =
        Ideal.span ({β} : Set (QuadOrder n)) * primIdeal n a r := by
  obtain ⟨s, a₀, r₀, hs1, ha₀1, _, _, hdiv₀, hI_eq⟩ := exists_hnf_of_ne_bot hn5 hmod hI
  obtain ⟨c₀, hc₀⟩ := hdiv₀
  have hgcd1 := primIdeal_triple_gcd_one hsf hmod hc₀
  obtain ⟨x, y, hxy_cop⟩ := binary_quad_avoid_primes hgcd1 (2 * n).primeFactors
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  let Qval : ℤ := (a₀ : ℤ) * x ^ 2 + (2 * r₀ + qT n) * x * y + c₀ * y ^ 2
  let γ : QuadOrder n := qScalar x * qScalar (a₀ : ℤ) + qScalar y * qConj ⟨r₀, 1⟩
  have hγ_mem : γ ∈ conjIdeal (primIdeal n a₀ r₀) := by
    rw [conjIdeal_primIdeal_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hNγ : qNormZ γ = (a₀ : ℤ) * Qval := by
    have hγ_u : γ.u = (a₀ : ℤ) * x + (r₀ + qT n) * y := by
      dsimp only [γ]; rw [qScalar_mul, qScalar_mul]
      change x * (a₀ : ℤ) + y * (r₀ + qT n * 1) = _; ring
    have hγ_v : γ.v = -y := by
      dsimp only [γ]; rw [qScalar_mul, qScalar_mul]; change x * 0 + y * (-1) = -y; ring
    unfold qNormZ; dsimp only [Qval]; rw [hγ_u, hγ_v]; linear_combination y ^ 2 * hc₀
  have hQ_ne0 : Qval ≠ 0 := fun h0 =>
    hxy_cop 2 ((Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨Nat.prime_two, dvd_mul_right 2 n⟩)
      (by change (2 : ℤ) ∣ Qval; rw [h0]; exact dvd_zero _)
  have hγ_ne0 : γ ≠ 0 := fun h0 => by
    have : qNormZ γ = 0 := by rw [h0, qNormZ_zero]
    rw [hNγ] at this; exact hQ_ne0 ((mul_eq_zero.mp this).resolve_left (by omega))
  have hQ_pos : 0 < Qval := by have := qNormZ_pos hn5 hmod hγ_ne0; rw [hNγ] at this; nlinarith
  obtain ⟨aJ, sJ, rJ, haJ1, hsJ1, haJ_cop, hdivJ, heqJ⟩ :=
    coprime_primIdeal_from_element hn5 hsf hmod ha₀1 ⟨c₀, hc₀⟩ hγ_mem hNγ hQ_pos hxy_cop
  refine ⟨aJ, rJ, γ, qScalar ((s * (a₀ * sJ) : ℕ) : ℤ), haJ1, haJ_cop, hdivJ, hγ_ne0, fun h0 => by
      have := congrArg QuadOrder.u h0; change ((s * (a₀ * sJ) : ℕ) : ℤ) = 0 at this
      have := Nat.mul_pos hs1 (Nat.mul_pos ha₀1 hsJ1); omega, ?_⟩
  rw [hI_eq, mul_left_comm, heqJ, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
    qScalar_mul_qScalar]
  simp only [Nat.cast_mul]

private theorem minkowski_element_in_primIdeal {n a₀ : ℕ} {r₀ : ℤ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n) :
    ∃ γ : QuadOrder n, γ ≠ 0 ∧ γ ∈ primIdeal n a₀ r₀ ∧
      qNormZ γ ≤ ((2 * n + 1 : ℕ) : ℤ) * (a₀ : ℤ) := by
  let b := Nat.sqrt a₀
  have hb_gt : a₀ < (b + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt a₀
  have : NeZero a₀ := ⟨by omega⟩
  have hcard_lt : Fintype.card (ZMod a₀) < Fintype.card (Fin (b + 1) × Fin (b + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; simpa [sq] using hb_gt
  let ψ : Fin (b + 1) × Fin (b + 1) → ZMod a₀ :=
    fun p => ((p.fst.val : ZMod a₀) - (r₀ : ZMod a₀) * (p.snd.val : ZMod a₀))
  obtain ⟨p₁, p₂, hp_ne, hψ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ hcard_lt
  let γ : QuadOrder n := ⟨(p₁.fst.val : ℤ) - p₂.fst.val, (p₁.snd.val : ℤ) - p₂.snd.val⟩
  refine ⟨γ, fun h0 => hp_ne (by
      have hu := congrArg QuadOrder.u h0; have hv := congrArg QuadOrder.v h0
      change (p₁.fst.val : ℤ) - p₂.fst.val = 0 at hu; change (p₁.snd.val : ℤ) - p₂.snd.val = 0 at hv
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))), ?_, ?_⟩
  · rw [mem_primIdeal_iff hdiv₀, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [γ, ψ] at hψ_eq ⊢; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination hψ_eq
  · have hu_le : -(b : ℤ) ≤ γ.u ∧ γ.u ≤ (b : ℤ) := by
      have := p₁.fst.isLt; have := p₂.fst.isLt; dsimp only [γ]; omega
    have hv_le : -(b : ℤ) ≤ γ.v ∧ γ.v ≤ (b : ℤ) := by
      have := p₁.snd.isLt; have := p₂.snd.isLt; dsimp only [γ]; omega
    have hb2 : (b : ℤ) ^ 2 ≤ (a₀ : ℤ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le a₀)
    have hu2 : γ.u ^ 2 ≤ (a₀ : ℤ) := by nlinarith
    have hv2 : γ.v ^ 2 ≤ (a₀ : ℤ) := by nlinarith
    have huv : qT n * γ.u * γ.v ≤ (a₀ : ℤ) := by
      have ht01 : qT n = 0 ∨ qT n = 1 := by unfold qT; split_ifs <;> simp
      rcases ht01 with ht | ht
      · rw [ht]; nlinarith
      · rw [ht, one_mul]; nlinarith [sq_nonneg (γ.u - γ.v)]
    have hm0_le : qM0 n ≤ (n : ℤ) := by
      obtain ⟨h3, hn3⟩ := qDisc_eq hmod
      by_cases h : n % 8 = 3
      · have := (h3 h).right.left; omega
      · rw [(hn3 h).right.left]
    unfold qNormZ; push_cast
    nlinarith [sq_nonneg γ.v, mul_nonneg (show 0 ≤ (n : ℤ) - qM0 n by linarith) (sq_nonneg γ.v)]

private theorem bounded_primIdeal_quotient {n a₀ : ℕ} {r₀ : ℤ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n)
    {γ : QuadOrder n} (hγ_ne : γ ≠ 0) (hγ_mem : γ ∈ primIdeal n a₀ r₀)
    (hNγ_le : qNormZ γ ≤ ((2 * n + 1 : ℕ) : ℤ) * (a₀ : ℤ)) :
    ∃ (sK aK : ℕ) (rK : ℤ),
      1 ≤ sK ∧ 1 ≤ aK ∧ aK ≤ 2 * n + 1 ∧ 0 ≤ rK ∧ rK < (aK : ℤ) ∧
      (aK : ℤ) ∣ rK ^ 2 + qT n * rK + qM0 n ∧
      Ideal.span ({qScalar ((sK * sK * aK : ℕ) : ℤ)} : Set (QuadOrder n)) * primIdeal n a₀ r₀ =
        Ideal.span ({qScalar (sK : ℤ) * γ} : Set (QuadOrder n)) * primIdeal n aK rK := by
  let I₀ := primIdeal n a₀ r₀
  have hI₀_mul := primIdeal_mul_conjIdeal hn5 hsf hmod ha₀1 hdiv₀
  let K := idealDivScalar (a₀ : ℤ) (Ideal.span ({γ} : Set (QuadOrder n)) * conjIdeal I₀)
  have ha0K : Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * K =
      Ideal.span ({γ} : Set (QuadOrder n)) * conjIdeal I₀ :=
    span_qScalar_mul_idealDivScalar (a₀ : ℤ)
      (hI₀_mul ▸ Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hγ_mem)))
  have hγ_eq_I0K : Ideal.span ({γ} : Set (QuadOrder n)) = I₀ * K := by
    have ha0_ne : (qScalar (a₀ : ℤ) : QuadOrder n) ≠ 0 := fun h0 => by
      have := congrArg QuadOrder.u h0; change (a₀ : ℤ) = 0 at this; omega
    apply ideal_span_singleton_mul_cancel hn5 hmod ha0_ne
    calc Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * Ideal.span ({γ} : Set (QuadOrder n))
        = (I₀ * conjIdeal I₀) * Ideal.span ({γ} : Set (QuadOrder n)) := by rw [hI₀_mul]
      _ = I₀ * (Ideal.span ({γ} : Set (QuadOrder n)) * conjIdeal I₀) := by
            rw [mul_assoc, mul_comm (conjIdeal I₀)]
      _ = I₀ * (Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * K) := by rw [ha0K]
      _ = Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * (I₀ * K) := by rw [mul_left_comm]
  have hK_ne : K ≠ ⊥ := fun hK0 => by
    rw [hK0, Ideal.mul_bot] at hγ_eq_I0K
    exact hγ_ne (Ideal.mem_bot.mp (hγ_eq_I0K ▸ Ideal.subset_span rfl))
  have hconjK_ne : conjIdeal K ≠ ⊥ := conjIdeal_ne_bot hn5 hsf hmod hK_ne
  obtain ⟨sK, aK, rK, hsK1, haK1, hrK_nn, hrK_lt, hdivK, hcK_eq⟩ :=
    exists_hnf_of_ne_bot hn5 hmod hconjK_ne
  have hcK_norm : K * conjIdeal K =
      Ideal.span ({qScalar ((sK * sK * aK : ℕ) : ℤ)} : Set (QuadOrder n)) := by
    have h1 : conjIdeal K * conjIdeal (conjIdeal K) =
        Ideal.span ({qScalar ((sK * sK * aK : ℕ) : ℤ)} : Set (QuadOrder n)) := by
      rw [hcK_eq]; exact scale_primIdeal_mul_conjIdeal hn5 hsf hmod haK1 hdivK
    rwa [conjIdeal_conjIdeal, mul_comm] at h1
  have hNK_eq : a₀ * (sK * sK * aK) = (qNormZ γ).toNat := by
    have hmul : Ideal.span ({γ} : Set (QuadOrder n)) *
        conjIdeal (Ideal.span ({γ} : Set (QuadOrder n))) = (I₀ * K) * conjIdeal (I₀ * K) := by
      rw [hγ_eq_I0K]
    rw [span_singleton_mul_conjIdeal_eq_norm hn5 hmod γ,
      show conjIdeal (I₀ * K) = conjIdeal I₀ * conjIdeal K from Ideal.map_mul _ _ _,
      ideal_mul_rearr4, hI₀_mul, hcK_norm, Ideal.span_singleton_mul_span_singleton,
      qScalar_mul_qScalar, ← Nat.cast_mul] at hmul
    have hNpos : 1 ≤ (qNormZ γ).toNat := by have := qNormZ_pos hn5 hmod hγ_ne; omega
    exact (span_qScalar_eq_iff (Nat.mul_pos ha₀1 (Nat.mul_pos (Nat.mul_pos hsK1 hsK1) haK1))
      hNpos).mp hmul.symm
  have haK_le : aK ≤ 2 * n + 1 := by
    have h2 : ((a₀ * (sK * sK * aK) : ℕ) : ℤ) = qNormZ γ := by
      rw [hNK_eq, Int.toNat_of_nonneg (qNormZ_nonneg hn5 hmod γ)]
    rw [Nat.cast_mul] at h2
    have hle1 : sK * sK * aK ≤ 2 * n + 1 := by
      exact_mod_cast (by nlinarith : ((sK * sK * aK : ℕ) : ℤ) ≤ ((2 * n + 1 : ℕ) : ℤ))
    have hle2 : aK ≤ sK * sK * aK := Nat.le_mul_of_pos_left aK (Nat.mul_pos hsK1 hsK1)
    omega
  refine ⟨sK, aK, rK, hsK1, haK1, haK_le, hrK_nn, hrK_lt, hdivK, ?_⟩
  rw [← hcK_norm, mul_comm (K * conjIdeal K), ← mul_assoc, ← hγ_eq_I0K, hcK_eq, ← mul_assoc,
    Ideal.span_singleton_mul_span_singleton, mul_comm γ]

/-- Minkowski pigeonhole bound in `QuadOrder n`: every nonzero ideal class contains a primitive
ideal `primIdeal n a r` with `1 ≤ a ≤ 2 * n + 1` and `0 ≤ r < a`. -/
theorem exists_bounded_primIdeal_in_class {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (r : ℤ) (α β : QuadOrder n),
      1 ≤ a ∧ a ≤ 2 * n + 1 ∧ 0 ≤ r ∧ r < (a : ℤ) ∧
      (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n ∧ α ≠ 0 ∧ β ≠ 0 ∧
      Ideal.span ({α} : Set (QuadOrder n)) * I =
        Ideal.span ({β} : Set (QuadOrder n)) * primIdeal n a r := by
  obtain ⟨s, a₀, r₀, hs1, ha₀1, _, _, hdiv₀, hI_eq⟩ := exists_hnf_of_ne_bot hn5 hmod hI
  obtain ⟨γ, hγ_ne, hγ_mem, hNγ_le⟩ := minkowski_element_in_primIdeal hn5 hmod ha₀1 hdiv₀
  obtain ⟨sK, aK, rK, hsK1, haK1, haK_le, hrK_nn, hrK_lt, hdivK, heq0⟩ :=
    bounded_primIdeal_quotient hn5 hsf hmod ha₀1 hdiv₀ hγ_ne hγ_mem hNγ_le
  refine ⟨aK, rK, qScalar ((sK * sK * aK : ℕ) : ℤ), qScalar ((s * sK : ℕ) : ℤ) * γ,
    haK1, haK_le, hrK_nn, hrK_lt, hdivK,
    fun h0 => by
      have := congrArg QuadOrder.u h0; change ((sK * sK * aK : ℕ) : ℤ) = 0 at this
      have := Nat.mul_pos (Nat.mul_pos hsK1 hsK1) haK1; omega,
    fun h0 => (quadOrder_mul_eq_zero hn5 hmod h0).elim
      (fun hs0 => by
        have := congrArg QuadOrder.u hs0; change ((s * sK : ℕ) : ℤ) = 0 at this
        have := Nat.mul_pos hs1 hsK1; omega) hγ_ne, ?_⟩
  rw [hI_eq, mul_left_comm, heq0, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
    ← mul_assoc, qScalar_mul_qScalar]
  simp only [Nat.cast_mul]

/-! ### 5. Finite abelian ideal class group `QuadClassGrp` -/

/-- Nonzero ideals of `QuadOrder n`. -/
@[expose] def QuadNZ (n : ℕ) : Type := {I : Ideal (QuadOrder n) // I ≠ ⊥}

/-- Ideal equivalence relation `span {α} * I = span {β} * J` on nonzero ideals. -/
@[expose] def quadRel (n : ℕ) (I J : QuadNZ n) : Prop :=
  ∃ α β : QuadOrder n, α ≠ 0 ∧ β ≠ 0 ∧
    Ideal.span ({α} : Set (QuadOrder n)) * I.val =
      Ideal.span ({β} : Set (QuadOrder n)) * J.val

/-- `quadRel n` is an equivalence relation. -/
theorem quadRel_equiv {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    Equivalence (quadRel n) :=
  { refl := fun _ => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    symm := fun ⟨α, β, hα, hβ, heq⟩ => ⟨β, α, hβ, hα, heq.symm⟩
    trans := fun {I J K} ⟨α₁, β₁, hα₁, hβ₁, h1⟩ ⟨α₂, β₂, hα₂, hβ₂, h2⟩ => by
      refine ⟨α₂ * α₁, β₁ * β₂,
        fun h => by rcases quadOrder_mul_eq_zero hn5 hmod h with h' | h' <;> tauto,
        fun h => by rcases quadOrder_mul_eq_zero hn5 hmod h with h' | h' <;> tauto, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
        mul_assoc, h1, ← mul_assoc, Ideal.mul_comm (Ideal.span ({α₂} : Set (QuadOrder n))),
        mul_assoc, h2, ← mul_assoc] }

/-- Setoid of nonzero ideals modulo principal equivalence. -/
@[expose] def quadSetoid {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) : Setoid (QuadNZ n) :=
  ⟨quadRel n, quadRel_equiv hn5 hmod⟩

/-- Ideal class group of `QuadOrder n`. -/
abbrev QuadClassGrp {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) : Type :=
  Quotient (quadSetoid hn5 hmod)

/-- Conjugate of a nonzero ideal is nonzero. -/
theorem quadConjNe {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (I : QuadNZ n) :
    conjIdeal I.val ≠ ⊥ := conjIdeal_ne_bot hn5 hsf hmod I.property

/-- Ideal multiplication respects principal ideal equivalence. -/
theorem quadMulCongr {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I₁ I₂ J₁ J₂ : QuadNZ n} (hI : quadRel n I₁ I₂) (hJ : quadRel n J₁ J₂) :
    quadRel n ⟨I₁.val * J₁.val, ideal_mul_ne_bot hn5 hmod I₁.property J₁.property⟩
      ⟨I₂.val * J₂.val, ideal_mul_ne_bot hn5 hmod I₂.property J₂.property⟩ := by
  rcases hI with ⟨α₁, β₁, hα₁, hβ₁, h1⟩; rcases hJ with ⟨α₂, β₂, hα₂, hβ₂, h2⟩
  refine ⟨α₁ * α₂, β₁ * β₂,
    fun h => by rcases quadOrder_mul_eq_zero hn5 hmod h with h' | h' <;> tauto,
    fun h => by rcases quadOrder_mul_eq_zero hn5 hmod h with h' | h' <;> tauto, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    ideal_mul_rearr4, h1, h2, ideal_mul_rearr4]

/-- Ideal conjugation respects principal ideal equivalence. -/
theorem quadInvCongr {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I J : QuadNZ n} (hIJ : quadRel n I J) :
    quadRel n ⟨conjIdeal I.val, quadConjNe hn5 hsf hmod I⟩
      ⟨conjIdeal J.val, quadConjNe hn5 hsf hmod J⟩ := by
  rcases hIJ with ⟨α, β, hα, hβ, heq⟩
  refine ⟨qConj α, qConj β, fun h => hα (by rw [← qConj_qConj α, h, qConj_zero]),
    fun h => hβ (by rw [← qConj_qConj β, h, qConj_zero]), ?_⟩
  have hmap := congrArg conjIdeal heq
  unfold conjIdeal at hmap ⊢
  rwa [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton] at hmap

/-- Abelian group structure on `QuadClassGrp hn5 hmod`. -/
@[expose, instance_reducible]
def quadClassCommGroup {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    CommGroup (QuadClassGrp hn5 hmod) where
  one := Quotient.mk (quadSetoid hn5 hmod) ⟨⊤, top_ne_bot⟩
  mul := Quotient.lift₂
    (fun I J => Quotient.mk (quadSetoid hn5 hmod)
      ⟨I.val * J.val, ideal_mul_ne_bot hn5 hmod I.property J.property⟩)
    (fun _ _ _ _ h1 h2 => Quotient.sound (quadMulCongr hn5 hmod h1 h2))
  inv := Quotient.lift
    (fun I => Quotient.mk (quadSetoid hn5 hmod) ⟨conjIdeal I.val, quadConjNe hn5 hsf hmod I⟩)
    (fun _ _ h => Quotient.sound (quadInvCongr hn5 hsf hmod h))
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [mul_assoc]⟩
  one_mul x := Quotient.inductionOn x fun _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  mul_one x := Quotient.inductionOn x fun _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  mul_comm x y := Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Ideal.mul_comm]⟩
  inv_mul_cancel x := Quotient.inductionOn x fun I => by
    apply Quotient.sound
    obtain ⟨N, hN1, hIN⟩ := ideal_mul_conjIdeal_eq_span_norm hn5 hsf hmod I.property
    refine ⟨1, qScalar (N : ℤ), one_ne_zero,
      fun h0 => by have := congrArg QuadOrder.u h0; change (N : ℤ) = 0 at this; omega, ?_⟩
    change Ideal.span ({1} : Set (QuadOrder n)) * (conjIdeal I.val * I.val) =
      Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * ⊤
    rw [Ideal.span_singleton_one, Ideal.top_mul, mul_comm, hIN, Ideal.mul_top]

/-- Finite product of ideal classes equals the class of the ideal product. -/
theorem quadClass_finset_prod {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {ι : Type*} (U : Finset ι) (g : ι → QuadNZ n)
    (hprod_ne : (∏ i ∈ U, (g i).val) ≠ ⊥) :
    let _ : CommGroup (QuadClassGrp hn5 hmod) := quadClassCommGroup hn5 hsf hmod
    (∏ i ∈ U, Quotient.mk (quadSetoid hn5 hmod) (g i)) =
      Quotient.mk (quadSetoid hn5 hmod) ⟨∏ i ∈ U, (g i).val, hprod_ne⟩ := by
  classical
  intro _
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Ideal.one_eq_top]⟩
  | @insert a W haW ihW =>
    have hW_ne : (∏ i ∈ W, (g i).val) ≠ ⊥ := fun h0 =>
      hprod_ne (by rw [Finset.prod_insert haW, h0, Ideal.mul_bot])
    have hins : ∏ i ∈ insert a W, (g i).val = (g a).val * ∏ i ∈ W, (g i).val :=
      Finset.prod_insert haW
    have hstep : Quotient.mk (quadSetoid hn5 hmod) (g a) *
        Quotient.mk (quadSetoid hn5 hmod) ⟨∏ i ∈ W, (g i).val, hW_ne⟩ =
        Quotient.mk (quadSetoid hn5 hmod)
          ⟨(g a).val * ∏ i ∈ W, (g i).val, ideal_mul_ne_bot hn5 hmod (g a).property hW_ne⟩ := rfl
    rw [Finset.prod_insert haW, ihW hW_ne, hstep]
    exact Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero,
      congrArg (Ideal.span ({1} : Set (QuadOrder n)) * ·) hins.symm⟩

/-- Finiteness of the ideal class group `QuadClassGrp hn5 hmod`. -/
theorem quadClassGrp_finite {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    Finite (QuadClassGrp hn5 hmod) := by
  let f : Fin (2 * n + 2) × Fin (2 * n + 2) → QuadClassGrp hn5 hmod := fun p =>
    if h : 1 ≤ p.fst.val ∧
        (p.fst.val : ℤ) ∣ (p.snd.val : ℤ) ^ 2 + qT n * (p.snd.val : ℤ) + qM0 n then
      Quotient.mk (quadSetoid hn5 hmod) ⟨primIdeal n p.fst.val (p.snd.val : ℤ),
        primIdeal_ne_bot h.left⟩
    else Quotient.mk (quadSetoid hn5 hmod) ⟨⊤, top_ne_bot⟩
  have hf_surj : Function.Surjective f := fun x => Quotient.inductionOn x fun I => by
    obtain ⟨a, r, α, β, ha1, ha_le, hr_nn, hr_lt, hdiv, hα, hβ, heq⟩ :=
      exists_bounded_primIdeal_in_class hn5 hsf hmod I.property
    have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
    have hdiv' : 1 ≤ a ∧
        (a : ℤ) ∣ ((r.toNat : ℕ) : ℤ) ^ 2 + qT n * ((r.toNat : ℕ) : ℤ) + qM0 n := by
      rw [hr_cast]; exact ⟨ha1, hdiv⟩
    refine ⟨(⟨a, by omega⟩, ⟨r.toNat, by omega⟩), ?_⟩
    dsimp only [f]; rw [dite_eq_left hdiv']; symm
    have heq' : Ideal.span ({α} : Set (QuadOrder n)) * I.val =
        Ideal.span ({β} : Set (QuadOrder n)) * primIdeal n a (r.toNat : ℤ) := by
      rw [hr_cast]; exact heq
    exact Quotient.sound ⟨α, β, hα, hβ, heq'⟩
  exact Finite.of_surjective f hf_surj

end Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal
