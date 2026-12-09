/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cornacchia's Algorithm, Pell Cyclic Powers, Hurwitz Quaternions, and Jacobi's Four-Square Theorem

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`),
fully computable (`0` `noncomputable` public definitions) development of three classical pillars of
Diophantine and algorithmic number theory using only `ℕ`, `ℤ`, finite sets, and `ZMod`:

1. **Cornacchia's Euclidean algorithm and prime representations `x² + d y² = p`:**
   Computable Euclidean-descent solver `cornacchia`, complete `iff` characterization for every
   prime `p` and `1 ≤ d < p` via pure-`ℕ` continuants (G. Cornacchia 1908; A. Nitaj 1995),
   unconditional success and exact congruence/uniqueness theorems for `d ∈ {1, 2, 3}` (Fermat,
   Euler; proved without importing `QuadraticReciprocity`), and the class-number-`2` counterexample
   at `(p, d) = (7, 5)`.
2. **Pure-`ℤ` Pell cyclic powers `x² - D y² = 1`:**
   Exact cyclic generation of all positive solutions by formal powers `pellPow` from the minimal
   positive fundamental solution (reusing `lagrange_sqrtCF_fundamental_pell` from
   `ContinuedFractionsLegendreLagrangeAndNegativePell.lean`) for every non-square `D : ℕ`
   (J.-L. Lagrange 1768), together with the positive-square obstruction
   `not_exists_pell_pos_of_isSquare`.
3. **Hurwitz integer quaternions and Jacobi's exact four-square counting theorem:**
   Doubled-coordinate Hurwitz integer quaternion ring (`HurwitzQuat`), norm-Euclidean left
   division, enumeration of all `24` Hurwitz units (A. Hurwitz 1896), explicit `M₂(ZMod p)`
   representation giving `p + 1` norm-`p` left ideals for odd primes `p`, and C. G. J. Jacobi's
   (1829) exact formula `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d` with odd, even, coprime-multiplicativity,
   and J.-L. Lagrange's (1770) four-square corollaries.

## Relation to Mathlib and CslibFrontier

None of Mathlib's `SumTwoSquares`, `SumFourSquares`, `Pell`, `Quaternion`, or
`QuadraticReciprocity` modules is imported (`assert_not_exists Real`, `assert_not_exists Complex`):

* `Mathlib.NumberTheory.SumTwoSquares` and
  `Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity` publicly import `Real` and `Complex`;
  this module proves computable Cornacchia Euclidean descent (`1 ≤ d < p` `iff`) and exact `ℕ × ℕ`
  uniqueness for `x² + d y² = p` (`d ∈ {1, 2, 3}`) directly over `ℕ`, `ℤ`, and `ZMod p`,
  complementing `GaussCompositionBhargavaCubesAndHeegner.lean`
  (`principalBQF_eval_eq_odd_prime_iff`) and
  `LegendreHasseMinkowskiGaussReciprocityAndEisensteinFLT3.lean` (`prime_eq_eisenstein_norm_iff`
  and Legendre/Holzer ternary quadratic forms).
* `ContinuedFractionsLegendreLagrangeAndNegativePell.lean` (`lagrange_sqrtCF_fundamental_pell`) is
  imported privately to supply the constructive fundamental positive Pell solution without
  duplicating Pell existence; here `pellPow`, `existsUnique_pell_fundamental_and_powers`, and
  `not_exists_pell_pos_of_isSquare` add the exact `∃! k ≥ 1` cyclic power bijection and square
  obstruction over `ℕ × ℕ` (avoiding `Mathlib.NumberTheory.Pell`'s private `Real` dependency).
* `Mathlib.NumberTheory.SumFourSquares` (`Nat.sum_four_squares`, depending only on
  `Mathlib.FieldTheory.Finite.Basic`) and `Mathlib.Algebra.Quaternion` (`QuaternionAlgebra`, whose
  `ℤ`-specialization gives only the index-`2` Lipschitz subring) have zero-`Real`, zero-`Complex`
  public interfaces; here the half-integer Hurwitz maximal order `HurwitzQuat` yields Jacobi's
  exact count `fourSquareCount`, with `lagrange_four_squares` retained as a `10`-line positivity
  corollary of `jacobi_fourSquareCount`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaLoop`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia`: computable Cornacchia Euclidean
  solver for `x² + d y² = p`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.pellPow`: formal power `(x₁ + y₁ √D)^k` in
  `ℕ × ℕ`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.HurwitzQuat`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.instRingHurwitzQuat`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzNorm`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzUnits`: doubled-coordinate Hurwitz
  integer quaternion ring, reduced norm, and the `24`-element unit `Finset`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareReps`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount`: computable `Finset` of signed
  integer four-square representations and Jacobi's count `r₄(n)`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_sound`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_iff`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep_spec_of_le_three`:
  soundness, complete prime `iff`, and unconditional `d ≤ 3` correctness for Cornacchia's
  Euclidean algorithm.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_two_mul_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_three_mul_sq_iff_and_unique`:
  exact prime congruence and uniqueness characterizations for `x² + d y²` (`d ∈ {1, 2, 3}`).
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.existsUnique_pell_fundamental_and_powers`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.not_exists_pell_pos_of_isSquare`: fundamental
  solution, cyclic power bijection, and positive-square obstruction for Pell's equation.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzNorm_mul`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzQuat_left_div`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.card_hurwitzUnits_and_mem`: Hurwitz norm
  multiplicativity, norm-Euclidean left-ideal division, and `24`-element unit enumeration.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.jacobi_fourSquareCount`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_odd`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_two_pow_mul_odd`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_coprime_mul`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.lagrange_four_squares`: Jacobi's exact
  four-square theorem, parity and multiplicativity corollaries, and Lagrange's theorem.

## Interface specifications and witnesses

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzQuat_ring_spec`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.mem_fourSquareReps_iff`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.fourSquareCount_zero`: Hamilton coordinate
  specification for `instRingHurwitzQuat`, membership characterization for `fourSquareReps`, and
  base count `r₄(0) = 1`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_seven_five_counterexample`:
  class-number-`2` counterexample `(p, d) = (7, 5)` for single-step Cornacchia.

## References

* G. Cornacchia, *Su di un metodo per la risoluzione in numeri interi dell'equazione
  `∑_{h=0}^n C_h x^{n-h} y^h = P`*, Giorn. Mat. Battaglini **46** (1908), 33–90.
* A. Nitaj, *L'algorithme de Cornacchia*, Expo. Math. **13** (1995), no. 4, 358–365.
* J.-L. Lagrange, *Solution d'un problème d'arithmétique*, Mélanges Philos. Math. Soc. Roy. Turin
  **4** (1766–1769, publ. 1773), Œuvres de Lagrange, Vol. 1, 671–731; *Démonstration d'un théorème
  d'arithmétique*, Nouv. Mém. Acad. Roy. Sci. Belles-Lettres Berlin (1770, publ. 1772), 123–133.
* A. Hurwitz, *Ueber die Zahlentheorie der Quaternionen*, Nachr. Ges. Wiss. Göttingen Math.-Phys.
  Kl. (1896), 313–340.
* C. G. J. Jacobi, *Fundamenta Nova Theoriae Functionum Ellipticarum*, Borntraeger, Königsberg,
  1829, §§40, 65–66.
-/
public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

open scoped BigOperators

private theorem nat_mul_lt_of_sq_lt {a b p : ℕ} (ha : a ^ 2 < p) (hb : b ^ 2 < p) :
    a * b < p := by
  rw [← pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)]
  have hmul : a ^ 2 * b ^ 2 < p * p := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · have hp_pos : 0 < p := by nlinarith
      nlinarith
    · exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  calc
    (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
    _ < p * p := hmul
    _ = p ^ 2 := by ring

private theorem nat_sq_mod (n m : ℕ) : n ^ 2 % m = (n % m) ^ 2 % m := by
  rw [sq, Nat.mul_mod, ← sq]

private theorem sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [nat_sq_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> decide

private theorem sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [nat_sq_mod]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> decide

private theorem sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [nat_sq_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases (n % 3) <;> decide

private theorem brahmagupta_add_int (d x₁ y₁ x₂ y₂ : ℤ) :
    (x₁ ^ 2 + d * y₁ ^ 2) * (x₂ ^ 2 + d * y₂ ^ 2) =
      (x₁ * x₂ - d * y₁ * y₂) ^ 2 + d * (x₁ * y₂ + x₂ * y₁) ^ 2 := by ring

private theorem prime_sol_pos {p d x y : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (h : x ^ 2 + d * y ^ 2 = p) : 1 ≤ x ∧ 1 ≤ y := by
  constructor
  · by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0] at h
    rcases hp.eq_one_or_self_of_dvd d ⟨y ^ 2, by omega⟩ with rfl | rfl
    · exact hp.not_isSquare ⟨y, by nlinarith⟩
    · omega
  · by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0] at h
    exact hp.not_isSquare ⟨x, by nlinarith⟩

/-! ### 1. Cornacchia's (1908) Euclidean algorithm & complete zero-`Real` Pell equation -/

/-- Extended Euclidean worker for Cornacchia's algorithm, terminating at the first `b² < p`. -/
@[expose] def cornacchiaLoop (p a b ta tb : ℕ) : ℕ × ℕ :=
  if _ : 1 ≤ b ∧ p ≤ b * b then
    cornacchiaLoop p b (a % b) tb (ta + a / b * tb)
  else
    (b, tb)
termination_by b
decreasing_by exact Nat.mod_lt a ‹1 ≤ b ∧ p ≤ b * b›.left

/-- Cornacchia's computable candidate `(x, y)` for `x² + d y² = p` from a root `r² ≡ -d (mod p)`. -/
@[expose] def cornacchiaStep (p r : ℕ) : ℕ × ℕ :=
  cornacchiaLoop p p r 0 1

/-- Verified computable Cornacchia solver returning `some (x, y)` iff `(x, y)` solves
`x² + d y² = p`. -/
@[expose] def cornacchia (p d r : ℕ) : Option (ℕ × ℕ) :=
  let xy := cornacchiaStep p r
  if xy.fst ^ 2 + d * xy.snd ^ 2 = p then some xy else none

/-- Soundness of `cornacchia`: any `some (x, y)` output solves `x² + d y² = p`. -/
theorem cornacchia_sound {p d r x y : ℕ} (h : cornacchia p d r = some (x, y)) :
    x ^ 2 + d * y ^ 2 = p := by
  unfold cornacchia at h
  generalize hstep : cornacchiaStep p r = xy at h
  rcases xy with ⟨x', y'⟩
  dsimp only at h
  split_ifs at h with hEq
  have hpair := Option.some.inj h
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  exact hEq

private theorem cornacchiaLoop_invariants {p r : ℕ} (hp : 2 ≤ p) :
    ∀ b a ta tb : ℕ, ∀ sgnA sgnB : ℤ,
      a * tb + b * ta = p →
      p ≤ a * a →
      1 ≤ b →
      1 ≤ tb →
      b < a →
      Nat.gcd a b = 1 →
      (ta = 0 → tb = 1) →
      (sgnA = 1 ∨ sgnA = -1) →
      sgnB = -sgnA →
      (p : ℤ) ∣ (a : ℤ) - sgnA * (ta : ℤ) * (r : ℤ) →
      (p : ℤ) ∣ (b : ℤ) - sgnB * (tb : ℤ) * (r : ℤ) →
      ∃ rk tk : ℕ, ∃ sgn : ℤ,
        let xy := cornacchiaLoop p a b ta tb
        rk * xy.snd + xy.fst * tk = p ∧
        xy.fst ^ 2 < p ∧
        p ≤ rk ^ 2 ∧
        1 ≤ xy.fst ∧
        1 ≤ xy.snd ∧
        xy.snd ^ 2 < p ∧
        (sgn = 1 ∨ sgn = -1) ∧
        (p : ℤ) ∣ (xy.fst : ℤ) - sgn * (xy.snd : ℤ) * (r : ℤ) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a ta tb sgnA sgnB hlin ha2 hb1 htb1 hba hgcd hta0 hsgnA hsgnB hdvdA hdvdB
    rw [cornacchiaLoop]
    by_cases hcond : 1 ≤ b ∧ p ≤ b * b
    · rw [dite_eq_left hcond]
      have hb2 : 2 ≤ b := by nlinarith
      have hmod_pos : 1 ≤ a % b := by
        by_contra h0
        have hmod0 : a % b = 0 := by omega
        have hbdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hmod0
        have hgb : Nat.gcd a b = b := Nat.gcd_eq_right hbdvd
        omega
      have hmod_lt : a % b < b := Nat.mod_lt a hb1
      have hdiv_ge : 1 ≤ a / b := Nat.div_pos (le_of_lt hba) hb1
      have htb'_ge : 1 ≤ ta + a / b * tb := by nlinarith
      have hlin' : b * (ta + a / b * tb) + a % b * tb = p := by
        have hdiv : a / b * b + a % b = a := Nat.div_add_mod' a b
        nlinarith
      have hgcd' : Nat.gcd b (a % b) = 1 := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      have hta0' : tb = 0 → ta + a / b * tb = 1 := fun h => by omega
      have hsgnB' : sgnB = 1 ∨ sgnB = -1 := by omega
      have hdvdB' : (p : ℤ) ∣ ((a % b : ℕ) : ℤ) -
          (-sgnB) * ((ta + a / b * tb : ℕ) : ℤ) * (r : ℤ) := by
        rcases hdvdA with ⟨kA, hkA⟩
        rcases hdvdB with ⟨kB, hkB⟩
        refine ⟨kA - ((a / b : ℕ) : ℤ) * kB, ?_⟩
        have hdivZ : ((a / b : ℕ) : ℤ) * (b : ℤ) + ((a % b : ℕ) : ℤ) = (a : ℤ) := by
          exact_mod_cast Nat.div_add_mod' a b
        rw [Nat.cast_add, Nat.cast_mul, hsgnB]
        rw [hsgnB] at hkB
        linear_combination hkA - ((a / b : ℕ) : ℤ) * hkB + hdivZ
      exact ih (a % b) hmod_lt b tb (ta + a / b * tb) sgnB (-sgnB)
        hlin' hcond.right hmod_pos htb'_ge hmod_lt hgcd' hta0' hsgnB' rfl hdvdB hdvdB'
    · rw [dite_eq_right hcond]
      have hb_lt : b ^ 2 < p := by
        have : ¬ p ≤ b * b := fun h => hcond ⟨hb1, h⟩
        nlinarith
      have ha_sq : p ≤ a ^ 2 := by nlinarith
      have htb_lt : tb ^ 2 < p := by
        by_cases hta : ta = 0
        · have htb1' : tb = 1 := hta0 hta
          rw [htb1']
          omega
        · have hta1 : 1 ≤ ta := by omega
          have hbta : 1 ≤ b * ta := Nat.mul_pos hb1 hta1
          have hatb_lt : a * tb < p := by omega
          have hmul : p * tb ^ 2 ≤ a ^ 2 * tb ^ 2 := Nat.mul_le_mul_right _ ha_sq
          have hsq : (a * tb) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hatb_lt (by decide : 2 ≠ 0)
          have hsq' : a ^ 2 * tb ^ 2 < p ^ 2 := by
            rw [← mul_pow]
            exact hsq
          have hlt2 : p * tb ^ 2 < p * p := by
            calc
              p * tb ^ 2 ≤ a ^ 2 * tb ^ 2 := hmul
              _ < p ^ 2 := hsq'
              _ = p * p := by ring
          exact Nat.lt_of_mul_lt_mul_left hlt2
      exact ⟨a, ta, sgnB, hlin, hb_lt, ha_sq, hb1, htb1, htb_lt, by omega, hdvdB⟩

private theorem cornacchiaStep_invariants {p d r : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (hr : r < p) (hdvd : p ∣ r ^ 2 + d) :
    ∃ rk tk : ℕ, ∃ sgn : ℤ,
      let xy := cornacchiaStep p r
      rk * xy.snd + xy.fst * tk = p ∧
      xy.fst ^ 2 < p ∧
      p ≤ rk ^ 2 ∧
      1 ≤ xy.fst ∧
      1 ≤ xy.snd ∧
      xy.snd ^ 2 < p ∧
      (sgn = 1 ∨ sgn = -1) ∧
      (p : ℤ) ∣ (xy.fst : ℤ) - sgn * (xy.snd : ℤ) * (r : ℤ) ∧
      p ∣ xy.fst ^ 2 + d * xy.snd ^ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hdvd
    have hpd : p ∣ d := by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using hdvd
    have := Nat.le_of_dvd (by omega) hpd
    omega
  have hgcd : Nat.gcd p r = 1 := by
    have hndvd : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt hr1 hr
    exact (hp.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one
  obtain ⟨rk, tk, sgn, hlin, hx2, hrk2, hx1, hy1, hy2, hsgn, hcong⟩ :=
    cornacchiaLoop_invariants (r := r) hp2 r p 0 1 (-1) 1 (by ring) (by nlinarith) hr1 le_rfl
      hr hgcd (fun _ => rfl) (Or.inr rfl) (by decide) ⟨1, by ring⟩ ⟨0, by ring⟩
  refine ⟨rk, tk, sgn, hlin, hx2, hrk2, hx1, hy1, hy2, hsgn, hcong, ?_⟩
  change p ∣ (cornacchiaLoop p p r 0 1).fst ^ 2 + d * (cornacchiaLoop p p r 0 1).snd ^ 2
  generalize cornacchiaLoop p p r 0 1 = xy at hcong ⊢
  have hdvdZ : (p : ℤ) ∣ (xy.fst : ℤ) ^ 2 + (d : ℤ) * (xy.snd : ℤ) ^ 2 := by
    rcases hcong with ⟨k1, hk1⟩
    rcases hdvd with ⟨k2, hk2⟩
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hk2Z : (r : ℤ) ^ 2 + (d : ℤ) = (p : ℤ) * (k2 : ℤ) := by exact_mod_cast hk2
    refine ⟨k1 * ((xy.fst : ℤ) + sgn * (xy.snd : ℤ) * (r : ℤ)) + (xy.snd : ℤ) ^ 2 * (k2 : ℤ), ?_⟩
    linear_combination
      ((xy.fst : ℤ) + sgn * (xy.snd : ℤ) * (r : ℤ)) * hk1 +
      (xy.snd : ℤ) ^ 2 * hk2Z +
      ((xy.snd : ℤ) * (r : ℤ)) ^ 2 * hsgn2
  exact_mod_cast hdvdZ

private theorem cornacchiaStep_eq_of_exists_sol {p d r : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hdp : d < p) (hr : r < p) (hdvd : p ∣ r ^ 2 + d)
    (hsol : ∃ x₀ y₀ : ℕ, x₀ ^ 2 + d * y₀ ^ 2 = p) :
    (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 = p := by
  obtain ⟨x₀, y₀, hxy₀⟩ := hsol
  obtain ⟨hx₀1, hy₀1⟩ := prime_sol_pos hp hd1 hdp hxy₀
  have hx₀_sq : x₀ ^ 2 < p := by nlinarith
  have hy₀_sq : y₀ ^ 2 < p := by nlinarith
  have hcop_xdy : Nat.Coprime x₀ (d * y₀) := by
    by_contra hnc
    have hg1 : Nat.gcd x₀ (d * y₀) ≠ 1 := hnc
    set q := (Nat.gcd x₀ (d * y₀)).minFac
    have hqP : q.Prime := Nat.minFac_prime hg1
    have hqg : q ∣ Nat.gcd x₀ (d * y₀) := Nat.minFac_dvd _
    have hqx : q ∣ x₀ := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqdy : q ∣ d * y₀ := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hqp : q ∣ p := by
      rw [← hxy₀]
      exact dvd_add (dvd_trans hqx (dvd_pow_self _ (by decide)))
        (dvd_trans hqdy ⟨y₀, by ring⟩)
    rcases hp.eq_one_or_self_of_dvd q hqp with hq1 | hqp_eq
    · exact hqP.ne_one hq1
    · rw [hqp_eq] at hqx
      have := Nat.le_of_dvd (by omega) hqx
      nlinarith
  have hcop_xy : Nat.Coprime x₀ y₀ := hcop_xdy.coprime_mul_left_right
  have heps : ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
      (p : ℤ) ∣ (r : ℤ) * (y₀ : ℤ) - eps * (x₀ : ℤ) := by
    have hmul : (p : ℤ) ∣ ((r : ℤ) * (y₀ : ℤ) - (x₀ : ℤ)) * ((r : ℤ) * (y₀ : ℤ) + (x₀ : ℤ)) := by
      rcases hdvd with ⟨k, hk⟩
      have hkZ : (r : ℤ) ^ 2 + (d : ℤ) = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
      have hxyZ : (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hxy₀
      refine ⟨(k : ℤ) * (y₀ : ℤ) ^ 2 - 1, ?_⟩
      linear_combination (y₀ : ℤ) ^ 2 * hkZ - hxyZ
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd hmul with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h1⟩
    · exact ⟨-1, Or.inr rfl, by
        convert h2 using 1
        ring⟩
  obtain ⟨rk, tk, sgn, hlin, hx2, hrk2, hx1, hy1, hy2, hsgn, hcong, hdvd_sol⟩ :=
    cornacchiaStep_invariants hp hd1 hdp hr hdvd
  generalize cornacchiaStep p r = xy at hlin hx2 hx1 hy1 hy2 hcong hdvd_sol ⊢
  rcases xy with ⟨x, y⟩
  dsimp only at hlin hx2 hx1 hy1 hy2 hcong hdvd_sol ⊢
  obtain ⟨eps, heps_val, heps_dvd⟩ := heps
  set del : ℤ := sgn * eps
  have hdel_val : del = 1 ∨ del = -1 := by
    rcases hsgn with rfl | rfl <;> rcases heps_val with rfl | rfl <;> norm_num [del]
  have hdel_dvd : (p : ℤ) ∣ (x : ℤ) * (y₀ : ℤ) - del * ((y : ℤ) * (x₀ : ℤ)) := by
    rcases hcong with ⟨k1, hk1⟩
    rcases heps_dvd with ⟨k2, hk2⟩
    refine ⟨k1 * (y₀ : ℤ) + sgn * (y : ℤ) * k2, ?_⟩
    dsimp only [del]
    linear_combination (y₀ : ℤ) * hk1 + sgn * (y : ℤ) * hk2
  have hxy0_lt : x * y₀ < p := nat_mul_lt_of_sq_lt hx2 hy₀_sq
  have hyx0_lt : y * x₀ < p := nat_mul_lt_of_sq_lt hy2 hx₀_sq
  rcases hdel_val with hdel1 | hdelm1
  · rw [hdel1, one_mul] at hdel_dvd
    have heqZ : (x : ℤ) * (y₀ : ℤ) = (y : ℤ) * (x₀ : ℤ) := by
      rcases hdel_dvd with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      nlinarith
    have heq : x * y₀ = y * x₀ := by exact_mod_cast heqZ
    have hx₀_dvd : x₀ ∣ x := hcop_xy.dvd_of_dvd_mul_right ⟨y, by linarith⟩
    rcases hx₀_dvd with ⟨c, hc⟩
    have hyc : y = c * y₀ := by
      have : x₀ * (c * y₀) = x₀ * y := by nlinarith
      exact (Nat.mul_left_cancel (by omega) this).symm
    have hcdvd : c ∣ p := by
      rw [← hlin, hc, hyc]
      exact ⟨rk * y₀ + x₀ * tk, by ring⟩
    have hc_pos : 1 ≤ c := by nlinarith
    have hc_lt : c < p := by nlinarith
    rcases hp.eq_one_or_self_of_dvd c hcdvd with hc1 | hcp
    · rw [hc, hyc, hc1, mul_one, one_mul]
      exact hxy₀
    · omega
  · rw [hdelm1] at hdel_dvd
    have hsum_dvd : (p : ℤ) ∣ (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) := by
      convert hdel_dvd using 1
      ring
    have hsum_eq : x * y₀ + y * x₀ = p := by
      rcases hsum_dvd with ⟨k, hk⟩
      have hpos : (0 : ℤ) < (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) := by
        have : 1 ≤ x * y₀ := Nat.mul_pos hx1 hy₀1
        omega
      have hup : (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) < 2 * (p : ℤ) := by
        have : x * y₀ + y * x₀ < 2 * p := by omega
        exact_mod_cast this
      have hp_pos : (0 : ℤ) < (p : ℤ) := by have := hp.two_le; omega
      have hk1 : k = 1 := by nlinarith only [hk, hpos, hup, hp_pos]
      have : (x : ℤ) * (y₀ : ℤ) + (y : ℤ) * (x₀ : ℤ) = (p : ℤ) := by
        rw [hk, hk1, mul_one]
      exact_mod_cast this
    by_cases hd1_eq : d = 1
    · rw [hd1_eq] at hdvd_sol ⊢
      rcases hdvd_sol with ⟨m, hm⟩
      have hpos : 1 ≤ x ^ 2 + 1 * y ^ 2 := by nlinarith only [hx1, hy1]
      have hlt : x ^ 2 + 1 * y ^ 2 < 2 * p := by omega
      have hm1 : m = 1 := by nlinarith only [hm, hpos, hlt]
      rw [hm, hm1, mul_one]
    · have hd2 : 2 ≤ d := by omega
      have hbrah : ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * (p : ℤ) =
          ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 +
          (d : ℤ) * (p : ℤ) ^ 2 := by
        have hxyZ : (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hxy₀
        have hsumZ : (x : ℤ) * (y₀ : ℤ) + (x₀ : ℤ) * (y : ℤ) = (p : ℤ) := by
          rw [mul_comm (x₀ : ℤ) (y : ℤ)]; exact_mod_cast hsum_eq
        calc
          ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * (p : ℤ)
            = ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * ((x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2) := by
                rw [hxyZ]
          _ = ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 +
                (d : ℤ) * ((x : ℤ) * (y₀ : ℤ) + (x₀ : ℤ) * (y : ℤ)) ^ 2 :=
                brahmagupta_add_int _ _ _ _ _
          _ = ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 +
                (d : ℤ) * (p : ℤ) ^ 2 := by rw [hsumZ]
      have hge : d * p ≤ x ^ 2 + d * y ^ 2 := by
        have hsqnn : 0 ≤ ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 := sq_nonneg _
        have hdp2 : (d : ℤ) * (p : ℤ) ^ 2 = (d : ℤ) * (p : ℤ) * (p : ℤ) := by ring
        have hgeZ : (d : ℤ) * (p : ℤ) * (p : ℤ) ≤
            ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * (p : ℤ) := by
          linarith only [hbrah, hsqnn, hdp2]
        have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
        have : (d : ℤ) * (p : ℤ) ≤ (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2 :=
          le_of_mul_le_mul_right hgeZ hp_pos
        exact_mod_cast this
      have hlt : x ^ 2 + d * y ^ 2 < (d + 1) * p := by
        have hdy : d * y ^ 2 < d * p := Nat.mul_lt_mul_of_pos_left hy2 (by omega)
        have hdp' : (d + 1) * p = p + d * p := by ring
        omega
      rcases hdvd_sol with ⟨m, hm⟩
      have hm_eq : m = d := by
        have h1 : d * p ≤ p * m := by omega
        have h2 : p * m < (d + 1) * p := by omega
        have h1' : p * d ≤ p * m := by linarith only [h1]
        have h2' : p * m < p * (d + 1) := by linarith only [h2]
        have hdm : d ≤ m := Nat.le_of_mul_le_mul_left h1' hp.pos
        have hmd : m < d + 1 := Nat.lt_of_mul_lt_mul_left h2'
        omega
      have hxd_eq : x ^ 2 + d * y ^ 2 = d * p := by rw [hm, hm_eq, mul_comm]
      have hxx0 : x * x₀ = d * y * y₀ := by
        have hsq0 : ((x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ)) ^ 2 = 0 := by
          have hxdZ : (x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2 = (d : ℤ) * (p : ℤ) := by
            exact_mod_cast hxd_eq
          have hdp2 : ((x : ℤ) ^ 2 + (d : ℤ) * (y : ℤ) ^ 2) * (p : ℤ) = (d : ℤ) * (p : ℤ) ^ 2 := by
            rw [hxdZ]; ring
          linarith only [hbrah, hdp2]
        have hzero : (x : ℤ) * (x₀ : ℤ) - (d : ℤ) * (y : ℤ) * (y₀ : ℤ) = 0 :=
          sq_eq_zero_iff.mp hsq0
        have heqZ : (x : ℤ) * (x₀ : ℤ) = (d : ℤ) * (y : ℤ) * (y₀ : ℤ) := sub_eq_zero.mp hzero
        exact_mod_cast heqZ
      have hy_eq : y = x₀ := by
        have hmul : y * p = x₀ * p := by
          calc
            y * p = y * (x₀ ^ 2 + d * y₀ ^ 2) := by rw [hxy₀]
            _ = (d * y * y₀) * y₀ + y * x₀ * x₀ := by ring
            _ = (x * x₀) * y₀ + y * x₀ * x₀ := by rw [← hxx0]
            _ = x₀ * (x * y₀ + y * x₀) := by ring
            _ = x₀ * p := by rw [hsum_eq]
        exact Nat.mul_right_cancel (by omega) hmul
      have hx_eq : x = d * y₀ := by
        rw [hy_eq] at hxx0
        have : x * x₀ = (d * y₀) * x₀ := by linarith
        exact Nat.mul_right_cancel (by omega) this
      have hrk_gt : x₀ < rk :=
        (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
          (lt_of_lt_of_le hx₀_sq hrk2)
      have hsub_eq : (rk - x₀) * x₀ + d * y₀ * tk = d * y₀ * y₀ := by
        have hlin' : rk * x₀ + d * y₀ * tk = x₀ ^ 2 + d * y₀ ^ 2 := by
          rw [hxy₀, ← hlin, hy_eq, hx_eq]
        have hrk_le : x₀ ≤ rk := le_of_lt hrk_gt
        zify [hrk_le]
        have hlinZ : (rk : ℤ) * (x₀ : ℤ) + (d : ℤ) * (y₀ : ℤ) * (tk : ℤ) =
            (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 := by exact_mod_cast hlin'
        linarith only [hlinZ]
      have hdy_pos : 0 < d * y₀ := Nat.mul_pos (by omega) hy₀1
      have htk_le : tk ≤ y₀ := by
        have h1 : d * y₀ * tk ≤ d * y₀ * y₀ := by omega
        exact Nat.le_of_mul_le_mul_left h1 hdy_pos
      have hfac : (rk - x₀) * x₀ = (d * y₀) * (y₀ - tk) := by
        zify [le_of_lt hrk_gt, htk_le]
        have hsubZ : ((rk : ℤ) - (x₀ : ℤ)) * (x₀ : ℤ) + (d : ℤ) * (y₀ : ℤ) * (tk : ℤ) =
            (d : ℤ) * (y₀ : ℤ) * (y₀ : ℤ) := by
          zify [le_of_lt hrk_gt] at hsub_eq
          exact hsub_eq
        linarith only [hsubZ]
      have hdy_dvd : d * y₀ ∣ rk - x₀ := hcop_xdy.symm.dvd_of_dvd_mul_right ⟨y₀ - tk, hfac⟩
      have hdy_le : d * y₀ ≤ rk - x₀ := Nat.le_of_dvd (by omega) hdy_dvd
      have hx0_le : x₀ ≤ y₀ := by
        have h1 : d * y₀ * x₀ ≤ d * y₀ * y₀ := by
          calc
            d * y₀ * x₀ ≤ (rk - x₀) * x₀ := Nat.mul_le_mul_right _ hdy_le
            _ ≤ d * y₀ * y₀ := by omega
        exact Nat.le_of_mul_le_mul_left h1 hdy_pos
      have hcontra : d * (d - 1) * y₀ ^ 2 < x₀ ^ 2 := by
        have h1 : (d * y₀) ^ 2 < x₀ ^ 2 + d * y₀ ^ 2 := by
          rw [← hx_eq, hxy₀]
          exact hx2
        zify [show 1 ≤ d by omega]
        have h1Z : ((d : ℤ) * (y₀ : ℤ)) ^ 2 < (x₀ : ℤ) ^ 2 + (d : ℤ) * (y₀ : ℤ) ^ 2 := by
          exact_mod_cast h1
        have hring : (d : ℤ) * ((d : ℤ) - 1) * (y₀ : ℤ) ^ 2 =
            ((d : ℤ) * (y₀ : ℤ)) ^ 2 - (d : ℤ) * (y₀ : ℤ) ^ 2 := by ring
        linarith only [h1Z, hring]
      have h2y : 2 * y₀ ^ 2 ≤ d * (d - 1) * y₀ ^ 2 := by
        have h2d : 2 ≤ d * (d - 1) := by
          have hsub1 : 1 ≤ d - 1 := by omega
          exact le_trans hd2 (Nat.le_mul_of_pos_right d hsub1)
        exact Nat.mul_le_mul_right _ h2d
      have hx2y : x₀ ^ 2 ≤ y₀ ^ 2 := Nat.pow_le_pow_left hx0_le 2
      have hy0sq : 1 ≤ y₀ ^ 2 := Nat.one_le_pow 2 y₀ hy₀1
      omega

/-- **Cornacchia's (1908) Complete `iff` Theorem:** for every prime `p` and `1 ≤ d < p`,
`x² + d y² = p` is solvable in `ℕ` iff some root `1 ≤ r < p` of `r² + d ≡ 0 (mod p)` causes
`cornacchia p d r` to output a verified solution. -/
theorem cornacchia_iff {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p) :
    (∃ x y : ℕ, x ^ 2 + d * y ^ 2 = p) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ p ∣ r ^ 2 + d ∧ (cornacchia p d r).isSome = true := by
  constructor
  · intro hsol
    rcases hsol with ⟨x₀, y₀, hxy₀⟩
    obtain ⟨hx₀1, hy₀1⟩ := prime_sol_pos hp hd1 hdp hxy₀
    have hx₀_lt : x₀ < p := by nlinarith
    have hy₀_lt : y₀ < p := by nlinarith
    have : Fact p.Prime := ⟨hp⟩
    have hx₀_ne : (x₀ : ZMod p) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff x₀ p).mp h0
      exact Nat.not_dvd_of_pos_of_lt hx₀1 hx₀_lt this
    have hy₀_ne : (y₀ : ZMod p) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff y₀ p).mp h0
      exact Nat.not_dvd_of_pos_of_lt hy₀1 hy₀_lt this
    set rZ : ZMod p := (x₀ : ZMod p) * (y₀ : ZMod p)⁻¹
    set r : ℕ := rZ.val
    have hr_lt : r < p := ZMod.val_lt rZ
    have hrZ_ne : rZ ≠ 0 := mul_ne_zero hx₀_ne (inv_ne_zero hy₀_ne)
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      apply hrZ_ne
      rw [← ZMod.natCast_zmod_val rZ, show rZ.val = 0 from hr0, Nat.cast_zero]
    have hdvd : p ∣ r ^ 2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [show (r : ZMod p) = rZ from ZMod.natCast_zmod_val rZ]
      have hxyZ : (x₀ : ZMod p) ^ 2 + (d : ZMod p) * (y₀ : ZMod p) ^ 2 = 0 := by
        have hcast : ((x₀ ^ 2 + d * y₀ ^ 2 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hxy₀]
        push_cast at hcast
        rw [ZMod.natCast_self] at hcast
        exact hcast
      have hmul : (rZ ^ 2 + (d : ZMod p)) * (y₀ : ZMod p) ^ 2 = 0 := by
        dsimp only [rZ]
        calc
          (((x₀ : ZMod p) * (y₀ : ZMod p)⁻¹) ^ 2 + (d : ZMod p)) * (y₀ : ZMod p) ^ 2
            = (x₀ : ZMod p) ^ 2 * ((y₀ : ZMod p)⁻¹ * (y₀ : ZMod p)) ^ 2 +
              (d : ZMod p) * (y₀ : ZMod p) ^ 2 := by ring
          _ = (x₀ : ZMod p) ^ 2 + (d : ZMod p) * (y₀ : ZMod p) ^ 2 := by
              rw [inv_mul_cancel₀ hy₀_ne, one_pow, mul_one]
          _ = 0 := hxyZ
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hy₀_ne)
    have hstep := cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr_lt hdvd ⟨x₀, y₀, hxy₀⟩
    refine ⟨r, hr1, hr_lt, hdvd, ?_⟩
    unfold cornacchia
    dsimp only
    rw [ite_eq_left hstep]
    rfl
  · rintro ⟨r, _, _, _, hsome⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨⟨x, y⟩, hxy⟩
    exact ⟨x, y, cornacchia_sound hxy⟩

/-- For `d ∈ {1, 2, 3}` and `d < p`, `cornacchiaStep p r` unconditionally solves `x² + d y² = p`
for every root `r < p` of `p ∣ r² + d`. -/
theorem cornacchiaStep_spec_of_le_three {p d r : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hdp : d < p) (hr : r < p) (hdvd : p ∣ r ^ 2 + d) :
    (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 = p := by
  obtain ⟨_, _, _, _, hx2, _, hx1, hy1, hy2, _, _, hdvd_sol⟩ :=
    cornacchiaStep_invariants hp hd1 hdp hr hdvd
  rcases hdvd_sol with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 := by nlinarith
    nlinarith
  have hm_le : m ≤ d := by nlinarith
  interval_cases d
  · have hm1 : m = 1 := by omega
    rw [hm, hm1, mul_one]
  · interval_cases m
    · rw [hm, mul_one]
    · have hx_even : 2 ∣ (cornacchiaStep p r).fst := by
        have h2 : 2 ∣ (cornacchiaStep p r).fst ^ 2 :=
          ⟨p - (cornacchiaStep p r).snd ^ 2, by omega⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2
      rcases hx_even with ⟨x', hx'⟩
      have hsol : (cornacchiaStep p r).snd ^ 2 + 2 * x' ^ 2 = p := by nlinarith
      exact cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr hdvd ⟨(cornacchiaStep p r).snd, x', hsol⟩
  · interval_cases m
    · rw [hm, mul_one]
    · exfalso
      set x := (cornacchiaStep p r).fst
      set y := (cornacchiaStep p r).snd
      have hx2p : x ^ 2 + 3 * y ^ 2 = 2 * p := by linarith
      have hx2m := sq_mod_four x
      have hy2m := sq_mod_four y
      have h4 : 4 ∣ 2 * p := by
        rw [← hx2p]
        have hpar : (x ^ 2 + 3 * y ^ 2) % 2 = 0 := by omega
        omega
      have h2p : 2 ∣ p := by omega
      rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
      · omega
      · omega
    · have hx3 : 3 ∣ (cornacchiaStep p r).fst := by
        have h3 : 3 ∣ (cornacchiaStep p r).fst ^ 2 :=
          ⟨p - (cornacchiaStep p r).snd ^ 2, by omega⟩
        exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
      rcases hx3 with ⟨x', hx'⟩
      have hsol : (cornacchiaStep p r).snd ^ 2 + 3 * x' ^ 2 = p := by nlinarith
      exact cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr hdvd ⟨(cornacchiaStep p r).snd, x', hsol⟩

/-- Class-number-`2` obstruction at `(p, d) = (7, 5)`: `7 ∣ 3² + 5` yet `x² + 5 y² = 7` has no
solution and `cornacchia 7 5 3 = none`. -/
theorem cornacchia_seven_five_counterexample :
    7 ∣ 3 ^ 2 + 5 ∧ cornacchia 7 5 3 = none ∧ ¬ ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = 7 := by
  have hstep : cornacchiaStep 7 3 = (1, 2) := by
    unfold cornacchiaStep
    rw [cornacchiaLoop, dite_eq_left (by decide)]
    rw [cornacchiaLoop, dite_eq_right (by decide)]
  have hnone : cornacchia 7 5 3 = none := by
    unfold cornacchia
    rw [hstep]
    exact ite_eq_right (by decide)
  refine ⟨by decide, hnone, ?_⟩
  rintro ⟨x, y, hxy⟩
  have hy : y ≤ 1 := by nlinarith
  have hx : x ≤ 2 := by nlinarith
  interval_cases y <;> interval_cases x <;> omega

private theorem zmod_isSquare_iff_pow_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ ((p - 1) / 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hhalf : 2 * ((p - 1) / 2) = p - 1 := by omega
  set u : (ZMod p)ˣ := Units.mk0 a ha
  have hu_mem : u ∈ Subgroup.zpowers g := hg u
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
  have hpos_ord : 0 < orderOf g := by rw [hord]; have := hp.two_le; omega
  have hexk : ∃ m : ℕ, g ^ m = u := by
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    have hrem : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by exact_mod_cast hpos_ord.ne')
    rw [← zpow_natCast, Int.toNat_of_nonneg hrem, zpow_mod_orderOf, hk]
  obtain ⟨m, hm⟩ := hexk
  have ha_eq : a = ((g : ZMod p) ^ m) := by
    have : (u : ZMod p) = ((g ^ m : (ZMod p)ˣ) : ZMod p) := by rw [hm]
    simpa only [u, Units.val_mk0, Units.val_pow_eq_pow_val] using this
  constructor
  · rintro ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact ha hr
    have hu_sq : a ^ ((p - 1) / 2) = r ^ (p - 1) := by
      rw [hr, ← sq, ← pow_mul, hhalf]
    rw [hu_sq]
    exact ZMod.pow_card_sub_one_eq_one hr_ne
  · intro hpow
    have hgp : g ^ (m * ((p - 1) / 2)) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, ← ha_eq]
      exact hpow
    have hdvd : p - 1 ∣ m * ((p - 1) / 2) := by
      have hdvd' : orderOf g ∣ m * ((p - 1) / 2) := orderOf_dvd_of_pow_eq_one hgp
      rwa [hord] at hdvd'
    have hm_even : 2 ∣ m := by
      rcases hdvd with ⟨q, hq⟩
      have hhalf_pos : 0 < (p - 1) / 2 := by have := hp.two_le; omega
      have hmul : (p - 1) / 2 * m = (p - 1) / 2 * (2 * q) := by
        nlinarith only [hq, hhalf]
      exact ⟨q, Nat.mul_left_cancel hhalf_pos hmul⟩
    rcases hm_even with ⟨t, ht⟩
    refine ⟨(g : ZMod p) ^ t, ?_⟩
    rw [ha_eq, ht, two_mul, pow_add]

private theorem zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
  have := Nat.le_of_dvd (by decide) h2dvd
  have := hp.two_le
  omega

private theorem zmod_neg_one_ne_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  intro h
  exact zmod_two_ne_zero hp hp2 (by linear_combination -h)

private theorem zmod_exists_sq_eq_neg_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ r : ZMod p, r ^ 2 = -1) ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hm1_ne : (-1 : ZMod p) ≠ 0 := fun h0 => one_ne_zero (neg_eq_zero.mp h0)
  have hsq_iff : (∃ r : ZMod p, r ^ 2 = -1) ↔ IsSquare (-1 : ZMod p) :=
    (exists_congr fun r => @eq_comm (ZMod p) (r ^ 2) (-1)).trans
      (isSquare_iff_exists_sq (-1 : ZMod p)).symm
  rw [hsq_iff, zmod_isSquare_iff_pow_eq_one hp hp2 hm1_ne]
  constructor
  · intro hpow
    by_contra hne
    have hodd_half : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
    rw [hodd_half.neg_one_pow] at hpow
    exact zmod_neg_one_ne_one hp hp2 hpow
  · intro h4
    exact (Nat.even_iff.mpr (by omega) : Even ((p - 1) / 2)).neg_one_pow

private theorem zmod_two_pow_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 2 - (p - 1) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  set m : ℕ := (p - 1) / 2
  set H : Finset ℕ := Finset.Icc 1 m
  set f : ℕ → ℕ := fun k => if 2 * k ≤ m then 2 * k else p - 2 * k
  set ε : ℕ → ZMod p := fun k => if 2 * k ≤ m then 1 else -1
  have hf_mem : ∀ k ∈ H, f k ∈ H := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    dsimp only [f]
    split_ifs with hle <;> omega
  have hf_inj : Set.InjOn f H := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only [f] at heq
    split_ifs at heq with h1 h2 <;> omega
  have hH_card : H.card = m := by
    rw [Nat.card_Icc]
    omega
  have himg_eq : H.image f = H := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact hf_mem k hk
    · rw [Finset.card_image_of_injOn hf_inj]
  have hprod_f : ∏ k ∈ H, (f k : ZMod p) = ∏ k ∈ H, (k : ZMod p) := by
    conv_rhs => rw [← himg_eq]
    rw [Finset.prod_image hf_inj]
  have hstep : ∀ k ∈ H, (2 : ZMod p) * (k : ZMod p) = ε k * (f k : ZMod p) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    dsimp only [f, ε]
    split_ifs with hle
    · rw [one_mul, Nat.cast_mul, Nat.cast_ofNat]
    · have hle_p : 2 * k ≤ p := by omega
      rw [Nat.cast_sub hle_p, ZMod.natCast_self, zero_sub, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hprod_eq : (2 : ZMod p) ^ m * ∏ k ∈ H, (k : ZMod p) =
      (∏ k ∈ H, ε k) * ∏ k ∈ H, (k : ZMod p) := by
    calc
      (2 : ZMod p) ^ m * ∏ k ∈ H, (k : ZMod p)
        = (∏ _k ∈ H, (2 : ZMod p)) * ∏ k ∈ H, (k : ZMod p) := by
            rw [Finset.prod_const, hH_card]
      _ = ∏ k ∈ H, ((2 : ZMod p) * (k : ZMod p)) := (Finset.prod_mul_distrib).symm
      _ = ∏ k ∈ H, (ε k * (f k : ZMod p)) := Finset.prod_congr rfl hstep
      _ = (∏ k ∈ H, ε k) * ∏ k ∈ H, (f k : ZMod p) := Finset.prod_mul_distrib
      _ = (∏ k ∈ H, ε k) * ∏ k ∈ H, (k : ZMod p) := by rw [hprod_f]
  have hprod_ne : (∏ k ∈ H, (k : ZMod p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_Icc] at hk
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hk.left (by omega) hdvd
  have h2pow : (2 : ZMod p) ^ m = ∏ k ∈ H, ε k := mul_right_cancel₀ hprod_ne hprod_eq
  have hprod_eps : ∏ k ∈ H, ε k = (-1 : ZMod p) ^ (m - (p - 1) / 4) := by
    have hsplit : H.filter (fun k => ¬ 2 * k ≤ m) = Finset.Icc ((p - 1) / 4 + 1) m := by
      ext k
      simp only [H, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hprod_ite : ∏ k ∈ H, ε k =
        ∏ k ∈ H.filter (fun k => ¬ 2 * k ≤ m), (-1 : ZMod p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not H (fun k => 2 * k ≤ m) ε]
      have h1 : ∏ k ∈ H.filter (fun k => 2 * k ≤ m), ε k = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        rw [Finset.mem_filter] at hk
        dsimp only [ε]
        rw [ite_eq_left hk.right]
      have h2 : ∏ k ∈ H.filter (fun k => ¬ 2 * k ≤ m), ε k =
          ∏ k ∈ H.filter (fun k => ¬ 2 * k ≤ m), (-1 : ZMod p) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [Finset.mem_filter] at hk
        dsimp only [ε]
        rw [ite_eq_right hk.right]
      rw [h1, one_mul, h2]
    rw [hprod_ite, hsplit, Finset.prod_const, Nat.card_Icc]
    have hsub : m + 1 - ((p - 1) / 4 + 1) = m - (p - 1) / 4 := by omega
    rw [hsub]
  rw [h2pow, hprod_eps]

private theorem zmod_exists_sq_eq_neg_two_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ r : ZMod p, r ^ 2 = -2) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hm2_ne : (-2 : ZMod p) ≠ 0 := fun h0 => zmod_two_ne_zero hp hp2 (neg_eq_zero.mp h0)
  have hsq_iff : (∃ r : ZMod p, r ^ 2 = -2) ↔ IsSquare (-2 : ZMod p) :=
    (exists_congr fun r => @eq_comm (ZMod p) (r ^ 2) (-2)).trans
      (isSquare_iff_exists_sq (-2 : ZMod p)).symm
  rw [hsq_iff, zmod_isSquare_iff_pow_eq_one hp hp2 hm2_ne]
  have hpow_eq : (-2 : ZMod p) ^ ((p - 1) / 2) =
      (-1 : ZMod p) ^ ((p - 1) / 2 + ((p - 1) / 2 - (p - 1) / 4)) := by
    rw [show (-2 : ZMod p) = (-1) * 2 by ring, mul_pow, zmod_two_pow_half hp hp2, ← pow_add]
  rw [hpow_eq]
  have hp1 : 1 ≤ p := by have := hp.two_le; omega
  have hmod2 : ((p - 1) / 2 + ((p - 1) / 2 - (p - 1) / 4)) % 2 = ((p - 1) / 4) % 2 := by
    have hle : (p - 1) / 4 ≤ (p - 1) / 2 := by omega
    omega
  constructor
  · intro h1
    by_contra hne
    have hodd_exp : Odd ((p - 1) / 2 + ((p - 1) / 2 - (p - 1) / 4)) := by
      rw [Nat.odd_iff, hmod2]; omega
    rw [hodd_exp.neg_one_pow] at h1
    exact zmod_neg_one_ne_one hp hp2 h1
  · intro h8
    exact (Nat.even_iff.mpr (by rw [hmod2]; omega) :
      Even ((p - 1) / 2 + ((p - 1) / 2 - (p - 1) / 4))).neg_one_pow

private theorem zmod_exists_sq_eq_neg_three_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (∃ r : ZMod p, r ^ 2 = -3) ↔ p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp hp2
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3dvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by decide) h3dvd
    omega
  constructor
  · rintro ⟨r, hr⟩
    set ζ : ZMod p := (r - 1) * (2 : ZMod p)⁻¹
    have hquad : ζ ^ 2 + ζ + 1 = 0 := by
      have hmul : (ζ ^ 2 + ζ + 1) * 4 = 0 := by
        dsimp only [ζ]
        have h2inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2_ne
        have h2inv2 : ((2 : ZMod p)⁻¹) ^ 2 * 4 = 1 := by
          calc
            ((2 : ZMod p)⁻¹) ^ 2 * 4 = ((2 : ZMod p)⁻¹ * 2) ^ 2 := by ring
            _ = 1 := by rw [h2inv, one_pow]
        linear_combination (r - 1) ^ 2 * h2inv2 + 2 * (r - 1) * h2inv + hr
      have h4_ne : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by ring]
        exact mul_ne_zero h2_ne h2_ne
      exact (mul_eq_zero.mp hmul).resolve_right h4_ne
    have hcube : ζ ^ 3 = 1 := by
      have : ζ ^ 3 - 1 = (ζ - 1) * (ζ ^ 2 + ζ + 1) := by ring
      rw [hquad, mul_zero] at this
      exact sub_eq_zero.mp this
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [h1] at hquad
      apply h3_ne
      linear_combination hquad
    have hζ_ne0 : ζ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hcube
      exact zero_ne_one hcube
    set u : (ZMod p)ˣ := Units.mk0 ζ hζ_ne0
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] using hcube
    have hu_ne1 : u ≠ 1 := fun h => hζ_ne1 (by
      have := congrArg Units.val h
      simpa only [u, Units.val_mk0, Units.val_one] using this)
    have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hord_ne1 : orderOf u ≠ 1 := fun h => hu_ne1 (orderOf_eq_one_iff.mp h)
    have hord3 : orderOf u = 3 := ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _
      hord_dvd3).resolve_left hord_ne1
    have h3dvd : 3 ∣ p - 1 := by
      rw [← ZMod.card_units p, ← hord3]
      exact orderOf_dvd_card
    omega
  · intro hmod
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    set u : (ZMod p)ˣ := g ^ ((p - 1) / 3)
    have h3mul : (p - 1) / 3 * 3 = p - 1 := by omega
    have hu3 : u ^ 3 = 1 := by
      dsimp only [u]
      rw [← pow_mul, h3mul, ← hord, pow_orderOf_eq_one]
    have hu_ne1 : u ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    set ζ : ZMod p := (u : ZMod p)
    have hζ3 : ζ ^ 3 = 1 := by
      have := congrArg Units.val hu3
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this
    have hζ_ne1 : ζ ≠ 1 := fun h => hu_ne1 (Units.ext (by simpa only [Units.val_one] using h))
    have hquad : ζ ^ 2 + ζ + 1 = 0 := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne1)
    refine ⟨2 * ζ + 1, ?_⟩
    linear_combination 4 * hquad

private theorem prime_sq_add_mul_sq_unique {p d x₁ y₁ x₂ y₂ : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (hdp : d < p) (h1 : x₁ ^ 2 + d * y₁ ^ 2 = p) (h2 : x₂ ^ 2 + d * y₂ ^ 2 = p) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (d = 1 ∧ x₁ = y₂ ∧ y₁ = x₂) := by
  obtain ⟨hx₁1, hy₁1⟩ := prime_sol_pos hp hd1 hdp h1
  obtain ⟨hx₂1, hy₂1⟩ := prime_sol_pos hp hd1 hdp h2
  have hx₁_sq : x₁ ^ 2 < p := by nlinarith
  have hy₁_sq : y₁ ^ 2 < p := by nlinarith
  have hx₂_sq : x₂ ^ 2 < p := by nlinarith
  have hy₂_sq : y₂ ^ 2 < p := by nlinarith
  have hlt1 : x₁ * y₂ < p := nat_mul_lt_of_sq_lt hx₁_sq hy₂_sq
  have hlt2 : x₂ * y₁ < p := nat_mul_lt_of_sq_lt hx₂_sq hy₁_sq
  have hdvd : (p : ℤ) ∣ ((x₁ : ℤ) * (y₂ : ℤ) - (x₂ : ℤ) * (y₁ : ℤ)) *
      ((x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ)) := by
    have h1Z : (x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
    have h2Z : (x₂ : ℤ) ^ 2 + (d : ℤ) * (y₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
    refine ⟨(y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2, ?_⟩
    linear_combination (y₂ : ℤ) ^ 2 * h1Z - (y₁ : ℤ) ^ 2 * h2Z
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hdvd with hsub | hadd
  · left
    rcases hsub with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    have heq : x₁ * y₂ = x₂ * y₁ := by
      have : (x₁ : ℤ) * (y₂ : ℤ) = (x₂ : ℤ) * (y₁ : ℤ) := by nlinarith
      exact_mod_cast this
    have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by
      have hmul : p * y₂ ^ 2 = p * y₁ ^ 2 := by
        calc
          p * y₂ ^ 2 = (x₁ ^ 2 + d * y₁ ^ 2) * y₂ ^ 2 := by rw [h1]
          _ = (x₁ * y₂) ^ 2 + d * y₁ ^ 2 * y₂ ^ 2 := by ring
          _ = (x₂ * y₁) ^ 2 + d * y₁ ^ 2 * y₂ ^ 2 := by rw [heq]
          _ = (x₂ ^ 2 + d * y₂ ^ 2) * y₁ ^ 2 := by ring
          _ = p * y₁ ^ 2 := by rw [h2]
      exact (Nat.mul_left_cancel (by omega) hmul).symm
    have hy_eq : y₁ = y₂ := Nat.pow_left_injective (by decide : 2 ≠ 0) hy_sq
    have hx_sq : x₁ ^ 2 = x₂ ^ 2 := by rw [hy_eq] at h1; omega
    have hx_eq : x₁ = x₂ := Nat.pow_left_injective (by decide : 2 ≠ 0) hx_sq
    exact ⟨hx_eq, hy_eq⟩
  · right
    rcases hadd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    have hsum : x₁ * y₂ + x₂ * y₁ = p := by
      have : (x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ) = (p : ℤ) := by nlinarith
      exact_mod_cast this
    have hbrah : (p : ℤ) ^ 2 = ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ)) ^ 2 +
        (d : ℤ) * (p : ℤ) ^ 2 := by
      have h1Z : (x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have h2Z : (x₂ : ℤ) ^ 2 + (d : ℤ) * (y₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
      have hsZ : (x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ) = (p : ℤ) := by exact_mod_cast hsum
      calc
        (p : ℤ) ^ 2 = ((x₁ : ℤ) ^ 2 + (d : ℤ) * (y₁ : ℤ) ^ 2) *
            ((x₂ : ℤ) ^ 2 + (d : ℤ) * (y₂ : ℤ) ^ 2) := by rw [h1Z, h2Z, sq]
        _ = ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ)) ^ 2 +
            (d : ℤ) * ((x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ)) ^ 2 :=
            brahmagupta_add_int _ _ _ _ _
        _ = ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ)) ^ 2 +
            (d : ℤ) * (p : ℤ) ^ 2 := by rw [hsZ]
    have hd_eq : d = 1 := by
      have hge : (d : ℤ) * (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((x₁ : ℤ) * (x₂ : ℤ) - (d : ℤ) * (y₁ : ℤ) * (y₂ : ℤ))]
      have hp_pos : (0 : ℤ) < (p : ℤ) := by have := hp.two_le; omega
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have hd_le : (d : ℤ) ≤ 1 := by nlinarith
      omega
    rw [hd_eq, one_mul] at h1 h2
    have hsq0 : ((x₁ : ℤ) - (y₂ : ℤ)) ^ 2 + ((y₁ : ℤ) - (x₂ : ℤ)) ^ 2 = 0 := by
      have h1Z : (x₁ : ℤ) ^ 2 + (y₁ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h1
      have h2Z : (x₂ : ℤ) ^ 2 + (y₂ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h2
      have hsZ : (x₁ : ℤ) * (y₂ : ℤ) + (x₂ : ℤ) * (y₁ : ℤ) = (p : ℤ) := by exact_mod_cast hsum
      linear_combination h1Z + h2Z - 2 * hsZ
    have hsq1 : ((x₁ : ℤ) - (y₂ : ℤ)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((x₁ : ℤ) - (y₂ : ℤ)), sq_nonneg ((y₁ : ℤ) - (x₂ : ℤ))]
    have hsq2 : ((y₁ : ℤ) - (x₂ : ℤ)) ^ 2 = 0 := by linarith
    have hx1y2 : x₁ = y₂ := by
      have : (x₁ : ℤ) - (y₂ : ℤ) = 0 := sq_eq_zero_iff.mp hsq1
      omega
    have hy1x2 : y₁ = x₂ := by
      have : (y₁ : ℤ) - (x₂ : ℤ) = 0 := sq_eq_zero_iff.mp hsq2
      omega
    exact ⟨hd_eq, hx1y2, hy1x2⟩

private theorem exists_prime_rep_of_zmod_root {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hd3 : d ≤ 3) (hdp : d < p) (hroot : ∃ r : ZMod p, r ^ 2 = -(d : ZMod p)) :
    ∃ x y : ℕ, x ^ 2 + d * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨rZ, hrZ⟩ := hroot
  set r : ℕ := rZ.val
  have hdvd : p ∣ r ^ 2 + d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [show (r : ZMod p) = rZ from ZMod.natCast_zmod_val rZ, hrZ]
    ring
  exact ⟨(cornacchiaStep p r).fst, (cornacchiaStep p r).snd,
    cornacchiaStep_spec_of_le_three hp hd1 hd3 hdp (ZMod.val_lt rZ) hdvd⟩

/-- Fermat's two-square `iff` with swap uniqueness: `p = x² + y² ↔ p = 2 ∨ p % 4 = 1`. -/
theorem prime_eq_sq_add_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + y ^ 2 = p) ↔ p = 2 ∨ p % 4 = 1) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + y₁ ^ 2 = p → x₂ ^ 2 + y₂ ^ 2 = p →
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  constructor
  · constructor
    · rintro ⟨x, y, hxy⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
        have hx2m := sq_mod_four x
        have hy2m := sq_mod_four y
        omega
    · rintro (rfl | hp4)
      · exact ⟨1, 1, by norm_num⟩
      · have hroot := (zmod_exists_sq_eq_neg_one_iff hp (by omega)).mpr hp4
        obtain ⟨x, y, hxy⟩ := exists_prime_rep_of_zmod_root hp le_rfl (by decide) hp.one_lt
          (by simpa only [Nat.cast_one] using hroot)
        exact ⟨x, y, by simpa only [one_mul] using hxy⟩
  · intro x₁ y₁ x₂ y₂ h1 h2
    have h1' : x₁ ^ 2 + 1 * y₁ ^ 2 = p := by simpa only [one_mul] using h1
    have h2' : x₂ ^ 2 + 1 * y₂ ^ 2 = p := by simpa only [one_mul] using h2
    rcases prime_sq_add_mul_sq_unique hp le_rfl hp.one_lt h1' h2' with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- `p = x² + 2 y² ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3`, with strict uniqueness in `ℕ × ℕ`. -/
theorem prime_eq_sq_add_two_mul_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = p) ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + 2 * y₁ ^ 2 = p → x₂ ^ 2 + 2 * y₂ ^ 2 = p →
      x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · constructor
    · rintro ⟨x, y, hxy⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
        have hy2m := sq_mod_four y
        have hx2mod := sq_mod_eight x
        have hy2mod : (2 * y ^ 2) % 8 = 0 ∨ (2 * y ^ 2) % 8 = 2 := by omega
        omega
    · rintro (rfl | hp8)
      · exact ⟨0, 1, by norm_num⟩
      · have h2p : 2 < p := by have := hp.two_le; omega
        have hroot := (zmod_exists_sq_eq_neg_two_iff hp (by omega)).mpr hp8
        exact exists_prime_rep_of_zmod_root hp (by decide) (by decide) h2p
          (by simpa only [Nat.cast_ofNat] using hroot)
  · intro x₁ y₁ x₂ y₂ h1 h2
    by_cases hp2 : p = 2
    · rw [hp2] at h1 h2
      have : y₁ ≤ 1 := by nlinarith
      have : y₂ ≤ 1 := by nlinarith
      have : x₁ ≤ 1 := by nlinarith
      have : x₂ ≤ 1 := by nlinarith
      interval_cases y₁ <;> interval_cases y₂ <;> interval_cases x₁ <;> interval_cases x₂ <;> omega
    · have h2p : 2 < p := by have := hp.two_le; omega
      rcases prime_sq_add_mul_sq_unique hp (by decide) h2p h1 h2 with h | ⟨hd1, _⟩
      · exact h
      · omega

/-- `p = x² + 3 y² ↔ p = 3 ∨ p % 3 = 1`, with strict uniqueness in `ℕ × ℕ`. -/
theorem prime_eq_sq_add_three_mul_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = p) ↔ p = 3 ∨ p % 3 = 1) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + 3 * y₁ ^ 2 = p → x₂ ^ 2 + 3 * y₂ ^ 2 = p →
      x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · constructor
    · rintro ⟨x, y, hxy⟩
      by_cases hp3 : p = 3
      · exact Or.inl hp3
      · right
        have hndvd : p % 3 ≠ 0 := by
          intro h0
          have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3
          · omega
          · exact hp3 h3.symm
        have hx2m := sq_mod_three x
        omega
    · rintro (rfl | hp3mod)
      · exact ⟨0, 1, by norm_num⟩
      · have h3p : 3 < p := by have := hp.two_le; omega
        have hroot := (zmod_exists_sq_eq_neg_three_iff hp (by omega) (by omega)).mpr hp3mod
        exact exists_prime_rep_of_zmod_root hp (by decide) le_rfl h3p
          (by simpa only [Nat.cast_ofNat] using hroot)
  · intro x₁ y₁ x₂ y₂ h1 h2
    by_cases h3p : 3 < p
    · rcases prime_sq_add_mul_sq_unique hp (by decide) h3p h1 h2 with h | ⟨hd1, _⟩
      · exact h
      · omega
    · have hp_cases : p = 2 ∨ p = 3 := by have := hp.two_le; omega
      rcases hp_cases with rfl | rfl <;>
        · have : y₁ ≤ 1 := by nlinarith
          have : y₂ ≤ 1 := by nlinarith
          have : x₁ ≤ 1 := by nlinarith
          have : x₂ ≤ 1 := by nlinarith
          interval_cases y₁ <;> interval_cases y₂ <;> interval_cases x₁ <;>
            interval_cases x₂ <;> omega

/-- Formal power `(x₁ + y₁ √D)^k = (x_k, y_k)` in `ℤ[√D]`. -/
@[expose] def pellPow (D x₁ y₁ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let prev := pellPow D x₁ y₁ k
    (x₁ * prev.fst + D * y₁ * prev.snd, x₁ * prev.snd + y₁ * prev.fst)

private theorem pellPow_spec {D x₁ y₁ : ℕ} (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (heq : (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1) (k : ℕ) :
    ((pellPow D x₁ y₁ k).fst : ℤ) ^ 2 - (D : ℤ) * ((pellPow D x₁ y₁ k).snd : ℤ) ^ 2 = 1 ∧
    1 ≤ (pellPow D x₁ y₁ k).fst ∧
    (1 ≤ k → 1 ≤ (pellPow D x₁ y₁ k).snd) := by
  induction k with
  | zero =>
    refine ⟨by norm_num [pellPow], by norm_num [pellPow], fun h => by omega⟩
  | succ k ih =>
    obtain ⟨ih_eq, ih_x, _⟩ := ih
    dsimp only [pellPow]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · push_cast
      linear_combination
        (((pellPow D x₁ y₁ k).fst : ℤ) ^ 2 - (D : ℤ) * ((pellPow D x₁ y₁ k).snd : ℤ) ^ 2) * heq +
        ih_eq
    · have : 1 ≤ x₁ * (pellPow D x₁ y₁ k).fst := Nat.mul_pos hx₁ ih_x
      omega
    · have : 1 ≤ y₁ * (pellPow D x₁ y₁ k).fst := Nat.mul_pos hy₁ ih_x
      omega

private theorem pellPow_snd_strictMono {D x₁ y₁ : ℕ} (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (heq : (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1) :
    StrictMono (fun k => (pellPow D x₁ y₁ k).snd) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hfst := (pellPow_spec hx₁ hy₁ heq k).right.left
  dsimp only [pellPow]
  have h1 : (pellPow D x₁ y₁ k).snd ≤ x₁ * (pellPow D x₁ y₁ k).snd :=
    Nat.le_mul_of_pos_left _ hx₁
  have h2 : 1 ≤ y₁ * (pellPow D x₁ y₁ k).fst := Nat.mul_pos hy₁ hfst
  omega

/-- **Zero-`Real` Pell Equation (Existence & Uniqueness of Fundamental Solution + Cyclic Group):**
for every non-square `D : ℕ`, there exists a unique minimal positive solution `(x₁, y₁)` of
`x² - D y² = 1`, and positive solutions correspond bijectively to `(x₁ + y₁ √D)^k` (`k ≥ 1`). -/
theorem existsUnique_pell_fundamental_and_powers {D : ℕ} (hD : ¬ IsSquare D) :
    ∃ x₁ y₁ : ℕ,
      1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1 ∧
      (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 →
        x₁ ≤ x ∧ y₁ ≤ y) ∧
      ∀ x y : ℕ,
        (1 ≤ x ∧ 1 ≤ y ∧ (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1) ↔
          ∃! k : ℕ, 1 ≤ k ∧ pellPow D x₁ y₁ k = (x, y) := by
  have hD2 : 2 ≤ D := by
    by_contra hlt
    have hcases : D = 0 ∨ D = 1 := by omega
    rcases hcases with rfl | rfl
    · exact hD ⟨0, rfl⟩
    · exact hD ⟨1, rfl⟩
  have hfund := Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_fundamental_pell hD
  dsimp only at hfund
  set ℓ := Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFPeriod D
  set k₀ := if Even ℓ then ℓ - 1 else 2 * ℓ - 1
  set x₁ := (Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFConvNum D k₀).natAbs
  set y₁ := Cslib.NumberTheory.ContinuedFractionsAndNegPell.sqrtCFConvDen D k₀
  obtain ⟨hx₁1, hy₁1, heq₁, hmin_raw⟩ := hfund
  have hx₁2 : 2 ≤ x₁ := by nlinarith
  have hmin : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 →
      x₁ ≤ x ∧ y₁ ≤ y := fun x y _ hy heq => hmin_raw x y hy heq
  refine ⟨x₁, y₁, hx₁1, hy₁1, heq₁, hmin, ?_⟩
  intro x y
  constructor
  · rintro ⟨hx1, hy1, heq⟩
    have hex_k : ∃ k : ℕ, 1 ≤ k ∧ pellPow D x₁ y₁ k = (x, y) := by
      induction y using Nat.strongRecOn generalizing x with
      | ind y ih =>
        obtain ⟨_, hy_le⟩ := hmin x y hx1 hy1 heq
        rcases eq_or_lt_of_le hy_le with rfl | hy_gt
        · have hx_eq : x = x₁ := by
            have hx2 : x ^ 2 = x₁ ^ 2 := by
              have : (x : ℤ) ^ 2 = (x₁ : ℤ) ^ 2 := by linarith
              exact_mod_cast this
            exact Nat.pow_left_injective (by decide : 2 ≠ 0) hx2
          refine ⟨1, le_rfl, ?_⟩
          rw [hx_eq]
          dsimp only [pellPow]
          exact Prod.ext (by ring) (by ring)
        · set x'z : ℤ := (x : ℤ) * (x₁ : ℤ) - (D : ℤ) * (y : ℤ) * (y₁ : ℤ)
          set y'z : ℤ := (y : ℤ) * (x₁ : ℤ) - (x : ℤ) * (y₁ : ℤ)
          have hy'z_pos : 0 < y'z := by
            have hsq : ((x : ℤ) * (y₁ : ℤ)) ^ 2 < ((y : ℤ) * (x₁ : ℤ)) ^ 2 := by
              have hdiff : ((y : ℤ) * (x₁ : ℤ)) ^ 2 - ((x : ℤ) * (y₁ : ℤ)) ^ 2 =
                  (y : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by
                linear_combination (y : ℤ) ^ 2 * heq₁ - (y₁ : ℤ) ^ 2 * heq
              nlinarith
            dsimp only [y'z]
            have h1 : (0 : ℤ) ≤ (y : ℤ) * (x₁ : ℤ) := by positivity
            have h2 : (0 : ℤ) ≤ (x : ℤ) * (y₁ : ℤ) := by positivity
            nlinarith only [hsq, h1, h2]
          have hx'z_pos : 0 < x'z := by
            have hsq : ((D : ℤ) * (y : ℤ) * (y₁ : ℤ)) ^ 2 < ((x : ℤ) * (x₁ : ℤ)) ^ 2 := by
              have hdiff : ((x : ℤ) * (x₁ : ℤ)) ^ 2 - ((D : ℤ) * (y : ℤ) * (y₁ : ℤ)) ^ 2 =
                  1 + (D : ℤ) * (y : ℤ) ^ 2 + (D : ℤ) * (y₁ : ℤ) ^ 2 := by
                linear_combination (x₁ : ℤ) ^ 2 * heq + (1 + (D : ℤ) * (y : ℤ) ^ 2) * heq₁
              nlinarith
            dsimp only [x'z]
            have h1 : (0 : ℤ) ≤ (x : ℤ) * (x₁ : ℤ) := by positivity
            have h2 : (0 : ℤ) ≤ (D : ℤ) * (y : ℤ) * (y₁ : ℤ) := by positivity
            nlinarith only [hsq, h1, h2]
          have hy'z_lt : y'z < (y : ℤ) := by
            have hsq : ((y : ℤ) * ((x₁ : ℤ) - 1)) ^ 2 < ((x : ℤ) * (y₁ : ℤ)) ^ 2 := by
              have hdiff : ((x : ℤ) * (y₁ : ℤ)) ^ 2 - ((y : ℤ) * ((x₁ : ℤ) - 1)) ^ 2 =
                  (y₁ : ℤ) ^ 2 + (y : ℤ) ^ 2 * (2 * (x₁ : ℤ) - 2) := by
                linear_combination (y₁ : ℤ) ^ 2 * heq - (y : ℤ) ^ 2 * heq₁
              nlinarith
            have h1 : (0 : ℤ) ≤ (y : ℤ) * ((x₁ : ℤ) - 1) := by nlinarith
            have h2 : (0 : ℤ) ≤ (x : ℤ) * (y₁ : ℤ) := by positivity
            have hlt : (y : ℤ) * ((x₁ : ℤ) - 1) < (x : ℤ) * (y₁ : ℤ) := by
              nlinarith only [hsq, h1, h2]
            dsimp only [y'z]
            linarith
          set x' : ℕ := x'z.toNat
          set y' : ℕ := y'z.toNat
          have hx'Z : (x' : ℤ) = x'z := Int.toNat_of_nonneg (le_of_lt hx'z_pos)
          have hy'Z : (y' : ℤ) = y'z := Int.toNat_of_nonneg (le_of_lt hy'z_pos)
          have hx'1 : 1 ≤ x' := by omega
          have hy'1 : 1 ≤ y' := by omega
          have hy'_lt : y' < y := by omega
          have heq' : (x' : ℤ) ^ 2 - (D : ℤ) * (y' : ℤ) ^ 2 = 1 := by
            rw [hx'Z, hy'Z]
            dsimp only [x'z, y'z]
            linear_combination ((x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2) * heq + heq₁
          obtain ⟨m, hm1, hm_eq⟩ := ih y' hy'_lt x' hx'1 hy'1 heq'
          refine ⟨m + 1, by omega, ?_⟩
          dsimp only [pellPow]
          rw [hm_eq]
          apply Prod.ext
          · have hZ : ((x₁ * x' + D * y₁ * y' : ℕ) : ℤ) = (x : ℤ) := by
              push_cast
              rw [hx'Z, hy'Z]
              dsimp only [x'z, y'z]
              linear_combination (x : ℤ) * heq₁
            exact_mod_cast hZ
          · have hZ : ((x₁ * y' + y₁ * x' : ℕ) : ℤ) = (y : ℤ) := by
              push_cast
              rw [hx'Z, hy'Z]
              dsimp only [x'z, y'z]
              linear_combination (y : ℤ) * heq₁
            exact_mod_cast hZ
    obtain ⟨k, hk1, hkeq⟩ := hex_k
    refine ⟨k, ⟨hk1, hkeq⟩, fun k' ⟨_, hk'eq⟩ => ?_⟩
    have hsnd : (pellPow D x₁ y₁ k').snd = (pellPow D x₁ y₁ k).snd := by
      rw [hk'eq, hkeq]
    exact (pellPow_snd_strictMono hx₁1 hy₁1 heq₁).injective hsnd
  · rintro ⟨k, ⟨hk1, hkeq⟩, _⟩
    obtain ⟨hsp_eq, hsp_x, hsp_y⟩ := pellPow_spec hx₁1 hy₁1 heq₁ k
    rw [hkeq] at hsp_eq hsp_x hsp_y
    exact ⟨hsp_x, hsp_y hk1, hsp_eq⟩

/-- Square obstruction: when `1 ≤ D` and `IsSquare D`, `x² - D y² = 1` has no solution with
`y ≥ 1`. -/
theorem not_exists_pell_pos_of_isSquare {D : ℕ} (hD0 : 1 ≤ D) (hD : IsSquare D) :
    ¬ ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 := by
  rcases hD with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by nlinarith
  rintro ⟨x, y, hy1, heq⟩
  push_cast at heq
  have h1 : (m * y : ℤ) ^ 2 < (x : ℤ) ^ 2 := by nlinarith
  have h2 : (x : ℤ) ^ 2 < (m * y + 1 : ℤ) ^ 2 := by nlinarith
  have h1N : (m * y) ^ 2 < x ^ 2 := by exact_mod_cast h1
  have h2N : x ^ 2 < (m * y + 1) ^ 2 := by exact_mod_cast h2
  have hlt1 : m * y < x :=
    (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp h1N
  have hlt2 : x < m * y + 1 :=
    (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp h2N
  omega

/-! ### 2. Hurwitz integer quaternions & Jacobi's (1829) exact four-square counting theorem -/

/-- Doubled-coordinate Hurwitz integer quaternion `(s + x 𝐢 + y 𝐣 + z 𝐤) / 2` with
`s ≡ x ≡ y ≡ z (mod 2)` (`2 ℤ⁴` = Lipschitz integers; `(2 ℤ + 1)⁴` = half-integers). -/
structure HurwitzQuat where
  /-- Doubled real coordinate `s`. -/
  s : ℤ
  /-- Doubled `𝐢`-coordinate `x`. -/
  x : ℤ
  /-- Doubled `𝐣`-coordinate `y`. -/
  y : ℤ
  /-- Doubled `𝐤`-coordinate `z`. -/
  z : ℤ
  /-- Parity agreement `s ≡ x (mod 2)`. -/
  hx : s % 2 = x % 2
  /-- Parity agreement `s ≡ y (mod 2)`. -/
  hy : s % 2 = y % 2
  /-- Parity agreement `s ≡ z (mod 2)`. -/
  hz : s % 2 = z % 2
  deriving DecidableEq

private theorem hurwitzQuat_ext {p q : HurwitzQuat}
    (hs : p.s = q.s) (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  dsimp only at hs hx hy hz
  subst hs hx hy hz
  rfl

private theorem hurwitz_coords_div_two (q : HurwitzQuat) :
    ∃ s₁ x₁ y₁ z₁ : ℤ, q.s = 2 * s₁ + q.s % 2 ∧ q.x = 2 * x₁ + q.s % 2 ∧
      q.y = 2 * y₁ + q.s % 2 ∧ q.z = 2 * z₁ + q.s % 2 :=
  ⟨q.s / 2, q.x / 2, q.y / 2, q.z / 2,
    by omega, by have := q.hx; omega, by have := q.hy; omega, by have := q.hz; omega⟩

private theorem hurwitz_mul_parity (p q : HurwitzQuat) :
    (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) % 2 = 0 ∧
    (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) % 2 = 0 ∧
    (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) % 2 = 0 ∧
    (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) % 2 = 0 ∧
    ((p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2) % 2 =
      ((p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) / 2) % 2 ∧
    ((p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2) % 2 =
      ((p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) / 2) % 2 ∧
    ((p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2) % 2 =
      ((p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) / 2) % 2 := by
  obtain ⟨s₁, x₁, y₁, z₁, hs₁, hx₁, hy₁, hz₁⟩ := hurwitz_coords_div_two p
  obtain ⟨s₂, x₂, y₂, z₂, hs₂, hx₂, hy₂, hz₂⟩ := hurwitz_coords_div_two q
  set r₁ := p.s % 2
  set r₂ := q.s % 2
  have e0 : p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z =
      2 * (2 * (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (s₁ - x₁ - y₁ - z₁) + r₁ * (s₂ - x₂ - y₂ - z₂) - r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]; ring
  have d1 : (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) -
      (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) =
      4 * ((s₁ * x₂ + x₁ * s₂ + y₁ * z₂ - z₁ * y₂) - (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (x₁ + y₁) + r₁ * (x₂ + z₂) + r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]; ring
  have d2 : (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) -
      (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) =
      4 * ((s₁ * y₂ - x₁ * z₂ + y₁ * s₂ + z₁ * x₂) - (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (y₁ + z₁) + r₁ * (x₂ + y₂) + r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]; ring
  have d3 : (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) -
      (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) =
      4 * ((s₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * s₂) - (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (x₁ + z₁) + r₁ * (y₂ + z₂) + r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]; ring
  omega

private theorem two_mul_ediv_two {n : ℤ} (h : n % 2 = 0) : 2 * (n / 2) = n := by omega

private theorem mul_mod_two_congr (n a b : ℤ) (h : a % 2 = b % 2) : (n * a) % 2 = (n * b) % 2 := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

/-- Ring structure on `HurwitzQuat` with Hamilton quaternion multiplication in doubled
coordinates. -/
instance instRingHurwitzQuat : Ring HurwitzQuat where
  add p q := ⟨p.s + q.s, p.x + q.x, p.y + q.y, p.z + q.z,
    by have := p.hx; have := q.hx; omega,
    by have := p.hy; have := q.hy; omega,
    by have := p.hz; have := q.hz; omega⟩
  zero := ⟨0, 0, 0, 0, rfl, rfl, rfl⟩
  neg p := ⟨-p.s, -p.x, -p.y, -p.z,
    by have := p.hx; omega,
    by have := p.hy; omega,
    by have := p.hz; omega⟩
  sub p q := ⟨p.s - q.s, p.x - q.x, p.y - q.y, p.z - q.z,
    by have := p.hx; have := q.hx; omega,
    by have := p.hy; have := q.hy; omega,
    by have := p.hz; have := q.hz; omega⟩
  one := ⟨2, 0, 0, 0, rfl, rfl, rfl⟩
  mul p q :=
    ⟨(p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2,
     (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) / 2,
     (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) / 2,
     (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) / 2,
     by exact (hurwitz_mul_parity p q).right.right.right.right.left,
     by exact (hurwitz_mul_parity p q).right.right.right.right.right.left,
     by exact (hurwitz_mul_parity p q).right.right.right.right.right.right⟩
  nsmul n p := ⟨(n : ℤ) * p.s, (n : ℤ) * p.x, (n : ℤ) * p.y, (n : ℤ) * p.z,
    by exact mul_mod_two_congr (n : ℤ) p.s p.x p.hx,
    by exact mul_mod_two_congr (n : ℤ) p.s p.y p.hy,
    by exact mul_mod_two_congr (n : ℤ) p.s p.z p.hz⟩
  zsmul n p := ⟨n * p.s, n * p.x, n * p.y, n * p.z,
    by exact mul_mod_two_congr n p.s p.x p.hx,
    by exact mul_mod_two_congr n p.s p.y p.hy,
    by exact mul_mod_two_congr n p.s p.z p.hz⟩
  nsmul_zero p := by
    apply hurwitzQuat_ext
    · change ((0 : ℕ) : ℤ) * p.s = 0; norm_num
    · change ((0 : ℕ) : ℤ) * p.x = 0; norm_num
    · change ((0 : ℕ) : ℤ) * p.y = 0; norm_num
    · change ((0 : ℕ) : ℤ) * p.z = 0; norm_num
  nsmul_succ n p := by
    apply hurwitzQuat_ext
    · change ((n + 1 : ℕ) : ℤ) * p.s = (n : ℤ) * p.s + p.s; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * p.x = (n : ℤ) * p.x + p.x; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * p.y = (n : ℤ) * p.y + p.y; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * p.z = (n : ℤ) * p.z + p.z; push_cast; ring
  zsmul_zero' p := by
    apply hurwitzQuat_ext
    · change (0 : ℤ) * p.s = 0; norm_num
    · change (0 : ℤ) * p.x = 0; norm_num
    · change (0 : ℤ) * p.y = 0; norm_num
    · change (0 : ℤ) * p.z = 0; norm_num
  zsmul_succ' n p := by
    apply hurwitzQuat_ext
    · change ((n + 1 : ℕ) : ℤ) * p.s = (n : ℤ) * p.s + p.s; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * p.x = (n : ℤ) * p.x + p.x; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * p.y = (n : ℤ) * p.y + p.y; push_cast; ring
    · change ((n + 1 : ℕ) : ℤ) * p.z = (n : ℤ) * p.z + p.z; push_cast; ring
  zsmul_neg' n p := by
    apply hurwitzQuat_ext
    · change Int.negSucc n * p.s = -(((n + 1 : ℕ) : ℤ) * p.s)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc n * p.x = -(((n + 1 : ℕ) : ℤ) * p.x)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc n * p.y = -(((n + 1 : ℕ) : ℤ) * p.y)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc n * p.z = -(((n + 1 : ℕ) : ℤ) * p.z)
      rw [Int.negSucc_eq]; push_cast; ring
  natCast n := ⟨2 * (n : ℤ), 0, 0, 0, by omega, by omega, by omega⟩
  intCast n := ⟨2 * n, 0, 0, 0, by omega, by omega, by omega⟩
  add_assoc a b c := by
    apply hurwitzQuat_ext
    · change a.s + b.s + c.s = a.s + (b.s + c.s); ring
    · change a.x + b.x + c.x = a.x + (b.x + c.x); ring
    · change a.y + b.y + c.y = a.y + (b.y + c.y); ring
    · change a.z + b.z + c.z = a.z + (b.z + c.z); ring
  zero_add a := by
    apply hurwitzQuat_ext
    · change 0 + a.s = a.s; ring
    · change 0 + a.x = a.x; ring
    · change 0 + a.y = a.y; ring
    · change 0 + a.z = a.z; ring
  add_zero a := by
    apply hurwitzQuat_ext
    · change a.s + 0 = a.s; ring
    · change a.x + 0 = a.x; ring
    · change a.y + 0 = a.y; ring
    · change a.z + 0 = a.z; ring
  add_comm a b := by
    apply hurwitzQuat_ext
    · change a.s + b.s = b.s + a.s; ring
    · change a.x + b.x = b.x + a.x; ring
    · change a.y + b.y = b.y + a.y; ring
    · change a.z + b.z = b.z + a.z; ring
  sub_eq_add_neg a b := by
    apply hurwitzQuat_ext
    · change a.s - b.s = a.s + -b.s; ring
    · change a.x - b.x = a.x + -b.x; ring
    · change a.y - b.y = a.y + -b.y; ring
    · change a.z - b.z = a.z + -b.z; ring
  neg_add_cancel a := by
    apply hurwitzQuat_ext
    · change -a.s + a.s = 0; ring
    · change -a.x + a.x = 0; ring
    · change -a.y + a.y = 0; ring
    · change -a.z + a.z = 0; ring
  zero_mul a := by
    apply hurwitzQuat_ext
    · change (0 * a.s - 0 * a.x - 0 * a.y - 0 * a.z) / 2 = 0; norm_num
    · change (0 * a.x + 0 * a.s + 0 * a.z - 0 * a.y) / 2 = 0; norm_num
    · change (0 * a.y - 0 * a.z + 0 * a.s + 0 * a.x) / 2 = 0; norm_num
    · change (0 * a.z + 0 * a.y - 0 * a.x + 0 * a.s) / 2 = 0; norm_num
  mul_zero a := by
    apply hurwitzQuat_ext
    · change (a.s * 0 - a.x * 0 - a.y * 0 - a.z * 0) / 2 = 0; norm_num
    · change (a.s * 0 + a.x * 0 + a.y * 0 - a.z * 0) / 2 = 0; norm_num
    · change (a.s * 0 - a.x * 0 + a.y * 0 + a.z * 0) / 2 = 0; norm_num
    · change (a.s * 0 + a.x * 0 - a.y * 0 + a.z * 0) / 2 = 0; norm_num
  one_mul a := by
    apply hurwitzQuat_ext
    · change (2 * a.s - 0 * a.x - 0 * a.y - 0 * a.z) / 2 = a.s; omega
    · change (2 * a.x + 0 * a.s + 0 * a.z - 0 * a.y) / 2 = a.x; omega
    · change (2 * a.y - 0 * a.z + 0 * a.s + 0 * a.x) / 2 = a.y; omega
    · change (2 * a.z + 0 * a.y - 0 * a.x + 0 * a.s) / 2 = a.z; omega
  mul_one a := by
    apply hurwitzQuat_ext
    · change (a.s * 2 - a.x * 0 - a.y * 0 - a.z * 0) / 2 = a.s; omega
    · change (a.s * 0 + a.x * 2 + a.y * 0 - a.z * 0) / 2 = a.x; omega
    · change (a.s * 0 - a.x * 0 + a.y * 2 + a.z * 0) / 2 = a.y; omega
    · change (a.s * 0 + a.x * 0 - a.y * 0 + a.z * 2) / 2 = a.z; omega
  left_distrib a b c := by
    have h1 := hurwitz_mul_parity a ⟨b.s + c.s, b.x + c.x, b.y + c.y, b.z + c.z,
      by have := b.hx; have := c.hx; omega,
      by have := b.hy; have := c.hy; omega,
      by have := b.hz; have := c.hz; omega⟩
    have h2 := hurwitz_mul_parity a b
    have h3 := hurwitz_mul_parity a c
    apply hurwitzQuat_ext <;> dsimp only at h1 ⊢
    · have e1 := two_mul_ediv_two h1.left
      have e2 := two_mul_ediv_two h2.left
      have e3 := two_mul_ediv_two h3.left
      change (a.s * (b.s + c.s) - a.x * (b.x + c.x) - a.y * (b.y + c.y) - a.z * (b.z + c.z)) / 2 =
        (a.s * b.s - a.x * b.x - a.y * b.y - a.z * b.z) / 2 +
        (a.s * c.s - a.x * c.x - a.y * c.y - a.z * c.z) / 2
      linarith only [e1, e2, e3]
    · have e1 := two_mul_ediv_two h1.right.left
      have e2 := two_mul_ediv_two h2.right.left
      have e3 := two_mul_ediv_two h3.right.left
      change (a.s * (b.x + c.x) + a.x * (b.s + c.s) + a.y * (b.z + c.z) - a.z * (b.y + c.y)) / 2 =
        (a.s * b.x + a.x * b.s + a.y * b.z - a.z * b.y) / 2 +
        (a.s * c.x + a.x * c.s + a.y * c.z - a.z * c.y) / 2
      linarith only [e1, e2, e3]
    · have e1 := two_mul_ediv_two h1.right.right.left
      have e2 := two_mul_ediv_two h2.right.right.left
      have e3 := two_mul_ediv_two h3.right.right.left
      change (a.s * (b.y + c.y) - a.x * (b.z + c.z) + a.y * (b.s + c.s) + a.z * (b.x + c.x)) / 2 =
        (a.s * b.y - a.x * b.z + a.y * b.s + a.z * b.x) / 2 +
        (a.s * c.y - a.x * c.z + a.y * c.s + a.z * c.x) / 2
      linarith only [e1, e2, e3]
    · have e1 := two_mul_ediv_two h1.right.right.right.left
      have e2 := two_mul_ediv_two h2.right.right.right.left
      have e3 := two_mul_ediv_two h3.right.right.right.left
      change (a.s * (b.z + c.z) + a.x * (b.y + c.y) - a.y * (b.x + c.x) + a.z * (b.s + c.s)) / 2 =
        (a.s * b.z + a.x * b.y - a.y * b.x + a.z * b.s) / 2 +
        (a.s * c.z + a.x * c.y - a.y * c.x + a.z * c.s) / 2
      linarith only [e1, e2, e3]
  right_distrib a b c := by
    have h1 := hurwitz_mul_parity ⟨a.s + b.s, a.x + b.x, a.y + b.y, a.z + b.z,
      by have := a.hx; have := b.hx; omega,
      by have := a.hy; have := b.hy; omega,
      by have := a.hz; have := b.hz; omega⟩ c
    have h2 := hurwitz_mul_parity a c
    have h3 := hurwitz_mul_parity b c
    apply hurwitzQuat_ext <;> dsimp only at h1 ⊢
    · have e1 := two_mul_ediv_two h1.left
      have e2 := two_mul_ediv_two h2.left
      have e3 := two_mul_ediv_two h3.left
      change ((a.s + b.s) * c.s - (a.x + b.x) * c.x - (a.y + b.y) * c.y - (a.z + b.z) * c.z) / 2 =
        (a.s * c.s - a.x * c.x - a.y * c.y - a.z * c.z) / 2 +
        (b.s * c.s - b.x * c.x - b.y * c.y - b.z * c.z) / 2
      linarith only [e1, e2, e3]
    · have e1 := two_mul_ediv_two h1.right.left
      have e2 := two_mul_ediv_two h2.right.left
      have e3 := two_mul_ediv_two h3.right.left
      change ((a.s + b.s) * c.x + (a.x + b.x) * c.s + (a.y + b.y) * c.z - (a.z + b.z) * c.y) / 2 =
        (a.s * c.x + a.x * c.s + a.y * c.z - a.z * c.y) / 2 +
        (b.s * c.x + b.x * c.s + b.y * c.z - b.z * c.y) / 2
      linarith only [e1, e2, e3]
    · have e1 := two_mul_ediv_two h1.right.right.left
      have e2 := two_mul_ediv_two h2.right.right.left
      have e3 := two_mul_ediv_two h3.right.right.left
      change ((a.s + b.s) * c.y - (a.x + b.x) * c.z + (a.y + b.y) * c.s + (a.z + b.z) * c.x) / 2 =
        (a.s * c.y - a.x * c.z + a.y * c.s + a.z * c.x) / 2 +
        (b.s * c.y - b.x * c.z + b.y * c.s + b.z * c.x) / 2
      linarith only [e1, e2, e3]
    · have e1 := two_mul_ediv_two h1.right.right.right.left
      have e2 := two_mul_ediv_two h2.right.right.right.left
      have e3 := two_mul_ediv_two h3.right.right.right.left
      change ((a.s + b.s) * c.z + (a.x + b.x) * c.y - (a.y + b.y) * c.x + (a.z + b.z) * c.s) / 2 =
        (a.s * c.z + a.x * c.y - a.y * c.x + a.z * c.s) / 2 +
        (b.s * c.z + b.x * c.y - b.y * c.x + b.z * c.s) / 2
      linarith only [e1, e2, e3]
  mul_assoc a b c := by
    set ab : HurwitzQuat :=
      ⟨(a.s * b.s - a.x * b.x - a.y * b.y - a.z * b.z) / 2,
       (a.s * b.x + a.x * b.s + a.y * b.z - a.z * b.y) / 2,
       (a.s * b.y - a.x * b.z + a.y * b.s + a.z * b.x) / 2,
       (a.s * b.z + a.x * b.y - a.y * b.x + a.z * b.s) / 2,
       (hurwitz_mul_parity a b).right.right.right.right.left,
       (hurwitz_mul_parity a b).right.right.right.right.right.left,
       (hurwitz_mul_parity a b).right.right.right.right.right.right⟩
    set bc : HurwitzQuat :=
      ⟨(b.s * c.s - b.x * c.x - b.y * c.y - b.z * c.z) / 2,
       (b.s * c.x + b.x * c.s + b.y * c.z - b.z * c.y) / 2,
       (b.s * c.y - b.x * c.z + b.y * c.s + b.z * c.x) / 2,
       (b.s * c.z + b.x * c.y - b.y * c.x + b.z * c.s) / 2,
       (hurwitz_mul_parity b c).right.right.right.right.left,
       (hurwitz_mul_parity b c).right.right.right.right.right.left,
       (hurwitz_mul_parity b c).right.right.right.right.right.right⟩
    have hab := hurwitz_mul_parity a b
    have hbc := hurwitz_mul_parity b c
    have hl := hurwitz_mul_parity ab c
    have hr := hurwitz_mul_parity a bc
    have habs : 2 * ab.s = a.s * b.s - a.x * b.x - a.y * b.y - a.z * b.z :=
      two_mul_ediv_two hab.left
    have habx : 2 * ab.x = a.s * b.x + a.x * b.s + a.y * b.z - a.z * b.y :=
      two_mul_ediv_two hab.right.left
    have haby : 2 * ab.y = a.s * b.y - a.x * b.z + a.y * b.s + a.z * b.x :=
      two_mul_ediv_two hab.right.right.left
    have habz : 2 * ab.z = a.s * b.z + a.x * b.y - a.y * b.x + a.z * b.s :=
      two_mul_ediv_two hab.right.right.right.left
    have hbcs : 2 * bc.s = b.s * c.s - b.x * c.x - b.y * c.y - b.z * c.z :=
      two_mul_ediv_two hbc.left
    have hbcx : 2 * bc.x = b.s * c.x + b.x * c.s + b.y * c.z - b.z * c.y :=
      two_mul_ediv_two hbc.right.left
    have hbcy : 2 * bc.y = b.s * c.y - b.x * c.z + b.y * c.s + b.z * c.x :=
      two_mul_ediv_two hbc.right.right.left
    have hbcz : 2 * bc.z = b.s * c.z + b.x * c.y - b.y * c.x + b.z * c.s :=
      two_mul_ediv_two hbc.right.right.right.left
    apply hurwitzQuat_ext
    · have hls := two_mul_ediv_two hl.left
      have hrs := two_mul_ediv_two hr.left
      change (ab.s * c.s - ab.x * c.x - ab.y * c.y - ab.z * c.z) / 2 =
        (a.s * bc.s - a.x * bc.x - a.y * bc.y - a.z * bc.z) / 2
      have h4 : 4 * ((ab.s * c.s - ab.x * c.x - ab.y * c.y - ab.z * c.z) / 2) =
          4 * ((a.s * bc.s - a.x * bc.x - a.y * bc.y - a.z * bc.z) / 2) := by
        linear_combination 2 * hls - 2 * hrs + c.s * habs - c.x * habx - c.y * haby - c.z * habz -
          a.s * hbcs + a.x * hbcx + a.y * hbcy + a.z * hbcz
      linarith only [h4]
    · have hlx := two_mul_ediv_two hl.right.left
      have hrx := two_mul_ediv_two hr.right.left
      change (ab.s * c.x + ab.x * c.s + ab.y * c.z - ab.z * c.y) / 2 =
        (a.s * bc.x + a.x * bc.s + a.y * bc.z - a.z * bc.y) / 2
      have h4 : 4 * ((ab.s * c.x + ab.x * c.s + ab.y * c.z - ab.z * c.y) / 2) =
          4 * ((a.s * bc.x + a.x * bc.s + a.y * bc.z - a.z * bc.y) / 2) := by
        linear_combination 2 * hlx - 2 * hrx + c.x * habs + c.s * habx + c.z * haby - c.y * habz -
          a.x * hbcs - a.s * hbcx + a.z * hbcy - a.y * hbcz
      linarith only [h4]
    · have hly := two_mul_ediv_two hl.right.right.left
      have hry := two_mul_ediv_two hr.right.right.left
      change (ab.s * c.y - ab.x * c.z + ab.y * c.s + ab.z * c.x) / 2 =
        (a.s * bc.y - a.x * bc.z + a.y * bc.s + a.z * bc.x) / 2
      have h4 : 4 * ((ab.s * c.y - ab.x * c.z + ab.y * c.s + ab.z * c.x) / 2) =
          4 * ((a.s * bc.y - a.x * bc.z + a.y * bc.s + a.z * bc.x) / 2) := by
        linear_combination 2 * hly - 2 * hry + c.y * habs - c.z * habx + c.s * haby + c.x * habz -
          a.y * hbcs - a.z * hbcx - a.s * hbcy + a.x * hbcz
      linarith only [h4]
    · have hlz := two_mul_ediv_two hl.right.right.right.left
      have hrz := two_mul_ediv_two hr.right.right.right.left
      change (ab.s * c.z + ab.x * c.y - ab.y * c.x + ab.z * c.s) / 2 =
        (a.s * bc.z + a.x * bc.y - a.y * bc.x + a.z * bc.s) / 2
      have h4 : 4 * ((ab.s * c.z + ab.x * c.y - ab.y * c.x + ab.z * c.s) / 2) =
          4 * ((a.s * bc.z + a.x * bc.y - a.y * bc.x + a.z * bc.s) / 2) := by
        linear_combination 2 * hlz - 2 * hrz + c.z * habs + c.y * habx - c.x * haby + c.s * habz -
          a.z * hbcs + a.y * hbcx - a.x * hbcy - a.s * hbcz
      linarith only [h4]
  natCast_zero := by
    apply hurwitzQuat_ext
    · change 2 * ((0 : ℕ) : ℤ) = 0; norm_num
    · rfl
    · rfl
    · rfl
  natCast_succ n := by
    apply hurwitzQuat_ext
    · change 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2; push_cast; ring
    · change (0 : ℤ) = 0 + 0; norm_num
    · change (0 : ℤ) = 0 + 0; norm_num
    · change (0 : ℤ) = 0 + 0; norm_num
  intCast_ofNat n := by apply hurwitzQuat_ext <;> rfl
  intCast_negSucc n := by
    apply hurwitzQuat_ext
    · change 2 * Int.negSucc n = -(2 * ((n + 1 : ℕ) : ℤ))
      rw [Int.negSucc_eq]; push_cast; ring
    · change (0 : ℤ) = -0; norm_num
    · change (0 : ℤ) = -0; norm_num
    · change (0 : ℤ) = -0; norm_num

private theorem two_mul_hurwitzMul (p q : HurwitzQuat) :
    2 * (p * q).s = p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z ∧
    2 * (p * q).x = p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y ∧
    2 * (p * q).y = p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x ∧
    2 * (p * q).z = p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s := by
  have hp := hurwitz_mul_parity p q
  exact ⟨two_mul_ediv_two hp.left, two_mul_ediv_two hp.right.left,
    two_mul_ediv_two hp.right.right.left, two_mul_ediv_two hp.right.right.right.left⟩

/-- Explicit Hamilton-quaternion coordinate specification for `instRingHurwitzQuat`. -/
theorem hurwitzQuat_ring_spec (p q : HurwitzQuat) :
    (0 : HurwitzQuat).s = 0 ∧ (0 : HurwitzQuat).x = 0 ∧
    (0 : HurwitzQuat).y = 0 ∧ (0 : HurwitzQuat).z = 0 ∧
    (1 : HurwitzQuat).s = 2 ∧ (1 : HurwitzQuat).x = 0 ∧
    (1 : HurwitzQuat).y = 0 ∧ (1 : HurwitzQuat).z = 0 ∧
    (p + q).s = p.s + q.s ∧ (p + q).x = p.x + q.x ∧
    (p + q).y = p.y + q.y ∧ (p + q).z = p.z + q.z ∧
    2 * (p * q).s = p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z ∧
    2 * (p * q).x = p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y ∧
    2 * (p * q).y = p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x ∧
    2 * (p * q).z = p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul p q
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, hx, hy, hz⟩

/-- Reduced quaternion norm `(s² + x² + y² + z²) / 4 ∈ ℕ` (strictly multiplicative). -/
@[expose] def hurwitzNorm (q : HurwitzQuat) : ℕ :=
  ((q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) / 4).toNat

private theorem four_mul_hurwitzNorm (q : HurwitzQuat) :
    4 * (hurwitzNorm q : ℤ) = q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
  have hpar4 : (q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) % 4 = 0 := by
    obtain ⟨s₁, x₁, y₁, z₁, hs₁, hx₁, hy₁, hz₁⟩ := hurwitz_coords_div_two q
    set r := q.s % 2
    have hr : r ^ 2 = r := by
      have h01 : r = 0 ∨ r = 1 := by omega
      rcases h01 with h | h <;> rw [h] <;> decide
    have hid : q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 =
        4 * (s₁ ^ 2 + x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + r * (s₁ + x₁ + y₁ + z₁) + r ^ 2) := by
      rw [hs₁, hx₁, hy₁, hz₁]; ring
    omega
  have hnn : 0 ≤ q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
    nlinarith only [sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
  dsimp only [hurwitzNorm]
  have hdiv_nn : 0 ≤ (q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) / 4 := Int.ediv_nonneg hnn (by decide)
  rw [Int.toNat_of_nonneg hdiv_nn]
  omega

/-- Multiplicativity of the reduced Hurwitz quaternion norm. -/
theorem hurwitzNorm_mul (p q : HurwitzQuat) :
    hurwitzNorm (p * q) = hurwitzNorm p * hurwitzNorm q := by
  have hp := four_mul_hurwitzNorm p
  have hq := four_mul_hurwitzNorm q
  have hpq := four_mul_hurwitzNorm (p * q)
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul p q
  have h16 : 16 * (hurwitzNorm (p * q) : ℤ) =
      16 * ((hurwitzNorm p : ℤ) * (hurwitzNorm q : ℤ)) := by
    calc
      16 * (hurwitzNorm (p * q) : ℤ)
        = (2 * (p * q).s) ^ 2 + (2 * (p * q).x) ^ 2 +
            (2 * (p * q).y) ^ 2 + (2 * (p * q).z) ^ 2 := by linarith only [hpq]
      _ = (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) ^ 2 +
          (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) ^ 2 +
          (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) ^ 2 +
          (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) ^ 2 := by rw [hs, hx, hy, hz]
      _ = (p.s ^ 2 + p.x ^ 2 + p.y ^ 2 + p.z ^ 2) *
          (q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) := by ring
      _ = (4 * (hurwitzNorm p : ℤ)) * (4 * (hurwitzNorm q : ℤ)) := by rw [← hp, ← hq]
      _ = 16 * ((hurwitzNorm p : ℤ) * (hurwitzNorm q : ℤ)) := by ring
  have hZ : (hurwitzNorm (p * q) : ℤ) = (hurwitzNorm p : ℤ) * (hurwitzNorm q : ℤ) := by
    linarith only [h16]
  exact_mod_cast hZ

private def hurwitzConj (q : HurwitzQuat) : HurwitzQuat :=
  ⟨q.s, -q.x, -q.y, -q.z,
    by have := q.hx; omega,
    by have := q.hy; omega,
    by have := q.hz; omega⟩

private theorem hurwitzNorm_conj (q : HurwitzQuat) :
    hurwitzNorm (hurwitzConj q) = hurwitzNorm q := by
  have h1 := four_mul_hurwitzNorm (hurwitzConj q)
  have h2 := four_mul_hurwitzNorm q
  have hsq : (hurwitzConj q).s ^ 2 + (hurwitzConj q).x ^ 2 + (hurwitzConj q).y ^ 2 +
      (hurwitzConj q).z ^ 2 = q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
    dsimp only [hurwitzConj]; ring
  have : (hurwitzNorm (hurwitzConj q) : ℤ) = (hurwitzNorm q : ℤ) := by
    linarith only [h1, h2, hsq]
  exact_mod_cast this

private theorem hurwitzNorm_eq_zero_iff (q : HurwitzQuat) : hurwitzNorm q = 0 ↔ q = 0 := by
  constructor
  · intro h0
    have h4 := four_mul_hurwitzNorm q
    rw [h0, Nat.cast_zero, mul_zero] at h4
    have hs : q.s = 0 := by
      nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
    have hx : q.x = 0 := by
      nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
    have hy : q.y = 0 := by
      nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
    have hz : q.z = 0 := by
      nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
    exact hurwitzQuat_ext hs hx hy hz
  · intro h0
    rw [h0]
    rfl

private theorem hurwitz_natCast_coords (n : ℕ) :
    ((n : HurwitzQuat).s = 2 * (n : ℤ)) ∧ (n : HurwitzQuat).x = 0 ∧
    (n : HurwitzQuat).y = 0 ∧ (n : HurwitzQuat).z = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem hurwitz_mul_natCast_coords (q : HurwitzQuat) (n : ℕ) :
    (q * (n : HurwitzQuat)).s = (n : ℤ) * q.s ∧
    (q * (n : HurwitzQuat)).x = (n : ℤ) * q.x ∧
    (q * (n : HurwitzQuat)).y = (n : ℤ) * q.y ∧
    (q * (n : HurwitzQuat)).z = (n : ℤ) * q.z := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q (n : HurwitzQuat)
  obtain ⟨ns, nx, ny, nz⟩ := hurwitz_natCast_coords n
  rw [ns, nx, ny, nz] at hs hx hy hz
  exact ⟨by linarith only [hs], by linarith only [hx], by linarith only [hy], by linarith only [hz]⟩

private theorem hurwitz_natCast_mul_coords (n : ℕ) (q : HurwitzQuat) :
    ((n : HurwitzQuat) * q).s = (n : ℤ) * q.s ∧
    ((n : HurwitzQuat) * q).x = (n : ℤ) * q.x ∧
    ((n : HurwitzQuat) * q).y = (n : ℤ) * q.y ∧
    ((n : HurwitzQuat) * q).z = (n : ℤ) * q.z := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul (n : HurwitzQuat) q
  obtain ⟨ns, nx, ny, nz⟩ := hurwitz_natCast_coords n
  rw [ns, nx, ny, nz] at hs hx hy hz
  exact ⟨by linarith only [hs], by linarith only [hx], by linarith only [hy], by linarith only [hz]⟩

private theorem hurwitz_natCast_comm (n : ℕ) (q : HurwitzQuat) :
    (n : HurwitzQuat) * q = q * (n : HurwitzQuat) := by
  obtain ⟨h1s, h1x, h1y, h1z⟩ := hurwitz_natCast_mul_coords n q
  obtain ⟨h2s, h2x, h2y, h2z⟩ := hurwitz_mul_natCast_coords q n
  exact hurwitzQuat_ext (by linarith only [h1s, h2s]) (by linarith only [h1x, h2x])
    (by linarith only [h1y, h2y]) (by linarith only [h1z, h2z])

private theorem hurwitz_eq_natCast_of_two_mul {q : HurwitzQuat} {n : ℕ}
    (hs : 2 * q.s = 4 * (n : ℤ)) (hx : 2 * q.x = 0) (hy : 2 * q.y = 0) (hz : 2 * q.z = 0) :
    q = (n : HurwitzQuat) :=
  hurwitzQuat_ext (by change q.s = 2 * (n : ℤ); omega) (by change q.x = 0; omega)
    (by change q.y = 0; omega) (by change q.z = 0; omega)

private theorem hurwitz_mul_conj (q : HurwitzQuat) :
    q * hurwitzConj q = (hurwitzNorm q : HurwitzQuat) := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q (hurwitzConj q)
  have h4 := four_mul_hurwitzNorm q
  have hcs : (hurwitzConj q).s = q.s := rfl
  have hcx : (hurwitzConj q).x = -q.x := rfl
  have hcy : (hurwitzConj q).y = -q.y := rfl
  have hcz : (hurwitzConj q).z = -q.z := rfl
  rw [hcs, hcx, hcy, hcz] at hs hx hy hz
  exact hurwitz_eq_natCast_of_two_mul (by linarith only [hs, h4]) (by linarith only [hx])
    (by linarith only [hy]) (by linarith only [hz])

private theorem hurwitz_conj_mul (q : HurwitzQuat) :
    hurwitzConj q * q = (hurwitzNorm q : HurwitzQuat) := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul (hurwitzConj q) q
  have h4 := four_mul_hurwitzNorm q
  have hcs : (hurwitzConj q).s = q.s := rfl
  have hcx : (hurwitzConj q).x = -q.x := rfl
  have hcy : (hurwitzConj q).y = -q.y := rfl
  have hcz : (hurwitzConj q).z = -q.z := rfl
  rw [hcs, hcx, hcy, hcz] at hs hx hy hz
  exact hurwitz_eq_natCast_of_two_mul (by linarith only [hs, h4]) (by linarith only [hx])
    (by linarith only [hy]) (by linarith only [hz])

private theorem hurwitz_eq_zero_of_mul_zero {u v : HurwitzQuat} (h : u * v = 0) :
    u = 0 ∨ v = 0 := by
  have hnorm : hurwitzNorm u * hurwitzNorm v = 0 := by rw [← hurwitzNorm_mul, h]; rfl
  rcases Nat.mul_eq_zero.mp hnorm with hu | hv
  · exact Or.inl ((hurwitzNorm_eq_zero_iff u).mp hu)
  · exact Or.inr ((hurwitzNorm_eq_zero_iff v).mp hv)

private theorem hurwitz_mul_right_cancel {a b c : HurwitzQuat} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b :=
  sub_eq_zero.mp ((hurwitz_eq_zero_of_mul_zero (by rw [sub_mul, h, sub_self])).resolve_right hc)

private theorem hurwitz_mul_left_cancel {a b c : HurwitzQuat} (ha : a ≠ 0)
    (h : a * b = a * c) : b = c :=
  sub_eq_zero.mp ((hurwitz_eq_zero_of_mul_zero (by rw [mul_sub, h, sub_self])).resolve_left ha)

/-- Norm-Euclidean left-ideal (right-quotient) division in `HurwitzQuat`: for `b ≠ 0`,
`∃ q r, a = q * b + r ∧ hurwitzNorm r < hurwitzNorm b` (so every left ideal of `HurwitzQuat` is
principal). -/
theorem hurwitzQuat_left_div (a : HurwitzQuat) {b : HurwitzQuat} (hb : b ≠ 0) :
    ∃ q r : HurwitzQuat, a = q * b + r ∧ hurwitzNorm r < hurwitzNorm b := by
  have hNb_pos : 1 ≤ hurwitzNorm b := by
    have : hurwitzNorm b ≠ 0 := fun h0 => hb ((hurwitzNorm_eq_zero_iff b).mp h0)
    omega
  set N : ℤ := (hurwitzNorm b : ℤ)
  have hN_pos : 0 < N := by omega
  set w : HurwitzQuat := a * hurwitzConj b
  set ms : ℤ := (w.s + N) / (2 * N)
  set mx : ℤ := (w.x + N) / (2 * N)
  set my : ℤ := (w.y + N) / (2 * N)
  set mz : ℤ := (w.z + N) / (2 * N)
  set rs : ℤ := w.s - 2 * N * ms
  set rx : ℤ := w.x - 2 * N * mx
  set ry : ℤ := w.y - 2 * N * my
  set rz : ℤ := w.z - 2 * N * mz
  have hrem_b : ∀ c : ℤ, -N ≤ c - 2 * N * ((c + N) / (2 * N)) ∧
      c - 2 * N * ((c + N) / (2 * N)) < N := fun c => by
    have h2N : 0 < 2 * N := by omega
    have hnn := Int.emod_nonneg (c + N) (ne_of_gt h2N)
    have hlt := Int.emod_lt_of_pos (c + N) h2N
    have hdiv := Int.mul_ediv_add_emod (c + N) (2 * N)
    constructor <;> linarith only [hnn, hlt, hdiv]
  have hrs := hrem_b w.s
  have hrx := hrem_b w.x
  have hry := hrem_b w.y
  have hrz := hrem_b w.z
  by_cases hall : rs = -N ∧ rx = -N ∧ ry = -N ∧ rz = -N
  · obtain ⟨h1, h2, h3, h4⟩ := hall
    set q : HurwitzQuat := ⟨2 * ms - 1, 2 * mx - 1, 2 * my - 1, 2 * mz - 1,
      by omega, by omega, by omega⟩
    refine ⟨q, 0, ?_, by change 0 < hurwitzNorm b; omega⟩
    rw [add_zero]
    have hconj_ne : hurwitzConj b ≠ 0 := fun h0 => by
      have : hurwitzNorm b = 0 := by rw [← hurwitzNorm_conj, h0]; rfl
      omega
    apply hurwitz_mul_right_cancel hconj_ne
    rw [mul_assoc, hurwitz_mul_conj]
    obtain ⟨qs, qx, qy, qz⟩ := hurwitz_mul_natCast_coords q (hurwitzNorm b)
    apply hurwitzQuat_ext
    · rw [qs]; dsimp only [q, N, rs] at h1 ⊢; linarith only [h1]
    · rw [qx]; dsimp only [q, N, rx] at h2 ⊢; linarith only [h2]
    · rw [qy]; dsimp only [q, N, ry] at h3 ⊢; linarith only [h3]
    · rw [qz]; dsimp only [q, N, rz] at h4 ⊢; linarith only [h4]
  · set q : HurwitzQuat := ⟨2 * ms, 2 * mx, 2 * my, 2 * mz,
      by omega, by omega, by omega⟩
    set r : HurwitzQuat := a - q * b
    refine ⟨q, r, by dsimp only [r]; rw [add_sub_cancel], ?_⟩
    have hrw : r * hurwitzConj b = w - q * (hurwitzNorm b : HurwitzQuat) := by
      dsimp only [r, w]
      rw [sub_mul, mul_assoc, hurwitz_mul_conj]
    obtain ⟨qs, qx, qy, qz⟩ := hurwitz_mul_natCast_coords q (hurwitzNorm b)
    have hrc : (r * hurwitzConj b).s = rs ∧ (r * hurwitzConj b).x = rx ∧
        (r * hurwitzConj b).y = ry ∧ (r * hurwitzConj b).z = rz := by
      rw [hrw]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change w.s - (q * (hurwitzNorm b : HurwitzQuat)).s = rs
        rw [qs]; dsimp only [q, N, rs]; ring
      · change w.x - (q * (hurwitzNorm b : HurwitzQuat)).x = rx
        rw [qx]; dsimp only [q, N, rx]; ring
      · change w.y - (q * (hurwitzNorm b : HurwitzQuat)).y = ry
        rw [qy]; dsimp only [q, N, ry]; ring
      · change w.z - (q * (hurwitzNorm b : HurwitzQuat)).z = rz
        rw [qz]; dsimp only [q, N, rz]; ring
    have hsq_le : ∀ c : ℤ, -N ≤ c → c < N → c ^ 2 ≤ N ^ 2 := fun c hlo hhi => by
      nlinarith only [hlo, hhi]
    have hsq_lt : ∀ c : ℤ, -N ≤ c → c < N → c ≠ -N → c ^ 2 < N ^ 2 := fun c hlo hhi hne => by
      have hgt : -N < c := lt_of_le_of_ne hlo (Ne.symm hne)
      nlinarith only [hgt, hhi]
    have hsum_lt : rs ^ 2 + rx ^ 2 + ry ^ 2 + rz ^ 2 < 4 * N ^ 2 := by
      have hs_le := hsq_le rs hrs.left hrs.right
      have hx_le := hsq_le rx hrx.left hrx.right
      have hy_le := hsq_le ry hry.left hry.right
      have hz_le := hsq_le rz hrz.left hrz.right
      by_cases h1 : rs = -N
      · by_cases h2 : rx = -N
        · by_cases h3 : ry = -N
          · have h4 : rz ≠ -N := fun h4 => hall ⟨h1, h2, h3, h4⟩
            linarith only [hs_le, hx_le, hy_le, hsq_lt rz hrz.left hrz.right h4]
          · linarith only [hs_le, hx_le, hsq_lt ry hry.left hry.right h3, hz_le]
        · linarith only [hs_le, hsq_lt rx hrx.left hrx.right h2, hy_le, hz_le]
      · linarith only [hsq_lt rs hrs.left hrs.right h1, hx_le, hy_le, hz_le]
    have h4mul : 4 * (hurwitzNorm r : ℤ) * N = rs ^ 2 + rx ^ 2 + ry ^ 2 + rz ^ 2 := by
      have h4 := four_mul_hurwitzNorm (r * hurwitzConj b)
      rw [hurwitzNorm_mul, hurwitzNorm_conj, hrc.left, hrc.right.left,
        hrc.right.right.left, hrc.right.right.right] at h4
      push_cast at h4
      dsimp only [N]
      linarith only [h4]
    have hltZ : (hurwitzNorm r : ℤ) < (hurwitzNorm b : ℤ) := by
      have : (hurwitzNorm r : ℤ) * (4 * N) < N * (4 * N) := by linarith only [h4mul, hsum_lt]
      exact lt_of_mul_lt_mul_right this (by omega)
    exact_mod_cast hltZ

/-- Computable `Finset` of all `24` Hurwitz units (`hurwitzNorm u = 1`). -/
@[expose] def hurwitzUnits : Finset HurwitzQuat :=
  { ⟨2, 0, 0, 0, rfl, rfl, rfl⟩, ⟨-2, 0, 0, 0, rfl, rfl, rfl⟩,
    ⟨0, 2, 0, 0, rfl, rfl, rfl⟩, ⟨0, -2, 0, 0, rfl, rfl, rfl⟩,
    ⟨0, 0, 2, 0, rfl, rfl, rfl⟩, ⟨0, 0, -2, 0, rfl, rfl, rfl⟩,
    ⟨0, 0, 0, 2, rfl, rfl, rfl⟩, ⟨0, 0, 0, -2, rfl, rfl, rfl⟩,
    ⟨1, 1, 1, 1, rfl, rfl, rfl⟩, ⟨1, 1, 1, -1, rfl, rfl, rfl⟩,
    ⟨1, 1, -1, 1, rfl, rfl, rfl⟩, ⟨1, 1, -1, -1, rfl, rfl, rfl⟩,
    ⟨1, -1, 1, 1, rfl, rfl, rfl⟩, ⟨1, -1, 1, -1, rfl, rfl, rfl⟩,
    ⟨1, -1, -1, 1, rfl, rfl, rfl⟩, ⟨1, -1, -1, -1, rfl, rfl, rfl⟩,
    ⟨-1, 1, 1, 1, rfl, rfl, rfl⟩, ⟨-1, 1, 1, -1, rfl, rfl, rfl⟩,
    ⟨-1, 1, -1, 1, rfl, rfl, rfl⟩, ⟨-1, 1, -1, -1, rfl, rfl, rfl⟩,
    ⟨-1, -1, 1, 1, rfl, rfl, rfl⟩, ⟨-1, -1, 1, -1, rfl, rfl, rfl⟩,
    ⟨-1, -1, -1, 1, rfl, rfl, rfl⟩, ⟨-1, -1, -1, -1, rfl, rfl, rfl⟩ }

private theorem mem_hurwitzUnits_of_coords {u : HurwitzQuat}
    (h : ∃ v ∈ hurwitzUnits, u.s = v.s ∧ u.x = v.x ∧ u.y = v.y ∧ u.z = v.z) :
    u ∈ hurwitzUnits := by
  rcases h with ⟨v, hv, hs, hx, hy, hz⟩
  rwa [hurwitzQuat_ext hs hx hy hz]

/-- Exact cardinality (`24`) and norm-`1` characterization of `hurwitzUnits`. -/
theorem card_hurwitzUnits_and_mem :
    hurwitzUnits.card = 24 ∧ ∀ u : HurwitzQuat, u ∈ hurwitzUnits ↔ hurwitzNorm u = 1 := by
  refine ⟨by decide, fun u => ⟨fun hu => ?_, fun hnorm => ?_⟩⟩
  · have hall : ∀ v ∈ hurwitzUnits, hurwitzNorm v = 1 := by decide
    exact hall u hu
  · have h4 := four_mul_hurwitzNorm u
    rw [hnorm, Nat.cast_one, mul_one] at h4
    have hs_b : -2 ≤ u.s ∧ u.s ≤ 2 := by
      constructor <;> nlinarith only [h4, sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
    have hx_b : -2 ≤ u.x ∧ u.x ≤ 2 := by
      constructor <;> nlinarith only [h4, sq_nonneg u.s, sq_nonneg u.y, sq_nonneg u.z]
    have hy_b : -2 ≤ u.y ∧ u.y ≤ 2 := by
      constructor <;> nlinarith only [h4, sq_nonneg u.s, sq_nonneg u.x, sq_nonneg u.z]
    have hz_b : -2 ≤ u.z ∧ u.z ≤ 2 := by
      constructor <;> nlinarith only [h4, sq_nonneg u.s, sq_nonneg u.x, sq_nonneg u.y]
    have hpar : u.s % 2 = 0 ∨ u.s % 2 = 1 := by omega
    rcases hpar with hev | hodd
    · have hs_c : u.s = -2 ∨ u.s = 0 ∨ u.s = 2 := by omega
      have hx_c : u.x = -2 ∨ u.x = 0 ∨ u.x = 2 := by have := u.hx; omega
      have hy_c : u.y = -2 ∨ u.y = 0 ∨ u.y = 2 := by have := u.hy; omega
      have hz_c : u.z = -2 ∨ u.z = 0 ∨ u.z = 2 := by have := u.hz; omega
      rcases u with ⟨s, x, y, z, hx, hy, hz⟩
      dsimp only at h4 hs_c hx_c hy_c hz_c
      rcases hs_c with rfl | rfl | rfl <;> rcases hx_c with rfl | rfl | rfl <;>
        rcases hy_c with rfl | rfl | rfl <;> rcases hz_c with rfl | rfl | rfl
      all_goals first
        | (apply mem_hurwitzUnits_of_coords; dsimp only; decide)
        | (exfalso; norm_num at h4)
    · have hs_c : u.s = -1 ∨ u.s = 1 := by omega
      have hx_c : u.x = -1 ∨ u.x = 1 := by have := u.hx; omega
      have hy_c : u.y = -1 ∨ u.y = 1 := by have := u.hy; omega
      have hz_c : u.z = -1 ∨ u.z = 1 := by have := u.hz; omega
      rcases u with ⟨s, x, y, z, hx, hy, hz⟩
      dsimp only at hs_c hx_c hy_c hz_c
      rcases hs_c with rfl | rfl <;> rcases hx_c with rfl | rfl <;>
        rcases hy_c with rfl | rfl <;> rcases hz_c with rfl | rfl
      all_goals (apply mem_hurwitzUnits_of_coords; dsimp only; decide)

/-- Computable `Finset` of all signed integer four-square representations
`a² + b² + c² + d² = n`. -/
@[expose] def fourSquareReps (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let B : Finset ℤ := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
    (fun ((a, b), (c, d)) => a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ))
    |>.image fun ((a, b), (c, d)) => (a, b, c, d)

/-- Exact membership characterization of `fourSquareReps n`. -/
theorem mem_fourSquareReps_iff {n : ℕ} {q : ℤ × ℤ × ℤ × ℤ} :
    q ∈ fourSquareReps n ↔
      let (a, b, c, d) := q
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  rcases q with ⟨a₀, b₀, c₀, d₀⟩
  unfold fourSquareReps
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨_, heq⟩, hpair⟩
    have h1 : a = a₀ := congrArg Prod.fst hpair
    have h2 : b = b₀ := congrArg (fun t => t.snd.fst) hpair
    have h3 : c = c₀ := congrArg (fun t => t.snd.snd.fst) hpair
    have h4 : d = d₀ := congrArg (fun t => t.snd.snd.snd) hpair
    rw [← h1, ← h2, ← h3, ← h4]
    exact heq
  · intro heq
    have hbd : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → -(Nat.sqrt n : ℤ) ≤ t ∧ t ≤ (Nat.sqrt n : ℤ) := by
      intro t ht
      have htN : t.natAbs ^ 2 ≤ n := by
        rw [← Int.natAbs_sq t] at ht
        exact_mod_cast ht
      have hsq : t.natAbs ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa only [sq] using htN)
      omega
    have h1 := hbd a₀ (by nlinarith only [heq, sq_nonneg b₀, sq_nonneg c₀, sq_nonneg d₀])
    have h2 := hbd b₀ (by nlinarith only [heq, sq_nonneg a₀, sq_nonneg c₀, sq_nonneg d₀])
    have h3 := hbd c₀ (by nlinarith only [heq, sq_nonneg a₀, sq_nonneg b₀, sq_nonneg d₀])
    have h4 := hbd d₀ (by nlinarith only [heq, sq_nonneg a₀, sq_nonneg b₀, sq_nonneg c₀])
    exact ⟨((a₀, b₀), (c₀, d₀)), ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩, rfl⟩

/-- Jacobi's four-square counting function
`r₄(n) = #{(a, b, c, d) ∈ ℤ⁴ | a² + b² + c² + d² = n}`. -/
@[expose] def fourSquareCount (n : ℕ) : ℕ :=
  (fourSquareReps n).card

/-- Base value `r₄(0) = 1`. -/
theorem fourSquareCount_zero : fourSquareCount 0 = 1 := by
  decide

private def hurwitzNormSet (n : ℕ) : Finset HurwitzQuat :=
  let B : Finset ℤ := Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ)
  (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t =>
    t.fst.fst % 2 = t.fst.snd % 2 ∧ t.fst.fst % 2 = t.snd.fst % 2 ∧
    t.fst.fst % 2 = t.snd.snd % 2 ∧
    t.fst.fst ^ 2 + t.fst.snd ^ 2 + t.snd.fst ^ 2 + t.snd.snd ^ 2 = 4 * (n : ℤ)).attach.image
    fun ⟨t, ht⟩ =>
      let hp := (Finset.mem_filter.mp ht).right
      ⟨t.fst.fst, t.fst.snd, t.snd.fst, t.snd.snd, hp.left, hp.right.left, hp.right.right.left⟩

private theorem mem_hurwitzNormSet_iff {n : ℕ} {q : HurwitzQuat} :
    q ∈ hurwitzNormSet n ↔ hurwitzNorm q = n := by
  unfold hurwitzNormSet
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨⟨s, x⟩, ⟨y, z⟩⟩, ht, hq⟩
    have h4 := four_mul_hurwitzNorm q
    have hfilt := (Finset.mem_filter.mp ht).right
    rw [← hq] at h4 ⊢
    dsimp only at h4 hfilt ⊢
    have : (hurwitzNorm ⟨s, x, y, z, hfilt.left, hfilt.right.left, hfilt.right.right.left⟩ : ℤ) =
        (n : ℤ) := by linarith only [h4, hfilt.right.right.right]
    exact_mod_cast this
  · intro hn
    have h4 := four_mul_hurwitzNorm q
    rw [hn] at h4
    have hbd : ∀ t : ℤ, t ^ 2 ≤ 4 * (n : ℤ) →
        -(Nat.sqrt (4 * n) : ℤ) ≤ t ∧ t ≤ (Nat.sqrt (4 * n) : ℤ) := by
      intro t ht
      have htN : t.natAbs ^ 2 ≤ 4 * n := by
        rw [← Int.natAbs_sq t] at ht
        exact_mod_cast ht
      have hsq : t.natAbs ≤ Nat.sqrt (4 * n) := Nat.le_sqrt.mpr (by simpa only [sq] using htN)
      omega
    have h1 := hbd q.s (by nlinarith only [h4, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z])
    have h2 := hbd q.x (by nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.y, sq_nonneg q.z])
    have h3 := hbd q.y (by nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.z])
    have h4b := hbd q.z (by nlinarith only [h4, sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y])
    have ht : ((q.s, q.x), (q.y, q.z)) ∈
        ((Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ) ×ˢ
          Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ)) ×ˢ
         (Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ) ×ˢ
          Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ))).filter fun t =>
          t.fst.fst % 2 = t.fst.snd % 2 ∧ t.fst.fst % 2 = t.snd.fst % 2 ∧
          t.fst.fst % 2 = t.snd.snd % 2 ∧
          t.fst.fst ^ 2 + t.fst.snd ^ 2 + t.snd.fst ^ 2 + t.snd.snd ^ 2 = 4 * (n : ℤ) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4b⟩⟩, q.hx, q.hy, q.hz, h4.symm⟩
    exact ⟨((q.s, q.x), (q.y, q.z)), ht, hurwitzQuat_ext rfl rfl rfl rfl⟩

private theorem card_hurwitzNormSet_one : (hurwitzNormSet 1).card = 24 := by
  have heq : hurwitzNormSet 1 = hurwitzUnits := by
    ext q
    rw [mem_hurwitzNormSet_iff, card_hurwitzUnits_and_mem.right]
  rw [heq, card_hurwitzUnits_and_mem.left]

private theorem card_lipschitz_eq_fourSquareCount (n : ℕ) :
    ((hurwitzNormSet n).filter fun q => q.s % 2 = 0).card = fourSquareCount n := by
  unfold fourSquareCount
  symm
  refine Finset.card_bij (fun t _ =>
    ⟨2 * t.fst, 2 * t.snd.fst, 2 * t.snd.snd.fst, 2 * t.snd.snd.snd,
      by omega, by omega, by omega⟩) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ ht
    rw [mem_fourSquareReps_iff] at ht
    dsimp only at ht
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff]
    refine ⟨?_, by dsimp only; omega⟩
    have h4 := four_mul_hurwitzNorm
      ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩
    dsimp only at h4
    have : 4 * (hurwitzNorm ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩ : ℤ) =
        4 * (n : ℤ) := by linarith only [h4, ht]
    have hZ : (hurwitzNorm ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega⟩ : ℤ) =
        (n : ℤ) := by linarith only [this]
    exact_mod_cast hZ
  · intro t₁ _ t₂ _ heq
    have hs : 2 * t₁.fst = 2 * t₂.fst := congrArg HurwitzQuat.s heq
    have hx : 2 * t₁.snd.fst = 2 * t₂.snd.fst := congrArg HurwitzQuat.x heq
    have hy : 2 * t₁.snd.snd.fst = 2 * t₂.snd.snd.fst := congrArg HurwitzQuat.y heq
    have hz : 2 * t₁.snd.snd.snd = 2 * t₂.snd.snd.snd := congrArg HurwitzQuat.z heq
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · intro q hq
    rw [Finset.mem_filter, mem_hurwitzNormSet_iff] at hq
    obtain ⟨hn, hev⟩ := hq
    have h4 := four_mul_hurwitzNorm q
    rw [hn] at h4
    have hxs : q.x % 2 = 0 := by have := q.hx; omega
    have hys : q.y % 2 = 0 := by have := q.hy; omega
    have hzs : q.z % 2 = 0 := by have := q.hz; omega
    refine ⟨(q.s / 2, q.x / 2, q.y / 2, q.z / 2), ?_, ?_⟩
    · rw [mem_fourSquareReps_iff]
      dsimp only
      have hs : 2 * (q.s / 2) = q.s := by omega
      have hx : 2 * (q.x / 2) = q.x := by omega
      have hy : 2 * (q.y / 2) = q.y := by omega
      have hz : 2 * (q.z / 2) = q.z := by omega
      have h4' : 4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2) =
          4 * (n : ℤ) := by
        calc
          4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2)
            = (2 * (q.s / 2)) ^ 2 + (2 * (q.x / 2)) ^ 2 +
              (2 * (q.y / 2)) ^ 2 + (2 * (q.z / 2)) ^ 2 := by ring
          _ = q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by rw [hs, hx, hy, hz]
          _ = 4 * (n : ℤ) := h4.symm
      linarith only [h4']
    · exact hurwitzQuat_ext (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega)

private theorem hurwitz_unit_mul_mem {u v : HurwitzQuat} (hu : u ∈ hurwitzUnits)
    (hv : v ∈ hurwitzUnits) : u * v ∈ hurwitzUnits := by
  rw [card_hurwitzUnits_and_mem.right] at hu hv ⊢
  rw [hurwitzNorm_mul, hu, hv, mul_one]

private theorem hurwitz_unit_conj_mem {u : HurwitzQuat} (hu : u ∈ hurwitzUnits) :
    hurwitzConj u ∈ hurwitzUnits := by
  rw [card_hurwitzUnits_and_mem.right] at hu ⊢
  rw [hurwitzNorm_conj, hu]

private theorem hurwitz_lipschitz_coords {q : HurwitzQuat} (hev : q.s % 2 = 0) :
    ∃ a b c d : ℤ, q.s = 2 * a ∧ q.x = 2 * b ∧ q.y = 2 * c ∧ q.z = 2 * d ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (hurwitzNorm q : ℤ) := by
  have h4 := four_mul_hurwitzNorm q
  refine ⟨q.s / 2, q.x / 2, q.y / 2, q.z / 2,
    by omega, by have := q.hx; omega, by have := q.hy; omega, by have := q.hz; omega, ?_⟩
  have hs : q.s = 2 * (q.s / 2) := by omega
  have hx : q.x = 2 * (q.x / 2) := by have := q.hx; omega
  have hy : q.y = 2 * (q.y / 2) := by have := q.hy; omega
  have hz : q.z = 2 * (q.z / 2) := by have := q.hz; omega
  have hmul : 4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2) =
      4 * (hurwitzNorm q : ℤ) := by
    calc
      4 * ((q.s / 2) ^ 2 + (q.x / 2) ^ 2 + (q.y / 2) ^ 2 + (q.z / 2) ^ 2)
        = (2 * (q.s / 2)) ^ 2 + (2 * (q.x / 2)) ^ 2 +
          (2 * (q.y / 2)) ^ 2 + (2 * (q.z / 2)) ^ 2 := by ring
      _ = q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by rw [← hs, ← hx, ← hy, ← hz]
      _ = 4 * (hurwitzNorm q : ℤ) := h4.symm
  linarith only [hmul]

private theorem card_units_making_lipschitz_of_odd {u : ℕ} (hu : Odd u) {q : HurwitzQuat}
    (hq : hurwitzNorm q = u) :
    (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card = 8 := by
  have hlip_case : ∀ p : HurwitzQuat, hurwitzNorm p = u → p.s % 2 = 0 →
      (hurwitzUnits.filter fun v => (p * v).s % 2 = 0).card = 8 := by
    intro p hp hp_ev
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_sq⟩ := hurwitz_lipschitz_coords hp_ev
    rw [hp] at hsum_sq
    have hsum_odd : (a + b + c + d) % 2 = 1 := by
      have hu_odd : (u : ℤ) % 2 = 1 := by
        rcases hu with ⟨k, rfl⟩
        push_cast; omega
      have h1 := Int.sq_emod_two a; have h2 := Int.sq_emod_two b
      have h3 := Int.sq_emod_two c; have h4 := Int.sq_emod_two d
      omega
    have hfilt_eq : (hurwitzUnits.filter fun v => (p * v).s % 2 = 0) =
        hurwitzUnits.filter fun v => v.s % 2 = 0 := by
      ext v
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hmul_s := (two_mul_hurwitzMul p v).left
      rw [ha, hb, hc, hd] at hmul_s
      have hpv : (p * v).s = a * v.s - b * v.x - c * v.y - d * v.z := by linarith only [hmul_s]
      rw [hpv]
      have hv_par : v.s % 2 = 0 ∨ v.s % 2 = 1 := by omega
      rcases hv_par with hv0 | hv1
      · obtain ⟨vs, hvs⟩ : ∃ vs, v.s = 2 * vs := ⟨v.s / 2, by omega⟩
        obtain ⟨vx, hvx⟩ : ∃ vx, v.x = 2 * vx := ⟨v.x / 2, by have := v.hx; omega⟩
        obtain ⟨vy, hvy⟩ : ∃ vy, v.y = 2 * vy := ⟨v.y / 2, by have := v.hy; omega⟩
        obtain ⟨vz, hvz⟩ : ∃ vz, v.z = 2 * vz := ⟨v.z / 2, by have := v.hz; omega⟩
        have : a * v.s - b * v.x - c * v.y - d * v.z =
            2 * (a * vs - b * vx - c * vy - d * vz) := by rw [hvs, hvx, hvy, hvz]; ring
        omega
      · obtain ⟨vs, hvs⟩ : ∃ vs, v.s = 2 * vs + 1 := ⟨v.s / 2, by omega⟩
        obtain ⟨vx, hvx⟩ : ∃ vx, v.x = 2 * vx + 1 := ⟨v.x / 2, by have := v.hx; omega⟩
        obtain ⟨vy, hvy⟩ : ∃ vy, v.y = 2 * vy + 1 := ⟨v.y / 2, by have := v.hy; omega⟩
        obtain ⟨vz, hvz⟩ : ∃ vz, v.z = 2 * vz + 1 := ⟨v.z / 2, by have := v.hz; omega⟩
        have : a * v.s - b * v.x - c * v.y - d * v.z =
            2 * (a * vs - b * vx - c * vy - d * vz - b - c - d) + (a + b + c + d) := by
          rw [hvs, hvx, hvy, hvz]; ring
        omega
    rw [hfilt_eq]
    decide
  by_cases hq_ev : q.s % 2 = 0
  · exact hlip_case q hq hq_ev
  · have hq_odd : q.s % 2 = 1 := by omega
    set ex : ℤ := if q.x % 4 = q.s % 4 then 1 else -1
    set ey : ℤ := if q.y % 4 = q.s % 4 then 1 else -1
    set ez : ℤ := if q.z % 4 = q.s % 4 then 1 else -1
    have hex_par : ex % 2 = 1 := by dsimp only [ex]; split_ifs <;> decide
    have hey_par : ey % 2 = 1 := by dsimp only [ey]; split_ifs <;> decide
    have hez_par : ez % 2 = 1 := by dsimp only [ez]; split_ifs <;> decide
    set w0 : HurwitzQuat := ⟨1, ex, ey, ez, by omega, by omega, by omega⟩
    set w : HurwitzQuat := hurwitzConj w0
    have hw_norm : hurwitzNorm w = 1 := by
      rw [hurwitzNorm_conj]
      have h4 := four_mul_hurwitzNorm w0
      have hex2 : ex ^ 2 = 1 := by dsimp only [ex]; split_ifs <;> norm_num
      have hey2 : ey ^ 2 = 1 := by dsimp only [ey]; split_ifs <;> norm_num
      have hez2 : ez ^ 2 = 1 := by dsimp only [ez]; split_ifs <;> norm_num
      dsimp only [w0] at h4
      have : (hurwitzNorm w0 : ℤ) = 1 := by linarith only [h4, hex2, hey2, hez2]
      exact_mod_cast this
    have hw_mem : w ∈ hurwitzUnits := card_hurwitzUnits_and_mem.right w |>.mpr hw_norm
    have hqw_ev : (q * w).s % 2 = 0 := by
      have hs := (two_mul_hurwitzMul q w).left
      dsimp only [w, hurwitzConj, w0] at hs
      have hmod4 : ∀ t : ℤ, t % 2 = 1 →
          (t * (if t % 4 = q.s % 4 then (1 : ℤ) else -1)) % 4 = q.s % 4 := fun t ht => by
        split_ifs with h4
        · rw [mul_one]; exact h4
        · have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
          have hqs4 : q.s % 4 = 1 ∨ q.s % 4 = 3 := by omega
          omega
      have hx4 : (q.x * ex) % 4 = q.s % 4 := hmod4 q.x (by have := q.hx; omega)
      have hy4 : (q.y * ey) % 4 = q.s % 4 := hmod4 q.y (by have := q.hy; omega)
      have hz4 : (q.z * ez) % 4 = q.s % 4 := hmod4 q.z (by have := q.hz; omega)
      have hsum : 2 * (q * w).s = q.s + q.x * ex + q.y * ey + q.z * ez := by
        dsimp only [w, hurwitzConj, w0]
        linarith only [hs]
      omega
    have hqw_norm : hurwitzNorm (q * w) = u := by rw [hurwitzNorm_mul, hq, hw_norm, mul_one]
    have hbij : (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card =
        (hurwitzUnits.filter fun v => ((q * w) * v).s % 2 = 0).card := by
      symm
      refine Finset.card_bij (fun v _ => w * v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hurwitz_unit_mul_mem hw_mem hv.left, ?_⟩
        rw [← mul_assoc]
        exact hv.right
      · intro v₁ _ v₂ _ heq
        have hw_ne : w ≠ 0 := fun h0 => by
          rw [h0] at hw_norm
          have : hurwitzNorm 0 = 0 := (hurwitzNorm_eq_zero_iff 0).mpr rfl
          omega
        exact hurwitz_mul_left_cancel hw_ne heq
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨hurwitzConj w * v, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨hurwitz_unit_mul_mem (hurwitz_unit_conj_mem hw_mem) hv.left, ?_⟩
          have hmul : (q * w) * (hurwitzConj w * v) = q * v := by
            calc
              (q * w) * (hurwitzConj w * v) = q * ((w * hurwitzConj w) * v) := by
                rw [mul_assoc, mul_assoc]
              _ = q * ((1 : ℕ) * v) := by rw [hurwitz_mul_conj, hw_norm]
              _ = q * v := by rw [Nat.cast_one, one_mul]
          rw [hmul]
          exact hv.right
        · calc
            w * (hurwitzConj w * v) = (w * hurwitzConj w) * v := (mul_assoc _ _ _).symm
            _ = ((1 : ℕ) : HurwitzQuat) * v := by rw [hurwitz_mul_conj, hw_norm]
            _ = v := by rw [Nat.cast_one, one_mul]
    rw [hbij]
    exact hlip_case (q * w) hqw_norm hqw_ev

private theorem card_hurwitzNormSet_odd_eq_three_mul {u : ℕ} (hu : Odd u) :
    (hurwitzNormSet u).card = 3 * fourSquareCount u := by
  set P : Finset (HurwitzQuat × HurwitzQuat) :=
    (hurwitzNormSet u ×ˢ hurwitzUnits).filter fun p => (p.fst * p.snd).s % 2 = 0
  have hway1 : P.card = 24 * fourSquareCount u := by
    have hbij : P.card =
        (((hurwitzNormSet u).filter fun q => q.s % 2 = 0) ×ˢ hurwitzUnits).card := by
      refine Finset.card_bij (fun p _ => (p.fst * p.snd, p.snd)) ?_ ?_ ?_
      · intro p hp
        dsimp only [P] at hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_product, Finset.mem_filter, mem_hurwitzNormSet_iff]
        have hq : hurwitzNorm p.fst = u := mem_hurwitzNormSet_iff.mp hp.left.left
        have hv : hurwitzNorm p.snd = 1 := card_hurwitzUnits_and_mem.right p.snd |>.mp hp.left.right
        exact ⟨⟨by rw [hurwitzNorm_mul, hq, hv, mul_one], hp.right⟩, hp.left.right⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only [P] at hp₁
        rw [Finset.mem_filter, Finset.mem_product] at hp₁
        rcases Prod.mk.inj heq with ⟨hmul_eq, hv_eq⟩
        rw [← hv_eq] at hmul_eq
        have hv_ne : p₁.snd ≠ 0 := fun h0 => by
          have h1 := card_hurwitzUnits_and_mem.right p₁.snd |>.mp hp₁.left.right
          rw [h0, (hurwitzNorm_eq_zero_iff 0).mpr rfl] at h1
          omega
        exact Prod.ext (hurwitz_mul_right_cancel hv_ne hmul_eq) hv_eq
      · intro r hr
        rw [Finset.mem_product, Finset.mem_filter, mem_hurwitzNormSet_iff] at hr
        have hv_norm : hurwitzNorm r.snd = 1 := card_hurwitzUnits_and_mem.right r.snd |>.mp hr.right
        refine ⟨(r.fst * hurwitzConj r.snd, r.snd), ?_, ?_⟩
        · dsimp only [P]
          rw [Finset.mem_filter, Finset.mem_product, mem_hurwitzNormSet_iff]
          have hmul : (r.fst * hurwitzConj r.snd) * r.snd = r.fst := by
            rw [mul_assoc, hurwitz_conj_mul, hv_norm, Nat.cast_one, mul_one]
          refine ⟨⟨by rw [hurwitzNorm_mul, hurwitzNorm_conj, hr.left.left, hv_norm, mul_one],
            hr.right⟩, ?_⟩
          rw [hmul]
          exact hr.left.right
        · apply Prod.ext
          · dsimp only
            rw [mul_assoc, hurwitz_conj_mul, hv_norm, Nat.cast_one, mul_one]
          · rfl
    rw [hbij, Finset.card_product, card_lipschitz_eq_fourSquareCount,
      card_hurwitzUnits_and_mem.left, mul_comm]
  have hway2 : P.card = 8 * (hurwitzNormSet u).card := by
    have hsum : P.card = ∑ q ∈ hurwitzNormSet u,
        (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card := by
      have hbi : P = (hurwitzNormSet u).biUnion fun q =>
          (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).image fun v => (q, v) := by
        ext ⟨q, v⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hq, hv⟩, hmul⟩
          exact ⟨q, hq, v, ⟨hv, hmul⟩, rfl⟩
        · rintro ⟨q', hq', v', ⟨hv', hmul'⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨hq', hv'⟩, hmul'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun v₁ v₂ h =>
          congrArg Prod.snd h
      · intro q₁ _ q₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, h2⟩
        exact hne (congrArg Prod.fst h2).symm
    rw [hsum]
    have hconst : ∑ q ∈ hurwitzNormSet u,
        (hurwitzUnits.filter fun v => (q * v).s % 2 = 0).card =
        ∑ _q ∈ hurwitzNormSet u, 8 :=
      Finset.sum_congr rfl fun q hq =>
        card_units_making_lipschitz_of_odd hu (mem_hurwitzNormSet_iff.mp hq)
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private theorem fourSquareCount_two_mul_eq_card_hurwitzNormSet (m : ℕ) :
    fourSquareCount (2 * m) = (hurwitzNormSet (2 * m)).card := by
  rw [← card_lipschitz_eq_fourSquareCount (2 * m)]
  congr 1
  ext q
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hq
  have hn := mem_hurwitzNormSet_iff.mp hq
  have h4 := four_mul_hurwitzNorm q
  rw [hn] at h4
  by_contra hne
  have hodd : q.s % 2 = 1 := by omega
  have hsq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := fun t ht => by
    obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    have hpar : (k * (k + 1)) % 2 = 0 := by
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h0 | h1
      · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
        have : k * (k + 1) = 2 * (j * (2 * j + 1)) := by rw [hj]; ring
        omega
      · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
        have : k * (k + 1) = 2 * ((2 * j + 1) * (j + 1)) := by rw [hj]; ring
        omega
    have ht2 : t ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
    omega
  have h1 := hsq8 q.s hodd
  have h2 := hsq8 q.x (by have := q.hx; omega)
  have h3 := hsq8 q.y (by have := q.hy; omega)
  have h4' := hsq8 q.z (by have := q.hz; omega)
  have h8m : (4 * ((2 * m : ℕ) : ℤ)) % 8 = 0 := by push_cast; omega
  omega

private theorem card_hurwitzNormSet_two_mul (m : ℕ) :
    (hurwitzNormSet (2 * m)).card = (hurwitzNormSet m).card := by
  set pi2 : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
  have hpi2_norm : hurwitzNorm pi2 = 2 := by decide
  have hpi2_ne : pi2 ≠ 0 := fun h0 => by
    rw [h0, (hurwitzNorm_eq_zero_iff 0).mpr rfl] at hpi2_norm
    omega
  symm
  refine Finset.card_bij (fun q _ => q * pi2) ?_ ?_ ?_
  · intro q hq
    rw [mem_hurwitzNormSet_iff] at hq ⊢
    rw [hurwitzNorm_mul, hq, hpi2_norm, mul_comm]
  · intro q₁ _ q₂ _ heq
    exact hurwitz_mul_right_cancel hpi2_ne heq
  · intro q' hq'
    have hq'_ev : q'.s % 2 = 0 := by
      have hcard := fourSquareCount_two_mul_eq_card_hurwitzNormSet m
      rw [← card_lipschitz_eq_fourSquareCount (2 * m)] at hcard
      have hsub : (hurwitzNormSet (2 * m)).filter (fun q => q.s % 2 = 0) ⊆
          hurwitzNormSet (2 * m) := Finset.filter_subset _ _
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      rw [← heq, Finset.mem_filter] at hq'
      exact hq'.right
    have hn' := mem_hurwitzNormSet_iff.mp hq'
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum_sq⟩ := hurwitz_lipschitz_coords hq'_ev
    rw [hn'] at hsum_sq
    have hsq_even : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 2 = 0 := by
      have : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * (m : ℤ) := by push_cast at hsum_sq; exact hsum_sq
      omega
    have hpar_abcd : (a + b + c + d) % 2 = 0 := by
      have h1 := Int.sq_emod_two a; have h2 := Int.sq_emod_two b
      have h3 := Int.sq_emod_two c; have h4 := Int.sq_emod_two d
      omega
    set q : HurwitzQuat := ⟨a + b, b - a, c - d, c + d,
      by omega, by omega, by omega⟩
    have hmul : q * pi2 = q' := by
      obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q pi2
      dsimp only [q, pi2] at hs hx hy hz
      exact hurwitzQuat_ext (by linarith only [hs, ha]) (by linarith only [hx, hb])
        (by linarith only [hy, hc]) (by linarith only [hz, hd])
    have hq_norm : hurwitzNorm q = m := by
      have h2 := hurwitzNorm_mul q pi2
      rw [hmul, hn', hpi2_norm] at h2
      omega
    exact ⟨q, mem_hurwitzNormSet_iff.mpr hq_norm, hmul⟩

private theorem card_hurwitzNormSet_two_pow_mul (k u : ℕ) :
    (hurwitzNormSet (2 ^ k * u)).card = (hurwitzNormSet u).card := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    have h1 : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by ring
    rw [h1, card_hurwitzNormSet_two_mul _, ih]

private structure Mat2 (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  d : ZMod p
  deriving DecidableEq

private def mat2Mul {p : ℕ} (M N : Mat2 p) : Mat2 p :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

private def mat2Det {p : ℕ} (M : Mat2 p) : ZMod p :=
  M.a * M.d - M.b * M.c

private def mat2MulVec {p : ℕ} (M : Mat2 p) (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (M.a * v.fst + M.b * v.snd, M.c * v.fst + M.d * v.snd)

private theorem mat2MulVec_mul {p : ℕ} (M N : Mat2 p) (v : ZMod p × ZMod p) :
    mat2MulVec (mat2Mul M N) v = mat2MulVec M (mat2MulVec N v) := by
  dsimp only [mat2MulVec, mat2Mul]
  exact Prod.ext (by ring) (by ring)

private theorem exists_sq_add_sq_eq_neg_one_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ ca cb : ZMod p, ca ^ 2 + cb ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  set m : ℕ := (p + 1) / 2
  set S₁ : Finset (ZMod p) := (Finset.range m).image (fun k : ℕ => (k : ZMod p) ^ 2)
  set S₂ : Finset (ZMod p) := (Finset.range m).image (fun k : ℕ => -1 - (k : ZMod p) ^ 2)
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p) ^ 2) (Finset.range m) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hfac : ((k₁ : ZMod p) - (k₂ : ZMod p)) * ((k₁ : ZMod p) + (k₂ : ZMod p)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := sub_eq_zero.mp hsub
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    · have hcast : ((k₁ + k₂ : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
      have hdvd : p ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) p).mp hcast
      have hlt : k₁ + k₂ < p := by omega
      have h0 : k₁ + k₂ = 0 := by
        rcases Nat.eq_zero_or_pos (k₁ + k₂) with h0 | hpos
        · exact h0
        · exact absurd hdvd (Nat.not_dvd_of_pos_of_lt hpos hlt)
      omega
  have hcard1 : S₁.card = m := Finset.card_image_of_injOn hinj |>.trans (Finset.card_range m)
  have hinj2 : Set.InjOn (fun k : ℕ => -1 - (k : ZMod p) ^ 2) (Finset.range m) := by
    intro k₁ hk₁ k₂ hk₂ heq
    apply hinj hk₁ hk₂
    linear_combination -heq
  have hcard2 : S₂.card = m := Finset.card_image_of_injOn hinj2 |>.trans (Finset.card_range m)
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hcard_u : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card, hcard_u, hcard1, hcard2] at hle
    omega
  obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnot_disj
  rcases Finset.mem_image.mp hx1 with ⟨k₁, _, hk₁⟩
  rcases Finset.mem_image.mp hx2 with ⟨k₂, _, hk₂⟩
  refine ⟨(k₁ : ZMod p), (k₂ : ZMod p), ?_⟩
  linear_combination hk₁ - hk₂

private def hurwitzPhi {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) : Mat2 p :=
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  ⟨inv2 * ((q.s : ZMod p) + (q.x : ZMod p) * ca + (q.z : ZMod p) * cb),
   inv2 * ((q.x : ZMod p) * cb - (q.y : ZMod p) - (q.z : ZMod p) * ca),
   inv2 * ((q.x : ZMod p) * cb + (q.y : ZMod p) - (q.z : ZMod p) * ca),
   inv2 * ((q.s : ZMod p) - (q.x : ZMod p) * ca - (q.z : ZMod p) * cb)⟩

private theorem hurwitzPhi_add {p : ℕ} (ca cb : ZMod p) (q₁ q₂ : HurwitzQuat) :
    (hurwitzPhi ca cb (q₁ + q₂)).a = (hurwitzPhi ca cb q₁).a + (hurwitzPhi ca cb q₂).a ∧
    (hurwitzPhi ca cb (q₁ + q₂)).b = (hurwitzPhi ca cb q₁).b + (hurwitzPhi ca cb q₂).b ∧
    (hurwitzPhi ca cb (q₁ + q₂)).c = (hurwitzPhi ca cb q₁).c + (hurwitzPhi ca cb q₂).c ∧
    (hurwitzPhi ca cb (q₁ + q₂)).d = (hurwitzPhi ca cb q₁).d + (hurwitzPhi ca cb q₂).d := by
  have hs := hurwitzQuat_ring_spec q₁ q₂
  dsimp only [hurwitzPhi]
  rw [hs.right.right.right.right.right.right.right.right.left,
      hs.right.right.right.right.right.right.right.right.right.left,
      hs.right.right.right.right.right.right.right.right.right.right.left,
      hs.right.right.right.right.right.right.right.right.right.right.right.left]
  push_cast
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem hurwitzPhi_neg {p : ℕ} (ca cb : ZMod p) (q : HurwitzQuat) :
    (hurwitzPhi ca cb (-q)).a = -(hurwitzPhi ca cb q).a ∧
    (hurwitzPhi ca cb (-q)).b = -(hurwitzPhi ca cb q).b ∧
    (hurwitzPhi ca cb (-q)).c = -(hurwitzPhi ca cb q).c ∧
    (hurwitzPhi ca cb (-q)).d = -(hurwitzPhi ca cb q).d := by
  dsimp only [hurwitzPhi]
  change (2 : ZMod p)⁻¹ * ((-q.s : ℤ) + (-q.x : ℤ) * ca + (-q.z : ℤ) * cb) = _ ∧
    (2 : ZMod p)⁻¹ * ((-q.x : ℤ) * cb - (-q.y : ℤ) - (-q.z : ℤ) * ca) = _ ∧
    (2 : ZMod p)⁻¹ * ((-q.x : ℤ) * cb + (-q.y : ℤ) - (-q.z : ℤ) * ca) = _ ∧
    (2 : ZMod p)⁻¹ * ((-q.s : ℤ) - (-q.x : ℤ) * ca - (-q.z : ℤ) * cb) = _
  push_cast
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem hurwitzPhi_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p}
    (hcab : ca ^ 2 + cb ^ 2 = -1) (q₁ q₂ : HurwitzQuat) :
    hurwitzPhi ca cb (q₁ * q₂) = mat2Mul (hurwitzPhi ca cb q₁) (hurwitzPhi ca cb q₂) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne := zmod_two_ne_zero hp hp2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q₁ q₂
  have hcast_eq : ∀ {lhs rhs : ℤ}, lhs = rhs → (lhs : ZMod p) = (rhs : ZMod p) :=
    fun h => congrArg (Int.cast : ℤ → ZMod p) h
  have hsZ := hcast_eq hs; push_cast at hsZ
  have hxZ := hcast_eq hx; push_cast at hxZ
  have hyZ := hcast_eq hy; push_cast at hyZ
  have hzZ := hcast_eq hz; push_cast at hzZ
  have h4inv : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
    calc
      (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [h2inv, one_pow]
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2_ne h2_ne
  dsimp only [hurwitzPhi, mat2Mul]
  congr 1
  · apply mul_left_cancel₀ h4_ne
    linear_combination (hsZ + ca * hxZ + cb * hzZ) +
      (2 * ((q₁ * q₂).s : ZMod p) + 2 * ((q₁ * q₂).x : ZMod p) * ca +
        2 * ((q₁ * q₂).z : ZMod p) * cb) * h2inv -
      (((q₁.s : ZMod p) + (q₁.x : ZMod p) * ca + (q₁.z : ZMod p) * cb) *
        ((q₂.s : ZMod p) + (q₂.x : ZMod p) * ca + (q₂.z : ZMod p) * cb) +
       ((q₁.x : ZMod p) * cb - (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.x : ZMod p) * cb + (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca)) * h4inv -
      ((q₁.x : ZMod p) * (q₂.x : ZMod p) + (q₁.z : ZMod p) * (q₂.z : ZMod p)) * hcab
  · apply mul_left_cancel₀ h4_ne
    linear_combination (cb * hxZ - hyZ - ca * hzZ) +
      (2 * ((q₁ * q₂).x : ZMod p) * cb - 2 * ((q₁ * q₂).y : ZMod p) -
        2 * ((q₁ * q₂).z : ZMod p) * ca) * h2inv -
      (((q₁.s : ZMod p) + (q₁.x : ZMod p) * ca + (q₁.z : ZMod p) * cb) *
        ((q₂.x : ZMod p) * cb - (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca) +
       ((q₁.x : ZMod p) * cb - (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.s : ZMod p) - (q₂.x : ZMod p) * ca - (q₂.z : ZMod p) * cb)) * h4inv +
      ((q₁.x : ZMod p) * (q₂.z : ZMod p) - (q₁.z : ZMod p) * (q₂.x : ZMod p)) * hcab
  · apply mul_left_cancel₀ h4_ne
    linear_combination (cb * hxZ + hyZ - ca * hzZ) +
      (2 * ((q₁ * q₂).x : ZMod p) * cb + 2 * ((q₁ * q₂).y : ZMod p) -
        2 * ((q₁ * q₂).z : ZMod p) * ca) * h2inv -
      (((q₁.x : ZMod p) * cb + (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.s : ZMod p) + (q₂.x : ZMod p) * ca + (q₂.z : ZMod p) * cb) +
       ((q₁.s : ZMod p) - (q₁.x : ZMod p) * ca - (q₁.z : ZMod p) * cb) *
        ((q₂.x : ZMod p) * cb + (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca)) * h4inv -
      ((q₁.x : ZMod p) * (q₂.z : ZMod p) - (q₁.z : ZMod p) * (q₂.x : ZMod p)) * hcab
  · apply mul_left_cancel₀ h4_ne
    linear_combination (hsZ - ca * hxZ - cb * hzZ) +
      (2 * ((q₁ * q₂).s : ZMod p) - 2 * ((q₁ * q₂).x : ZMod p) * ca -
        2 * ((q₁ * q₂).z : ZMod p) * cb) * h2inv -
      (((q₁.x : ZMod p) * cb + (q₁.y : ZMod p) - (q₁.z : ZMod p) * ca) *
        ((q₂.x : ZMod p) * cb - (q₂.y : ZMod p) - (q₂.z : ZMod p) * ca) +
       ((q₁.s : ZMod p) - (q₁.x : ZMod p) * ca - (q₁.z : ZMod p) * cb) *
        ((q₂.s : ZMod p) - (q₂.x : ZMod p) * ca - (q₂.z : ZMod p) * cb)) * h4inv -
      ((q₁.x : ZMod p) * (q₂.x : ZMod p) + (q₁.z : ZMod p) * (q₂.z : ZMod p)) * hcab

private theorem hurwitzPhi_det {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p}
    (hcab : ca ^ 2 + cb ^ 2 = -1) (q : HurwitzQuat) :
    mat2Det (hurwitzPhi ca cb q) = (hurwitzNorm q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne := zmod_two_ne_zero hp hp2
  have h4inv : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
    calc
      (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
      _ = 1 := by rw [mul_inv_cancel₀ h2_ne, one_pow]
  have h4 := congrArg (Int.cast : ℤ → ZMod p) (four_mul_hurwitzNorm q)
  push_cast at h4
  dsimp only [mat2Det, hurwitzPhi]
  linear_combination -((2 : ZMod p)⁻¹) ^ 2 * h4 + (hurwitzNorm q : ZMod p) * h4inv -
    ((2 : ZMod p)⁻¹) ^ 2 * ((q.x : ZMod p) ^ 2 + (q.z : ZMod p) ^ 2) * hcab

private theorem hurwitzPhi_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p}
    (hcab : ca ^ 2 + cb ^ 2 = -1) (q : HurwitzQuat) :
    hurwitzPhi ca cb q = ⟨0, 0, 0, 0⟩ ↔ ∃ r : HurwitzQuat, q = (p : HurwitzQuat) * r := by
  have : Fact p.Prime := ⟨hp⟩
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (zmod_two_ne_zero hp hp2)
  constructor
  · intro h0
    have ha : (hurwitzPhi ca cb q).a = 0 := congrArg Mat2.a h0
    have hb : (hurwitzPhi ca cb q).b = 0 := congrArg Mat2.b h0
    have hc : (hurwitzPhi ca cb q).c = 0 := congrArg Mat2.c h0
    have hd : (hurwitzPhi ca cb q).d = 0 := congrArg Mat2.d h0
    dsimp only [hurwitzPhi] at ha hb hc hd
    have hqs : (q.s : ZMod p) = 0 := by linear_combination ha + hd - (q.s : ZMod p) * h2inv
    have hqy : (q.y : ZMod p) = 0 := by linear_combination hc - hb - (q.y : ZMod p) * h2inv
    have h1 : (q.x : ZMod p) * ca + (q.z : ZMod p) * cb = 0 := by
      linear_combination ha - hd - ((q.x : ZMod p) * ca + (q.z : ZMod p) * cb) * h2inv
    have h2 : (q.x : ZMod p) * cb - (q.z : ZMod p) * ca = 0 := by
      linear_combination hb + hc - ((q.x : ZMod p) * cb - (q.z : ZMod p) * ca) * h2inv
    have hqx : (q.x : ZMod p) = 0 := by
      linear_combination -ca * h1 - cb * h2 + (q.x : ZMod p) * hcab
    have hqz : (q.z : ZMod p) = 0 := by
      linear_combination -cb * h1 + ca * h2 + (q.z : ZMod p) * hcab
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.s p).mp hqs with ⟨rs, hrs⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.x p).mp hqx with ⟨rx, hrx⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.y p).mp hqy with ⟨ry, hry⟩
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q.z p).mp hqz with ⟨rz, hrz⟩
    have hp_odd : (p : ℤ) % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact_mod_cast h
    have hpar_eq : ∀ t : ℤ, ((p : ℤ) * t) % 2 = t % 2 := fun t => by
      obtain ⟨k, hk⟩ : ∃ k, (p : ℤ) = 2 * k + 1 := ⟨(p : ℤ) / 2, by omega⟩
      have : (p : ℤ) * t = 2 * (k * t) + t := by rw [hk]; ring
      omega
    have hr_hx : rs % 2 = rx % 2 := by
      rw [← hpar_eq rs, ← hpar_eq rx, ← hrs, ← hrx]; exact q.hx
    have hr_hy : rs % 2 = ry % 2 := by
      rw [← hpar_eq rs, ← hpar_eq ry, ← hrs, ← hry]; exact q.hy
    have hr_hz : rs % 2 = rz % 2 := by
      rw [← hpar_eq rs, ← hpar_eq rz, ← hrs, ← hrz]; exact q.hz
    refine ⟨⟨rs, rx, ry, rz, hr_hx, hr_hy, hr_hz⟩, ?_⟩
    obtain ⟨ms, mx, my, mz⟩ := hurwitz_natCast_mul_coords p ⟨rs, rx, ry, rz, hr_hx, hr_hy, hr_hz⟩
    exact hurwitzQuat_ext (by linarith only [hrs, ms]) (by linarith only [hrx, mx])
      (by linarith only [hry, my]) (by linarith only [hrz, mz])
  · rintro ⟨r, rfl⟩
    obtain ⟨ms, mx, my, mz⟩ := hurwitz_natCast_mul_coords p r
    dsimp only [hurwitzPhi]
    rw [ms, mx, my, mz]
    push_cast
    rw [ZMod.natCast_self]
    congr 1 <;> ring

private theorem hurwitzPhi_surj {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ca cb : ZMod p}
    (hcab : ca ^ 2 + cb ^ 2 = -1) (M : Mat2 p) :
    ∃ q : HurwitzQuat, hurwitzPhi ca cb q = M := by
  have : Fact p.Prime := ⟨hp⟩
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (zmod_two_ne_zero hp hp2)
  set s₀ : ZMod p := M.a + M.d
  set y₀ : ZMod p := M.c - M.b
  set x₀ : ZMod p := -(ca * (M.a - M.d) + cb * (M.b + M.c))
  set z₀ : ZMod p := -(cb * (M.a - M.d) - ca * (M.b + M.c))
  set q : HurwitzQuat :=
    ⟨2 * (((2 : ZMod p)⁻¹ * s₀).val : ℤ),
     2 * (((2 : ZMod p)⁻¹ * x₀).val : ℤ),
     2 * (((2 : ZMod p)⁻¹ * y₀).val : ℤ),
     2 * (((2 : ZMod p)⁻¹ * z₀).val : ℤ),
     by omega, by omega, by omega⟩
  refine ⟨q, ?_⟩
  have hcast : ∀ t : ZMod p, ((2 * (((2 : ZMod p)⁻¹ * t).val : ℤ) : ℤ) : ZMod p) = t := fun t => by
    push_cast
    rw [ZMod.natCast_zmod_val, ← mul_assoc, h2inv, one_mul]
  dsimp only [hurwitzPhi, q]
  rw [hcast s₀, hcast x₀, hcast y₀, hcast z₀]
  dsimp only [s₀, x₀, y₀, z₀]
  cases M with | mk ma mb mc md =>
  dsimp only
  congr 1
  · linear_combination ma * h2inv - (2 : ZMod p)⁻¹ * (ma - md) * hcab
  · linear_combination mb * h2inv - (2 : ZMod p)⁻¹ * (mb + mc) * hcab
  · linear_combination mc * h2inv - (2 : ZMod p)⁻¹ * (mb + mc) * hcab
  · linear_combination md * h2inv + (2 : ZMod p)⁻¹ * (ma - md) * hcab

private def lineVec {p : ℕ} : Option (ZMod p) → ZMod p × ZMod p
  | none => (1, 0)
  | some t => (t, 1)

private theorem existsUnique_lineVec_kernel {p : ℕ} (hp : p.Prime) {M : Mat2 p}
    (hne : M ≠ ⟨0, 0, 0, 0⟩) (hdet : mat2Det M = 0) :
    ∃! ℓ : Option (ZMod p), mat2MulVec M (lineVec ℓ) = (0, 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hex : ∃ ℓ : Option (ZMod p), mat2MulVec M (lineVec ℓ) = (0, 0) := by
    by_cases hac : M.a = 0 ∧ M.c = 0
    · refine ⟨none, ?_⟩
      dsimp only [mat2MulVec, lineVec]
      rw [hac.left, hac.right]
      exact Prod.ext (by ring) (by ring)
    · have hinv_row : ∀ {u v : ZMod p}, u ≠ 0 → u * (-v * u⁻¹) + v * 1 = 0 :=
        fun {_ v} hu => by linear_combination -v * mul_inv_cancel₀ hu
      by_cases ha : M.a ≠ 0
      · refine ⟨some (-M.b * M.a⁻¹), Prod.ext (hinv_row ha) ?_⟩
        dsimp only [mat2MulVec, lineVec]
        apply mul_left_cancel₀ ha
        have hdet' : M.a * M.d - M.b * M.c = 0 := hdet
        linear_combination hdet' - M.b * M.c * mul_inv_cancel₀ ha
      · have ha0 : M.a = 0 := not_not.mp ha
        have hc : M.c ≠ 0 := fun hc0 => hac ⟨ha0, hc0⟩
        refine ⟨some (-M.d * M.c⁻¹), Prod.ext ?_ (hinv_row hc)⟩
        have hdet' : M.a * M.d - M.b * M.c = 0 := hdet
        rw [ha0, zero_mul, zero_sub, neg_eq_zero] at hdet'
        have hb0 : M.b = 0 := (mul_eq_zero.mp hdet').resolve_right hc
        dsimp only [mat2MulVec, lineVec]
        rw [ha0, hb0]; ring
  obtain ⟨ℓ, hℓ⟩ := hex
  refine ⟨ℓ, hℓ, fun ℓ' hℓ' => ?_⟩
  by_contra hdiff
  cases M with | mk ma mb mc md =>
  have hnone_some : ∀ t : ZMod p,
      mat2MulVec ⟨ma, mb, mc, md⟩ (lineVec none) = (0, 0) →
      mat2MulVec ⟨ma, mb, mc, md⟩ (lineVec (some t)) = (0, 0) →
      (⟨ma, mb, mc, md⟩ : Mat2 p) = ⟨0, 0, 0, 0⟩ := fun t h0 ht => by
    dsimp only [mat2MulVec, lineVec] at h0 ht
    have hma : ma = 0 := by linear_combination congrArg Prod.fst h0
    have hmc : mc = 0 := by linear_combination congrArg Prod.snd h0
    have hmb : mb = 0 := by linear_combination congrArg Prod.fst ht - t * hma
    have hmd : md = 0 := by linear_combination congrArg Prod.snd ht - t * hmc
    rw [hma, hmb, hmc, hmd]
  apply hne
  cases ℓ <;> cases ℓ'
  · exact absurd rfl hdiff
  · rename_i t
    exact hnone_some t hℓ hℓ'
  · rename_i t
    exact hnone_some t hℓ' hℓ
  · rename_i t₁ t₂
    have ht_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr fun heq => hdiff (congrArg some heq.symm)
    dsimp only [mat2MulVec, lineVec] at hℓ hℓ'
    have h1 := congrArg Prod.fst hℓ
    have h2 := congrArg Prod.snd hℓ
    have h3 := congrArg Prod.fst hℓ'
    have h4 := congrArg Prod.snd hℓ'
    have hma : ma = 0 := by
      have : ma * (t₁ - t₂) = 0 := by linear_combination h1 - h3
      exact (mul_eq_zero.mp this).resolve_right ht_ne
    have hmc : mc = 0 := by
      have : mc * (t₁ - t₂) = 0 := by linear_combination h2 - h4
      exact (mul_eq_zero.mp this).resolve_right ht_ne
    have hmb : mb = 0 := by linear_combination h1 - t₁ * hma
    have hmd : md = 0 := by linear_combination h2 - t₁ * hmc
    rw [hma, hmb, hmc, hmd]

private theorem hurwitz_natCast_ne_zero {p : ℕ} (hp : p.Prime) : (p : HurwitzQuat) ≠ 0 :=
  fun h0 => by
    have := congrArg HurwitzQuat.s h0
    change 2 * (p : ℤ) = 0 at this
    have := hp.two_le; omega

private theorem hurwitzNorm_natCast (n : ℕ) : hurwitzNorm (n : HurwitzQuat) = n ^ 2 := by
  have h4 := four_mul_hurwitzNorm (n : HurwitzQuat)
  obtain ⟨ns, nx, ny, nz⟩ := hurwitz_natCast_coords n
  rw [ns, nx, ny, nz] at h4
  have : (hurwitzNorm (n : HurwitzQuat) : ℤ) = (n : ℤ) ^ 2 := by linarith only [h4]
  exact_mod_cast this

private theorem exists_prime_ideal_gen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1) (ℓ : Option (ZMod p)) :
    ∃ π : HurwitzQuat, hurwitzNorm π = p ∧
      ∀ q : HurwitzQuat, mat2MulVec (hurwitzPhi ca cb q) (lineVec ℓ) = (0, 0) ↔
        ∃ r : HurwitzQuat, q = r * π := by
  have : Fact p.Prime := ⟨hp⟩
  set I : HurwitzQuat → Prop := fun q => mat2MulVec (hurwitzPhi ca cb q) (lineVec ℓ) = (0, 0)
  have hI_sub : ∀ a b : HurwitzQuat, I a → I b → I (a - b) := by
    intro a b ha hb
    dsimp only [I] at ha hb ⊢
    rw [sub_eq_add_neg]
    have hadd := hurwitzPhi_add ca cb a (-b)
    have hneg := hurwitzPhi_neg ca cb b
    have ha1 := congrArg Prod.fst ha; have ha2 := congrArg Prod.snd ha
    have hb1 := congrArg Prod.fst hb; have hb2 := congrArg Prod.snd hb
    dsimp only [mat2MulVec] at ha1 ha2 hb1 hb2 ⊢
    rw [hadd.left, hadd.right.left, hadd.right.right.left, hadd.right.right.right,
      hneg.left, hneg.right.left, hneg.right.right.left, hneg.right.right.right]
    exact Prod.ext (by linear_combination ha1 - hb1) (by linear_combination ha2 - hb2)
  have hI_lmul : ∀ r q : HurwitzQuat, I q → I (r * q) := by
    intro r q hq
    dsimp only [I] at hq ⊢
    rw [hurwitzPhi_mul hp hp2 hcab, mat2MulVec_mul, hq]
    dsimp only [mat2MulVec]
    exact Prod.ext (by ring) (by ring)
  have hI_p : I (p : HurwitzQuat) := by
    dsimp only [I]
    have h0 : hurwitzPhi ca cb (p : HurwitzQuat) = ⟨0, 0, 0, 0⟩ :=
      (hurwitzPhi_eq_zero_iff hp hp2 hcab _).mpr ⟨1, (mul_one _).symm⟩
    rw [h0]
    dsimp only [mat2MulVec]
    exact Prod.ext (by ring) (by ring)
  have hp_norm := hurwitzNorm_natCast p
  let _ := Classical.decPred (fun n : ℕ => 1 ≤ n ∧ ∃ q : HurwitzQuat, I q ∧ hurwitzNorm q = n)
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ q : HurwitzQuat, I q ∧ hurwitzNorm q = n :=
    ⟨p ^ 2, by have := hp.two_le; nlinarith, (p : HurwitzQuat), hI_p, hp_norm⟩
  set n₀ : ℕ := Nat.find hex
  obtain ⟨hn₀1, π, hI_π, hπ_norm⟩ := Nat.find_spec hex
  have hπ_ne : π ≠ 0 := fun h0 => by rw [h0] at hπ_norm; change 0 = n₀ at hπ_norm; omega
  have hgen : ∀ q : HurwitzQuat, I q ↔ ∃ r : HurwitzQuat, q = r * π := by
    intro q
    constructor
    · intro hIq
      obtain ⟨r, rem, hdiv, hlt⟩ := hurwitzQuat_left_div q hπ_ne
      have hI_rem : I rem := by
        have hrem_eq : rem = q - r * π := by rw [hdiv, add_sub_cancel_left]
        rw [hrem_eq]
        exact hI_sub q (r * π) hIq (hI_lmul r π hI_π)
      have hrem0 : rem = 0 := by
        by_contra hrem_ne
        have hrem_pos : 1 ≤ hurwitzNorm rem := by
          have : hurwitzNorm rem ≠ 0 := fun h0 => hrem_ne ((hurwitzNorm_eq_zero_iff rem).mp h0)
          omega
        have hmin := Nat.find_min' hex ⟨hrem_pos, rem, hI_rem, rfl⟩
        omega
      rw [hrem0, add_zero] at hdiv
      exact ⟨r, hdiv⟩
    · rintro ⟨r, rfl⟩
      exact hI_lmul r π hI_π
  have hπ_dvd : hurwitzNorm π ∣ p ^ 2 := by
    obtain ⟨r₁, hr₁⟩ := (hgen (p : HurwitzQuat)).mp hI_p
    refine ⟨hurwitzNorm r₁, ?_⟩
    rw [← hp_norm, hr₁, hurwitzNorm_mul, mul_comm]
  have hπ_ne1 : hurwitzNorm π ≠ 1 := by
    intro h1
    have hI_one : I 1 := by
      have : (1 : HurwitzQuat) = hurwitzConj π * π := by
        rw [hurwitz_conj_mul, h1, Nat.cast_one]
      rw [this]
      exact hI_lmul (hurwitzConj π) π hI_π
    have hphi1 : hurwitzPhi ca cb 1 = ⟨1, 0, 0, 1⟩ := by
      have h2inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ (zmod_two_ne_zero hp hp2)
      dsimp only [hurwitzPhi]
      have h1s : ((1 : HurwitzQuat).s : ZMod p) = 2 := by
        rw [(hurwitzQuat_ring_spec 0 0).right.right.right.right.left]; norm_num
      have h1x : ((1 : HurwitzQuat).x : ZMod p) = 0 := by
        rw [(hurwitzQuat_ring_spec 0 0).right.right.right.right.right.left]; norm_num
      have h1y : ((1 : HurwitzQuat).y : ZMod p) = 0 := by
        rw [(hurwitzQuat_ring_spec 0 0).right.right.right.right.right.right.left]; norm_num
      have h1z : ((1 : HurwitzQuat).z : ZMod p) = 0 := by
        rw [(hurwitzQuat_ring_spec 0 0).right.right.right.right.right.right.right.left]; norm_num
      rw [h1s, h1x, h1y, h1z]
      congr 1
      · linear_combination h2inv
      · ring
      · ring
      · linear_combination h2inv
    dsimp only [I] at hI_one
    rw [hphi1] at hI_one
    rcases ℓ with _ | t
    · dsimp only [mat2MulVec, lineVec] at hI_one
      have h10 : (1 : ZMod p) * 1 + 0 * 0 = 0 := congrArg Prod.fst hI_one
      rw [mul_one, mul_zero, add_zero] at h10
      exact one_ne_zero h10
    · dsimp only [mat2MulVec, lineVec] at hI_one
      have h10 : (0 : ZMod p) * t + 1 * 1 = 0 := congrArg Prod.snd hI_one
      rw [zero_mul, one_mul, zero_add] at h10
      exact one_ne_zero h10
  have hπ_nep2 : hurwitzNorm π ≠ p ^ 2 := by
    intro hp2_eq
    set M₀ : Mat2 p := match ℓ with
      | none => ⟨0, 1, 0, 0⟩
      | some t => ⟨1, -t, 0, 0⟩
    obtain ⟨q₀, hq₀⟩ := hurwitzPhi_surj hp hp2 hcab M₀
    have hI_q₀ : I q₀ := by
      dsimp only [I]
      rw [hq₀]
      rcases ℓ with _ | t
      · dsimp only [M₀, mat2MulVec, lineVec]; exact Prod.ext (by ring) (by ring)
      · dsimp only [M₀, mat2MulVec, lineVec]; exact Prod.ext (by ring) (by ring)
    obtain ⟨r₁, hr₁⟩ := (hgen (p : HurwitzQuat)).mp hI_p
    have hr₁_norm : hurwitzNorm r₁ = 1 := by
      have h := congrArg hurwitzNorm hr₁
      rw [hp_norm, hurwitzNorm_mul, hp2_eq] at h
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      have : p ^ 2 * 1 = p ^ 2 * hurwitzNorm r₁ := by linarith only [h]
      exact (Nat.mul_left_cancel hp2_pos this).symm
    have hπ_p : π = hurwitzConj r₁ * (p : HurwitzQuat) := by
      calc
        π = (1 : HurwitzQuat) * π := (one_mul π).symm
        _ = (hurwitzConj r₁ * r₁) * π := by rw [hurwitz_conj_mul, hr₁_norm, Nat.cast_one]
        _ = hurwitzConj r₁ * (p : HurwitzQuat) := by rw [mul_assoc, ← hr₁]
    have hphi_π0 : hurwitzPhi ca cb π = ⟨0, 0, 0, 0⟩ :=
      (hurwitzPhi_eq_zero_iff hp hp2 hcab π).mpr
        ⟨hurwitzConj r₁, by rw [hπ_p, hurwitz_natCast_comm]⟩
    obtain ⟨r₂, hr₂⟩ := (hgen q₀).mp hI_q₀
    have hphi_q₀0 : hurwitzPhi ca cb q₀ = ⟨0, 0, 0, 0⟩ := by
      rw [hr₂, hurwitzPhi_mul hp hp2 hcab, hphi_π0]
      dsimp only [mat2Mul]
      congr 1 <;> ring
    rw [hq₀] at hphi_q₀0
    cases ℓ
    · have : (1 : ZMod p) = 0 := congrArg Mat2.b hphi_q₀0
      exact one_ne_zero this
    · have : (1 : ZMod p) = 0 := congrArg Mat2.a hphi_q₀0
      exact one_ne_zero this
  have hπ_eq_p : hurwitzNorm π = p := by
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hπ_dvd
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · rw [pow_zero] at hj_eq; exact absurd hj_eq hπ_ne1
    · rw [pow_one] at hj_eq; exact hj_eq
    · exact absurd hj_eq hπ_nep2
  exact ⟨π, hπ_eq_p, hgen⟩

private theorem card_hurwitzNormSet_div_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1) {m : ℕ} (hpm : ¬ p ∣ m)
    (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ t)).filter
      fun q => hurwitzPhi ca cb q = (⟨0, 0, 0, 0⟩ : Mat2 p)).card =
    if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
  have hp_ne_q := hurwitz_natCast_ne_zero hp
  have hp_norm := hurwitzNorm_natCast p
  split_ifs with ht2
  · symm
    refine Finset.card_bij (fun r _ => (p : HurwitzQuat) * r) ?_ ?_ ?_
    · intro r hr
      rw [mem_hurwitzNormSet_iff] at hr
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hurwitzPhi_eq_zero_iff hp hp2 hcab]
      refine ⟨?_, ⟨r, rfl⟩⟩
      rw [hurwitzNorm_mul, hp_norm, hr]
      have : p ^ t = p ^ 2 * p ^ (t - 2) := by
        rw [← pow_add, Nat.add_sub_of_le ht2]
      rw [this]; ring
    · intro r₁ _ r₂ _ heq
      exact hurwitz_mul_left_cancel hp_ne_q heq
    · intro q hq
      rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hurwitzPhi_eq_zero_iff hp hp2 hcab] at hq
      obtain ⟨hqn, r, rfl⟩ := hq
      rw [hurwitzNorm_mul, hp_norm] at hqn
      have hpow : m * p ^ t = p ^ 2 * (m * p ^ (t - 2)) := by
        have : p ^ t = p ^ 2 * p ^ (t - 2) := by rw [← pow_add, Nat.add_sub_of_le ht2]
        rw [this]; ring
      rw [hpow] at hqn
      exact ⟨r, mem_hurwitzNormSet_iff.mpr (Nat.mul_left_cancel (pow_pos hp.pos 2) hqn), rfl⟩
  · have ht_eq : t = 1 := by omega
    rw [Finset.card_eq_zero]
    ext q
    simp only [Finset.mem_filter, mem_hurwitzNormSet_iff, hurwitzPhi_eq_zero_iff hp hp2 hcab,
      Finset.notMem_empty, iff_false, not_and]
    rintro hqn ⟨r, rfl⟩
    rw [ht_eq, pow_one, hurwitzNorm_mul, hp_norm] at hqn
    have hmul : p * (p * hurwitzNorm r) = p * m := by linarith only [hqn]
    have hpm' : p * hurwitzNorm r = m := Nat.mul_left_cancel hp.pos hmul
    exact hpm ⟨hurwitzNorm r, hpm'.symm⟩

private theorem card_hurwitzNormSet_prim_fiber {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1) {m : ℕ} (hpm : ¬ p ∣ m)
    {π : HurwitzQuat} (hπ_norm : hurwitzNorm π = p) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ (t - 1))).filter
      fun r => hurwitzPhi ca cb (r * π) ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)).card =
    (hurwitzNormSet (m * p ^ (t - 1))).card -
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
  have hconj_ne : hurwitzConj π ≠ 0 := fun h0 => by
    have : hurwitzNorm π = 0 := by rw [← hurwitzNorm_conj, h0]; rfl
    rw [hπ_norm] at this; exact hp.ne_zero this
  set A := hurwitzNormSet (m * p ^ (t - 1))
  set Bad := A.filter fun r => hurwitzPhi ca cb (r * π) = (⟨0, 0, 0, 0⟩ : Mat2 p)
  set Good := A.filter fun r => hurwitzPhi ca cb (r * π) ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)
  have hsplit : Good.card + Bad.card = A.card := by
    have hdisj_gb : Disjoint Good Bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← Finset.card_union_of_disjoint hdisj_gb]
    congr 1
    ext r
    simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h0 : hurwitzPhi ca cb (r * π) = ⟨0, 0, 0, 0⟩
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, h0⟩
  have hbad_iff : ∀ r : HurwitzQuat,
      hurwitzPhi ca cb (r * π) = ⟨0, 0, 0, 0⟩ ↔
        ∃ r₂ : HurwitzQuat, r = r₂ * hurwitzConj π := by
    intro r
    rw [hurwitzPhi_eq_zero_iff hp hp2 hcab]
    constructor
    · rintro ⟨r₂, hr₂⟩
      refine ⟨r₂, ?_⟩
      apply hurwitz_mul_right_cancel (hurwitz_natCast_ne_zero hp)
      calc
        r * (p : HurwitzQuat) = r * (π * hurwitzConj π) := by rw [hurwitz_mul_conj, hπ_norm]
        _ = (r * π) * hurwitzConj π := (mul_assoc _ _ _).symm
        _ = ((p : HurwitzQuat) * r₂) * hurwitzConj π := by rw [hr₂]
        _ = (p : HurwitzQuat) * (r₂ * hurwitzConj π) := mul_assoc _ _ _
        _ = (r₂ * hurwitzConj π) * (p : HurwitzQuat) := hurwitz_natCast_comm p _
    · rintro ⟨r₂, rfl⟩
      refine ⟨r₂, ?_⟩
      calc
        r₂ * hurwitzConj π * π = r₂ * (hurwitzConj π * π) := mul_assoc _ _ _
        _ = r₂ * (p : HurwitzQuat) := by rw [hurwitz_conj_mul, hπ_norm]
        _ = (p : HurwitzQuat) * r₂ := (hurwitz_natCast_comm p r₂).symm
  have hbad_card : Bad.card =
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0 := by
    split_ifs with ht2
    · symm
      refine Finset.card_bij (fun r₂ _ => r₂ * hurwitzConj π) ?_ ?_ ?_
      · intro r₂ hr₂
        rw [mem_hurwitzNormSet_iff] at hr₂
        dsimp only [Bad, A]
        rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hbad_iff]
        refine ⟨?_, ⟨r₂, rfl⟩⟩
        rw [hurwitzNorm_mul, hurwitzNorm_conj, hr₂, hπ_norm]
        have : p ^ (t - 1) = p ^ (t - 2) * p := by
          have hsub : t - 1 = (t - 2) + 1 := by omega
          rw [hsub, pow_succ]
        rw [this]; ring
      · intro r₁ _ r₂ _ heq
        exact hurwitz_mul_right_cancel hconj_ne heq
      · intro r hr
        dsimp only [Bad, A] at hr
        rw [Finset.mem_filter, mem_hurwitzNormSet_iff, hbad_iff] at hr
        obtain ⟨hrn, r₂, rfl⟩ := hr
        rw [hurwitzNorm_mul, hurwitzNorm_conj, hπ_norm] at hrn
        have hpow : m * p ^ (t - 1) = (m * p ^ (t - 2)) * p := by
          have hsub : t - 1 = (t - 2) + 1 := by omega
          rw [hsub, pow_succ]; ring
        rw [hpow] at hrn
        exact ⟨r₂, mem_hurwitzNormSet_iff.mpr (Nat.mul_right_cancel hp.pos hrn), rfl⟩
    · have ht_eq : t = 1 := by omega
      rw [Finset.card_eq_zero]
      ext r
      simp only [Bad, A, Finset.mem_filter, mem_hurwitzNormSet_iff, hbad_iff,
        Finset.notMem_empty, iff_false, not_and]
      rintro hrn ⟨r₂, rfl⟩
      rw [ht_eq, Nat.sub_self, pow_zero, mul_one, hurwitzNorm_mul, hurwitzNorm_conj,
        hπ_norm] at hrn
      exact hpm ⟨hurwitzNorm r₂, by rw [← hrn, mul_comm]⟩
  omega

private theorem card_hurwitzNormSet_prim_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {ca cb : ZMod p} (hcab : ca ^ 2 + cb ^ 2 = -1) {m : ℕ} (hpm : ¬ p ∣ m)
    (π : Option (ZMod p) → HurwitzQuat) (hπ_norm : ∀ ℓ, hurwitzNorm (π ℓ) = p)
    (hπ_gen : ∀ ℓ q, mat2MulVec (hurwitzPhi ca cb q) (lineVec ℓ) = (0, 0) ↔
      ∃ r : HurwitzQuat, q = r * π ℓ) (t : ℕ) (ht1 : 1 ≤ t) :
    ((hurwitzNormSet (m * p ^ t)).filter
      fun q => hurwitzPhi ca cb q ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)).card =
    (p + 1) * ((hurwitzNormSet (m * p ^ (t - 1))).card -
      if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hπ_ne : ∀ ℓ, π ℓ ≠ 0 := fun ℓ h0 => by
    have := hπ_norm ℓ; rw [h0] at this; change 0 = p at this; have := hp.two_le; omega
  set S_prim := (hurwitzNormSet (m * p ^ t)).filter
    fun q => hurwitzPhi ca cb q ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)
  have hpart : S_prim = (Finset.univ : Finset (Option (ZMod p))).biUnion fun ℓ =>
      ((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi ca cb (r * π ℓ) ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)).image
        fun r => r * π ℓ := by
    ext q
    simp only [S_prim, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, mem_hurwitzNormSet_iff]
    constructor
    · rintro ⟨hqn, hphi_ne⟩
      have hdet0 : mat2Det (hurwitzPhi ca cb q) = 0 := by
        rw [hurwitzPhi_det hp hp2 hcab, hqn]
        have hdvd : p ∣ m * p ^ t := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
        exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      obtain ⟨ℓ, hℓ, _⟩ := existsUnique_lineVec_kernel hp hphi_ne hdet0
      obtain ⟨r, rfl⟩ := (hπ_gen ℓ q).mp hℓ
      have hrn : hurwitzNorm r = m * p ^ (t - 1) := by
        rw [hurwitzNorm_mul, hπ_norm ℓ] at hqn
        have hpow : m * p ^ t = (m * p ^ (t - 1)) * p := by
          have : p ^ t = p ^ (t - 1) * p := by
            conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
          rw [this]; ring
        rw [hpow] at hqn
        exact Nat.mul_right_cancel hp.pos hqn
      exact ⟨ℓ, r, ⟨hrn, hphi_ne⟩, rfl⟩
    · rintro ⟨ℓ, r, ⟨hrn, hphi_ne⟩, rfl⟩
      refine ⟨?_, hphi_ne⟩
      rw [hurwitzNorm_mul, hrn, hπ_norm ℓ]
      have : p ^ t = p ^ (t - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ]
      rw [this]; ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Option (ZMod p))))
      (fun ℓ => ((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi ca cb (r * π ℓ) ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)).image
        fun r => r * π ℓ) := by
    intro ℓ₁ _ ℓ₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
    rcases Finset.mem_image.mp hq₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨r₂, hr₂, heq⟩
    have hphi_ne : hurwitzPhi ca cb (r₁ * π ℓ₁) ≠ (⟨0, 0, 0, 0⟩ : Mat2 p) :=
      (Finset.mem_filter.mp hr₁).right
    have hdet0 : mat2Det (hurwitzPhi ca cb (r₁ * π ℓ₁)) = 0 := by
      rw [hurwitzPhi_det hp hp2 hcab, hurwitzNorm_mul, hπ_norm ℓ₁]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr (dvd_mul_left p _)
    obtain ⟨_, _, huniq⟩ := existsUnique_lineVec_kernel hp hphi_ne hdet0
    have h1 : mat2MulVec (hurwitzPhi ca cb (r₁ * π ℓ₁)) (lineVec ℓ₁) = (0, 0) :=
      (hπ_gen ℓ₁ (r₁ * π ℓ₁)).mpr ⟨r₁, rfl⟩
    have h2 : mat2MulVec (hurwitzPhi ca cb (r₁ * π ℓ₁)) (lineVec ℓ₂) = (0, 0) :=
      (hπ_gen ℓ₂ (r₁ * π ℓ₁)).mpr ⟨r₂, heq.symm⟩
    exact hne ((huniq ℓ₁ h1).trans (huniq ℓ₂ h2).symm)
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum_const : ∑ ℓ : Option (ZMod p),
      (((hurwitzNormSet (m * p ^ (t - 1))).filter
        fun r => hurwitzPhi ca cb (r * π ℓ) ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)).image
        fun r => r * π ℓ).card =
      ∑ _ℓ : Option (ZMod p),
        ((hurwitzNormSet (m * p ^ (t - 1))).card -
          if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.card_image_of_injective _ fun r₁ r₂ h => hurwitz_mul_right_cancel (hπ_ne ℓ) h]
    exact card_hurwitzNormSet_prim_fiber hp hp2 hcab hpm (hπ_norm ℓ) t ht1
  rw [hsum_const, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul]

private theorem card_hurwitzNormSet_mul_prime_pow_rec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ p ∣ m) :
    (∀ t : ℕ, 1 ≤ t →
      (hurwitzNormSet (m * p ^ t)).card =
        (if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0) +
        (p + 1) * ((hurwitzNormSet (m * p ^ (t - 1))).card -
          if 2 ≤ t then (hurwitzNormSet (m * p ^ (t - 2))).card else 0)) ∧
    ∀ t : ℕ, (hurwitzNormSet (m * p ^ t)).card ≤ (hurwitzNormSet (m * p ^ (t + 1))).card := by
  obtain ⟨ca, cb, hcab⟩ := exists_sq_add_sq_eq_neg_one_zmod hp hp2
  have hex_gen : ∀ ℓ : Option (ZMod p), ∃ π : HurwitzQuat, hurwitzNorm π = p ∧
      ∀ q : HurwitzQuat, mat2MulVec (hurwitzPhi ca cb q) (lineVec ℓ) = (0, 0) ↔
        ∃ r : HurwitzQuat, q = r * π :=
    fun ℓ => exists_prime_ideal_gen hp hp2 hcab ℓ
  let π : Option (ZMod p) → HurwitzQuat := fun ℓ => Classical.choose (hex_gen ℓ)
  have hπ_norm : ∀ ℓ, hurwitzNorm (π ℓ) = p := fun ℓ => (Classical.choose_spec (hex_gen ℓ)).left
  have hπ_gen : ∀ ℓ q, mat2MulVec (hurwitzPhi ca cb q) (lineVec ℓ) = (0, 0) ↔
      ∃ r : HurwitzQuat, q = r * π ℓ := fun ℓ => (Classical.choose_spec (hex_gen ℓ)).right
  have hπ_ne : ∀ ℓ, π ℓ ≠ 0 := fun ℓ h0 => by
    have := hπ_norm ℓ; rw [h0] at this; change 0 = p at this; have := hp.two_le; omega
  constructor
  · intro t ht1
    rw [← card_hurwitzNormSet_prim_step hp hp2 hcab hpm π hπ_norm hπ_gen t ht1,
      ← card_hurwitzNormSet_div_step hp hp2 hcab hpm t ht1]
    have hdisj : Disjoint
        ((hurwitzNormSet (m * p ^ t)).filter
          fun q => hurwitzPhi ca cb q = (⟨0, 0, 0, 0⟩ : Mat2 p))
        ((hurwitzNormSet (m * p ^ t)).filter
          fun q => hurwitzPhi ca cb q ≠ (⟨0, 0, 0, 0⟩ : Mat2 p)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h0 : hurwitzPhi ca cb q = ⟨0, 0, 0, 0⟩
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h0⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro t
    have hcard_img : ((hurwitzNormSet (m * p ^ t)).image fun q => q * π none).card =
        (hurwitzNormSet (m * p ^ t)).card :=
      Finset.card_image_of_injective _ fun q₁ q₂ h => hurwitz_mul_right_cancel (hπ_ne none) h
    rw [← hcard_img]
    refine Finset.card_le_card fun q hq => ?_
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    rw [mem_hurwitzNormSet_iff] at hr ⊢
    rw [hurwitzNorm_mul, hr, hπ_norm none, pow_succ]; ring

private theorem card_hurwitzNormSet_mul_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℕ} (hpm : ¬ p ∣ m) (k : ℕ) :
    (hurwitzNormSet (m * p ^ k)).card =
      (hurwitzNormSet m).card * ∑ j ∈ Finset.range (k + 1), p ^ j := by
  obtain ⟨hstep, hle_prev⟩ := card_hurwitzNormSet_mul_prime_pow_rec hp hp2 hpm
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp only [pow_zero, mul_one, Nat.zero_add, Finset.sum_range_one]
    | 1 =>
      have h1 := hstep 1 le_rfl
      rw [ite_eq_right (by decide : ¬ 2 ≤ 1), zero_add, Nat.sub_zero, Nat.sub_self, pow_zero,
        mul_one] at h1
      rw [h1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      ring
    | k' + 2 =>
      have h2 := hstep (k' + 2) (by omega)
      rw [ite_eq_left (by omega : 2 ≤ k' + 2)] at h2
      have hsub1 : k' + 2 - 1 = k' + 1 := by omega
      have hsub2 : k' + 2 - 2 = k' := by omega
      rw [hsub1, hsub2] at h2
      have ih1 := ih (k' + 1) (by omega)
      have ih0 := ih k' (by omega)
      have hle := hle_prev k'
      have hsum_rec : (p + 1) * (∑ j ∈ Finset.range (k' + 2), p ^ j) =
          (∑ j ∈ Finset.range (k' + 3), p ^ j) + p * (∑ j ∈ Finset.range (k' + 1), p ^ j) := by
        rw [Finset.sum_range_succ _ (k' + 2), Finset.sum_range_succ _ (k' + 1)]
        have hmul_sum : p * ∑ j ∈ Finset.range (k' + 1), p ^ j =
            ∑ j ∈ Finset.range (k' + 1), p ^ (j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_comm]
        have hshift : ∑ j ∈ Finset.range (k' + 2), p ^ j =
            1 + ∑ j ∈ Finset.range (k' + 1), p ^ (j + 1) := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
        rw [Finset.sum_range_succ _ (k' + 1)] at hshift
        have hpow_step : p ^ (k' + 2) = p * p ^ (k' + 1) := by rw [pow_succ, mul_comm]
        linarith only [hmul_sum, hshift, hpow_step]
      zify [hle] at h2
      have h2' : ((hurwitzNormSet (m * p ^ (k' + 2))).card : ℤ) =
          (p + 1 : ℤ) * ((hurwitzNormSet (m * p ^ (k' + 1))).card : ℤ) -
          (p : ℤ) * ((hurwitzNormSet (m * p ^ k')).card : ℤ) := by linarith only [h2]
      have ih1Z : ((hurwitzNormSet (m * p ^ (k' + 1))).card : ℤ) =
          ((hurwitzNormSet m).card : ℤ) * ((∑ j ∈ Finset.range (k' + 2), p ^ j : ℕ) : ℤ) := by
        exact_mod_cast ih1
      have ih0Z : ((hurwitzNormSet (m * p ^ k')).card : ℤ) =
          ((hurwitzNormSet m).card : ℤ) * ((∑ j ∈ Finset.range (k' + 1), p ^ j : ℕ) : ℤ) := by
        exact_mod_cast ih0
      have hrecZ : ((p : ℤ) + 1) * ((∑ j ∈ Finset.range (k' + 2), p ^ j : ℕ) : ℤ) =
          ((∑ j ∈ Finset.range (k' + 3), p ^ j : ℕ) : ℤ) +
          (p : ℤ) * ((∑ j ∈ Finset.range (k' + 1), p ^ j : ℕ) : ℤ) := by
        have h := congrArg (Nat.cast : ℕ → ℤ) hsum_rec
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
        exact h
      have hfinZ : ((hurwitzNormSet (m * p ^ (k' + 2))).card : ℤ) =
          ((hurwitzNormSet m).card : ℤ) * ((∑ j ∈ Finset.range (k' + 3), p ^ j : ℕ) : ℤ) := by
        linear_combination h2' + ((p : ℤ) + 1) * ih1Z - (p : ℤ) * ih0Z +
          ((hurwitzNormSet m).card : ℤ) * hrecZ
      exact_mod_cast hfinZ

private def sigma1 (n : ℕ) : ℕ :=
  ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d

private theorem sigma1_one : sigma1 1 = 1 := by decide

private theorem sigma1_coprime_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    sigma1 (m * n) = sigma1 m * sigma1 n := by
  unfold sigma1
  set Dm := (Finset.Icc 1 m).filter (· ∣ m)
  set Dn := (Finset.Icc 1 n).filter (· ∣ n)
  set Dmn := (Finset.Icc 1 (m * n)).filter (· ∣ m * n)
  have hbij : Dmn = (Dm ×ˢ Dn).image fun p => p.fst * p.snd := by
    ext d
    simp only [Dmn, Dm, Dn, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      set a := Nat.gcd d m
      set b := Nat.gcd d n
      have hab : a * b = d := by
        have h1 : Nat.gcd d (m * n) = a * b := hcop.gcd_mul d
        rw [← h1]
        exact Nat.gcd_eq_left hdvd
      have ha_dvd : a ∣ m := Nat.gcd_dvd_right d m
      have hb_dvd : b ∣ n := Nat.gcd_dvd_right d n
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, zero_mul] at hab
        omega
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, mul_zero] at hab
        omega
      exact ⟨(a, b), ⟨⟨⟨ha1, Nat.le_of_dvd hm ha_dvd⟩, ha_dvd⟩,
        ⟨⟨hb1, Nat.le_of_dvd hn hb_dvd⟩, hb_dvd⟩⟩, hab⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha1, _⟩, ha_dvd⟩, ⟨⟨hb1, _⟩, hb_dvd⟩⟩, rfl⟩
      have hdvd : a * b ∣ m * n := mul_dvd_mul ha_dvd hb_dvd
      exact ⟨⟨Nat.mul_pos ha1 hb1, Nat.le_of_dvd (Nat.mul_pos hm hn) hdvd⟩, hdvd⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.fst * p.snd) ↑(Dm ×ˢ Dn) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have ha₁ : p₁.fst ∣ m := (Finset.mem_filter.mp hp₁.left).right
    have hb₁ : p₁.snd ∣ n := (Finset.mem_filter.mp hp₁.right).right
    have ha₂ : p₂.fst ∣ m := (Finset.mem_filter.mp hp₂.left).right
    have hb₂ : p₂.snd ∣ n := (Finset.mem_filter.mp hp₂.right).right
    have ha₁_pos : 1 ≤ p₁.fst := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁.left).left).left
    have hcop12 : Nat.Coprime p₁.fst p₂.snd := hcop.coprime_dvd_left ha₁ |>.coprime_dvd_right hb₂
    have hcop21 : Nat.Coprime p₂.fst p₁.snd := hcop.coprime_dvd_left ha₂ |>.coprime_dvd_right hb₁
    have h1 : p₁.fst ∣ p₂.fst := hcop12.dvd_of_dvd_mul_right ⟨p₁.snd, heq.symm⟩
    have h2 : p₂.fst ∣ p₁.fst := hcop21.dvd_of_dvd_mul_right ⟨p₂.snd, heq⟩
    have ha_eq : p₁.fst = p₂.fst := Nat.dvd_antisymm h1 h2
    dsimp only at heq
    rw [ha_eq] at heq
    exact Prod.ext ha_eq (Nat.mul_left_cancel (by omega) heq)
  change ∑ d ∈ Dmn, d = (∑ a ∈ Dm, a) * ∑ b ∈ Dn, b
  calc
    ∑ d ∈ Dmn, d = ∑ p ∈ Dm ×ˢ Dn, p.fst * p.snd := by rw [hbij, Finset.sum_image hinj]
    _ = ∑ a ∈ Dm, ∑ b ∈ Dn, a * b := Finset.sum_product ..
    _ = ∑ a ∈ Dm, a * ∑ b ∈ Dn, b := Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    _ = (∑ a ∈ Dm, a) * ∑ b ∈ Dn, b := (Finset.sum_mul ..).symm

private theorem sigma1_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma1 (p ^ k) = ∑ j ∈ Finset.range (k + 1), p ^ j := by
  unfold sigma1
  have hbij : (Finset.Icc 1 (p ^ k)).filter (· ∣ p ^ k) =
      (Finset.range (k + 1)).image fun j => p ^ j := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, hdvd⟩
      obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hdvd : p ^ j ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
      exact ⟨⟨Nat.one_le_pow j p hp.pos, Nat.le_of_dvd (pow_pos hp.pos k) hdvd⟩, hdvd⟩
  have hinj : Set.InjOn (fun j : ℕ => p ^ j) (Finset.range (k + 1)) := fun j₁ _ j₂ _ heq =>
    Nat.pow_right_injective hp.two_le heq
  rw [hbij, Finset.sum_image hinj]

private theorem exists_prime_pow_split {u : ℕ} (hu : 2 ≤ u) :
    ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ m < u ∧ ¬ p ∣ m ∧ u = m * p ^ k := by
  set p := u.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hstrip : ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ n = m * p ^ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn1
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have hq_lt : q < n := by have := hp.two_le; nlinarith only [hq, hq1, this]
        obtain ⟨k, m, hm1, hpm, hqm⟩ := ih q hq_lt hq1
        exact ⟨k + 1, m, hm1, hpm, by rw [hq, hqm, pow_succ]; ring⟩
      · exact ⟨0, n, hn1, hdvd, by rw [pow_zero, mul_one]⟩
  obtain ⟨k, m, hm1, hpm, hu_eq⟩ := hstrip u (by omega)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, mul_one] at hu_eq
    rw [hu_eq] at hpu
    exact hpm hpu
  have hm_lt : m < u := by
    have hk_ne : k ≠ 0 := by omega
    have hp2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk_ne p)
    nlinarith only [hu_eq, hm1, hp2]
  exact ⟨p, k, m, hp, hk1, hm1, hm_lt, hpm, hu_eq⟩

private theorem card_hurwitzNormSet_odd {u : ℕ} (hu : Odd u) :
    (hurwitzNormSet u).card = 24 * sigma1 u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hu1 : 1 ≤ u := by rcases hu with ⟨k, rfl⟩; omega
    by_cases hu_eq : u = 1
    · rw [hu_eq, card_hurwitzNormSet_one, sigma1_one, mul_one]
    · obtain ⟨p, k, m, hp, hk1, hm1, hm_lt, hpm, hsplit⟩ :=
        exists_prime_pow_split (u := u) (by omega)
      have hp2 : p ≠ 2 := by
        intro hp2_eq
        have h2u : 2 ∣ u := by
          rw [hsplit, hp2_eq]
          exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) m
        rcases hu with ⟨t, ht⟩
        omega
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | hm_o
        · exfalso
          rcases hu with ⟨t, ht⟩
          have h2u : 2 ∣ u := by rw [hsplit, hr]; exact ⟨r * p ^ k, by ring⟩
          omega
        · exact hm_o
      rw [hsplit, card_hurwitzNormSet_mul_prime_pow hp hp2 hpm k, ih m hm_lt hm_odd]
      have hcop : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right k
      rw [sigma1_coprime_mul hm1 (pow_pos hp.pos k) hcop, sigma1_prime_pow hp k, mul_assoc]

private theorem exists_two_pow_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ k u : ℕ, Odd u ∧ n = 2 ^ k * u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · have hm1 : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      obtain ⟨k, u, hu, hmu⟩ := ih m hm_lt hm1
      exact ⟨k + 1, u, hu, by rw [hm, hmu, pow_succ]; ring⟩
    · exact ⟨0, n, hodd, by rw [pow_zero, one_mul]⟩

private theorem sum_div_not_four_dvd_two_pow_mul_odd {k u : ℕ} (hk : 1 ≤ k) (hu : Odd u) :
    ∑ d ∈ (Finset.Icc 1 (2 ^ k * u)).filter (fun d => d ∣ 2 ^ k * u ∧ ¬ 4 ∣ d), d =
      3 * sigma1 u := by
  have hu1 : 1 ≤ u := by rcases hu with ⟨t, rfl⟩; omega
  have hu_odd_mod : u % 2 = 1 := by rcases hu with ⟨t, rfl⟩; omega
  set S := (Finset.Icc 1 (2 ^ k * u)).filter (fun d => d ∣ 2 ^ k * u ∧ ¬ 4 ∣ d)
  set S_odd := (Finset.Icc 1 u).filter (· ∣ u)
  set S_even := S_odd.image (2 * ·)
  have hdisj : Disjoint S_odd S_even := by
    refine Finset.disjoint_left.mpr fun d hd1 hd2 => ?_
    have hdu : d ∣ u := (Finset.mem_filter.mp hd1).right
    rcases Finset.mem_image.mp hd2 with ⟨a, _, rfl⟩
    have h2u : 2 ∣ u := dvd_trans (dvd_mul_right 2 a) hdu
    omega
  have hunion : S = S_odd ∪ S_even := by
    ext d
    simp only [S, S_odd, S_even, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd, hnd4⟩
      rcases Nat.even_or_odd d with ⟨a, ha⟩ | hd_odd
      · right
        have ha_eq : d = 2 * a := by omega
        have ha_odd : Odd a := by
          rcases Nat.even_or_odd a with ⟨b, hb⟩ | ha_o
          · exfalso; exact hnd4 ⟨b, by omega⟩
          · exact ha_o
        have h2pow : 2 ^ k * u = 2 * (2 ^ (k - 1) * u) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm (2 ^ (k - 1)) 2, mul_assoc]
        have ha_dvd_half : a ∣ 2 ^ (k - 1) * u := by
          rw [ha_eq, h2pow] at hdvd
          exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
        have hcop_a : Nat.Coprime a (2 ^ (k - 1)) := by
          have h2a : ¬ 2 ∣ a := by rcases ha_odd with ⟨t, rfl⟩; omega
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2a).symm.pow_right (k - 1)
        have ha_dvd : a ∣ u := hcop_a.dvd_of_dvd_mul_left ha_dvd_half
        have ha1 : 1 ≤ a := by omega
        exact ⟨a, ⟨⟨ha1, Nat.le_of_dvd hu1 ha_dvd⟩, ha_dvd⟩, ha_eq.symm⟩
      · left
        have hcop_d : Nat.Coprime d (2 ^ k) := by
          have h2d : ¬ 2 ∣ d := by rcases hd_odd with ⟨t, rfl⟩; omega
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_right k
        have hdu : d ∣ u := hcop_d.dvd_of_dvd_mul_left hdvd
        exact ⟨⟨hd1, Nat.le_of_dvd hu1 hdu⟩, hdu⟩
    · rintro (⟨⟨hd1, _⟩, hdu⟩ | ⟨a, ⟨⟨ha1, _⟩, hau⟩, rfl⟩)
      · have hdvd : d ∣ 2 ^ k * u := dvd_mul_of_dvd_right hdu _
        have hnd4 : ¬ 4 ∣ d := fun h4 => by
          have h2u : 2 ∣ u := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hdu
          omega
        exact ⟨⟨hd1, Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) k) hu1) hdvd⟩, hdvd, hnd4⟩
      · have h2pow : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have hdvd : 2 * a ∣ 2 ^ k * u := mul_dvd_mul h2pow hau
        have hnd4 : ¬ 4 ∣ 2 * a := fun h4 => by
          have h2a : 2 ∣ a := by rcases h4 with ⟨t, ht⟩; exact ⟨t, by omega⟩
          have h2u : 2 ∣ u := dvd_trans h2a hau
          omega
        exact ⟨⟨by omega, Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) k) hu1) hdvd⟩,
          hdvd, hnd4⟩
  rw [hunion, Finset.sum_union hdisj]
  have hsum_even : ∑ d ∈ S_even, d = 2 * ∑ a ∈ S_odd, a := by
    dsimp only [S_even]
    rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega), ← Finset.mul_sum]
  rw [hsum_even]
  change sigma1 u + 2 * sigma1 u = 3 * sigma1 u
  ring

/-- Odd corollary: `r₄(n) = 8 σ₁(n)` for every odd `n`. -/
theorem fourSquareCount_odd {n : ℕ} (hn : Odd n) :
    fourSquareCount n = 8 * ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), d := by
  have h1 := card_hurwitzNormSet_odd_eq_three_mul hn
  have h2 := card_hurwitzNormSet_odd hn
  change fourSquareCount n = 8 * sigma1 n
  omega

/-- Even corollary: `r₄(2^k · u) = 24 σ₁(u)` for every `k ≥ 1` and odd `u` (in particular
`r₄(2^k) = 24` for all `k ≥ 1`). -/
theorem fourSquareCount_two_pow_mul_odd {k u : ℕ} (hk : 1 ≤ k) (hu : Odd u) :
    fourSquareCount (2 ^ k * u) = 24 * ∑ d ∈ (Finset.Icc 1 u).filter (· ∣ u), d := by
  have h2pow : 2 ^ k * u = 2 * (2 ^ (k - 1) * u) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm (2 ^ (k - 1)) 2, mul_assoc]
  rw [h2pow, fourSquareCount_two_mul_eq_card_hurwitzNormSet _, ← h2pow,
    card_hurwitzNormSet_two_pow_mul k u, card_hurwitzNormSet_odd hu]
  rfl

/-- **Jacobi's (1829) Exact Four-Square Counting Theorem (`0 Real`, `0 Complex`):** for every
`n ≥ 1`, `r₄(n) = 8 ∑_{d ∣ n, ¬ 4 ∣ d} d`. -/
theorem jacobi_fourSquareCount {n : ℕ} (hn : 1 ≤ n) :
    fourSquareCount n = 8 * ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ ¬ 4 ∣ d), d := by
  obtain ⟨k, u, hu, rfl⟩ := exists_two_pow_mul_odd hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, one_mul, fourSquareCount_odd hu]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, hdu⟩
      refine ⟨h1, hdu, fun h4 => ?_⟩
      rcases hu with ⟨t, ht⟩
      have h2u : 2 ∣ u := dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hdu
      omega
    · rintro ⟨h1, hdu, _⟩
      exact ⟨h1, hdu⟩
  · rw [fourSquareCount_two_pow_mul_odd hk hu, sum_div_not_four_dvd_two_pow_mul_odd hk hu]
    change 24 * sigma1 u = 8 * (3 * sigma1 u)
    ring

/-- Coprime multiplicativity of `r₄(n) / 8`: `r₄(m n) · 8 = r₄(m) · r₄(n)` for coprime
`m, n ≥ 1`. -/
theorem fourSquareCount_coprime_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    fourSquareCount (m * n) * 8 = fourSquareCount m * fourSquareCount n := by
  obtain ⟨a, u, hu, rfl⟩ := exists_two_pow_mul_odd hm
  obtain ⟨b, v, hv, rfl⟩ := exists_two_pow_mul_odd hn
  have hu1 : 1 ≤ u := by rcases hu with ⟨t, rfl⟩; omega
  have hv1 : 1 ≤ v := by rcases hv with ⟨t, rfl⟩; omega
  have hcop_uv : Nat.Coprime u v :=
    hcop.coprime_dvd_left (dvd_mul_left u _) |>.coprime_dvd_right (dvd_mul_left v _)
  have huv_odd : Odd (u * v) := hu.mul hv
  have hsig : sigma1 (u * v) = sigma1 u * sigma1 v := sigma1_coprime_mul hu1 hv1 hcop_uv
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [pow_zero, one_mul, one_mul, fourSquareCount_odd huv_odd,
      fourSquareCount_odd hu, fourSquareCount_odd hv]
    change 8 * sigma1 (u * v) * 8 = 8 * sigma1 u * (8 * sigma1 v)
    rw [hsig]; ring
  · have hmul : 2 ^ 0 * u * (2 ^ b * v) = 2 ^ b * (u * v) := by ring
    rw [hmul, pow_zero, one_mul, fourSquareCount_two_pow_mul_odd hb huv_odd,
      fourSquareCount_odd hu, fourSquareCount_two_pow_mul_odd hb hv]
    change 24 * sigma1 (u * v) * 8 = 8 * sigma1 u * (24 * sigma1 v)
    rw [hsig]; ring
  · have hmul : 2 ^ a * u * (2 ^ 0 * v) = 2 ^ a * (u * v) := by ring
    rw [hmul, pow_zero, one_mul, fourSquareCount_two_pow_mul_odd ha huv_odd,
      fourSquareCount_two_pow_mul_odd ha hu, fourSquareCount_odd hv]
    change 24 * sigma1 (u * v) * 8 = 24 * sigma1 u * (8 * sigma1 v)
    rw [hsig]; ring
  · exfalso
    have h2m : 2 ∣ 2 ^ a * u := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
    have h2n : 2 ∣ 2 ^ b * v := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) v
    have h2g : 2 ∣ Nat.gcd (2 ^ a * u) (2 ^ b * v) := Nat.dvd_gcd h2m h2n
    rw [hcop.gcd_eq_one] at h2g
    omega

/-- **Lagrange's (1770) Four-Square Theorem:** every `n : ℕ` is a sum of four squares in `ℕ`. -/
theorem lagrange_four_squares (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, 0, rfl⟩
  · have hjac := jacobi_fourSquareCount hn
    have h1mem : 1 ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ ¬ 4 ∣ d) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hn⟩, one_dvd n, by decide⟩
    have hsum_pos : 1 ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ ¬ 4 ∣ d), d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1mem
    have hcnt_pos : 0 < (fourSquareReps n).card := by
      change 0 < fourSquareCount n
      omega
    obtain ⟨⟨a, b, c, d⟩, hq⟩ := Finset.card_pos.mp hcnt_pos
    rw [mem_fourSquareReps_iff] at hq
    dsimp only at hq
    refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ?_⟩
    have hZ : ((a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 + d.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs, sq_abs]
      exact hq
    exact_mod_cast hZ

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
