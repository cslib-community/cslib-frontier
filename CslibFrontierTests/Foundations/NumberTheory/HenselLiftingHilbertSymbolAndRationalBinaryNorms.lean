/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.HenselLiftingHilbertSymbolAndRationalBinaryNorms
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witness, Non-Vacuity, and Axiom Tests for `HenselLiftingHilbertSymbolAndRationalBinaryNorms`

Ordinary-`import` `module`-client checks (strictly zero-`Real` and zero-`Complex`) exercising
every public definition and theorem of
`CslibFrontier.Foundations.NumberTheory.HenselLiftingHilbertSymbolAndRationalBinaryNorms`:

1. Simple, singular-derivative (`p ^ (k + e)`-sharp), and Zassenhaus monic factorization lifts,
   plus kernel-reducible `henselNatPrimeExp` / `henselIntPrimeFree` and `p`-adic square criteria;
2. Kernel-reducible `oddPrimeQuadSym`, `hilbertSymArch`, `hilbertSymPrime` (including wild
   `p = 2`), local conic equivalence, and Hilbert global reciprocity & even-ramification laws;
3. Global rational conic criteria and binary/ternary Hasse–Witt `GL_n(ℚ)` congruence (`iff`),
   exercising both positive lifts and local obstructions;
4. Exhaustive `#guard_msgs (whitespace := lax) in #print axioms` across all 34 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.NumberTheory.HenselHilbertSymbol

open Cslib.NumberTheory.HenselAndHilbertSymbol
open Polynomial

/-! ### 1. Hensel simple, singular-derivative, `p`-adic squares, and Zassenhaus witnesses -/

-- Simple Hensel lift: X^2 + 1 mod 5^3 starting at a₀ = -2 yields unique lift 68 ∈ Fin 125
example :
    ∃! r : Fin (5 ^ 3),
      (r.val : ℤ) ≡ -2 [ZMOD (5 : ℤ)] ∧
        ((5 ^ 3 : ℕ) : ℤ) ∣ (X ^ 2 + 1 : Polynomial ℤ).eval (r.val : ℤ) :=
  existsUnique_hensel_simple_lift (by decide) (X ^ 2 + 1) (-2)
    (by simp) (by simp [derivative_pow]) (by decide)

example :
    0 ≤ henselSimpleSeq 5 (X ^ 2 + 1) (-2) 2 ∧
      henselSimpleSeq 5 (X ^ 2 + 1) (-2) 2 < ((5 ^ 3 : ℕ) : ℤ) ∧
      henselSimpleSeq 5 (X ^ 2 + 1) (-2) 2 ≡ -2 [ZMOD (5 : ℤ)] ∧
      ((5 ^ 3 : ℕ) : ℤ) ∣
        (X ^ 2 + 1 : Polynomial ℤ).eval (henselSimpleSeq 5 (X ^ 2 + 1) (-2) 2) ∧
      henselSimpleSeq 5 (X ^ 2 + 1) (-2) 3 ≡
        henselSimpleSeq 5 (X ^ 2 + 1) (-2) 2 [ZMOD ((5 ^ 3 : ℕ) : ℤ)] :=
  henselSimpleSeq_spec (by decide) (X ^ 2 + 1) (-2)
    (by simp) (by simp [derivative_pow]) 2

-- Singular Hensel lift: p = 2, e = 1, f = X^2 - 17, a₀ = 1, k = 4 (unique lift 9 ∈ Fin 16)
example :
    ∃! r : Fin (2 ^ 4),
      (r.val : ℤ) ≡ 1 [ZMOD ((2 ^ 2 : ℕ) : ℤ)] ∧
        ((2 ^ 5 : ℕ) : ℤ) ∣ (X ^ 2 - 17 : Polynomial ℤ).eval (r.val : ℤ) :=
  existsUnique_hensel_singular_lift (p := 2) (e := 1) (by decide) (X ^ 2 - 17) 1
    (by simp [derivative_pow]) (by simp [derivative_pow]) (by norm_num) (by decide)

example :
    (∀ k : ℕ, 2 ≤ k →
      henselSingularSeq 2 1 (X ^ 2 - 17) 1 (k - 2) ≡ 1 [ZMOD ((2 ^ 2 : ℕ) : ℤ)] ∧
      ((2 ^ k : ℕ) : ℤ) ∣
        (X ^ 2 - 17 : Polynomial ℤ).eval (henselSingularSeq 2 1 (X ^ 2 - 17) 1 (k - 2)) ∧
      henselSingularSeq 2 1 (X ^ 2 - 17) 1 (k + 1 - 2) ≡
        henselSingularSeq 2 1 (X ^ 2 - 17) 1 (k - 2) [ZMOD ((2 ^ k : ℕ) : ℤ)]) ∧
    (∀ x : ℕ → ℤ,
      (∀ m : ℕ, 1 ≤ m → x (m + 1) ≡ x m [ZMOD ((2 ^ m : ℕ) : ℤ)]) →
      x 2 ≡ 1 [ZMOD ((2 ^ 2 : ℕ) : ℤ)] →
      (∀ m : ℕ, 1 ≤ m → ((2 ^ m : ℕ) : ℤ) ∣ (X ^ 2 - 17 : Polynomial ℤ).eval (x m)) →
      ∀ k : ℕ, 2 ≤ k →
        x k ≡ henselSingularSeq 2 1 (X ^ 2 - 17) 1 (k - 2) [ZMOD ((2 ^ k : ℕ) : ℤ)]) :=
  hensel_singular_tower_unique (p := 2) (e := 1) (by decide) (X ^ 2 - 17) 1
    (by simp [derivative_pow]) (by simp [derivative_pow]) (by norm_num)

-- Sharpness of the `p ^ (k + e)` modulus in `existsUnique_hensel_singular_lift`: for `p = 2`,
-- `e = 1`, `f = X ^ 2 - 1`, `a₀ = 1`, and `k = 3`, both `1 : Fin 8` and `5 : Fin 8` satisfy
-- `r ≡ 1 [ZMOD 4]` and `8 ∣ f(r)`, whereas `1 : Fin 8` is the unique lift with `16 ∣ f(r)`.
example :
    ((1 : ℤ) ≡ 1 [ZMOD 4] ∧ (8 : ℤ) ∣ (X ^ 2 - 1 : Polynomial ℤ).eval 1) ∧
    ((5 : ℤ) ≡ 1 [ZMOD 4] ∧ (8 : ℤ) ∣ (X ^ 2 - 1 : Polynomial ℤ).eval 5) ∧
    (∀ r : Fin 8,
      ((r.val : ℤ) ≡ 1 [ZMOD 4] ∧ (16 : ℤ) ∣ (X ^ 2 - 1 : Polynomial ℤ).eval (r.val : ℤ)) ↔
        r = 1) := by
  refine ⟨⟨by decide, by simp⟩, ⟨by decide, by norm_num [Polynomial.eval_sub, Polynomial.eval_pow]⟩,
    ?_⟩
  intro r
  fin_cases r <;> simp [Int.ModEq]

-- Kernel-reducible valuations and prime-free parts
example : henselNatPrimeExp 2 0 = 0 := by decide
example : henselNatPrimeExp 2 24 = 3 := by decide
example : henselIntPrimeFree 2 (-24) = -3 := by decide
example : henselNatPrimeExp 3 90 = 2 := by decide
example : henselIntPrimeFree 3 90 = 10 := by decide

example :
    henselNatPrimeExp 2 0 = 0 ∧
      (-24 : ℤ) = ((2 ^ henselNatPrimeExp 2 (-24 : ℤ).natAbs : ℕ) : ℤ) *
        henselIntPrimeFree 2 (-24) ∧
      ¬ (2 : ℤ) ∣ henselIntPrimeFree 2 (-24) ∧
      (0 < (-24 : ℤ) ↔ 0 < henselIntPrimeFree 2 (-24)) ∧
      henselNatPrimeExp 2 ((-24 : ℤ) * 12).natAbs =
        henselNatPrimeExp 2 (-24 : ℤ).natAbs + henselNatPrimeExp 2 (12 : ℤ).natAbs ∧
      henselIntPrimeFree 2 (-24 * 12) =
        henselIntPrimeFree 2 (-24) * henselIntPrimeFree 2 12 :=
  henselIntPrimeFree_spec (p := 2) (by decide) (a := -24) (b := 12) (by decide) (by decide)

-- p-adic square criteria: odd prime, dyadic, and general nonzero integer
example : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (2 : ℤ) ≡ x ^ 2 [ZMOD ((7 ^ k : ℕ) : ℤ)] :=
  (oddPrime_sq_modEq_pow_iff (p := 7) (by decide) (by decide) (by decide)).mpr
    ⟨3, by decide⟩

example : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (-7 : ℤ) ≡ x ^ 2 [ZMOD ((2 ^ k : ℕ) : ℤ)] :=
  (two_sq_modEq_pow_iff (a := -7) (by decide)).mpr (by decide)

example : ¬ ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (-3 : ℤ) ≡ x ^ 2 [ZMOD ((2 ^ k : ℕ) : ℤ)] := fun h => by
  have h1 := (two_sq_modEq_pow_iff (a := -3) (by decide)).mp h
  omega

example : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (-28 : ℤ) ≡ x ^ 2 [ZMOD ((2 ^ k : ℕ) : ℤ)] :=
  (nonzero_int_sq_modEq_prime_pow_iff (p := 2) (by decide) (a := -28) (by decide)).mpr
    ⟨⟨1, by decide⟩, by simp only [↓reduceIte]; decide⟩

example : ¬ ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (12 : ℤ) ≡ x ^ 2 [ZMOD ((3 ^ k : ℕ) : ℤ)] := fun h => by
  have hev := ((nonzero_int_sq_modEq_prime_pow_iff (p := 3) (by decide)
    (a := 12) (by decide)).mp h).left
  have h1 : henselNatPrimeExp 3 (12 : ℤ).natAbs = 1 := by decide
  rw [h1] at hev
  rcases hev with ⟨m, hm⟩
  omega

-- Zassenhaus lift with non-monic h₀ = 3 X^3 + X + 1 at p = 3, k = 3
example :
    ∃! gh : Polynomial ℤ × Polynomial ℤ,
      IsCanonicalMonicLift (3 ^ 3) (X - 1 : Polynomial ℤ).natDegree gh.fst ∧
        IsCanonicalMonicLift (3 ^ 3)
          ((X ^ 2 - 1 : Polynomial ℤ).natDegree - (X - 1 : Polynomial ℤ).natDegree) gh.snd ∧
        IsPolyCongrMod 3 gh.fst (X - 1) ∧
        IsPolyCongrMod 3 gh.snd (3 * X ^ 3 + X + 1) ∧
        IsPolyCongrMod (3 ^ 3) (X ^ 2 - 1) (gh.fst * gh.snd) := by
  refine existsUnique_hensel_zassenhaus_lift (p := 3) (by decide)
    (X ^ 2 - 1) (X - 1) (3 * X ^ 3 + X + 1) ?_ ?_ ?_ ?_ (by decide)
  · exact monic_X_pow_sub_C 1 (by decide)
  · exact monic_X_sub_C 1
  · intro i
    have hsub : (X ^ 2 - 1 : Polynomial ℤ) - (X - 1) * (3 * X ^ 3 + X + 1) =
        C 3 * (-X ^ 4 + X ^ 3) := by
      simp only [map_ofNat]; ring
    rw [hsub, coeff_C_mul]
    exact dvd_mul_right 3 _
  · refine ⟨C (1 : ZMod 3), C (2 : ZMod 3), ?_⟩
    have hm1 : (X - 1 : Polynomial ℤ).map (Int.castRingHom (ZMod 3)) = X - 1 := by
      simp
    have h3z : (3 : Polynomial (ZMod 3)) = 0 := by
      rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 by decide, map_zero]
    have hm2 : (3 * X ^ 3 + X + 1 : Polynomial ℤ).map (Int.castRingHom (ZMod 3)) = X + 1 := by
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, h3z]
    rw [hm1, hm2]
    have h21 : (C (2 : ZMod 3) : Polynomial (ZMod 3)) + C 1 = 0 := by
      rw [← map_add, show (2 : ZMod 3) + 1 = 0 by decide, map_zero]
    have h2m1 : (C (2 : ZMod 3) : Polynomial (ZMod 3)) - C 1 = 1 := by
      rw [← map_sub, show (2 : ZMod 3) - 1 = 1 by decide, map_one]
    calc
      C (1 : ZMod 3) * (X - 1) + C (2 : ZMod 3) * (X + 1)
          = (C (2 : ZMod 3) + C 1) * X + (C (2 : ZMod 3) - C 1) := by ring
      _ = 1 := by rw [h21, h2m1]; ring

/-! ### 2. Kernel-reducible Hilbert symbol, local conics, and global reciprocity -/

example : oddPrimeQuadSym 7 2 = 1 := by decide
example : oddPrimeQuadSym 7 3 = -1 := by decide
example : oddPrimeQuadSym 7 14 = 0 := by decide

example : hilbertSymArch (-1) (-1) = -1 := by decide
example : hilbertSymArch (-1) 2 = 1 := by decide

-- Wild p = 2 and odd primes evaluated directly in the Lean kernel
example : hilbertSymPrime 2 (-1) (-1) = -1 := by decide
example : hilbertSymPrime 2 (-1) 3 = -1 := by decide
example : hilbertSymPrime 2 2 (-1) = 1 := by decide
example : hilbertSymPrime 2 3 6 = 1 := by decide
example : hilbertSymPrime 2 2 3 = -1 := by decide
example : hilbertSymPrime 3 2 3 = -1 := by decide
example : hilbertSymPrime 5 2 5 = -1 := by decide
example : hilbertSymPrime 7 2 7 = 1 := by decide

example :
    oddPrimeQuadSym 7 (2 * 3) = oddPrimeQuadSym 7 2 * oddPrimeQuadSym 7 3 ∧
      (¬ (7 : ℤ) ∣ 2 →
        (oddPrimeQuadSym 7 2 = 1 ∨ oddPrimeQuadSym 7 2 = -1) ∧
        (oddPrimeQuadSym 7 2 = 1 ↔ ∃ x : ℤ, (2 : ℤ) ≡ x ^ 2 [ZMOD (7 : ℤ)])) :=
  oddPrimeQuadSym_spec (p := 7) (by decide) (by decide) 2 3

example :
    (hilbertSymArch (-2) (-7) = 1 ∨ hilbertSymArch (-2) (-7) = -1) ∧
      hilbertSymArch (-2) (-7) = hilbertSymArch (-7) (-2) ∧
      hilbertSymArch (-2 * 3 ^ 2) (-7) = hilbertSymArch (-2) (-7) ∧
      hilbertSymArch (-3 * 5) (-7) = hilbertSymArch (-3) (-7) * hilbertSymArch 5 (-7) ∧
      hilbertSymArch (-2) (-(-2)) = 1 ∧
      ((-2 : ℤ) ≠ 1 → hilbertSymArch (-2) (1 - (-2)) = 1) :=
  hilbertSymArch_laws (a := -2) (a₁ := -3) (a₂ := 5) (b := -7) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    (hilbertSymPrime 5 2 3 = 1 ∨ hilbertSymPrime 5 2 3 = -1) ∧
      hilbertSymPrime 5 2 3 = hilbertSymPrime 5 3 2 ∧
      (5 ≠ 2 → ¬ (5 : ℤ) ∣ 2 → ¬ (5 : ℤ) ∣ 3 → hilbertSymPrime 5 2 3 = 1) :=
  hilbertSymPrime_symm_and_values (p := 5) (by decide) (a := 2) (b := 3) (by decide) (by decide)

example :
    hilbertSymPrime 5 (2 * 3) 5 = hilbertSymPrime 5 2 5 * hilbertSymPrime 5 3 5 ∧
      hilbertSymPrime 5 2 (3 * 7) = hilbertSymPrime 5 2 3 * hilbertSymPrime 5 2 7 ∧
      hilbertSymPrime 5 (2 * 3 ^ 2) 5 = hilbertSymPrime 5 2 5 ∧
      hilbertSymPrime 5 2 (5 * 3 ^ 2) = hilbertSymPrime 5 2 5 :=
  hilbertSymPrime_bimul_and_sq (p := 5) (by decide) (a := 2) (a₁ := 2) (a₂ := 3)
    (b := 5) (b₁ := 3) (b₂ := 7) (c := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    hilbertSymPrime 2 3 (-3) = 1 ∧ ((3 : ℤ) ≠ 1 → hilbertSymPrime 2 3 (1 - 3) = 1) :=
  hilbertSymPrime_steinberg (p := 2) (by decide) (a := 3) (by decide)

example :
    ∀ k : ℕ, 1 ≤ k →
      ∃ x y z : ℤ,
        ¬ 2 ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
          ((2 ^ k : ℕ) : ℤ) ∣ 3 * x ^ 2 + 6 * y ^ 2 - z ^ 2 :=
  (hilbertSymPrime_eq_one_iff_local_conic (p := 2) (by decide) (a := 3) (b := 6)
    (by decide) (by decide)).mp (by decide)

example :
    ¬ ∀ k : ℕ, 1 ≤ k →
      ∃ x y z : ℤ,
        ¬ 3 ∣ Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) ∧
          ((3 ^ k : ℕ) : ℤ) ∣ 2 * x ^ 2 + 3 * y ^ 2 - z ^ 2 := fun h =>
  absurd
    ((hilbertSymPrime_eq_one_iff_local_conic (p := 3) (by decide) (a := 2) (b := 3)
      (by decide) (by decide)).mpr h)
    (by decide)

-- Hilbert global reciprocity on (-12, 35) over S = {2, 3, 5, 7}
example :
    hilbertSymArch (-12) 35 * (∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), hilbertSymPrime p (-12) 35) = 1 :=
  hilbert_reciprocity_product_formula (a := -12) (b := 35) (by decide) (by decide) {2, 3, 5, 7}
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp;
        rcases hp with rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro p hp hd
        have eqp : ∀ {q : ℕ}, q.Prime → p ∣ q → p = q := fun hq h =>
          (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
        rcases hp.dvd_mul.mp (show p ∣ 4 * 3 from hd) with h4 | h3
        · rcases hp.dvd_mul.mp (show p ∣ 2 * 2 from h4) with h2 | h2
          · rw [eqp (by decide) h2]; decide
          · rw [eqp (by decide) h2]; decide
        · rw [eqp (by decide) h3]; decide)
    (by intro p hp hd
        have eqp : ∀ {q : ℕ}, q.Prime → p ∣ q → p = q := fun hq h =>
          (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
        rcases hp.dvd_mul.mp (show p ∣ 5 * 7 from hd) with h5 | h7
        · rw [eqp (by decide) h5]; decide
        · rw [eqp (by decide) h7]; decide)

-- Even number of ramified places on (-3, -5) over S = {2, 3, 5}
example :
    (∀ q : ℕ, q.Prime → q ∉ ({2, 3, 5} : Finset ℕ) → hilbertSymPrime q (-3) (-5) = 1) ∧
      Even ((if hilbertSymArch (-3) (-5) = -1 then 1 else 0) +
        (({2, 3, 5} : Finset ℕ).filter (fun p => hilbertSymPrime p (-3) (-5) = -1)).card) :=
  hilbert_ramified_places_even (a := -3) (b := -5) (by decide) (by decide) {2, 3, 5}
    (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp;
        rcases hp with rfl | rfl | rfl <;> decide)
    (by decide)
    (by intro p hp hd
        rw [((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one]
        decide)
    (by intro p hp hd
        rw [((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one]
        decide)

/-! ### 3. Global rational conics and binary/ternary Hasse–Witt witnesses -/

-- 2 x^2 + 3 y^2 = z^2 has no nontrivial rational solution (obstructed at p = 3)
example :
    ¬ ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (2 : ℚ) * x ^ 2 + (3 : ℚ) * y ^ 2 = z ^ 2 :=
  fun h => by
    have h3 := ((rat_conic_solvable_iff_hilbertSym (a := 2) (b := 3)
      (by decide) (by decide)).mp h).right 3 (by decide)
    exact absurd h3 (by decide)

-- 3 x^2 + 6 y^2 = z^2 is rationally solvable via the p = 2-free odd-prime criterion
example :
    ∃ x y z : ℚ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (3 : ℚ) * x ^ 2 + (6 : ℚ) * y ^ 2 = z ^ 2 :=
  (rat_conic_solvable_iff_oddPrime_hilbertSym (a := 3) (b := 6) (by decide) (by decide)).mpr
    ⟨by decide, fun p hp hp2 hd => by
      have eqp : ∀ {q : ℕ}, q.Prime → p ∣ q → p = q := fun hq h =>
        (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
      have hp3 : p = 3 := by
        rcases hd with h3 | h6
        · exact eqp (by decide) (Int.ofNat_dvd.mp h3)
        · rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from Int.ofNat_dvd.mp h6) with h2 | h3
          · exact absurd (eqp (by decide) h2) hp2
          · exact eqp (by decide) h3
      subst hp3; decide⟩

-- Kernel-reducible Hasse–Witt invariants
example : diagPosIndex ![2, 3] = 2 := by decide
example : diagDetProd ![2, 3] = 6 := by decide
example : hasseWittPrime 3 ![2, 3] = -1 := by decide
example : hasseWittPrime 3 ![1, 6] = 1 := by decide
example : hasseWittPrime 3 ![1, 1, 1] = 1 := by decide
example : hasseWittPrime 3 ![1, 3, 3] = -1 := by decide

-- Binary Hasse–Witt: ![2, 3] ≅ ![5, 30] and ![2, 3] ≇ ![1, 6]
example : IsRatDiagCongruent ![2, 3] ![5, 30] :=
  (rat_binary_diag_congruent_iff ![2, 3] ![5, 30]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)).mpr
    ⟨⟨30, by norm_num [diagDetProd]⟩, by decide, fun p hp => by
      by_cases h2 : p = 2; · subst h2; decide
      by_cases h3 : p = 3; · subst h3; decide
      by_cases h5 : p = 5; · subst h5; decide
      have eqp : ∀ {q : ℕ}, q.Prime → p ∣ q → p = q := fun hq h =>
        (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
      have hnd : ∀ c : ℤ, c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 30 → ¬ (p : ℤ) ∣ c := by
        intro c hc hd
        have hnat : p ∣ c.natAbs := Int.ofNat_dvd_left.mp hd
        rcases hc with rfl | rfl | rfl | rfl
        · exact h2 (eqp (by decide) hnat)
        · exact h3 (eqp (by decide) hnat)
        · exact h5 (eqp (by decide) hnat)
        · rcases hp.dvd_mul.mp (show p ∣ 6 * 5 from hnat) with h6 | h5'
          · rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h6) with h2' | h3'
            · exact h2 (eqp (by decide) h2')
            · exact h3 (eqp (by decide) h3')
          · exact h5 (eqp (by decide) h5')
      have ha := (hilbertSymPrime_symm_and_values hp (a := 2) (b := 3)
        (by decide) (by decide)).right.right h2 (hnd 2 (Or.inl rfl))
        (hnd 3 (Or.inr (Or.inl rfl)))
      have hb := (hilbertSymPrime_symm_and_values hp (a := 5) (b := 30)
        (by decide) (by decide)).right.right h2 (hnd 5 (Or.inr (Or.inr (Or.inl rfl))))
        (hnd 30 (Or.inr (Or.inr (Or.inr rfl))))
      have h1 : hasseWittPrime p ![2, 3] = hilbertSymPrime p 2 3 := by
        simp [hasseWittPrime, Fin.prod_univ_two, Finset.prod_filter]
      have h2' : hasseWittPrime p ![5, 30] = hilbertSymPrime p 5 30 := by
        simp [hasseWittPrime, Fin.prod_univ_two, Finset.prod_filter]
      rw [h1, h2', ha, hb]⟩

example : ¬ IsRatDiagCongruent ![2, 3] ![1, 6] := fun h => by
  have h3 := ((rat_binary_diag_congruent_iff ![2, 3] ![1, 6]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)).mp h).right.right
    3 (by decide)
  exact absurd h3 (by decide)

-- Ternary Hasse–Witt: ![2, 7, 14] ≅ ![1, 7, 7] (backward) and ![1, 1, 1] ≇ ![1, 3, 3] (forward)
example : IsRatDiagCongruent ![2, 7, 14] ![1, 7, 7] :=
  (rat_ternary_diag_congruent_iff ![2, 7, 14] ![1, 7, 7]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)).mpr
    ⟨⟨98, by norm_num [diagDetProd, Fin.prod_univ_three]⟩, by decide, fun p hp => by
      by_cases h2 : p = 2; · subst h2; decide
      by_cases h7 : p = 7; · subst h7; decide
      have eqp : ∀ {q : ℕ}, q.Prime → p ∣ q → p = q := fun hq h =>
        (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
      have hnd : ∀ c : ℤ, c = 1 ∨ c = 2 ∨ c = 7 ∨ c = 14 → ¬ (p : ℤ) ∣ c := by
        intro c hc hd
        have hnat : p ∣ c.natAbs := Int.ofNat_dvd_left.mp hd
        rcases hc with rfl | rfl | rfl | rfl
        · exact hp.ne_one (Nat.dvd_one.mp hnat)
        · exact h2 (eqp (by decide) hnat)
        · exact h7 (eqp (by decide) hnat)
        · rcases hp.dvd_mul.mp (show p ∣ 2 * 7 from hnat) with h2' | h7'
          · exact h2 (eqp (by decide) h2')
          · exact h7 (eqp (by decide) h7')
      have hunram : ∀ u v : ℤ,
          (u = 1 ∨ u = 2 ∨ u = 7 ∨ u = 14) → (v = 1 ∨ v = 2 ∨ v = 7 ∨ v = 14) →
          hilbertSymPrime p u v = 1 := fun u v hu hv =>
        (hilbertSymPrime_symm_and_values hp (by rcases hu with rfl | rfl | rfl | rfl <;> decide)
          (by rcases hv with rfl | rfl | rfl | rfl <;> decide)).right.right
          h2 (hnd u hu) (hnd v hv)
      simp only [hasseWittPrime, Fin.prod_univ_three, Finset.prod_filter]
      simp [hunram 2 7 (by simp) (by simp), hunram 2 14 (by simp) (by simp),
        hunram 7 14 (by simp) (by simp), hunram 1 7 (by simp) (by simp),
        hunram 7 7 (by simp) (by simp)]⟩

example : ¬ IsRatDiagCongruent ![1, 1, 1] ![1, 3, 3] := fun h => by
  have h3 := ((rat_ternary_diag_congruent_iff ![1, 1, 1] ![1, 3, 3]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)).mp h).right.right
    3 (by decide)
  exact absurd h3 (by decide)

/-! ### 4. Exhaustive axiom audit across all 35 public declarations -/

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.henselSimpleSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms henselSimpleSeq

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.henselSimpleSeq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms henselSimpleSeq_spec

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.existsUnique_hensel_simple_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_hensel_simple_lift

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.henselSingularSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms henselSingularSeq

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.existsUnique_hensel_singular_lift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_hensel_singular_lift

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hensel_singular_tower_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hensel_singular_tower_unique

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.henselNatPrimeExp' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms henselNatPrimeExp

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.henselIntPrimeFree' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms henselIntPrimeFree

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.henselIntPrimeFree_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms henselIntPrimeFree_spec

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.oddPrime_sq_modEq_pow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddPrime_sq_modEq_pow_iff

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.two_sq_modEq_pow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_sq_modEq_pow_iff

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.nonzero_int_sq_modEq_prime_pow_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_int_sq_modEq_prime_pow_iff

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.IsPolyCongrMod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsPolyCongrMod

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.IsCanonicalMonicLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsCanonicalMonicLift

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.existsUnique_hensel_zassenhaus_lift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_hensel_zassenhaus_lift

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.oddPrimeQuadSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddPrimeQuadSym

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.oddPrimeQuadSym_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddPrimeQuadSym_spec

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymArch' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymArch

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymPrime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymPrime

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymArch_laws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymArch_laws

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymPrime_symm_and_values' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymPrime_symm_and_values

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymPrime_bimul_and_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymPrime_bimul_and_sq

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymPrime_steinberg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymPrime_steinberg

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbertSymPrime_eq_one_iff_local_conic' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertSymPrime_eq_one_iff_local_conic

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbert_reciprocity_product_formula' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_reciprocity_product_formula

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hilbert_ramified_places_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbert_ramified_places_even

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.rat_conic_solvable_iff_hilbertSym' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_conic_solvable_iff_hilbertSym

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.rat_conic_solvable_iff_oddPrime_hilbertSym' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_conic_solvable_iff_oddPrime_hilbertSym

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.IsRatDiagCongruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsRatDiagCongruent

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.diagPosIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagPosIndex

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.diagDetProd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagDetProd

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.hasseWittPrime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasseWittPrime

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.rat_binary_diag_congruent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_binary_diag_congruent_iff

/--
info: 'Cslib.NumberTheory.HenselAndHilbertSymbol.rat_ternary_diag_congruent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_ternary_diag_congruent_iff

end CslibFrontierTests.Foundations.NumberTheory.HenselHilbertSymbol
