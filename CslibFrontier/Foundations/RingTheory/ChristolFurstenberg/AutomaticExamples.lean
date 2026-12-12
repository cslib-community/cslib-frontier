/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Christol
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Furstenberg
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Basic

import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FractionBridge
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Classical Automatic Algebraic Series: Thue–Morse, Rudin–Shapiro, and Baum–Sweet

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of three
classical `2`-automatic formal power series over `ZMod 2`:

* The Thue–Morse series `tmSeries`: satisfies `(1 + X)^3 T^2 + (1 + X)^2 T + X = 0`, is
  `2`-automatic with a 2-state DFAO, and is irrational over `(ZMod 2)[X]`.
* The Rudin–Shapiro series `rudinShapiroSeries` (H. S. Shapiro 1951; W. Rudin 1959): satisfies
  `(1 + X)^5 R^2 + (1 + X)^4 R + X^3 = 0`, is `2`-automatic with a 4-state DFAO, and is
  irrational over `(ZMod 2)[X]`.
* The Baum–Sweet series `baumSweetSeries` (L. E. Baum and M. M. Sweet 1976): satisfies the
  irreducible cubic `B^3 + X B + 1 = 0` and Ore relation `B^4 + X B^2 + B = 0`, is `2`-automatic
  with a 3-state DFAO, and has exact algebraic degree `3` over `(ZMod 2)(X)` (neither rational nor
  quadratic).

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.tmBit`,
  `Cslib.RingTheory.ChristolAutomaticSeries.tmSeries`,
  `Cslib.RingTheory.ChristolAutomaticSeries.ThueMorseSpec`.
* `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroBit`,
  `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroSeries`,
  `Cslib.RingTheory.ChristolAutomaticSeries.RudinShapiroSpec`.
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetBit`,
  `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries`,
  `Cslib.RingTheory.ChristolAutomaticSeries.BaumSweetSpec`.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.tmSeries_algebraic_and_not_rational`: Recurrence,
  exact quadratic, 2-state DFAO, and irrationality for Thue–Morse.
* `Cslib.RingTheory.ChristolAutomaticSeries.rudinShapiroSeries_algebraic_and_not_rational`:
  Recurrence, exact quadratic, 4-state DFAO, and irrationality for Rudin–Shapiro.
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries_cubic_and_automatic`:
  Recurrence, exact cubic `B^3 + X B + 1 = 0`, Ore relation `B^4 + X B^2 + B = 0`, algebraicity,
  and 3-state DFAO for Baum–Sweet.
* `Cslib.RingTheory.ChristolAutomaticSeries.baumSweetSeries_not_quadratic`:
  Exact algebraic degree `3`: no nonzero polynomial of `Y`-degree `≤ 2` over `(ZMod 2)[X]`
  annihilates `baumSweetSeries`.
* `Cslib.RingTheory.ChristolAutomaticSeries.not_isRationalSeries_baumSweetSeries`:
  Irrationality of `baumSweetSeries` over `(ZMod 2)[X]`.

## Implementation notes

* Irrationality of both Thue–Morse and Rudin–Shapiro is unified via a single valuation argument
  (`not_isRationalSeries_of_odd_shift_quad`) using Mathlib's `Polynomial.natTrailingDegree` after
  the change of variable `X ↦ X + 1`.
* Irreducibility of `Y^3 + X Y + 1` over `FractionRing (Polynomial (ZMod 2))` uses Mathlib's
  `isInteger_of_is_root_of_monic` and `Polynomial.exists_root_of_degree_eq_one`.
* `baumSweetBit` uses fuel-bounded `Nat.rec` so that concrete values reduce directly by `rfl`.

## References

* L. E. Baum and M. M. Sweet, *Continued fractions of algebraic power series in characteristic 2*,
  *Ann. of Math.* (2) **103**(3) (1976), 593–610 (cubic $f^3 + x^{-1} f + 1 = 0$ in
  $\mathbb{F}_2((x^{-1}))$ on p. 596, written here in $X = x^{-1}$ in $\mathbb{F}_2[[X]]$ as
  $B^3 + X B + 1 = 0$).
* H. S. Shapiro, *Extremal problems for polynomials and power series*, S.M. Thesis,
  Massachusetts Institute of Technology (1951).
* W. Rudin, *Some theorems on Fourier coefficients*, *Proc. Amer. Math. Soc.* **10**(6) (1959),
  855–859.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators ChristolSeriesFrac

/-! ### Shared characteristic-two and odd-shift quadratic irrationality helpers -/

section CharTwoHelpers

private theorem charTwo_add_self (f : FormalSeries (ZMod 2)) : f + f = 0 := by
  ext n
  rw [formalSeries_coeff_add, formalSeries_coeff_zero]
  generalize f.coeff n = x
  fin_cases x <;> rfl

private theorem charTwo_add_sq (f g : FormalSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [ZMod.card, pow_one] using formalSeries_pow_card_pow_add f g 1

private theorem charTwo_eq_add_zero {a b c : FormalSeries (ZMod 2)} (h : a = b + c) :
    b + a + c = 0 := by
  rw [h]
  calc b + (b + c) + c = (b + b) + (c + c) := by ring
    _ = 0 := by rw [charTwo_add_self, charTwo_add_self, add_zero]

private theorem cartierOp_section_sum_zmod2 (f : FormalSeries (ZMod 2)) :
    f = cartierOp 2 0 f ^ 2 + seriesX * cartierOp 2 1 f ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (cartierOp_section_semilinear_and_iter (F := ZMod 2)).section_sum f
  rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one] at h
  exact h

private theorem cartierOp_two_comp_coeff {R : Type*} (r s : ℕ) (f : FormalSeries R) (n : ℕ) :
    (cartierOp 2 s (cartierOp 2 r f)).coeff n = f.coeff (4 * n + (2 * s + r)) := by
  dsimp only [cartierOp]
  congr 1
  omega

private def allOnesZMod2 : FormalSeries (ZMod 2) := ⟨fun _ => 1⟩

private theorem one_add_seriesX_mul_allOnes :
    (1 + seriesX (R := ZMod 2)) * allOnesZMod2 = 1 := by
  ext n
  rw [add_mul, one_mul, formalSeries_coeff_add, formalSeries_coeff_one]
  have h1 : (seriesX * allOnesZMod2).coeff n = if 1 ≤ n then 1 else 0 := by
    simpa only [pow_one, allOnesZMod2] using coeff_seriesX_pow_mul (R := ZMod 2) 1 allOnesZMod2 n
  rw [h1]
  cases n with
  | zero =>
    have hnot : ¬ (1 ≤ 0) := by omega
    simp only [↓reduceIte, hnot, add_zero]
    rfl
  | succ m =>
    have hle : 1 ≤ m + 1 := Nat.succ_pos m
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hle, hne, ↓reduceIte, allOnesZMod2]
    rfl

private theorem zmod2_one_add_one_poly : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_zero]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    rfl
  · simp only [hn, ↓reduceIte, add_zero]

private theorem natTrailingDegree_sq {R : Type*} [Semiring R] [NoZeroDivisors R]
    {p : Polynomial R} (hp : p ≠ 0) :
    (p ^ 2).natTrailingDegree = 2 * p.natTrailingDegree := by
  rw [sq, Polynomial.natTrailingDegree_mul hp hp, two_mul]

private theorem no_quad_poly_sol_odd_shift {k : ℕ} (hk : 1 ≤ k) {q : Polynomial (ZMod 2)}
    (hq0 : q.coeff 0 ≠ 0) (a c : Polynomial (ZMod 2)) (hc : c ≠ 0)
    (heq : Polynomial.X ^ (2 * k + 1) * a ^ 2 + Polynomial.X ^ (2 * k) * a * c + q * c ^ 2 = 0) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_ne : q ≠ 0 := fun h => hq0 (by rw [h, Polynomial.coeff_zero])
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have ht3_ne : q * c ^ 2 ≠ 0 := mul_ne_zero hq_ne hc2_ne
  by_cases ha : a = 0
  · subst ha
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add] at heq
    exact ht3_ne heq
  · -- Compare trailing degrees of the three summands; parity forces a unique strict minimum.
    have hX1_ne : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k + 1) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have hX2_ne : (Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have ht1_ne : Polynomial.X ^ (2 * k + 1) * a ^ 2 ≠ 0 := mul_ne_zero hX1_ne (pow_ne_zero 2 ha)
    have ht2_ne : Polynomial.X ^ (2 * k) * a * c ≠ 0 := mul_ne_zero (mul_ne_zero hX2_ne ha) hc
    set va := a.natTrailingDegree
    set vc := c.natTrailingDegree
    have ho1 : (Polynomial.X ^ (2 * k + 1) * a ^ 2).natTrailingDegree = 2 * k + 1 + 2 * va := by
      rw [Polynomial.natTrailingDegree_mul hX1_ne (pow_ne_zero 2 ha),
        Polynomial.natTrailingDegree_X_pow, natTrailingDegree_sq ha]
    have ho2 : (Polynomial.X ^ (2 * k) * a * c).natTrailingDegree = 2 * k + va + vc := by
      rw [Polynomial.natTrailingDegree_mul (mul_ne_zero hX2_ne ha) hc,
        Polynomial.natTrailingDegree_mul hX2_ne ha, Polynomial.natTrailingDegree_X_pow]
    have ho3 : (q * c ^ 2).natTrailingDegree = 2 * vc := by
      rw [Polynomial.natTrailingDegree_mul hq_ne hc2_ne,
        Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hq0),
        natTrailingDegree_sq hc, zero_add]
    have hmin_contra : ∀ u v w : Polynomial (ZMod 2),
        u ≠ 0 → u + v + w = 0 →
        u.natTrailingDegree < v.natTrailingDegree →
        u.natTrailingDegree < w.natTrailingDegree → False := fun u v w hu hsum huv huw => by
      have h0 := congrArg (fun p => p.coeff u.natTrailingDegree) hsum
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree huv,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree huw, add_zero, add_zero] at h0
      exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hu) h0
    have hstrict :
        (2 * k + 1 + 2 * va < 2 * k + va + vc ∧ 2 * k + 1 + 2 * va < 2 * vc) ∨
        (2 * k + va + vc < 2 * k + 1 + 2 * va ∧ 2 * k + va + vc < 2 * vc) ∨
        (2 * vc < 2 * k + 1 + 2 * va ∧ 2 * vc < 2 * k + va + vc) := by
      omega
    rcases hstrict with ⟨h12, h13⟩ | ⟨h21, h23⟩ | ⟨h31, h32⟩
    · exact hmin_contra _ _ _ ht1_ne heq (by omega) (by omega)
    · exact hmin_contra (Polynomial.X ^ (2 * k) * a * c) (Polynomial.X ^ (2 * k + 1) * a ^ 2)
        (q * c ^ 2) ht2_ne (by linear_combination heq) (by omega) (by omega)
    · exact hmin_contra (q * c ^ 2) (Polynomial.X ^ (2 * k + 1) * a ^ 2)
        (Polynomial.X ^ (2 * k) * a * c) ht3_ne (by linear_combination heq) (by omega) (by omega)

private theorem not_isRationalSeries_of_odd_shift_quad {k m : ℕ} (hk : 1 ≤ k)
    {S : FormalSeries (ZMod 2)}
    (hquad : (1 + seriesX) ^ (2 * k + 1) * S ^ 2 + (1 + seriesX) ^ (2 * k) * S +
      seriesX ^ m = 0) :
    ¬ IsRationalSeries S := by
  rintro ⟨A, C, hC_ne, hCA⟩
  -- Clear denominators `C * S = A` and shift `X ↦ X + 1` so `1 + X` becomes `X`.
  have hpoly0 :
      (1 + Polynomial.X) ^ (2 * k + 1) * A ^ 2 + (1 + Polynomial.X) ^ (2 * k) * A * C +
        Polynomial.X ^ m * C ^ 2 = 0 := by
    apply (polyToSeries_spec (R := ZMod 2)).injective
    rw [map_zero, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      map_pow, map_pow, map_pow, map_add, map_one,
      (polyToSeries_spec (R := ZMod 2)).map_X, ← hCA]
    have hfactor :
        (1 + seriesX) ^ (2 * k + 1) * (polyToSeries C * S) ^ 2 +
            (1 + seriesX) ^ (2 * k) * (polyToSeries C * S) * polyToSeries C +
            seriesX ^ m * polyToSeries C ^ 2 =
          polyToSeries C ^ 2 *
            ((1 + seriesX) ^ (2 * k + 1) * S ^ 2 + (1 + seriesX) ^ (2 * k) * S +
              seriesX ^ m) := by
      ring
    rw [hfactor, hquad, mul_zero]
  let a := A.comp (Polynomial.X + 1)
  let c := C.comp (Polynomial.X + 1)
  have h1X : (1 + Polynomial.X : Polynomial (ZMod 2)).comp (Polynomial.X + 1) = Polynomial.X := by
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    calc (1 : Polynomial (ZMod 2)) + (Polynomial.X + 1) = (1 + 1) + Polynomial.X := by ring
      _ = Polynomial.X := by rw [zmod2_one_add_one_poly, zero_add]
  have hc_ne : c ≠ 0 := fun hc0 => hC_ne <| by
    have hinv : (C.comp (Polynomial.X + 1)).comp (Polynomial.X + 1) = C := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
      have hX : (Polynomial.X + 1 : Polynomial (ZMod 2)) + 1 = Polynomial.X := by
        rw [add_assoc, zmod2_one_add_one_poly, add_zero]
      rw [hX, Polynomial.comp_X]
    dsimp only [c] at hc0
    rw [← hinv, hc0, Polynomial.zero_comp]
  have hcomp := congrArg (fun p => p.comp (Polynomial.X + 1)) hpoly0
  rw [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, h1X,
    Polynomial.X_comp] at hcomp
  have hq0 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ m).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow]
    exact one_ne_zero
  exact no_quad_poly_sol_odd_shift hk hq0 a c hc_ne hcomp

private theorem isAlgebraicSeries_of_odd_shift_quad {k m : ℕ} {S : FormalSeries (ZMod 2)}
    (hquad : (1 + seriesX) ^ (2 * k + 1) * S ^ 2 + (1 + seriesX) ^ (2 * k) * S +
      seriesX ^ m = 0) :
    IsAlgebraicSeries S := by
  have ha : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k + 1)) ≠ 0 := fun h0 => by
    have hzero : ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * k + 1)).coeff 0 = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow] at hzero
    exact one_ne_zero hzero
  refine isAlgebraicSeries_of_trinomial_eq (a := (1 + Polynomial.X) ^ (2 * k + 1))
    (b := (1 + Polynomial.X) ^ (2 * k)) (c := Polynomial.X ^ m) (d := 2) (le_refl 2) ha ?_
  simpa only [map_pow, map_add, map_one, (polyToSeries_spec (R := ZMod 2)).map_X] using hquad

end CharTwoHelpers

/-! ### Thue–Morse series -/

/-- Thue–Morse binary parity sequence `tmBit n ∈ ZMod 2` (parity of binary digit sum of `n`). -/
@[expose] def tmBit : ℕ → ZMod 2 := fun n => ((Nat.digits 2 n).sum : ZMod 2)

/-- Formal power series of the Thue–Morse sequence over `ZMod 2`. -/
@[expose] def tmSeries : FormalSeries (ZMod 2) := ⟨tmBit⟩

/-- Bundled recurrence, exact quadratic equation, 2-state `2`-automaticity, and irrationality of
the Thue–Morse series over `(ZMod 2)[X]`. -/
structure ThueMorseSpec : Prop where
  /-- Initial value `tmBit 0 = 0`. -/
  bit_zero : tmBit 0 = 0
  /-- Even decimation `tmBit (2 * n) = tmBit n`. -/
  bit_two_mul : ∀ n : ℕ, tmBit (2 * n) = tmBit n
  /-- Odd decimation `tmBit (2 * n + 1) = tmBit n + 1`. -/
  bit_two_mul_add_one : ∀ n : ℕ, tmBit (2 * n + 1) = tmBit n + 1
  /-- Exact quadratic equation `(1 + X)^3 * T^2 + (1 + X)^2 * T + X = 0`. -/
  quad_eq : (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX = 0
  /-- `tmSeries` is algebraic over `(ZMod 2)[X]`. -/
  isAlgebraic :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries tmSeries
  /-- `tmBit` is computed by a 2-state LSD `2`-DFAO. -/
  exists_automaton :
    ∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 2), ∀ n : ℕ, A.evalNat n = tmBit n
  /-- `tmSeries` is not rational over `(ZMod 2)[X]`. -/
  not_isRational :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsRationalSeries tmSeries

/-- Thue–Morse recurrence, exact quadratic equation `(1 + X)^3 * T^2 + (1 + X)^2 * T + X = 0`,
2-state `2`-automaticity, and irrationality over `(ZMod 2)[X]`. -/
theorem tmSeries_algebraic_and_not_rational : ThueMorseSpec := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Verify the binary-digit-sum parity recurrence.
  have htm0 : tmBit 0 = 0 := by
    dsimp only [tmBit]
    rw [Nat.digits_zero]
    rfl
  have h2n : ∀ n : ℕ, tmBit (2 * n) = tmBit n := fun n => by
    by_cases hn : n = 0
    · subst hn
      rfl
    · dsimp only [tmBit]
      have hd : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
        have := Nat.digits_add 2 (by omega) 0 n (by omega) (Or.inr hn)
        simpa only [zero_add] using this
      rw [hd, List.sum_cons, zero_add]
  have h2n1 : ∀ n : ℕ, tmBit (2 * n + 1) = tmBit n + 1 := fun n => by
    dsimp only [tmBit]
    have hd : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
      have := Nat.digits_add 2 (by omega) 1 n (by omega) (Or.inl (by omega))
      simpa only [add_comm 1 (2 * n)] using this
    rw [hd, List.sum_cons, Nat.cast_add, Nat.cast_one, add_comm]
  -- Derive the exact quadratic equation from the 2-section Cartier decomposition.
  have hquad :
      (1 + seriesX) ^ 3 * tmSeries ^ 2 + (1 + seriesX) ^ 2 * tmSeries + seriesX = 0 := by
    have hc0 : cartierOp 2 0 tmSeries = tmSeries := FormalSeries.ext <| funext h2n
    have hc1 : cartierOp 2 1 tmSeries = tmSeries + allOnesZMod2 := FormalSeries.ext <| funext h2n1
    have hsec := cartierOp_section_sum_zmod2 tmSeries
    rw [hc0, hc1, charTwo_add_sq] at hsec
    have hmul := congrArg (fun s => (1 + seriesX) ^ 2 * s) hsec
    have hmul_rhs :
        (1 + seriesX) ^ 2 * (tmSeries ^ 2 + seriesX * (tmSeries ^ 2 + allOnesZMod2 ^ 2)) =
          (1 + seriesX) ^ 3 * tmSeries ^ 2 + seriesX := by
      have hall2 : (1 + seriesX) ^ 2 * allOnesZMod2 ^ 2 = 1 := by
        rw [← mul_pow, one_add_seriesX_mul_allOnes, one_pow]
      calc (1 + seriesX) ^ 2 * (tmSeries ^ 2 + seriesX * (tmSeries ^ 2 + allOnesZMod2 ^ 2))
          = (1 + seriesX) ^ 2 * (1 + seriesX) * tmSeries ^ 2 +
              seriesX * ((1 + seriesX) ^ 2 * allOnesZMod2 ^ 2) := by ring
        _ = (1 + seriesX) ^ 3 * tmSeries ^ 2 + seriesX := by
            rw [hall2, mul_one]
            ring
    rw [hmul_rhs] at hmul
    exact charTwo_eq_add_zero hmul
  -- Construct the 2-state parity-flipping LSD automaton and assemble `ThueMorseSpec`.
  refine
    { bit_zero := htm0
      bit_two_mul := h2n
      bit_two_mul_add_one := h2n1
      quad_eq := hquad
      isAlgebraic :=
        isAlgebraicSeries_of_odd_shift_quad (k := 1) (m := 1) (by simpa only [pow_one] using hquad)
      exists_automaton := ?_
      not_isRational :=
        not_isRationalSeries_of_odd_shift_quad (k := 1) (m := 1) (le_refl 1)
          (by simpa only [pow_one] using hquad) }
  let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 2) :=
    { start := 0
      step := fun s d => if d.val = 0 then s else ⟨1 - s.val, by omega⟩
      out := fun s => (s.val : ZMod 2)
      zero_out := fun _ => by
        dsimp only
        simp only [↓reduceIte] }
  have hfold := foldl_natDigitsLSD_two_eq A (fun s n => A.out s + tmBit n)
    (fun s => by rw [htm0, add_zero])
    (fun m s => by
      constructor
      · intro _
        rw [h2n m]
        rfl
      · have hstep1 : A.out (A.step s ⟨1, by omega⟩) = A.out s + 1 := by
          dsimp only [A]
          simp only [Nat.one_ne_zero, ↓reduceIte]
          fin_cases s <;> rfl
        rw [hstep1, h2n1 m]
        ring)
  refine ⟨A, fun n => ?_⟩
  dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits]
  rw [hfold n A.start]
  change (0 : ZMod 2) + tmBit n = tmBit n
  rw [zero_add]

/-! ### Rudin–Shapiro series -/

/-- Rudin–Shapiro (W. Rudin 1959; H. S. Shapiro 1951) sequence `rudinShapiroBit n ∈ ZMod 2`
(parity of occurrences of `11` in binary `n`). -/
@[expose] def rudinShapiroBit : ℕ → ZMod 2 :=
  fun n => (((Finset.range n).filter fun k => (n / 2 ^ k) % 4 = 3).card : ZMod 2)

/-- Formal power series of the Rudin–Shapiro sequence over `ZMod 2`. -/
@[expose] def rudinShapiroSeries : FormalSeries (ZMod 2) := ⟨rudinShapiroBit⟩

private theorem rudinShapiroBit_filter_eq {n M : ℕ} (hM : n ≤ M) :
    (Finset.range M).filter (fun k => (n / 2 ^ k) % 4 = 3) =
      (Finset.range n).filter (fun k => (n / 2 ^ k) % 4 = 3) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hk⟩
    refine ⟨?_, hk⟩
    by_contra hge
    have hpow : n < 2 ^ k := lt_of_lt_of_le (Nat.lt_two_pow_self (n := n))
      (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.div_eq_of_lt hpow] at hk
    omega
  · rintro ⟨hk1, hk2⟩
    exact ⟨lt_of_lt_of_le hk1 hM, hk2⟩

private theorem rudinShapiroBit_two_mul_add (m b : ℕ) (hb : b < 2) :
    rudinShapiroBit (2 * m + b) =
      rudinShapiroBit m + if (2 * m + b) % 4 = 3 then 1 else 0 := by
  dsimp only [rudinShapiroBit]
  let S := (Finset.range (2 * m + b + 1)).filter (fun k => ((2 * m + b) / 2 ^ k) % 4 = 3)
  let T := (Finset.range (2 * m + b)).filter (fun k => (m / 2 ^ k) % 4 = 3)
  have hS_eq : (Finset.range (2 * m + b)).filter (fun k => ((2 * m + b) / 2 ^ k) % 4 = 3) = S :=
    (rudinShapiroBit_filter_eq (by omega)).symm
  have hT_eq : (Finset.range m).filter (fun k => (m / 2 ^ k) % 4 = 3) = T :=
    (rudinShapiroBit_filter_eq (by omega)).symm
  rw [hS_eq, hT_eq]
  have hdiv_succ : ∀ k : ℕ, (2 * m + b) / 2 ^ (k + 1) = m / 2 ^ k := fun k => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb,
      add_zero]
  have hS_split : S = (if (2 * m + b) % 4 = 3 then ({0} : Finset ℕ) else ∅) ∪ T.image (· + 1) := by
    ext k
    simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.succ_ne_zero, and_false, exists_false, or_false,
        Nat.succ_pos, true_and]
      by_cases h3 : (2 * m + b) % 4 = 3
      · simp only [h3, ↓reduceIte, Finset.mem_singleton]
      · simp only [h3, ↓reduceIte, Finset.notMem_empty]
    | succ j =>
      have hnot0 : j + 1 ∉ (if (2 * m + b) % 4 = 3 then ({0} : Finset ℕ) else ∅) := by
        split_ifs
        · simp only [Finset.mem_singleton, Nat.succ_ne_zero, not_false_eq_true]
        · exact Finset.notMem_empty _
      simp only [hnot0, false_or, hdiv_succ, Nat.add_right_cancel_iff, exists_eq_right]
      constructor
      · rintro ⟨hj, h3⟩
        exact ⟨by omega, h3⟩
      · rintro ⟨hj, h3⟩
        exact ⟨by omega, h3⟩
  have hdisj :
      Disjoint (if (2 * m + b) % 4 = 3 then ({0} : Finset ℕ) else ∅) (T.image (· + 1)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    split_ifs at hx
    · exact Nat.succ_ne_zero j (Finset.mem_singleton.mp hx)
    · exact Finset.notMem_empty _ hx
  rw [hS_split, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective T (fun _ _ h => Nat.succ.inj h), Nat.cast_add, add_comm]
  congr 1
  by_cases h3 : (2 * m + b) % 4 = 3
  · simp only [h3, ↓reduceIte, Finset.card_singleton, Nat.cast_one]
  · simp only [h3, ↓reduceIte, Finset.card_empty, Nat.cast_zero]

/-- Bundled recurrence, exact quadratic equation, 4-state `2`-automaticity, and irrationality of
the Rudin–Shapiro series over `(ZMod 2)[X]`. -/
structure RudinShapiroSpec : Prop where
  /-- Initial value `rudinShapiroBit 0 = 0`. -/
  bit_zero : rudinShapiroBit 0 = 0
  /-- Even decimation `rudinShapiroBit (2 * n) = rudinShapiroBit n`. -/
  bit_two_mul : ∀ n : ℕ, rudinShapiroBit (2 * n) = rudinShapiroBit n
  /-- `4n + 1` decimation `rudinShapiroBit (4 * n + 1) = rudinShapiroBit n`. -/
  bit_four_mul_add_one : ∀ n : ℕ, rudinShapiroBit (4 * n + 1) = rudinShapiroBit n
  /-- `4n + 3` decimation `rudinShapiroBit (4 * n + 3) = rudinShapiroBit (2 * n + 1) + 1`. -/
  bit_four_mul_add_three : ∀ n : ℕ, rudinShapiroBit (4 * n + 3) = rudinShapiroBit (2 * n + 1) + 1
  /-- Exact quadratic equation `(1 + X)^5 * R^2 + (1 + X)^4 * R + X^3 = 0`. -/
  quad_eq :
    (1 + seriesX) ^ 5 * rudinShapiroSeries ^ 2 + (1 + seriesX) ^ 4 * rudinShapiroSeries +
      seriesX ^ 3 = 0
  /-- `rudinShapiroSeries` is algebraic over `(ZMod 2)[X]`. -/
  isAlgebraic :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries rudinShapiroSeries
  /-- `rudinShapiroBit` is computed by a 4-state LSD `2`-DFAO. -/
  exists_automaton :
    ∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 4),
      ∀ n : ℕ, A.evalNat n = rudinShapiroBit n
  /-- `rudinShapiroSeries` is not rational over `(ZMod 2)[X]`. -/
  not_isRational :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsRationalSeries rudinShapiroSeries

/-- W. Rudin (1959) and H. S. Shapiro (1951) recurrence, exact quadratic equation
`(1 + X)^5 * R^2 + (1 + X)^4 * R + X^3 = 0`, 4-state `2`-automaticity, and irrationality over
`(ZMod 2)[X]`. -/
theorem rudinShapiroSeries_algebraic_and_not_rational : RudinShapiroSpec := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Derive the base-2 / base-4 decimation recurrences.
  have hrs0 : rudinShapiroBit 0 = 0 := by
    dsimp only [rudinShapiroBit]
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
  have h2n : ∀ n : ℕ, rudinShapiroBit (2 * n) = rudinShapiroBit n := fun n => by
    have h := rudinShapiroBit_two_mul_add n 0 (by omega)
    have hne : (2 * n) % 4 ≠ 3 := by omega
    simpa only [add_zero, hne, ↓reduceIte] using h
  have h4n1 : ∀ n : ℕ, rudinShapiroBit (4 * n + 1) = rudinShapiroBit n := fun n => by
    have h := rudinShapiroBit_two_mul_add (2 * n) 1 (by omega)
    have hne : (2 * (2 * n) + 1) % 4 ≠ 3 := by omega
    have h4 : 2 * (2 * n) + 1 = 4 * n + 1 := by omega
    rw [h4] at h hne
    simpa only [hne, ↓reduceIte, add_zero, h2n] using h
  have h4n3 : ∀ n : ℕ, rudinShapiroBit (4 * n + 3) = rudinShapiroBit (2 * n + 1) + 1 := fun n => by
    have h := rudinShapiroBit_two_mul_add (2 * n + 1) 1 (by omega)
    have h3 : (2 * (2 * n + 1) + 1) % 4 = 3 := by omega
    have h4 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
    rw [h4] at h h3
    simpa only [h3, ↓reduceIte] using h
  -- Eliminate `R1 = Λ_{2, 1}(R)` from the 2-section Cartier equations to get the quadratic.
  have hquad :
      (1 + seriesX) ^ 5 * rudinShapiroSeries ^ 2 + (1 + seriesX) ^ 4 * rudinShapiroSeries +
        seriesX ^ 3 = 0 := by
    let R := rudinShapiroSeries
    let R1 := cartierOp 2 1 R
    have hR0 : cartierOp 2 0 R = R := FormalSeries.ext <| funext h2n
    have hR10 : cartierOp 2 0 R1 = R :=
      FormalSeries.ext <| funext fun n => (cartierOp_two_comp_coeff 1 0 R n).trans (h4n1 n)
    have hR11 : cartierOp 2 1 R1 = R1 + allOnesZMod2 :=
      FormalSeries.ext <| funext fun n => (cartierOp_two_comp_coeff 1 1 R n).trans (h4n3 n)
    have hsecR := cartierOp_section_sum_zmod2 R
    rw [hR0] at hsecR
    have hsecR1 := cartierOp_section_sum_zmod2 R1
    rw [hR10, hR11, charTwo_add_sq] at hsecR1
    have hR1_eq : R1 = R + seriesX * allOnesZMod2 ^ 2 := by
      calc R1 = R ^ 2 + seriesX * (R1 ^ 2 + allOnesZMod2 ^ 2) := hsecR1
        _ = (R ^ 2 + seriesX * R1 ^ 2) + seriesX * allOnesZMod2 ^ 2 := by ring
        _ = R + seriesX * allOnesZMod2 ^ 2 := by rw [← hsecR]
    have hR_eq : R = (1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4 := by
      calc R = R ^ 2 + seriesX * (R + seriesX * allOnesZMod2 ^ 2) ^ 2 := by
            conv_lhs => rw [hsecR]
            change R ^ 2 + seriesX * R1 ^ 2 = _
            rw [hR1_eq]
        _ = R ^ 2 + seriesX * (R ^ 2 + (seriesX * allOnesZMod2 ^ 2) ^ 2) := by
            rw [charTwo_add_sq]
        _ = (1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4 := by ring
    have hmul := congrArg (fun s => (1 + seriesX) ^ 4 * s) hR_eq
    have hmul_rhs :
        (1 + seriesX) ^ 4 * ((1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4) =
          (1 + seriesX) ^ 5 * R ^ 2 + seriesX ^ 3 := by
      have hall4 : (1 + seriesX) ^ 4 * allOnesZMod2 ^ 4 = 1 := by
        rw [← mul_pow, one_add_seriesX_mul_allOnes, one_pow]
      calc (1 + seriesX) ^ 4 * ((1 + seriesX) * R ^ 2 + seriesX ^ 3 * allOnesZMod2 ^ 4)
          = (1 + seriesX) ^ 4 * (1 + seriesX) * R ^ 2 +
              seriesX ^ 3 * ((1 + seriesX) ^ 4 * allOnesZMod2 ^ 4) := by ring
        _ = (1 + seriesX) ^ 5 * R ^ 2 + seriesX ^ 3 := by
            rw [hall4, mul_one]
            ring
    rw [hmul_rhs] at hmul
    exact charTwo_eq_add_zero hmul
  -- Construct the 4-state LSD automaton tracking `(parity, previous-bit-is-1)`.
  refine
    { bit_zero := hrs0
      bit_two_mul := h2n
      bit_four_mul_add_one := h4n1
      bit_four_mul_add_three := h4n3
      quad_eq := hquad
      isAlgebraic := isAlgebraicSeries_of_odd_shift_quad (k := 2) (m := 3) hquad
      exists_automaton := ?_
      not_isRational := not_isRationalSeries_of_odd_shift_quad (k := 2) (m := 3) (by omega) hquad }
  let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 4) :=
    { start := 0
      step := fun s d =>
        if d.val = 0 then ⟨(s.val / 2) * 2, Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 2) s.isLt⟩
        else
          let par := (s.val / 2 + s.val % 2) % 2
          ⟨par * 2 + 1, by omega⟩
      out := fun s => ((s.val / 2 : ℕ) : ZMod 2)
      zero_out := fun s => by
        dsimp only
        simp only [↓reduceIte]
        congr 1
        have := s.isLt
        omega }
  have hfold := foldl_natDigitsLSD_two_eq A
    (fun s n => A.out s + (if s.val % 2 = 1 ∧ n % 2 = 1 then 1 else 0) + rudinShapiroBit n)
    (fun s => by
      rw [hrs0]
      simp only [Nat.zero_mod, Nat.zero_ne_one, and_false, ↓reduceIte, add_zero])
    (fun m s => by
      constructor
      · intro _
        have hstep_out : A.out (A.step s ⟨0, by omega⟩) = A.out s := A.zero_out s
        have hstep_mod : (A.step s ⟨0, by omega⟩).val % 2 = 0 := by
          dsimp only [A]
          simp only [↓reduceIte]
          omega
        have hm2 : (2 * m) % 2 = 0 := by omega
        rw [hstep_out, hstep_mod, hm2, h2n m]
        simp only [Nat.zero_ne_one, false_and, and_false, ↓reduceIte]
      · have hstep_out : A.out (A.step s ⟨1, by omega⟩) =
            A.out s + (if s.val % 2 = 1 then 1 else 0) := by
          dsimp only [A]
          simp only [Nat.one_ne_zero, ↓reduceIte]
          fin_cases s <;> rfl
        have hstep_mod : (A.step s ⟨1, by omega⟩).val % 2 = 1 := by
          dsimp only [A]
          simp only [Nat.one_ne_zero, ↓reduceIte]
          omega
        have hm2 : (2 * m + 1) % 2 = 1 := by omega
        have hiff : m % 2 = 1 ↔ (2 * m + 1) % 4 = 3 := by omega
        rw [hstep_out, hstep_mod, hm2, rudinShapiroBit_two_mul_add m 1 (by omega)]
        simp only [true_and, and_true, hiff]
        ring)
  refine ⟨A, fun n => ?_⟩
  dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits]
  rw [hfold n A.start]
  have h0 : A.out A.start = 0 := by
    dsimp only [A]
    rfl
  have hm0 : A.start.val % 2 = 0 := by
    dsimp only [A]
    rfl
  rw [h0, hm0]
  simp only [Nat.zero_ne_one, false_and, ↓reduceIte, zero_add]

/-! ### Baum–Sweet series -/

/-- L. E. Baum & M. M. Sweet's (1976) sequence `baumSweetBit n ∈ ZMod 2` (`1` iff the binary
expansion of `n` contains no maximal block of `0` digits of odd length, with `baumSweetBit 0 = 1`).
-/
@[expose] def baumSweetBit (n : ℕ) : ZMod 2 :=
  Nat.rec (motive := fun _ => ℕ → ZMod 2)
    (fun _ => 1)
    (fun _ ih m =>
      match m with
      | 0 => 1
      | k + 1 =>
        if (k + 1) % 2 = 1 then ih ((k + 1) / 2)
        else if (k + 1) % 4 = 0 then ih ((k + 1) / 4)
        else 0)
    n n

private def baumSweetBitFuel : ℕ → ℕ → ZMod 2 :=
  Nat.rec (motive := fun _ => ℕ → ZMod 2)
    (fun _ => 1)
    (fun _ ih m =>
      match m with
      | 0 => 1
      | k + 1 =>
        if (k + 1) % 2 = 1 then ih ((k + 1) / 2)
        else if (k + 1) % 4 = 0 then ih ((k + 1) / 4)
        else 0)

private theorem baumSweetBitFuel_indep :
    ∀ fuel1 fuel2 m : ℕ, m ≤ fuel1 → m ≤ fuel2 →
      baumSweetBitFuel fuel1 m = baumSweetBitFuel fuel2 m := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 m hm1 _
    have hm0 : m = 0 := by omega
    subst hm0
    cases fuel2 <;> rfl
  | succ f1 ih =>
    intro fuel2 m hm1 hm2
    cases m with
    | zero =>
      cases fuel2 <;> rfl
    | succ k =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        change (if (k + 1) % 2 = 1 then _ else if (k + 1) % 4 = 0 then _ else 0) =
          (if (k + 1) % 2 = 1 then _ else if (k + 1) % 4 = 0 then _ else 0)
        by_cases h1 : (k + 1) % 2 = 1
        · simp only [h1, ↓reduceIte]
          exact ih f2 ((k + 1) / 2) (by omega) (by omega)
        · by_cases h4 : (k + 1) % 4 = 0
          · simp only [h1, h4, ↓reduceIte]
            exact ih f2 ((k + 1) / 4) (by omega) (by omega)
          · simp only [h1, h4, ↓reduceIte]

private theorem baumSweetBit_succ (k : ℕ) :
    baumSweetBit (k + 1) =
      if (k + 1) % 2 = 1 then baumSweetBit ((k + 1) / 2)
      else if (k + 1) % 4 = 0 then baumSweetBit ((k + 1) / 4)
      else 0 := by
  change (if (k + 1) % 2 = 1 then _ else if (k + 1) % 4 = 0 then _ else 0) = _
  by_cases h1 : (k + 1) % 2 = 1
  · simp only [h1, ↓reduceIte]
    exact baumSweetBitFuel_indep k ((k + 1) / 2) ((k + 1) / 2) (by omega) (le_refl _)
  · by_cases h4 : (k + 1) % 4 = 0
    · simp only [h1, h4, ↓reduceIte]
      exact baumSweetBitFuel_indep k ((k + 1) / 4) ((k + 1) / 4) (by omega) (le_refl _)
    · simp only [h1, h4, ↓reduceIte]

/-- Formal power series of the Baum–Sweet sequence over `ZMod 2`. -/
@[expose] def baumSweetSeries : FormalSeries (ZMod 2) := ⟨baumSweetBit⟩

private theorem poly_eq_one_of_isUnit_zmod2 {p : Polynomial (ZMod 2)} (hp : IsUnit p) : p = 1 := by
  rcases Polynomial.isUnit_iff.mp hp with ⟨r, hr, rfl⟩
  have hr1 : r = 1 := by
    have hne : r ≠ 0 := hr.ne_zero
    fin_cases r
    · exact False.elim (hne rfl)
    · rfl
  rw [hr1, map_one]

/-- Bundled recurrence, exact cubic `B^3 + X * B + 1 = 0`, Ore `2`-linearized relation,
algebraicity, and 3-state `2`-automaticity of the Baum–Sweet series over `(ZMod 2)[X]`. -/
structure BaumSweetSpec : Prop where
  /-- Initial value `baumSweetBit 0 = 1`. -/
  bit_zero : baumSweetBit 0 = 1
  /-- Odd decimation `baumSweetBit (2 * n + 1) = baumSweetBit n`. -/
  bit_two_mul_add_one : ∀ n : ℕ, baumSweetBit (2 * n + 1) = baumSweetBit n
  /-- `4n` decimation `baumSweetBit (4 * n) = baumSweetBit n`. -/
  bit_four_mul : ∀ n : ℕ, baumSweetBit (4 * n) = baumSweetBit n
  /-- `4n + 2` decimation `baumSweetBit (4 * n + 2) = 0`. -/
  bit_four_mul_add_two : ∀ n : ℕ, baumSweetBit (4 * n + 2) = 0
  /-- Exact cubic equation `B^3 + X * B + 1 = 0`. -/
  cubic_eq : baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1 = 0
  /-- Ore `2`-linearized relation `B^4 + X * B^2 + B = 0`. -/
  ore_eq : baumSweetSeries ^ 4 + seriesX * baumSweetSeries ^ 2 + baumSweetSeries = 0
  /-- `baumSweetSeries` is algebraic over `(ZMod 2)[X]`. -/
  isAlgebraic :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsAlgebraicSeries baumSweetSeries
  /-- `baumSweetBit` is computed by a 3-state LSD `2`-DFAO. -/
  exists_automaton :
    ∃ A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 3),
      ∀ n : ℕ, A.evalNat n = baumSweetBit n

/-- Baum–Sweet recurrence, exact cubic equation `B^3 + X * B + 1 = 0` in `(ZMod 2)[[X]]`, Ore
`2`-linearized relation `B^4 + X * B^2 + B = 0`, algebraicity, and explicit 3-state
`2`-automaticity. -/
theorem baumSweetSeries_cubic_and_automatic : BaumSweetSpec := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Decimation recurrences for `baumSweetBit`.
  have h2n1 : ∀ n : ℕ, baumSweetBit (2 * n + 1) = baumSweetBit n := fun n => by
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [baumSweetBit_succ]
    simp only [hmod, ↓reduceIte, hdiv]
  have h4n : ∀ n : ℕ, baumSweetBit (4 * n) = baumSweetBit n := fun n => by
    cases n with
    | zero => rfl
    | succ m =>
      have h4 : 4 * (m + 1) = (4 * m + 3) + 1 := by omega
      have hm2 : (4 * m + 3 + 1) % 2 ≠ 1 := by omega
      have hm4 : (4 * m + 3 + 1) % 4 = 0 := by omega
      have hd4 : (4 * m + 3 + 1) / 4 = m + 1 := by omega
      rw [h4, baumSweetBit_succ]
      simp only [hm2, hm4, ↓reduceIte, hd4]
  have h4n2 : ∀ n : ℕ, baumSweetBit (4 * n + 2) = 0 := fun n => by
    have h4 : 4 * n + 2 = (4 * n + 1) + 1 := by omega
    have hm2 : (4 * n + 1 + 1) % 2 ≠ 1 := by omega
    have hm4 : (4 * n + 1 + 1) % 4 ≠ 0 := by omega
    rw [h4, baumSweetBit_succ]
    simp only [hm2, hm4, ↓reduceIte]
  -- Step 2: Ore equation `B^4 + X B^2 + B = 0` and cubic `B^3 + X B + 1 = 0` via Cartier sections.
  have hore : baumSweetSeries ^ 4 + seriesX * baumSweetSeries ^ 2 + baumSweetSeries = 0 := by
    let B := baumSweetSeries
    let B0 := cartierOp 2 0 B
    have hB1 : cartierOp 2 1 B = B := FormalSeries.ext <| funext h2n1
    have hB00 : cartierOp 2 0 B0 = B :=
      FormalSeries.ext <| funext fun n => (cartierOp_two_comp_coeff 0 0 B n).trans (h4n n)
    have hB01 : cartierOp 2 1 B0 = 0 :=
      FormalSeries.ext <| funext fun n => (cartierOp_two_comp_coeff 0 1 B n).trans (h4n2 n)
    have hsecB0 := cartierOp_section_sum_zmod2 B0
    rw [hB00, hB01, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hsecB0
    have hsecB := cartierOp_section_sum_zmod2 B
    rw [hB1] at hsecB
    change B = B0 ^ 2 + seriesX * B ^ 2 at hsecB
    rw [hsecB0] at hsecB
    have hB4 : B = (B ^ 4 + seriesX * B ^ 2) + 0 := by
      rw [add_zero]
      calc B = (B ^ 2) ^ 2 + seriesX * B ^ 2 := hsecB
        _ = B ^ 4 + seriesX * B ^ 2 := by ring
    simpa only [add_zero] using charTwo_eq_add_zero hB4
  have hcubic : baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1 = 0 := by
    have hB_ne : baumSweetSeries ≠ 0 := fun h0 =>
      one_ne_zero (congrArg (fun s => s.coeff 0) h0)
    have hfac : baumSweetSeries * (baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1) = 0 := by
      calc baumSweetSeries * (baumSweetSeries ^ 3 + seriesX * baumSweetSeries + 1)
          = baumSweetSeries ^ 4 + seriesX * baumSweetSeries ^ 2 + baumSweetSeries := by ring
        _ = 0 := hore
    exact (mul_eq_zero.mp hfac).resolve_left hB_ne
  -- Step 3: Explicit cubic algebraicity witness and 3-state LSD automaton.
  have halg : IsAlgebraicSeries baumSweetSeries :=
    isAlgebraicSeries_of_trinomial_eq (a := 1) (b := Polynomial.X) (c := 1) (d := 3)
      (by omega) one_ne_zero
      (by simpa only [map_one, one_mul, (polyToSeries_spec (R := ZMod 2)).map_X] using hcubic)
  refine
    { bit_zero := rfl
      bit_two_mul_add_one := h2n1
      bit_four_mul := h4n
      bit_four_mul_add_two := h4n2
      cubic_eq := hcubic
      ore_eq := hore
      isAlgebraic := halg
      exists_automaton := ?_ }
  let A : FiniteLSDAutomaton 2 (le_refl 2) (ZMod 2) (Fin 3) :=
    { start := 0
      step := fun s d =>
        if d.val = 0 then
          if s.val = 0 then 1 else if s.val = 1 then 0 else 2
        else
          if s.val = 0 then 0 else 2
      out := fun s => if s.val = 2 then 0 else 1
      zero_out := fun s => by fin_cases s <;> rfl }
  let specState : Fin 3 → ℕ → ZMod 2 := fun s n =>
    if s.val = 0 then baumSweetBit n
    else if s.val = 1 then baumSweetBit (2 * n)
    else 0
  have hfold := foldl_natDigitsLSD_two_eq A specState
    (fun s => by fin_cases s <;> rfl)
    (fun m s => by
      constructor
      · intro _
        fin_cases s
        · rfl
        · dsimp only [A, specState]
          simp only [↓reduceIte, Nat.one_ne_zero, Fin.val_zero]
          have h4m : 2 * (2 * m) = 4 * m := by omega
          rw [h4m, h4n m]
        · rfl
      · fin_cases s
        · dsimp only [A, specState]
          simp only [Nat.one_ne_zero, ↓reduceIte, Fin.val_zero]
          exact (h2n1 m).symm
        · dsimp only [A, specState]
          simp only [Nat.one_ne_zero, ↓reduceIte]
          have h4m : 2 * (2 * m + 1) = 4 * m + 2 := by omega
          rw [h4m, h4n2 m]
          rfl
        · rfl)
  refine ⟨A, fun n => ?_⟩
  dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits]
  rw [hfold n A.start]
  rfl

/-- Exact algebraic degree `3` of the Baum–Sweet series: no nonzero polynomial of `Y`-degree `≤ 2`
over `(ZMod 2)[X]` annihilates `baumSweetSeries` (proved via irreducibility of `Y^3 + X Y + 1`
over `FractionRing (Polynomial (ZMod 2))`). -/
theorem baumSweetSeries_not_quadratic
    (P : Polynomial (Polynomial (ZMod 2))) (hP_ne : P ≠ 0) (hP_deg : P.natDegree ≤ 2) :
    evalSeriesPoly P baumSweetSeries ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcubic := baumSweetSeries_cubic_and_automatic.cubic_eq
  set A0 := Polynomial (ZMod 2)
  set K := FractionRing A0
  set L := FractionRing (FormalSeries (ZMod 2))
  set Q0 : Polynomial A0 := Polynomial.X ^ 3 + Polynomial.C Polynomial.X * Polynomial.X + 1
  set Q : Polynomial K := Q0.map (algebraMap A0 K)
  have hQ0_deg1 : (Polynomial.C Polynomial.X * Polynomial.X + 1 : Polynomial A0).degree <
      (Polynomial.X ^ 3 : Polynomial A0).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
  have hQ0_eq : Q0 = Polynomial.X ^ 3 + (Polynomial.C Polynomial.X * Polynomial.X + 1) := by
    dsimp only [Q0]
    ring
  have hQ0_monic : Q0.Monic := by
    rw [hQ0_eq]
    exact (Polynomial.monic_X_pow 3).add_of_left hQ0_deg1
  have hQ0_deg : Q0.natDegree = 3 := by
    rw [hQ0_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hQ0_deg1,
      Polynomial.natDegree_X_pow]
  have hQ_monic : Q.Monic := hQ0_monic.map (algebraMap A0 K)
  have hQ_deg : Q.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A0 K), hQ0_deg]
  -- Show `Q` has no root in `K` via `isInteger_of_is_root_of_monic`.
  have hQ_no_root : ∀ r : K, Q.eval r ≠ 0 := by
    intro r hr
    have haeval : Polynomial.aeval r Q0 = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hr
    obtain ⟨a, ha⟩ := isInteger_of_is_root_of_monic hQ0_monic haeval
    have ha_eq : a ^ 3 + Polynomial.X * a + 1 = 0 := by
      apply IsFractionRing.injective A0 K
      rw [map_zero, map_add, map_add, map_pow, map_mul, map_one, ha]
      simpa only [Q0, map_add, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        map_one] using haeval
    have ha_unit : IsUnit a := by
      refine isUnit_iff_exists_inv.mpr ⟨a ^ 2 + Polynomial.X, ?_⟩
      calc a * (a ^ 2 + Polynomial.X)
          = (a ^ 3 + Polynomial.X * a + 1) + 1 := by
            have h2 : (1 : A0) + 1 = 0 := zmod2_one_add_one_poly
            linear_combination -h2
        _ = 1 := by rw [ha_eq, zero_add]
    have ha1 : a = 1 := poly_eq_one_of_isUnit_zmod2 ha_unit
    rw [ha1, one_pow, mul_one] at ha_eq
    have hX0 : (Polynomial.X : A0) = 0 := by
      calc (Polynomial.X : A0)
          = (1 + 1) + Polynomial.X := by rw [zmod2_one_add_one_poly, zero_add]
        _ = 1 + Polynomial.X + 1 := by ring
        _ = 0 := ha_eq
    exact Polynomial.X_ne_zero hX0
  -- A degree-3 polynomial with no root in `K` is irreducible over `K`.
  have hQ_irred : Irreducible Q := by
    refine ⟨fun hu => ?_, ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro U V hUV
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hU, hV⟩
      have hU_ne : U ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hUV, h0, zero_mul])
      have hV_ne : V ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hUV, h0, mul_zero])
      have hdeg_pos : ∀ W : Polynomial K, W ≠ 0 → ¬ IsUnit W → 1 ≤ W.natDegree := fun W hW hnu => by
        by_contra h0
        have hW0 : W.natDegree = 0 := by omega
        apply hnu
        rw [Polynomial.eq_C_of_natDegree_eq_zero hW0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 =>
          hW (by rw [Polynomial.eq_C_of_natDegree_eq_zero hW0, hc0, map_zero]))
      have hU_pos : 1 ≤ U.natDegree := hdeg_pos U hU_ne hU
      have hV_pos : 1 ≤ V.natDegree := hdeg_pos V hV_ne hV
      have hsum_deg : U.natDegree + V.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul hU_ne hV_ne, ← hUV, hQ_deg]
      have hno_lin : ∀ W : Polynomial K, W ≠ 0 → W.natDegree = 1 → W ∣ Q → False := by
        intro W hW_ne hW1 ⟨T, hQT⟩
        have hWdeg : W.degree = 1 := by
          rw [Polynomial.degree_eq_natDegree hW_ne, hW1]
          rfl
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hWdeg
        exact hQ_no_root r (by rw [hQT, Polynomial.eval_mul, hr.eq_zero, zero_mul])
      have hone : U.natDegree = 1 ∨ V.natDegree = 1 := by omega
      rcases hone with hU1 | hV1
      · exact hno_lin U hU_ne hU1 ⟨V, hUV⟩
      · exact hno_lin V hV_ne hV1 ⟨U, by rw [hUV, mul_comm]⟩
  -- Any nonzero `P` annihilating `baumSweetSeries` must be divisible by `Q`, so `deg P ≥ 3`.
  intro hP_zero
  set PK : Polynomial K := P.map (algebraMap A0 K)
  have hPK_ne : PK ≠ 0 := fun h0 =>
    hP_ne (Polynomial.map_injective _ (IsFractionRing.injective A0 K)
      (h0.trans (Polynomial.map_zero _).symm))
  have hPK_deg : PK.natDegree ≤ 2 := le_trans Polynomial.natDegree_map_le hP_deg
  set xL : L := algebraMap (FormalSeries (ZMod 2)) L baumSweetSeries
  have hPK_aeval : Polynomial.aeval xL PK = 0 := by
    rw [algebraMap_series_eval P baumSweetSeries, hP_zero, map_zero]
  have hQ_aeval : Polynomial.aeval xL Q = 0 := by
    rw [algebraMap_series_eval Q0 baumSweetSeries]
    have hQ0_eval : evalSeriesPoly Q0 baumSweetSeries = 0 := by
      dsimp only [evalSeriesPoly, Q0]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one,
        (polyToSeries_spec (R := ZMod 2)).map_X]
      exact hcubic
    rw [hQ0_eval, map_zero]
  set G := EuclideanDomain.gcd Q PK
  have hG_aeval : Polynomial.aeval xL G = 0 := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Q PK
    change G = Q * EuclideanDomain.gcdA Q PK + PK * EuclideanDomain.gcdB Q PK at hbez
    rw [hbez, map_add, map_mul, map_mul, hQ_aeval, hPK_aeval, zero_mul, zero_mul, add_zero]
  obtain ⟨H, hGH⟩ := EuclideanDomain.gcd_dvd_left Q PK
  change Q = G * H at hGH
  rcases hQ_irred.isUnit_or_isUnit hGH with hG_unit | hH_unit
  · have hGC : G = Polynomial.C (G.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hG_unit)
    have hc0 : G.coeff 0 ≠ 0 := fun h => hG_unit.ne_zero (by rw [hGC, h, map_zero])
    rw [hGC, Polynomial.aeval_C] at hG_aeval
    exact hc0 ((algebraMap K L).injective (by rw [hG_aeval, map_zero]))
  · obtain ⟨W, hW⟩ := EuclideanDomain.gcd_dvd_right Q PK
    rcases hH_unit.exists_right_inv with ⟨Hi, hHi⟩
    have hQ_dvd_PK : Q ∣ PK := ⟨Hi * W, by
      calc PK = G * W := hW
        _ = G * (H * Hi) * W := by rw [hHi, mul_one]
        _ = (G * H) * (Hi * W) := by ring
        _ = Q * (Hi * W) := by rw [hGH]⟩
    have hdeg_le : Q.natDegree ≤ PK.natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd_PK hPK_ne
    omega

/-- The Baum–Sweet series is not rational over `(ZMod 2)[X]`. -/
theorem not_isRationalSeries_baumSweetSeries :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsRationalSeries baumSweetSeries := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨A, B, hB_ne, hBA⟩
  let P : Polynomial (Polynomial (ZMod 2)) := Polynomial.C B * Polynomial.X - Polynomial.C A
  have hP_ne : P ≠ 0 := fun h0 => by
    have h1 := congrArg (fun q => q.coeff 1) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
      sub_zero, Polynomial.coeff_zero] at h1
    exact hB_ne h1
  have hP_deg : P.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hn1 : n ≠ 1 := by omega
    have hn0 : n ≠ 0 := by omega
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp only [hn1, hn0, ↓reduceIte, sub_self]
  have hP_zero : evalSeriesPoly P baumSweetSeries = 0 := by
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hBA, sub_self]
  exact baumSweetSeries_not_quadratic P hP_ne hP_deg hP_zero

end Cslib.RingTheory.ChristolAutomaticSeries
