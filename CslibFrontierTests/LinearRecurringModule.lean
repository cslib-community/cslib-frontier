/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringModule
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# Tests for the polynomial descriptions of linear recurring sequences

The primitive polynomial `f = X ^ 4 + X + 1` over `𝔽₂` (code `19`):

* its impulse response `000100110101111…` has period word `31432`, and a minimal-polynomial
  certificate shows that `f` generates it; it is the output of the Galois register from the
  state `1`;
* its generating function is `X ^ 3 / (1 + X ^ 3 + X ^ 4)`, with the reciprocal polynomial
  `f* = 1 + X ^ 3 + X ^ 4` (code `25`);
* the Galois states `Xⁿ mod f`, `n < 16`, have codes `1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15,
  13, 9, 1`, computed by `Cslib.modBits` in the kernel;
* `X` has order `15` modulo `f`, so the impulse response has least period `15`.

The period word, the Hankel inverse and the orbit were computed by an untrusted script.
-/

public section

namespace CslibFrontierTests.LinearRecurringModule

open Polynomial Cslib Cslib.LinearRecurringSeq AdjoinRoot
open scoped PowerSeries

/-- `f = X ^ 4 + X + 1`, with code `19 = 0b10011`. -/
noncomputable abbrev f : (ZMod 2)[X] := polyOfCode 19

/-- The coefficient list of `f`. -/
theorem bits_nineteen : Nat.bits 19 = [true, true, false, false] ++ [true] := by decide +kernel

/-- `f` as a coefficient list with top coefficient `1`, the form `modBits` takes. -/
theorem f_eq_polyOfBits : f = polyOfBits ([true, true, false, false] ++ [true]) := by
  rw [← bits_nineteen, polyOfBits_bits]

/-- `f` has degree `4`. -/
theorem natDegree_f : f.natDegree = 4 := by
  rw [f_eq_polyOfBits, natDegree_polyOfBits_append_true]
  rfl

/-- `f` is monic. -/
theorem monic_f : f.Monic :=
  monic_of_ne_zero (f_eq_polyOfBits ▸ polyOfBits_ne_zero_of_mem (by simp))

/-! ### The impulse response -/

/-- The impulse response of `f`, by its period word (`15` terms, least significant first). -/
def cert : PeriodicMinpolyCert := ⟨15, 31432, 19, [9, 4, 2, 1]⟩

/-- The certificate passes its kernel check. -/
theorem cert_check : cert.check = true := by decide +kernel

/-- `f` annihilates the certified sequence. -/
theorem aeval_f_seq : aeval shift f cert.seq = 0 := by
  have h := aeval_minpoly cert.seq
  rwa [PeriodicMinpolyCert.minpoly_eq cert_check] at h

/-- The Galois register from the state `1` outputs the certified impulse response. -/
theorem galoisSeq_one_eq : galoisSeq monic_f 1 = cert.seq := by
  refine ((recurrence f).eq_iff_eqOn_range_order _ _
    ((mem_solSpace_recurrence monic_f).2 (aeval_shift_galoisSeq monic_f 1))
    ((mem_solSpace_recurrence monic_f).2 aeval_f_seq)).2 fun n hn => ?_
  rw [Finset.coe_range, Set.mem_Iio] at hn
  change n < f.natDegree at hn
  rw [galoisSeq_one_apply_of_lt monic_f hn, natDegree_f]
  rw [natDegree_f] at hn
  interval_cases n <;> decide +kernel

/-- The Fibonacci register state of the Galois state `1` ends in `1`: it is the window
`(0, 0, 0, 1)`. -/
example (i : Fin f.natDegree) (hi : (i : ℕ) = 3) : galoisToFibonacci monic_f 1 i = 1 := by
  rw [galoisToFibonacci_apply, galoisSeq_one_apply_of_lt monic_f i.isLt, hi, natDegree_f]
  rfl

/-- One Fibonacci step from the window `(0, 0, 0, 1)` gives the window of the Galois state `X`. -/
example : (recurrence f).tupleSucc (galoisToFibonacci monic_f 1) =
    galoisToFibonacci monic_f (root f) := by
  rw [← galoisToFibonacci_root_mul, mul_one]

/-! ### The generating function -/

/-- The reciprocal polynomial `f* = 1 + X ^ 3 + X ^ 4`, with code `25 = 0b11001`. -/
theorem reverse_f : f.reverse = polyOfCode 25 := by
  ext n
  rw [coeff_reverse, natDegree_f, coeff_polyOfCode, coeff_polyOfCode]
  rcases le_or_gt n 4 with h | h
  · rw [revAt_le h]
    interval_cases n <;> rfl
  · rw [revAt_eq_self_of_lt h, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right two_pos h)), Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right two_pos h))]

/-- **The generating fraction** of the impulse response: `f* · ∑ uₙ Xⁿ = X ^ 3`. -/
theorem genFun_seq :
    (polyOfCode 25 : (ZMod 2)⟦X⟧) * PowerSeries.mk cert.seq = PowerSeries.X ^ 3 := by
  rw [← reverse_f, ← galoisSeq_one_eq,
    reverse_mul_mk_galoisSeq_one monic_f (by rw [natDegree_f]; norm_num), natDegree_f]

/-- The impulse response is the fraction `X ^ 3 / f*` of the bijection `g ↦ g / f*`. -/
example : (fun n => PowerSeries.coeff n
      (((X ^ 3 : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) * (f.reverse : (ZMod 2)⟦X⟧)⁻¹)) ∈
    {u | aeval shift f u = 0} :=
  (bijOn_genFun monic_f).mapsTo (show (X ^ 3 : (ZMod 2)[X]).degree < (f.natDegree : WithBot ℕ) by
    rw [degree_X_pow, natDegree_f]
    exact_mod_cast (by norm_num : 3 < 4))

/-! ### The Galois orbit and the period -/

/-- The Galois state after `n` steps from `1`: the remainder of `Xⁿ`, computed by `modBits`. -/
theorem root_pow_eq (n : ℕ) :
    root f ^ n = mk f (polyOfBits (modBits ([true, true, false, false] ++ [true])
      (List.replicate n false ++ [true]))) := by
  rw [f_eq_polyOfBits, mk_polyOfBits_modBits, polyOfBits_replicate_append_true, map_pow, mk_X]

/-- The Galois orbit of `1`: the codes `1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9, 1`, as
coefficient lists. Bit `3` of each state is the output, the impulse response. -/
theorem orbit :
    (List.range 16).map (fun n => modBits ([true, true, false, false] ++ [true])
      (List.replicate n false ++ [true])) =
      [1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9, 1].map
        fun c : ℕ => (List.range 4).map c.testBit := by
  decide +kernel

/-- `X ^ (k + 1) - 1` vanishes modulo `f` exactly when the remainder `modBits` of
`1 + X ^ (k + 1)` does. -/
theorem root_pow_eq_one_iff (k : ℕ) :
    root f ^ (k + 1) = 1 ↔ ∀ b ∈ modBits ([true, true, false, false] ++ [true])
      (true :: (List.replicate k false ++ [true])), b = false := by
  rw [modBits_all_false_iff, ← f_eq_polyOfBits, polyOfBits_cons, polyOfBits_replicate_append_true,
    BitString.bitEquiv_symm_true, map_one, ← mk_X, ← map_pow, ← map_one (mk f), mk_eq_mk,
    CharTwo.sub_eq_add, add_comm, pow_succ']

/-- `X` has order `15` modulo `f`. -/
theorem orderOf_root_f : orderOf (root f) = 15 := by
  have h3 : root f ^ (2 + 1) ≠ 1 := fun h =>
    absurd ((root_pow_eq_one_iff 2).1 h) (by decide +kernel)
  have h5 : root f ^ (4 + 1) ≠ 1 := fun h =>
    absurd ((root_pow_eq_one_iff 4).1 h) (by decide +kernel)
  refine orderOf_eq_of_pow_and_pow_div_prime
    ((root_pow_eq_one_iff 14).2 (by decide +kernel)) fun p hp hdvd => ?_
  rcases hp.dvd_mul.1 (show p ∣ 3 * 5 from hdvd) with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h]
    exact h5
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h]
    exact h3

/-- **The impulse response of `X ^ 4 + X + 1` has least period `15`.** -/
theorem minimalPeriod_seq : Function.minimalPeriod shift cert.seq = 15 := by
  rw [← galoisSeq_one_eq, minimalPeriod_shift_galoisSeq_one, orderOf_root_f]

end CslibFrontierTests.LinearRecurringModule
