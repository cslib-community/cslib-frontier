/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Time.TimedReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding into nondeterministic exponential and root-exponential time

If `A` is in `NTIME (2 ^ (n ^ k))` with `1 ≤ t`, its polynomially padded language with
exponent `t * (k + 1)` (`Cslib.Complexity.polynomialPadded`) is in `NTIME (2 ^ Nat.nthRoot t n)`
(`Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`): on a word `x`, decode
`y = undelimit x`, test the padding in quadratic time, then decide whether `y` is in `A`, within
time `O(2 ^ (|y| ^ k))`, which is at most `O(2 ^ Nat.nthRoot t |x|)` once
`|x| ≥ (|y| + 1) ^ (t * (k + 1))`. Specializing to `t = 1` gives `NTIME (2 ^ n)`
(`Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow`).

## Main results

* `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow_nthRoot`: padding into
  `NTIME (2 ^ Nat.nthRoot t n)`.
* `Cslib.Complexity.polynomialPadded_mem_NTIME_two_pow`: padding into `NTIME (2 ^ n)`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Padding into nondeterministic time `2 ^ Nat.nthRoot t n`.** If `A` is in nondeterministic
time `O(2 ^ (n ^ k))` with `1 ≤ t`, then its padded language with exponent
`t * (k + 1)` is in nondeterministic time `O(2 ^ Nat.nthRoot t n)`. -/
theorem polynomialPadded_mem_NTIME_two_pow_nthRoot {A : Set (List Bool)} {t k : ℕ}
    (ht : 1 ≤ t) (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (t * (k + 1)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) := by
  obtain ⟨C, hC⟩ := Nat.exists_le_mul_add_of_eventually_le
    (Nat.eventually_mul_pow_le_two_pow_nthRoot ht 2 2)
  have hlen (x : List Bool) : x.length + (x.length + 1) ^ 2 ≤ C * 2 ^ Nat.nthRoot t x.length + C :=
    le_trans (by nlinarith) (hC x.length)
  convert setOf_and_mem_NTIME (C := C + 1) hA (computableInO_polynomialPaddingGuard (t * (k + 1)))
    ComputableInOWithOutput.undelimit (fun x => ?_) (fun x hx => ?_) using 1
  · ext x
    simp
  · simp only [encBits_apply]
    linarith [hlen x, Nat.zero_le (2 ^ Nat.nthRoot t x.length)]
  · have hroot : (undelimit x).length ^ k ≤ Nat.nthRoot t x.length := by
      refine (Nat.pow_le_pow_left (Nat.le_succ _) k).trans
        ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k)).trans
          ((Nat.le_nthRoot_iff (by omega)).2 ?_))
      rw [← pow_mul, mul_comm]
      exact of_decide_eq_true hx
    have h2 := Nat.pow_le_pow_right two_pos hroot
    simp only [encBits_apply]
    linarith [hlen x, Nat.zero_le ((x.length + 1) ^ 2)]

/-- **Padding into nondeterministic time `2 ^ n`.** If `A` is in nondeterministic time
`O(2 ^ (n ^ k))`, then its padded language with exponent `k + 1` is in
nondeterministic time `O(2 ^ n)`. Membership is decided through the total decoder `undelimit`, which
reads pairs `true, b` from the start of a word and stops at the first other symbol or at the end,
so every word decodes: `x` is in the padded language exactly when `undelimit x ∈ A` and
`((undelimit x).length + 1) ^ (k + 1) ≤ x.length`. A word `delimit y ++ 1 ^ L` is one such word; a
word with no terminating frame bit is another, e.g. `[true]` decodes to `[]` and lies in
`polynomialPadded Set.univ 2`. -/
theorem polynomialPadded_mem_NTIME_two_pow {A : Set (List Bool)} {k : ℕ}
    (hA : A ∈ NTIME encBits (fun n => 2 ^ n ^ k)) :
    polynomialPadded A (k + 1) ∈ NTIME encBits (fun n => 2 ^ n) := by
  have h1 (n : ℕ) : Nat.nthRoot 1 n = n := by
    have hle : (Nat.nthRoot 1 n) ^ 1 ≤ n := Nat.pow_nthRoot_le (Or.inl one_ne_zero)
    have hlt : n < (Nat.nthRoot 1 n + 1) ^ 1 := Nat.lt_pow_nthRoot_add_one one_ne_zero n
    rw [pow_one] at hle hlt
    omega
  simpa only [one_mul, h1] using polynomialPadded_mem_NTIME_two_pow_nthRoot le_rfl hA

end Cslib.Complexity
