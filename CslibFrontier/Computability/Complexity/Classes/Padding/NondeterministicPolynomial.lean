/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Time.TimedReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding for nondeterministic time

A collapse `NTIME ((n + 1) ^ b) ⊆ NTIME ((n + 1) ^ a)`, with `1 ≤ a` and `2 ≤ b`, propagates
after multiplying the exponents by a natural number `k`, up to one more degree on the right:
`NTIME ((n + 1) ^ (b * k)) ⊆ NTIME ((n + 1) ^ (a * (k + 1) + 1))`
(`Cslib.Complexity.NTIME_pow_mul_subset_of_subset`).

The padded language `Cslib.Complexity.polynomialPadded A (k + 1)` of `A` consists of the words
`x` carrying a word `y = undelimit x` framed at their start, with
`(y.length + 1) ^ (k + 1) ≤ x.length` and `y ∈ A`
(`CslibFrontier.Computability.Complexity.Classes.Padding.Language`). Both directions compute a word
and decide it with the machine of the other language (`Cslib.Complexity.preimage_mem_NTIME`,
`Cslib.Complexity.setOf_and_mem_NTIME`).

* **Padding** (`Cslib.Complexity.polynomialPadded_mem_NTIME`). If `A` is in
  `NTIME ((n + 1) ^ (b * k))`, the padded language is in `NTIME ((n + 1) ^ b)`. Test the padding
  in quadratic time, then decide whether `y` is in `A`. On the words that pass the test, the
  padding bounds the time `(y.length + 1) ^ (b * k)` by `(x.length + 1) ^ b`.
* **Unpadding** (`Cslib.Complexity.mem_NTIME_of_polynomialPadded_mem`). If the padded language is in
  `NTIME ((n + 1) ^ a)`, then `A` is in `NTIME ((n + 1) ^ (a * (k + 1) + 1))`. Write the padding
  of `y`, rounded to a power of two, within time `O((y.length + 1) ^ (k + 2))`, then decide the
  padded word. For `a = 1`, writing the padding costs the extra degree.

The deterministic transfer `Cslib.Complexity.DTIME_pow_mul_subset_of_subset` has no extra degree.
The lost degree is harmless for hierarchy amplification. This is the padding technique of
[Arora and Barak, §2.6.2, Theorem 2.25 and Remark 2.26][AroraBarak07], by which equalities between
classes scale up, specialized to integer powers with all native computation costs proved. No
class-closure or simulation hypothesis is hidden in the statements.

## Main results

* `Cslib.Complexity.polynomialPadded_mem_NTIME`: padding into nondeterministic time.
* `Cslib.Complexity.mem_NTIME_of_polynomialPadded_mem`: unpadding out of nondeterministic time.
* `Cslib.Complexity.NTIME_pow_mul_subset_of_subset`: a nondeterministic polynomial-time collapse
  propagates after multiplying both exponents by the same number, up to one degree.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Padding into nondeterministic time.** If `A` is in nondeterministic time
`O((n + 1) ^ (b * k))`, with `2 ≤ b`, then its padded language with exponent `k + 1`,
of the words carrying a word `y` of `A` framed at their start padded to a length of at least
`(y.length + 1) ^ (k + 1)`, is in nondeterministic time `O((n + 1) ^ b)`. -/
theorem polynomialPadded_mem_NTIME {A : Set (List Bool)} {b k : ℕ} (hb : 2 ≤ b)
    (hA : A ∈ NTIME encBits (fun n => (n + 1) ^ (b * k))) :
    polynomialPadded A (k + 1) ∈ NTIME encBits (fun n => (n + 1) ^ b) := by
  have hsq (x : List Bool) : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ b :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hb
  convert setOf_and_mem_NTIME (C := 2) hA (computableInO_polynomialPaddingGuard (k + 1))
    ComputableInOWithOutput.undelimit (fun x => ?_) (fun x hx => ?_) using 1
  · ext x
    simp
  · simp only [encBits_apply]
    nlinarith [hsq x]
  · -- the padding pays for the time of `A` on the framed word
    have h : ((undelimit x).length + 1) ^ (b * k) ≤ (x.length + 1) ^ b := by
      calc _ ≤ ((undelimit x).length + 1) ^ ((k + 1) * b) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by nlinarith)
        _ = (((undelimit x).length + 1) ^ (k + 1)) ^ b := pow_mul ..
        _ ≤ _ := Nat.pow_le_pow_left ((of_decide_eq_true hx).trans (Nat.le_succ _)) b
    simp only [encBits_apply]
    nlinarith [hsq x]

/-- **Unpadding out of nondeterministic time.** If the padded language of `A` with exponent `k + 1`
is in nondeterministic time `O((n + 1) ^ a)`, with `1 ≤ a`, then `A` is in nondeterministic time
`O((n + 1) ^ (a * (k + 1) + 1))`. -/
theorem mem_NTIME_of_polynomialPadded_mem {A : Set (List Bool)} {a k : ℕ} (ha : 1 ≤ a)
    (hB : polynomialPadded A (k + 1) ∈ NTIME encBits (fun n => (n + 1) ^ a)) :
    A ∈ NTIME encBits (fun n => (n + 1) ^ (a * (k + 1) + 1)) := by
  have hp (y : List Bool) := polynomialPaddingPower_bounds (k + 1) y.length
  rw [show A = (fun y => delimit y ++ List.replicate (2 ^ ((k + 1) * Nat.size (y.length + 1))) true)
    ⁻¹' polynomialPadded A (k + 1) from
      Set.ext fun y => (delimit_append_replicate_mem_polynomialPadded_iff (hp y).1).symm]
  refine preimage_mem_NTIME (C := 1 + (3 * 2 ^ (k + 1)) ^ a) hB
    (computableInO_roundedPolynomialPadding (by omega)) fun y => ?_
  simp only [encBits_apply, List.length_append, length_delimit, List.length_replicate]
  set m := y.length
  have h1 : (m + 1) ^ (k + 1 + 1) ≤ (m + 1) ^ (a * (k + 1) + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by nlinarith)
  have h2 : 2 * m + 1 + 2 ^ ((k + 1) * Nat.size (m + 1)) + 1 ≤
      3 * 2 ^ (k + 1) * (m + 1) ^ (k + 1) := by
    have : m + 1 ≤ (m + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
    linarith [hp y]
  have h3 := (Nat.pow_le_pow_left h2 a).trans_eq (mul_pow ..)
  have h4 : ((m + 1) ^ (k + 1)) ^ a ≤ (m + 1) ^ (a * (k + 1) + 1) := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  nlinarith [Nat.mul_le_mul_left ((3 * 2 ^ (k + 1)) ^ a) h4, Nat.zero_le ((3 * 2 ^ (k + 1)) ^ a)]

/-- **A nondeterministic polynomial-time collapse propagates under padding**, up to one degree. If
`NTIME ((n + 1) ^ b) ⊆ NTIME ((n + 1) ^ a)`, with `1 ≤ a` and `2 ≤ b`, then
`NTIME ((n + 1) ^ (b * k)) ⊆ NTIME ((n + 1) ^ (a * (k + 1) + 1))` for every `k`. -/
theorem NTIME_pow_mul_subset_of_subset {a b k : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (h : NTIME encBits (fun n => (n + 1) ^ b) ⊆ NTIME encBits (fun n => (n + 1) ^ a)) :
    NTIME encBits (fun n => (n + 1) ^ (b * k)) ⊆
      NTIME encBits (fun n => (n + 1) ^ (a * (k + 1) + 1)) :=
  fun _ hA => mem_NTIME_of_polynomialPadded_mem ha (h (polynomialPadded_mem_NTIME hb hA))

end Cslib.Complexity
