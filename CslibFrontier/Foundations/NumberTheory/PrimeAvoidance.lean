/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.NumberTheory.PrimeCounting

/-!
# A small prime avoiding an integer

A positive integer below `2 ^ b` has fewer than `b` distinct prime divisors. The explicit
prime-counting bound supplies at least `b` primes up to a quadratic cutoff, giving a prime that
does not divide the integer. Applying the bound to a product avoids its factors together.

## Main results

* `Nat.exists_prime_not_dvd_of_lt_two_pow`: a positive integer below `2 ^ b` has a prime
  nondivisor at most `(6 * (b + 1)) ^ 2`.
-/

public section

namespace Nat

/-- A positive integer smaller than `2 ^ b` has a prime nondivisor of size
quadratic in `b`. Applying this to a product avoids several exceptional factors at once. -/
theorem exists_prime_not_dvd_of_lt_two_pow {D b : ℕ} (hD : 0 < D) (hb : D < 2 ^ b) :
    ∃ p, p.Prime ∧ p ≤ (6 * (b + 1)) ^ 2 ∧ ¬ p ∣ D := by
  classical
  let N := (6 * (b + 1)) ^ 2
  have hcut : (b + 1) * (2 * Nat.log 2 (b + 1) + 4) ≤ N := by
    have hlog := Nat.log_le_self 2 (b + 1)
    dsimp [N]
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hπ : b ≤ N.primesLE.card :=
    (Nat.le_card_primesLE_mul_log b).trans (Finset.card_le_card (Nat.primesLE_mono hcut))
  by_contra! hall
  have hsub : N.primesLE ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hall p hprime hle, hD.ne'⟩
  have hcount : b ≤ D.primeFactors.card := hπ.trans (Finset.card_le_card hsub)
  have hlogD : Nat.log 2 D < b := (Nat.log_lt_iff_lt_pow (by decide) hD.ne').2 hb
  exact (not_lt_of_ge (hcount.trans (card_primeFactors_le_log D))) hlogD

end Nat
