/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGenerator
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# The seed of a truth-table generator is linear in the length of the test

The derandomizing machine of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002] runs through all
`2 ^ (seed length)` seeds of the generator of a table of `n` bits, for tests of polynomial size on
a polynomial number of bits. The seed length is quadratic in `n + log (n + S + m + 1)`
(`Cslib.Crypto.PRG.NisanWigderson.tableSeedLength_le`), so it is linear in `N` when `n ^ 2 ≤ A N`
and the other parameters are polynomial in `N`.

## Main results

* `Cslib.Complexity.EasyWitness.exists_tableSeedLength_le`: the seed length is at most `k (N + 1)`.
-/

open Cslib.Crypto.PRG.NisanWigderson

public section

namespace Cslib.Complexity.EasyWitness

/-- `(t + 1) ^ 2 ≤ 4 * 2 ^ t`. -/
private theorem sq_succ_le_four_mul_two_pow (t : ℕ) : (t + 1) ^ 2 ≤ 4 * 2 ^ t := by
  rcases Nat.lt_or_ge t 3 with h | h
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> norm_num
  · have := Nat.sq_le_two_pow (s := t + 1) (by omega)
    rw [pow_succ (2 : ℕ) t] at this
    omega

/-- **The square of the logarithm of a polynomial is linear.** If `X ≤ A (N + 1) ^ e` then
`(⌊log₂ X⌋ + 1) ^ 2 ≤ E (N + 1)` for a constant `E` depending on `A` and `e` only. -/
private theorem exists_log_sq_le (A e : ℕ) :
    ∃ E : ℕ, ∀ N X : ℕ, X ≤ A * (N + 1) ^ e → (Nat.log 2 X + 1) ^ 2 ≤ E * (N + 1) := by
  obtain ⟨a, hA⟩ : ∃ a, A ≤ 2 ^ a :=
    ⟨Nat.log 2 A + 1, (Nat.lt_pow_succ_log_self (by norm_num) A).le⟩
  refine ⟨4 * (a + 1 + e) ^ 2, fun N X hX => ?_⟩
  obtain ⟨t, ht1, ht2⟩ : ∃ t, N + 1 ≤ 2 ^ (t + 1) ∧ 2 ^ t ≤ N + 1 :=
    ⟨Nat.log 2 (N + 1), (Nat.lt_pow_succ_log_self (by norm_num) _).le,
      Nat.pow_log_le_self 2 (by omega)⟩
  have hX2 : X ≤ 2 ^ (a + (t + 1) * e) :=
    calc X ≤ A * (N + 1) ^ e := hX
      _ ≤ 2 ^ a * (2 ^ (t + 1)) ^ e := Nat.mul_le_mul hA (Nat.pow_le_pow_left ht1 e)
      _ = 2 ^ (a + (t + 1) * e) := by rw [← pow_mul, ← pow_add]
  have hu : Nat.log 2 X ≤ a + (t + 1) * e :=
    calc Nat.log 2 X ≤ Nat.log 2 (2 ^ (a + (t + 1) * e)) := Nat.log_mono_right hX2
      _ = a + (t + 1) * e := Nat.log_pow (by norm_num) _
  have h1 : Nat.log 2 X + 1 ≤ (a + 1 + e) * (t + 1) := by nlinarith
  calc (Nat.log 2 X + 1) ^ 2 ≤ ((a + 1 + e) * (t + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (a + 1 + e) ^ 2 * (t + 1) ^ 2 := by ring
    _ ≤ (a + 1 + e) ^ 2 * (4 * 2 ^ t) :=
      Nat.mul_le_mul_left _ (sq_succ_le_four_mul_two_pow t)
    _ ≤ (a + 1 + e) ^ 2 * (4 * (N + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * (a + 1 + e) ^ 2 * (N + 1) := by ring

/-- **The seed length is linear.** If `n ^ 2 ≤ A (N + 1)` and `S`, `m` are at most
`A (N + 1) ^ A`, the seed length of the generator of a table on `n` bits, for tests of size `S`
on `m` bits, is at most `k (N + 1)`, for a constant `k` depending on `A` only. -/
theorem exists_tableSeedLength_le (A : ℕ) :
    ∃ k : ℕ, ∀ n S m N : ℕ, n ^ 2 ≤ A * (N + 1) → S ≤ A * (N + 1) ^ A → m ≤ A * (N + 1) ^ A →
      tableSeedLength n S m ≤ k * (N + 1) := by
  obtain ⟨c, hc⟩ := tableSeedLength_le
  obtain ⟨E, hE⟩ := exists_log_sq_le (3 * A + 1) A
  refine ⟨2 * c * (A + E), fun n S m N hn2 hS hm => ?_⟩
  have hn : n ≤ A * (N + 1) ^ A :=
    calc n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
      _ ≤ A * (N + 1) := hn2
      _ ≤ A * (N + 1) ^ A := by
        rcases eq_or_ne A 0 with rfl | h
        · simp
        · exact Nat.mul_le_mul_left _ (Nat.le_self_pow h _)
  have hX : n + S + m + 1 ≤ (3 * A + 1) * (N + 1) ^ A := by
    have := Nat.one_le_pow A (N + 1) (by omega)
    nlinarith
  have hL := hE N _ hX
  set L := Nat.log 2 (n + S + m + 1)
  calc tableSeedLength n S m ≤ c * (n + L + 1) ^ 2 := hc n S m
    _ ≤ c * (2 * (n ^ 2 + (L + 1) ^ 2)) := by
      refine Nat.mul_le_mul_left _ ?_
      have h : ((n : ℤ) + (L + 1)) ^ 2 ≤ 2 * ((n : ℤ) ^ 2 + (L + 1) ^ 2) := by
        nlinarith [sq_nonneg ((n : ℤ) - (L + 1))]
      have h' : (n + (L + 1)) ^ 2 ≤ 2 * (n ^ 2 + (L + 1) ^ 2) := by exact_mod_cast h
      linarith
    _ ≤ c * (2 * (A * (N + 1) + E * (N + 1))) := by gcongr
    _ = 2 * c * (A + E) * (N + 1) := by ring

end Cslib.Complexity.EasyWitness
