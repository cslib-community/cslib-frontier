/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import Mathlib.Tactic.Linarith

/-!
# Tests for the Vyas–Williams `i.o.` time hierarchy with `n + α(n)` advice

Strict `module`, ordinary-`import` client checks for
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime`:

* concrete evaluation of `encWithAdvice` on small and boundary inputs;
* concrete `DTIMEWithAdvice` inclusions (including super-time `2 ^ n` advice at linear time `n`)
  and zero-advice recovery;
* a concrete non-vacuous instantiation of `exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`
  separating `DTIME (2 ^ 2 ^ n)` from `i.o.-DTIME[n] / n`.
-/

public section

namespace CslibFrontierTests.AdviceTime

open Cslib.Complexity Cslib.Complexity.MissingString Turing.MultiTapeTM Filter

-- Input-first advice framing: `delimit x ++ advice x.length`.
example : encWithAdvice (fun n => List.replicate n true) [] = [false] := rfl
example : encWithAdvice (fun _ => [false, true]) [true] = [true, true, false, false, true] := rfl

-- Linear-time `DTIME` ignores exponential `2 ^ n` advice; zero advice recovers `DTIME`.
theorem linear_DTIME_subset_exp_advice :
    DTIME encBits (fun n => n) ⊆ DTIMEWithAdvice (fun n => n) (fun n => 2 ^ n) :=
  DTIME_subset_DTIMEWithAdvice fun _ => le_rfl

theorem linear_DTIMEWithAdvice_zero_eq :
    DTIMEWithAdvice (fun n => n) (fun _ => 0) = DTIME encBits (fun n => n) :=
  DTIMEWithAdvice_zero_eq_DTIME fun _ => le_rfl

private theorem sq_le_two_pow : ∀ n, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have h := ih hm
      rw [pow_succ]
      nlinarith
    · have : m = 3 := by omega
      subst this
      decide

private theorem add_two_lt_two_pow_pred : ∀ n, 4 ≤ n → n + 2 < 2 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have h := ih hm
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
      omega
    · have : m = 3 := by omega
      subst this
      decide

/-- Concrete non-vacuous instantiation of
`exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`: `DTIME (2 ^ 2 ^ n)` is not contained in
`i.o.-DTIME[n] / n`. -/
theorem not_DTIME_doublyExp_subset_io_DTIMEWithAdvice_linear :
    ¬ DTIME encBits (fun n => 2 ^ (2 ^ n)) ⊆
      InfinitelyOften encBits (DTIMEWithAdvice (fun n => n) (fun n => n)) := by
  obtain ⟨k, hk⟩ := exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice
  have hα : ComputableInO (fun _ : List Bool => 0) encBits encUnary
      (fun x => x.length + 0 + x.length) (fun x => x.length + 0 + x.length) :=
    (ComputableInO.const 0).mono 1
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have hβ : ComputableInO (fun x : List Bool => x.length) encBits encUnary
      (fun x => x.length + 0 + x.length) (fun x => x.length + 0 + x.length) :=
    (ComputableInO.natToUnary.comp timeConstructible_id.computableInO).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hblock : ∀ᶠ n in atTop, dyadicBlockExp 0 n ≤ n :=
    eventually_atTop.mpr ⟨4, fun n hn => by
      have hlog : Nat.log 2 (0 + n + 2) < n - 1 :=
        Nat.log_lt_of_lt_pow (by omega) (by simpa using add_two_lt_two_pow_pred n hn)
      unfold dyadicBlockExp
      omega⟩
  have htJ : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * n + c₂ ≤ 2 ^ n := fun c₁ c₂ =>
    eventually_atTop.mpr ⟨max 4 (c₁ + c₂ + 1), fun n hn => by
      have hsq := sq_le_two_pow n (le_trans (le_max_left _ _) hn)
      have hge : c₁ + c₂ + 1 ≤ n := le_trans (le_max_right _ _) hn
      nlinarith⟩
  have hdom : ∀ᶠ n in atTop, (0 + n + 2) * 2 ^ (0 + n) *
      (n + (0 + n + 2) ^ k + (n + 1) ^ k * ((2 ^ n + 1) * (Nat.log 2 (2 ^ n + 1) + 1))) ≤
      2 ^ (2 ^ n) :=
    eventually_atTop.mpr ⟨max 4 (k + 6), fun n hn => by
      have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
      have hnk : k + 6 ≤ n := le_trans (le_max_right _ _) hn
      have hsq : n * n ≤ 2 ^ n := sq_le_two_pow n hn4
      have hn2 : n + 2 ≤ 2 ^ n := by nlinarith
      have h1 : (n + 2) ^ k ≤ 2 ^ (k * n) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hn2 k
      have h2 : (n + 1) ^ k ≤ 2 ^ (k * n) :=
        (Nat.pow_le_pow_left (Nat.le_succ _) k).trans h1
      have hlog : Nat.log 2 (2 ^ n + 1) + 1 ≤ 2 ^ n := by
        have hlt : 2 ^ n + 1 < 2 ^ (n + 1) := by
          rw [pow_succ]
          have : 2 ≤ 2 ^ n := by nlinarith
          omega
        have := Nat.log_lt_of_lt_pow (by omega : 2 ^ n + 1 ≠ 0) hlt
        omega
      have h2n1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        rw [pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      have hmid : n + (n + 2) ^ k + (n + 1) ^ k * ((2 ^ n + 1) * (Nat.log 2 (2 ^ n + 1) + 1)) ≤
          2 ^ ((k + 4) * n) := by
        have hp1 : 2 ^ n ≤ 2 ^ (k * n + n + 1 + n) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hp2 : 2 ^ (k * n) ≤ 2 ^ (k * n + n + 1 + n) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hp3 : (n + 1) ^ k * ((2 ^ n + 1) * (Nat.log 2 (2 ^ n + 1) + 1)) ≤
            2 ^ (k * n + n + 1 + n) := by
          calc _ ≤ 2 ^ (k * n) * (2 ^ (n + 1) * 2 ^ n) :=
                Nat.mul_le_mul h2 (Nat.mul_le_mul h2n1 hlog)
            _ = 2 ^ (k * n + n + 1 + n) := by rw [← pow_add, ← pow_add]; ring_nf
        have h3 : n + (n + 2) ^ k + (n + 1) ^ k * ((2 ^ n + 1) * (Nat.log 2 (2 ^ n + 1) + 1)) ≤
            4 * 2 ^ (k * n + n + 1 + n) := by
          have : n ≤ 2 ^ n := by nlinarith
          omega
        exact h3.trans (by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by nlinarith))
      have hpre : (0 + n + 2) * 2 ^ (0 + n) ≤ 2 ^ (2 * n) := by
        simpa [two_mul, pow_add] using Nat.mul_le_mul_right (2 ^ n) hn2
      have htot : (0 + n + 2) * 2 ^ (0 + n) *
          (n + (0 + n + 2) ^ k + (n + 1) ^ k * ((2 ^ n + 1) * (Nat.log 2 (2 ^ n + 1) + 1))) ≤
          2 ^ ((k + 6) * n) := by
        simpa [zero_add, ← pow_add, show 2 * n + (k + 4) * n = (k + 6) * n by ring] using
          Nat.mul_le_mul hpre hmid
      exact htot.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))⟩
  exact hk timeConstructible_two_pow hα hβ tendsto_id hblock htJ hdom

end CslibFrontierTests.AdviceTime
