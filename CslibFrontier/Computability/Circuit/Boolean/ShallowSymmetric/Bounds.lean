/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Tactic.NatLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Explicit bounds for the shallow-circuit recurrence

These elementary natural-number inequalities keep the size proof separate
from the circuit construction. All constants are independent of the input
length and the integer root scale.

## Main results

* `Cslib.Circuits.Boolean.ShallowSymmetric.construction_size_bound`: the size of the construction.

## References

* [V. Lecomte, P. Ramakrishnan, *Optimal Shallow Circuits for Majority*][LecomteRamakrishnan2026]
-/

public section

namespace Cslib.Circuits.Boolean.ShallowSymmetric

open Finset

/-- A bound for the entire finite construction, with only its three summary
parameters: input count, sum of moduli, and sum of squared moduli. -/
theorem construction_size_bound {k n U V B N A D E : ℕ} (hk : 1 ≤ k)
    (hn : n ≤ 2 ^ (N * k)) (hu : U ≤ A * k)
    (hv : V ≤ 2 ^ (D * k)) (hb : B ≤ 2 ^ (E * k)) :
    1 + (n + 1) * (1 + (3 ^ U * (n + 1)) * (2 + V * (B + 2))) ≤
      2 ^ ((2 * A + 2 * N + D + E + 8) * k) := by
  have : 3 ^ U ≤ 2 ^ (2 * U) := by
    calc 3 ^ U ≤ (2 ^ 2) ^ U := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * U) := (pow_mul ..).symm
  have : 2 * U + 2 * (N * k) + D * k + E * k + 8 ≤ (2 * A + 2 * N + D + E + 8) * k := by
    nlinarith
  nat_log

/-- Polynomial factors in the moduli fit into the exponential envelope. -/
theorem sum_sq_moduli_bound {r C k : ℕ} (hk : 1 ≤ k)
    (m : Fin r → ℕ) (hm : ∀ i, m i ≤ C * k) :
    ∑ i, (m i) ^ 2 ≤ 2 ^ ((r + 2 * C + 2) * k) := by
  have : r + 2 * C + 2 * k ≤ (r + 2 * C + 2) * k := by nlinarith
  calc
    ∑ i, (m i) ^ 2 ≤ ∑ _i : Fin r, (C * k) ^ 2 :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left (hm i) 2
    _ = r * ((C * k) * (C * k)) := by simp [pow_two]
    _ ≤ _ := by nat_log

/-- Two blocks fit into the smaller instance used by the depth induction. -/
theorem pair_size_bound {n d k m : ℕ} (hk : 1 ≤ k) (hn : n ≤ k ^ (d + 2))
    (hm : k ≤ m) : 2 * (n / m + 1) ≤ (4 * k) ^ (d + 1) := by
  have hdiv : n / m ≤ k ^ (d + 1) := by
    apply Nat.div_le_of_le_mul
    calc
      n ≤ k ^ (d + 2) := hn
      _ = k * k ^ (d + 1) := by rw [pow_succ']
      _ ≤ m * k ^ (d + 1) := Nat.mul_le_mul_right _ hm
  have hp : 1 ≤ k ^ (d + 1) := Nat.one_le_pow _ _ hk
  calc
    2 * (n / m + 1) ≤ 4 * k ^ (d + 1) := by omega
    _ ≤ 4 ^ (d + 1) * k ^ (d + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4)
    _ = _ := (mul_pow ..).symm

end Cslib.Circuits.Boolean.ShallowSymmetric
