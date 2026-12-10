/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Commuting
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Fine
import Mathlib.Tactic.Linarith

/-!
# Exponentially long commuting oracle iterations

The shared grid for `q` steps of two commuting updates has `(q + 1) ^ 2` vertices.
Combining its compiler with fine Boolean mass production allows any
`q < 2 ^ (num * L / (2 * den))`, where `num < den`. The cutoff is uniform in the
table, state width, updates, address map, and ordinary circuit budgets.

The inequality retains every finite overhead term. For fixed rational `0 < theta < 1/2`,
take `num / den = 2 * theta` and `q = 2 ^ floor (theta * L) - 1`. If the state width
and ordinary address and update costs are polynomial in `L`, the overhead is negligible
compared with `2 ^ L / L`. The resulting leading bound per simulated step is
`(1 / (1 - 2 * theta) + o(1)) * 2 ^ L / (L * q)`.
For example, `theta = 1/4` gives coefficient `2` for exponentially many steps in one block.
This asymptotic interpretation assumes polynomial ordinary costs; the formal theorem keeps
them explicit and does not assume such bounds.

This is a quantitative consequence of the library's fine mass-production theorem and the
commuting-grid construction. It bounds nonconstant gates in a nonuniform Boolean circuit,
with a fixed table and free constants; it does not bound uniform running time or circuit depth.

## Main results

* `eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute`:
  the exact scaled fine bound for exponentially many commuting oracle steps.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

open Filter

/-- Compile exponentially many actual oracle steps when the two updates commute globally.
The leading table coefficient is `den / (den - num)` and the entire ordinary overhead is
retained. The parameter `P` makes the coefficient arbitrarily close to that value. -/
theorem eventually_mul_ecomplexityFrom_oracleStep_iterate_le_of_commute
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n q a s : ℕ) (F : BooleanFunction L)
      (A : BitString n → BitString L) (U : Bool → BitString n → BitString n),
      Function.Commute (U false) (U true) →
      complexity interpretation A ≤ a →
      (∀ b, complexity interpretation (U b) ≤ s) →
      q < 2 ^ (num * L / (2 * den)) →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q] id ≤
        ((P + 1) * den * 2 ^ L + P * (den - num) * L *
          (q * (q + 2) * s + (q + 1) * (q + 1) * a +
            (2 + 4 * q * (q + 1) + 4 * n * (q + 1))) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL
  intro n q a s F A U hcomm hA hU hq
  have hden : 0 < den := by omega
  have hexp : 2 * (num * L / (2 * den)) ≤ num * L / den := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    have h := Nat.div_mul_le_self (num * L) (2 * den)
    nlinarith
  have hk : (q + 1) * (q + 1) ≤ 2 ^ (num * L / den + 1) := by
    calc
      _ ≤ 2 ^ (num * L / (2 * den)) * 2 ^ (num * L / (2 * den)) :=
        Nat.mul_le_mul (Nat.succ_le_of_lt hq) (Nat.succ_le_of_lt hq)
      _ = 2 ^ (2 * (num * L / (2 * den))) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ ((P * (den - num) * L : ℕ) : ℕ∞) *
        (massComplexity F ((q + 1) * (q + 1)) +
          (q * (q + 2) * s + (q + 1) * (q + 1) * a +
            (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ)) :=
      mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_le_of_commute
        F A U hcomm hA hU q) _
    _ ≤ _ := by
      simpa only [mul_add, Nat.cast_add, Nat.cast_mul] using
        add_le_add (hL F ((q + 1) * (q + 1)) hk)
          (le_refl (((P * (den - num) * L : ℕ) : ℕ∞) *
            (q * (q + 2) * s + (q + 1) * (q + 1) * a +
              (2 + 4 * q * (q + 1) + 4 * n * (q + 1)) : ℕ)))

end Cslib.Circuits.Boolean.MassProduction
