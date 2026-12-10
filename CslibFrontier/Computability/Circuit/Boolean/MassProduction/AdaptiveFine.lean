/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.OracleIteration
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Fine

/-!
# Exponential-range compilation of adaptive table queries

Combine adaptive compilation with the fine mass-production theorem. For rational
`γ = num / den < 1`, the table part has leading coefficient `1 / (1 - γ)`; the statements
below keep the complete address, state-update and routing overhead. Natural-number scaling
avoids division and rounding conventions in the formal bounds.

The oracle-iteration theorem applies to blocks of `q ≤ num * L / den` adaptive queries and
to any number of repeated blocks. When the state width and ordinary circuit costs are
polynomial in `L`, the overhead of one block is `2 ^ q` times a polynomial. For
`q = floor (L / 2)`, the displayed inequality therefore gives a leading cost of
`(2 + o(1)) * 2 ^ L / L` per block, or `(4 + o(1)) * 2 ^ L / L^2` per simulated query.
This asymptotic reading assumes polynomial ordinary overhead; the formal theorem retains
the error term and needs no such assumption. The input state may have more than `L` bits.

The model is a nonuniform Boolean circuit with a fixed table, free constant gates and
unrestricted wiring. These statements do not bound oracle queries, uniform running time,
circuit depth, or the time to construct a circuit.

## Main results

* `Cslib.Circuits.Boolean.MassProduction.eventually_mul_ecomplexityFrom_eval_table_le`:
  the fine bound for an adaptive tree with an exponential budget of distinct queries.
* `Cslib.Circuits.Boolean.MassProduction.eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le`:
  the fine bound for any number of blocks of adaptive state transitions.
-/

public section

namespace Cslib.Circuits.Boolean.MassProduction

open Filter

/-- The exponential-range mass-production bound with every term of the adaptive tree's
ordinary overhead retained. The cutoff is uniform in the tree, the table, both external
dimensions, and the ordinary circuit budgets. -/
theorem eventually_mul_ecomplexityFrom_eval_table_le {ι β : Type*} [DecidableEq ι]
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n p : ℕ) (t : DecisionTree ι β) (F : BooleanFunction L)
      (addr : ι → BitString n → BitString L) (out : β → BitString n → BitString p)
      (A B : ℕ),
      (∀ i ∈ t.allQueries, complexity interpretation (addr i) ≤ A) →
      (∀ b j, complexity interpretation (single (fun x => out b x j)) ≤ B) →
      t.allQueries.card ≤ 2 ^ (num * L / den + 1) →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost
            (fun x => out (t.eval (fun i => F (addr i x))) x) id ≤
        ((P + 1) * den * 2 ^ L + P * (den - num) * L *
          (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount)) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL
  intro n p t F addr out A B haddr hout hk
  calc
    _ ≤ ((P * (den - num) * L : ℕ) : ℕ∞) *
        (massComplexity F t.allQueries.card +
          (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ)) :=
      mul_le_mul_right (ecomplexityFrom_eval_table_le t F addr out haddr hout) _
    _ ≤ _ := by
      simpa only [mul_add, Nat.cast_add, Nat.cast_mul] using
        add_le_add (hL F t.allQueries.card hk)
          (le_refl (((P * (den - num) * L : ℕ) : ℕ∞) *
            (t.allQueries.card * A + p * (B * t.leafCount + 4 * t.nodeCount) : ℕ)))

/-- Compile `r` blocks of `q` adaptive state transitions. The table contribution has
leading coefficient `den / (den - num)` per block; all ordinary computation appears
explicitly in the second summand. The cutoff is independent of the number of blocks. -/
theorem eventually_mul_ecomplexityFrom_oracleStep_iterate_mul_le
    {num den : ℕ} (hnd : num < den) (P : ℕ) :
    ∀ᶠ L in atTop, ∀ (n q r a s : ℕ) (F : BooleanFunction L)
      (A : BitString n → BitString L) (U : Bool → BitString n → BitString n),
      complexity interpretation A ≤ a →
      (∀ b, complexity interpretation (U b) ≤ s) →
      q ≤ num * L / den →
      ((P * (den - num) * L : ℕ) : ℕ∞) *
          ecomplexityFrom interpretation nonconstantCost (oracleStep F A U)^[q * r] id ≤
        (r * ((P + 1) * den * 2 ^ L +
          P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4)))) : ℕ) := by
  filter_upwards [(fineMassProducesThrough hnd).2 P] with L hL
  intro n q r a s F A U hA hU hq
  have hk : 2 ^ q ≤ 2 ^ (num * L / den + 1) :=
    Nat.pow_le_pow_right (by decide) (hq.trans (Nat.le_add_right _ _))
  calc
    _ ≤ ((P * (den - num) * L : ℕ) : ℕ∞) *
        ((r : ℕ∞) * (massComplexity F (2 ^ q) +
          (2 ^ q * (a + q * s + n * (q * s + 4)) : ℕ))) :=
      mul_le_mul_right (ecomplexityFrom_oracleStep_iterate_mul_le F A U hA hU q r) _
    _ = (r : ℕ∞) *
        (((P * (den - num) * L : ℕ) : ℕ∞) * massComplexity F (2 ^ q) +
          (P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4))) : ℕ)) := by
      simp only [mul_add, Nat.cast_mul, Nat.cast_add]
      ac_rfl
    _ ≤ _ := by
      have h := add_le_add (hL F (2 ^ q) hk)
        (le_refl (((P * (den - num) * L * (2 ^ q * (a + q * s + n * (q * s + 4))) : ℕ) : ℕ∞)))
      simpa only [Nat.cast_mul, Nat.cast_add] using mul_le_mul_right h (r : ℕ∞)

end Cslib.Circuits.Boolean.MassProduction
