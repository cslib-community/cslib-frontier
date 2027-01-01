/-
Copyright (c) 2026-2027 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.FanIn

/-!
# Charging for gates and incoming wires

A replacement for a gate may have a fixed cost and a cost for each argument. Summing
the two charges separately avoids paying for the widest gate at every gate.

## Main results

* `Cslib.Circuits.Circuit.cost_le_linear`: a charge of at most `a` per gate and `b`
  per incoming wire gives a bound in terms of size and total fan-in.
-/

public section

namespace Cslib.Circuits

open Finset

/-- Linear bound on a circuit's weighted gate cost in terms of its gate count and total fan-in. -/
theorem Circuit.cost_le_linear {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (w : σ.Op → ℕ)
    (a b : ℕ) (hw : ∀ op, w op ≤ a + b * σ.Arity op) :
    c.program.cost w ≤ a * c.size + b * c.totalFanIn := by
  rw [Program.cost_eq_sum]
  calc ∑ k : Fin c.size, w (c.program.lines k).op
      ≤ ∑ k : Fin c.size, (a + b * σ.Arity (c.program.lines k).op) :=
        sum_le_sum fun k _ => hw _
    _ = a * c.size + b * c.totalFanIn := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm c.size, ← mul_sum, Circuit.totalFanIn, Program.cost_eq_sum]

end Cslib.Circuits
