/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Bound
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Zhegalkin

/-!
# Projecting a circuit in the XOR, AND, one basis

Starting with a circuit computing the verifier suffices here. Its conjunction count
determines the exponential term. The offset circuit is synthesized from the ordinary
input coefficients with a separate linear cost per product input and output row.
The conclusion counts all gates in the deterministic De Morgan circuit.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.complexity_existsGuess_le_of_zhegalkin`:
  existential projection size bound from the conjunction count of a Zhegalkin circuit.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

/-- Eliminate any number of final witness bits of a Zhegalkin circuit. Here `k` counts
all conjunctions in the supplied verifier, including purely ordinary conjunctions.
No product-program decomposition is assumed. -/
theorem complexity_existsGuess_le_of_zhegalkin {n m : ℕ} {f : BooleanFunction (n + m)}
    (c : Circuit Zhegalkin.signature (n + m) 1)
    (hc : c.Computes Zhegalkin.interpretation (single f)) :
    let k := c.program.cost Zhegalkin.andCost
    let N := 2 * k + 1
    let t := (3679 * k + 5461) / 5462
    complexity interpretation (single (existsGuess (p := m) f)) ≤
      N * ((n + 1) * 7) + (N * ((N + 1) * 7) + projectionCost N N k t (15 * 2 ^ t)) := by
  intro k N t
  obtain ⟨g, P, M, hg, hf⟩ := exists_offset_of_zhegalkin c hc
  exact (complexity_existsGuess_le_of_products f g P M le_rfl hf).trans
    (Nat.add_le_add hg le_rfl)

end Cslib.Circuits.Boolean.WitnessProjection
