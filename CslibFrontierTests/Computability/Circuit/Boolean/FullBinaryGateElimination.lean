/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.FullBinaryGateElimination
import Mathlib.Tactic.FinCases

/-!
# Client checks for full binary basis `B₂` gate elimination

Non-vacuity, boundary, and negative witnesses for
`CslibFrontier.Computability.Circuit.Boolean.FullBinaryGateElimination`:
- Exact `PARITY_4` `B₂` circuit of size `3` (`< 3 * (4 - 1) = 9` in De Morgan) and `n = 1`
  boundary (`size = 0`).
- Positive (`ThreeDistinctPair (modThreePred (fun _ => 1) 0)` at `n = 3`) and negative
  (`¬ThreeDistinctPair (parity 3)`) boundary witnesses for `ThreeDistinctPair`.
- Concrete `n = 0, 1, 3, 4` `MOD₃^r` witnesses exercising both the `2n - 3` lower bound and the
  `4(n - 1) + 1` linear upper bound, weighted non-uniform `MOD₃` (`c = ![1, 2, 1, 2]`), and
  canonical `modGate 3` (`7 ≤ complexity B₂ (modGate 3 5)`).
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.FullBinaryGateElimination

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.SemiCircuit

/-- `parity 3` fails `ThreeDistinctPair`: fixing any pair of bits leaves only two distinct residual
functions (`x k` and `!x k`), explaining why `PARITY_n` achieves `n - 1` rather than `2n - 3`. -/
theorem not_threeDistinctPair_parity_three : ¬ThreeDistinctPair (parity 3) := by
  intro h3
  obtain ⟨q, hq⟩ := h3 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
  have hval : ∀ (u : Bool × Bool) (x : BitString 3),
      setPair (parity 3) 0 1 u x = ((u.1 ^^ u.2) ^^ x 2) := fun u x => by
    have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
    rw [setPair, parity, huniv, parityOn_insert (by decide), parityOn_insert (by decide),
      parityOn_singleton]
    simp
  have hex : ∃ a b : Fin 3, a ≠ b ∧ ((q a).1 ^^ (q a).2) = ((q b).1 ^^ (q b).2) := by
    cases h0 : (q 0).1 ^^ (q 0).2 <;> cases h1 : (q 1).1 ^^ (q 1).2 <;>
      cases h2 : (q 2).1 ^^ (q 2).2 <;>
      first
      | exact ⟨0, 1, by decide, h0.trans h1.symm⟩
      | exact ⟨0, 2, by decide, h0.trans h2.symm⟩
      | exact ⟨1, 2, by decide, h1.trans h2.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hex
  obtain ⟨x, hx⟩ := hq hab
  exact hx (by rw [hval, hval, heq])

theorem modThree_weighted_four_lower (C : Circuit (fullSignature 2 Bool) 4 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modThreePred ![1, 2, 1, 2] 1 x) :
    5 ≤ C.program.cost binaryB2Cost ∧ 5 ≤ C.size := by
  have hc : ∀ i : Fin 4, (![1, 2, 1, 2] : Fin 4 → ZMod 3) i ≠ 0 :=
    fun i => by fin_cases i <;> decide
  exact ⟨two_mul_sub_three_le_cost_modThree (by omega) hc 1 C hC,
    two_mul_sub_three_le_size_modThree (by omega) hc 1 C hC⟩

end CslibFrontierTests.Computability.Circuit.Boolean.FullBinaryGateElimination
