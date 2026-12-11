/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# Tests for the XOR oracle gate

With one query wire and one response wire, the gate preserves the query bit and XORs the
table entry into the response bit. A marked input reverses the sign of the difference of the
two answer basis vectors. A separate test places the gate on nonadjacent wires.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.QueryComplexity.Quantum.XorOracle

open Cslib Cslib.Quantum Matrix
open scoped Kronecker

/-- A one-bit table `H` as a function `{0,1}¹ → {0,1}¹`. -/
def liftTable (H : Bool → Bool) : (Fin 1 → Bool) → Fin 1 → Bool := fun x _ => H (x 0)

/-- On a two-bit basis state the gate preserves the query and XORs its answer into the response. -/
theorem xorGate_one_one (H : Bool → Bool) (z : Fin 2 → Bool) :
    unitaryEquiv (xorGate (liftTable H)) (ket z) = ket ![z 0, z 1 ^^ H (z 0)] := by
  rw [unitaryEquiv_xorGate_ket, xorPerm_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On the marked address, flipping the answer reverses the antisymmetric answer state. -/
example :
    let ψ := ket (![true, false] : Fin 2 → Bool) - ket ![true, true]
    unitaryEquiv (xorGate (liftTable id)) ψ - unitaryEquiv (xorGate (liftTable fun _ => false)) ψ =
      -(ψ + ψ) := by
  dsimp only
  rw [map_sub, map_sub, xorGate_one_one, xorGate_one_one, xorGate_one_one, xorGate_one_one]
  change (ket (![true, true] : Fin 2 → Bool) - ket ![true, false]) -
    (ket ![true, false] - ket ![true, true]) = _
  abel

/-- The query on wires `2, 0` of a three-wire register. -/
def wires : Fin (1 + 1) ↪ Fin 3 := ⟨![2, 0], by decide⟩

/-- A query on wires two and zero flips wire zero and preserves the workspace bit. -/
theorem placed_basis :
    (xorQuery (liftTable id) wires).eval (ket ![false, true, true]) =
      ket ![true, true, true] := by
  have coords (v : Bool) : queryRegisters wires ![v, true, true] =
      (fun _ => true, fun _ => v, fun _ => true) := by
    rw [queryRegisters_apply]
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · apply Prod.ext
      · funext i; fin_cases i; rfl
      · funext ⟨j, hj⟩
        fin_cases j
        · exact (hj ⟨1, rfl⟩).elim
        · rfl
        · rfl
  rw [← (queryRegisters wires).symm_apply_apply ![false, true, true], coords, xorQuery_eval_ket]
  congr 1
  apply (queryRegisters wires).injective
  rw [Equiv.apply_symm_apply, coords]
  rfl

end CslibFrontierTests.Computability.QueryComplexity.Quantum.XorOracle
