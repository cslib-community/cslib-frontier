/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# Tests for the XOR oracle gate

With one query wire and one response wire, the gate preserves the query bit and XORs the
table entry into the response bit. A family of single-point changes
of a one-bit function has total energy at most `4 ‖v‖²`, also after placing the gates on two wires
of a three-wire register next to a reference qubit (`pointChanges_energy`,
`pointChanges_placed_energy`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumXorOracle

open Cslib Cslib.Quantum Matrix
open scoped Kronecker

/-- A one-bit table `H` as a function `{0,1}¹ → {0,1}¹`. -/
def liftTable (H : Bool → Bool) : (Fin 1 → Bool) → Fin 1 → Bool := fun x _ => H (x 0)

/-- On a two-bit basis state the gate preserves the query and XORs its answer into the response. -/
theorem xorGate_one_one (H : Bool → Bool) (z : Fin 2 → Bool) :
    unitaryEquiv (xorGate (liftTable H)) (ket z) = ket ![z 0, z 1 ^^ H (z 0)] := by
  rw [unitaryEquiv_xorGate_ket]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Flipping the answer of the table at a single point. -/
def flipAt (H : Bool → Bool) (x : Fin 1 → Bool) : (Fin 1 → Bool) → Fin 1 → Bool :=
  Function.update (liftTable H) x fun j => !liftTable H x j

/-- The two single-point changes of a one-bit table have total energy at most `2² ‖v‖²`. -/
theorem pointChanges_energy (H : Bool → Bool) (v : EuclideanSpace ℂ (Fin (1 + 1) → Bool)) :
    ∑ x, ‖((xorGate (flipAt H x) : Matrix (Fin (1 + 1) → Bool) (Fin (1 + 1) → Bool) ℂ) -
        (xorGate (liftTable H) : Matrix (Fin (1 + 1) → Bool) (Fin (1 + 1) → Bool) ℂ)).toEuclideanLin
        v‖ ^ 2 ≤ 2 ^ 2 * ‖v‖ ^ 2 :=
  sum_norm_sq_xorGate_update_sub_le (liftTable H) (fun x j => !liftTable H x j) v

/-- The query on wires `2, 0` of a three-wire register. -/
def wires : Fin (1 + 1) ↪ Fin 3 := ⟨![2, 0], by decide⟩

/-- The same family placed on two wires of a three-wire register, next to a reference qubit. -/
theorem pointChanges_placed_energy (H : Bool → Bool)
    (φ : EuclideanSpace ℂ ((Fin 3 → Bool) × Bool)) :
    ∑ x, ‖(((place wires (xorGate (flipAt H x)) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) -
        (place wires (xorGate (liftTable H)) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)) ⊗ₖ
        (1 : Matrix Bool Bool ℂ)).toEuclideanLin φ‖ ^ 2 ≤
      2 ^ 2 * ‖φ‖ ^ 2 :=
  sum_norm_sq_place_xorGate_sub_kronecker_le (liftTable H) (flipAt H) (fun x => {x})
    (fun _ _ h => Set.disjoint_singleton.mpr h) (fun _ _ hx => Function.update_of_ne hx _ _)
    wires Bool φ

end CslibFrontierTests.Crypto.UCQuantumXorOracle
