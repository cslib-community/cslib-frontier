/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the private `enc_structure` encodings `encForallLtQuery`,
-- `encForallLtState`, `encNatRecState`, `encHaltCall`, `encHaltCallUnary`, `encGapDescCtx`,
-- `encGapLenCtx`, and `encGapFloorSpec` (on private structures `ForallLtQuery`, `ForallLtState`,
-- `NatRecState`, `HaltCall`, `GapDescCtx`, `GapLenCtx`, and `GapFloorSpec`) in
-- `Classes.Hierarchy.MachineGap` against their `encProd` layouts.
import all CslibFrontier.Computability.Complexity.Classes.Hierarchy.MachineGap

/-!
# Encoding layout tests for `Classes.Hierarchy.MachineGap`

Checked equalities for the private `enc_structure` encodings in `Classes.Hierarchy.MachineGap`:
- `encForallLtQuery`, `encForallLtState`, `encNatRecState`, `encGapDescCtx`, `encGapLenCtx`, and
  `encGapFloorSpec` (for `ForallLtQuery`, `ForallLtState`, `NatRecState`, `GapDescCtx`,
  `GapLenCtx`, and `GapFloorSpec`) preserve their former private `encProd` tuple layouts
  bit-for-bit;
- `encHaltCall` and `encHaltCallUnary` (for `HaltCall`) verify their new flat right-nested private
  `encProd` layouts (migrated from purely private left-nested tuples, with 0 public encoded-word
  changes).
-/

namespace Turing.MultiTapeTM

example {α : Type} (encA : α ↪ List Bool) (a : α) (bound : ℕ) :
    encForallLtQuery α encA ⟨a, bound⟩ = encProd encA encNat (a, bound) := rfl

example {α : Type} (encA : α ↪ List Bool) (a : α) (bound idx : ℕ) (acc : Bool) :
    encForallLtState α encA ⟨⟨a, bound⟩, idx, acc⟩ =
      encProd (encProd encA encNat) (encProd encNat encBool) ((a, bound), (idx, acc)) := rfl

example (limit idx acc : ℕ) :
    encNatRecState ⟨limit, idx, acc⟩ =
      encProd encNat (encProd encNat encNat) (limit, (idx, acc)) := rfl

end Turing.MultiTapeTM

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (descBits : List Bool) (bound : ℕ) (word : List Bool) :
    encHaltCall ⟨descBits, bound, word⟩ =
      encProd encBits (encProd encNat encBits) (descBits, (bound, word)) := rfl

example (descBits : List Bool) (bound : ℕ) (word : List Bool) :
    encHaltCallUnary ⟨descBits, bound, word⟩ =
      encProd encBits (encProd encUnary encBits) (descBits, (bound, word)) := rfl

example (descBits : List Bool) (low high : ℕ) :
    encGapDescCtx ⟨descBits, low, high⟩ =
      encProd encBits (encProd encNat encNat) (descBits, (low, high)) := rfl

example (len low high : ℕ) :
    encGapLenCtx ⟨len, low, high⟩ =
      encProd encNat (encProd encNat encNat) (len, (low, high)) := rfl

example (len floor : ℕ) :
    encGapFloorSpec ⟨len, floor⟩ = encProd encNat encNat (len, floor) := rfl

end Cslib.Complexity
