/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Defs
public import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses

/-!
# Four-Russians BitOp Predicates and Concrete Witness Tests

Covers prefix-sentinel arithmetic (`prefixIndex`), runtime input-width capping and
out-of-domain faults in `extendBitOps` / `capBitOps`, `packSmallConfig` round-trips, and
concrete non-trivial `BitOp` witnesses (`popcountBitOp`, `countZerosBitOp`, `superexp`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansDefs

open Cslib.WordRAM Cslib.WordRAM.FourRussians

private def sampleBitOp : BitOp := fun k x => k + x.val % 2

/-! ## Prefix indexing and runtime `capBitOps` fault semantics -/

example : prefixIndex 0 0 = 1 := rfl
example : prefixIndex 2 3 = 7 := rfl
example : prefixIndex 2 3 ≠ prefixIndex 3 3 := by decide

example : (extendBitOps .standard ![sampleBitOp] (some 2)).interp 16 (.inr 0) ![3, 5] = none :=
  rfl

example : (extendBitOps .standard ![sampleBitOp] (some 2)).interp 16 (.inr 0) ![2, 4] = none :=
  rfl

example : (extendBitOps .standard ![sampleBitOp] (some 2)).interp 16 (.inr 0) ![2, 3] = some 3 :=
  rfl

example : (capBitOps 1 (.op (.alu (.inr 0) 0 ![1, 2])) :
    Code (extendBitOps .standard ![sampleBitOp] (some 1)) 3).eval 16 1
      ((Data.init []).set 1 2 |>.set 2 3) = none := by
  decide

example (kMax q : ℕ) (ops : Fin q → BitOp) (nReg : ℕ)
    (c : Code (extendBitOps .standard ops none) nReg)
    (hreg : IsRegOnlyCode c) (hnw : ¬c.ReadsWidth) :
    IsRegOnlyCode (capBitOps kMax c) ∧ ¬(capBitOps kMax c).ReadsWidth :=
  ⟨(capBitOps_isRegOnly kMax c).mpr hreg, (capBitOps_not_readsWidth kMax c).mpr hnw⟩

/-! ## `packSmallConfig` round-trip and boundary behavior -/

private def taggedPair (b k : ℕ) (cfg : Fin (2 ^ b)) (x : Fin (2 ^ k)) : ℕ :=
  100 * k + 10 * cfg.val + x.val

example : packSmallConfig taggedPair 4 ⟨8, by decide⟩ = 101 := by decide
example : packSmallConfig taggedPair 4 ⟨2, by decide⟩ = 0 := by decide

/-! ## Concrete `BitOp` witnesses (`popcountBitOp`, `countZerosBitOp`, `superexp`) -/

example : popcountBitOp 0 ⟨0, by decide⟩ = 0 := by decide
example : popcountBitOp 4 ⟨13, by decide⟩ = 3 := by decide
example : countZerosBitOp 0 ⟨0, by decide⟩ = 0 := by decide
example : countZerosBitOp 4 ⟨13, by decide⟩ = 1 := by decide

example : LookupTableCompatible popcountBitOp := popcountBitOp_lookupTableCompatible
example : LookupTableCompatible countZerosBitOp := countZerosBitOp_lookupTableCompatible
example : NonAdaptiveFriendly popcountBitOp := popcountBitOp_nonAdaptiveFriendly
example : LookupTableFriendly popcountBitOp := popcountBitOp_lookupTableFriendly

example : countZerosBitOp 2 ⟨1, by decide⟩ ≠ countZerosBitOp 4 ⟨1, by decide⟩ ∧
    ¬LookupTableCompatible (fun k _ => 2 ^ (k * k)) :=
  ⟨countZerosBitOp_two_ne_four, superexp_not_lookupTableCompatible⟩

end CslibFrontierTests.WordRAMFourRussiansDefs
