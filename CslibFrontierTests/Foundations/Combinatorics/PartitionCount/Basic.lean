/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.PartitionCount.Basic

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.PartitionCount.Basic`

Concrete monotonicity checks for `Cslib.card_partition_mono`, including the zero boundary and
strictly increasing partition counts.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.PartitionCount.Basic

/-- Reflexive monotonicity at `0`: `p(0) ≤ p(0)`. -/
example : Fintype.card (Nat.Partition 0) ≤ Fintype.card (Nat.Partition 0) :=
  Cslib.card_partition_mono (le_refl 0)

/-- Monotonicity from the empty partition count `p(0) ≤ p(3)`. -/
example : Fintype.card (Nat.Partition 0) ≤ Fintype.card (Nat.Partition 3) :=
  Cslib.card_partition_mono (Nat.zero_le 3)

/-- Monotonicity for small positive integers: `p(2) ≤ p(4)`. -/
example : Fintype.card (Nat.Partition 2) ≤ Fintype.card (Nat.Partition 4) :=
  Cslib.card_partition_mono (by decide)

/-- Monotonicity across non-consecutive integers: `p(3) ≤ p(5)`. -/
example : Fintype.card (Nat.Partition 3) ≤ Fintype.card (Nat.Partition 5) :=
  Cslib.card_partition_mono (by decide)

/-- Monotonicity for consecutive integers: `p(3) ≤ p(4)`. -/
example : Fintype.card (Nat.Partition 3) ≤ Fintype.card (Nat.Partition 4) :=
  Cslib.card_partition_mono (by decide)

end CslibFrontierTests.Foundations.Combinatorics.PartitionCount.Basic
