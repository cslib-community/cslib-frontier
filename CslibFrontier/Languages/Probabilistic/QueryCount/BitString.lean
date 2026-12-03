/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Query budget for uniform bit strings

The fixed-length binary sampler is bounded by its length times the price of one fair bit.
-/

public section

namespace Cslib.BitString

open OracleComp

/-- Sampling `n` bits charges the price of the binary query `1` at most `n` times. -/
theorem isCostBounded_sampleList (cost : ℕ → ℕ) (n : ℕ) :
    IsCostBounded cost (sampleList n) (n * cost 1) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    have hb : IsCostBounded cost (ProbComp.uniform Bool) (cost 1) :=
      (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query 1)
    rw [sampleList, Nat.succ_mul, Nat.add_comm]
    exact hb.bind fun bit => ih.bind fun rest => .pure (bit :: rest) 0

end Cslib.BitString
