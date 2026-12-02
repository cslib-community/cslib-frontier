/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.MCSP.NTIME

/-!
# Tests for MCSP in nondeterministic quasi-linear time

Checks that the hypothesis of `Cslib.GapMCSP.exists_yesSet_mem_NTIME_polylog` holds for the
thresholds `m ^ k` of McKay, Murray and Williams.
-/

namespace Cslib.GapMCSP.Tests.NTIME

open Turing.MultiTapeTM Cslib.Complexity

-- The threshold `m ^ k` is polynomial-time in unary, so `MCSP[m ^ k]` is in quasi-linear
-- nondeterministic time.
example (k : ℕ) :
    ∃ K, (GapMCSP.yesSet (fun m => m ^ k) : Set (List Bool)) ∈
      NTIME encBits fun n => (n + 1) * (Nat.log 2 n + 1) ^ K :=
  exists_yesSet_mem_NTIME_polylog (ComputableInPolyTime.unary_pow k)

end Cslib.GapMCSP.Tests.NTIME
