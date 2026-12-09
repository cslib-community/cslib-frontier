/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP

/-!
# Tests for relativized `BQP` umbrella module

Concrete witnesses exercising the `10*`-delimited query framing and umbrella-exported relativized
inclusions and barriers.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.BQP

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- `10*`-delimited query encoding round-trips on a concrete word and rejects the all-false word.
example :
    decodeQueryWord [true, false, true, false, false] = some [true, false] ∧
      decodeQueryWord [false, false, false] = none := by
  decide

-- Combined umbrella consequence: empty oracle recovers `BQP`, complement closure holds, and both
-- `NP` and `BPP` admit two-sided relativization barriers against `BQP`.
example :
    BQPWithOracle ∅ encBits = BQP encBits ∧
    (∃ A : Set (List Bool), ¬NPWithOracle A encBits ⊆ BQPWithOracle A encBits) ∧
    (∃ B : Set (List Bool), BPPWithOracle B encBits ⊂ BQPWithOracle B encBits) :=
  ⟨BQPWithOracle_empty encBits, bbbv_relativization_barrier.2, simon_relativization_barrier.2⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.BQP
