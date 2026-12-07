/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Trace

/-!
# Tests for Word-RAM HPV trace and codec
-/

namespace Cslib.WordRAM.HPV.Tests

example : initCPU 3 = .running 0 (fun _ => 0) := rfl

example : WriteInfo.none.hasWrite = false := rfl

example (x : List Bool) : initMem x 0 = x.length := rfl

end Cslib.WordRAM.HPV.Tests
