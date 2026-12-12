/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.AesMasked.SBoxRun

/-!
# Kernel run of OpenTitan's masked S-box netlist: chunk 0

`2048` runs of the S-box netlist (`CslibFrontierTests.AesMasked.chunkCheck`): every data share
`d < 256` with the mask shares `0` to `7`. The check takes about 25 s and
7.4 GB in the kernel, so each chunk has its own module.
-/

public section

namespace CslibFrontierTests.AesMasked

/-- Chunk `0`: mask shares `0` to `7`. -/
theorem chunkCheck_0 : chunkCheck 0 = true := by decide +kernel

end CslibFrontierTests.AesMasked
