/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.AesMasked.SBoxRun
-- Imported only to build the chunks one after another (each takes about 7.5 GB).
import CslibFrontierTests.AesMasked.SBoxChunk10 -- shake: keep

/-!
# Kernel run of OpenTitan's masked S-box netlist: chunk 21

`2048` runs of the S-box netlist (`CslibFrontierTests.AesMasked.chunkCheck`): every data share
`d < 256` with the mask shares `168` to `175`. The check takes about 25 s and
7.4 GB in the kernel, so each chunk has its own module.
-/

public section

namespace CslibFrontierTests.AesMasked

/-- Chunk `21`: mask shares `168` to `175`. -/
theorem chunkCheck_21 : chunkCheck 21 = true := by decide +kernel

end CslibFrontierTests.AesMasked
