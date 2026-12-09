/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Streaming.MultiPassNIH

open Cslib.Communication Cslib.Streaming

/-!
# Tests for multi-pass streaming NIH simulation

Exercises `concatSeg` on concrete stream segments.
-/

public section

/-- Sample segment function for testing `concatSeg`. -/
def sampleSeg (_j : Fin 2) (b : Bool) : List Bool :=
  if b then [true] else [false]

example : concatSeg sampleSeg (fun _ => true) = [true, true] :=
  rfl

end
