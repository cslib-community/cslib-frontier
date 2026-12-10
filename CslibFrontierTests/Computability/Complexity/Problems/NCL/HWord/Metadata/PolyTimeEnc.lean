/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encStatePosition` (`StatePosition`) in `NCL.HWord.Metadata.PolyTime`.
import all CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Metadata.PolyTime

/-!
# Encoding Layout Tests for `NCL.HWord.Metadata.PolyTime`

Checked `rfl` equality verifying that the private `enc_structure` definition `encStatePosition`
(`StatePosition`) in `CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Metadata.PolyTime`
matches its flat right-nested `encProd` wire layout.
-/

namespace Cslib.Complexity.NCL.HWord.Metadata

open Turing.MultiTapeTM

example {q : ℕ} (p : StatePosition q) :
    encStatePosition q p =
      encProd encUnary (encProd (encWord q) encUnary) (p.length, p.word, p.pos) := rfl

end Cslib.Complexity.NCL.HWord.Metadata
