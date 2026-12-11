/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encWalkView` (`WalkView`) in
-- `Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathSpace`.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathSpace

/-!
# Encoding Layout Tests for `BlockComputation.ImplicitPathSpace`

Checked `rfl` equality verifying that the private `enc_structure` definition `encWalkView`
(`WalkView`) in `BlockComputation.ImplicitPathSpace` agrees bit-for-bit with `encWalkArgs`.
-/

namespace Turing.MultiTapePTM.BlockComputation.ImplicitPath

open MultiTapeTM

example (x : WalkView) :
    encWalkView x = encWalkArgs (x.schedule, x.horizon, x.path) := rfl

end Turing.MultiTapePTM.BlockComputation.ImplicitPath
