/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encStepBase` (`StepBase`) in
-- `Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting.SourceRound`.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting.SourceRound

/-!
# Encoding Layout Tests for `DoubleCounting.SourceRound`

Checked `rfl` equality verifying the purely private flat right-nested `enc_structure` layout of
`encStepBase` (`StepBase`) in `DoubleCounting.SourceRound`.
-/

namespace Turing.DoubleCounting.SourceRound

open MultiTapeTM
open NondeterministicQueryMachine (encReadChoice)

example {κ : Type} (encK : κ ↪ List Bool) (x : StepBase κ) :
    encStepBase κ encK x =
      encProd encK (encProd encState encReadChoice) (x.param, x.controller, x.readChoice) := rfl

end Turing.DoubleCounting.SourceRound
