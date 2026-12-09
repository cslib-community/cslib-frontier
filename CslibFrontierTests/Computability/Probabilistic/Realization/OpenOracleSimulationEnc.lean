/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encStepCall` (`StepCall`) and `encStepSymbols` (`StepSymbols`) in
-- `Computability.Probabilistic.Realization.OpenOracleSimulation`.
import all CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation

/-!
# Encoding Layout Tests for `OpenOracleSimulation`

Checked `rfl` equalities verifying that the private `enc_structure` definitions `encStepCall`
(`StepCall`) and `encStepSymbols` (`StepSymbols`) in
`CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation` agree bit-for-bit
with their former nested `encProd` layouts.
-/

namespace Cslib.Probability.OpenOracleSimulation

open _root_.Turing.MultiTapeTM

example {k : ℕ} {Control Operation α State : Type} [Finite Control] [Fintype Operation]
    (input : α ↪ List Bool) (stateEncoding : State ↪ List Bool)
    (x : StepCall k Control Operation α State) :
    encStepCall input stateEncoding x =
      encProd input (encProd encFiniteConfig stateEncoding) (x.caller, x.config, x.state) := rfl

example {k : ℕ} {Operation : Type} [Fintype Operation] (s : StepSymbols k Operation) :
    encStepSymbols s =
      encProd (encFinEnum (Option Bool))
        (encProd (encFinEnum (Fin k → Option Bool))
          (encProd (encFinite (Operation → Option Bool)) encBool))
        (s.inputSym, s.workSyms, s.answerSyms, s.coin) := rfl

end Cslib.Probability.OpenOracleSimulation
