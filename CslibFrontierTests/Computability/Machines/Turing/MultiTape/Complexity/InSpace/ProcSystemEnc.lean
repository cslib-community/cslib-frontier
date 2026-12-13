/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layout of the purely private
-- `encData` encoding in `Complexity.InSpace.ProcSystem`.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem

/-!
# Encoding layout tests for `Complexity.InSpace.ProcSystem`

Checked equality verifying the wire layout of the purely private `enc_structure` encoding
`ProcSystem.encData` in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem`.
-/

open Turing.MultiTapeTM

example {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
    {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}
    (P : ProcSystem encA encPar encReq encB encS)
    (par : Par) (req : Req) (saved : Option (Σ k, (P.proc k).Z)) (ret : Option β) (state : σ) :
    P.encData ⟨par, req, saved, ret, state⟩ =
      encProd encPar
        (encProd encReq
          (encProd (encSilentOption P.encZ) (encProd (encSilentOption encB) encS)))
        (par, req, saved, ret, state) :=
  rfl
