/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layout of the purely private
-- `encCtx` encoding in `Problems.SharpDNF.KarpLubyMadras.PolyTime`.
import all CslibFrontier.Computability.Complexity.Problems.SharpDNF.KarpLubyMadras.PolyTime

/-!
# Encoding layout tests for `Problems.SharpDNF.KarpLubyMadras.PolyTime`

Checked equality verifying the wire layout of the purely private `enc_structure` encoding
`encCtx` in `CslibFrontier.Computability.Complexity.Problems.SharpDNF.KarpLubyMadras.PolyTime`.
-/

open Cslib.Complexity Cslib.Complexity.KarpLubyMadras Cslib.Logic.PL Turing.MultiTapeTM

example (term : Term ℕ) (vars : List ℕ) (word : List Bool) :
    encCtx ⟨term, vars, word⟩ =
      encProd encTerm (encProd (encList encNat) encBits) (term, vars, word) :=
  rfl
