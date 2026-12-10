/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding `encLoadArgs`
-- in `BlockComputation.QueryReplayLoad` matches the public `encArgs` layout bit-for-bit.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayLoad

/-!
# Encoding-preservation tests for `BlockComputation.QueryReplayLoad`

Checked equality confirming that the private `enc_structure` encoding `encLoadArgs` produces the
exact same bitstrings as `encArgs`.
-/

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Load

open MultiTapeTM

example {k : ℕ} {Q : Type} [Finite Q] (inputLength width : ℕ) (origin : ℕ × ℕ)
    (control : Option Q) (residues : Option (Fin k) → ℕ) (track : OutputSummary)
    (cells : Fin k → List ℕ) :
    encLoadArgs ⟨inputLength, width, origin, control, residues, track, cells⟩ =
      encArgs (inputLength, width, origin, control, residues, track, cells) :=
  rfl

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Load
