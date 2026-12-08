/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding
-- `encPopTraceState` (on private structure `PopTraceState`) in `Classes.Oracle.ParallelNP`
-- matches its framed `encProd` field layout bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP

/-!
# Encoding word-preservation tests for `Classes.Oracle.ParallelNP`

Checked equality verifying that the private `enc_structure` encoding `encPopTraceState` (for
`PopTraceState`) matches its framed right-nested `encProd` field layout bit-for-bit.
-/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

example (k : ℕ) (Control Operation : Type) [Finite Control] [Fintype Operation]
    (cfg : FiniteConfig k Bool Control Operation) (answers : List Bool)
    (queries : List (List Bool)) :
    encPopTraceState ⟨cfg, answers, queries⟩ =
      encProd (encFiniteConfig (k := k) (State := Control) (Oracle := Operation))
        (encProd encBits (encList encBits))
        (cfg, (answers, queries)) := rfl

end Cslib.Complexity
