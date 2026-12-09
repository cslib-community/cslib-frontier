/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Uses `import all` solely to verify bit-for-bit encoding layouts of the private `enc_structure`
-- definitions (`encUGState`, `encUGScanIn`, `encUGStepIn`) and helper structures (`UGScanIn`,
-- `UGStepIn`) in `CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity`.
import all CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity

/-!
# Encoding layout tests for `UniqueGames.Complexity`

Checks that the private `enc_structure` definitions (`encUGState`, `encUGScanIn`, `encUGStepIn`)
over `State` and the private helper structures (`UGScanIn`, `UGStepIn`) match their right-nested
`encProd` encodings bit-for-bit by `rfl`.
-/

namespace CslibFrontierTests.Computability.PCP.UniqueGamesComplexityEnc

open Cslib.Complexity.UniqueGames.Propagation Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

example (L : ℕ) (S : State (Fin L)) :
    encUGState L S =
      encProd (encUGTable L) (encProd (encUGCand L) (encProd encUGVerts encUGVerts))
        (S.table, S.cand, S.stack, S.comp) :=
  rfl

example (L : ℕ) (q : UGScanIn L) :
    encUGScanIn L q =
      encProd (encUGGraph L) (encProd (encUGState L) encUnary)
        (q.graph, q.state, q.vertex) :=
  rfl

example (L : ℕ) (p : UGStepIn L) :
    encUGStepIn L p =
      encProd (encUGGraph L) (encProd (encUGState L) (encUGEdge L))
        (p.graph, p.state, p.edge) :=
  rfl

end CslibFrontierTests.Computability.PCP.UniqueGamesComplexityEnc
