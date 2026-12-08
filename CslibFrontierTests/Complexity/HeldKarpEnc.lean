/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` to verify the private `enc_structure` migrations
-- `encOddParams`, `encHKParam`, and `encHKState` keep encoded words unchanged
-- while leaving the encodings private.
import all CslibFrontier.Computability.Complexity.Problems.TSP.HeldKarp

/-!
# Encoding word-equality tests for `TSP.HeldKarp` streaming-loop records

Checks that the private `enc_structure` migrations `encOddParams`, `encHKParam`, and
`encHKState` produce the exact encoded words of the former `encProd` tuple encodings.
-/

namespace CslibFrontierTests.HeldKarpEnc

open Cslib.Complexity.TSP Turing.MultiTapeTM

example (p : OddParams) :
    encOddParams p = encProd (encList encNat) encUnary (p.row, p.vertex) :=
  rfl

example (p : HKParam) :
    encHKParam p = encProd (encList (encList encNat)) encUnary (p.dist, p.vertex) :=
  rfl

example (st : HKState) :
    encHKState st =
      encProd (encProd (encList (encList encNat)) encUnary) (encList encRow)
        ((st.param.dist, st.param.vertex), st.table) :=
  rfl

end CslibFrontierTests.HeldKarpEnc
