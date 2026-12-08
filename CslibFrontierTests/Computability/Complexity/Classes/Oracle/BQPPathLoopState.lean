/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `Oracle.BQP.Counting` `PathLoopState` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting

/-!
# Encoding-word regression test for private `PathLoopState`

Checks by `rfl` that `encPathLoopState` (declared via `private enc_structure`) agrees bit-for-bit
with the former right-nested `encProd` tuple encoding.
-/

namespace CslibFrontierTests.OracleBQPPathLoopState

open Cslib.Complexity Turing.MultiTapeTM

-- `encPathLoopState` agrees bit-for-bit with the former right-nested tuple encoding.
example (st : PathLoopState) :
    encPathLoopState st =
      encProd (encList (encOption Cslib.Quantum.encGateCode))
        (encProd encBits (encProd encBits encBool))
        (st.gates, st.state, st.path, st.sign) := rfl

end CslibFrontierTests.OracleBQPPathLoopState
