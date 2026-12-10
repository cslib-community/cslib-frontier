/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import all CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import all CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
import all CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import all CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace
import all CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP

/-!
# Encoding-word regression tests for `Oracle` and `BQP.Counting` internal records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.BQPCountingEnc

open Cslib.Quantum Turing.MultiTapeTM

example (reg path : List Bool) (phase : Bool) :
    encPathState ⟨reg, path, phase⟩ =
      encProd encBits (encProd encBits encBool) (reg, path, phase) := rfl

example (isH : Bool) (t : ℕ) (cs : List ℕ) :
    encGateFields ⟨isH, t, cs⟩ = encGateCode (isH, t, cs) := rfl

example (reg path : List Bool) (phase isH : Bool) (t : ℕ) (cs : List ℕ) :
    encPathStepIn ⟨⟨reg, path, phase⟩, ⟨isH, t, cs⟩⟩ =
      encProd (encProd encBits (encProd encBits encBool)) encGateCode
        ((reg, path, phase), (isH, t, cs)) := rfl

end CslibFrontierTests.BQPCountingEnc

namespace CslibFrontierTests.OracleBQPPathLoopState

open Cslib.Complexity Turing.MultiTapeTM

-- `encPathLoopState` agrees bit-for-bit with the former right-nested tuple encoding.
example (st : PathLoopState) :
    encPathLoopState st =
      encProd (encList (encOption Cslib.Quantum.encGateCode))
        (encProd encBits (encProd encBits encBool))
        (st.gates, st.state, st.path, st.sign) := rfl

end CslibFrontierTests.OracleBQPPathLoopState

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

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.RealifiedTraceEnc

open Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM

example (gates : List RealUInst) (state path : List Bool) (sign : Bool) :
    encRealPathLoopState ⟨gates, state, path, sign⟩ =
      encProd (encList encRealUInst) (encProd encBits (encProd encBits encBool))
        (gates, (state, (path, sign))) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.RealifiedTraceEnc

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

example (n : ℕ) (s : List Bool) :
    encZPPOracleParam ⟨n, s⟩ = encProd encUnary encBits (n, s) := rfl

example (n : ℕ) (s q : List Bool) :
    encZPPOracleQuery ⟨⟨n, s⟩, q⟩ =
      encProd (encProd encUnary encBits) encBits ((n, s), q) := rfl

example (k m n : ℕ) (s : List Bool) (cfg : FiniteConfig k Bool (Fin m) Unit) (valid : Bool) :
    encZPPSimStepIn k m ⟨⟨n, s⟩, cfg, valid⟩ =
      encProd (encProd encUnary encBits)
        (encProd (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)) encBool)
        ((n, s), (cfg, valid)) := rfl

end Cslib.Complexity
