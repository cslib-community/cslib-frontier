/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `BelowVerifyIn`, `encBelowVerifyIn`, `BelowOracleOut`,
-- `encBelowOracleOut`.
import all CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues

/-!
# PropositionQ FewValues Private Encoding Layout Tests

Checks the `enc_structure` wire layouts of the private encoding helpers in
`CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.FewValues`:
`BelowVerifyIn` (`encBelowVerifyIn`) and `BelowOracleOut` (`encBelowOracleOut`), both purely
private flattened right-nested helpers inside `mem_NPMVWithOracle_below`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.TFNP.PropositionQ.FewValuesEnc

open Cslib.Complexity Turing.MultiTapeTM

example (word value cert : List Bool) :
    encBelowVerifyIn ⟨word, value, cert⟩ =
      encProd encBits (encProd encBits encBits) (word, (value, cert)) :=
  rfl

example (leftOk rightOk : Bool) (code : List Bool) :
    encBelowOracleOut ⟨leftOk, rightOk, code⟩ =
      encProd encBool (encProd encBool encBits) (leftOk, (rightOk, code)) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.TFNP.PropositionQ.FewValuesEnc
