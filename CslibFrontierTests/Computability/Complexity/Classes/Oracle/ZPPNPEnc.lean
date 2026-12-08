/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encZPPOracleParam`, `encZPPOracleQuery`, `encZPPOracleRow`, and `encZPPSimStepIn`
-- (on private structures `ZPPOracleParam`, `ZPPOracleQuery`, `ZPPOracleRow`, and
-- `ZPPSimStepIn`) in `Classes.Oracle.ZPPNP` match their former nested `encProd` layouts
-- bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP

/-!
# Encoding word-preservation tests for `Classes.Oracle.ZPPNP`

Checked equalities verifying that the private `enc_structure` encodings `encZPPOracleParam`,
`encZPPOracleQuery`, `encZPPOracleRow`, and `encZPPSimStepIn` (for `ZPPOracleParam`,
`ZPPOracleQuery`, `ZPPOracleRow`, and `ZPPSimStepIn`) produce bit-for-bit identical words to
their former nested `encProd` tuple encodings.
-/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

example (n : ℕ) (s : List Bool) :
    encZPPOracleParam ⟨n, s⟩ = encProd encUnary encBits (n, s) := rfl

example (n : ℕ) (s q : List Bool) :
    encZPPOracleQuery ⟨⟨n, s⟩, q⟩ =
      encProd (encProd encUnary encBits) encBits ((n, s), q) := rfl

example (n : ℕ) (s q : List Bool) (j : ℕ) :
    encZPPOracleRow ⟨⟨⟨n, s⟩, q⟩, j⟩ =
      encProd (encProd (encProd encUnary encBits) encBits) encUnary (((n, s), q), j) := rfl

example (k m n : ℕ) (s : List Bool) (cfg : FiniteConfig k Bool (Fin m) Unit) (valid : Bool) :
    encZPPSimStepIn k m ⟨⟨n, s⟩, cfg, valid⟩ =
      encProd (encProd encUnary encBits)
        (encProd (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)) encBool)
        ((n, s), (cfg, valid)) := rfl

end Cslib.Complexity
