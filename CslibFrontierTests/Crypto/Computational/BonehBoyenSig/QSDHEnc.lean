/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layout of private `enc_structure` encoding
-- `encModPolyArg` (`ModPolyArg`) in `Crypto.Computational.BonehBoyenSig.QSDH`.
import all CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH

/-!
# Encoding Layout Tests for `BonehBoyenSig.QSDH`

Checked `rfl` equality verifying that the private `enc_structure` definition `encModPolyArg`
(`ModPolyArg`) in `CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH` matches its flat
right-nested `encProd` wire layout.
-/

namespace Cslib.Crypto.BonehBoyenSig

open Turing.MultiTapeTM

example (p : ModPolyArg) :
    encModPolyArg p =
      encProd encNat (encProd encNat (encList encNat)) (p.modulus, p.point, p.coeffs) := rfl

end Cslib.Crypto.BonehBoyenSig
