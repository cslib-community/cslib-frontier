/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the right-nested `encProd` layout of the purely private
-- `encSimCall` encoding in `DiffieHellman.GapCDH.WordKEM`.
import all CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.WordKEM

/-!
# Encoding layout tests for `DiffieHellman.GapCDH.WordKEM`

Checked equality verifying the wire layout of the purely private `enc_structure` encoding
`encSimCall` in `CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.WordKEM`.
-/

open Cslib.Crypto Turing.MultiTapeTM

example (F : DecodablePrimeOrderGroupFamily) (input : GapCDHInput F.toPrimeOrderGroupFamily)
    (op : DHKEMOp) (arg : List Bool) (table : List DHKEMSimEntry) :
    DecodablePrimeOrderGroupFamily.encSimCall F ⟨input, op, arg, table⟩ =
      encProd (encGapCDHInput F.toPrimeOrderGroupFamily)
        (encProd (encFinEnum DHKEMOp) (encProd encBits (encList encDHKEMSimEntry)))
        (input, op, arg, table) :=
  rfl
