/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Efficient
import all CslibFrontier.Crypto.Primitives.Garbling.HalfGates.Simulator
import all CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Efficient
import all CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Simulator

/-!
# Encoding-preservation tests for garbling efficiency and simulator inputs

Checked equalities confirming that the `enc_structure` encodings of `HalfGates.GbInput`,
`HalfGates.SimInput`, `FreeXOR.GbInput`, `FreeXOR.SimPropParams`, and `FreeXOR.SimInput` produce
the exact same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto.Garbling Turing.MultiTapeTM

example (k : ℕ) (circuit : XorAndCircuit) (coins : List Bool) :
    HalfGates.encGbInput ⟨k, circuit, coins⟩ =
      encProd encUnary (encProd encXorAndCircuit encBits) (k, circuit, coins) :=
  rfl

example (k : ℕ) (output : List Bool) (circuit : XorAndCircuit) :
    HalfGates.encSimInput ⟨k, output, circuit⟩ =
      encProd encUnary (encProd encBits encXorAndCircuit) (k, output, circuit) :=
  rfl

example (k : ℕ) (circuit : ValidCircuit) (coins : List Bool) :
    FreeXOR.encGbInput ⟨k, circuit, coins⟩ =
      encProd encUnary (encProd encValidCircuit encBits) (k, circuit, coins) :=
  rfl

example (k inLen : ℕ) (free coins : List Bool) :
    FreeXOR.encSimPropParams ⟨k, inLen, free, coins⟩ =
      encProd encUnary (encProd encUnary (encProd encBits encBits)) (k, inLen, free, coins) :=
  rfl

example (k : ℕ) (output : List Bool) (topology : FreeXOR.XorTopology) :
    FreeXOR.encSimInput ⟨k, output, topology⟩ =
      encProd encUnary (encProd encBits FreeXOR.encXorTopology) (k, output, topology) :=
  rfl
