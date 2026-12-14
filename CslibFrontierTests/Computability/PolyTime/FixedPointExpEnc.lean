/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Computability.PolyTime.FixedPointExp

/-!
# Encoding-preservation tests for `Computability.PolyTime.FixedPointExp`

Checked equalities confirming that `encArctanState`, `encExpNegParam`, and `encExpNegState` produce
the exact same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.FixedPointExp Turing.MultiTapeTM

example (idx powTerm acc : ℕ) :
    encArctanState ⟨idx, powTerm, acc⟩ =
      encProd encNat (encProd encNat encNat) (idx, (powTerm, acc)) :=
  rfl

example (scale zFp : ℕ) :
    encExpNegParam ⟨scale, zFp⟩ = encProd encNat encNat (scale, zFp) :=
  rfl

example (idx term acc : ℕ) :
    encExpNegState ⟨idx, term, acc⟩ =
      encProd encNat (encProd encNat encNat) (idx, (term, acc)) :=
  rfl
