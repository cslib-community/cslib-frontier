/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch

/-!
# Encoding-preservation tests for `Computability.PolyTime.BitString.InitialTestsSearch`

Checked equalities confirming that `encSearchPay`, `encSearchState`, `encBiasHdr`, `encBiasQ`,
`encLocalHdr`, and `encLocalQ` produce the exact same bitstrings as the former nested-pair tuple
encodings.
-/

open Cslib.Complexity.InitialTestsSearch Turing.MultiTapeTM

example (found : Bool) (best : List (List Bool)) :
    encSearchPay ⟨found, best⟩ = encProd encBool (encList encBits) (found, best) :=
  rfl

example {Q : Type} (encQ : Q ↪ List Bool) (q : Q) (found : Bool) (best : List (List Bool)) :
    encSearchState encQ ⟨q, ⟨found, best⟩⟩ =
      encProd encQ (encProd encBool (encList encBits)) (q, (found, best)) :=
  rfl

example (ell d maxBiasNum maxBiasDen : ℕ) :
    encBiasHdr ⟨ell, d, maxBiasNum, maxBiasDen⟩ =
      encProd encUnary (encProd encUnary (encProd encNat encNat))
        (ell, d, maxBiasNum, maxBiasDen) :=
  rfl

example (ell d maxBiasNum maxBiasDen : ℕ) (shifts : List (List Bool)) :
    encBiasQ ⟨⟨ell, d, maxBiasNum, maxBiasDen⟩, shifts⟩ =
      encProd (encProd encUnary (encProd encUnary (encProd encNat encNat))) (encList encBits)
        ((ell, d, maxBiasNum, maxBiasDen), shifts) :=
  rfl

example (c d minDist : ℕ) :
    encLocalHdr ⟨c, d, minDist⟩ = encLocalCodeParams (c, d, minDist) :=
  rfl

example (c d minDist : ℕ) (matrix : List (List Bool)) :
    encLocalQ ⟨⟨c, d, minDist⟩, matrix⟩ =
      encProd encLocalCodeParams (encList encBits) ((c, d, minDist), matrix) :=
  rfl
