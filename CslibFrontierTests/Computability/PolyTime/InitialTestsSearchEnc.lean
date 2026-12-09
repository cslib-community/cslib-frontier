/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encAllIdxState`, `encSearchPay`, `encSearchState`, `encBiasHdr`, `encBiasQ`, `encLocalHdr`,
-- `encLocalQ`, and `encNMBInput` (on private structures `AllIdxState`, `SearchPay`, `SearchState`,
-- `BiasHdr`, `BiasQ`, `LocalHdr`, `LocalQ`, and `NMBInput`) match the former nested-pair tuple
-- encodings bit-for-bit.
import all CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch

/-!
# Encoding-preservation tests for `Computability.PolyTime.BitString.InitialTestsSearch`

Checked equalities confirming that `encAllIdxState` (`AllIdxState`), `encSearchPay` (`SearchPay`),
`encSearchState` (`SearchState`), `encBiasHdr` (`BiasHdr`), `encBiasQ` (`BiasQ`), `encLocalHdr`
(`LocalHdr`), `encLocalQ` (`LocalQ`), and `encNMBInput` (`NMBInput`) produce the exact same
bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Complexity.InitialTestsSearch Turing.MultiTapeTM

example {γ : Type} (encCtx : γ ↪ List Bool) (ctx : γ) (ok : Bool) :
    encAllIdxState encCtx ⟨ctx, ok⟩ = encProd encCtx encBool (ctx, ok) :=
  rfl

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

example (n m B : ℕ) :
    encNMBInput ⟨n, m, B⟩ = encProd encUnary (encProd encUnary encUnary) (n, m, B) :=
  rfl
