/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private internal `enc_structure` encodings of the budgeted universal fold state and input header
-- are verified against their pre-migration nested `encProd` layouts.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget

/-!
# Encodings of budgeted universal machine fold records

Checked equalities verifying that the `enc_structure` encodings in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget` produce the same
encoded words as the former tuple encodings.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

example (st : St) (b : ℕ) (out : List ℕ) :
    eSSt ⟨st, b, out⟩ = encProd eSt (encProd encUnary (encList encUnary)) (st, b, out) := rfl

example (d : Desc) (t b : ℕ) :
    eBudgetHeader ⟨d, t, b⟩ = encProd eDesc (encProd encNat encUnary) (d, t, b) := rfl
