/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Transition
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit

/-!
# Encoding-preservation tests for universal machine `enc_structure` records

Checked equalities confirming that `eSSt`, `eBudgetHeader`, `eRequest`, and `eMid` produce the
exact same bitstrings as their former nested-pair tuple encodings.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

example (st : St) (b : ℕ) (out : List ℕ) :
    eSSt ⟨st, b, out⟩ = encProd eSt (encProd encUnary (encList encUnary)) (st, b, out) := rfl

example (d : Desc) (t b : ℕ) :
    eBudgetHeader ⟨d, t, b⟩ = encProd eDesc (encProd encNat encUnary) (d, t, b) := rfl

example (r : InputCursor.Request) :
    InputCursor.eRequest r = encProd InputCursor.eCache InputCursor.eObservation
      (r.cache, r.observation) := rfl

example (d : Desc) (t : ℕ) (xs : List (Option ℕ)) :
    Windowed.eMid ⟨d, t, xs⟩ = encProd eDesc (encProd encUnary (encList eSym)) (d, t, xs) := rfl
