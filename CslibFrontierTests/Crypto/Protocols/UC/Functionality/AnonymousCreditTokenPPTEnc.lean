/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- `import all`: reads private `ACTPartyState`, `encACTPartyState`, `ACTIssueDecided`,
-- `encACTIssueDecided`, `ACTSpendPending`, `encACTSpendPending`, `ACTSpendDecided`,
-- `encACTSpendDecided`, `ACTIssueDecideIn`, `encACTIssueDecideIn`, `ACTSpendRefundIn`,
-- `encACTSpendRefundIn`, and `encACTState` from `AnonymousCreditToken.PPT` to check their
-- encoding layouts.
import all CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.PPT

/-!
# Encoding layout tests for `AnonymousCreditToken.PPT`

Checks by `rfl` that the private `enc_structure` encodings `encACTPartyState` (`ACTPartyState`),
`encACTIssueDecided` (`ACTIssueDecided`), `encACTSpendPending` (`ACTSpendPending`),
`encACTSpendDecided` (`ACTSpendDecided`), `encACTIssueDecideIn` (`ACTIssueDecideIn`), and
`encACTSpendRefundIn` (`ACTSpendRefundIn`) produce identical bitstrings to their former `encProd`
tuple encodings.
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenPPTEnc

open Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM

example (n : ℕ) (party : Fin (n + 1)) (state : ACTState n) :
    encACTPartyState n ⟨party, state⟩ =
      encProd (encFinEnum (Fin (n + 1))) (encACTState n) (party, state) := rfl

example (acc : Bool) (c : List Bool) (a : ℕ) :
    encACTIssueDecided ⟨acc, c, a⟩ =
      encProd encBool (encProd encBits encNat) (acc, c, a) := rfl

example (nid : ℕ) (c : List Bool) (d : ℕ) :
    encACTSpendPending ⟨nid, c, d⟩ =
      encProd encNat (encProd encBits encNat) (nid, c, d) := rfl

example (r? : Option ℕ) (nid : ℕ) (c : List Bool) (d : ℕ) :
    encACTSpendDecided ⟨r?, nid, c, d⟩ =
      encProd (encSilentOption encNat) (encProd encNat (encProd encBits encNat))
        (r?, nid, c, d) := rfl

example (n : ℕ) (ps : ACTPartyState n) (rid : ℕ) (acc : Bool) :
    encACTIssueDecideIn n ⟨ps, rid, acc⟩ =
      encProd (encACTPartyState n) (encProd encNat encBool) (ps, rid, acc) := rfl

example (n : ℕ) (ps : ACTPartyState n) (rid : ℕ) (rf : Option ℕ) :
    encACTSpendRefundIn n ⟨ps, rid, rf⟩ =
      encProd (encACTPartyState n) (encProd encNat (encSilentOption encNat)) (ps, rid, rf) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.Functionality.AnonymousCreditTokenPPTEnc
