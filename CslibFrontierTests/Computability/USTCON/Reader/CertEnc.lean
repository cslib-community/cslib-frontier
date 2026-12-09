/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `encReingoldEval`, `encStateFlat`.
import all CslibFrontier.Computability.USTCON.Reader.Cert

/-!
# USTCON Reader Cert Private Encoding Layout Tests

Checks the `enc_structure` wire layouts of the private encoding helpers in
`CslibFrontier.Computability.USTCON.Reader.Cert`:
`ReingoldEvalState (ℕ × ℕ) Label` (`encReingoldEval`, bit-for-bit identical to `encEval`) and
`State` (`encStateFlat`, purely private flattened right-nested helper replacing the nested `Tuple`
encoding inside the step-certificate proofs).
-/

namespace CslibFrontierTests.Computability.USTCON.Reader.CertEnc

open Cslib.USTCON.Reader Cslib.RotationMap Cslib.Reachability.Reingold Turing.MultiTapeTM

example (v : ℕ × ℕ) (low : List Label) (fr : List (ReingoldPc × Label)) :
    encReingoldEval ⟨v, low, fr⟩ = encEval (v, low, fr) :=
  rfl

example (ctl : Ctl) (cnt n s t depth len c w j : ℕ) (ev : ReingoldEvalState (ℕ × ℕ) Label) :
    encStateFlat ⟨ctl, cnt, n, s, t, depth, len, c, w, j, ev⟩ =
      encProd encCtl (encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat (encProd encNat (encProd encNat
          (encProd encNat encReingoldEval)))))))))
        (ctl, (cnt, (n, (s, (t, (depth, (len, (c, (w, (j, ev)))))))))) :=
  rfl

end CslibFrontierTests.Computability.USTCON.Reader.CertEnc
