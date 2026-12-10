/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encAuthRoutedIn`, `encKeRoutedIn`, `encStepSubIn`, `encSimCtx`, `encMatIn`, `encObserveIn`,
-- and `encFetchIn` (on private structures `AuthRoutedIn`, `KeRoutedIn`, `StepSubIn`, `SimCtx`,
-- `MatIn`, `ObserveIn`, and `FetchIn`) in `OTPSecureChannel.Certificates` match their framed
-- right-nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates

/-!
# Encoding layout tests for `OTPSecureChannel.Certificates`

Checked equalities verifying the framed right-nested `encProd` layouts of the purely private
`enc_structure` encodings `encAuthRoutedIn`, `encKeRoutedIn`, `encStepSubIn`, `encSimCtx`,
`encMatIn`, `encObserveIn`, and `encFetchIn` (for `AuthRoutedIn`, `KeRoutedIn`, `StepSubIn`,
`SimCtx`, `MatIn`, `ObserveIn`, and `FetchIn`): `encSimCtx` preserves its former nested `encProd`
layout bit-for-bit, while the other six flatten left-nested private helper tuples to flat
right-nested layouts without changing any public encoded words.
-/

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

example (C : F2) (s : AuthState) (q : PadNetQ) :
    encAuthRoutedIn ⟨C, s, q⟩ =
      encProd encF2 (encProd encAuthState authIdealNetPort.query) (C, (s, q)) := rfl

example (C : F2) (s : KeState) (q : KeQ) :
    encKeRoutedIn ⟨C, s, q⟩ =
      encProd encF2 (encProd encKeState keNet.query) (C, (s, q)) := rfl

example (C : F2) (s : PadSimState) (q : SubQ) :
    encStepSubIn ⟨C, s, q⟩ =
      encProd encF2 (encProd encPadSimState padSubPort.query) (C, (s, q)) := rfl

example (p : PPTParam 2) (q : SubQ) (s : PadSimState) :
    encSimCtx ⟨p, q, s⟩ =
      encProd encP (encProd padSubPort.query encPadSimState) (p, (q, s)) := rfl

example (p : PPTParam 2) (needs : Bool) (got : Option (List Bool)) (ct : List Bool)
    (s : PadSimState) :
    encMatIn ⟨p, needs, got, ct, s⟩ =
      encProd encP (encProd encBool (encProd encOB (encProd encBits encPadSimState)))
        (p, (needs, (got, (ct, s)))) := rfl

example (C : F2) (s : PadSimState) (st : SmtStatus) :
    encObserveIn ⟨C, s, st⟩ =
      encProd encF2 (encProd encPadSimState smtBack.reply) (C, (s, st)) := rfl

example (p : PPTParam 2) (s : PadSimState) (st : SmtStatus) :
    encFetchIn ⟨p, s, st⟩ =
      encProd encP (encProd encPadSimState smtBack.reply) (p, (s, st)) := rfl

end Cslib.Crypto.Protocols.UC
