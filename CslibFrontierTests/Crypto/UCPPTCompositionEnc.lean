/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- `encHandlerCall` / nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Protocols.UC.PPT.Composition

/-!
# Encoding-preservation tests for `UC.PPT.Composition`

Checked equalities confirming that `callRequestEnc` and `callEnc` produce the exact same bitstrings
as the former nested-pair and `encHandlerCall` tuple encodings.
-/

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

example {ι : Type} {Q : ι → Type} (iE : WordInterface Q) (ch : iE.Channel) (payload : List Bool) :
    callRequestEnc iE ⟨ch, payload⟩ = encProd (encFinite iE.Channel) encBits (ch, payload) :=
  rfl

example {n : ℕ} {ι : Type} {Q : ι → Type} (iE : WordInterface Q) (p : PPTParam n)
    (ch : iE.Channel) (payload stateWord : List Bool) :
    callEnc n iE ⟨p, ⟨ch, payload⟩, stateWord⟩ =
      encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
        (p, ((ch, payload), stateWord)) :=
  rfl
