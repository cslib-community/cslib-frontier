/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` to verify the private `enc_structure` migrations
-- `encStepParams`, `encStepInput`, `encStepPosition`, and `encStepState` keep encoded words
-- unchanged while leaving the encodings private.
import all CslibFrontier.Crypto.Primitives.Garbling.BinaryToOneHot.Asymptotic

/-!
# Encoding word-equality tests for `BinaryToOneHot.Asymptotic` step records

Checks that the private `enc_structure` migrations `encStepParams`, `encStepInput`,
`encStepPosition`, and `encStepState` produce the exact encoded words of the former
`encProd` tuple encodings.
-/

namespace CslibFrontierTests.BinaryToOneHotStepEnc

open Cslib.Crypto.Garbling.BinaryToOneHot Turing.MultiTapeTM

example (p : StepParams) :
    encStepParams p = encProd encUnary encBits (p.secParam, p.indexBits) :=
  rfl

example (p : StepInput) :
    encStepInput p =
      encProd (encProd encUnary encBits) encBits
        ((p.params.secParam, p.params.indexBits), p.matrixBits) :=
  rfl

example (pos : StepPosition) :
    encStepPosition pos = encProd encUnary encUnary (pos.step, pos.hot) :=
  rfl

example (st : StepState) :
    encStepState st =
      encProd (encProd encUnary encUnary) (encProd (encList encBits) (encList encBits))
        ((st.pos.step, st.pos.hot), (st.evalLabels, st.ciphertexts)) :=
  rfl

end CslibFrontierTests.BinaryToOneHotStepEnc
