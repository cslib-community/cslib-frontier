/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encDirectParams`, `encDirectStepCtx`, `encDirectStepInput`, and `encReplayInput` (on private
-- structures `DirectParams`, `DirectStepCtx`, `DirectStepInput`, and `ReplayInput`) in
-- `Classes.IP.AdviceProver` match their former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Computability.Complexity.Classes.IP.AdviceProver

/-!
# Encoding word-preservation tests for `Classes.IP.AdviceProver`

Checks that the private `enc_structure` encodings `encDirectParams`, `encDirectStepCtx`,
`encDirectStepInput`, and `encReplayInput` (for `DirectParams`, `DirectStepCtx`, `DirectStepInput`,
and `ReplayInput`) produce bit-for-bit identical words to their former nested `encProd` tuple
encodings.
-/

namespace Cslib.Complexity.Interaction

open _root_.Turing _root_.Turing.MultiTapeTM

example (steps : ℕ) (advice : List Bool) (replyBound : ℕ) :
    encDirectParams ⟨steps, advice, replyBound⟩ =
      encProd encUnary (encProd encBits encUnary) (steps, (advice, replyBound)) := rfl

example {k : ℕ} {Control : Type} [Finite Control]
    (steps : ℕ) (advice : List Bool) (replyBound : ℕ) (s : AdviceState k Control) :
    encDirectStepCtx ⟨⟨steps, advice, replyBound⟩, s⟩ =
      encProd (encProd encUnary (encProd encBits encUnary))
        (encProd encFiniteConfig encHistory)
        ((steps, (advice, replyBound)), s) := rfl

example {k : ℕ} {Control : Type} [Finite Control]
    (steps : ℕ) (advice : List Bool) (replyBound : ℕ) (s : AdviceState k Control) (coin : Bool) :
    encDirectStepInput ⟨⟨⟨steps, advice, replyBound⟩, s⟩, coin⟩ =
      encProd (encProd (encProd encUnary (encProd encBits encUnary))
        (encProd encFiniteConfig encHistory)) encBool
        (((steps, (advice, replyBound)), s), coin) := rfl

example (input coins advice : List Bool) :
    encReplayInput ⟨input, coins, advice⟩ =
      encProd encBits (encProd encBits encBits) (input, (coins, advice)) := rfl

end Cslib.Complexity.Interaction
