/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

-- `import all` reads the private test `refuteTest`, the universal choice `pickCert`, and the
-- private `enc_structure` encoding `eV`.
import all CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain

/-!
# Tests: claims about a step of a chain

The code of a claim, an instance of each truth value, and the two places where the verifier's test
by refutation ignores its replay.
-/

set_option linter.privateModule false

open Cslib.Complexity Turing.MultiTapeTM

-- The code of a claim is the framed tuple of its fields.
example {π σ : Type} (eP : π ↪ List Bool) (eS : σ ↪ List Bool) (p : π) (s : σ) (j : ℕ)
    (c : List Bool) :
    encChainClaim eP eS ⟨p, s, j, c⟩ =
      encProd eP (encProd eS (encProd encUnary encBits)) (p, (s, (j, c))) :=
  rfl

-- The code of a verifier input agrees bit-for-bit with the former nested-pair tuple encoding.
example {α : Type} (enc : α ↪ List Bool) (a : α) (u v : List Bool) :
    eV enc ⟨a, u, v⟩ = encProd enc (encProd encBits encBits) (a, (u, v)) :=
  rfl

-- The step keeping the state `true`: the framed word of the next state starts with `true`.
example : ¬ (⟨(), true, 0, [true]⟩ : ChainClaim Unit Bool).IsWrong encBool Prod.snd := by
  rw [ChainClaim.isWrong_iff]
  decide

example : (⟨(), true, 0, [false]⟩ : ChainClaim Unit Bool).IsWrong encBool Prod.snd := by
  rw [ChainClaim.isWrong_iff]
  decide

-- With an empty parameter and a replay that accepts everything, the test fails up to position `2`
-- and passes from position `3` on.
example : refuteTest (fun _ => [true]) 1 [] [] [] (pickCert 0 2 []) = false := by decide

example : refuteTest (fun _ => [true]) 1 [] [] [] (pickCert 0 3 []) = true := by decide

-- It fails on a certificate a quarter as long as the existential block, and passes on a shorter
-- one.
example : refuteTest (fun _ => [true]) 1 [] [] (List.replicate 4 false) (pickCert 0 0 [false]) =
    false := by decide

example : refuteTest (fun _ => [true]) 1 [] [] (List.replicate 5 false) (pickCert 0 0 [false]) =
    true := by decide
