/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

-- Narrowly scoped `import all` for the private verifier encoding `eV` and step-refutation tests
-- `refuteTest` / `pickCert`. Public API tests live in `SigmaTwoChain.lean`.
import all CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain

/-!
# White-box tests: internal `SigmaTwoChain` verifier encoding and refutation helpers

Tests `eV` and `refuteTest`/`pickCert` separately from the public `SigmaTwoChain` API tests.
-/

set_option linter.privateModule false

open Cslib.Complexity Turing.MultiTapeTM

-- The code of a verifier input agrees bit-for-bit with the former nested-pair tuple encoding.
example {α : Type} (enc : α ↪ List Bool) (a : α) (u v : List Bool) :
    eV enc ⟨a, u, v⟩ = encProd enc (encProd encBits encBits) (a, (u, v)) :=
  rfl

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
