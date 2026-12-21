/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

-- Public API tests for `SigmaTwoChain`; private `eV` and `refuteTest`/`pickCert` tests live
-- in `SigmaTwoChainPrivate.lean`.
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain

/-!
# Tests: public API of `SigmaTwoChain`

Leading `true`s equation evaluations, `encChainClaim` code layout, and `ChainClaim.IsWrong`.
-/

set_option linter.privateModule false

open Cslib.Complexity Turing.MultiTapeTM

-- `leadingTrues` evaluates cleanly without `import all`.
example : leadingTrues [] = 0 := by simp

example : leadingTrues [false, true] = 0 := by simp

example : leadingTrues [true, true, false] = 2 := by simp

-- The code of a claim is the framed tuple of its fields.
example {π σ : Type} (eP : π ↪ List Bool) (eS : σ ↪ List Bool) (p : π) (s : σ) (j : ℕ)
    (c : List Bool) :
    encChainClaim eP eS ⟨p, s, j, c⟩ =
      encProd eP (encProd eS (encProd encUnary encBits)) (p, (s, (j, c))) :=
  rfl

-- The step keeping the state `true`: the framed word of the next state starts with `true`.
example : ¬ (⟨(), true, 0, [true]⟩ : ChainClaim Unit Bool).IsWrong encBool Prod.snd := by
  rw [ChainClaim.isWrong_iff]
  decide

example : (⟨(), true, 0, [false]⟩ : ChainClaim Unit Bool).IsWrong encBool Prod.snd := by
  rw [ChainClaim.isWrong_iff]
  decide
