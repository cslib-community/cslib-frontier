/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Kolmogorov.MKtP
import CslibFrontier.Computability.Kolmogorov.MINcKT

/-! # Encoding, `fun_prop`, and zero-step boundary tests for `MKtP` and `MINcKT` -/

set_option linter.privateModule false

namespace Cslib.Kolmogorov.Tests

open Cslib.Complexity Cslib.Kolmogorov
open _root_.Turing.MultiTapeTM

-- `encMKtP` preserves the exact encoded words of `encProd encBits encUnary` definitionally.
example (x : List Bool) (k : ℕ) :
    encMKtP ⟨x, k⟩ = encProd encBits encUnary (x, k) :=
  rfl

-- Generated `enc_structure` certificates and `@[fun_prop]` composition across a `module` import.
example :
    ComputableInPolyTime
      (fun q : MKtPInstance × ℕ => MKtP.boundedSearch ⟨q.1.word, q.1.threshold⟩ q.2)
      (encProd encMKtP encUnary) encBool := by
  fun_prop

-- At 0 steps, no instance belongs to `MINcKT`, and `MINcKT.check` returns `false`.
example (x y : List Bool) (s : ℕ) : (⟨x, y, 0, s⟩ : MINcKT.Instance) ∉ MINcKT := by
  simp [MINcKT.mk_mem_iff]

example (x y p : List Bool) (s : ℕ) :
    MINcKT.check (⟨x, y, 0, s⟩, p) = false := by
  simp [MINcKT.check]

end Cslib.Kolmogorov.Tests
