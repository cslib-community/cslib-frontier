/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Justesen
import Mathlib.Tactic.NormNum

/-! Concrete Justesen coordinate decoding and nontrivial capacity threshold checks. -/

set_option linter.privateModule false

namespace CslibFrontierTests.JustesenParameters

open Cslib.Code.JustesenFamily

/-- An index in the second half at the second nonzero point, and its padded little-endian word. -/
example : decodeIndex 4 14 = ⟨2, 1, 2⟩ := rfl

example : Cslib.BitString.lowBits 4 (decodeIndex 4 14).point = [false, true, false, false] := rfl

/-- At width `2 ^ 1024`, the initial degree is too small, so the selected degree advances. -/
example : fieldDegree (2 ^ 1024) 0 = 32 ∧ coefficientCount (2 ^ 1024) 0 = 2 ^ 31 := by
  obtain ⟨s, -, hd, hpass, hsmall⟩ := fieldDegree_spec (2 ^ 1024) 0
  simp only [Nat.zero_add, mul_one, Nat.log2_two_pow] at hpass hsmall
  have hnonzero : 0 < s := by
    by_contra! h
    have hs : s = 0 := by omega
    subst s
    norm_num [dimension, scaleDegree] at hpass
  have hle : s ≤ 1 := by
    by_contra! h
    have hfirst := hsmall 1 h
    norm_num [dimension, scaleDegree] at hfirst
  have hd32 : fieldDegree (2 ^ 1024) 0 = 32 := by
    rw [hd, show s = 1 by omega]
    rfl
  exact ⟨hd32, by rw [coefficientCount_eq, hd32]⟩

end CslibFrontierTests.JustesenParameters
