/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CharacteristicPorts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

/-! Tests for ports of a characteristic: field ports over `ℚ` and `ZMod 2`, and the no-ports
contrapositive. -/

public section

namespace CslibFrontierTests.CharacteristicPorts

open Cslib Cslib.PartyTensor

-- Ports of characteristic zero give field ports over `ℚ`.
example (h : AdmitsPorts 0) : HasPorts ℚ := h.hasPorts ℚ

-- Ports of characteristic two give field ports over `ZMod 2`.
example (h : AdmitsPorts 2) : HasPorts (ZMod 2) := h.hasPorts (ZMod 2)

-- A field of characteristic two without ports rules out ports of characteristic two.
example (h : ¬HasPorts (ZMod 2)) : ¬AdmitsPorts 2 := fun hp => h (hp.hasPorts (ZMod 2))

end CslibFrontierTests.CharacteristicPorts
