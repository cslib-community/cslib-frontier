/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PolyTime.BinaryField

/-! Tests for executable binary-field powering and its time certificate through ordinary imports. -/

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.BinaryFieldPower

open Cslib Cslib.BinaryField Turing.MultiTapeTM

-- In GF(4), X has order three. The exponent 2^41 + 3 has remainder two modulo three,
-- and reversing its digits gives remainder one. The extra coordinate is ignored.
example :
    let table := powerMulTable [true, true, true]
    powerWordBinary table [false, true, true] (2 ^ 41 + 3) = [true, true] ∧
      powerWordBinary table [] 0 = [true] := by
  decide +kernel

example : ComputableInPolyTime
    (fun e => powerWordBinary (powerMulTable [true, true, true]) [false, true] e)
    encNat encBits := by
  fun_prop

end CslibFrontierTests.BinaryFieldPower
