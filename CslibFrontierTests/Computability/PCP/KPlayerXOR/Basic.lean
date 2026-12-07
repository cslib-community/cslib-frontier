/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.PCP.KPlayerXOR.Basic

/-!
# Client Witnesses for `KPlayerXOR.Basic`

Concrete instances exercising `stdAddChar` identities over `ZMod 2`.
-/

public section

namespace CslibFrontierTests.Computability.PCP.KPlayerXOR.Basic

open Cslib.PCP

theorem stdAddChar_zmod2_sub_zero :
    ZMod.stdAddChar ((1 : ZMod 2) - 0) =
      ZMod.stdAddChar (1 : ZMod 2) * starRingEnd ℂ (ZMod.stdAddChar (0 : ZMod 2)) :=
  stdAddChar_sub_eq_mul_conj (1 : ZMod 2) 0

theorem stdAddChar_zmod2_mul_conj_one :
    ZMod.stdAddChar (1 : ZMod 2) * starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod 2)) = 1 :=
  stdAddChar_mul_conj_self (1 : ZMod 2)

end CslibFrontierTests.Computability.PCP.KPlayerXOR.Basic
