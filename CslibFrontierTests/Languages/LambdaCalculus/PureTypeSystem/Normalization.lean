/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Normalization
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import Cslib.Foundations.Relation.Termination
meta import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Normalization
meta import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
meta import Cslib.Foundations.Relation.Termination

-- This regression-test module intentionally exports no declarations.
set_option linter.privateModule false
-- Guarded evaluations intentionally check the executable normalizer and conversion procedure.
set_option linter.hashCommand false

open Cslib.LambdaCalculus.PureTypeSystem

private def redex : Term Bool := .app (.lam (.sort false) (.bvar 0)) (.bvar 3)

private theorem redex_sn : Relation.SN Beta redex := by
  apply Relation.SN.intro
  intro u hu
  change Beta (.app (.lam (.sort false) (.bvar 0)) (.bvar 3)) u at hu
  cases hu with
  | beta => exact Relation.SN.of_normal (normal_bvar 3)
  | appLeft h =>
    cases h with
    | lamDomain h => cases h
    | lamBody h => cases h
  | appRight h => cases h

/-- info: true -/
#guard_msgs in
#eval decide ((redex.normalize redex_sn).term = .bvar 3)

/-- info: true -/
#guard_msgs in
#eval match Term.decideConv redex (.bvar 3) redex_sn
    (Relation.SN.of_normal (normal_bvar 3)) with
  | .isTrue _ => true
  | .isFalse _ => false

/-- info: false -/
#guard_msgs in
#eval match Term.decideConv (Term.sort false) (.sort true)
    (Relation.SN.of_normal (normal_sort false)) (Relation.SN.of_normal (normal_sort true)) with
  | .isTrue _ => true
  | .isFalse _ => false
