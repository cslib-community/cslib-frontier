/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Additive.RuzsaTriangle

/-!
# Collected results: entropic Ruzsa distance and triangle inequality
-/

register_result "entropic-ruzsa-triangle-inequality" where
  title := "Entropic Ruzsa distance and triangle inequality on finite additive groups"
  topic := "probability"
  sources := [
    { paper := Tao2010,
      theorem := unverified,
      locator := unverified },
    { paper := GowersGreenMannersTao2025,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.RuzsaTriangle.ruzsaDist_triangle,
    Cslib.Probability.RuzsaTriangle.condRuzsaDist_triangle,
    Cslib.Probability.RuzsaTriangle.sameCondRuzsaDist_triangle,
    Cslib.Probability.RuzsaTriangle.condRuzsaDist_le_ruzsaDist_add_half_mutualInfo
  ]
  review := .recorded
  scope := "Finite additive groups [AddGroup G] [Finite G] (and finite conditioning alphabets) \
    with base-2 Shannon entropy matching Cslib.Probability.InformationTheory and independent \
    product laws indepProd on PMFs. Proves the unconditional, independent-conditioning, and \
    shared-condition entropic Ruzsa triangle inequalities and the mutual-information conditioning \
    bound. Infinite-support distributions are not covered; primary PDF theorem/page locators \
    await primary-source verification."
