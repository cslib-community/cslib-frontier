/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidHypercode

/-!
# Collected results: solid hypercodes and solid uniform codes in Fig. 7.2
-/

register_result "solid-hypercode-uniform-separations" where
  title := "Fig. 7.2: the edges at 𝓛_h ∩ 𝓛_solid and 𝓛_u ∩ 𝓛_solid are proper inclusions"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Fig. 7.2, edges at 𝓛_h ∩ 𝓛_solid and 𝓛_u ∩ 𝓛_solid",
      locator := "Vol. 1, Ch. 8, §7, p. 561" }
  ]
  theorems := [
    Cslib.Language.exists_isUniformCode_not_isSolid,
    Cslib.Language.exists_isSolid_not_isHypercode,
    Cslib.Language.exists_isSolid_isHypercode_not_isUniformCode
  ]
  corollaries := [
    Cslib.Language.isOverlapFree_iff_drop_ne_take
  ]
  review := .recorded
  reviewNote := "Awaiting independent source check; not human review."
  scope := "The figure draws 𝓛_h ∩ 𝓛_solid below 𝓛_h and 𝓛_solid, and 𝓛_u ∩ 𝓛_solid below \
    𝓛_u and 𝓛_h ∩ 𝓛_solid; its caption reads lines as proper inclusions. The inclusions hold \
    by definition and isHypercode_of_length_eq. Properness is shown with original binary \
    witnesses (the source gives none): {00} is uniform, hence a hypercode, but not solid; \
    {0011, 00101} is solid but not a hypercode; {00011, 010111} is a solid hypercode that is \
    not uniform. The solid and hypercode claims are checked by decide, through new computable \
    instances decidableIsOverlapFree and decidableIsSolid for finite sets of words."
