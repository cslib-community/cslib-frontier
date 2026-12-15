/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidMorphism

/-!
# Collected results: morphic images of solid codes
-/

register_result "solid-codes-morphic-images" where
  title := "Non-erasing morphisms that map solid codes onto solid codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.6 (second part)",
      locator := "Vol. 1, Ch. 8, §11, p. 591" }
  ]
  theorems := [
    Cslib.Language.forall_isSolid_image_iff,
    Cslib.Language.IsSolid.image,
    Cslib.Language.IsSolid.exists_eq_take_of_flatten_eq
  ]
  corollaries := [
    Cslib.Language.isSolid_iff_forall_pair,
    Cslib.Language.prefix_of_flatten_append_eq,
    Cslib.Language.eq_append_of_map_prefix,
    Cslib.Language.IsSolid.eq_of_infix_flatten_map,
    Cslib.Language.IsSolid.not_overlap_flatten_map_of_le,
    Cslib.Language.IsSolid.not_overlap_flatten_map_of_lt,
    Cslib.Language.IsSolid.exists_eq_append_of_flatten_map,
    Cslib.Language.isSolid_pair_singleton,
    Cslib.Language.isSolid_singleton_pair,
    Cslib.Language.hom_eq_flatten_map
  ]
  review := .recorded
  scope := "For a morphism f : Language.Hom α β with f [a] ≠ [] for every letter a, f maps \
    every solid code K ⊆ List α onto a solid code f '' K iff a ↦ f [a] is injective and \
    {f [a], f [b]} is a solid code for all letters a, b. The sufficiency proof uses the \
    synchronization property IsSolid.exists_eq_take_of_flatten_eq: an occurrence of a \
    codeword in a product of codewords of a solid code is one of the factors. No finiteness \
    of the alphabets is assumed."
