/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidBlocks

/-!
# Collected results: solid codes inside `a⁺b⁺`
-/

register_result "solid-codes-in-a-plus-b-plus" where
  title := "A solid code contains at most one word of a⁺b⁺"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark after Lemma 11.1 (case k = 0); converse part of Lemma 11.1 for k = 0",
      locator := "Section 11, p. 592" }
  ]
  theorems := [
    Cslib.Language.IsSolid.subsingleton_inter_posPowAppend,
    Cslib.Language.isSolid_iff_subsingleton_of_subset_posPowAppend
  ]
  corollaries := [
    Cslib.Language.isSolid_singleton_replicate_append_replicate
  ]
  review := .recorded
  scope := "For letters `a`, `b` of an arbitrary alphabet, proves that a solid code \
    (`IsSolid`: no empty word, infix-free, overlap-free) contains at most one word \
    `a^m b^n` with `m, n ≥ 1`, which is the bound `|C ∩ 0⁺1⁺| ≤ 1` the source derives from \
    Lemma 11.1 with `k = 0` (stated there for the alphabet `{0, 1}`). For `a ≠ b` it also \
    proves that `{a^m b^n}` is a solid code (the converse part of Lemma 11.1 with `k = 0`), \
    so a language inside `a⁺b⁺` is a solid code iff it has at most one element. \
    The general Lemma 11.1 for solid codes in `0⁺X*1⁺` and Theorems 11.8–11.11 are not formalized."
