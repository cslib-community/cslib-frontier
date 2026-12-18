/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.KraftMaximal

/-!
# Collected results: maximal codes and completeness
-/

register_result "maximal-codes-are-complete" where
  title := "Every maximal code is complete; a finite code is maximal iff it is complete"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.1 (a), and (b) for finite codes",
      locator := "Section 10, pp. 582–583" }
  ]
  theorems := [
    Cslib.Language.isCompleteLanguage_of_isMaximalCode,
    Cslib.Language.isMaximalCode_iff_isCompleteLanguage
  ]
  corollaries := [
    Cslib.Language.exists_unbordered_extension,
    Cslib.Language.isUniquelyDecodable_insert_unbordered,
    Cslib.Language.isMaximalCode_iff_kraft_eq_one
  ]
  review := .recorded
  scope := "Defines maximal codes (`IsMaximalCode`: uniquely decodable, and no word can be \
    added without losing unique decodability) and complete languages (`IsCompleteLanguage`: \
    every word is a factor of a word of `C∗`, i.e. `C∗` is dense). Proves Theorem 10.1(a) \
    over an arbitrary alphabet (the source assumes at least two letters), via the classical \
    insertion of an unbordered word that is not a factor of `C∗`, and the converse (b) for \
    finite codes, which are thin; (b) for infinite thin codes is not formalized. Also records \
    the Kraft-sum characterization of finite maximal codes over a finite nonempty alphabet. Parts \
    (c)–(f) are not formalized."
