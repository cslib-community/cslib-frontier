/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Intercode

/-!
# Collected results: separations in the intercode hierarchy (Fig. 6.2)
-/

register_result "intercode-hierarchy-separations" where
  title := "m-intercodes: 1-inter ⊊ 2-code, 2-inter ⊊ bifix ∩ Q, and their dependence systems"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "(C_m-inter_n), (C_m-inter) and the remarks after them; Fig. 6.2",
      locator := "Vol. 1, Ch. 8, §6, pp. 555–556" }
  ]
  theorems := [
    Cslib.Language.IsMIntercode.isNCode_two,
    Cslib.Language.isNCode_two_not_isMIntercode_one,
    Cslib.Language.IsMIntercode.isBiprefix,
    Cslib.Language.isBiprefix_not_isMIntercode_two,
    Cslib.Language.isNDependenceSystem_setOf_not_isMIntercodeOfIndex,
    Cslib.Language.isNDependenceSystem_setOf_not_isMIntercode
  ]
  corollaries := [
    Cslib.Language.IsIntercode.isMIntercodeOfIndex,
    Cslib.Language.IsMIntercodeOfIndex.of_le,
    Cslib.Language.IsMIntercodeOfIndex.mono,
    Cslib.Language.IsMIntercodeOfIndex.isMIntercode,
    Cslib.Language.IsMIntercode.of_le,
    Cslib.Language.isMIntercode_iff_isMIndependent,
    Cslib.Language.isNDependenceSystem_setOf_not_isMIndependent
  ]
  review := .recorded
  scope := "IsMIntercode m K (every subset of K with at most m elements is an intercode of some \
    index) and IsMIntercodeOfIndex m n K are the chapter's 𝓛_m-inter and 𝓛_m-inter_n (p. 555). \
    Proved, as stated on p. 555: 𝓛_1-inter ⊆ 𝓛_2-code, proper via {00} for any letter 0; \
    𝓛_2-inter ⊆ 𝓛_b ∩ Q (bifix codes of primitive words, IsBiprefix with all words primitive), \
    proper via {01, 10} for any two distinct letters 0, 1, since (01)ⁿ⁺¹ = 0(10)ⁿ1 rules out \
    every index n; the dependence systems D_m-inter_n and D_m-inter (the languages that are not \
    m-intercodes of index n, resp. not m-intercodes) are (m + 1)-dependence systems, also for \
    m = 0 (where they are empty). Also the non-strict inclusions drawn in Fig. 6.2: \
    𝓛_inter_n ⊆ 𝓛_m-inter_n ⊆ 𝓛_m-inter, 𝓛_m-inter_n ⊆ 𝓛_m-inter_n' for n ≤ n', and both \
    classes decrease in m. The witnesses are not in the chapter, which states the separations \
    without proof; {00} and {01, 10} are the ones the coverage inventory proposed. Not \
    formalized: properness of 𝓛_inter_n ⊊ 𝓛_inter_{n+1} for n ≥ 2 (the chapter gives no witness \
    family; only n = 1 is on main via {0, 1101011}), properness of the other Fig. 6.2 edges, \
    and 𝓛_inter ⊊ 𝓛_b ∩ 𝓛_unif-synch ∩ Q."
