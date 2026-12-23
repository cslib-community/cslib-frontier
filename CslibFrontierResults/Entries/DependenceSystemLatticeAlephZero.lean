/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceLattice

/-!
# Collected results: the lattice of dependence systems for the bound ℵ₀
-/

register_result "dependence-system-lattice-aleph-zero" where
  title := "The lattice of n-dependence systems and the gap theorem for n = ℵ₀"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 6.2 for n = ℵ₀ (an ℵ₀-dependence system is a dependence system), \
        and Lemmas 7.1 and 7.2 and Theorems 7.2 and 7.3 for n, m ∈ ℕ ∪ {ℵ₀}",
      locator := "Vol. 1, Ch. 8, §6, p. 546, and §7, pp. 562–563" }
  ]
  theorems := [
    Cslib.Language.isNDependenceSystem_top_iff
  ]
  corollaries := [
    Cslib.Language.IsNDependenceSystem.sUnion,
    Cslib.Language.isGreatest_nDependenceCore,
    Cslib.Language.isGreatest_setOf_nonempty,
    Cslib.Language.nDependenceCore_mono,
    Cslib.Language.nDependenceCore_eq_of_le,
    Cslib.Language.nDependenceCore_eq_self_iff,
    Cslib.Language.isGreatest_sUnion_compl_subset,
    Cslib.Language.nDependenceCore_compl_eq_upperClosure,
    Cslib.Language.exists_minimal_compl_subset,
    Cslib.Language.isLeast_compl_subset_iff,
    Cslib.Language.compl_ne_of_ssubset_compl_nDependenceCore
  ]
  review := .recorded
  scope := "The bound n of IsNDependenceSystem n ranges over ℕ∞, and the chapter's ℵ₀ is ⊤: \
    isNDependenceSystem_top_iff identifies the ⊤-dependence systems with the dependence \
    systems of Definition 6.1 (IsDependenceSystem), as stated on p. 546. The lattice results \
    of the entry dependence-system-lattice-gap-theorem are stated for every n, m ∈ ℕ∞, so they \
    include n = ℵ₀ and, in Lemma 7.2, m = ℵ₀ with finite n: Lemma 7.1 (unions, the core \
    nDependenceCore ⊤ E as largest dependence system inside E, and the nonempty sets as \
    maximum), Lemma 7.2 (D_𝓛^(n) ⊆ D_𝓛^(m), with equality when 𝓛 = 𝓛_{D_𝓛^(n)}), Theorem \
    7.2(b)–(e) and Theorem 7.3, with the hypotheses and deviations recorded in that entry \
    ((b) assumes ψₙ(𝓛) nonempty; (c) and (e) assume only that 𝓛 is closed under subsets; \
    (d) assumes finite character). Theorem 7.2(a) is isGreatest_nDependenceCore applied to \
    𝓛ᶜ. The classes 𝓛_{m,𝔻} (IsMIndependent) keep natural bounds."
