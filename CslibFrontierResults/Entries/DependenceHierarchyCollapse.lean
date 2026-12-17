/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.DependenceHierarchy

/-!
# Collected results: collapse of hierarchies built from dependence systems
-/

register_result "dependence-system-hierarchy-collapse" where
  title := "Collapse of the hierarchies 𝓛_{m,𝔻} built from finitely many n-dependence systems"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Propositions 7.1 and 7.2, Theorem 7.5(b), and Theorem 7.6(a)",
      locator := "Section 7, pp. 565–566" }
  ]
  theorems := [
    Cslib.Language.isMIndependent_iff_exists_notMem,
    Cslib.Language.forall_isMIndependent_iff_exists_notMem
  ]
  corollaries := [
    Cslib.Language.IsMIndependent.anti,
    Cslib.Language.IsMIndependent.of_subset,
    Cslib.Language.IsMIndependent.of_notMem
  ]
  review := .recorded
  scope := "Works over an arbitrary set `S` with families `D : ι → Set (Set S)` (using \
    `IsUpperSet` for Proposition 7.2, `IsNDependenceSystem` for Theorem 7.5(b), and \
    `Order.IsOfFiniteCharacter` for Theorem 7.6(a)). Defines `IsMIndependent m D L` (the class \
    `𝓛_{m,𝔻}`) and proves Proposition 7.1, Proposition 7.2 for an upward-closed member `D i` \
    (in particular, any dependence system), Theorem 7.5(b) for a finite index type with the \
    hypothesis `m > ∑ᵢ (nᵢ - 1)` (equal to the source's `m > ∑ᵢ nᵢ - |I|` when every \
    `nᵢ ≥ 1`), and Theorem 7.6(a) with the sub-ℵ₀-determinacy hypothesis stated via Mathlib's \
    `Order.IsOfFiniteCharacter`. Theorem 7.5(a) (meets of dependence systems), Theorem 7.6(b) and \
    the lattice results of Lemma 7.1 and Theorem 7.2 are not formalized."
