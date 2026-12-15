/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DensityClosure

/-! # Collected results: densities under language operations -/

register_result "density-under-language-operations" where
  title := "Polynomial density bounds of regular languages under prefixes, infixes, suffixes, \
    unions, intersections, concatenation, morphisms and fractional parts"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.8 (a)–(g) and the upper bound of (h)",
      locator := "Vol. 1, Ch. 2, §3.5, p. 81" }
  ]
  theorems := [
    Language.IsRegular.density_prefixes_le,
    Language.IsRegular.density_infixes_le,
    Language.IsRegular.density_suffixes_le,
    Language.density_add_le,
    Language.density_inf_le_left,
    Language.density_mul_le,
    Language.IsRegular.density_image_le,
    Language.density_fraction_le
  ]
  corollaries := [
    Language.density_le_density_prefixes,
    Language.density_le_density_infixes,
    Language.density_le_density_suffixes,
    Language.density_le_density_add_left,
    Language.density_le_density_add_right,
    Language.density_inf_le_right,
    Language.density_mono
  ]
  scope := "Yu's Theorem 3.8 assumes p_{L₁}(n) = Θ(n^k) and p_{L₂}(n) = Θ(n^l) for regular \
    L₁, L₂. Upper bounds are stated as L.density n ≤ c (n + 1)^k for all n. (a)–(c): for \
    regular L over a finite alphabet with such a bound, the prefixes {u | ∃ v, u ++ v ∈ L}, \
    infixes {y | ∃ x z, x ++ y ++ z ∈ L} and suffixes {v | ∃ u, u ++ v ∈ L} satisfy one with \
    the same k, and their densities are at least that of L, so Θ(n^k) is preserved. (d): the \
    density of L₁ + L₂ is at most the sum and at least each of the two densities. (e): the \
    density of L₁ ⊓ L₂ is at most each. (f): the density of L₁ L₂ is at most c d (n + 1)^(k + \
    l + 1). (g): for regular L over a finite alphabet with such a bound and any word morphism \
    f : Hom α β to a finite alphabet, erasing or not, L.image f satisfies a bound with the \
    same k (with some other constant). (h): for m ≥ 1 the words x with x y ∈ L for some y of \
    length (m - 1)|x| (Yu's x₁ with x₁ ⋯ xₘ ∈ L and |x₁| = ⋯ = |xₘ|) have density at most c \
    m^k (n + 1)^k; the lower bound Ω(n^k) of (h) is not proved. Yu proves (a) from Theorem \
    3.6; here (a)–(c) use that a path in a DFA with m states can be shortened to fewer than m \
    letters, (g) uses Theorem 3.6 with its degree, and (d)–(f), (h) hold for all languages."
