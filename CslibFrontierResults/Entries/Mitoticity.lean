/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Reduction.Mitoticity
import CslibFrontier.Computability.Complexity.Reduction.Mitoticity.Splitting

/-!
# Collected results: polynomial-time many-one mitoticity and splitting NP-complete sets
-/

register_result "polytime-many-one-autoreducible-iff-mitotic" where
  title := "Polynomial-time many-one autoreducibility equals mitoticity for sets with at least \
    two non-members"
  topic := "structural complexity"
  sources := [
    { paper := GlasserPavanSelmanZhang2008,
      theorem := unverified,
      locator := unverified },
    { paper := AmbosSpies1984,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PolyTimeManyOneAutoreducible.polyTimeManyOneMitotic,
    Cslib.Complexity.polyTimeManyOneAutoreducible_iff_polyTimeManyOneMitotic,
    Cslib.Complexity.not_polyTimeManyOneMitotic_univ,
    Cslib.Complexity.not_polyTimeManyOneMitotic_singleton
  ]
  review := .recorded
  scope := "For any type `α` with injective bit-string encoding `encA : α ↪ List Bool`, every \
    `PolyTimeManyOneAutoreducible encA A` set with `Aᶜ.Nonempty` is \
    `PolyTimeManyOneMitotic encA A` (using polynomial-tower intervals on length-increasing edges, \
    Cole–Vishkin 9-coloring via `Nat.logStar` on equal-length edges, and exact descent parity on \
    length-decreasing edges). Combined with the converse in `Autoreducibility.lean`, the two \
    notions coincide whenever `Aᶜ` has at least two distinct elements. The `Aᶜ.Nonempty` \
    hypothesis is sharp over carriers with at least two elements \
    (`not_polyTimeManyOneMitotic_univ`), and `not_polyTimeManyOneMitotic_singleton` shows that \
    singletons are never `PolyTimeManyOneMitotic` (co-singleton sharpness of the converse is not \
    formalized here). Exact theorem numbers and page locators in \
    `GlasserPavanSelmanZhang2008` and `AmbosSpies1984` were not verified against the PDFs."

register_result "np-complete-splitting-via-mitoticity" where
  title := "Splitting autoreducible or paddable NP-complete sets via polynomial-time mitoticity"
  topic := "structural complexity"
  sources := [
    { paper := GlasserPavanSelmanZhang2008,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.Paddable.polyTimeManyOneAutoreducible,
    Cslib.Complexity.Paddable.polyTimeManyOneMitotic,
    Cslib.Complexity.NPComplete.exists_split_of_polyTimeManyOneAutoreducible,
    Cslib.Complexity.NPComplete.exists_split_of_polyTimeManyOneAutoreducible_of_P_ne_NP,
    Cslib.Complexity.NPComplete.exists_split_of_paddable,
    Cslib.Complexity.SAT_exists_split_NPComplete,
    Cslib.Complexity.ThreeSAT_exists_split_NPComplete,
    Cslib.Complexity.BermanHartmanisConjecture.NPComplete_exists_split
  ]
  review := .recorded
  scope := "Every `Paddable` set is `PolyTimeManyOneAutoreducible` and (when `Aᶜ.Nonempty`) \
    `PolyTimeManyOneMitotic`. Consequently every `PolyTimeManyOneAutoreducible` or `Paddable` \
    `NP`-complete set with nonempty complement (including `SAT` and `ThreeSAT` unconditionally, \
    and every `NP`-complete bit-string set under `BermanHartmanisConjecture`) splits via a \
    `P`-separator into two disjoint `NP`-complete sets. Under `P ≠ NP`, `nontrivial_of_P_ne_NP` \
    discharges the nontriviality hypotheses automatically. Exact theorem numbers and page \
    locators in `GlasserPavanSelmanZhang2008` were not verified against the PDF."
