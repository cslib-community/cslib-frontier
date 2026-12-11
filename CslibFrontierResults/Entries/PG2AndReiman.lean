/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Design.PG2AndReiman

/-!
# Reiman's `K_{2,2}`-free bound and Desarguesian `PG(2, F)`
-/

register_result "reiman-k22-free-bound" where
  title := "Reiman's K_{2,2}-free incidence bound and balanced projective-plane equality"
  topic := "combinatorics"
  sources := [
    { paper := Reiman1958,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.reiman_sq_card_inc_le,
    Cslib.Combinatorics.Design.reiman_eq_iff_isProjectivePlaneDesign
  ]
  corollaries := [
    Cslib.Combinatorics.Design.isProjectivePlaneDesign_pg2Inc,
    Cslib.Combinatorics.Design.IsProjectivePlaneDesign.card_inc_eq
  ]
  review := .recorded
  reviewNote := "Reiman1958 (Acta Mathematica Academiae Scientiarum Hungaricae, 1958) primary PDF \
    was not inspected locally; awaits independent non-author source check."
  scope := "Proves the general m × n bipartite K_{2,2}-free incidence bound \
    E² ≤ m * (n * (n - 1) + E), characterizes equality in the balanced |P| = |B| = v (4 ≤ v) \
    regime as finite projective planes of order q ≥ 2, and realizes exact equality over every \
    finite field F via quotient-free PG(2, F)."
