/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Design.FisherAndDeBruijnErdos

/-!
# Majumdar's nonuniform Fisher inequality, Fisher's BIBD inequality, and de Bruijn–Erdős
-/

register_result "majumdar-nonuniform-fisher" where
  title := "Majumdar's nonuniform Fisher inequality"
  topic := "combinatorics"
  sources := [
    { paper := Majumdar1953,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.majumdar_card_le_of_card_inter_eq
  ]
  review := .recorded
  reviewNote := "Majumdar1953 (Annals of Mathematical Statistics, 1953) primary PDF was not \
    inspected locally; awaits independent non-author source check."
  scope := "Proves |ι| ≤ |κ| for every injective family A : ι → Finset κ of nonempty subsets \
    whose distinct members pairwise intersect in a constant number lam of points, over arbitrary \
    finite types ι, κ (purely over ℕ and ℚ without Real)."

register_result "fisher-bibd-inequality" where
  title := "Fisher's inequality and parameter laws for balanced incomplete block designs"
  topic := "combinatorics"
  sources := [
    { paper := Fisher1940,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.IsBIBD.card_points_le_card_blocks
  ]
  corollaries := [
    Cslib.Combinatorics.Design.IsBIBD.card_points_mul_point_eq,
    Cslib.Combinatorics.Design.IsBIBD.point_mul_pred_eq
  ]
  review := .recorded
  reviewNote := "Fisher1940 (Annals of Eugenics, 1940) primary PDF was not inspected locally; \
    awaits independent non-author source check."
  scope := "Proves v * r = b * k, r * (k - 1) = lam * (v - 1) (for 1 ≤ v), and Fisher's \
    inequality v ≤ b (for 2 ≤ v, 1 ≤ lam, k < v) for general (v, b, r, k, lam) BIBDs over \
    arbitrary finite point and block types P, B."

register_result "de-bruijn-erdos-linear-space" where
  title := "de Bruijn–Erdős finite linear space inequality and equality characterization"
  topic := "combinatorics"
  sources := [
    { paper := deBruijnErdos1948,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.de_bruijn_erdos_le_and_eq_iff
  ]
  corollaries := [
    Cslib.Combinatorics.Design.IsNearPencil.card
  ]
  review := .recorded
  reviewNote := "deBruijnErdos1948 (Indagationes Mathematicae, 1948) primary PDF was not \
    inspected locally; awaits independent non-author source check."
  scope := "Proves |P| ≤ |L| for every finite linear space L on |P| ≥ 2 points, mutual \
    exclusivity of near-pencils and projective-plane spaces, and |L| = |P| iff L is a \
    near-pencil or a nondegenerate finite projective plane of order n ≥ 2."
