/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Design.BruckRyserChowla

/-!
# Schützenberger's even-`v` theorem and the Bruck–Ryser–Chowla theorem
-/

register_result "schutzenberger-symmetric-design" where
  title := "Schützenberger's even-v square criterion for symmetric block designs"
  topic := "combinatorics"
  sources := [
    { paper := Schutzenberger1949,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.schutzenberger_isSquare_sub_of_even
  ]
  corollaries := [
    Cslib.Combinatorics.Design.IsSymmetricDesign.mul_pred_and_dual,
    Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_mul_transpose,
    Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_sq
  ]
  review := .recorded
  reviewNote := "Schutzenberger1949 (Annals of Eugenics, 1949) primary PDF was not inspected \
    locally; awaits independent non-author source check."
  scope := "Proves that k - lam is a perfect square in ℕ for every symmetric (v, k, lam) block \
    design with 1 ≤ v and Even v, together with Ryser's duality theorem and exact Gram and square \
    incidence determinant laws over arbitrary finite types P, B (without Real)."

register_result "bruck-ryser-chowla" where
  title := "Bruck–Ryser–Chowla theorem for odd-v symmetric block designs and projective planes"
  topic := "combinatorics"
  sources := [
    { paper := BruckRyser1949,
      theorem := unverified,
      locator := unverified },
    { paper := ChowlaRyser1950,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.bruck_ryser_chowla_odd,
    Cslib.Combinatorics.Design.bruck_ryser_projective_plane
  ]
  corollaries := [
    Cslib.Combinatorics.Design.not_isProjectivePlaneDesign_of_prime_three_mod_four
  ]
  review := .recorded
  reviewNote := "BruckRyser1949 and ChowlaRyser1950 primary PDFs were not inspected locally; \
    awaits independent non-author source check."
  scope := "Proves the existence of a primitive nontrivial integer solution (x, y, z) to \
    x² = (k - lam) y² + (-1)^((v - 1)/2) lam z² for every symmetric (v, k, lam) design with Odd v \
    (elementary ℚ/ℤ proof without Real or Hasse–Minkowski), deduces that every finite projective \
    plane order n ≡ 1, 2 (mod 4) is a sum of two squares in ℕ, and excludes all orders divisible \
    to odd multiplicity by a prime p ≡ 3 (mod 4)."
