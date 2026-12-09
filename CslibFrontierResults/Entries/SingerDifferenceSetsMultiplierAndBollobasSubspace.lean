/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Design.SingerDifferenceSetsMultiplierAndBollobasSubspace

/-!
# Collected results: Paley & Singer difference sets, Hall–Bruck multipliers, and Lovász–Frankl
subspace Bollobás
-/

open Cslib.Combinatorics.SingerAndSubspaceExtremal

register_result "paley-qr-abelian-difference-set" where
  title := "Paley quadratic-residue cyclic difference sets and symmetric design equivalence"
  topic := "combinatorics"
  sources := [
    { paper := Paley1933, theorem := unverified, locator := unverified }
  ]
  theorems := [
    paley_qr_isAbelianDiffSet
  ]
  corollaries := [
    isAbelianDiffSet_iff_isSymmetricDesign,
    IsAbelianDiffSet.params_compl_and_design
  ]
  review := .recorded
  scope := "Pure-ℤ/ℕ formalization (zero Real, zero Complex) proving that the nonzero quadratic \
    residues paleyQRSet p in ZMod p form a cyclic (p, (p - 1)/2, (p - 3)/4)-difference set for \
    every prime p ≡ 3 (mod 4) (including p = 3), together with the general equivalence between \
    abelian difference sets IsAbelianDiffSet and regular symmetric designs. Primary PDF was not \
    inspected locally (recorded as unverified, matching manual/sources.md)."

register_result "singer-cyclic-difference-set" where
  title := "Singer's projective-hyperplane cyclic difference sets over all finite fields"
  topic := "combinatorics"
  sources := [
    { paper := Singer1938, theorem := unverified, locator := unverified }
  ]
  theorems := [
    singer_exists_cyclic_diffSet,
    singer_exists_cyclic_projective_plane
  ]
  review := .recorded
  scope := "For every finite field F of order q and projective dimension d ≥ 2, constructs a \
    cyclic (projGeomSum q d, projGeomSum q (d - 1), projGeomSum q (d - 2))-difference set in \
    ZMod (projGeomSum q d) via the Singer cycle action on hyperplanes of GF(q^(d + 1)), \
    specializing at d = 2 to cyclic projective-plane (q² + q + 1, q + 1, 1)-difference sets. \
    Primary PDF was not inspected locally (recorded as unverified, matching manual/sources.md)."

register_result "hall-ryser-bruck-abelian-multiplier" where
  title := "Hall–Ryser–Bruck first abelian multiplier theorem and cyclic projective plane \
    exclusions"
  topic := "combinatorics"
  sources := [
    { paper := Hall1947, theorem := unverified, locator := unverified },
    { paper := HallRyser1951, theorem := unverified, locator := unverified },
    { paper := Bruck1955, theorem := unverified, locator := unverified }
  ]
  theorems := [
    hall_bruck_abelian_multiplier,
    hall_planar_diffSet_fixed_by_prime_divisors
  ]
  corollaries := [
    exists_translate_fixed_by_all_multipliers,
    not_exists_cyclic_projective_plane_orders_6_10_12_18
  ]
  review := .recorded
  scope := "Purely integral group-convolution proof on G → ℤ (zero Real, zero Complex) of the \
    first abelian multiplier theorem: for any abelian (v, k, lam)-difference set D ⊆ G and prime \
    p with p ∣ k - lam, Nat.Coprime p |G|, and lam < p, p is a numerical multiplier of D. Also \
    proves existence of a translate simultaneously fixed by all multipliers when Coprime k |G|, \
    Hall's planar multiplier theorem for all n : ℕ, and nonexistence of cyclic projective planes \
    of orders 6, 10, 12, and 18. Primary PDFs were not inspected locally (recorded as unverified, \
    matching manual/sources.md)."

register_result "lovasz-frankl-skew-subspace-bollobas" where
  title := "Lovász–Frankl all-field skew subspace Bollobás theorem and sharpness"
  topic := "combinatorics"
  sources := [
    { paper := Lovasz1977, theorem := unverified, locator := unverified },
    { paper := Frankl1982, theorem := unverified, locator := unverified }
  ]
  theorems := [
    lovasz_skew_subspace_bollobas,
    lovasz_subspace_bollobas_sharp
  ]
  corollaries := [
    f2NonCoord_extremal_strictSkew_and_not_coordinate
  ]
  review := .recorded
  scope := "Over any field K (including positive characteristic such as ZMod 2), any K-vector \
    space V, and any finite linearly ordered index type ι, any family of finite-dimensional \
    subspace pairs (U i, W i) with finrank (U i) ≤ a, finrank (W i) ≤ b, U i ⊓ W i = ⊥, and \
    U i ⊓ W j ≠ ⊥ for all i < j satisfies Fintype.card ι ≤ (a + b).choose a, proved via generic \
    projection over FractionRing (MvPolynomial ...) and ExteriorAlgebra / exteriorPower pairing. \
    Paired with universal sharpness over every field K and a strictly skew non-coordinate extremal \
    witness of size 6 in Fin 4 → ZMod 2. Primary PDFs were not inspected locally (recorded as \
    unverified, matching manual/sources.md)."
