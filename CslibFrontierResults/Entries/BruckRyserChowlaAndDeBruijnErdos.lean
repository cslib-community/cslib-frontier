/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Design.BruckRyserChowlaAndDeBruijnErdos

/-!
# Collected results: Schützenberger, Bruck–Ryser–Chowla, Paley, Reiman, Fisher–Majumdar, and
de Bruijn–Erdős
-/

register_result "schutzenberger-even-symmetric-design" where
  title := "Schützenberger's even-v square criterion for symmetric block designs"
  topic := "combinatorics"
  sources := [
    { paper := Schutzenberger1949, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.schutzenberger_isSquare_sub_of_even
  ]
  corollaries := [
    Cslib.Combinatorics.Design.IsSymmetricDesign.mul_pred_and_dual,
    Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_mul_transpose,
    Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_sq,
    Cslib.Combinatorics.Design.not_exists_isSymmetricDesign_schutzenberger_triples
  ]
  review := .recorded
  scope := "Pure-ℕ/ℤ/ℚ formalization (zero Real) for symmetric (v, k, lam)-designs \
    IsSymmetricDesign inc v k lam on finite types P, B. Proves Ryser duality, the exact integer \
    Gram determinant (A * Aᵀ).det = k² * (k - lam)^(v - 1) for 1 ≤ v and lam < k, Schützenberger's \
    theorem that k - lam is a perfect square whenever 1 ≤ v and Even v, and explicit exclusions of \
    (22, 7, 2), (34, 12, 4), and (46, 10, 2). Primary PDF was not inspected locally (recorded as \
    unverified, matching manual/sources.md)."

register_result "bruck-ryser-chowla-symmetric-design" where
  title := "Bruck–Ryser–Chowla odd-v conic condition and Bruck–Ryser projective plane theorem"
  topic := "combinatorics"
  sources := [
    { paper := BruckRyser1949, theorem := unverified, locator := unverified },
    { paper := ChowlaRyser1950, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.bruck_ryser_chowla_odd,
    Cslib.Combinatorics.Design.bruck_ryser_projective_plane
  ]
  corollaries := [
    Cslib.Combinatorics.Design.exists_nat_sq_add_sq_of_int_sq_eq,
    Cslib.Combinatorics.Design.not_exists_isSymmetricDesign_29_8_2_and_43_15_5,
    Cslib.Combinatorics.Design.not_isProjectivePlaneDesign_of_prime_three_mod_four,
    Cslib.Combinatorics.Design.not_isProjectivePlaneDesign_small_orders
  ]
  review := .recorded
  scope := "Pure-ℚ/ℤ formalization (zero Real) using Lagrange four-square matrix elimination and \
    Davenport–Cassels descent. For any symmetric (v, k, lam)-design with Odd v and lam < k, proves \
    existence of a primitive nontrivial integer solution to \
    x² = (k - lam) * y² + (-1)^((v - 1) / 2) * lam * z², deduces that every projective plane of \
    order n with n % 4 = 1 ∨ n % 4 = 2 satisfies n = a² + b² in ℕ, and proves nonexistence for \
    (29, 8, 2), (43, 15, 5), orders n = 6, 14, 21, 22, and the infinite prime-3-mod-4 family. \
    Primary PDFs were not inspected locally (recorded as unverified, matching manual/sources.md)."

register_result "reiman-k22-projective-plane" where
  title := "Reiman's K_{2,2}-free incidence inequality with projective-plane equality \
    characterization"
  topic := "combinatorics"
  sources := [
    { paper := Reiman1958, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.reiman_sq_card_inc_le_and_eq_iff
  ]
  corollaries := [
    Cslib.Combinatorics.Design.isProjectivePlaneDesign_pg2Inc
  ]
  review := .recorded
  scope := "Pure-ℕ incidence inequality E² ≤ v * (v * (v - 1) + E) for any K_{2,2}-free \
    Bool-valued incidence matrix on finite point/block sets of equal cardinality v, together \
    with the full equality iff characterizing equality (when 2 ≤ v and 1 ≤ E) as a finite \
    projective plane IsProjectivePlaneDesign inc n of order n ≥ 1 with v = n² + n + 1, paired \
    with the explicit Desarguesian plane PG(2, F) over any finite field F. Primary PDF was not \
    inspected locally (recorded as unverified, matching manual/sources.md)."

register_result "paley-hadamard-symmetric-design" where
  title := "Paley Hadamard symmetric designs and Type-I Hadamard matrices for primes p ≡ 3 (mod 4)"
  topic := "combinatorics"
  sources := [
    { paper := Paley1933, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.isSymmetricDesign_paleyDesignInc
  ]
  review := .recorded
  scope := "Constructs the computable quadratic-residue incidence matrix paleyDesignInc p and the \
    (p + 1) × (p + 1) ±1 matrix paleyHadamardMatrix p over ℤ for every prime p with p % 4 = 3 \
    (including p = 3), proving IsSymmetricDesign (paleyDesignInc p) p ((p - 1) / 2) ((p - 3) / 4) \
    and H * Hᵀ = (p + 1) • 1. Primary PDF was not inspected locally (recorded as unverified, \
    matching manual/sources.md)."

register_result "fisher-majumdar-inequality" where
  title := "Majumdar's nonuniform Fisher inequality and Fisher's inequality for BIBDs"
  topic := "combinatorics"
  sources := [
    { paper := Fisher1940, theorem := unverified, locator := unverified },
    { paper := Majumdar1953, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.majumdar_card_le_of_card_inter_eq,
    Cslib.Combinatorics.Design.IsBIBD.params_and_fisher_le
  ]
  review := .recorded
  scope := "Pure-ℚ linear-algebraic proof (zero Real) of Majumdar's nonuniform Fisher inequality \
    |ι| ≤ |κ| for any injective family A : ι → Finset κ of nonempty sets with constant pairwise \
    intersection size lam : ℕ (including lam = 0), and Fisher's BIBD parameter identities \
    v * r = b * k, r * (k - 1) = lam * (v - 1), and inequality v ≤ b for IsBIBD inc v b r k lam \
    with 2 ≤ v, 1 ≤ lam, and k < v. Primary PDFs were not inspected locally (recorded as \
    unverified, matching manual/sources.md)."

register_result "de-bruijn-erdos-linear-space" where
  title := "de Bruijn–Erdős linear-space inequality with near-pencil and projective-plane equality \
    characterization"
  topic := "combinatorics"
  sources := [
    { paper := DeBruijnErdos1948, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Combinatorics.Design.de_bruijn_erdos_le_and_eq_iff
  ]
  review := .recorded
  scope := "For any nondegenerate finite linear space L : Finset (Finset P) (every line has \
    2 ≤ |ℓ| < |P| and every pair of distinct points determines a unique line) on a finite point \
    set with 2 ≤ |P|, proves |P| ≤ |L| and that |L| = |P| holds if and only if L is a near-pencil \
    (IsNearPencil L) or a finite projective plane (IsProjectivePlaneSpace L), proved via Conway's \
    double-counting argument without Real. Primary PDF was not inspected locally (recorded as \
    unverified, matching manual/sources.md)."
