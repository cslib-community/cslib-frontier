/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.BorderROABP

/-!
# Zero-blowup debordering, hitting sets, and exponential lower bounds for border ROABPs
-/

register_result "border-roabp-debordering-and-lower-bound" where
  title := "Zero-blowup debordering, hitting sets, and exponential lower bounds for border ROABPs"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative,
      theorem := "Theorem 1 (rank characterization of non-commutative ABP width)",
      locator := "open copy of the extended abstract (pages 1–9, not ACM pagination), §3 p. 5" },
    { paper := ForbesShpilka2013,
      theorem := "Definition 1.3 and Theorem 3.22 (PIT for read-once oblivious ABPs)",
      locator := "arXiv:1209.2408v2 (SHA-256 383b0564), §1.1–1.2 pp. 3–4 & §3 p. 20 \
        (PDF pp. 4–5, 21)" },
    { paper := AgrawalGurjarKorwarSaxena2015,
      theorem := "Theorem 1 (unknown-order ROABP hitting set)",
      locator := "arXiv:1406.7535 (SHA-256 fed685ab), §1 p. 2 (SICOMP 2015 unverified)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.rank_roabpHankel_le_of_isBorderROABPInOrder,
    Cslib.Circuits.Arithmetic.exists_exact_roabp_of_isBorderROABPInOrder,
    Cslib.Circuits.Arithmetic.isBorderROABP_iff_isROABP,
    Cslib.Circuits.Arithmetic.isAnyOrderBorderROABP_iff_isAnyOrderROABP,
    Cslib.Circuits.Arithmetic.isHittingSet_roabpHittingSet_border,
    Cslib.Circuits.Arithmetic.isHittingSet_anyOrderHittingSet_border_roabp,
    Cslib.Circuits.Arithmetic.two_pow_half_le_width_of_isBorderROABP
  ]
  review := .recorded
  reviewNote := "Primary open-access PDFs for ForbesShpilka2013 (arXiv:1209.2408v2, SHA-256 \
    383b0564) and AgrawalGurjarKorwarSaxena2015 (arXiv:1406.7535, SHA-256 fed685ab) inspected \
    by author for locator recording; Nisan1991NonCommutative §3 Theorem 1 locator matches \
    Entries/NoncommutativeABP.lean; published ACM/IEEE/SICOMP pagination unverified; awaits \
    independent non-author source check."
  scope := "Over an arbitrary field K (characteristic-free) and Laurent-series approximations in \
    K⸨X⸩ with unrestricted pole order and unrestricted layer degree, proves that every border \
    ROABP of width w has split Hankel rank ≤ w and deborders without width blowup to an exact \
    ROABP of width w and individual degree ≤ δ (isBorderROABP_iff_isROABP and \
    isAnyOrderBorderROABP_iff_isAnyOrderROABP), transfers existing characteristic-zero ROABP \
    hitting sets from ForbesShpilka2013 and AgrawalGurjarKorwarSaxena2015 to border ROABPs, and \
    establishes an unconditional 2 ^ (n / 2) width lower bound for borderROABPHardPoly K n \
    across all variable orders (for all n : ℕ)."
