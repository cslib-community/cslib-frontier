/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree.NewtonHomogenize

/-!
# Newton–Girard homogenization of depth-three arithmetic circuits into depth five
-/

register_result "newton-girard-depth-three-homogenization" where
  title := "Newton–Girard homogenization of depth-three arithmetic circuits into depth five"
  topic := "algebraic complexity"
  sources := [
    { paper := LimayeSrinivasanTavenas2021,
      theorem := "Lemma 10 and Lemma 19 (Δ = 1, citing Shpilka–Wigderson 2001 Theorem 5.3)",
      locator := "HAL hal-03367796v2, §3 p. 26:10 (PDF p. 11) and §7 pp. 26:15–26:16 \
        (PDF pp. 16–17)" }
  ]
  theorems := [
    Cslib.Circuits.DepthThree.esymm_eq_sum_partition,
    Cslib.Circuits.DepthThree.polynomial_homogenizeDepthThreeCircuit,
    Cslib.Circuits.DepthThree.size_homogenizeDepthThreeCircuit_le,
    Cslib.Circuits.DepthThree.polynomial_homogenizeSPFormula,
    Cslib.Circuits.DepthThree.size_homogenizeSPFormula_le
  ]
  corollaries := [
    Cslib.Circuits.DepthThree.multiset_esymm_eq_sum_partition
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against LimayeSrinivasanTavenas2021 HAL hal-03367796v2 PDF (SHA-256 \
    c42069dd, §3 Lemma 10 p. 26:10 / PDF p. 11 and §7 Lemma 19 pp. 26:15–26:16 / PDF pp. 16–17) \
    and all 5 registered theorems plus corollary; CharZero specialization matches scope."
  scope := "Over any field K of characteristic zero ([Field K] [CharZero K]), expresses the k-th \
    elementary symmetric polynomial esymm ι K k in the power-sum partition basis via Newton–\
    Girard identities and compiles any non-homogeneous depth-three ΣΠΣ circuit or SPFormula of \
    productDepth ≤ 1 into a syntactically homogeneous depth-five (ΣΠΣΠΣ) DepthFive.Circuit \
    computing homogeneousComponent d with explicit size bound (2 * d + 2 + p(d)) * F.nodeCount. \
    Paywalled ShpilkaWigderson2001 Theorem 5.3 is credited historically here via \
    LimayeSrinivasanTavenas2021 Lemma 10; finite characteristic char(K) > d and higher \
    product-depths Δ ≥ 2 are outside this entry."
