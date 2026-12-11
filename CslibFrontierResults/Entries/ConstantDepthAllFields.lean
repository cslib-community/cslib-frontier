/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.ConstantDepthAllFields

/-!
# All-field constant-depth and growing-depth arithmetic lower bounds
-/

open Cslib.Circuits.Arithmetic in
register_result "constant-depth-all-fields-arithmetic" where
  title := "All-field constant- and growing-depth lower bounds for IMM, det, and perm"
  topic := "algebraic complexity"
  sources := [
    { paper := LimayeSrinivasanTavenas2021,
      theorem := "Theorem 1, Theorem 2, Corollary 4 (and remark), Lemma 13, Lemma 15",
      locator := "HAL hal-03367796v2 (2025-11-06), §1 pp. 26:2–26:5, §4–§5 pp. 26:13–26:15; \
        ECCC TR21-081 (2021-06-15, 25 pp.)" },
    { paper := Forbes2024,
      theorem := "Theorem 10 and Corollary 27",
      locator := "LIPIcs Vol. 300 (CCC 2024), §3 Thm. 10 pp. 31:8–31:9, §4 Cor. 27 p. 31:14" }
  ]
  theorems := [
    SPCircuit.nodeCount_toSPFormula_le_wireCount,
    SPCircuit.rpow_le_wireCount_of_imm_growing_depth,
    SPCircuit.rpow_sqrt_le_wireCount_of_imm,
    SPCircuit.exists_forall_pow_lt_wireCount_of_imm_of_tendsto,
    SPCircuit.exists_forall_pow_lt_wireCount_of_imm_square_growing_depth,
    SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily_growing_depth,
    SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily_growing_depth,
    SPCircuit.exists_forall_pow_lt_wireCount_of_detFamily,
    SPCircuit.exists_forall_pow_lt_wireCount_of_permFamily,
    SPCircuit.exists_isSimple_det,
    SPCircuit.exists_isSimple_perm
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-lst against \
    LimayeSrinivasanTavenas2021 (HAL hal-03367796v2 SHA-256 c42069dd, ECCC TR21-081 SHA-256 \
    09d4a80e) and Forbes2024 (LIPIcs CCC 2024 Vol. 300 SHA-256 556b137c); agent review is not \
    human review."
  scope := "Over every field K of every characteristic p ≥ 0 (including p = 2), removes \
    SPCircuit.IsSimple via wireCount + size unfolding and proves field-uniform superpolynomial \
    lower bounds (thresholds n₀, m₀ independent of K) for IMM_{n, d(n)} with ω(1) ≤ d(n) ≤ \
    poly(n), canonical IMM_{n,n}, detFamily K (∈ VP K), and permFamily K at constant Δ and \
    unbounded growingDepth m = ⌊log₄ ⌊log₂ ⌊log₂ ⌊log₂ ⌊log₂ m⌋⌋⌋⌋⌋. Uses LST exponent \
    d ^ (1 / (4 ^ Δ - 1)) rather than the sharper BDS Fibonacci exponent in Forbes Thm. 10."
