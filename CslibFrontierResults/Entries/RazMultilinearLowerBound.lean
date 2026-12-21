/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound

/-! # Raz's superpolynomial syntactically multilinear formula lower bound -/

register_result "raz-syntactically-multilinear-det-perm-lower-bound" where
  title := "Raz's n^Ω(log n) syntactically multilinear formula lower bound for det and perm"
  topic := "algebraic complexity"
  sources := [
    { paper := Raz2009,
      theorem := "Theorem 1 and Section 1 depth corollary",
      locator := "ECCC TR03-067 (2003), §1 (pp. 1–2), §2–4 (pp. 3–7), §7 Theorem 1 \
        (pp. 16–17)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.two_pow_log_sq_le_size_of_detFamily,
    Cslib.Circuits.Arithmetic.two_pow_log_sq_le_size_of_permFamily,
    Cslib.Circuits.Arithmetic.exists_forall_pow_lt_size_of_detFamily,
    Cslib.Circuits.Arithmetic.exists_forall_pow_lt_size_of_permFamily,
    Cslib.Circuits.Arithmetic.detFamily_mem_VP_and_not_poly_syntacticallyMultilinear_formula,
    Cslib.Circuits.Arithmetic.log_sq_lt_depth_of_syntacticallyMultilinear_detFamily,
    Cslib.Circuits.Arithmetic.log_sq_lt_depth_of_syntacticallyMultilinear_permFamily
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.eventually_pow_lt_size_of_syntacticallyMultilinear_detFamily,
    Cslib.Circuits.Arithmetic.eventually_pow_lt_size_of_syntacticallyMultilinear_permFamily,
    Cslib.Circuits.Arithmetic.exists_partition_rank_razMatrix_le,
    Cslib.Circuits.Arithmetic.exists_passive_specialization_det_perm
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-raz against ECCC \
    TR03-067 (2003, SHA-256 f53e8c43, §1 pp. 1–2, §2–4 pp. 3–7, §7 Thm. 1 pp. 16–17); \
    JACM 2009 and STOC 2004 are paywalled and omitted from sources; agent review is not \
    human review."
  scope := "Over every field K (characteristic-free, including ZMod 2), proves that every \
    syntactically multilinear binary arithmetic formula F computing (detFamily K).poly n or \
    (permFamily K).poly n has size at least 2 ^ ((Nat.log 2 (n / 4) / 6) ^ 2 / 4) for all \
    n ≥ 2 ^ 62 (implying field-uniform superpolynomial lower bounds on F.size and F.nodeCount, \
    unconditional separation of detFamily K ∈ VP K from poly-size syntactically multilinear \
    formulas, and depth > (Nat.log 2 (n / 4) / 6) ^ 2 / 4 for arbitrary-size syntactically \
    multilinear fan-in-2 circuits). Stated directly for syntactic multilinearity (Raz's \
    Proposition 2.1 semantic-to-syntactic normalization is not formalized); uses deterministic \
    heavy-spine chunking and 4×4 {0, 1} block-permutation routing."
