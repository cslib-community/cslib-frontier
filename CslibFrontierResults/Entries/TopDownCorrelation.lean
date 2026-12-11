/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.TopDownCorrelation

/-!
# Collected results: purely top-down `AC⁰` near-agreement and correlation bounds
-/

register_result "korten-top-down-ac0-near-agreement-and-correlation" where
  title := "Top-down AC⁰ near-agreement, polynomial correlation decay, and super-constant \
    depth lower bounds"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_parity,
    Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_strictMajority,
    Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_majority,
    Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_rpow,
    Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_of_size_le_pow,
    Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_parity_superConstDepth,
    Cslib.Circuits.Boolean.Unbounded.two_rpow_lt_add_size_of_near_majority_superConstDepth,
    Cslib.Circuits.Boolean.Unbounded.abs_agreement_parity_sub_half_le_superConstDepth
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Reclassified as library-original (keeping the \
    registry slug stable) after inspecting Korten2026 (arXiv:2609.38677v1, \
    https://arxiv.org/pdf/2609.38677.pdf, SHA-256 cfb9467745ec2480), which proves only \
    worst-case constant-depth Parity lower bounds (Theorems 1–3, pp. 5, 12, 15) and none of \
    these 8 near-agreement, correlation-decay, or super-constant depth theorems; Impagliazzo1995 \
    and Yao1982 are paywalled and credited as proof inspirations in scope. Checked all 8 \
    theorems in TopDownCorrelation.lean for soundness and non-vacuity."
  scope := "Library-original extension (not a headline theorem of Korten2026 arXiv:2609.38677v1, \
    which proves worst-case constant-depth Parity Theorems 1–3 on pp. 5, 12, 15; proof inspired \
    by Korten2026, Impagliazzo1995, and Yao1982). Unconditional, nonuniform unbounded fan-in \
    Boolean circuits (AND/OR/NOT/constants) \
    with depth counting AND/OR gates (`depthWith andOrCost`) and agreement measured via \
    `Cslib.Circuits.Frontier.agreement`. Proved purely top-down via Korten's Karchmer–Wigderson \
    adversary, Impagliazzo's hard-core lemma, and Yao's XOR lemma with zero switching lemma: \
    exact `1 / (d - 1)` near-agreement size lower bounds for parity (`127 / 128`) and majority \
    (`1 - 1 / (80 (n + 1))`), polynomially small parity correlation decay `n ^ (-β)` for \
    `2 (d + 1) β < 1`, and super-constant depth lower bounds at `⌊√(log₂ n) / 4⌋₊` and \
    `⌊√(log₂ n) / 8⌋₊`. Existing switching-lemma modules on main prove sharper exponential \
    correlation decay in the same circuit model."
