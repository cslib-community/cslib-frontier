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
  title := "Purely top-down AC⁰ near-agreement and parity correlation bounds (zero switching lemma)"
  topic := "circuit complexity"
  sources := [
    { paper := Korten2026, theorem := unverified, locator := unverified },
    { paper := Impagliazzo1995, theorem := unverified, locator := unverified },
    { paper := Yao1982, theorem := unverified, locator := unverified }
  ]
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
  review := .recorded
  reviewNote := "Recorded from paper-level module citations; primary-PDF theorem/locator \
    verification and independent statement-to-source check pending."
  scope := "Unconditional, nonuniform unbounded fan-in Boolean circuits (AND/OR/NOT/constants) \
    with depth counting AND/OR gates (`depthWith andOrCost`) and agreement measured via \
    `Cslib.Circuits.Frontier.agreement`. Proved purely top-down via Korten's Karchmer–Wigderson \
    adversary, Impagliazzo's hard-core lemma, and Yao's XOR lemma with zero switching lemma: \
    exact `1 / (d - 1)` near-agreement size lower bounds for parity (`127 / 128`) and majority \
    (`1 - 1 / (80 (n + 1))`), polynomially small parity correlation decay `n ^ (-β)` for \
    `2 (d + 1) β < 1`, and super-constant depth lower bounds at `⌊√(log₂ n) / 4⌋₊` and \
    `⌊√(log₂ n) / 8⌋₊`. Existing switching-lemma modules on main prove sharper exponential \
    correlation decay in the same circuit model."
