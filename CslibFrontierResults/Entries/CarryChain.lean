/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.CarryChainLowerBound

/-! # Exact circuit size `3m - 1` for a carry chain and its zero cofactor -/

register_result "carry-chain-and-zero-cofactor-exact-size" where
  title := "Exact circuit size 3m - 1 for a carry chain and its zero cofactor"
  topic := "circuit complexity"
  sources := [
    { paper := OpenGoat2026CarryChain,
      theorem := "L-meta-98338, L-meta-98342, L-meta-107371, and §2 exact size 3m - 1",
      locator := "Version 2, 1 December 2026, §§0–5 (https://opengoat.com/papers/note-3)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.carryChainAndZero_le_size,
    Cslib.Circuits.Boolean.ecomplexity_carryChainAndZero
  ]
  corollaries := [
    Cslib.Circuits.Boolean.carryChain_le_size,
    Cslib.Circuits.Boolean.exists_circuit_carryChain,
    Cslib.Circuits.Boolean.exists_circuit_carryChainAndZero
  ]
  review := .agentReviewed
  reviewNote := "Independent automated agent primary-source check (not human review; 0 human \
    reviews) at commit ec798abce5ea9452d9ad371a6a151f36c1851fe0 against OpenGoat Note 3 \
    (Version 2, 1 December 2026, §§0–5 and 8–9, https://opengoat.com/papers/note-3) and \
    open-goat/pequalnp-proofs PRs #96877 and #99852, inspecting carryChain, carryChainAndZero, \
    Monotone.signature/interpretation, EssentialAt, Circuit.outputSupport, ecomplexity, and all \
    registered theorems in \
    https://github.com/cslib-community/cslib-frontier/pull/13188#issuecomment-7548418417."
  scope := "Native Circuit σ (2 * m + 1) 2 (and single-output Circuit σ (2 * m + 1) 1) with free \
    inputs and output wiring, counting every gate (including constants) in c.size. Lower bounds \
    carryChain_le_size (2 * m ≤ c.size) and carryChainAndZero_le_size (3 * m - 1 ≤ c.size) hold \
    for all m : ℕ, every signature σ, every Boolean interpretation I, and every circuit with \
    c.FanInAtMost 2, strictly generalizing Note 3's AND/OR/NOT (L-meta-107371) and monotone \
    AND/OR (L-meta-98338) models. Upper bounds exists_circuit_carryChain (size 2 * m, all m : ℕ), \
    exists_circuit_carryChainAndZero (size 3 * m - 1 with 0 ∉ c.outputSupport 1, all 0 < m), and \
    exact monotone size ecomplexity_carryChainAndZero (all 0 < m) hold over \
    Monotone.interpretation using only binary AND and OR gates. At m = 0, carryChainAndZero 0 x = \
    ![x 0, false] requires 1 constant gate, so 0 < m is necessary for the joint exactness."
