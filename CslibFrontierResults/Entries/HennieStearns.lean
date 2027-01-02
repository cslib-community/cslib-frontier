/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct

/-! # Collected results: native Hennie–Stearns simulation with two work tapes -/

register_result "hennie-stearns-two-tape-simulation" where
  title := "Native two-work-tape Hennie–Stearns simulation in O(t log t) time"
  topic := "time complexity"
  original := true
  sources := [
    { paper := HennieStearns1966,
      theorem := "Theorem 1",
      locator := "Section 3, printed p. 541 (also Sections 2–3, pp. 534–541)" }
  ]
  theorems := [Turing.MultiTapeTM.hennieStearns_recorded_prefix,
    Turing.MultiTapeTM.hennieStearns_prefix, Turing.MultiTapeTM.hennieStearns_spec]
  review := .agentReviewed
  reviewNote := "Independent AI primary-source PASS by hennie-stearns-primary-source-final \
    on commit c875e17d928a874994e1f56d7f815aa08ce21ab7. Checked Hennie–Stearns, JACM 13(4) \
    (1966), Theorem 1 (printed p. 541), and Arora–Barak, January 8, 2007 draft, Theorem 1.13. \
    Source review: https://github.com/cslib-community/cslib-frontier/pull/26372#issuecomment-8311053979"
  scope := "Independent formulation in the native multitape model. Theorem 1 of Hennie–Stearns \
    (1966), printed p. 541, is background: the paper sets I/O aside and counts two tapes. \
    Here both machines have a separate read-only input tape and write-only output tape. \
    No bridge to the paper's I/O-free model is proved here. \
    A deterministic machine tm : Turing.MultiTapeTM k Symbol State with k two-way work tapes \
    is simulated by the two-work-tape machine Turing.MultiTapeTM.hennieStearns tm over alphabet \
    HSym k Symbol = Symbol ⊕ ACell k Symbol ⊕ BCell Symbol and state space HState k State \
    (both with Finite instances independent of t and x when Symbol and State are finite). \
    The enlarged alphabet is shared across all tapes, with inputs and outputs mapped by Sum.inl. \
    For each source configuration with finitely supported work tapes, one preloaded configuration \
    serves all prefixes. Its marked zone boundaries enclose the initial data, whereas the paper \
    starts with unmarked zones. From blank work tapes the native boot is included. For t source \
    steps up to and including the first halt, the simulator takes \
    at most (80 * k + 2) * (t + 1) * (Nat.log 2 (t + 1) + 1) steps. This includes finite \
    prefixes of infinite runs. Each live observation represents the source work tapes at their \
    heads, input position and state. At the same observation, live or halting, the simulator \
    recovers cumulative output and halt status and visits at most 320s + 10 physical work \
    cells, where s is the total source visited work space. The native transition to none may \
    write or emit, whereas the paper stops on an unchanged configuration. The halting-time \
    theorem follows as a corollary."
