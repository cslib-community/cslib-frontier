/-
Copyright (c) 2026 ChrisMythos, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChrisMythos, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Crown

/-!
# One-hot crown De Morgan circuit lower bound
-/

register_result "one-hot-crown-demorgan-circuit-lower-bound" where
  title := "2n De Morgan circuit lower bound for the crown on the one-hot promise"
  topic := "circuit complexity"
  sources := [
    { paper := OpenGoat2026Crown,
      theorem := "PEqualNP.Outside.L_meta_17187 (PR #22238)",
      locator := "open-goat/pequalnp-proofs@283aa4af980cafe0bdb96b5cbe729001d7af5c64, \
        lean/PEqualNP/Outside/L_meta_17187.lean:1976-2012" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.two_mul_le_size_of_computes_crown
  ]
  review := .agentReviewed
  reviewNote := "Independent automated agent primary-source check (0 human reviews) on \
    2026-12-09 against PEqualNP.Outside.L_meta_17187 and supporting circuit definitions in \
    open-goat/pequalnp-proofs@283aa4af980cafe0bdb96b5cbe729001d7af5c64 at \
    https://github.com/cslib-community/cslib-frontier/pull/13189#issuecomment-7548417840."
  scope := "Unconditional, for native acyclic De Morgan Boolean circuits (Circuit \
    Boolean.signature, over {const, not, and, or}) measured by total gate count c.size (with NOT \
    gates charged; 2 * n - 1 gates suffice if NOT is free or over full B₂). For every n ≥ 3, \
    ambient input width m, and disjoint block embeddings a, b : Fin n → Fin m, any single-output \
    circuit evaluating to decide (u ≠ v) on every one-hot pair (a u, b v) has 2 * n ≤ c.size \
    (output on non-promise inputs is arbitrary). Generalizes OpenGoat's fixed 2 * n input space \
    (recovered at m = 2 * n, a = Fin.castAdd n, b = Fin.natAdd n); explicit const gates are \
    counted in c.size though the proof bounds only non-constant, non-copy key gates."
