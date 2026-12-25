/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebblingTimeSpaceUB

/-!
# Collected results: Block-pebbling time-to-space simulation for multi-bit transducers
-/

register_result "block-pebbling-transducer-time-space-ub" where
  title := "Block-pebbling O(M / (log₂ M + 1) + 1) workspace simulation (M = max |encIn a| \
    (t a)) for multi-bit deterministic multi-tape Turing machine transducers"
  topic := "space complexity"
  sources := [
    { paper := HopcroftPaulValiant1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInO.exists_space_div_log,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_blockPebbling,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_space_of_evaluator,
    Turing.MultiTapeTM.ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
  ]
  corollaries := [
    Turing.MultiTapeTM.blockPebblingSpace_dyadic_le
  ]
  review := .recorded
  scope := "Extends the Hopcroft–Paul–Valiant descending-DAG block-pebbling time-to-space \
    simulation from Boolean language recognition to arbitrary multi-bit deterministic multi-tape \
    Turing machine transducers f : α → β with injective encodings encIn, encOut and per-input \
    clocks t : α → ℕ (requiring neither |encIn a| ≤ t a nor time-constructibility). The proved \
    work-tape bound is O(M / (Nat.log2 M + 1) + 1) with M = max (encIn a).length (t a) (resp. \
    max n (t n) or max (encIn a).length (T a)), reducing to O(t / (log₂ t + 1)) when \
    |encIn a| ≤ O(t a) and dominated by O(|encIn a| / (log₂ |encIn a| + 1)) when t a is smaller. \
    Streams arbitrarily long outputs bit-by-bit onto the uncharged write-only output tape via a \
    virtual-input QueryMachine and an amortized linear-time output-bit probe; \
    computableInSpace_div_log_of_length_le produces a charged ComputableInSpaceWithOutput \
    certificate under hlen : (fun a => (encOut (f a)).length) ≼ fun a => M / (Nat.log2 M + 1)."
