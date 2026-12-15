/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant

/-!
# Collected results: Hopcroft–Paul–Valiant pebbling time-space simulation
-/

register_result "hopcroft-paul-valiant-dtime-dspace-pebbling" where
  title := "Hopcroft–Paul–Valiant: DTIME(t) ⊆ DSPACE(t / log₂ t) via black pebbling of descending \
    block-dependency DAGs"
  topic := "space complexity"
  sources := [
    { paper := HopcroftPaulValiant1977, theorem := unverified, locator := unverified },
    { paper := Savitch1970, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling,
    Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant,
    Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log,
    Cslib.Complexity.hpvEvaluator_correct,
    Cslib.Complexity.hpvDriver_space_le_div_log
  ]
  corollaries := [
    Cslib.Complexity.blackPebblable_descending_hpvPebbleBudget
  ]
  review := .recorded
  scope := "Native deterministic multi-tape Turing machine simulation proving \
    DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1)) for every function t with \
    ∀ n, n ≤ t n without assuming time-constructibility or Tree Evaluation machinery. Uses a \
    pure-integer black-pebbling budget hpvPebbleBudget on descending DAGs, Savitch's recursive \
    pebbling walk (Cslib.Reachability.Walk), and dyadic block width b = 2 ^ (2 * T.size / 3) with \
    horizon q = ⌈T / b⌉."
