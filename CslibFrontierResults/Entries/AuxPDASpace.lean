/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace

/-!
# Collected results: auxiliary pushdown automata in logarithmic space
-/

register_result "cook-auxpda-logspace-eq-p" where
  title := "Deterministic and nondeterministic log-space auxiliary pushdown automata characterize P"
  topic := "space complexity"
  sources := [
    { paper := Cook1971, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.DetAuxPDASpace_log_eq_P,
    Cslib.Complexity.AuxPDASpace_log_eq_P,
    Cslib.Complexity.DetAuxPDASpace_log_eq_AuxPDASpace_log
  ]
  corollaries := [
    Cslib.Complexity.DetAuxPDASpace_subset_AuxPDASpace,
    Cslib.Complexity.LogCFL_subset_AuxPDASpace_log,
    Cslib.Complexity.mem_AL_of_auxPDA_recognizesInSpace,
    Cslib.Complexity.AuxPDASpace_log_subset_P,
    Cslib.Complexity.P_subset_DetAuxPDASpace_log
  ]
  review := .recorded
  scope := "Arbitrary instance encodings enc : α ↪ List Bool on Turing.AuxPDA and multi-tape \
    Turing machines. Formalizes the s(n) = log₂ n case P of Cook (1971)'s general \
    AuxPDASpace(s(n)) = DTIME(2^{O(s(n))}) characterization for space-constructible s(n) ≥ log n: \
    proves AuxPDASpace(log₂ n) ⊆ AL ⊆ P via realizable surface-configuration pairs and \
    P ⊆ DetAuxPDASpace(log₂ n) via deterministic stack-driven DFS over polynomial-size circuit \
    evaluations, yielding DetAuxPDASpace(log₂ n) = AuxPDASpace(log₂ n) = P without imposing a \
    polynomial-time clock on the AuxPDA. Paper-level citation only; awaits independent \
    statement-to-source check."
