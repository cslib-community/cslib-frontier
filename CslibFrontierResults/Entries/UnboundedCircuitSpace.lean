/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.UniformLowerBound

/-!
# Collected results: space-efficient evaluation of `{NOT, AND, OR, XOR}` circuits and uniform
`DSPACE` separations
-/

open Cslib.Complexity

register_result "sibgatullin-williams-unbounded-xor-circuit-space" where
  title := "Encoding-sensitive space evaluation of unbounded-fan-in {NOT, AND, OR, XOR} circuits \
    in O(√(g log g) + log |enc|) deterministic space"
  topic := "space complexity"
  sources := [
    { paper := SibgatullinWilliams2026, theorem := unverified, locator := unverified },
    { paper := Shalunov2025, theorem := unverified, locator := unverified },
    { paper := StearnsHartmanisLewis1965, theorem := unverified, locator := unverified }
  ]
  theorems := [
    UnboundedCircuitSpace.unboundedXorCircuitValue_mem_DSPACE_sqrt
  ]
  corollaries := [
    UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit,
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_subset_DSPACE,
    UnboundedCircuitSpace.LUniformUnboundedXorSize_subset_DSPACE,
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_ssubset_DSPACE,
    UnboundedCircuitSpace.LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id,
    UnboundedCircuitSpace.LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id,
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id,
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id
  ]
  scope := "Encoding-sensitive variant on deterministic multi-tape Turing machines (MultiTapeTM, \
    ComputableInTimeAndSpace, DSPACE), contrasting with gate-count-only O(√(g log g)) bounds \
    where gate parents form a set or input count is bounded by circuit size. Evaluates \
    single-output unbounded-fan-in {NOT, AND, OR, XOR} circuits (Unbounded.extSignature under \
    Unbounded.extInterpretation (modGate 2)) in space O(√(g * (Nat.log2 g + 1)) + Nat.log2 L + 1) \
    for gate count g and encoded length L = |encUnboundedXorCircuitValue p|, giving \
    DSPACE(√(L * (Nat.log2 L + 1))). The listed uniform DSPACE separations are derived \
    corollaries via configuration counting and the space hierarchy theorem \
    (StearnsHartmanisLewis1965) under explicit full-circuit generation."
  review := .recorded
  reviewNote := "Primary PDFs for SibgatullinWilliams2026 (ECCC TR26-223), Shalunov2025 \
    (arXiv:2504.20950), and StearnsHartmanisLewis1965 were not inspected locally; exact theorem \
    locators remain unverified."

register_result "shalunov-circuit-value-sqrt-space" where
  title := "Shalunov: fan-in-2 De Morgan CircuitValue is in DSPACE(√(L log L))"
  topic := "space complexity"
  sources := [
    { paper := Shalunov2025, theorem := unverified, locator := unverified }
  ]
  theorems := [
    UnboundedCircuitSpace.circuitValue_mem_DSPACE_sqrt,
    UnboundedCircuitSpace.computableInSpace_eval_circuitValue
  ]
  scope := "Unconditional on deterministic multi-tape Turing machines over canonical \
    encCircuitValue. Evaluates fan-in-2 De Morgan Boolean circuits of g gates and encoded length \
    L in space O(√(g * (Nat.log2 g + 1)) + Nat.log2 L + 1) and places CircuitValue in \
    DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))."
  review := .recorded
  reviewNote := "Primary PDF for Shalunov2025 (arXiv:2504.20950) was not inspected locally; exact \
    theorem locators remain unverified."
