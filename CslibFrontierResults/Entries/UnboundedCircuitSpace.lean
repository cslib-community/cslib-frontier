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
  title := "Sibgatullin–Williams: unbounded-fan-in {NOT, AND, OR, XOR} circuits of g gates are \
    evaluated in O(√(g log g) + log |enc|) deterministic space"
  topic := "space complexity"
  sources := [
    { paper := SibgatullinWilliams2026, theorem := unverified, locator := unverified },
    { paper := Shalunov2025, theorem := unverified, locator := unverified }
  ]
  theorems := [
    UnboundedCircuitSpace.unboundedXorCircuitValue_mem_DSPACE_sqrt,
    UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit
  ]
  scope := "Unconditional on deterministic multi-tape Turing machines (MultiTapeTM, \
    ComputableInTimeAndSpace, DSPACE). Evaluates single-output unbounded-fan-in \
    {NOT, AND, OR, XOR} circuits (Unbounded.extSignature under \
    Unbounded.extInterpretation (modGate 2)) with no bound on gate fan-in or wire count, using \
    workspace O(√(g * (Nat.log2 g + 1)) + Nat.log2 L + 1) in gate count g and encoded instance \
    length L = |encUnboundedXorCircuitValue p|, and hence DSPACE(√(L * (Nat.log2 L + 1)))."
  review := .recorded
  reviewNote := "Primary PDFs for SibgatullinWilliams2026 (ECCC TR26-223) and Shalunov2025 \
    (arXiv:2504.20950) were not inspected locally; exact theorem numbers remain to be verified \
    before raising review status. Six-point statement check in \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."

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
    theorem numbers remain to be verified before raising review status. Six-point statement check \
    in https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."

register_result "sibgatullin-williams-uniform-unbounded-xor-dspace-separation" where
  title := "Sibgatullin–Williams: DSPACE(n) strictly contains L-uniform unbounded-fan-in \
    {NOT, AND, OR, XOR} circuits of size n² / (log₂ n + 1)²"
  topic := "space complexity"
  sources := [
    { paper := SibgatullinWilliams2026, theorem := unverified, locator := unverified },
    { paper := Shalunov2025, theorem := unverified, locator := unverified },
    { paper := StearnsHartmanisLewis1965, theorem := unverified, locator := unverified }
  ]
  theorems := [
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_subset_DSPACE,
    UnboundedCircuitSpace.LUniformUnboundedXorSize_subset_DSPACE,
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_ssubset_DSPACE,
    UnboundedCircuitSpace.LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id,
    UnboundedCircuitSpace.LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id
  ]
  corollaries := [
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id,
    UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id
  ]
  scope := "Unconditional for L-uniform DSPACE(n) separations at eventual gate counts \
    n² / (Nat.log2 n + 1)² and ⌊n ^ (2 - ε)⌋₊ (hε : 0 < ε); general separation assumes \
    SpaceConstructible S, u = o(S), log₂ = o(S), and s * (log₂ s + 1) = o(S²). Uniformity is \
    explicit full-circuit generation (encUnary n ↦ Unbounded.encExtCircuit 1 ⟨n, C n⟩) in space \
    O(u n) / ComputableInLogSpace with no bound on gate fan-ins or wire count, rather than \
    DLOGTIME direct-connection uniformity."
  review := .recorded
  reviewNote := "Primary PDFs for SibgatullinWilliams2026, Shalunov2025, and \
    StearnsHartmanisLewis1965 were not inspected locally; exact theorem numbers remain to be \
    verified before raising review status. Six-point statement check in \
    https://github.com/cslib-community/cslib-frontier/pull/12251#issuecomment-7494534349."
