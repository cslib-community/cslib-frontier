/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MinCC.NP

/-!
# Collected results: `MinCC ∈ NP`
-/

register_result "mincc-mem-np" where
  title := "Minimum deterministic communication complexity (MinCC) belongs to NP"
  topic := "communication complexity"
  sources := [
    { paper := HiraharaIlangoLoff2025,
      theorem := "Sections 1–2 (deterministic communication complexity CC(f) and NP membership of \
        deciding CC(f) ≤ k)",
      locator := "arXiv:2507.10426v1, Sections 1–2, p. 1" }
  ]
  theorems := [
    Cslib.Complexity.MinCC.mem_NP,
    Cslib.Complexity.ofMatrix_mem_MinCC_iff
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against HiraharaIlangoLoff2025 primary PDF arXiv:2507.10426v1 \
    (https://arxiv.org/pdf/2507.10426v1, SHA-256 578cc4ec, §§1–2 p. 1) and Lean declarations \
    MinCC, MinCCInstance, encMinCCInstance, Cslib.Complexity.MinCC.mem_NP, and \
    Cslib.Complexity.ofMatrix_mem_MinCC_iff. Confirmed faithful NP membership with binary k \
    depth-capping. Historical credit Yao1979 (STOC 1979, paywalled) was not inspected directly."
  scope := "Native multi-tape NP encMinCCInstance membership for MinCC over MinCCInstance \
    ⟨rows, k⟩ (encBoolMatrix := encList encBits framed before binary depth bound k : encNat), \
    requiring rectangularity and Protocol.ecomplexityFun x.matrix ≤ k. Caps certificate protocol \
    tree depth at min (⌈log₂ m⌉ + 1) k so flat node-table certificates have quadratic length in \
    the encoded matrix even for large binary k. Historical credit: Yao1979 (STOC text \
    unverified). This entry is the MinCC ∈ NP membership half; NP-completeness is the entry \
    mincc-np-complete."
