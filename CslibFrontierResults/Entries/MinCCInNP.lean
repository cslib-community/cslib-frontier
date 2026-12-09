/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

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
      locator := "arXiv:2507.10426v1 (2025), Sections 1–2, p. 1" }
  ]
  theorems := [
    Cslib.Complexity.MinCC.mem_NP,
    Cslib.Complexity.ofMatrix_mem_MinCC_iff
  ]
  review := .recorded
  scope := "Native multi-tape NP encMinCCInstance membership for MinCC over MinCCInstance \
    ⟨rows, k⟩ (encBoolMatrix := encList encBits framed before binary depth bound k : encNat), \
    requiring rectangularity and Protocol.ecomplexityFun x.matrix ≤ k. Caps certificate protocol \
    tree depth at min (⌈log₂ m⌉ + 1) k so flat node-table certificates have quadratic length in \
    the encoded matrix even for large binary k. Historical credit: Yao1979 (STOC text \
    unverified). Scope note: proves only the MinCC ∈ NP membership half; the NP-hardness / \
    NP-completeness of MinCC (main theorem of HiraharaIlangoLoff2025) is not proved here and \
    remains open."
