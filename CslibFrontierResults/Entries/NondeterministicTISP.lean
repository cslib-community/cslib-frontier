/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.NondeterministicTISP

/-!
# Collected results: simultaneous `NTISP` and time-bounded Savitch's theorem
-/

register_result "ntisp-time-bounded-savitch" where
  title := "Time-bounded Savitch's theorem for NTISP and strict separation from linear \
    deterministic space"
  topic := "space complexity"
  sources := [
    { paper := FortnowVanMelkebeek2000,
      theorem := "Section 2.2 (simultaneous nondeterministic time-space class NTISP[t, s])",
      locator := "Author copy sat-ts-ccc00.ps (SHA-256 068d7f46), Section 2.2, p. 3" },
    { paper := AroraBarak07,
      theorem := "Theorem 4.12 (Savitch midpoint reachability, refined by active-step time bound) \
        and Theorem 3.2 (deterministic space hierarchy)",
      locator := "Web draft 2007-01-08, Section 3.2, printed p. 66 / PDF p. 82; Section 4.3.1, \
        printed p. 82 / PDF p. 98" }
  ]
  theorems := [
    Turing.MultiTapeNTM.exists_decidableInTimeAndSpace_mul_log,
    Cslib.Complexity.NTISP_subset_DSPACE_mul_log,
    Cslib.Complexity.coNTISP_subset_DSPACE_mul_log,
    Cslib.Complexity.NTISP_poly_sublinear_ssubset_DSPACE_id,
    Cslib.Complexity.coNTISP_poly_sublinear_ssubset_DSPACE_id
  ]
  corollaries := [
    Cslib.Complexity.TISP_subset_NTISP,
    Cslib.Complexity.TISP_subset_coNTISP,
    Cslib.Complexity.NTISP_subset_NTIME,
    Cslib.Complexity.NTISP_subset_NSPACE,
    Cslib.Complexity.NTISP_self_eq_NTIME
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against FortnowVanMelkebeek2000 author copy \
    (https://pages.cs.wisc.edu/~dieter/Papers/sat-ts-ccc00.ps, 12 pp., SHA-256 068d7f46, §2.2 \
    p. 3) and AroraBarak07 web draft 2007-01-08 \
    (https://theory.cs.princeton.edu/complexity/book.pdf, SHA-256 da088178, §3.2 Theorem 3.2 \
    printed p. 66 / PDF p. 82 [fixing earlier §3.1 typo] and §4.3.1 Theorem 4.12 printed p. 82 / \
    PDF p. 98). Checked all 5 primary theorems, 5 corollaries, NTISP, coNTISP, and mem_NTISP_iff; \
    historical paywalled texts Savitch1970, StearnsHartmanisLewis1965, Sipser2013, and \
    AroraBarak09 were not inspected."
  scope := "Native finite-state binary MultiTapeNTM simultaneous time-and-space classes NTISP and \
    coNTISP (every path halts within c₁ * t n + c₂ steps and every prefix visits at most \
    c₁ * s n + c₂ work-tape cells; multi-tape visited-cell model, whereas FortnowVanMelkebeek2000 \
    uses random-access TMs and AroraBarak07's draft ever-nonblank measure is replaced by visited \
    cells as audited in results/arora-barak-2007.md). Proves constructibility-free active-step-\
    clocked midpoint simulation NTISP enc t s ⊆ DSPACE enc ((s + log₂ n + 1)(log₂ t + 1)) (and \
    for coNTISP) and unconditional strict separations NTISP encBits ((n + 1) ^ k) (n / (log₂ n + \
    1) ^ 2) ⊂ DSPACE encBits id (and for coNTISP) via DSPACE_ssubset_DSPACE. Historical credits \
    (paywalled/unverified): Savitch1970, StearnsHartmanisLewis1965, Sipser2013, AroraBarak09. \
    Fortnow–van Melkebeek's SAT / NTIME time-space lower bounds (Theorems 3.2, 4.4, 4.7) are not \
    formalized here."
