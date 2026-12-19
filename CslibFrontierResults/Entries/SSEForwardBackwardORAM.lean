/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.SSE.Core
import CslibFrontier.Crypto.Protocols.SSE.CounterConstruction
import CslibFrontier.Crypto.Protocols.SSE.ForwardBackwardPrivacy

register_result "sse-backward-privacy-hierarchy" where
  title := "Strict Type I < Type II < Type III backward-privacy leakage hierarchy for dynamic SSE"
  topic := "cryptography"
  sources := [
    { paper := CurtmolaGarayKamaraOstrovsky2006, theorem := unverified, locator := unverified },
    { paper := Bost2016, theorem := unverified, locator := unverified },
    { paper := BostMinaudOhrimenko2017, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.SSE.bpI_refines_bpII,
    Cslib.Crypto.Protocols.SSE.bpII_refines_bpIII,
    Cslib.Crypto.Protocols.SSE.bpI_refines_bpIII,
    Cslib.Crypto.Protocols.SSE.not_bpII_refines_bpI,
    Cslib.Crypto.Protocols.SSE.not_bpIII_refines_bpII,
    Cslib.Crypto.Protocols.SSE.LAdaptiveSecure.of_refines,
    Cslib.Crypto.Protocols.SSE.updatesOn_mem_iff_of_wellFormedDeletions
  ]
  review := .recorded
  scope := "Single-entry dynamic inverted-index SSE model with deterministic adaptive query choice \
    and ProbComp Bool distinguishers. Type I leaks (TimeDB(w), a_w), Type II leaks \
    (TimeDB(w), Updates(w)), and Type III leaks (TimeDB(w), Updates(w), DelHist(w)), all with \
    forward-private update leakage (kind, docId). Refinement transfers L-adaptive security via \
    simulator pushforward, strictness is witnessed on explicit histories, and well-formed \
    deletions recover Updates(w) from TimeDB(w) and DelHist(w)."

register_result "sse-counter-forward-privacy" where
  title := "Counter-based dynamic SSE: exact ideal forward privacy and concrete PRF reduction"
  topic := "cryptography"
  sources := [
    { paper := Bost2016, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.SSE.counterIdealSSE_advantage_eq_zero,
    Cslib.Crypto.Protocols.SSE.counterIdealSSE_forwardPrivate,
    Cslib.Crypto.Protocols.SSE.counterIdealSSE_correctness_failure_le,
    Cslib.Crypto.Protocols.SSE.counterPRFSSE_advantage_le_of_prf_queryBound
  ]
  review := .recorded
  scope := "Empty-setup dynamic SSE over an additive mask group with an explicit PayloadCodec. \
    In the uniform-tag/one-time-pad model, counterIdealSSE achieves exact Game.advantage = 0 \
    against every adaptive adversary via an explicit forward-private simulator and birthday \
    correctness failure at most (numUpdates ops).choose 2 / Fintype.card Tag. When tags and masks \
    are derived via a finite keyed function F on W × Fin C, counterPRFSSE reduces concretely to \
    A.numSteps-query finite-PRF security (Cslib.Crypto.PRF) without machine-time certification."

register_result "sse-file-injection-separation" where
  title := "File-injection attack separates deterministic-token SSE from forward-private SSE"
  topic := "cryptography"
  sources := [
    { paper := ZhangKatzPapamanthou2016, theorem := unverified, locator := unverified },
    { paper := Bost2016, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.SSE.naiveDetSSE_correct,
    Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_real_advantage,
    Cslib.Crypto.Protocols.SSE.naiveDetSSE_fileInjection_sum_advantage,
    Cslib.Crypto.Protocols.SSE.not_forwardPrivate_naiveDetSSE,
    Cslib.Crypto.Protocols.SSE.counterIdealSSE_nonvacuity_witness
  ]
  review := .recorded
  scope := "Deterministic-token dynamic SSE (naiveDetSSE) reusing an injective keyword token \
    across update and search is 100% functionally correct yet suffers exact real-world advantage \
    1 between same-keyword and distinct-keyword file injection, forcing advantage sum 1 (max at \
    least 1/2) against every forward-private simulator and refuting ForwardPrivate. Paired with \
    a concrete non-vacuity witness for counterIdealSSE."

register_result "oram-access-scheme-path-oram" where
  title := "Unified ORAM access-pattern obliviousness for Path ORAM and direct-access separation"
  topic := "cryptography"
  original := true
  sources := [
    { paper := StefanovEtAl2013, theorem := unverified, locator := unverified },
    { paper := StefanovEtAl2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_correct,
    Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_advantage_eq_zero,
    Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_accessPatternOblivious,
    Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_stash_overflow_bound,
    Cslib.Crypto.Protocols.ORAM.directAccessRAMScheme_correct,
    Cslib.Crypto.Protocols.ORAM.directAccessRAM_advantage_eq_one,
    Cslib.Crypto.Protocols.ORAM.not_accessPatternOblivious_directAccessRAM,
    Cslib.Crypto.Protocols.ORAM.pathORAMAccessScheme_nonvacuity_witness
  ]
  review := .recorded
  scope := "Original scheme-parametric ORAMAccessScheme wrapper connecting Path ORAM's \
    pre-populated leaf-index-only model (initPathORAMState, unencrypted unpadded buckets) to \
    Game.advantage and Game.Indistinguishable for both non-adaptive and deterministic adaptive \
    schedules, re-exporting the 42 * (3 / 5) ^ R stash-overflow bound and separating Path ORAM \
    (advantage 0) from functionally correct direct-access RAM (advantage 1)."
