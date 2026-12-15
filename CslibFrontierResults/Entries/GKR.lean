/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Interactive.GKR.Main

/-! # Time-bounded private-coin GKR interactive proofs for logspace-uniform circuits -/

register_result "goldwasser-kalai-rothblum-delegating-computation" where
  title := "Time-bounded private-coin GKR interactive proofs for logspace-uniform Boolean circuits"
  topic := "interactive proofs"
  sources := [
    { paper := GoldwasserKalaiRothblum2015, theorem := "Theorem 1.1",
      locator := unverified },
    { paper := Thaler2022, theorem := unverified,
      locator := "§4.6" }
  ]
  theorems := [
    Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_isLogspaceUniform,
    Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass
  ]
  corollaries := [
    Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNC,
    Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll
  ]
  scope := "For any De Morgan Boolean circuit family generated in O(log n) space from unary 1^n \
    (yielding an existential polynomial size bound S(n) with n <= S(n)) with compactly computable \
    depth bound D(n) in binary poly(log n) time and output-charged O(log n) space, an \
    interactive proof with a private-coin adaptive multi-tape probabilistic oracle Turing machine \
    verifier and a deterministic history-based honest prover achieves verifier runtime \
    (n + O(D n)) * polylog(S n + D n) (and O(n * polylog n) across LogspaceUniformNCAll), \
    per-round and total honest-prover bounds on the ComputableInO clock (up to one existential \
    multi-tape TM constant factor), completeness 1, and soundness <= 1 / 3 against arbitrary \
    Complexity.Prover Unit. Caller-supplied S for padded LayeredCircuit lives in \
    GKR/DoublyEfficient.lean (#17348); O(log S) verifier work-space is an explicit non-goal of \
    #16480, and public-coin verifier, O(log S)-space uniformity for superpolynomial S, \
    n-independent d * polylog S communication/round bounds, and the LDE-oracle verifier-time \
    clause are omitted here (primary-source locator verification on #16480 and #892 \
    retirement remain open). Uses the recorded Theorem 1.1 citation without firsthand verification \
    of paywalled J. ACM 2015 pagination."
