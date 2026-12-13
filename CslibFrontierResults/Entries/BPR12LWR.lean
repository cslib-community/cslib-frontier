/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWR.Reduction

/-!
# Collected results: Module-LWE to Module-LWR reduction (BPR12 Theorem 3.2)
-/

register_result "bpr12-lwe-to-lwr" where
  title := "Secret-agnostic reduction from Decision Module-LWE to Decision Module-LWR"
  topic := "cryptography"
  sources := [
    { paper := BanerjeePeikertRosen2012, theorem := "Theorem 3.2",
      locator := "Full version of September 29, 2011, Section 3.1, printed pp. 12–13 / \
        PDF pp. 12–13 (with Section 3, Definition 3.1, printed p. 11 / PDF p. 11)" }
  ]
  theorems := [
    Cslib.Crypto.decisionModuleLWRWith_of_decisionModuleLWEWith,
    Cslib.Crypto.decisionModuleLWR_of_decisionModuleLWE
  ]
  corollaries := [
    Cslib.Crypto.ModuleLWR.advantage_le_moduleLWE
  ]
  scope := "Rank-d negacyclic polynomial modules over ℤ_q[X]/(X^n + 1) rounded to modulus p ≤ q \
    against uniform classical strict PPT distinguishers on ModuleLWR.encInput. Unifies BPR12 \
    vector LWR_{n,q,p} (n = 1) and ring RLWR_{R,q,p} (d = 1) with arbitrary secret laws \
    (DecisionModuleLWRWith) and uniform secrets (DecisionModuleLWR). Assumes binary \
    polynomial-time schedules q, p, B, deterministic support-bounded error (|e_ij| ≤ B), and \
    explicit negligibility of the rounding-border term m·n·B·p/q and modulus-switching \
    non-divisibility term (if p ∣ q then 0 else m·n·p/q); IsRoundingBorder q p B matches \
    BPR12's BAD := ⌊b + [-B, B]⌉_p ≠ {⌊b⌉_p} with a slightly tighter per-coordinate \
    border loss 2·B·p/q in place of BPR12's (2B + 1)·p/q."
  review := .agentReviewed
  reviewNote := "Verified against BanerjeePeikertRosen2012 (September 29, 2011 full version, \
    https://web.eecs.umich.edu/~cpeikert/pubs/prf-lattice.pdf, SHA-256 \
    c216374a14b27e0650cc2189f0939024dd2f895d7b2821ce4d9c32af0216ac00, Section 3 Def. 3.1 p. 11 \
    and Section 3.1 Theorem 3.2 pp. 12–13) by independent 6-point check \
    reviewer-jetski-a29a-13589-r2 at \
    https://github.com/cslib-community/cslib-frontier/pull/13589#issuecomment-7584582965 \
    (2026-12-10 UTC)."
