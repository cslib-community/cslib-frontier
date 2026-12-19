/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticPolynomial
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticTime
import CslibFrontier.Computability.Complexity.Classes.Padding.PromiseBPTIME
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Collected results: integer-degree `PromiseBPTIME` hierarchy
-/

register_result "promise-bptime-polynomial-hierarchy" where
  title := "He (ECCC TR25-004): integer-degree PromiseBPTIME hierarchy and separation from \
    PromiseBPP"
  topic := "time complexity"
  sources := [
    { paper := He2025,
      theorem := "Corollaries 5 and 4 (January 2025); Corollaries 6 and 5 (Revision 1)",
      locator := "ECCC TR25-004, January 2025 PDF \
        (https://eccc.weizmann.ac.il/report/2025/004/download/) Corollaries 4–5 (p. 5); \
        Revision 1 PDF (https://eccc.weizmann.ac.il/report/2025/004/revision/1/download/) \
        Definition 1 (p. 3) and Corollaries 5–6 (p. 5)" },
    { paper := Zak1983,
      theorem := unverified,
      locator := unverified },
    { paper := FortnowSanthanam2006,
      theorem := "Lemma 5",
      locator := "Section 3.3" }
  ]
  theorems := [
    Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow,
    Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPP,
    Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow
  ]
  corollaries := [
    Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le,
    Cslib.Complexity.PromiseBPTIME_pow_mul_subset_of_subset,
    Cslib.Complexity.mem_PromiseBPP_iff_exists_mem_PromiseBPTIME
  ]
  review := .recorded
  reviewNote := "Recorded at review := .recorded pending a separate outside-fleet primary-source \
    check against ECCC TR25-004 (January 2025 PDF Corollaries 4–5 and Revision 1 PDF Definition 1 \
    and Corollaries 5–6); direct PDF download from eccc.weizmann.ac.il was unreachable from this \
    build host."
  scope := "Native multi-tape fair-coin probabilistic promise time (PromiseBPTIME encBits, \
    constant factors absorbed) over binary words, restricted to natural-number polynomial \
    degrees 1 ≤ a < b (not arbitrary real exponents or general time-constructible gaps \
    f(n + 1) = o(g(n))). PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow proves \
    PromiseBPTIME encBits (fun n => n ^ a) ⊂ PromiseBPTIME encBits (fun n => n ^ b), and \
    PromiseBPTIME_pow_ssubset_PromiseBPP proves PromiseBPTIME encBits (fun n => n ^ a) ⊂ \
    PromiseBPP encBits (corresponding to January 2025 Corollaries 5 and 4 / Revision 1 \
    Corollaries 6 and 5 of ECCC TR25-004). Model boundary: Lean's \
    SolvesPromiseWithBoundedErrorInTime requires every probabilistic computation branch to halt \
    within the step bound on all inputs (including instances outside the promise), while \
    enforcing the >= 2/3 correctness probability only on promised yes- and no-instances; by \
    contrast, ECCC TR25-004 Revision 1, Definition 1 leaves behavior outside the promise \
    unrestricted. Thus the upper bound is at least as strong as the source model, while the \
    lower bound rules out total-halting native solvers and does not by itself exclude a \
    Revision 1 solver that fails to halt or exceeds the time bound outside the promise without \
    an additional degree-preserving clock-truncation wrapper. The advice-free language \
    hierarchy BPTIME (n ^ a) ⊊ BPTIME (n ^ b) remains open and is not claimed."
