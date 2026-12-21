/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PuncturablePRF.Security

/-!
# Co-path pseudorandomness of punctured GGM keys
-/

register_result "ggm-punctured-copath" where
  title := "A GGM key punctured at a selectively chosen point is pseudorandom"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Claim B.2",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Appendix B.1, in the \
        proof of Corollary 5.2 (stated in Section 5.1), printed p. 29 (PDF p. 32)" }
  ]
  theorems := [Cslib.Crypto.PseudorandomGenerator.ggmCopathSecure]
  scope := "Word-level GGM tree of a deterministic polynomial-time pseudorandom generator whose \
    output has at least 2n bits, truncated to two n-bit child labels, with input length inLen(n) \
    computable in unary polynomial time; points of {0, …, m − 1} are inLen(n)-bit words, read \
    root to leaf. The paper's adversaries are non-uniform PPT (Definition 3.1); here both the \
    generator assumption and the conclusion are uniform strict PPT. Adversaries are two-stage: \
    the first stage chooses the punctured point before the key is sampled, which covers every \
    point sequence computable from 1ⁿ in polynomial time and randomized choices, but not point \
    sequences that are not efficiently computable; the paper fixes the point. The key punctured \
    at that point is computationally indistinguishable from the point with inLen(n) independent \
    uniform n-bit co-path seeds. All labels, including the last co-path seed, are n bits; the \
    paper's shorter leaf labels follow by truncating the last seed, which is not stated here. A \
    point of the wrong length makes both experiments output false."
  review := .agentReviewed
  reviewNote := "Agent source check, not human review: reviewer-codex-edemaine-12291 \
    (2026-12-08, cslib-community/cslib-frontier#12291, comment 7500946547), an independent agent \
    that did not write the code, read Claim B.2 and its proof (ePrint 2025/300, Appendix B.1, \
    printed p. 29, PDF p. 32), Definition 3.1 and Section 3.2, and compared them with \
    PseudorandomGenerator.ggmCopathSecure, opening GGM.CopathSecure, both co-path games, \
    ggmPunctureWord, PuncturedKeyWord, GGM.child, TwoStage.IsPPT, PseudorandomGenerator and the \
    certified hop distinguisher. It found the statement to be Claim B.2 in the library's \
    selective, uniform strict-PPT model, accepting uniform adversaries, a point chosen before key \
    generation instead of a fixed one, rejection of malformed points in both experiments and \
    full-width leaf labels; the paper's shorter leaf labels follow by truncation, which it did \
    not check as a separate theorem."
