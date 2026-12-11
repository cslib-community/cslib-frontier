/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRG.BRRY

/-!
# Collected results: distributional BRRY PRG for regular ROBPs
-/

register_result "brry-regular-robp-prg" where
  title := "Distributional BRRY pseudorandom generator for regular read-once branching programs"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := BRRY2014,
      theorem := "Lemma 5 (regular-ROBP weight bound), Theorem 6, and Theorem 7 (distributional \
        PRG bound)",
      locator := "Author copy spaceNov16withHitting.pdf (UW, 15 pp., SHA-256 7fd8a0d8), Section 3 \
        Lemma 5 (pp. 6–7) and Section 4 Theorem 6 (pp. 8–9) and Theorem 7 (pp. 9–10)" }
  ]
  theorems := [
    Cslib.Crypto.PRG.BRRY.seedLen_brryParam_le,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular,
    Cslib.Crypto.PRG.BRRY.secure_brryGenerator_regular_of_brryParam
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against BRRY2014 official author PDF \
    https://homes.cs.washington.edu/~anuprao/pubs/spaceNov16withHitting.pdf (15 pp., SHA-256 \
    7fd8a0d8, §3 Lemma 5 pp. 6–7, §4 Thm. 6 pp. 8–9, Thm. 7 pp. 9–10; ECCC TR10-035 was \
    unreachable). Verified brryGenerator, brryParam, IsRegular, Generator.Secure, \
    seedLen_brryParam_le, secure_brryGenerator_regular, and \
    secure_brryGenerator_regular_of_brryParam."
  scope := "Constructs the computable recursive small-bias Cayley-step PRG brryGenerator of \
    Braverman–Rao–Raz–Yehudayoff using AGHP powering, bounds its seed length by \
    1 + k * (8 * d + 24 * ⌈log₂(w + 1)⌉ + 14 * ⌈log₂(k + 2)⌉ + 10) (seedLen_brryParam_le), and \
    proves its distributional security (Generator.Secure) at error (2 ^ d)⁻¹ against ordered \
    regular read-once branching programs of width w and length 2 ^ k (using \
    Regular.totalWeight_le_half_sq from BranchingProgram/Regular.lean for BRRY Lemma 5 in the \
    UW author copy / Lemma 4 in ECCC TR10-035). Scope is distributional PRG security only \
    (makes no claim about uniform logspace or MultiTapeTM evaluation complexity, matching \
    PRG/INW.lean)."
