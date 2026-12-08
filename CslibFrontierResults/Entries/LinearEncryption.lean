/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LinearEncryption.Security

/-!
# Collected results: IND-CPA security of Boneh–Boyen–Shacham (2004) Linear Encryption under DLIN
-/

register_result "bbs04-linear-encryption-ind-cpa" where
  title := "Boneh–Boyen–Shacham Linear Encryption is IND-CPA secure under DLIN"
  topic := "cryptography"
  sources := [
    { paper := BonehBoyenShacham2004,
      theorem := "Section 3.2.1 (Linear Encryption semantic security under Decision Linear)",
      locator := "Section 3.2, Definition 3.2 and Section 3.2.1, pp. 3–4 (authors' copy)" }
  ]
  theorems := [
    Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb,
    Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb,
    Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb,
    Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb,
    Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le
  ]
  scope := "Over a PrimeOrderGroupFamily F with a deterministic group schedule d : ℕ → F.Desc \
    (arbitrary setup PMF.pure (d n) in DLIN, matching PrimeOrderGroupFamily.DDH; multi-bit \
    WordINDCPA and WordINDCPAOracle also require ComputableInPolyTime d encUnary F.encDesc). Key \
    generation linearKeyGenProb samples exponents x, y, z via sampleExp and sets (u, v, h) = \
    ((y*z)•g, (x*z)•g, (x*y*z)•g) to avoid modular inversion while keeping 100% support decryption \
    correctness; encryption linearEncryptGroupProb samples a, b via sampleExp and outputs \
    (a•u, b•v, m + (a + b)•h). Adversaries are uniform strict PPT machines (IsPPT / IsOraclePPT). \
    advantage_cpa_dlin_le bounds the two-world IND-CPA advantage by the sum of two DLIN \
    advantages of the explicit strict-PPT distinguisher cpaToDLINDistinguisher plus 10 / 2 ^ n + \
    7 / F.order (d n); DLIN.indcpaOn_linearEncryptGroupProb concludes negligible advantage from \
    DLIN F (fun n => PMF.pure (d n)) (using DLIN.negligible_inv_order_pure to discharge 1 / q). \
    The DLIN random game samples c • h rather than uniform η ∈ G (differing by at most 1 / q when \
    h = 0), and the two-world advantage is twice the hidden-bit bias."
