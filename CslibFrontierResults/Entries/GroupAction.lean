/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.GroupAction.Basic
import CslibFrontier.Crypto.Computational.GroupAction.CSIDH
import CslibFrontier.Crypto.Computational.GroupAction.Identification

/-!
# Collected results: Hard homogeneous spaces, CSIDH key exchange, and CSI-FiSh identification
-/

register_result "group-action-hardness-hierarchy" where
  title := "Hardness hierarchy GADDH ⇒ GACDH ⇒ Vectorization for effective group actions"
  topic := "cryptography"
  sources := [
    { paper := Zhandry2025,
      theorem := "Section 2.3 (Assumptions 2.4–2.6: DLog / Vectorization, CDH / Parallelization, \
        DDH for abelian group actions)",
      locator := "arXiv:2307.12120v5 (TheoretiCS 4, Art. 18, 2025, 62 pp., SHA-256 58fa0053), \
        Section 2.3, pp. 16–18" },
    { paper := Smith2018,
      theorem := "Section 9 (Definitions 4–5) and Section 11 (parallelization-to-vectorization \
        reduction)",
      locator := "arXiv:1809.04803v3 (40 pp., SHA-256 45be027b), Sections 8–11, pp. 14–18" },
    { paper := DAlconzo2022,
      theorem := "Section 1.1 (Definitions 1–3: regular and effective group actions, one-wayness) \
        and Section 2.1 (Definition 12: GAIP)",
      locator := "arXiv:2202.13810v1 (14 pp., SHA-256 8f2835f9), Sections 1.1 and 2.1, \
        pp. 2–4 and 7" },
    { paper := CastryckHoubenVercauterenWesolowski2022,
      theorem := "Section 1 (classical group-action DDH problem)",
      locator := "arXiv:2210.01160v1 (18 pp., SHA-256 9b3a7266), Section 1, pp. 1–2" }
  ]
  theorems := [
    Cslib.Crypto.GroupActionFamily.GACDH.vectorization,
    Cslib.Crypto.GroupActionFamily.GADDH.gaCDH,
    Cslib.Crypto.GroupActionFamily.GADDH.vectorization
  ]
  scope := "Over any GroupActionFamily (effective regular commutative group action with \
    polynomial-time group arithmetic, action evaluation, and near-uniform fair-coin sampling) \
    and arbitrary parameter distribution setup : ℕ → PMF F.Desc against classical uniform \
    strict-PPT adversaries (IsPPTOn) outputting typed elements in F.Group d or F.Elem d \
    (certified via F.encGroup d / F.encElem d). Proves unconditional uniform strict-PPT \
    reduction GACDH ⇒ Vectorization, and proves GADDH ⇒ GACDH ⇒ Vectorization whenever every \
    supported group at parameter n has order at least m n > 0 with 1 / m n negligible."

register_result "csidh-key-exchange-eav-security" where
  title := "Passive eavesdropper security of commutative group-action (CSIDH) key exchange \
    under GA-DDH"
  topic := "cryptography"
  sources := [
    { paper := Smith2018,
      theorem := "Section 10 (Algorithms 7–8: HHS Diffie–Hellman) and Section 14 (CSIDH)",
      locator := "arXiv:1809.04803v3 (40 pp., SHA-256 45be027b), Sections 10 and 14, \
        pp. 16 and 26–28" },
    { paper := Zhandry2025,
      theorem := "Section 2.3 (Assumption 2.6: abelian group-action DDH)",
      locator := "arXiv:2307.12120v5 (62 pp., SHA-256 58fa0053), Section 2.3, p. 18" },
    { paper := BonehShoup2023,
      theorem := "Section 10.1 (session-key indistinguishability remark) and Section 10.4.1 \
        (Figure 10.2: Diffie–Hellman key exchange)",
      locator := "Version 0.6, Jan. 2023 (1130 PDF pp., SHA-256 67bc4507), Section 10.1, \
        printed p. 400, and Section 10.4.1, printed pp. 407–408" }
  ]
  theorems := [
    Cslib.Crypto.GroupActionFamily.GADDH.csidhKeyExchangeProb_eavSecure
  ]
  scope := "Instantiates Cslib.Crypto.KeyExchange for commutative group-action key exchange over \
    any GroupActionFamily and arbitrary setup : ℕ → PMF F.Desc. Proves exact correctness and \
    KeyExchange.EavSecure under F.GADDH setup for the uniform strict-PPT fair-coin protocol \
    (csidhKeyExchangeProb, charging 4 * F.sampleErr n for near-uniform sampling via \
    sampleGroup). Accompanied by an active MITM attack witness (csidhMitmExecution), \
    broken-scheme eavesdropping attacks (leaking-secret CSIDH and zmodTranslationFamily on \
    csidhKeyExchangeProb), and a constant-false < 1 non-vacuity witness."

register_result "group-action-sigma-identification-security" where
  title := "Direct and eavesdropping impersonation security of parallel group-action (CSI-FiSh) \
    Sigma identification under Vectorization"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Section 19.4 (Definitions 19.3–19.5), Section 19.6 (Theorems 19.14–19.15), \
        and Exercise 19.6 (parallel repetition of Sigma protocols)",
      locator := "Version 0.6, Jan. 2023 (1130 PDF pp., SHA-256 67bc4507), Section 19.4 \
        (printed pp. 772–774), Section 19.6 (printed pp. 783–784), and Exercise 19.6 \
        (printed p. 810)" },
    { paper := Zhandry2025,
      theorem := "Section 2.3 (Assumption 2.4: abelian group-action DLog / Vectorization)",
      locator := "arXiv:2307.12120v5 (62 pp., SHA-256 58fa0053), Section 2.3, p. 18" },
    { paper := DAlconzo2022,
      theorem := "Section 1.1.2 (Definition 3: one-way group action) and Section 2.1 \
        (Definition 12: GAIP)",
      locator := "arXiv:2202.13810v1 (14 pp., SHA-256 8f2835f9), Sections 1.1.2 and 2.1, \
        pp. 4 and 7" }
  ]
  theorems := [
    Cslib.Crypto.GroupActionFamily.Vectorization.csifishDirectProb_secure,
    Cslib.Crypto.GroupActionFamily.Vectorization.csifishEavesdropProb_secure
  ]
  scope := "Instantiates Cslib.Crypto.Protocols.SigmaProtocol for binary, multi-key N-challenge, \
    and k-fold parallel group-action identification over HardHomogeneousSpace and \
    GroupActionFamily. Adversaries output typed commitments in List (F.Elem d) and typed \
    responses in List (F.Group d) certified via encCSIFiShCommitOutput / encList (F.encGroup d). \
    For any unary polynomial-time challenge length k with negligible 1 / 2 ^ k n and any unary \
    polynomial-time eavesdropping query count Q, proves negligible success probability for every \
    uniform strict-PPT direct impersonator and eavesdropper in the fair-coin games \
    (csifishDirectProbGame, csifishEavesdropProbGame) under F.Vectorization setup, with \
    explicit strict-PPT rewinding and simulation reductions. Accompanied by single-round (1/2), \
    k-round (1/2^k < 1), reused-commitment (prob 1), zmodTranslationFamily PPT prob-1, and \
    empty-commitment PPT prob-0 (< 1) attack and non-vacuity witnesses."
