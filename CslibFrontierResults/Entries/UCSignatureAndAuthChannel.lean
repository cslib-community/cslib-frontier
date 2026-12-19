/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize

/-!
# Collected results: computational UC signatures and authenticated channels in the pull-based model
-/

register_result "uc-auth-channel-over-fsig" where
  title := "Zero-error all-corruption computational UC authenticated channel over ideal signatures \
    in the pull-based strict-PPT UC model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.authChannel_emulatesOn_admissible,
    Cslib.Crypto.Protocols.UC.authChannelWitness,
    Cslib.Crypto.Protocols.UC.authChannelDummyWitness
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Realize.lean (#17931). Library \
    construction in this library's pull-based strict-PPT UC word model (background: Canetti2004 \
    Aug. 15, 2004 revision—section locator for authenticated channels not verified—and \
    Canetti2020); kept at .recorded pending independent review."
  scope := "Original local-model computational UC realization of (fauth D.msg).toProtocol by \
    compose (authChannelProtocol D) fsig.toProtocol under AuthChanDomains.Efficient D across all \
    four static corruption sets C ∈ {∅, {0}, {1}, {0, 1}} with zero distinguishing error and no \
    cryptographic hardness assumptions beyond ideal fsig and embedded key-registration \
    fauth D.key. authChannel_emulatesOn_admissible and authChannelWitness certify \
    Computational.EmulatesOn from authChannelSource control (imposing SteadyAdversaryAdmissible \
    on general adversaries A and no extra tester predicate beyond strict PPT on environments Z) \
    to uncapped authChannelTarget Q R with certified uniform strict-PPT simulator \
    compSim (authChannelSim D) A. Against dummyAdversary, authChannelDummyWitness certifies \
    authChannelSim D directly for every strict-PPT environment Z and strict-PPT auxiliary-input \
    sampler draw without SteadyAdversaryAdmissible. Stated in this library's two-party, \
    single-message, static, pull-based uniform strict-PPT UC word model (does not certify \
    HybridProtocol.IsPPT for authChannelProtocol D or fsig.IsPPT, and claims no equivalence to \
    ITM UC Canetti2020 or Canetti2004)."

register_result "uc-signature-realization-of-eufcma" where
  title := "EUF-CMA signature schemes realize ideal signatures in the pull-based strict-PPT UC \
    word model"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Canetti2004,
      theorem := "Sections 2.2 and 2.3, Theorem 2 (sufficiency direction; pull-based model \
        adaptation)",
      locator := "Cryptology ePrint Archive 2003/239, August 15, 2004 revision, §§2.2–2.3, \
        pp. 12–13" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.UC.sig_emulatesOn,
    Cslib.Crypto.Protocols.UC.sig_witness,
    Cslib.Crypto.Protocols.UC.sig_dummy_witness
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean (#9494) and \
    manual/sources.md#canetti04; library construction adapting the sufficiency direction of \
    Canetti2004 Theorem 2 to the pull-based profile-restricted Computational.EmulatesOn model \
    (ITM-model equivalence remains open); kept at .recorded pending independent review."
  scope := "Sufficiency direction adapting Canetti2004 (Aug. 15, 2004 revision, §§2.2–2.3, \
    Theorem 2) to this library's two-party, static-corruption, pull-based, uniform strict-PPT \
    Computational.EmulatesOn word model: for any WordSignatureScheme S satisfying S.EUFCMA \
    (unforgeability is the sole assumption on S), sigProtocol S computationally emulates \
    fsig.toProtocol from sigSource S ctl to sigTarget Q R with certified simulator \
    compSim (sigSim S) A (and sigSim S directly for dummyAdversary in sig_dummy_witness), using \
    the certified strict oracle-PPT forger sigCutForger. Deviations from Canetti2004's ITM model: \
    pull-based word-port execution; sigSource S ctl restricts tests to those carrying a polytime \
    AdversaryCap and ProtocolCap for absorbAdversary C A Z; and a corrupted signer (0 ∈ C) is \
    controlled only through its party inputs with the key pair sealed inside sigResource S."

register_result "uc-signature-eufcma-of-emulation" where
  title := "Computational UC emulation of ideal signatures implies EUF-CMA unforgeability in the \
    pull-based strict-PPT UC word model"
  topic := "cryptography"
  original := true
  sources := [
    { paper := Canetti2004,
      theorem := "Sections 2.2 and 2.3, Definition 1 and Theorem 2 (necessity direction, \
        unforgeability case (III); pull-based model adaptation)",
      locator := "Cryptology ePrint Archive 2003/239, August 15, 2004 revision, §§2.2–2.3, \
        pp. 12–13" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.UC.eufCma_of_emulatesOn
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.eval_exec_sigProtocol_sigForgerEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_fsig_sigForgerEnv
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Converse.lean (#9445) and \
    manual/sources.md#canetti04; adapts unforgeability case (III) of the necessity direction of \
    Canetti2004 Theorem 2 to the pull-based profile-restricted Computational.EmulatesOn model \
    (ITM-model equivalence remains open); kept at .recorded pending independent review."
  scope := "Necessity direction (unforgeability case (III)) adapting Canetti2004 (Aug. 15, 2004 \
    revision, §§2.2–2.3, Definition 1 and Theorem 2, pp. 12–13) to this library's pull-based, \
    profile-restricted, uniform strict-PPT Computational.EmulatesOn word model: if sigProtocol S \
    emulates fsig.toProtocol from sigSource S sigRealNetPort to sigTarget, then S satisfies \
    S.EUFCMA. Proved at C = ∅ with dummyAdversary and constant auxiliary-input sampler via the \
    certified strict-PPT environment sigForgerEnv (whose real execution equals S.eufCmaGame and \
    whose ideal execution is identically PMF.pure false against any simulator), discharging \
    AdversaryCap and ProtocolCap from S's polynomial length bounds alone. Completeness, \
    deterministic verification consistency, stateless signing, and uniform strict word-level PPT \
    are already supplied by WordSignatureScheme; no equivalence to ITM UC Canetti2020 is claimed."
