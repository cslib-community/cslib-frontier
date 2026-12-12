/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.BulletproofRange

/-!
# Collected results: Bulletproofs range proofs (completeness and perfect special HVZK)
-/

register_result "bulletproofs-range-proof" where
  title := "Bulletproofs range proof with the inner-product argument: perfect completeness and \
    exact-PMF special HVZK distribution equality"
  topic := "cryptography"
  sources := [
    { paper := BunzBootleBonehPoelstraWuilleMaxwell2018,
      theorem := "Corollary 2 (completeness and perfect SHVZK distribution equality)",
      locator := "Stanford author PDF (bulletproofs.pdf, June 20, 2018, SHA-256 f7b6c929): \
        Definition 12 (pp. 10–11), Definition 13 & §2.4 (p. 11), §4.1–4.2 (pp. 17–21) & \
        Corollary 2 (p. 20; m = 1 case of Theorem 3 p. 22, Appendix C pp. 41–43)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.BulletproofRange.verifies_prove,
    Cslib.Crypto.Protocols.BulletproofRange.realPMF_eq_simPMF
  ]
  corollaries := [
    Cslib.Crypto.PrimeOrderGroupFamily.realPMF_eq_simPMF_pedersenCommit
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Stanford author PDF bulletproofs.pdf (June 20, 2018, \
    https://web.stanford.edu/~buenz/pubs/bulletproofs.pdf, SHA-256 f7b6c929: Def. 12 pp. 10–11, \
    Def. 13 & §2.4 p. 11, §4.1–4.2 pp. 17–21 & Cor. 2 p. 20, §4.3 pp. 21–22 & Thm 3 p. 22, \
    App. C pp. 41–43). Opened Params, Coins, Challenges, Proof, prove, Verifies, SimCoins, \
    simulate, realPMF, simPMF, and realPMF_eq_simPMF_pedersenCommit. Multi-value aggregation \
    (Theorem 3, m > 1) is outside scope; IEEE S&P 2018 printed pagination not inspected."
  scope := "Interactive public-coin range proof for a Pedersen commitment V = v • g + γ • h to a \
    value v < 2 ^ n with n = 2 ^ k bits, over any field F and F-module G, with the verifier's \
    challenges (y, z, x, the scaling challenge w, and k halving challenges) given as data and \
    the vectors l(x), r(x) proved by the k-round inner-product argument of \
    Cslib.Crypto.Protocols.BulletproofIPA. Completeness holds for every value below 2 ^ n, \
    blinding, prover coins, and challenges. Special honest-verifier zero knowledge is proved as \
    exact PMF equality between honest proofs under uniform Coins and the simulator's output \
    under uniform SimCoins given V and the challenges, assuming c ↦ c • h is a bijection F ≃ G \
    (discharged for h ≠ 0 in a PrimeOrderGroupFamily); this omits Definition 12's PPT \
    simulator efficiency bound (word-level encodings and running time are outside this model). \
    Knowledge soundness (computational witness-extended emulation under the discrete-logarithm \
    assumption) is not registered and is tracked in #13446: the library proves only the \
    algebraic extraction step from a given transcript tree (Tree.extractIPA). The Fiat–Shamir \
    transform is not formalized. IEEE S&P 2018 printed pagination (pp. 315–334) remains \
    paywalled/unverified."
