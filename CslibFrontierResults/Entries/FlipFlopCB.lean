/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.Extractor.FlipFlopCB

/-!
# Flip-flop and multi-bit advice correlation breaker (Chattopadhyay-Goyal-Li 2016)

Result registry entries accompanying `CslibFrontier.Probability.Extractor.FlipFlopCB`.
-/

open Cslib.Probability

register_result "cgl16-flip-flop-correlation-breaker" where
  title := "Information-theoretic single-bit flip-flop correlation breaker (CGL16 Lemma 6.8)"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ChattopadhyayGoyalLi2016,
      theorem := "Section 6.3, Algorithm 1 (`2laExt`) and Lemma 6.8",
      locator := "arXiv:1505.00107v1 \
        (SHA-256 bccca974ddb0367b5664cd35112a8cfa9030a49482011a0ff4bbb77a7e433825, \
        51 PDF pp., printed pp. 1-50): §6.3 printed pp. 28-30 / PDF pp. 29-31, \
        Alg. 1 printed p. 29 / PDF p. 30, Lemma 6.8 statement printed p. 28 / PDF p. 29 \
        and proof printed pp. 28-30 / PDF pp. 29-31" }
  ]
  theorems := [
    flipFlop_close_uniform
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:1505.00107v1 \
    (SHA-256 bccca974ddb0367b5664cd35112a8cfa) on 2027-01-02; \
    awaiting separate-context primary-source verification."
  scope := "Information-theoretic single-bit flip-flop primitive `flipFlop` (inspired by \
    Cohen 2015, FOCS 2015 / ECCC TR15-038), instantiated concretely with the `noncomputable` \
    GUV09 strong seeded extractor wrapper `guvTruncExt` and 2-round alternating extraction \
    `altExtR`. `flipFlop` is a `noncomputable` definition paired with the bit-for-bit executable \
    bit-list evaluator `flipFlopBits` (`flipFlopBits_eq`); polynomial-time Turing-machine / \
    Word-RAM explicitness is NOT proved here and remains open under #895 and #3041. Given \
    independent `(X, X')` and `((Y, Y'), (Q, Q'))` with `r` tampered copies, `b' j ≠ b`, GUV \
    seed-width bounds, and explicit linear min-entropy budgets on `X`, `Y`, and `Q` (with \
    deficiency `lam`), proves the unconditional joint statistical-distance bound \
    `(8 * 2 ^ lam + 41) * 2 ^ (-errBits)` against uniform jointly with all `r` tampered outputs \
    (whereas Lemma 6.8 in the paper states the conditional-fixing invariant with generic strong \
    extractors; the internal step `flipFlop_step` proves the conditional-state invariant used \
    for multi-bit iteration)."

register_result "cgl16-advice-correlation-breaker" where
  title := "Information-theoretic multi-bit advice correlation breaker (CGL16 Lemma 6.9)"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := ChattopadhyayGoyalLi2016,
      theorem := "Section 6.3, Algorithm 2 (`nmExt1`) and Lemma 6.9",
      locator := "arXiv:1505.00107v1 \
        (SHA-256 bccca974ddb0367b5664cd35112a8cfa9030a49482011a0ff4bbb77a7e433825, \
        51 PDF pp., printed pp. 1-50): §6.3 printed pp. 30-32 / PDF pp. 31-33, \
        Alg. 2 printed p. 31 / PDF p. 32, Lemma 6.9 statement printed pp. 30-31 / PDF pp. 31-32 \
        and proof (Claims 6.10-6.11) printed pp. 31-32 / PDF pp. 32-33" }
  ]
  theorems := [
    adviceCB_close_uniform
  ]
  corollaries := [
    adviceCB_extract_close_uniform
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:1505.00107v1 \
    (SHA-256 bccca974ddb0367b5664cd35112a8cfa) on 2027-01-02; \
    awaiting separate-context primary-source verification."
  scope := "Information-theoretic multi-bit advice correlation breaker `adviceCB` instantiated \
    with the `noncomputable` GUV09 strong seeded extractor wrapper `guvTruncExt` and `flipFlop`. \
    `adviceCB` is a `noncomputable` definition paired with the bit-for-bit executable bit-list \
    evaluator `adviceCBBits` (`adviceCBBits_eq`); polynomial-time Turing-machine / Word-RAM \
    explicitness is NOT proved here and remains open under #895 and #3041. Rather than setting \
    `q_1 = Slice(y, n_q)` directly as in line 1 of Algorithm 2, `adviceCB` initializes the state \
    via an initial weak-seed GUV extraction step at precision `defBound + errBits`, absorbing the \
    `2 ^ defBound` factor into `initSeedLen` and `reqMinEntX` to yield joint statistical distance \
    at most `(122 * advLen + 9) * 2 ^ (-errBits)` for any `r ≤ tamperBound` tampered copies with \
    `z' j ≠ z`, `reqMinEntX ≤ H_∞(X)`, and `inLenY - defBound ≤ H_∞(Y)` (with explicit \
    polylogarithmic parameter upper bounds `inLenY_le` and `reqMinEntX_le`). The corollary \
    `adviceCB_extract_close_uniform` applies any external strong `(kOut, εOut)`-extractor \
    `extOut` to `X` using a prefix of `adviceCB` as seed, achieving joint distance at most \
    `(122 * advLen + 10) * 2 ^ (-errBits) + εOut` against uniform jointly with `(Y, Y')` and all \
    `r` tampered outputs."
