/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.InteractiveCoding.ConstAlphabetSim

/-!
# Collected results: Braverman-Rao constant-alphabet interactive coding

Registers `braverman-rao-const-alphabet-interactive-coding`, covering Braverman and Rao's Section 5
constant-alphabet `(1/4 - ε)`-resilient interactive coding theorem
(`exists_constAlphabet_interactiveCoding`) and its parametric block-simulation corollaries
(`constAlphabetBlockPJ_correct`, `constAlphabetBlockProtocol_correct`, `constAlphabetOverhead_le`),
recovering the reached leaf label `p.run x y` (with transcript recovery obtained by specializing
leaf labels to root-to-leaf paths) and bounding simulation rounds in structural tree depth
(`Protocol.depth`).

## References

* `CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
* `CslibFrontier.Computability.Communication.InteractiveCoding.ConstAlphabetSim` (Samuel
  Schlesinger).
* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014] (preprint ECCC TR10-166, SHA-256
  `22f874601ff4ab37d1d6947ea5c18cd26bfc77625e9f1faa9a30d1419c7a7060`, Section 1.1 p. 2 and
  Section 5 pp. 6-9).
* Historical background: [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017]
  and [L. J. Schulman][Schulman1993], [Schulman1996].
-/

register_result "braverman-rao-const-alphabet-interactive-coding" where
  title := "Braverman-Rao constant-alphabet (1/4 - ε)-resilient interactive coding"
  topic := "communication complexity"
  sources := [
    { paper := BravermanRao2014,
      theorem := "Theorem 1 and Section 5 (Lemmas 7-8 with stride-2 grandparent-offset repair)",
      locator := "Preprint (ECCC TR10-166), Section 1.1 p. 2 and Section 5 pp. 6-9" }
  ]
  theorems := [
    Cslib.Communication.InteractiveCoding.exists_constAlphabet_interactiveCoding
  ]
  corollaries := [
    Cslib.Communication.InteractiveCoding.constAlphabetBlockPJ_correct,
    Cslib.Communication.InteractiveCoding.constAlphabetBlockProtocol_correct,
    Cslib.Communication.InteractiveCoding.constAlphabetOverhead_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (0 human reviews) by \
    source-codex-edemaine-26140 (via @edemaine) on 2027-01-02 at \
    175cff18124caf4e0aa707a7ab680670ea46ea37 \
    (https://github.com/cslib-community/cslib-frontier/pull/26140#issuecomment-8305955757) \
    against BravermanRao2014 ECCC TR10-166 (SHA-256 \
    22f874601ff4ab37d1d6947ea5c18cd26bfc77625e9f1faa9a30d1419c7a7060), §1.1 Theorem 1 (p. 2) \
    and §5 (pp. 6-9)."
  scope := "Deterministic interactive coding over causal adversarial channels (ECCC TR10-166 \
    preprint, SHA-256 22f874601ff4ab37d1d6947ea5c18cd26bfc77625e9f1faa9a30d1419c7a7060, \
    Section 1.1 p. 2 and Section 5 pp. 6-9; historically crediting Schulman STOC 1993 / IEEE \
    TIT 1996 and Gelles 2017). Discloses six formal-setting differences and details: \
    (a) Idle-symbol typo fix: the (R, 00) carry-over typo in Section 5.1 (p. 7) is corrected \
    to the intended Section 5 pad symbol DelimSym.pad (∅ ∈ Γ = {<, 0, 1, >, ∅}, p. 6). \
    (b) Grandparent-offset repair in Lemmas 7 and 8 (p. 8, proved privately as \
    delim_lemma7_stall and delim_lemma8_stride2 driving constAlphabetBlockPJ_correct and \
    constAlphabetBlockProtocol_correct): the preprint writes t(k - 1) throughout, whereas \
    encoding a relative edge pointer back to the same party's grandparent edge requires \
    reaching back to the grandparent's completion time t(k - 2), including the early-\
    grandparent-transmission case where edge k finishes before r and contributes zero offset; \
    proved via a unified stride-2 parity-capped telescoping induction. \
    (c) Explicit quantitative constants (bound in structural depth): where the source states \
    asymptotic O_ε(1) alphabet size and O_ε(|π|) round length, Lean proves explicit universal \
    constants q ≤ 2 * 36 ^ (1 / (2 * ε)) + 2 and C ≤ (6 + 8 * Real.log (8 / ε)) / ε + 4 (via \
    constAlphabetOverhead_le) independent of structural depth p.depth and input/output types \
    X, Y, Z, giving a simulation of 2 * C * p.depth + C rounds (explicitly a bound in \
    structural depth; see (f)) resilient to \
    Nat.floor ((1 / 4 - ε) * (2 * C * p.depth + C)) corruptions. \
    (d) Parametric block generalization: constAlphabetBlockProtocol (and constAlphabetBlockPJ) \
    is parameterized over an arbitrary finite block index κ (TreeCode DelimSym (κ → γ)), and \
    exists_constAlphabet_interactiveCoding instantiates it at κ = Unit (unboxing Unit → Fin q \
    to Fin q) so the same constructed NoisyProtocol object is proved both resilient and \
    correct (recovering p.run x y at both parties; see (e)). \
    (e) Transcript vs. leaf label (output convention): preprint Section 1.1 and Theorem 1 \
    recover the transcript π(x, y), whereas Lean recovers p.run x y, the reached leaf's label \
    in Protocol X Y Z. Transcript recovery follows immediately by specializing leaf labels (Z) \
    to root-to-leaf paths (labeling each leaf with its transcript). \
    (f) Maximum actual communication |π| vs. structural depth p.depth: preprint Section 1.1 \
    and Theorem 1 measure |π| as the maximum communication over actual inputs (x, y), whereas \
    Lean measures rounds against structural tree depth p.depth, which may count branches \
    unreachable by any input pair (x, y). Accordingly, the linear round overhead \
    2 * C * p.depth + C is explicitly a bound in structural depth rather than reachable-input \
    communication |π|. \
    Tree codes and nearest-codeword decoding are non-constructive (no polynomial-time claim)."
