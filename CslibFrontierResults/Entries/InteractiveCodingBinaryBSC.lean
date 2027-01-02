/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.InteractiveCoding.BinarySim
import CslibFrontier.Computability.Communication.InteractiveCoding.StochasticBSC

/-!
# Collected results: binary-alphabet and stochastic BSC/q-ary interactive coding

Registers `braverman-rao-binary-interactive-coding` (Braverman and Rao's binary-alphabet
`(1/8 - ε)`-resilient interactive coding theorem `exists_binary_interactiveCoding` and its
unrolled-block resilience corollary `binaryBlockProtocol_resilientTo`) and
`schulman-stochastic-bsc-interactive-coding` (Schulman's constant-rate stochastic BSC_p
interactive coding theorems `exists_bsc_interactiveCoding` and
`exists_bsc_interactiveCoding_le_delta` for `0 ≤ p < 1/2`, together with the direct BSC_p
(`p < 1/8`) and `q`-ary symmetric channel (`p < 1/4`) corollaries
`exists_bsc_interactiveCoding_lt_eighth`, `exists_qary_interactiveCoding`,
`NoisyProtocol.bscError_le_exp_of_resilientTo`, `NoisyProtocol.qaryError_le_exp_of_resilientTo`,
and `NoisyProtocol.bscError_unrollBlocks_mapAlphabet_le`).

Both entries recover the reached leaf label `p.run x y` (with transcript recovery obtained by
specializing leaf labels to root-to-leaf paths) and bound simulation rounds in structural tree
depth (`Protocol.depth`).

## References

* `CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
* `CslibFrontier.Computability.Communication.InteractiveCoding.BinarySim` and
  `CslibFrontier.Computability.Communication.InteractiveCoding.StochasticBSC` (Samuel
  Schlesinger).
* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014] (author preprint interactivecoding.pdf, SHA-256
  `21310032f80f09e586c5ee3fbd1726bf597d865f7eb28be70376fdf8c5a9468a`, Section 1.1 p. 2,
  Section 5 pp. 6-9, and Section 7 p. 10).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017] (author version v1.3,
  October 2019, SHA-256 `7ef99143c56476e38a0e0192dc615ba7d44c283155d2ea082916c0531dcc7492`,
  Section 1.4 p. 4, Section 2.1.3 Remark 2.1 p. 16, and Appendix B Tables B.1-B.2 pp. 96-97).
* Historical background: [L. J. Schulman][Schulman1992], [Schulman1993], [Schulman1996].
-/

register_result "braverman-rao-binary-interactive-coding" where
  title := "Braverman-Rao binary-alphabet (1/8 - ε)-resilient interactive coding"
  topic := "communication complexity"
  sources := [
    { paper := BravermanRao2014,
      theorem := "Theorem 2 (via Section 7, Theorem 11 binary block tree codes)",
      locator := "Author preprint (interactivecoding.pdf), Section 1.1 p. 2 and Section 7 p. 10" },
    { paper := Gelles2017,
      theorem := "Section 2.1.3, Remark 2.1 and Appendix B, Table B.2 (binary 1/8 - ε scheme)",
      locator := "Author version v1.3 (October 2019), p. 16 and p. 97" }
  ]
  theorems := [
    Cslib.Communication.InteractiveCoding.exists_binary_interactiveCoding
  ]
  corollaries := [
    Cslib.Communication.InteractiveCoding.binaryBlockProtocol_resilientTo
  ]
  review := .recorded
  scope := "Deterministic binary-alphabet interactive coding over causal adversarial channels \
    (author preprint interactivecoding.pdf, SHA-256 \
    21310032f80f09e586c5ee3fbd1726bf597d865f7eb28be70376fdf8c5a9468a, Section 1.1 p. 2 and \
    Section 7 p. 10; Gelles v1.3 SHA-256 \
    7ef99143c56476e38a0e0192dc615ba7d44c283155d2ea082916c0531dcc7492, Remark 2.1 p. 16 and \
    Table B.2 p. 97; IEEE TIT 2014 / STOC 2011 published pagination was not directly inspected). \
    Discloses five formal-setting details matching InteractiveCodingConstAlphabet: \
    (a) Explicit quantitative constant (bound in structural depth): where the source states \
    asymptotic O_ε(|π|) binary rounds, Lean proves an explicit universal constant \
    C ≤ ((6 + 8 * Real.log (4 / ε)) / ε + 8) * \
    (4 * Real.log 2 / (Real.log 2 - Real.binEntropy (1 / 2 - 2 * ε)) + 1) independent of \
    structural depth p.depth and input/output types X, Y, Z, giving a binary NoisyProtocol of \
    C * (p.depth + 1) rounds resilient to Nat.floor ((1 / 8 - ε) * (C * (p.depth + 1))) \
    adversarial bit flips. \
    (b) Parametric unrolling construction: proved by unrolling constAlphabetBlockProtocol_correct \
    (via NoisyProtocol.unrollBlocks and CausalChannel.foldBlocks) over an infinite binary block \
    tree code from exists_binaryBlockTreeCode (Braverman-Rao Theorem 11) at δ = 1/2 - 2ε and \
    η = 4ε, inheriting the Section 5 DelimSym.pad fix and stride-2 grandparent-offset repair from \
    ConstAlphabetSim. \
    (c) Transcript vs. leaf label (output convention): BravermanRao2014 Section 1.1 and Theorem 2 \
    recover the transcript π(x, y), whereas Lean recovers p.run x y, the reached leaf's label in \
    Protocol X Y Z. Transcript recovery follows immediately by specializing leaf labels (Z) to \
    root-to-leaf paths (labeling each leaf with its transcript). \
    (d) Maximum actual communication |π| vs. structural depth p.depth: BravermanRao2014 \
    Section 1.1 and Theorem 2 measure |π| as the maximum communication over actual inputs (x, y), \
    whereas Lean measures rounds against structural tree depth p.depth, which may count branches \
    unreachable by any input pair (x, y). Accordingly, the linear bit overhead C * (p.depth + 1) \
    is explicitly a bound in structural depth rather than reachable-input communication |π|. \
    (e) Non-constructive components: binary block tree codes and nearest-codeword decoding are \
    non-constructive (no polynomial-time claim)."

register_result "schulman-stochastic-bsc-interactive-coding" where
  title := "Schulman stochastic BSC_p and q-ary symmetric channel interactive coding"
  topic := "communication complexity"
  sources := [
    { paper := Gelles2017,
      theorem := "Section 1.4 (BSC_ε channel) and Appendix B, Table B.1 ([Sch96] constant-rate \
        exponentially reliable coding over BSC_ε)",
      locator := "Author version v1.3 (October 2019), Section 1.4 p. 4 and Table B.1 p. 96" },
    { paper := BravermanRao2014,
      theorem := "Theorems 1 and 2 (adversarial outer codes composed with memoryless BSC_p and \
        q-ary symmetric channel tails)",
      locator := "Author preprint (interactivecoding.pdf), Section 1.1 p. 2, Section 5 pp. 6-9, \
        and Section 7 p. 10" }
  ]
  theorems := [
    Cslib.Communication.InteractiveCoding.exists_bsc_interactiveCoding,
    Cslib.Communication.InteractiveCoding.exists_bsc_interactiveCoding_le_delta
  ]
  corollaries := [
    Cslib.Communication.InteractiveCoding.exists_bsc_interactiveCoding_lt_eighth,
    Cslib.Communication.InteractiveCoding.exists_qary_interactiveCoding,
    Cslib.Communication.InteractiveCoding.NoisyProtocol.bscError_le_exp_of_resilientTo,
    Cslib.Communication.InteractiveCoding.NoisyProtocol.qaryError_le_exp_of_resilientTo,
    Cslib.Communication.InteractiveCoding.NoisyProtocol.bscError_unrollBlocks_mapAlphabet_le
  ]
  review := .recorded
  scope := "Stochastic interactive coding over memoryless binary symmetric channels BSC_p \
    (bscNoise, 0 ≤ p < 1/2) and q-ary symmetric channels (qaryNoise on ZMod q, 0 ≤ p < 1/4). \
    Historically credits L. J. Schulman (FOCS 1992 [Schulman1992], STOC 1993 [Schulman1993], \
    IEEE TIT 1996 [Schulman1996]), whose paywalled IEEE/ACM publisher texts (and image-only \
    FOCS 1992 scan) were not directly inspected; primary source locators cite firsthand-verified \
    Gelles2017 v1.3 (SHA-256 7ef99143c56476e38a0e0192dc615ba7d44c283155d2ea082916c0531dcc7492, \
    Section 1.4 p. 4 and Table B.1 p. 96) and BravermanRao2014 author preprint \
    interactivecoding.pdf (SHA-256 \
    21310032f80f09e586c5ee3fbd1726bf597d865f7eb28be70376fdf8c5a9468a, pp. 2, 6-10). Discloses \
    four formal-setting details matching InteractiveCodingConstAlphabet: \
    (a) Proof route and quantitative bounds: exists_bsc_interactiveCoding concatenates \
    Braverman-Rao Theorem 1 (exists_constAlphabet_interactiveCoding at ε = 1/8) with an \
    odd-length binary repetition inner code (exists_repBlockCode_bscNoise_le, decoded \
    coordinatewise by Cslib.strictMajority, block error ≤ 1/16 via Hoeffding plus union bound) \
    and applies multiplicative Chernoff (pi_sum_ge_one_add_mul_of_le_one) over independent block \
    errors, yielding universal constants C > 0 and c > 0 (independent of depth and input/output \
    types) with C * (2 * P₀.depth + 1) binary rounds and failure probability \
    ≤ exp (-c * (C * (2 * P₀.depth + 1))); exists_bsc_interactiveCoding_le_delta pads depth to \
    achieve arbitrary target failure probability ≤ δ in C₁ * (2 * P₀.depth + 2 * C₂ + 1) bits. \
    Direct adversarial-to-stochastic bridges also yield exists_bsc_interactiveCoding_lt_eighth \
    (0 ≤ p < 1/8) and exists_qary_interactiveCoding (0 ≤ p < 1/4, ZMod q with 2 ≤ q). \
    (b) Transcript vs. leaf label (output convention): bscError and qaryError measure the \
    probability that either party fails to output the reached leaf label P₀.run x y in \
    Protocol X Y Z, whereas source statements recover the transcript π(x, y); transcript recovery \
    follows immediately by specializing leaf labels (Z) to root-to-leaf paths. \
    (c) Maximum actual communication |π| vs. structural depth P₀.depth: simulation round counts \
    are explicitly bounds in structural tree depth P₀.depth (which may count branches unreachable \
    by any input pair (x, y)) rather than reachable-input communication |π|. \
    (d) Non-constructive outer codes: outer tree codes and nearest-codeword decoding are \
    non-constructive (no polynomial-time claim)."
