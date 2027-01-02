/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.TreeCode.Basic
import CslibFrontier.Foundations.Data.Code.TreeCode.Existence
import CslibFrontier.Computability.Communication.InteractiveCoding.Impossibility

/-!
# Collected results: tree codes and 1/4 interactive coding impossibility

Registers the tree-code existence and adversarial impossibility landmark theorems from the tree
code and interactive coding library (companion simulation theorems are already registered in
`CslibFrontierResults.Entries.InteractiveCodingConstAlphabet` and
`CslibFrontierResults.Entries.InteractiveCodingBinaryBSC`):

* `schulman-tree-code-existence`: infinite constant-alphabet tree-code existence and relative
  suffix-distance characterization.
* `braverman-rao-binary-block-tree-code`: infinite binary block tree-code existence with block
  relative distance below `1/2` (Tychonoff compactness extension of Braverman-Rao Theorem 11).
* `braverman-rao-quarter-impossibility`: robustness forces fixed schedules (assuming at least one
  halting execution) and the tight `1/4` nonadaptive deterministic impossibility bound.

All entries carry `review := .recorded` pending an independent non-author 6-point primary-source
check (`policy/statements.md`).

## References

* `CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
* `CslibFrontier.Foundations.Data.Code.TreeCode.Basic`,
  `CslibFrontier.Foundations.Data.Code.TreeCode.Existence`, and
  `CslibFrontier.Computability.Communication.InteractiveCoding.Impossibility`
  (Samuel Schlesinger).
* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014] (UW author manuscript `interactivecoding.pdf`, 2010-12-27).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017]
  (author version v1.3, October 2019).
* [L. J. Schulman, *Deterministic Coding for Interactive Communication*][Schulman1993] and
  [*Coding for Interactive Communication*][Schulman1996] (credited historically; paywalled
  publisher PDFs not directly inspected).
-/

register_result "schulman-tree-code-existence" where
  title := "Existence of infinite constant-alphabet tree codes with relative distance below 1"
  topic := "coding theory"
  sources := [
    { paper := Gelles2017,
      theorem := "Definition 2.1, Definition 2.2, Lemma 2.1, and Theorem 2.2 (with \
        consecutive-residue difference-alphabet bound of at most 2d - 1)",
      locator := "Author v1.3 (Oct. 2019), Sections 2.1.1-2.1.2, printed pp. 8-11 \
        (PDF pp. 12-15)" },
    { paper := BravermanRao2014,
      theorem := "Theorem 3 (existence of constant-alphabet tree codes)",
      locator := "UW author manuscript (2010-12-27), Section 3, p. 3" }
  ]
  theorems := [
    Cslib.Code.TreeCode.exists_treeCode_constant_alphabet,
    Cslib.Code.TreeCode.exists_toeplitzTreeCode_hasDistance
  ]
  corollaries := [
    Cslib.Code.TreeCode.hasDistance_iff_relSuffixDist,
    Cslib.Code.TreeCode.not_exists_treeCode_hasDistance_one
  ]
  review := .recorded
  scope := "For any nonempty finite input alphabet α and relative distance δ ∈ [0, 1), proves \
    existence of an infinite-depth online tree code T : TreeCode α (Fin q) satisfying \
    T.HasDistance δ with constant output alphabet size q ≤ 2 * (4 * (2 * |α| - 1)) ^ \
    (1 / (1 - δ)) + 2 (independent of depth), realized by lower-triangular Toeplitz convolutional \
    codes over ZMod p chosen via Bertrand's postulate and Tychonoff compactness on ℕ → ZMod p. \
    Repairs the difference-alphabet count in Gelles v1.3 Theorem 2.2 (p. 10) from d = |α| to \
    at most 2d - 1 distinct pairwise differences for the chosen consecutive-residue embedding \
    of α into {0, ..., d - 1} ⊆ ZMod p (as proved in exists_inj_diff_card_le; arbitrary \
    prime-field embeddings can exceed 2d - 1 differences). Corollaries establish the relative \
    suffix-distance equivalence (Gelles Lemma 2.1) and the sharp δ = 1 finite-alphabet \
    impossibility over any nontrivial input alphabet. Non-constructive existence only (no \
    polynomial-time construction or decoding bound). Historically credits Schulman (STOC 1993 \
    / IEEE TIT 1996); paywalled publisher PDFs and published FnT TCS 2017 / IEEE TIT 2014 \
    typesettings were not directly inspected."

register_result "braverman-rao-binary-block-tree-code" where
  title := "Existence of infinite binary block tree codes with relative block distance below 1/2"
  topic := "coding theory"
  sources := [
    { paper := BravermanRao2014,
      theorem := "Theorem 11 (existence of finite-depth d-ary binary-alphabet tree codes of \
        depth n with block length p = O_{α, d}(1) independent of depth n)",
      locator := "UW author manuscript (2010-12-27), Section 7, p. 10" }
  ]
  theorems := [
    Cslib.Code.TreeCode.exists_binaryBlockTreeCode
  ]
  review := .recorded
  scope := "Braverman-Rao Theorem 11 (Section 7, p. 10) proves existence of finite-depth d-ary \
    binary-alphabet tree codes of depth n with block length p = O_{α, d}(1) independent of depth \
    n. Lean's Cslib.Code.TreeCode.exists_binaryBlockTreeCode is a Tychonoff compactness extension \
    (from which every finite-depth instance follows immediately by truncation): for any finite \
    input alphabet α and relative block distance δ ∈ [0, 1/2), it proves existence of a positive \
    constant block length b ≤ (Nat.clog 2 |α| + 1) * Real.log 2 / (Real.log 2 - \
    Real.binEntropy δ) + 1 (independent of depth) and an infinite-depth binary block tree code \
    T : TreeCode α (Fin b → Bool) satisfying T.HasBlockDistance δ, proved via block-matrix \
    Toeplitz convolutional counting over ZMod 2 \
    (exists_blockToeplitzTreeCode_hasBlockDistanceUpTo), binary Hamming-ball entropy volume \
    bounds, and Tychonoff compactness. Non-constructive existence only (no polynomial-time \
    construction or decoding bound). Published IEEE TIT 2014 / STOC 2011 typesettings were not \
    directly inspected."

register_result "braverman-rao-quarter-impossibility" where
  title := "Tight 1/4 adversarial impossibility for robust and fixed-schedule interactive \
    protocols"
  topic := "communication complexity"
  sources := [
    { paper := BravermanRao2014,
      theorem := "Claim 9 (robustness forces fixed length and speaker schedule) and Claim 10 \
        (1/4 impossibility for XOR)",
      locator := "UW author manuscript (2010-12-27), Section 6, pp. 9-10" },
    { paper := Gelles2017,
      theorem := "Definition 2.3, Lemma 2.11, and Theorem 2.12 (deterministic zero-error \
        specialization)",
      locator := "Author v1.3 (Oct. 2019), Section 2.3, printed p. 20 (PDF p. 24)" }
  ]
  theorems := [
    Cslib.Communication.InteractiveCoding.AdaptiveProtocol.robust_actions_invariant,
    Cslib.Communication.InteractiveCoding.AdaptiveProtocol.robust_haltsAt_of_exists,
    Cslib.Communication.InteractiveCoding.AdaptiveProtocol.toNoisyProtocol_run_eq,
    Cslib.Communication.InteractiveCoding.NoisyProtocol.not_resilientTo_of_depends_both,
    Cslib.Communication.InteractiveCoding.NoisyProtocol.not_resilientTo_quarter_xor,
    Cslib.Communication.InteractiveCoding.NoisyProtocol.not_resilientTo_quarter_id,
    Cslib.Communication.InteractiveCoding.AdaptiveProtocol.exists_withinBudget_ne_of_isRobust
  ]
  review := .recorded
  scope := "Deterministic zero-error model. Every robust adaptive protocol (AdaptiveProtocol \
    with compatible turn actions under all inputs and causal StreamChannels) has input- and \
    noise-independent turn actions prior to halting (robust_actions_invariant). Under the \
    explicit termination premise hHalt : G.HaltsAtOn ch₀ x₀ y₀ R (that at least one execution \
    halts at round R; an AdaptiveProtocol that never halts can satisfy IsRobust without halting \
    at any round R), every execution halts uniformly at round R (robust_haltsAt_of_exists) and G \
    compiles exactly to a fixed-schedule R-round NoisyProtocol (toNoisyProtocol_run_eq). For any \
    function depending on both inputs (specifically Boolean xor and nontrivial input exchange \
    Prod.mk), no R-round fixed-schedule NoisyProtocol (and, under hHalt : G.HaltsAtOn ch₀ x₀ y₀ R, \
    no robust adaptive protocol via exists_withinBudget_ne_of_isRobust) over any alphabet σ \
    tolerates (R + 2) / 4 causal adversarial corruptions (at most ⌈R / 4⌉ = (R + 3) / 4 for all \
    R : ℕ). The randomized plain-model impossibility of Gelles Theorem 2.12 (ruling out success \
    probability > 1/2, i.e., failure probability ≥ 1/2) and non-robust adaptive protocols remain \
    open. Published IEEE TIT 2014 / STOC 2011 / FnT TCS 2017 typesettings were not directly \
    inspected."
