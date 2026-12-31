/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.GGMOneMore.OMDL
import CslibFrontier.Crypto.Models.GGMOneMore.GapDH

/-!
# Collected results: adaptive helper-oracle OMDL and One-More Gap-DH lower bounds in the GGM
-/

register_result "ggm-onemore-omdl" where
  title := "Adaptive helper-oracle One-More Discrete Logarithm (OMDL) lower bound in the GGM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmdlGame_le_choose,
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmdlGame_le,
    Cslib.Crypto.Models.GGMOneMore.le_of_half_le_succProbability_ggmOmdlGame,
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmdlGame_omdlHelperGuessAdv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    extending the library's lazy-sampling symbolic-table Generic Group Model (GGM) over prime \
    order ZMod q (q prime) with arbitrary finite label sets S admitting an injective embedding \
    from ZMod q (Nonempty (Function.Embedding (ZMod q) S), i.e., card S >= q) and \
    randomized ProbOracleComp adversaries to adaptive discrete-logarithm helper oracle queries \
    (.dlog ell returning Function.partialInv L ell). In ggmOmdlGame k A, the adversary receives \
    L 1 and k uniform challenge handles L (x i), interleaves up to qG generic-group queries \
    (.label/.op) and up to qD <= k adaptive .dlog queries, and wins by outputting all k discrete \
    logs x. Proved via exact uniform disintegration over affine solution subspaces of learned \
    linear constraints: \
    succProbability_ggmOmdlGame_le_choose gives \
    C(3 * qG + qD + k + 1, 2) / q + 1 / q ^ (k - qD), with quadratic form \
    succProbability_ggmOmdlGame_le and half-advantage order bound \
    le_of_half_le_succProbability_ggmOmdlGame for qD < k, plus the closed sharpness witness \
    omdlHelperGuessAdv achieving exact probability 1 / q ^ (k - qD) with 0 group queries and qD \
    adaptive .dlog queries. Model boundaries: idealized generic-group query bound over prime q \
    only; does not establish hardness for concrete groups or composite q; challenge count k is \
    fixed upfront rather than drawn on an adaptive challenge-request channel."

register_result "ggm-onemore-gapdh" where
  title := "Adaptive helper-oracle One-More Gap Diffie-Hellman (OMGapDH) lower bound in the GGM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmGapDhGame_le_choose,
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmGapDhGame_le,
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmGapCdh_le_choose,
    Cslib.Crypto.Models.GGMOneMore.succProbability_ggmOmGapDhGame_omGapDhHelperGuessAdv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; no external theorem claimed) \
    extending the library's lazy-sampling symbolic-table Generic Group Model (GGM) over prime \
    order ZMod q (q prime) with arbitrary finite label sets S admitting an injective embedding \
    from ZMod q (Nonempty (Function.Embedding (ZMod q) S), i.e., card S >= q) and \
    randomized ProbOracleComp adversaries to adaptive full 3-element DDH queries \
    (.ddh ell1 ell2 ell3) and adaptive DH-evaluation helper queries (.dhEval ell returning \
    L (sk * beta) when ell = L beta). In ggmOmGapDhGame k qD A, the adversary receives \
    (L 1, L sk, fun i => L (x i)), interleaves up to qG group queries, qDDH DDH queries, and qD \
    adaptive .dhEval queries, and wins by outputting strictly more than qD claims with pairwise \
    distinct challenge indices and valid handles L (sk * x j). Proved via symbolic multivariate \
    polynomials in MvPolynomial (Option (Fin k)) (ZMod q), bilinear Y * X_i rank obstruction, and \
    Schwartz-Zippel: \
    succProbability_ggmOmGapDhGame_le_choose gives \
    (C(3 * qG + 3 * qDDH + 3 * qD + k + 3, 2) * (qD + 1) + 2 * qDDH * (qD + 1) + (qD + 2)) / q, \
    specializing to Gap-CDH (k = 1, qD = 0) with full DDH oracle \
    (succProbability_ggmGapCdh_le_choose), plus the closed non-vacuous witness \
    omGapDhHelperGuessAdv achieving exact probability (2 * q - 1) / q ^ 2 for every qD < k with \
    0 group queries, 0 DDH queries, and qD adaptive .dhEval queries. Model \
    boundaries: idealized generic-group query bound over prime q only; does not establish hardness \
    for concrete groups or composite q; challenge count k is fixed upfront rather than drawn on an \
    adaptive challenge-request channel."
