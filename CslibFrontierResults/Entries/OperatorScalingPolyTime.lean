/-
Copyright (c) 2027 Swarat Chaudhuri, Alexey Cherepanov, Karn Seth,
  Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Alexey Cherepanov, Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingPolyTime

/-!
# Operator scaling: deterministic polynomial-time Algorithm `G'`, `SINGULAR`, and `nc_rank`

Registers the cited GGOW deterministic polynomial-time headline results in
`OperatorScalingPolyTime.lean` (`ggow-noncommutative-rank-in-p`, `review := .recorded`), disjoint
from `OperatorScaling.lean`, `OperatorScalingDecision.lean`, and `NoncommutativeRankBlowUp.lean`,
together with a separate independent-formulation entry
(`noncomm-int-formula-matrix-finite-eval-full-rank-in-p`, `original := true`,
`review := .recorded`) for the finite matrix-evaluation full-rank decision problem on square
integer division-free formula matrices inspired by GGOW Appendix A.2 (pp. 59-61).

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Found. Comput. Math. 20(2):223-290, 2020
  (arXiv:1511.03730v4, SHA-256 `f840d941bc2a1e3fdda124c784eca6a70d8f6a32ef5ae678e486a0c3c5d6ea20`).
* [M. Fortin and C. Reutenauer, *Commutative/noncommutative rank of linear matrices and subspaces
  of matrices of low rank*][FortinReutenauer2004], Sem. Lothar. Combin. 52:B52f, 2004.
* Registers declarations read-only from `https://github.com/cslib-community/cslib-frontier` at
  commit `6ab053a743d1c016aea1cea3ee4a809e0f954bd9` (Apache-2.0) and
  `OperatorScalingPolyTime.lean` (Swarat Chaudhuri, Alexey Cherepanov, Karn Seth,
  Samuel Schlesinger).
-/

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-noncommutative-rank-in-p" where
  title := "Deterministic polynomial-time algorithms for SINGULAR, noncommutative rank, factor-2 \
    commutative rank approximation, and NoncommSDIT"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Theorem 1.1, Theorem 1.18, Theorem 1.20, Corollary 1.21, and Section 4.2 \
        Algorithm 2 (G')",
      locator := "arXiv:1511.03730v4, pp. 3-4, 10, 40-42" }
  ]
  theorems := [
    algGPrimeTable_eq_true_iff,
    algGPrimeTable_computableInPolyTime,
    noncommFullRank_mem_P,
    noncommSingular_mem_P,
    ncRankCompute_eq_ncRank,
    ncRankCompute_computableInPolyTime,
    commRankApprox_computableInPolyTime,
    noncommSDIT_mem_P
  ]
  corollaries := [
    algGPrimeTable_eq_algGPrimeDecide,
    length_enc_truncSeqU_le,
    isFullNCRank_barKrausTuple_iff,
    maxRank_le_ncRankCompute,
    ncRankCompute_le_two_mul_maxRank,
    mem_noncommSDIT_of_mem_SDIT
  ]
  review := .recorded
  scope := "Certifies multi-tape Turing machine ComputableInPolyTime and Complexity.P membership \
    over ℚ/ℤ for executable RatTable Algorithm G' (algGPrimeTable), SINGULAR (Theorem 1.1), exact \
    nc_rank via barKrausTuple (Theorem 1.18, using Appendix A.3 Lemma A.5), factor-2 commutative \
    maxRank approximation (Corollary 1.21 via Fortin-Reutenauer / GGOW Theorem 1.20), and \
    noncommutative Edmonds' problem NoncommSDIT on SymbolicLinearMatrix. Encodings use unary \
    matrix dimensions and binary integer entries (encIntMatrixTuple, encUnary, \
    encSymbolicLinearMatrix). Pinned to arXiv:1511.03730v4 (SHA-256 \
    f840d941bc2a1e3fdda124c784eca6a70d8f6a32ef5ae678e486a0c3c5d6ea20); FortinReutenauer2004 text \
    and paywalled FoCM 2020 were not directly inspected. Complex or non-integer entries are \
    outside scope; the finite matrix-evaluation decision theorem for square integer division-free \
    formula matrices is registered separately as an independent formulation in \
    noncomm-int-formula-matrix-finite-eval-full-rank-in-p."

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "noncomm-int-formula-matrix-finite-eval-full-rank-in-p" where
  title := "Deterministic polynomial-time finite matrix-evaluation full-rank decision for square \
    integer division-free noncommutative formula matrices"
  topic := "algebraic complexity"
  original := true
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := "Appendix A.2 and Theorem A.4 (motivating background; exact free-skew-field rank \
        of rectangular matrices of noncommutative polynomials over ℚ is not proved here)",
      locator := "arXiv:1511.03730v4, pp. 59-61" }
  ]
  theorems := [
    noncommFormulaMatrixFullRank_mem_P
  ]
  corollaries := [
    algGPrimeTable_higmanLinearize_eq_true_iff,
    evalZ_eq_zero_of_noncommPolynomial_eq_zero,
    not_mem_noncommFormulaMatrixFullRank_of_row_noncommPolynomial_eq_zero,
    not_mem_noncommFormulaMatrixFullRank_single_of_noncommPolynomial_eq_zero
  ]
  review := .recorded
  scope := "Finite-evaluation polynomial-time decision result for square integer division-free \
    noncommutative formula matrices inspired by GGOW Appendix A.2 (with Theorem A.4 as motivating \
    background; does not claim GGOW Theorem A.4 coverage). Decides NoncommFormulaMatrixFullRank \
    in Complexity.P encSquareIntFormulaMatrix by composing HigmanPolyTime.higmanLinearize with \
    algGPrimeTable: a square integer division-free formula matrix M is accepted iff \
    evalFormulaMatrix M.entries X has nonzero determinant over ℚ for some finite blow-up size \
    d > 0 and matrix tuple X : Fin M.numVars → M_d(ℚ), proved via the finite-evaluation Higman \
    bridge (exists_det_higmanLinearize_toMatrices_ne_zero_iff) and BlowUpRegularity, together \
    with one-direction vanishing noncommPolynomial singularity corollaries. Encodes dim, numVars, \
    and RPN token kinds/variable indices in unary (encUnary) and integer constants in binary \
    (encIntBin). Three explicit differences from GGOW Appendix A.2, Lemma A.3, Algorithm 5, and \
    Theorem A.4 (arXiv:1511.03730v4, pp. 59-61, SHA-256 \
    f840d941bc2a1e3fdda124c784eca6a70d8f6a32ef5ae678e486a0c3c5d6ea20; paywalled FoCM 2020 not \
    directly inspected): (1) square shape rather than rectangular matrices, (2) integer \
    coefficients rather than rational coefficients over ℚ, and (3) finite rational \
    matrix-evaluation full-rank decision rather than computing exact rank over Cohn's universal \
    free skew field (the free-skew-field rank correspondence is outside scope). Appendix A.2 and \
    Theorem A.4 already use division-free formulas for noncommutative polynomials over ℚ (via \
    Appendix A.1, Definition A.1 (p. 57) and Proposition A.2 (p. 58)), whereas the paper's \
    rational-expression identity test with division is Corollary 1.10 (p. 8)."
