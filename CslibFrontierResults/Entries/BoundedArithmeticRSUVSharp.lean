/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Logics.BoundedArithmetic.RSUV.SharpModel
import CslibFrontier.Logics.BoundedArithmetic.RSUV.FlatTranslation

/-!
# Collected results: sharp RSUV model `2-BASIC` verification and flat syntactic translation
-/

register_result "rsuv-sharp-two-basic" where
  title := "Sharp two-sorted interpretation M^# of an S^1_2 model satisfies 2-BASIC"
  topic := "proof complexity"
  sources := [
    { paper := CookNguyen2010,
      theorem := "§8H.2 Definition 8.108 and §8H.5 Exercise 8.126",
      locator := "Sept. 3, 2008 draft, §8H.2 printed p. 246 (PDF p. 255) and \
        §8H.5 printed p. 253 (PDF p. 262)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedTwoBasic_toL2Interp,
    Cslib.Logic.BoundedArithmetic.RSUV.bitM_lt_len,
    Cslib.Logic.BoundedArithmetic.RSUV.bitM_of_succ_eq_len
  ]
  corollaries := [
    Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2_strLt_iff,
    Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2_strLe_iff,
    Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2_isStrSucc_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    source-codex-edemaine-25972 (via @edemaine) on 2027-01-02 at \
    ab9d19619d0434dd8d5f565e2e2675124eb9c089 \
    (https://github.com/cslib-community/cslib-frontier/pull/25972#issuecomment-8301973178; \
    landed unchanged in commit bdfeb53107f1) against CookNguyen2010 Sept. 3, 2008 draft \
    (SHA-256 ae0be978ea5f64bf541c42ba985454c7b459a003996379fccb61e2ed8313e2c4): Figure 2 \
    (printed p. 92), §8H.2 Definition 8.108 (printed p. 246), and §8H.5 Exercise 8.126 \
    (printed p. 253)."
  scope := "For every single-sorted L_{S_2}-structure M modeling S^1_2, toTwoSortedTwoBasic M \
    constructs a TwoBasicModel whose underlying L^2_A-interpretation is toTwoSortedL2 M (witnessed \
    by toTwoSortedTwoBasic_toL2Interp), with number sort Log M = {x | ∃ y, x = |y|}, string sort \
    M, length |X|, and bit predicate bitM X y, verifying all 15 2-BASIC axioms (B1-B12, L1, L2, \
    and SE; bitM_lt_len and bitM_of_succ_eq_len independently state L1 over BASIC and L2 over \
    S^1_2). The corollaries show that binary string order and successor in M^# coincide with <, ≤, \
    and S in M. Cook and Nguyen state Exercise 8.126 syntactically as S^1_2(BIT) ⊢ (2-BASIC)^b \
    (equivalent via Exercise 8.118(b)); here 2-BASIC is verified semantically directly in M^# \
    without extending L_{S_2} by a primitive BIT symbol. Covers only the 2-BASIC base of the \
    sharp-model direction M ↦ M^#; the flat-model direction N ↦ N^b, the sharp syntactic \
    translation ψ ↦ ψ^#, and the full bidirectional RSUV isomorphism of Theorem 8.112 remain \
    open."

register_result "rsuv-flat-translation" where
  title := "Flat syntactic translation from two-sorted bounded formulas to single-sorted L_{S_2}"
  topic := "proof complexity"
  sources := [
    { paper := CookNguyen2010,
      theorem := "§8H.4 Exercises 8.116 and 8.118",
      locator := "Sept. 3, 2008 draft, §8H.4, printed pp. 250-251 (PDF pp. 259-260)" }
  ]
  theorems := [
    Cslib.Logic.BoundedArithmetic.RSUV.flatFormulaAux_hasBoundedRank,
    Cslib.Logic.BoundedArithmetic.RSUV.flatSentence_isSigmaB,
    Cslib.Logic.BoundedArithmetic.RSUV.realize_flatFormulaAux,
    Cslib.Logic.BoundedArithmetic.RSUV.realize_flatSentence
  ]
  corollaries := [
    Cslib.Logic.BoundedArithmetic.RSUV.flatNumTerm_le_len_flatNumWitness,
    Cslib.Logic.BoundedArithmetic.RSUV.realize_flatNumTerm,
    Cslib.Logic.BoundedArithmetic.RSUV.bitSigma1_isSigmaB,
    Cslib.Logic.BoundedArithmetic.RSUV.bitPi1_isPiB,
    Cslib.Logic.BoundedArithmetic.RSUV.realize_bitSigma1,
    Cslib.Logic.BoundedArithmetic.RSUV.realize_bitPi1
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    source-codex-edemaine-25972 (via @edemaine) on 2027-01-02 at \
    ab9d19619d0434dd8d5f565e2e2675124eb9c089 \
    (https://github.com/cslib-community/cslib-frontier/pull/25972#issuecomment-8301973178; \
    landed unchanged in commit bdfeb53107f1) against CookNguyen2010 Sept. 3, 2008 draft \
    (SHA-256 ae0be978ea5f64bf541c42ba985454c7b459a003996379fccb61e2ed8313e2c4): §8H.4 \
    Exercises 8.116 and 8.118 (printed pp. 250-251)."
  scope := "Formalizes the polarity-aware syntactic flat translation flatFormulaAux / flatSentence \
    (φ ↦ φ^b) and syntactic length-witness term flatNumWitness from two-sorted bounded formulas \
    BoundedFormula2 into single-sorted L_{S_2} formulas, proving witness-length bounding \
    (flatNumTerm_le_len_flatNumWitness, Exercise 8.116), bounded quantifier rank preservation \
    (flatFormulaAux_hasBoundedRank and flatSentence_isSigmaB, Exercise 8.118(a)), and satisfaction \
    equivalence across M^# for every model M ⊨ S^1_2 (realize_flatFormulaAux and \
    realize_flatSentence, Exercise 8.118(b)). Because Bit(y, X) is encoded polarity-dependently \
    directly in L_{S_2} via bitSigma1 (Σ^b_1) and bitPi1 (Π^b_1) rather than over an expanded \
    vocabulary L_{S_2}(BIT), Σ^B_i formulas map into Σ^b_{max 1 i} and Π^B_i formulas into \
    Π^b_{max 1 i} (raising rank 0 to 1 while matching Σ^b_i / Π^b_i for all i ≥ 1). Covers only \
    the flat translation φ ↦ φ^b of §8H.4; the sharp translation ψ ↦ ψ^# of §8H.3, the flat-model \
    map N ↦ N^b, and the full bidirectional RSUV isomorphism of Theorem 8.112 remain open."
