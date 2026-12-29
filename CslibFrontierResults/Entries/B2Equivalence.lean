/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence

/-!
# Spira balancing over the full binary basis `B₂`, `FormulaPolyB2 = NC¹`, and parity separations
-/

register_result "b2-formula-balancing-and-nc1-equivalence" where
  title := "Spira balancing over the full binary basis B₂, FormulaPolyB2 = NC¹, and parity \
    separations"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Section 6.1 Lemma 6.1 (Formula Balancing Lemma, B₂ analogue) and Section 6.8 \
        Theorem 6.28 (De Morgan parity leaf-size lower bound L(⊕_n) ≥ n²)",
      locator := "author draft bool-V7.pdf (SHA-256 c8eef12631c393e1), §6.1 printed pp. 157–160 \
        (Lem. 6.1 pp. 158–160; PDF pp. 164–167) & §6.8 printed p. 177 (PDF p. 184)" },
    { paper := AroraBarak07,
      theorem := "Chapter 6 Exercise 10 (polynomial-size formulas characterize nonuniform NC¹)",
      locator := "public web draft book.pdf (2007-01-08, SHA-256 da0881782a35bde6), Ch. 6 \
        Ex. 10 printed p. 114 (PDF p. 130)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_b2Formula_depthWith_le_four_mul_clog,
    Cslib.Circuits.Boolean.formulaSize_le_two_pow_eight_mul_clog_b2,
    Cslib.Circuits.Boolean.FormulaPolyB2_eq_FormulaPoly,
    Cslib.Circuits.Boolean.FormulaPolyB2_eq_NC_one,
    Cslib.Circuits.Boolean.b2FormulaSize_parity,
    Cslib.Circuits.Boolean.b2FormulaDepth_parity_two_pow,
    Cslib.Circuits.Boolean.sq_b2FormulaSize_parity_le_formulaSize
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (binaryB2Cost, b2FormulaDepth, b2FormulaSize, FormulaPolyB2) and all 7 \
    registered theorems in B2Equivalence.lean against open-access Jukna2012 author draft \
    bool-V7.pdf (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 c8eef12631c393e1, \
    §6.1 pp. 157–160 & §6.8 Thm. 6.28 p. 177) and AroraBarak07 web draft \
    (https://theory.cs.princeton.edu/complexity/book.pdf, 2007-01-08, SHA-256 da0881782a35bde6, \
    Ch. 6 Ex. 10 p. 114; bibKey corrected from AroraBarak09). Paywalled historical originals \
    Spira1971 and Khrapchenko1971 were not inspected and are omitted from sources; agent review \
    is not human review."
  scope := "Formalizes formulas over the full binary basis B₂ (fullSignature 2 Bool) with \
    binaryB2Cost depth (constants and unary ops free, genuinely binary gates cost 1) and leaf \
    size, proving Spira-style balancing (depth ≤ 4 ⌈log₂ L⌉ over B₂; Jukna §6.1 Lem. 6.1 proves \
    1.82 log₂ L for De Morgan formulas while §6.1 p. 157 notes balancing over any finite complete \
    basis), polynomial De Morgan simulation, FormulaPolyB2 = FormulaPoly = NC 1 (nonuniform NC¹ \
    as in AroraBarak07 Ch. 6 Ex. 10, contrasting with logspace-uniform NC in §6.5.1 Def. 6.21), \
    and a parity leaf-size separation. B₂ requires exactly n leaves and De Morgan requires at \
    least n² (Jukna §6.8 Thm. 6.28). The general Khrapchenko bound (Thm. 6.27) lives in \
    KhrapchenkoDepth.lean. For n = 2^k, Yablonskii's upper bound (Thm. 6.29, not registered \
    here) gives equality, and the exact depths are k and 2k respectively. Historical originals \
    Spira1971 and Khrapchenko1971 are paywalled and not inspected locally."
