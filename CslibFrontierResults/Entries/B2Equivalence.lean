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
      theorem := "Section 6.1 Lemma 6.1 (Formula Balancing Lemma) and Section 6.8 Theorems \
        6.27–6.29 (Khrapchenko / Yablonskii parity formula lower and upper bounds)",
      locator := "author draft bool-V7.pdf (SHA-256 c8eef126), §6.1 printed pp. 157–158 \
        (PDF pp. 164–165) & §6.8 printed pp. 177–178 (PDF pp. 184–185)" },
    { paper := AroraBarak09,
      theorem := "Chapter 6, Definition 6.21 and Exercise 10 (polynomial-size formulas \
        characterize nonuniform NC¹)",
      locator := "public web draft book.pdf (2007-01-08, SHA-256 da088178), Ch. 6 printed \
        p. 109 (PDF p. 125) & p. 114 (PDF p. 130)" },
    { paper := Spira1971,
      theorem := unverified,
      locator := unverified },
    { paper := Khrapchenko1971,
      theorem := unverified,
      locator := unverified }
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
  review := .recorded
  reviewNote := "Open-access drafts for Jukna2012 (bool-V7.pdf, SHA-256 c8eef126, §6.1 & §6.8) \
    and AroraBarak09 (book.pdf 2007-01-08, SHA-256 da088178, Ch. 6 Def. 6.21 & Ex. 10) inspected \
    by author for locator recording; original conference/journal papers Spira1971 and \
    Khrapchenko1971 are paywalled/unavailable locally and left unverified; awaits independent \
    non-author source check."
  scope := "Formalizes formulas over the full binary basis B₂ (fullSignature 2 Bool) with \
    binaryB2Cost depth (constants and unary ops free, genuinely binary gates cost 1) and leaf \
    size, proving Spira balancing (depth ≤ 4 ⌈log₂ L⌉), polynomial De Morgan simulation, \
    FormulaPolyB2 = FormulaPoly = NC 1, and exact parity leaf-size (n vs. n²) and depth \
    (k vs. 2k at n = 2^k) separations."
