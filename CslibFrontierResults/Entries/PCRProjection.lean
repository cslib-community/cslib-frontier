/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection

/-!
# PCR-to-PC degree projection and linear PCR degree lower bounds for Tseitin formulas
-/

register_result "pcr-to-pc-degree-projection" where
  title := "Degree-preserving projection from Polynomial Calculus Resolution (PCR) to PC"
  topic := "proof complexity"
  sources := [
    { paper := AlekhnovichBenSassonRazborovWigderson2002,
      theorem := "§2.1 Definition 2.6 (PCR definition and twin-variable clause encoding)",
      locator := "ECCC TR99-040 (preprint), pp. 6–7" },
    { paper := BussNordstrom2021,
      theorem := "§1.5.2 (PCR-to-PC degree preservation via x̄ ↦ 1 - x)",
      locator := "Handbook of Satisfiability Ch. 7 author draft, p. 38" }
  ]
  theorems := [Cslib.Logic.PL.PC.RefutableInDegree.of_pcr]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human review). \
    Verified open-access manuscripts: ECCC TR99-040 for AlekhnovichBenSassonRazborovWigderson2002 \
    (SHA-256 d52247c7, §2.1 Def. 2.5–2.6 pp. 6–7) and UCSD author draft for BussNordstrom2021 \
    (SHA-256 f26bb59b, §1.5.2 p. 38 for PCR-to-PC degree preservation). Paywalled publisher \
    versions (SICOMP 31(4):1184–1211, IOS Press Handbook Ch. 7) are unverified. Statement \
    subsequently strengthened from max d k to exact degree d for duplicate-free CNFs \
    (∀ c ∈ φ, c.Nodup), matching set-of-literals clauses; non-vacuity and boundary witnesses \
    (including an unused width-3 clause at degree 1 and a duplicate-literal counterexample) are \
    verified in CslibFrontierTests/ProofComplexity/PCRProjection.lean."
  scope := "Over any commutative ring R and finite variable type V, substituting X (v, true) ↦ X v \
    and X (v, false) ↦ 1 - X v maps any degree-d PCR refutation of a duplicate-free CNF φ \
    (∀ c ∈ φ, c.Nodup) to a single-variable PC refutation (from φ.toBoolPolys R ++ boolAxioms V R) \
    of the exact same degree d (generalizing the field setting of the cited manuscripts)."

register_result "pcr-tseitin-linear-degree" where
  title := "Linear PCR degree lower bound for Tseitin formulas on expanders (char ≠ 2)"
  topic := "proof complexity"
  sources := [
    { paper := BussGrigorievImpagliazzoPitassi2001,
      theorem := "Theorem 10, Corollary 21, and Lemmas 1–2 (linear PC degree lower bound on \
        Tseitin expanders in char ≠ 2; graph-level bound stated here in the \
        Ben-Sasson–Wigderson minBalancedCut expansion form e(G) ≤ 2 d)",
      locator := "Author JCSS final manuscript (journalfinal.pdf), §2 pp. 5–6, §3 p. 7, \
        §6 p. 14, §7 p. 19" },
    { paper := AlekhnovichBenSassonRazborovWigderson2002,
      theorem := "§2.1 Definition 2.6 (PCR system and twin-variable encoding)",
      locator := "ECCC TR99-040 (preprint), pp. 6–7" }
  ]
  theorems := [
    Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree,
    Cslib.Logic.PL.CNF.exists_forall_pcr_refutableInDegree_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human review). \
    Verified open-access manuscripts: UCSD author JCSS final manuscript journalfinal.pdf for \
    BussGrigorievImpagliazzoPitassi2001 (SHA-256 3cc1ca32, §2 pp. 5–6, §3 Lemmas 1–2 p. 7, \
    §6 Theorem 10 p. 14, §7 Corollary 21 p. 19), ECCC TR99-040 for \
    AlekhnovichBenSassonRazborovWigderson2002 (SHA-256 d52247c7, §2.1 Def. 2.5–2.6 pp. 6–7), and \
    UCSD author draft for BussNordstrom2021 (SHA-256 f26bb59b, §1.5.2 p. 38 & §1.5.4 p. 41). \
    Paywalled publisher versions (JCSS 62(2):267–289, SICOMP 31(4):1184–1211, IOS Press Handbook \
    Ch. 7) are unverified. Graph-level bound subsequently strengthened from 2 * max d k to exact \
    2 * d (in the Ben-Sasson–Wigderson minBalancedCut form, matching Tseitin.lean) and expander \
    threshold lowered to n ≥ 2; non-vacuity witnesses on K₃ (d ≥ 1), K₁₀ (minBalancedCut = 24 > \
    2 * 9, forcing d ≥ 12), and n = 36001 are verified in \
    CslibFrontierTests/ProofComplexity/PCRProjection.lean."
  scope := "Over every field K with (2 : K) ≠ 0, any degree-d PCR refutation of the Tseitin \
    formula on a connected multigraph with at least two vertices satisfies \
    minBalancedCut ends ≤ 2 * d (Ben-Sasson–Wigderson \
    expansion form, lifted from Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree via \
    exact-degree RefutableInDegree.of_pcr). Applying this to Multigraph.exists_expander yields, \
    for every n ≥ 2, an unsatisfiable CNF on m ≤ 120 * n variables with at most 2 ^ 120 * n \
    clauses of length ≤ 120 whose PCR refutation degree d over every field with 2 ≠ 0 satisfies \
    n ≤ 36000 * d; explicit constants and non-constructive expander existence are those of this \
    formalization."
