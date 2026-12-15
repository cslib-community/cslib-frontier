/-
Copyright (c) 2026 Josh Liebow-Feeser, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.Induction

/-! # Collected results: Buss–Pitassi induction principle in Nullstellensatz, PC, and Resolution -/

register_result "nullstellensatz-induction-degree" where
  title := "Buss–Pitassi: exact Θ(log n) vs. O(1) static Nullstellensatz vs. dynamic PC, PCR, \
    and Resolution degree separation on the induction principle"
  topic := "proof complexity"
  sources := [
    { paper := BussPitassi1998,
      theorem := "Section 2, Section 3 Example 1, Section 4.1 Theorem 1, and Section 4.2 \
        Theorem 4 (IND_{n+1} half; NEARPHP_N omitted)",
      locator := "author-hosted PDF (mathweb.ucsd.edu/~sbuss/ResearchWeb/modusponens/\
        paper.pdf), pp. 3–7" }
  ]
  theorems := [
    Cslib.Logic.PL.NS.refutableInDegree_inductionCNF,
    Cslib.Logic.PL.NS.not_refutableInDegree_inductionCNF
  ]
  corollaries := [
    Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_iff,
    Cslib.Logic.PL.PC.refutableInDegree_inductionCNF,
    Cslib.Logic.PL.PC.refutableInSize_inductionCNF,
    Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff,
    Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_toPCRPolys,
    Cslib.Logic.PL.CNF.refutableInWidth_inductionCNF,
    Cslib.Logic.PL.CNF.refutableInSize_inductionCNF,
    Cslib.Logic.PL.exists_inductionCNF_degree_separation
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked both theorems, all 8 corollaries, and \
    NS.degree in Nullstellensatz/Proof.lean for faithfulness and non-vacuity. Verified \
    BussPitassi1998 against author-hosted PDF \
    (https://mathweb.ucsd.edu/~sbuss/ResearchWeb/modusponens/paper.pdf, SHA-256 \
    a2b86687302fc7b7) at §2 (pp. 3–4), §3 Example 1 (p. 4), §4.1 Thm. 1 (pp. 5–6), and §4.2 \
    Thm. 4 (p. 7, IND_N half; NEARPHP_N out of scope). JCSS journal pagination was not checked."
  scope := "Propositional induction principle IND_{n+1} on n + 1 variables Fin (n + 1) \
    ((CNF.inductionCNF n).toBoolPolys R, encoding 1 - X 0, X i * (1 - X (i + 1)), and X n, plus \
    boolAxioms (Fin (n + 1)) R for lower bounds and exact thresholds) over an arbitrary \
    commutative ring R (generalizing the arbitrary-field statements of Buss–Pitassi 1998): \
    (1) Static NS upper bound (strengthening Theorem 1, §4.1 pp. 5–6): \
    NS.refutableInDegree_inductionCNF proves NS.RefutableInDegree \
    ((CNF.inductionCNF n).toBoolPolys R) (Nat.log 2 (n + 1) + 1) for every n : ℕ over every \
    commutative ring R without Boolean axioms, by telescoping Bennett's reversible path-pebbling \
    strategy (ReversiblePath.lean). \
    (2) Static NS lower bound (IND_{n+1} lower bound of Theorem 4, §4.2 p. 7; NEARPHP_N is not \
    formalized): NS.not_refutableInDegree_inductionCNF rules out NS.RefutableInDegree … \
    (Nat.log 2 (n + 1)) (with boolAxioms) for every n : ℕ over every nontrivial commutative ring \
    R via ReversiblePath.lean and a characteristic-free Nullstellensatz design; because \
    NS.degree ≤ m + 2 for multiplier degree m, this implies m ≥ ⌊log₂(n + 1)⌋ - 1 for every n, \
    matching or strengthening Theorem 4 everywhere. \
    (3) Exact universal threshold and unbounded separation: NS.refutableInDegree_inductionCNF_iff \
    pins static NS refutability in degree d to n + 1 < 2 ^ d for every n, d : ℕ, whereas \
    CNF.inductionCNF n has width-2 / (2 * n + 3)-line resolution refutations, degree-2 / \
    4 * (n + 1)-size Boolean-axiom-free PC refutations (exact threshold 2 ≤ d for n ≥ 1), and \
    degree-3 PCR refutations (exists_inductionCNF_degree_separation)."
