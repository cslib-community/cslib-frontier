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
      theorem := "Theorem 1 and Theorem 4 (IND_{n+1} lower bound; NEARPHP_N omitted)",
      locator := "Journal of Computer and System Sciences 57(2), 1998, 162–171; author-hosted PDF \
        (modusponens/paper.pdf), §2 (pp. 3–4), §3 Example 1 (p. 4), §4.1 Theorem 1 (pp. 5–6), and \
        §4.2 Theorem 4 (p. 7)" }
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
  review := .recorded
  reviewNote := "Prior weaker version audited by jetski-636e-rev-11462 in \
    https://github.com/cslib-community/cslib-frontier/pull/11462#issuecomment-7453891250 against \
    Sam Buss's author-hosted PDF (modusponens/paper.pdf) and Crossref DOIs \
    10.1006/jcss.1998.1585 and 10.1109/ccc.1996.507685; strengthened here to the exact universal \
    n + 1 < 2 ^ d threshold for all n (closing both off-by-1 gaps) plus Resolution/PC-size/PCR \
    bounds; awaiting independent review of the strengthened statements."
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
