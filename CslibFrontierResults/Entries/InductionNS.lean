/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.Induction

/-! # Collected results: Buss–Pitassi induction principle in Nullstellensatz and PC -/

register_result "nullstellensatz-induction-degree" where
  title := "Buss–Pitassi: tight Θ(log n) vs. O(1) static Nullstellensatz vs. dynamic PC degree \
    separation on the induction principle"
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
    Cslib.Logic.PL.NS.refutableInDegree_inductionCNF_pow_two_iff,
    Cslib.Logic.PL.PC.refutableInDegree_inductionCNF,
    Cslib.Logic.PL.PC.refutableInDegree_inductionCNF_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source and statement check by jetski-636e-rev-11462 at \
    4f8ad0c277034f6a1aec73b96629867520a4ab24 against Sam Buss's author-hosted PDF \
    (modusponens/paper.pdf: §2 pp. 3–4, §3 Example 1 p. 4, §4.1 Theorem 1 pp. 5–6, §4.2 \
    Theorems 2 & 4 pp. 6–7, §§5–6 Theorems 5 & 7 pp. 8–15) and Crossref DOIs \
    10.1006/jcss.1998.1585 and 10.1109/ccc.1996.507685 in \
    https://github.com/cslib-community/cslib-frontier/pull/11462#issuecomment-7453891250; \
    subsequent update strengthened the upper bounds to drop boolAxioms, reused \
    Pebbling/ReversiblePath and PC.derivable, and documented the Theorem 4 NEARPHP_N omission \
    and n = 2^k - 1 additive-1 difference."
  scope := "Propositional induction principle IND_{n+1} on n + 1 variables Fin (n + 1) \
    ((CNF.inductionCNF n).toBoolPolys R, encoding 1 - X 0, X i * (1 - X (i + 1)), and X n, plus \
    boolAxioms (Fin (n + 1)) R for lower bounds and exact thresholds) over an arbitrary \
    commutative ring R (generalizing the arbitrary-field statements of Buss–Pitassi 1998): \
    (1) Static NS upper bound (Theorem 1, §4.1 pp. 5–6): NS.refutableInDegree_inductionCNF \
    proves NS.RefutableInDegree ((CNF.inductionCNF n).toBoolPolys R) (Nat.clog 2 n + 1) for all \
    n ≥ 2 over every commutative ring R without Boolean axioms (in Cslib.Logic.PL.NS.degree = \
    maxᵢ (deg(Pᵢ) + deg(Qᵢ)), which shifts Buss–Pitassi's multiplier-degree convention \
    maxᵢ deg(Qᵢ) by axiom degree 1 or 2; n = 1 / IND₂ requires NS.degree = 2 and multiplier \
    degree 1, whereas ⌈log₂(2 - 1)⌉ = 0). \
    (2) Static NS lower bound (IND_{n+1} lower bound of Theorem 4, §4.2 p. 7; NEARPHP_N is not \
    formalized): NS.not_refutableInDegree_inductionCNF rules out NS.RefutableInDegree … \
    (Nat.log 2 n) (with boolAxioms) for all n ≥ 1 over every nontrivial commutative ring R via \
    Bennett's reversible path-pebbling lower bound (ReversiblePath.lean) and a characteristic-free \
    Nullstellensatz design rather than Buss–Pitassi's NEARPHP_N / block-respecting designs \
    (§§4.2–6). Because NS.degree ≤ m + 2 for multiplier degree m, this matches or strengthens \
    Theorem 4's ⌊log₂(n + 1)⌋ - 1 bound whenever n + 1 is not a power of 2, and is weaker by 1 \
    whenever n = 2^k - 1 (k ≥ 2), where Nat.log 2 n = k - 1 < k = Nat.log 2 (n + 1). \
    (3) Exact thresholds and separation: at every power of two n = 2^k (k ≥ 1), \
    NS.refutableInDegree_inductionCNF_pow_two_iff pins static NS refutability in degree d to \
    k + 1 ≤ d, whereas PC.refutableInDegree_inductionCNF proves Boolean-axiom-free degree-2 PC \
    refutability for all n and PC.refutableInDegree_inductionCNF_iff pins dynamic PC refutability \
    (with boolAxioms) for every n ≥ 1 to 2 ≤ d."
