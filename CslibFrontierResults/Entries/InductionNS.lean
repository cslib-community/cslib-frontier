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
      theorem := "Theorem 1 and Theorem 4",
      locator := "Journal of Computer and System Sciences 57(2), 1998, 162–171; author-hosted PDF \
        (modusponens/paper.pdf), §2 (p. 3), §4.1 Theorem 1 (p. 6), and §4.2 Theorem 4 (p. 7)" }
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
  scope := "Propositional induction principle IND_{n+1} on n + 1 variables Fin (n + 1) \
    ((CNF.inductionCNF n).toBoolPolys R ++ boolAxioms (Fin (n + 1)) R, encoding 1 - X 0, \
    X i * (1 - X (i + 1)), X n, and X i ^ 2 - X i) over an arbitrary commutative ring R \
    (generalizing the arbitrary-field statements of Buss–Pitassi 1998): \
    (1) Static NS upper bound (Theorem 1, §4.1 p. 6): NS.refutableInDegree_inductionCNF proves \
    NS.RefutableInDegree … (Nat.clog 2 n + 1) for all n ≥ 2 over every commutative ring R \
    without using Boolean axioms (in Cslib.Logic.PL.NS.degree = maxᵢ (deg(Pᵢ) + deg(Qᵢ)), which \
    shifts Buss–Pitassi's multiplier-degree convention maxᵢ deg(Qᵢ) by axiom degree 1 or 2). \
    (2) Static NS lower bound (Theorem 4, §4.2 p. 7): NS.not_refutableInDegree_inductionCNF \
    rules out NS.RefutableInDegree … (Nat.log 2 n) for all n ≥ 1 over every nontrivial \
    commutative ring R via a self-contained reversible 1D-chain pebbling 2^q reachability bound \
    and characteristic-free linear functional (Nullstellensatz design). \
    (3) Exact thresholds and separation: at every power of two n = 2^k (k ≥ 1), \
    NS.refutableInDegree_inductionCNF_pow_two_iff pins static NS refutability in degree d to \
    k + 1 ≤ d, whereas PC.refutableInDegree_inductionCNF and PC.refutableInDegree_inductionCNF_iff \
    pin dynamic polynomial calculus refutability for every n ≥ 1 to 2 ≤ d."
