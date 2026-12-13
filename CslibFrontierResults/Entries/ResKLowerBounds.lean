/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.ResKHierarchy
import CslibFrontier.Logics.Propositional.Resolution.ResKLowerBound

/-! # Segerlind–Buss–Impagliazzo `Res(k)` lower bounds and strict `Res(k) ⊊ Res(k + 1)` hierarchy -/

register_result "segerlind-buss-impagliazzo-resk-hierarchy" where
  title := "Strict infinite exponential hierarchy Res(k) ⊊ Res(k + 1) for constant-width CNFs"
  topic := "proof complexity"
  sources := [
    { paper := SegerlindBussImpagliazzo2004,
      theorem := "Theorem 3.3, Corollary 3.4, Theorem 5.1, Corollary 5.2, Definition 9.1, \
        Lemmas 9.4–9.7, Theorem 9.2, and Theorem 9.9",
      locator := "§3 pp. 5–6, §5 pp. 10–11, §9 pp. 26–28 (SIAM J. Comput. author PDF \
        resKSIAM.pdf)" },
    { paper := Krajicek2001,
      theorem := "Definition 1.1",
      locator := "§1, p. 125 (Fundamenta Mathematicae 170, open-access IMPAN PDF p. 3)" },
    { paper := EstebanGalesiMessner2004,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.ResKHierarchy.refutableInSize_xorLiftCNF_of_res1,
    Cslib.Logic.PL.ResKHierarchy.le_of_refutableInWidth_restrictBy_xorLiftCNF,
    Cslib.Logic.PL.ResKHierarchy.blockSwitching_prob_le,
    Cslib.Logic.PL.ResKHierarchy.resK_size_lower_bound_xorLiftCNF,
    Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_exponential,
    Cslib.Logic.PL.ResKHierarchy.resK_strict_hierarchy_superpolynomial,
    Cslib.Logic.PL.ResKHierarchy.resolution_vs_res2_exponential_separation
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Segerlind–Buss–Impagliazzo \
    2004 (resKSIAM.pdf) and Krajíček 2001 (IMPAN PDF); Esteban–Galesi–Messner 2004 TCS PDF \
    remains unverified; not human review."
  scope := "Establishes the strict infinite exponential separation Res(k) ⊊ Res(k + 1) for every \
    k ≥ 1 using the explicit (3 * (k + 1))-CNF family resKHierarchyCNF k n = \
    xorLiftCNF k (CNF.orderingExt n) (the (k + 1)-ary XOR gadget lift of the 3-CNF extended \
    ordering principle EGT_n, rather than Segerlind–Buss–Impagliazzo §9's bounded-degree \
    neighborly-graph ordering principle GOP^{⊕(k+1)}(G)). Proves O_k(n³) DAG-like Res(k + 1) \
    refutations via canonical resolution simulation, deterministic Atserias–Dalmau width \
    preservation under block-projecting random restrictions, the block-projecting covering-number \
    switching lemma, and a 2^Ω_k(n) lower bound on every DAG-like Res(k) refutation (including \
    the explicit k = 1 Resolution vs. Res(2) separation on 6-CNFs)."

register_result "segerlind-buss-impagliazzo-resk-lower-bound" where
  title := "Segerlind–Buss–Impagliazzo exponential lower bounds for general DAG-like Res(k) \
    refutations of constant-width CNFs"
  topic := "proof complexity"
  sources := [
    { paper := SegerlindBussImpagliazzo2004,
      theorem := "Theorem 3.3, Corollary 3.4, Definition 3.5, Corollary 3.7, Theorem 5.1, \
        Corollary 5.2, Lemma 7.5, and Theorem 7.7",
      locator := "§3 pp. 5–7, §5 pp. 10–11, §7 pp. 16–18 (SIAM J. Comput. author PDF \
        resKSIAM.pdf)" },
    { paper := Krajicek2001,
      theorem := "Definition 1.1",
      locator := "§1, p. 125 (Fundamenta Mathematicae 170, open-access IMPAN PDF p. 3)" }
  ]
  theorems := [
    Cslib.Logic.PL.SBI.sbi_resK_size_lower_bound_of_expanding,
    Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_size_ge,
    Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_superpolynomial
  ]
  corollaries := [
    Cslib.Logic.PL.SBI.sbiSwitching_prob_le,
    Cslib.Logic.PL.SBI.exists_unsat_expanding_wcnf,
    Cslib.Logic.PL.SBI.not_refutableInWidth_restrictBy_of_goodRestrict
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Segerlind–Buss–Impagliazzo \
    2004 (resKSIAM.pdf) and Krajíček 2001 (IMPAN PDF); not human review."
  scope := "Proves the covering-number switching lemma for independent 1 / M small random \
    restrictions (sbiSwitching_prob_le), finite-counting existence of unsatisfiable expanding \
    w-CNFs with 2^w * n clauses surviving small restrictions with linear resolution width, and \
    the existential constant-k exponential lower bound for general (DAG-like) Res(k): for every \
    k ≥ 1 and w = 16 * k * (k + 1), for all sufficiently large n there exists an unsatisfiable \
    w-CNF on Fin n with 2^w * n clauses whose every DAG-like Res(k) refutation has size at \
    least 2^(n^(1 / (4 * k * (k + 1))) / 2). High-probability 1 - o(1) random (4k² + 2)-CNF \
    statements (SBI Theorem 7.7) and weak PHP^{2n}_n bounds up to k ≤ √(log n / log log n) \
    (SBI Theorem 6.16) are outside the scope of this module."
