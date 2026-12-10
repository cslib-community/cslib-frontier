/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth

/-!
# Collected results: ordering principle resolution upper bounds and separations
-/

register_result "stalmarck-ordering-principle-resolution-upper-bound" where
  title := "Stålmarck: O(n^3) DAG resolution refutations of the ordering principle GT_n and \
    3-CNF extension EGT_n"
  topic := "proof complexity"
  sources := [
    { paper := BonetGalesi2001,
      theorem := "Theorem 3.1, Theorem 3.2",
      locator := "UPC author preprint (computational_complexity.pdf), Sec. 2-3, pp. 5-9 \
        (journal pagination pp. 261-276 unverified)" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.refutableInSize_ordering,
    Cslib.Logic.PL.CNF.refutableInSize_orderingExt_exact,
    Cslib.Logic.PL.CNF.refutableInSize_orderingExt
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.not_satisfiable_ordering,
    Cslib.Logic.PL.CNF.not_satisfiable_orderingExt,
    Cslib.Logic.PL.CNF.width_le_three_of_mem_orderingExt,
    Cslib.Logic.PL.CNF.card_vars_orderingExt_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b (not human review); \
    separate from ordinary independent code review. Checked against BonetGalesi2001 UPC author \
    copy (computational_complexity.pdf, SHA-256 95513169, Theorem 3.1 pp. 6-8, Theorem 3.2 p. 9; \
    gives poly-size refutations whereas Lean proves explicit n^3 and n^3 + 2n^2 + 2n <= 5n^3 \
    bounds for unrestricted DAG resolution using 2n^2-var OrdExtVar encoding). Stalmarck1996 and \
    Krishnamurthy1985 are paywalled/unverified."
  scope := "Historically originates with Krishnamurthy (1985) and Stålmarck (1996) (paywalled; \
    checked against Bonet–Galesi 2001 Theorems 3.1–3.2). For every n >= 1, proves that the wide \
    ordering principle GT_n (CNF.ordering n) has a general DAG-like resolution refutation of at \
    most n^3 lines and that its 3-CNF extension-variable encoding EGT_n (CNF.orderingExt n, at \
    most 2 * n^2 variables, clause width at most 3) has a DAG-like resolution refutation of at \
    most n^3 + 2 * n^2 + 2 * n <= 5 * n^3 lines. Proof size counts resolution proof lines \
    (CNF.RefutableInSize); regular/DP/positive restrictions are not formalized."

register_result "bonet-galesi-ordering-principle-resolution-separation" where
  title := "Bonet–Galesi: Omega(n) resolution width/space, 2^Omega(n) tree-like size, and \
    size–width optimality for EGT_n"
  topic := "proof complexity"
  sources := [
    { paper := BonetGalesi2001,
      theorem := "Theorem 3.2, Theorem 3.7, Theorem 3.8, Theorem 4.1, Theorem 4.2, Theorem 4.3",
      locator := "UPC author preprint (computational_complexity.pdf), pp. 8-14 \
        (journal pagination pp. 261-276 unverified)" },
    { paper := AtseriasDalmau2008,
      theorem := "Lemma 2, Theorem 2, Lemma 5, Theorem 3",
      locator := "UPC submitted preprint (Sept. 2, 2005, submitted.pdf), Sec. 3-4, pp. 5-7 \
        (JCSS 74(3) pagination unverified)" },
    { paper := EstebanToran2001,
      theorem := "Theorem 7",
      locator := "Author preprint (June 28, 2000, esttor.pdf), Sec. 2, pp. 9-10 \
        (Inf. Comput. 171(1) pagination unverified)" },
    { paper := FilmusLauriaMiksaNordstromVinyals2014,
      theorem := "Theorem 1",
      locator := "STACS 2014 (LIPIcs 25), Sec. 3, p. 303" },
    { paper := BenSassonWigderson2001,
      theorem := "Corollary 3.4, Theorem 3.5, Corollary 3.6",
      locator := "J. ACM 48(2) author PDF, Sec. 3, pp. 154-155" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.le_of_refutableInWidth_orderingExt,
    Cslib.Logic.PL.CNF.le_of_refutableInSpace_orderingExt,
    Cslib.Logic.PL.CNF.two_pow_le_size_add_one_orderingExt,
    Cslib.Logic.PL.CNF.two_pow_le_minTreeSize_add_one_orderingExt,
    Cslib.Logic.PL.CNF.bonet_galesi_size_width_optimality,
    Cslib.Logic.PL.CNF.dag_vs_treelike_resolution_separation
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b (not human review); \
    separate from ordinary independent code review. Verified against BonetGalesi2001 UPC preprint \
    (SHA-256 95513169), AtseriasDalmau2008 UPC preprint (SHA-256 67608688), EstebanToran2001 \
    preprint (SHA-256 01d4344c; cross-checked with Toran2004 BEATCS 83 SHA-256 8f8c9c96 Theorem 9 \
    p. 95), FLMNV2014 STACS'14 (SHA-256 603167f8), and BenSassonWigderson2001 J. ACM 48(2) \
    (SHA-256 a47025f3). Notes: Lean proves sharper n/2 width via AD08 Duplicator strategy (vs \
    BG01 Thm 3.7 n/6 CTA), derives 2^(n/2-1) <= treeSize+1 via Esteban-Toran space instead of BSW \
    Cor 3.4, uses <= 2n^2-var OrdExtVar (vs 2n^2-n), and Stalmarck1996 is paywalled/unverified."
  scope := "Constructs a floor(n / 2)-pebble Atserias–Dalmau Duplicator strategy on the 3-CNF \
    extended ordering principle EGT_n (CNF.orderingExt n, using chain-of-extension-variables \
    encoding with <= 2 * n^2 variables and clause width <= 3; historical DAG upper bound from \
    Stålmarck 1996 / Krishnamurthy 1985, paywalled). Proves resolution width >= n / 2 = \
    Omega(sqrt N), clause space >= n / 2, and tree-like resolution size >= 2^(n / 2 - 1) - 1, \
    combining with the <= 5 * n^3 DAG refutation to establish optimality of the \
    Ben-Sasson–Wigderson size–width tradeoff (up to the logarithmic factor) and an exponential \
    O(n^3) DAG vs. 2^Omega(n) tree-like resolution separation on 3-CNFs."
