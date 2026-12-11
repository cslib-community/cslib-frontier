/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.GraphIsomorphism
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
import CslibFrontier.Logics.Propositional.Resolution.GraphIsomorphism

/-!
# Collected results: CFI linear width, GI Sherali–Adams and Resolution, and 3-XOR SOS separation
-/

register_result "cai-furer-immerman-linear-width" where
  title := "Cai–Fürer–Immerman linear-width lower bound for counting logic and Weisfeiler–Leman"
  topic := "descriptive complexity"
  sources := [
    { paper := CaiFurerImmerman1992,
      theorem := "Theorem 6.4 and Corollary 6.5",
      locator := "Section 6, pp. 17–18 (authors' copy opt.pdf)" }
  ]
  theorems := [
    Cslib.Logic.FO.exists_nonisomorphic_linear_width,
    Cslib.Logic.FO.exists_nonisomorphic_torus
  ]
  corollaries := [
    SimpleGraph.exists_expander_haven,
    Cslib.Logic.FO.two_mul_floor_expander_le
  ]
  review := .recorded
  reviewNote := "Checked against CaiFurerImmerman1992 authors' copy opt.pdf (SHA-256 8ec3a622, \
    Combinatorica 12(4):389–410, 1992; Section 6 Lemma 6.2, Definition 6.3, Theorem 6.4, and \
    Corollary 6.5, pp. 17–18). Awaits independent PR review; not human review."
  scope := "Uncolored finite simple graphs on Fin N (exists_nonisomorphic_linear_width), proving \
    ∃ c > 0 (witnessed via 120-regular expander multigraphs of Cslib.Multigraph.exists_expander \
    converted to Seymour–Thomas havens via havenOfMinBalancedCut, with K = 2^119 + 360 and \
    c = 1 / (6000000 * K)) such that for arbitrarily large N there exist non-isomorphic N-vertex \
    graphs indistinguishable by the infinite (⌊c * N⌋₊ + 1)-pebble bijective game, ⌊c * N⌋₊-WL \
    in every round, and all C^{⌊c * N⌋₊ + 1} counting-logic sentences; also includes the concrete \
    Ω(√N) discrete-torus CFI family on 14 * n^2 vertices (exists_nonisomorphic_torus). Compared \
    with Corollary 6.5's degree-3, color-class-size-4 graphs with a linear-time canonical \
    labeling algorithm, the expander family here uses 120-degree base graphs and omits the \
    canonical labeling algorithm."

register_result "atserias-maneva-grohe-otto-wl-sherali-adams-gi" where
  title := "Weisfeiler–Leman to Sherali–Adams graph-isomorphism bridge and linear-degree lower \
    bound"
  topic := "proof complexity"
  sources := [
    { paper := AtseriasManeva2013,
      theorem := "Theorem 1 (forward direction C^{k+1} ⇒ SA_k) and Lemma 6",
      locator := "UPC author copy fractionaliso.pdf (Sept. 10, 2012), §3 p. 8 and §4.3 pp. 16–18" },
    { paper := GroheOtto2015,
      theorem := "Lemma 5.1 and Theorem 5.9 (forward direction)",
      locator := "arXiv:1204.1990v3, §5.1.1 pp. 22–24 and p. 29" },
    { paper := CaiFurerImmerman1992,
      theorem := "Theorem 6.4 and Corollary 6.5",
      locator := "Section 6, pp. 17–18 (authors' copy opt.pdf)" }
  ]
  theorems := [
    Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_of_wlHistogram_eq,
    Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_isoQuad_of_wlHistogram_eq,
    Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_of_bijPebbleWinsForever,
    Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_of_countingFormula_equiv,
    Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_cfiEven_cfiOdd,
    Cslib.Logic.PL.SheraliAdams.exists_nonisomorphic_not_refutableInDegree_iso,
    Cslib.Logic.PL.SheraliAdams.exists_nonisomorphic_linear_degree_not_refutableInDegree_iso
  ]
  corollaries := [
    Cslib.Logic.PL.SheraliAdams.exists_eval_isoEqs_iff,
    Cslib.Logic.PL.SheraliAdams.isEmpty_iso_of_refutableInDegree_iso
  ]
  review := .recorded
  reviewNote := "Checked against AtseriasManeva2013 UPC author copy fractionaliso.pdf (SHA-256 \
    9d10e65f, Sept. 10, 2012, Theorem 1 p. 8 and Lemma 6 p. 16), GroheOtto2015 arXiv:1204.1990v3 \
    (SHA-256 8dfbf1ac, Lemma 5.1 pp. 22–24 and Theorem 5.9 p. 29), and CaiFurerImmerman1992 \
    opt.pdf (SHA-256 8ec3a622, §6 pp. 17–18). Awaits independent PR review; not human review."
  scope := "Formalizes the soundness/lower-bound direction only (the converse SA_k ⇒ C^k is not \
    formalized): k-WL histogram agreement, C^{k+1} sentence equivalence, or a Duplicator win in \
    the infinite (k + 1)-pebble bijective game implies no static Sherali–Adams refutation of \
    total polynomial degree k for the augmented graph-isomorphism system \
    (SOS.Psatz.boxIneqs (V × W) R, isoEqs G H) (including degree-1 adjacency commutation \
    A_G X = X A_H) and no degree-(k + 1) refutation for isoQuadEqs G H, over every strictly \
    ordered commutative ring R (ℤ, ℚ, ℝ). Instantiated on cfiEven k / cfiOdd k, torus CFI graphs \
    (Ω(√N) degree), and expander CFI graphs (Ω(N) linear degree ⌊c * N⌋₊). Works in the static \
    polynomial proof-system formulation RefutableInDegree rather than lifted LP variables y_S."

register_result "schoenebeck-grigoriev-three-xor-ns-pc-vs-sos-separation" where
  title := "Schoenebeck–Grigoriev linear-degree SOS lower bound on 3-XOR and NS/PC(char 2) \
    separation"
  topic := "proof complexity"
  sources := [
    { paper := Schoenebeck2008,
      theorem := "Theorem 11, Theorem 12 (3-XOR / 3-CNF), and Lemma 13",
      locator := "Author PDF LasserreNew.pdf (Dec. 6, 2008), §2–3, pp. 7–10" },
    { paper := Grigoriev2001,
      theorem := "Theorem (p. 9) and Corollaries 1–2",
      locator := "HAL hal-03047203v1 (TCS 259, 2001), PDF pp. 9, 12–13 (printed pp. 8, 11–12)" }
  ]
  theorems := [
    Cslib.Logic.PL.exists_threeXOR_boundaryExpander,
    Cslib.Logic.PL.not_sos_refutableInDegree_xorParitySystem,
    Cslib.Logic.PL.not_psatz_refutableInDegree_xorCNF,
    Cslib.Logic.PL.exists_ns_refutation_xorCNF_of_charP_two,
    Cslib.Logic.PL.exists_threeXOR_ns_pc_vs_sos_separation
  ]
  corollaries := [
    Cslib.Logic.PL.eval_xorCNF_eq_true_iff,
    Cslib.Logic.PL.exists_unsat_rhs_of_lt,
    Cslib.Logic.PL.not_derives_xorParitySystem_empty_true
  ]
  review := .recorded
  reviewNote := "Checked against Schoenebeck2008 author PDF LasserreNew.pdf (SHA-256 b9094493, \
    Dec. 6, 2008: Definition 10 and Theorem 11 p. 7, Theorem 12 and Lemma 13 p. 8, Claim 14 \
    p. 10) and Grigoriev2001 HAL hal-03047203v1 (SHA-256 b2b1aebd, TCS 259, 2001: Theorem PDF \
    p. 9, Lemma 8 and Corollary 1 PDF p. 12, Corollary 2 PDF p. 13). Awaits independent PR \
    review; not human review."
  scope := "For every n ≥ 2^48, establishes the existence of an unsatisfiable 3-uniform 3-XOR \
    boundary-expander system (H, b) of n + 1 equations on Fin n whose 4 * (n + 1)-clause 3-CNF \
    expansion xorCNF H b simultaneously has: (1) over every commutative ring R of characteristic \
    2, an NS refutation of degree ≤ 3 and monomial size ≤ 32 * (n + 1) (and over every nontrivial \
    [CharP R 2] ring, a PC refutation of degree ≤ 3 and size ≤ (32 * (n + 1))^2 + \
    4 * (32 * (n + 1))); (2) over every strictly ordered commutative ring R, no ±1 SOS refutation \
    of (xorParitySystem H b).toPolys R of degree ≤ n / 2^46; (3) over every strictly ordered \
    field R, no 0/1 SOS.Psatz refutation of (SOS.Psatz.cnfIneqs (xorCNF H b), \
    SOS.Psatz.booleanAxioms) of degree ≤ n / 2^48. Proves counting-based existential expander \
    existence and static SOS/Psatz degree lower bounds rather than high-probability random k-CSP \
    integrality gaps or dynamic Positivstellensatz calculus / Lasserre vector constructions."

register_result "toran-worz-colored-gi-resolution-linear-width" where
  title := "Linear resolution width, linear clause space, and exponential size for colored GI \
    formulas"
  topic := "proof complexity"
  sources := [
    { paper := ToranWorz2022,
      theorem := "Definition 10, Theorem 17, Observation 18, Theorem 23, Corollary 24, \
        Corollary 34, and Theorem 35",
      locator := "LIPIcs vol. 216 (CSL 2022), Art. 36, pp. 36:7, 36:9, 36:11–36:13, 36:15" },
    { paper := AtseriasDalmau2008,
      theorem := "Definition 2, Lemma 3, Theorem 2, and Theorem 3",
      locator := "UPC submitted preprint (Sept. 2, 2005, submitted.pdf), §3–4, pp. 5–7" },
    { paper := CaiFurerImmerman1992,
      theorem := "Theorem 6.4 and Corollary 6.5",
      locator := "Section 6, pp. 17–18 (authors' copy opt.pdf)" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.not_refutableInWidth_coloredIsoCNF_of_pebbleWinsForever,
    Cslib.Logic.PL.CNF.not_refutableInWidth_coloredIsoCNF_of_bijPebbleWinsForever,
    Cslib.Logic.PL.CNF.le_clauseSpace_coloredIsoCNF_of_bijPebbleWinsForever,
    Cslib.Logic.PL.CNF.exp_le_size_coloredIsoCNF_of_bijPebbleWinsForever,
    Cslib.Logic.PL.CNF.torusColoredIsoCNF_bounds,
    Cslib.Logic.PL.CNF.exists_nonisomorphic_coloredIsoCNF_linear_width
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.width_le_of_mem_coloredIsoCNF,
    Cslib.Logic.PL.CNF.card_vars_coloredIsoCNF_le,
    Cslib.Logic.PL.CNF.satisfiable_coloredIsoCNF_iff
  ]
  review := .recorded
  reviewNote := "Checked against ToranWorz2022 LIPIcs CSL 2022 Art. 36 (SHA-256 2ec98f94, \
    pp. 36:7–36:15; journal version ToranWorz2023 ACM TOCL 24(3) not inspected locally), \
    AtseriasDalmau2008 UPC submitted preprint (SHA-256 67608688, §3–4 pp. 5–7), and \
    CaiFurerImmerman1992 opt.pdf (SHA-256 8ec3a622, §6 pp. 17–18); BenSassonWigderson2001 (used \
    via SizeWidth.lean for the size lower bound) was not re-inspected locally in this pass. \
    Awaits independent PR review; not human review."
  scope := "Formalizes the color-restricted graph isomorphism CNF coloredIsoCNF G H colG colH \
    (axiom width ≤ max 2 cMax, variable count ≤ cMax * |V|), bridges finite-variable FO pebble \
    and bijective pebble strategies to Atserias–Dalmau Boolean existential pebble strategies for \
    resolution width, clause space, and Ben-Sasson–Wigderson exponential resolution size (via \
    SizeWidth.lean; journal version Torán–Wörz 2023 ACM TOCL 24(3) and Ben-Sasson–Wigderson 2001 \
    J. ACM 48(2) were not locally inspected in this pass), and instantiates on both 4-regular \
    torus CFI graphs (cMax ≤ 8, Ω(√N) width and space; torusColoredIsoCNF_bounds) and 120-degree \
    expander CFI graphs (cMax = 2^119, Ω(N) width, Ω(N) clause space, and exp(cS * N) resolution \
    size; exists_nonisomorphic_coloredIsoCNF_linear_width). Does not formalize narrow resolution \
    (N-Width), resolution upper bounds, or the symmetry-rule system SRC-1 of Torán–Wörz."
