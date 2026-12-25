/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Downward

/-!
# Collected results: selectivity and downward self-reducibility
-/

register_result "downward-self-reducible-pspace-and-psel-eq-p" where
  title := "Strict length-decreasing downward self-reducible sets lie in PSPACE and intersect \
    PSel in P"
  topic := "complexity classes"
  sources := [
    { paper := BuhrmanTorenvliet1996,
      theorem := "Definitions 1, 2, and 4, Corollary 5 (strict length specialization), and \
        Introduction (DSR ⊆ PSPACE)",
      locator := "JCSS 53(2):210–217 (1996 journal PDF): Introduction p. 210, §2 p. 211 \
        (Definitions 1, 2, 4), and §3 Corollary 5 p. 213 (following Theorems 2–3)" },
    { paper := Balcazar1988,
      theorem := "Introduction (standard DSR ⊆ PSPACE inclusion statement)",
      locator := "SCT 1988 (UPCommons PDF), §1 p. 40" },
    { paper := MeyerPaterson1979,
      theorem := "Definitions 4–5 (self-reducibility order and SAT branching example)",
      locator := "MIT/LCS/TM-126 (1979), §2 p. 4 (PDF p. 5)" }
  ]
  theorems := [
    Cslib.Complexity.DownwardSelfReducible.mem_PSPACE,
    Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel,
    Cslib.Complexity.mem_P_iff_downwardSelfReducible_and_mem_PSel,
    Cslib.Complexity.DownwardSelfReducible.mem_P_of_mem_PSel_of_range_mem_P,
    Cslib.Complexity.DisjunctiveDownwardSelfReducible.mem_P_of_mem_PSel,
    Cslib.Complexity.ConjunctiveDownwardSelfReducible.mem_P_of_mem_PSel
  ]
  corollaries := [
    Cslib.Complexity.SAT.downwardSelfReducible,
    Cslib.Complexity.SAT.disjunctiveDownwardSelfReducible
  ]
  scope := "Machines, oracle, and randomness: DownwardSelfReducible uses a deterministic, \
    polynomially clocked multi-tape oracle machine (IsOraclePolyTimeOn enc encBool) with exact \
    1-bit membership in enc '' A (languageOracle (enc '' A)), deciding the same set whose \
    membership is queried; the clock certifies the query tree, and strict length descent \
    ((enc b).length < (enc a).length) and valid-code (∃ b, q.2 = enc b) conditions hold along \
    the run with the actual oracle (on encBits, btSimStep answers off-path nondecreasing queries \
    locally with false without changing the true run). DownwardSelfReducible.mem_PSPACE uses \
    deterministic polynomial workspace (ComputableInPolySpace) and exponential time \
    (2 ^ ((clock + 2) * (L + 1))), formalizing the classical DFS inclusion stated in \
    BuhrmanTorenvliet1996 (p. 210) and Balcazar1988 (p. 40) under strict length descent (rather \
    than MeyerPaterson1979 Defs. 4–5's general order or Balcazar1990's ldq definition). \
    Quantifiers and strict-length specialization: BuhrmanTorenvliet1996 (Defs. 1, 2, 4, p. 211; \
    Corollary 5, p. 213) establishes P = DSR ∩ PSel for any polynomial-time decidable, \
    polynomially well-founded, length-related order (which permits equal-length queries); \
    DownwardSelfReducible.mem_P_of_mem_PSel and mem_P_iff_downwardSelfReducible_and_mem_PSel on \
    encBits formalize the strict length-decreasing specialization with unrestricted adaptivity \
    within that descent rule, leaving the full order-parametric characterization open. Extensions \
    and OR/AND specializations: Set.range enc ∈ P encBits in \
    DownwardSelfReducible.mem_P_of_mem_PSel_of_range_mem_P is a library transport extension \
    lifting typed encodings to all raw bitstrings by handling malformed encodings (the raw-string \
    source has no encoding-validity premise, and range decidability is not claimed necessary for \
    every possible proof); DisjunctiveDownwardSelfReducible and ConjunctiveDownwardSelfReducible \
    use strictly shorter typed queries and a deterministic polynomial-time base decision at \
    r a = 0, and their arbitrary-encoding collapses (via selectorWinner and its complement dual) \
    hold independently of Set.range enc ∈ P encBits. SAT.disjunctiveDownwardSelfReducible and \
    SAT.downwardSelfReducible witness the concrete first-variable CNF.restrict construction with \
    strict encCNF length decrease (matching MeyerPaterson1979 Def. 5, p. 4). Background only \
    (full theorem passages not verified): Balcazar1990 (JCSS 41(3):367–388, exact ldq definition \
    and PSPACE locator), Selman1979 (credited for disjunctive self-reducible PSel collapse in \
    BuhrmanTorenvliet1996 p. 211; abstract and bibliography only), and \
    HemaspaandraTorenvliet2003 (§§5.3–5.4, pp. 85–93; contents and index pp. 87–88 only)."
  review := .recorded
  reviewNote := "Updated sources (BuhrmanTorenvliet1996, Balcazar1988, MeyerPaterson1979) and \
    scope to record the strict length-decreasing specialization, off-path bitstring padding, \
    range-decidable transport extension, and arbitrary-encoding OR/AND folds; uninspected \
    Balcazar1990, Selman1979, and HemaspaandraTorenvliet2003 kept in scope as background only. \
    Kept at .recorded pending follow-up independent non-author primary-source check."

register_result "psel-ptt-dtt-ctt-closure" where
  title := "P-selective sets are closed under positive, disjunctive, and conjunctive truth-table \
    reductions"
  topic := "complexity classes"
  sources := [
    { paper := Selman1982,
      theorem := "Definition 3 and Theorem 6(iii)–(iv) (bitstring positive truth-table closure \
        of PSel and NP collapse)",
      locator := "Information and Control 52(1) (1982), Definition 3 pp. 41–42 and Theorem \
        6(iii)–(iv) pp. 43–44" }
  ]
  theorems := [
    Cslib.Complexity.PolyTimePTTReducible.mem_PSel,
    Cslib.Complexity.PolyTimeDTTReducible.mem_PSel,
    Cslib.Complexity.PolyTimeCTTReducible.mem_PSel,
    Cslib.Complexity.P_eq_NP_of_mem_PSel_of_ptt,
    Cslib.Complexity.P_eq_NP_of_mem_PSel_of_dtt,
    Cslib.Complexity.P_eq_NP_of_mem_PSel_of_ctt
  ]
  corollaries := [
    Cslib.Complexity.SAT.mem_P_of_polyTimePTTReducible_mem_PSel
  ]
  scope := "Machines, resources, and randomness: PolyTimePTTReducible, PolyTimeDTTReducible, and \
    PolyTimeCTTReducible use deterministic polynomial-time unary query counts r (no fixed \
    constant bound) and indexed queries q, plus for PolyTimePTTReducible a deterministic \
    polynomial-time pointwise-monotone evaluator d (a fixed query batch followed by a \
    pointwise-monotone evaluator is positive under inclusion of raw-word oracles). All \
    reductions, selectors, and Cook–Levin collapse deciders are deterministic with exact \
    membership. Objects and conclusions: PolyTimePTTReducible.mem_PSel builds a deterministic \
    polynomial-time selector for the source set from one for the target via selectorChain / \
    selectorIndexOrder and monotone cutAnswers comparisons, unconditionally over arbitrary \
    injective encodings encA, encB without assuming Inhabited or a decoder; \
    PolyTimeDTTReducible.mem_PSel and PolyTimeCTTReducible.mem_PSel specialize to OR and AND \
    combiners (empty batches evaluating to false and true respectively). \
    SAT.mem_P_of_polyTimePTTReducible_mem_PSel and P_eq_NP_of_mem_PSel_of_{ptt,dtt,ctt} obtain \
    SAT ∈ P encCNF and Cook–Levin P enc = NP enc for every encoding enc. Sources vs extensions: \
    Selman1982 (Definition 3, pp. 41–42; Theorem 6(iii)–(iv), pp. 43–44) establishes bitstring \
    positive truth-table closure of PSel and the NP collapse (and also derives a many-one \
    reduction in Theorem 6(iii), which is not formalized here); while Theorem 6(iv) is printed \
    for a positive truth-table complete set in NP, its proof on pp. 43–44 uses only a positive \
    truth-table reduction from SAT to the selective target, which directly supports the Lean \
    hardness formulation (P_eq_NP_of_mem_PSel_of_ptt and its encoded Cook–Levin corollary). The \
    stronger theorem of BuhrmanTorenvlietVanEmdeBoas1993 (§2, Theorem 1, p. 202, yielding both \
    many-one reducibility for nontrivial targets and selectivity; Corollary 7, p. 204, for the \
    positive-Turing NP collapse) covers positive adaptive Turing reductions and is not \
    formalized here. Uninspected background references: Selman1979 (for SAT ∈ PSel ⇒ SAT ∈ P; \
    abstract and bibliography only) and HemaspaandraTorenvliet2003 (§§5.3–5.4, pp. 85–93; \
    contents and index pp. 87–88 only)."
  review := .recorded
  reviewNote := "Updated sources (Selman1982 Definition 3 and Theorem 6(iii)–(iv)) and scope to \
    credit the bitstring positive truth-table closure and NP collapse to Selman1982 (explicitly \
    distinguishing Theorem 6(iv)'s printed NP-completeness statement from its proof-level \
    SAT-to-selective positive truth-table hardness argument), describe \
    BuhrmanTorenvlietVanEmdeBoas1993 (Theorem 1, Corollary 7) as the stronger positive adaptive \
    Turing theorem, and keep uninspected Selman1979 and HemaspaandraTorenvliet2003 in scope as \
    background only. Kept at .recorded pending follow-up independent non-author primary-source \
    check."
