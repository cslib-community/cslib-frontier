/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.Certificate
import CslibFrontier.Computability.Complexity.Classes.Ladner
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Sparse.Mahaney
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite
import CslibFrontier.Languages.SQL.JoinSize
import CslibFrontier.Probability.JohnsonLindenstrauss

/-!
# Collected results: source-audited flagship headlines and library-original entries

Registers seven flagship theorems backed by recorded primary-source inspections in
`manual/sources.md` and the source-pinned textbook audits under `results/`, together with two
library-original results exercising `original := true` without external source claims. Every
review status is `.agentReviewed` (agent source checks are never recorded as `.humanReviewed`).
-/

register_result "ladner-np-intermediate" where
  title := "Ladner's theorem: if P ≠ NP then NP-intermediate languages exist"
  topic := "structural complexity"
  sources := [
    { paper := AroraBarak07,
      theorem := "Theorem 3.4",
      locator := "Web draft 2007-01-08, printed p. 68; PDF p. 84" }
  ]
  theorems := [
    Cslib.Complexity.Ladner.exists_NP_not_P_not_npComplete,
    Cslib.Complexity.Ladner.P_eq_NP_of_SATH_mem_P,
    Cslib.Complexity.Ladner.P_eq_NP_of_npComplete_SATH
  ]
  review := .agentReviewed
  reviewNote := "Source-pinned audit in results/arora-barak-2007.md row 3.4 (Web draft \
    2007-01-08, printed p. 68 / PDF p. 84; Covered); non-author agent statement and definition \
    check by jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Native deterministic and nondeterministic polynomial time (P and NP) and native \
    polynomial-time many-one completeness (NPComplete). If P enc ≠ NP enc holds for any instance \
    encoding enc : α ↪ List Bool, then Ladner's padded satisfiability language Ladner.SATH on raw \
    bit strings (encBits) lies in NP encBits, lies outside P encBits, and is not NPComplete \
    encBits; the companion implications state unconditionally that SATH ∈ P encBits or \
    NPComplete encBits SATH implies P enc = NP enc for every encoding enc. Non-hardness under \
    adaptive Cook reductions (Goldreich 2007 Theorem 2.28) is not covered."

register_result "mahaney-sparse-np-hard" where
  title := "Mahaney's theorem: no sparse language is NP-hard unless P = NP"
  topic := "structural complexity"
  sources := [
    { paper := AroraBarak07,
      theorem := "Chapter 6, Exercise 6",
      locator := "Web draft 2007-01-08, printed pp. 113–114; PDF pp. 129–130" }
  ]
  theorems := [
    Cslib.Complexity.NPHard.P_eq_NP_of_mem_SPARSE,
    Cslib.Complexity.Mahaney.SAT_mem_P
  ]
  review := .agentReviewed
  reviewNote := "Source-pinned audit in results/arora-barak-2007-exercises.md row 6 §6 (Web \
    draft 2007-01-08, printed pp. 113–114 / PDF pp. 129–130; Covered, also covering Berman's \
    tally case in row 2 §13); non-author agent statement and definition check by \
    jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "If a language S : Set β under any encoding encB : β ↪ List Bool is sparse \
    (S ∈ SPARSE encB, polynomially bounded census of encoded yes-instances of length at most n, \
    equivalent to exact-length polynomial bounds) and NP-hard under native polynomial-time \
    many-one reductions (NPHard encB S, or SAT reduces to S in polynomial time), then SAT ∈ P \
    encCNF and P enc = NP enc for every instance encoding enc, proved via Agrawal's pruned \
    self-reduction search on native multi-tape Turing machines."

register_result "valiant-vazirani-promise-usat" where
  title := "Valiant–Vazirani reduction: NP lies in one-sided randomized polynomial time relative \
    to PromiseUSAT"
  topic := "randomized complexity"
  sources := [
    { paper := Goldreich2007Draft,
      theorem := "Exercise 6.37",
      locator := "February 2007 draft r3.pdf, PDF p. 61; printed p. 263" }
  ]
  theorems := [
    Cslib.Complexity.NP_subset_RPWithPromiseOracle_PromiseUSAT
  ]
  review := .agentReviewed
  reviewNote := "Source-pinned audit in results/goldreich-2007-exercises.md row 6.37 (February \
    2007 draft r3.pdf, PDF p. 61 / printed p. 263; Covered; see also results/goldreich-2007.md \
    Theorem 6.29 and results/arora-barak-2007.md row 9.15); non-author agent statement and \
    definition check by jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "For every instance encoding enc : α ↪ List Bool, NP enc ⊆ RPWithPromiseOracle \
    PromiseUSAT encCNF enc: every language in native NP is decided with one-sided error \
    (completeness ≥ 1/2 on yes-instances, soundness 0 on no-instances) by a single uniform \
    strict oracle-PPT algorithm chosen before the oracle against every oracle language solving \
    PromiseUSAT under encCNF, with arbitrary answers outside the promise, built by direct CNF \
    parity constraints without parsimonious PC reductions (single-trial isolation probability \
    ≥ 3/(32(v + 3)) in variable-occurrence count v; Goldreich Theorem 6.29's general PC \
    search-output reduction and Arora–Barak Theorem 9.15's 1/(8n) constant are not covered)."

register_result "karp-lipton" where
  title := "Karp–Lipton theorem: if SAT ∈ P/poly then PH collapses to Σ₂ᵖ"
  topic := "circuit complexity"
  sources := [
    { paper := AroraBarak07,
      theorem := "Theorem 6.13",
      locator := "Web draft 2007-01-08, printed p. 106; PDF p. 122" },
    { paper := Goldreich2007DraftR2,
      theorem := "Theorem 3.12",
      locator := "r2.pdf, PDF p. 13; printed p. 129" }
  ]
  theorems := [
    Cslib.Complexity.PH_eq_SigmaP_two_of_SAT,
    Cslib.Complexity.PH_eq_SigmaP_two_of_NP_subset_PPoly,
    Cslib.Complexity.PH_subset_PPolyOn_of_NP_subset_PPoly
  ]
  review := .agentReviewed
  reviewNote := "Source-pinned audits in results/arora-barak-2007.md row 6.13 (Web draft \
    2007-01-08, printed p. 106 / PDF p. 122; Covered) and results/goldreich-2007.md row 3.12 \
    (r2.pdf, PDF p. 13 / printed p. 129; Covered); non-author agent statement and definition \
    check by jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Native quantified-verifier polynomial hierarchy PH enc and second level SigmaP 2 enc \
    over any instance encoding enc : α ↪ List Bool, with nonuniform polynomial-size Boolean \
    circuit class PPolyOn (uncomputable advice allowed). If SAT ∈ PPolyOn encCNF (equivalently \
    NP encBits ⊆ PPolyOn encBits via NP_subset_PPolyOn_iff_SAT, or NP encB ⊆ PPolyOn encB for \
    all encB), then PH enc = SigmaP 2 enc and PH enc ⊆ PPolyOn enc via bounded circuit-advice \
    guessing and certified SAT self-reduction."

register_result "bls-signature-rom-eufcma" where
  title := "EUF-CMA and SUF-CMA security of BLS signatures from co-CDH in the random-oracle model"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Theorem 15.1",
      locator := "Version 0.6 (January 2023), Section 15.5.1, printed pp. 628–629" }
  ]
  theorems := [
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme,
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme
  ]
  corollaries := [
    Cslib.Crypto.DecodablePairingGroupFamily.blsNativeROMScheme_correct
  ]
  review := .agentReviewed
  reviewNote := "Primary PDF BonehShoup_0_6.pdf (SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd) checked on 2026-11-24 UTC \
    in manual/sources.md#bs23 (Section 15.5.1, Attack Game 15.1, Definition 15.3 and Theorem \
    15.1, printed pp. 628–629); non-author agent statement, scheme-correctness, assumption and \
    reduction check by jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Asymptotic random-oracle EUF-CMA and SUF-CMA security (ROMSignature.EUFCMA and \
    ROMSignature.SUFCMA) of the native word-level Boneh–Lynn–Shacham scheme \
    DecodablePairingGroupFamily.blsNativeROMScheme (proved correct in blsNativeROMScheme_correct, \
    with native strict-PPT schnorrSigKeyGen key sampling and canonical polynomial-time decodable \
    G₀) against every uniform strict oracle-PPT word forger, assuming standard \
    PrimeOrderGroupFamily.CoCDH via the explicit strict-PPT Coron banked reduction \
    blsBankedCoCDHAdversary (isPPT_blsBankedCoCDHAdversary). Formalized for a deterministic \
    sequence of group descriptions with polynomially bounded encoding length rather than a \
    randomized group generator, with a dyadic biased coin giving concrete loss at most \
    6 (Q_s + 1)."

open Cslib.GameTheory.SocialChoice in
register_result "gibbard-satterthwaite-surjective" where
  title := "Gibbard–Satterthwaite theorem: strategy-proof surjective voting on three or more \
    alternatives is dictatorial"
  topic := "mechanism design"
  sources := [
    { paper := Nisan2007,
      theorem := "Theorem 9.8",
      locator := "Chapter 9, §9.2.4, pp. 211–215" }
  ]
  theorems := [
    SocialChoiceFunction.isDictatorial_of_isStrategyProof_of_surjective,
    SocialChoiceFunction.isStrategyProof_and_surjective_iff
  ]
  review := .agentReviewed
  reviewNote := "Book chapter PDF inspected on 2026-11-08 UTC in manual/sources.md#nisan07 \
    (Chapter 9, §9.2, Definitions 9.4 and 9.7 and Theorem 9.8, pp. 211–215); non-author agent \
    statement and definition check by jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Social choice functions f : Profile V A → A over unrestricted profiles of strict \
    linear voter orders Ranking A for a finite electorate [Finite V] and any (possibly infinite) \
    alternative type A with at least three distinct elements: if f is strategy-proof \
    (IsStrategyProof) and surjective onto A, then f is dictatorial (and for finite A, the \
    strategy-proof surjective rules are exactly the dictatorships). The module also proves the \
    stronger range form isDictatorial_of_isStrategyProof (3 ≤ (Set.range f).encard) attributed \
    to Gibbard (1973) and Satterthwaite (1975), whose original papers were not inspected here."

register_result "johnson-lindenstrauss-sign-projections" where
  title := "Achlioptas and Dasgupta–Gupta Johnson–Lindenstrauss projections with random signs"
  topic := "probability"
  sources := [
    { paper := Achlioptas2003, theorem := "Theorem 1.1", locator := "p. 673" },
    { paper := DasguptaGupta2003, theorem := "Theorem 2.1", locator := "p. 61" }
  ]
  theorems := [
    Cslib.Probability.one_sub_rpow_le_dens_forall_norm_signProjection_sq_mem_Icc,
    Cslib.Probability.exists_signProjection_forall_norm_sq_mem_Icc,
    Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
  ]
  review := .agentReviewed
  reviewNote := "Author-hosted typeset PDFs checked on 2026-11-07 UTC in \
    manual/sources.md#achlioptas03 (Theorem 1.1, p. 673) and manual/sources.md#dasguptagupta03 \
    (Theorem 2.1, p. 61); non-author agent statement and definition check by \
    jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "For n points in EuclideanSpace ℝ ι ([Fintype ι]), 0 < ε < 3/2 (restricting \
    Achlioptas's stated ε > 0 so ε²/2 - ε³/3 > 0), any β : ℝ, and \
    k ≥ (4 + 2β)/(ε²/2 - ε³/3) · log n, a uniformly random k × ι matrix of ±1 signs scaled by \
    1/√k (signProjection) preserves all pairwise squared distances within [1 - ε, 1 + ε] with \
    uniform finset density at least 1 - n^(-β); setting β = 0 yields an explicit sign projection \
    at Dasgupta–Gupta's threshold 4 log n / (ε²/2 - ε³/3), and 0 < ε ≤ 1 with k ≥ 24 log n / ε² \
    yields a linear map into EuclideanSpace ℝ (Fin k). Probabilistic and existential statements \
    only; no algorithmic running time is claimed."

register_result "accepted-certificate-measure" where
  title := "Accepted-certificate formal complexity measure with high singleton value and half \
    zero density"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.acceptedCertificateMeasure_singleton,
    Cslib.Circuits.Boolean.card_le_two_mul_card_zero_acceptedCertificateMeasure
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; non-author agent statement and definition check by \
    jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Library-original formal complexity measure acceptedCertificateMeasure a on n-bit \
    Boolean functions (assigning certificate complexity at a when f a = true and 0 otherwise): \
    the singleton indicator at a has measure n while at least half of all Boolean functions on n \
    bits have measure 0. Explains why the additive -n loss in Razborov–Rudich Theorem 5.1(b) \
    cannot be omitted as in the 2007 Arora–Barak draft's Theorem 22.3; does not formalize the \
    corrected density amplification theorem (#4711)."

register_result "sql-equijoin-join-size" where
  title := "Three-valued SQL equijoin output row counts equal non-null streaming join sizes"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.SQL.Query.length_eq_joinSize_filterMap_of_eval_join_eqCols_eq_ok,
    Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap,
    Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize,
    Cslib.SQL.Query.eval_join_table_eqCols_length_eq_joinSize_filterMap
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; non-author agent statement and definition check by \
    jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Library-original bridge between three-valued SQL equijoin semantics \
    (join (Expr.eqCols i j) q₁ q₂, where NULL = NULL evaluates to unknown) and streaming join \
    size Cslib.Streaming.joinSize: whenever evaluation succeeds, the output row count equals the \
    join size of the non-null key lists (filterMap); same-typed columns and well-typed queries \
    or tables on conforming database instances guarantee evaluation succeeds; and when at least \
    one input has no NULL key the count agrees with raw datum joinSize."
