/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.HopcroftKarp
import CslibFrontier.Algorithms.WordRAM.HopcroftKarp.Layout
import CslibFrontier.Algorithms.WordRAM.KMP
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.Certificate
import CslibFrontier.Computability.Complexity.Classes.Ladner
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Sparse.Mahaney
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Foundations.BooleanAnalysis.Hypercube
import CslibFrontier.Foundations.Quantum.NoCloning
import CslibFrontier.GameTheory.SocialChoice.Arrow
import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite
import CslibFrontier.Languages.SQL.JoinSize
import CslibFrontier.Probability.JohnsonLindenstrauss

/-!
# Collected results: flagship headlines and initial library-original entries

Records established flagship theorems across algebraic, structural, circuit, space, query and
quantum complexity, Word-RAM algorithms, cryptography, social choice and probability, together
with two library-original results exercising `original := true` without external source claims.
All entries carry `review := .recorded` with `unverified` locators where the pinned primary source
was not inspected firsthand in this registration pass.
-/

register_result "vp-ne-vnp-all-fields" where
  title := "Superpolynomial arithmetic circuit lower bounds and VP ≠ VNP over every field"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026,
      theorem := "Theorem M.3 and Corollary M.4",
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.size_gt_of_charP,
    Cslib.Circuits.Arithmetic.VP_ssubset_VNP
  ]
  review := .recorded
  scope := "Nonuniform Valiant classes VP F and VNP F of formal multivariate polynomial families \
    over an arbitrary field F : Type u in any universe, with fan-in-2 addition, fan-in-2 \
    multiplication and field-constant gates. size_gt_of_charP chooses m₀ depending only on the \
    characteristic p (zero or prime) such that for every field F of characteristic p and every \
    m ≥ m₀, any arithmetic circuit computing the generic m × m Hamiltonian cycle polynomial \
    (hcFamily F).poly m — and, when p ≠ 2, the permanent (permFamily F).poly m — as a formal \
    polynomial has strictly more than m ^ ((log₂ m)^(1/3) / 1600²) nodes (ComputedWithin, \
    counting inputs, constants and gates). VP_ssubset_VNP concludes VP F ⊂ VNP F via \
    hcFamily_mem_VNP. The cited 2026 preprint and original Lean development (commit 11b6c7e3c927) \
    were authored by AI models and have not yet been verified by a human mathematician."

register_result "huang-sensitivity" where
  title := "Huang's sensitivity theorem: polynomial degree is at most sensitivity squared"
  topic := "query complexity"
  sources := [
    { paper := Huang2019, theorem := unverified, locator := unverified },
    { paper := GotsmanLinial1992, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.QueryComplexity.degree_le_sensitivity_sq,
    Cslib.QueryComplexity.sqrt_degree_le_sensitivity
  ]
  corollaries := [
    Cslib.BitString.exists_mem_sqrt_card_le_card_update_mem
  ]
  review := .recorded
  scope := "Unconditional over every arity n : ℕ and every total Boolean function \
    f : BooleanFunction n (Fin n → Bool): degree f ≤ sensitivity f ^ 2 and \
    √(degree f : ℝ) ≤ sensitivity f, where degree f is the exact real multilinear polynomial \
    degree (equivalently ±1 Fourier degree) and sensitivity f is the maximum over x of the \
    number of sensitive coordinates of f at x. Derived via the Gotsman–Linial parity-twist fiber \
    argument from Huang's hypercube induced-subgraph degree bound \
    BitString.exists_mem_sqrt_card_le_card_update_mem."

register_result "ladner-np-intermediate" where
  title := "Ladner's theorem: if P ≠ NP then NP-intermediate languages exist"
  topic := "structural complexity"
  sources := [
    { paper := AroraBarak09, theorem := "Theorem 3.3", locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.Ladner.exists_NP_not_P_not_npComplete,
    Cslib.Complexity.Ladner.P_eq_NP_of_SATH_mem_P,
    Cslib.Complexity.Ladner.P_eq_NP_of_npComplete_SATH
  ]
  review := .recorded
  scope := "Native deterministic and nondeterministic polynomial time (P and NP) and native \
    polynomial-time many-one completeness (NPComplete). If P enc ≠ NP enc holds for any instance \
    encoding enc : α ↪ List Bool, then Ladner's padded satisfiability language Ladner.SATH on raw \
    bit strings (encBits) lies in NP encBits, lies outside P encBits, and is not NPComplete \
    encBits; the companion implications state unconditionally that SATH ∈ P encBits or \
    NPComplete encBits SATH implies P enc = NP enc for every encoding enc."

register_result "mahaney-sparse-np-hard" where
  title := "Mahaney's theorem: no sparse language is NP-hard unless P = NP"
  topic := "structural complexity"
  sources := [
    { paper := Mahaney1982, theorem := unverified, locator := unverified },
    { paper := Grochow2016, theorem := "Theorem 2.1", locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NPHard.P_eq_NP_of_mem_SPARSE,
    Cslib.Complexity.Mahaney.SAT_mem_P
  ]
  review := .recorded
  scope := "If a language S : Set β under any encoding encB : β ↪ List Bool is sparse \
    (S ∈ SPARSE encB, polynomially bounded count of encoded yes-instances up to each length) and \
    NP-hard under native polynomial-time many-one reductions (NPHard encB S, or SAT reduces to S \
    in polynomial time), then SAT ∈ P encCNF and P enc = NP enc for every instance encoding enc, \
    proved via Agrawal's pruned self-reduction search on native multi-tape Turing machines."

register_result "valiant-vazirani-promise-usat" where
  title := "Valiant–Vazirani theorem: NP reduces to unique SAT with one-sided randomized error"
  topic := "randomized complexity"
  sources := [
    { paper := ValiantVazirani1986, theorem := unverified, locator := unverified },
    { paper := AroraBarak09, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NP_subset_RPWithPromiseOracle_PromiseUSAT
  ]
  review := .recorded
  scope := "For every instance encoding enc : α ↪ List Bool, NP enc ⊆ RPWithPromiseOracle \
    PromiseUSAT encCNF enc: every language in native NP is decided with one-sided error \
    (completeness ≥ 1/2 on yes-instances, soundness 0 on no-instances) by a single uniform \
    strict oracle-PPT algorithm chosen before the oracle that works against every oracle language \
    solving the unique-satisfiability promise problem PromiseUSAT under encCNF, with arbitrary \
    oracle answers outside the promise."

register_result "karp-lipton" where
  title := "Karp–Lipton theorem: if SAT ∈ P/poly then PH collapses to Σ₂ᵖ"
  topic := "circuit complexity"
  sources := [
    { paper := KarpLipton1980, theorem := unverified, locator := unverified },
    { paper := AroraBarak09, theorem := "Theorem 6.19", locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.PH_eq_SigmaP_two_of_SAT,
    Cslib.Complexity.PH_eq_SigmaP_two_of_NP_subset_PPoly,
    Cslib.Complexity.PH_subset_PPolyOn_of_NP_subset_PPoly
  ]
  review := .recorded
  scope := "Native multi-tape polynomial hierarchy PH enc and second level SigmaP 2 enc over any \
    instance encoding enc : α ↪ List Bool, with nonuniform polynomial-size Boolean circuit class \
    PPolyOn. If SAT ∈ PPolyOn encCNF (equivalently NP encBits ⊆ PPolyOn encBits, or NP encB ⊆ \
    PPolyOn encB for all encB), then PH enc = SigmaP 2 enc and PH enc ⊆ PPolyOn enc via bounded \
    circuit-advice guessing and self-reduction of Cook–Levin SAT instances."

register_result "reingold-sl-eq-l" where
  title := "Reingold's corollary: symmetric logarithmic space SL equals L"
  topic := "space complexity"
  sources := [
    { paper := Reingold2008, theorem := "Theorem 4.2", locator := unverified },
    { paper := LewisPapadimitriou1982, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.SL_eq_L,
    Cslib.Complexity.compl_mem_SL
  ]
  review := .recorded
  scope := "For every instance encoding enc : α ↪ List Bool, SL enc = L enc and SL enc is closed \
    under complement, derived from Reingold's native logspace decider USTCON_mem_L (registered in \
    entry reingold). Here SL enc is defined directly by its logspace many-one reduction \
    characterization {A | LogSpaceReducible enc encUSTCON A USTCON}; the symmetric Turing machine \
    model and Lewis–Papadimitriou's equivalence with logspace reducibility to USTCON are not \
    separately formalized."

register_result "kmp-string-matching-wordram" where
  title := "Knuth–Morris–Pratt exact string matching in linear time on the word RAM"
  topic := "string algorithms"
  sources := [
    { paper := KnuthMorrisPratt1977, theorem := unverified, locator := unverified },
    { paper := CLRS2009, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.KMP.searchProgram_computesListInTime,
    Cslib.Algorithms.WordRAM.KMP.searchCode_exec
  ]
  review := .recorded
  scope := "A single deterministic standard-basis Word-RAM program searchProgram over word \
    alphabets: given I : SearchInput encoded in initial memory as [|pat|, |txt|] ++ pat ++ txt at \
    any word width w fitting all input words and satisfying Fits w (2 * |pat| + 2 * |txt| + 4), \
    halts within 31 * |pat| + 37 * |txt| + 23 machine instructions and writes the exact list of \
    match shifts kmpMatchesList I.pat I.txt (covering both empty and nonempty patterns), with all \
    failure-table construction, fallback transitions and memory accesses charged."

register_result "hopcroft-karp-bipartite-matching-wordram" where
  title := "Hopcroft–Karp maximum bipartite matching in O((|V| + |E|) √ν) time on the word RAM"
  topic := "graph algorithms"
  sources := [
    { paper := HopcroftKarp1973, theorem := unverified, locator := unverified },
    { paper := CLRS2009, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.HopcroftKarp.computesListInTime_sparseMatching,
    Cslib.Algorithms.WordRAM.HopcroftKarp.executesList_sparseMatching_sqrt_min,
    Cslib.Algorithms.WordRAM.HopcroftKarp.computesListInTime_denseMatching
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.HopcroftKarp.SparseInstance.isMaxMatching_matchingPairs,
    Cslib.Algorithms.WordRAM.HopcroftKarp.DenseInstance.isMaxMatching_matchingPairs
  ]
  review := .recorded
  scope := "Fixed deterministic standard-basis Word-RAM programs computing a maximum-cardinality \
    matching on bipartite graphs over Fin m × Fin r (certified optimal by \
    isMaxMatching_matchingPairs). On a CSR adjacency-list SparseInstance with E edge entries and \
    maximum matching size ν ≤ min m r at any word width satisfying Fits w (7 m + 6 r + E + 12), \
    sparseMatchingProgram halts in at most sparseTime m r E ν = O((m + r + E)(√ν + 1)) \
    (and sparseTimeSqrtMin m r E = O((m + r + E)(√(min m r) + 1))) instructions; on a 0/1 matrix \
    DenseInstance, denseMatchingProgram halts in at most denseTime m r ν = O((m + r)²(√ν + 1)) \
    instructions."

register_result "bls-signature-rom-eufcma" where
  title := "EUF-CMA and SUF-CMA security of BLS signatures from co-CDH in the random-oracle model"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 15.1", locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme,
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme
  ]
  corollaries := [
    Cslib.Crypto.DecodablePairingGroupFamily.blsNativeROMScheme_correct
  ]
  review := .recorded
  scope := "Asymptotic random-oracle EUF-CMA and SUF-CMA security (ROMSignature.EUFCMA and \
    ROMSignature.SUFCMA) of the native word-level Boneh–Lynn–Shacham scheme \
    DecodablePairingGroupFamily.blsNativeROMScheme (with native strict-PPT schnorrSigKeyGen key \
    sampling and canonical polynomial-time decodable G₀) against every uniform strict oracle-PPT \
    word forger, assuming PrimeOrderGroupFamily.CoCDH via the explicit strict-PPT Coron banked \
    reduction blsBankedCoCDHAdversary (isPPT_blsBankedCoCDHAdversary). Formalized for a \
    deterministic sequence of group descriptions with polynomially bounded encoding length rather \
    than a randomized group generator, with a dyadic biased coin giving concrete loss at most \
    6 (Q_s + 1)."

open Cslib.GameTheory.SocialChoice in
register_result "arrow-impossibility" where
  title := "Arrow's impossibility theorem for social welfare functions"
  topic := "game theory"
  sources := [
    { paper := Arrow1951, theorem := unverified, locator := unverified },
    { paper := Geanakoplos2005, theorem := unverified, locator := unverified }
  ]
  theorems := [
    SocialWelfareFunction.isDictatorial_of_isPareto_of_isIIA,
    SocialWelfareFunction.existsUnique_isDictator_of_isPareto_of_isIIA,
    SocialWelfareFunction.isPareto_and_isIIA_iff
  ]
  review := .recorded
  scope := "Social welfare functions F : Profile V A → WeakRanking A aggregating arbitrary \
    profiles of strict linear voter orders (Ranking A) into complete transitive social preorders \
    (WeakRanking A, allowing social indifference) over a finite electorate [Finite V] and any \
    (possibly infinite) alternative set A containing at least three distinct elements: F \
    satisfies weak Pareto (IsPareto) and independence of irrelevant alternatives (IsIIA) iff \
    F = dictatorship i for a unique voter i. Extending individual profiles to allow voter \
    indifference is not formalized here."

open Cslib.GameTheory.SocialChoice in
register_result "gibbard-satterthwaite" where
  title := "Gibbard–Satterthwaite theorem: strategy-proof voting with three outcomes is dictatorial"
  topic := "mechanism design"
  sources := [
    { paper := Gibbard1973, theorem := unverified, locator := unverified },
    { paper := Satterthwaite1975, theorem := unverified, locator := unverified },
    { paper := Nisan2007, theorem := "Theorem 9.8", locator := unverified }
  ]
  theorems := [
    SocialChoiceFunction.isDictatorial_of_isStrategyProof,
    SocialChoiceFunction.isDictatorial_of_isStrategyProof_of_surjective,
    SocialChoiceFunction.isStrategyProof_and_surjective_iff
  ]
  review := .recorded
  scope := "Social choice functions f : Profile V A → A over unrestricted profiles of strict \
    linear orders Ranking A for a finite electorate [Finite V] and any (possibly infinite) \
    alternative type A: if f is strategy-proof (IsStrategyProof) and its range contains at least \
    three outcomes (3 ≤ (Set.range f).encard), then some voter always receives their top outcome \
    within Set.range f; for finite A with three distinct elements, strategy-proof surjective \
    rules are exactly the dictatorships. Proved via Muller–Satterthwaite equivalence with Maskin \
    monotonicity and reduction to Arrow's theorem."

register_result "johnson-lindenstrauss-sign-projections" where
  title := "Achlioptas and Johnson–Lindenstrauss dimension reduction via random sign matrices"
  topic := "probability"
  sources := [
    { paper := Achlioptas2003, theorem := "Theorem 1.1", locator := unverified },
    { paper := DasguptaGupta2003, theorem := "Theorem 2.1", locator := unverified },
    { paper := JohnsonLindenstrauss1984, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Probability.one_sub_rpow_le_dens_forall_norm_signProjection_sq_mem_Icc,
    Cslib.Probability.exists_signProjection_forall_norm_sq_mem_Icc,
    Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc
  ]
  review := .recorded
  scope := "For n points in EuclideanSpace ℝ ι ([Fintype ι]), 0 < ε < 3/2 (restricting \
    Achlioptas's ε > 0 so ε²/2 - ε³/3 > 0), any β : ℝ, and k ≥ (4 + 2β)/(ε²/2 - ε³/3) · log n, \
    a uniformly random k × ι matrix of ±1 signs scaled by 1/√k (signProjection) preserves all \
    pairwise squared distances within [1 - ε, 1 + ε] with uniform finset density at least \
    1 - n^(-β); setting β = 0 yields an explicit sign projection, and 0 < ε ≤ 1 with \
    k ≥ 24 log n / ε² yields a linear map into EuclideanSpace ℝ (Fin k). Probabilistic and \
    existential statements only; no algorithmic running time is claimed."

register_result "grover-quantum-search" where
  title := "Grover's quantum search algorithm and exact BBHT amplitude analysis"
  topic := "quantum complexity"
  sources := [
    { paper := Grover1996, theorem := unverified, locator := unverified },
    { paper := BoyerBrassardHoyerTapp1998, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.grover_success,
    Cslib.Quantum.regProb_run_grover,
    Cslib.Quantum.run_grover_of_weight
  ]
  review := .recorded
  scope := "In the controlled-phase quantum query model Cslib.Quantum.run over Fin N with trivial \
    workspace, grover_success proves that for every N ≥ 2 and every marked index z : Fin N, \
    T = ⌊π / (4 arcsin(1/√N))⌋ ≤ π√N / 4 queries measure z with probability at least 1 - 1/N \
    (from exact measurement probability sin²((2k + 1) θ) in regProb_run_grover and general \
    marked-weight amplitudes in run_grover_of_weight for N > 0). Query-complexity bound only; \
    gate decomposition of the diffusion reflection is not counted."

register_result "quantum-no-cloning" where
  title := "Wootters–Zurek and Dieks pure-state quantum no-cloning theorem"
  topic := "quantum information"
  sources := [
    { paper := WoottersZurek1982, theorem := unverified, locator := unverified },
    { paper := Dieks1982, theorem := unverified, locator := unverified },
    { paper := deWolf2019, theorem := "Chapter 1, Exercise 12", locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.not_exists_linearMap_clone_apparatus,
    Cslib.Quantum.not_exists_linearMap_clone_smul,
    Cslib.Quantum.inner_eq_zero_or_exists_smul_of_clone_apparatus,
    Cslib.Quantum.inner_eq_zero_or_eq_of_clone
  ]
  review := .recorded
  scope := "Pure states of any complex inner product space E with 1 < Module.rank ℂ E (finite- or \
    infinite-dimensional): no ℂ-linear map on (E ⊗ E) ⊗ A maps (ψ ⊗ e) ⊗ a₀ to (ψ ⊗ ψ) ⊗ a_ψ \
    with nonzero apparatus state a_ψ for every unit vector ψ, and no ancilla-free ℂ-linear map on \
    E ⊗ E clones every unit state up to a nonzero scalar; the companion isometric dichotomies \
    force any two unit states cloned onto a unit blank to be orthogonal or equal up to global \
    phase (with apparatus) or equal (ancilla-free)."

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
  review := .recorded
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
  review := .recorded
  scope := "Library-original bridge between three-valued SQL equijoin semantics \
    (join (Expr.eqCols i j) q₁ q₂, where NULL = NULL evaluates to unknown) and streaming join \
    size Cslib.Streaming.joinSize: whenever evaluation succeeds, the output row count equals the \
    join size of the non-null key lists (filterMap); same-typed columns and well-typed queries \
    or tables on conforming database instances guarantee evaluation succeeds; and when at least \
    one input has no NULL key the count agrees with raw datum joinSize."
