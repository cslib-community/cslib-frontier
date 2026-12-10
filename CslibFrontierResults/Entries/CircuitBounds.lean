/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.FiniteVariable
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.CountingInvariance
import CslibFrontier.Computability.Circuit.Boolean.SymmetricCircuit.SupportTheorem
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityCorrelation
import CslibFrontier.Computability.Circuit.Formula.ThresholdAdversaryExact
import CslibFrontier.Computability.Circuit.Fusion.SparseNegationFusion
import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Measurement
import CslibFrontier.Computability.Circuit.Quantum.GottesmanKnill.Soundness
import CslibFrontier.Computability.Circuit.Quantum.IQP.NoisyFourierCeiling
import CslibFrontier.Computability.Circuit.SpanProgram.EqualityLifting
import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound

/-!
# Collected results: circuit complexity, span programs, and quantum simulation bounds

Registry entries for the cited circuit complexity, descriptive complexity, adversary, monotone
span program, and quantum simulation results in `Computability/Circuit`.
-/

register_result "nisan-free-constants-formula-abp-lower-bound" where
  title := "Nisan: free-constants non-commutative formula compilation and sharpened ABP/formula \
    lower bounds"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative, theorem := unverified, locator := unverified },
    { paper := Saptharishi2026Survey, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Formula.exists_labelledBP_of_leafSize,
    Cslib.Circuits.Formula.two_pow_le_leafSize_add_one_of_weaklyEquivalent,
    Cslib.Circuits.Formula.pow_add_one_le_leafSize_palindrome,
    Cslib.Circuits.Formula.pow_add_one_le_leafSize_doubled
  ]
  corollaries := [
    Cslib.BranchingPrograms.LabelledBP.rank_nisanMatrix_value_add_two_le,
    Cslib.Circuits.Formula.sum_rank_nisanMatrix_le_leafSize_add_one
  ]
  review := .recorded
  scope := "Over any commutative semiring K, every non-commutative arithmetic formula F (folding \
    arbitrary scalar constants into affine edge labels and counting only variable leaves via \
    Formula.leafSize) compiles to a general non-commutative ABP of at most max 1 F.leafSize + 1 \
    vertices. Over any field K, interior-node rank sharpening rank M_{k,m} + 2 ≤ s yields \
    2^n ≤ F.leafSize + 1 for every formula weakly equivalent to noncommPermanent K n or \
    cayleyDeterminant K n, and n^m + 1 ≤ F.leafSize for palindrome K (Fin n) m and doubled K \
    (Fin n) m (n, m ≥ 1). Complements nisan-noncommutative-formula-abp and \
    nisan-noncommutative-determinant-permanent (which count constant leaves as well)."

register_result "finite-variable-fo-dag-circuit-compilation" where
  title := "Variable-count-aware DAG compilation of FO^v and FO^v[arb] into constant-depth \
    unbounded fan-in circuits"
  topic := "descriptive complexity"
  sources := [
    { paper := Immerman1999, theorem := unverified, locator := unverified },
    { paper := Libkin2004, theorem := unverified, locator := unverified },
    { paper := BarringtonImmermanStraubing1990, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_realize_structure,
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_sum_arb,
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_graphExpansion_computes
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ModelChecking.FiniteVariable.exists_circuit_computes_clique
  ]
  review := .recorded
  scope := "Intermediate compilation step supplying the variable-exponent circuit upper bound for \
    rossman-fo-arb-strict-variable-hierarchy. Every v-variable first-order formula φ (including \
    arbitrary built-in numerical relations over a sum language or GraphExpansion) compiles to an \
    unbounded fan-in DAG circuit (Circuit Unbounded.signature) of size at most 2 * formulaSize φ \
    * n^v, AND/OR gate count at most formulaSize φ * n^v, unweighted depth at most formulaDepth \
    φ, and AND/OR depth at most andOrDepth φ (independent of n). Nonuniform in n."

register_result "rossman-fo-arb-strict-variable-hierarchy" where
  title := "Rossman: k-clique is undefinable in FO^v[arb] for 4v < k + 1, separating the \
    finite-variable hierarchy with arbitrary numerical predicates"
  topic := "descriptive complexity"
  sources := [
    { paper := Rossman2008, theorem := unverified, locator := unverified },
    { paper := Immerman1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.RossmanClique.clique_not_foVarDefinable_arb,
    Cslib.Circuits.Boolean.RossmanClique.foVar_arb_ssubset_four_mul,
    Cslib.Circuits.Boolean.RossmanClique.foVar_arb_strict_hierarchy
  ]
  corollaries := [
    Cslib.Circuits.Boolean.RossmanClique.hasClique_foVarDefinableArb,
    Cslib.Circuits.Boolean.RossmanClique.foVar_arb_ssubset
  ]
  review := .recorded
  scope := "Unconditional. For 3 ≤ k and 4 * v < k + 1, HasClique k is not definable in \
    FO^v[arb] (FOVarDefinableArb v, allowing arbitrary n-dependent numerical structures on Fin n), \
    whereas HasClique k lies in FO^k[arb]. Consequently FO^v[arb] ⊂ FO^{max 3 (4 * v)}[arb] for \
    all v (FO^v[arb] ⊂ FO^{4 * v}[arb] for v ≥ 1), so the FO^v[arb] hierarchy does not collapse. \
    Proved by pairing rossman-clique-constant-depth-size-lower-bound with \
    finite-variable-fo-dag-circuit-compilation."

register_result "symmetric-group-small-index-alt-support" where
  title := "Small-index Alt-support theorem for subgroups of symmetric groups"
  topic := "circuit complexity"
  sources := [
    { paper := DixonMortimer1996, theorem := unverified, locator := unverified },
    { paper := AndersonDawar2017, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.SymmetricCircuit.exists_altSupport_of_index_lt_choose
  ]
  review := .recorded
  scope := "Named group-theoretic support step for \
    anderson-dawar-symmetric-threshold-counting-invariance. For 13 * r ≤ n and any subgroup \
    H ≤ Equiv.Perm (Fin n) with H.index < Nat.choose n r, there exists a subset Δ : Finset \
    (Fin n) with Δ.card < r such that altFixingSubgroup Δ ≤ H. Proved elementarily from Jordan's \
    theorem, Bochert's bound, imprimitive wreath bounds, and simplicity of alternating groups \
    (explicit constant 13)."

register_result "anderson-dawar-symmetric-threshold-counting-invariance" where
  title := "Anderson–Dawar: small symmetric relational threshold circuits are invariant under \
    infinite bijective pebble games"
  topic := "circuit complexity"
  sources := [
    { paper := AndersonDawar2017, theorem := unverified, locator := unverified },
    { paper := Hella1996, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_bijPebbleWinsForever,
    Cslib.Circuits.Boolean.SymmetricCircuit.eval_eq_of_size_lt_choose
  ]
  review := .recorded
  scope := "Unconditional, for arbitrary-depth symmetric relational threshold circuits \
    (RelCircuit.IsSymmetric) on Fin n. If every gate has an Alt-support of size ≤ k with \
    2 * k + 3 ≤ n, or if C.size < Nat.choose n (k + 1) with 13 * (k + 1) ≤ n, then C evaluates \
    identically on any two L-structures A and B on Fin n between which Duplicator wins the \
    infinite w-pebble bijective game (BijPebbleWinsForever) with 2 * k ≤ w. Works directly with \
    RelCircuit.IsSymmetric without rigidification."

register_result "hastad-ac0-exponential-parity-correlation" where
  title := "Håstad: exponential parity correlation bounds for AC⁰ circuits, formulas, and \
    bounded-width DNFs and CNFs"
  topic := "circuit complexity"
  sources := [
    { paper := Hastad1986, theorem := unverified, locator := unverified },
    { paper := Jukna2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_depthWith_le,
    Cslib.Circuits.Boolean.Unbounded.eventually_abs_expect_signVal_mul_parity_le_of_polySize
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_dnf_mul_parity_le,
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_cnf_mul_parity_le,
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_rpow_of_formula
  ]
  review := .recorded
  scope := "Unconditional. Lifts the single-switching lemma (Hastad.Sharp) to parity correlation \
    bounds on unbounded fan-in Boolean circuits (Circuit Unbounded.signature) of AND/OR depth d \
    ≥ 1 (negations free): |𝔼[signVal (C x) * signVal (parity n x)]| ≤ 2 * C.size / 2^(n^(1/d)/17) \
    for n ≥ 34^d, and eventually ≤ 2^(-n^(1/d)/34) for every polynomial-size depth-d family. \
    Explicit constants are formalization-specific; optimal 1/(d-1) exponent is in \
    hastad-tal-multi-switching-fourier-tail-and-fooling."

register_result "hastad-tal-multi-switching-fourier-tail-and-fooling" where
  title := "Håstad–Tal: multi-switching lemma, optimal-exponent AC⁰ parity correlation and \
    Fourier tails, and linear-depth-exponent k-wise independent fooling"
  topic := "circuit complexity"
  sources := [
    { paper := Tal2017, theorem := unverified, locator := unverified },
    { paper := Braverman2010, theorem := unverified, locator := unverified },
    { paper := LinialMansourNisan1993, theorem := unverified, locator := unverified },
    { paper := Hastad1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.card_filter_not_multiShallow_le,
    Cslib.Circuits.Boolean.Unbounded.abs_expect_signVal_mul_parity_le_hastad2014,
    Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_le_tal,
    Cslib.Circuits.Boolean.Unbounded.fools_ac0_of_isKWiseIndependent_linearExp,
    Cslib.Circuits.Boolean.Unbounded.isSandwiched_ac0_linearExp
  ]
  review := .recorded
  scope := "Unconditional. Formalizes whole-term 8k-alphabet multi-switching for families of \
    width-k DNFs and deduces optimal-exponent (O(log M)^(d-1)) AC⁰ parity correlation and \
    high-degree L² Fourier tail bounds by AND/OR depth d ≥ 1, plus linear-in-d exponent \
    k-wise independent fooling ((65536 * q)^(4 * d + 14) for depth ≤ d, size ≤ 2^q, fan-in ≤ \
    2^q - 1) and matching sandwiching polynomials. Numerical constants (32k+1, 68, 272, 340, \
    65536) are explicit formalization bounds rather than tightest literature constants."

register_result "hoyer-lee-spalek-exact-adversary-threshold-majority" where
  title := "Høyer–Lee–Špalek: exact spectral and negative-weight adversary values for threshold \
    and majority functions"
  topic := "query complexity"
  sources := [
    { paper := HoyerLeeSpalek2007, theorem := unverified, locator := unverified },
    { paper := Jukna2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.spectralAdversary_threshold_eq,
    Cslib.Quantum.generalAdversary_threshold_eq,
    Cslib.Quantum.generalAdversary_majority_sq_eq
  ]
  corollaries := [
    Cslib.Quantum.opNorm_le_sqrt_mul_maxDiffNorm_of_threshold,
    Cslib.Quantum.generalAdversary_threshold_sq_eq
  ]
  review := .recorded
  scope := "Unconditional. For every 1 ≤ k ≤ n, spectralAdversary (threshold n k) = \
    generalAdversary (threshold n k) = √(k * (n + 1 - k)), and for every n, \
    generalAdversary (majority n) ^ 2 = ((n + 1) ^ 2 / 4 : ℕ), over all signed adversary \
    matrices. Upper bound uses tensor-product unit embeddings and polynomial integration on \
    [0, 1]; lower bound is witnessed by the adjacent-layer Hamming-1 incidence matrix."

register_result "sparse-negation-boundary-cover-and-fusion-clique-lower-bound" where
  title := "Amano–Maruoka / Sung–Tanaka boundary cover and shared-bottom-negation Wigderson \
    fusion clique lower bound"
  topic := "circuit complexity"
  sources := [
    { paper := SungTanaka2003, theorem := unverified, locator := unverified },
    { paper := AmanoMaruoka2005, theorem := unverified, locator := unverified },
    { paper := GuoMalkinOliveiraRosen2015, theorem := unverified, locator := unverified },
    { paper := AlonBoppana1987, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Fusion.exists_monotone_boundary_cover_of_notCount,
    Cslib.Circuits.Fusion.sparseNeg_pairCover_and_kwDepth_le,
    Cslib.Circuits.Fusion.two_pow_lt_size_sparseNeg_clique_separates
  ]
  review := .recorded
  scope := "Unconditional, proved without real or complex numbers. Any De Morgan circuit with t \
    internal NOT gates decomposes into 2^(t+1) - 1 monotone circuits of nonincreasing binary \
    cost and depth covering all comparable boundary pairs (first 2^t - 1 covering downward \
    drops). A monotone circuit of AND cost A and depth D on N positive inputs plus w shared \
    bottom-layer negated inputs (sparseNegSources) computing a monotone function compiles to a \
    monotone circuit and pair cover of cost ≤ 2^w * A and monotone formula depth ≤ w + D; any \
    such circuit separating k-cliques from (k - 1)-colourable graphs (2^40 ≤ n, √n < k ≤ √n + 2, \
    w ≤ n^(1/4) / 4) has size > 2^(n^(1/4) / 4 - 1)."

register_result "gottesman-knill-clifford-tableau-soundness" where
  title := "Gottesman–Knill: Heisenberg-picture CHP stabilizer–destabilizer tableau soundness on \
    Clifford quantum circuits"
  topic := "quantum complexity"
  sources := [
    { paper := Gottesman1998, theorem := unverified, locator := unverified },
    { paper := AaronsonGottesman2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.GottesmanKnill.conj_toMatrix_opsToCircuit,
    Cslib.Quantum.GottesmanKnill.clifford_circuit_tableau_soundness
  ]
  review := .recorded
  scope := "Unitary soundness step feeding gottesman-knill-chp-born-rule-simulation. Proves \
    lossless compilation between List (CliffordOp n) and canonical Cslib.Quantum.Circuit over \
    cliffordGateSet = {H, S, CNOT, X, Y, Z, CZ, SWAP}, exact matrix faithfulness of PauliRow \
    and rowsum, and Heisenberg conjugation soundness U * p.toMatrix * star U = \
    (applyOpRow op p).toMatrix for all 8 Clifford generators and arbitrary Clifford circuits."

register_result "gottesman-knill-chp-born-rule-simulation" where
  title := "Gottesman–Knill / Aaronson–Gottesman: exact computable CHP Born-rule simulation, \
    dyadic outcome probabilities, and T|+⟩ non-Clifford impossibility"
  topic := "quantum complexity"
  sources := [
    { paper := Gottesman1998, theorem := unverified, locator := unverified },
    { paper := AaronsonGottesman2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.GottesmanKnill.gottesman_knill_single_qubit_simulation,
    Cslib.Quantum.GottesmanKnill.gottesman_knill_outcome_prob_exact,
    Cslib.Quantum.GottesmanKnill.gottesman_knill_outcome_prob_dyadic,
    Cslib.Quantum.GottesmanKnill.tPlus_not_clifford_preparable
  ]
  corollaries := [
    Cslib.Quantum.GottesmanKnill.gottesman_knill_circuit_measure_eq,
    Cslib.Quantum.GottesmanKnill.tPlus_marginal_not_clifford_preparable
  ]
  review := .recorded
  scope := "Algebraic/simulation half of Gottesman–Knill on canonical pure-unitary \
    Cslib.Quantum.Circuit initialized on computational basis states |x⟩ with a final \
    computational-basis measurement (no classical Turing-machine runtime bound is claimed). \
    Proves the single-qubit measurement dichotomy (deterministic {0, 1} vs uniform 1/2), exact \
    computable multi-qubit Born-rule simulation via tableauOutcomeProb, the dyadic outcome law \
    measureProb (C.run x) {y} ∈ {0} ∪ {2^(-r) | r ≤ n}, and impossibility of preparing T|+⟩ or \
    realizing its X-basis marginal (2 + √2) / 4 with any Clifford circuit."

register_result "bremner-montanaro-shepherd-noisy-iqp-low-degree-ceiling" where
  title := "Bremner–Montanaro–Shepherd: Walsh–Fourier damping and low-degree PMF approximation \
    ceilings for noisy quantum circuits"
  topic := "quantum complexity"
  sources := [
    { paper := BremnerMontanaroShepherd2017, theorem := unverified, locator := unverified },
    { paper := ODonnell2014, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Quantum.IQP.depolLayerDensity_fourierCoeff_eq_damped,
    Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_dist_le,
    Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_closeTo,
    Cslib.Quantum.IQP.noisyIQP_ensemble_lowDegree_pmf_dist_le_eps,
    Cslib.Quantum.IQP.noisyCircuit_lowDegree_pmf_closeTo
  ]
  corollaries := [
    Cslib.Quantum.IQP.noiseOp_lowDegree_l2_tail_le,
    Cslib.Quantum.IQP.noiseOp_lowDegree_l1_le
  ]
  review := .recorded
  scope := "Analytic approximation ceilings (no classical Turing-machine sampler runtime bound is \
    claimed). Under independent single-qubit depolarizing readout noise γ ∈ [0, 1], Fourier \
    coefficients damp by (1 - γ)^#S; under collision bound ∑ p(x)² ≤ B * 2^(-n) (or ensemble \
    average), simplex-projecting the degree-k Fourier truncation via \
    Cslib.Probability.PMF.projectToPMF achieves statistical distance ≤ (√B / 2) * (1 - γ)^(k + 1) \
    and CloseTo ε for B ≤ 4 and k ≥ ln(1 / ε) / γ. The all-layer bound takes the pre-readout \
    noisyCircuitBodyDensity collision probability as input."

register_result "gal-razborov-monotone-span-program-rank-bounds" where
  title := "Gál–Karchmer–Wigderson–Razborov: monotone span program rank characterization, \
    connectivity separation from monotone formulas, and submodular 4N witness-rank ceiling"
  topic := "circuit complexity"
  sources := [
    { paper := Gal2001, theorem := unverified, locator := unverified },
    { paper := KarchmerWigderson1993, theorem := unverified, locator := unverified },
    { paper := KarchmerWigderson1990, theorem := unverified, locator := unverified },
    { paper := Razborov1990, theorem := unverified, locator := unverified },
    { paper := Razborov1992Submodular, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.MonotoneSpanProgram.exists_gal_partition,
    Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_gal_partition,
    Cslib.Circuits.MonotoneSpanProgram.rank_le_sum_rowDim_mul_rank_posWitnessSlice,
    Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_formula,
    Cslib.Circuits.MonotoneSpanProgram.exists_stConnectivity_msp_and_formula_lower_bound,
    Cslib.Circuits.MonotoneSpanProgram.rank_le_four_mul_card_mul_sup_witnessSlice
  ]
  corollaries := [
    Cslib.Circuits.MonotoneSpanProgram.submodular_le_two_mul_sum_literals,
    Cslib.Circuits.MonotoneSpanProgram.rank_witnessMatrix_submodular
  ]
  review := .recorded
  scope := "Unconditional, over every field F. Formalizes Gál's two-way rank-partition \
    characterization and Hadamard-rank criterion for monotone span programs, compilation of \
    monotone formulas rejecting 0^n into monotone span programs of size ≤ leafSize, an \
    edgeCount n-row incidence monotone span program for undirected stConnectivity paired with \
    the super-polynomial monotone formula lower bound, and Razborov's 4N upper bound on the \
    two-sided witness-matrix rank ratio via an ℕ-valued submodular complexity measure ceiling."

register_result "all-field-equality-lifting-monotone-span-program-gen" where
  title := "All-field equality-gadget rank lifting and 2^((1/2) n^(1/4)) monotone span program \
    lower bound for GEN_n"
  topic := "circuit complexity"
  sources := [
    { paper := Gal2001, theorem := unverified, locator := unverified },
    { paper := Bennett1989, theorem := unverified, locator := unverified },
    { paper := Cook1974, theorem := unverified, locator := unverified },
    { paper := Nordstrom2015Survey, theorem := "Theorem 4.8",
      locator := "manuscript version of 25 March 2015, Theorem 4.8 (pyramids)" }
  ]
  theorems := [
    Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_ge,
    Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_le,
    Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen,
    Cslib.Circuits.MonotoneSpanProgram.exists_exp_monotoneSpanProgram_lowerBound_gen
  ]
  corollaries := [
    Cslib.Circuits.MonotoneSpanProgram.three_mul_four_pow_le_four_mul_size_of_separates_gen,
    Cslib.Circuits.MonotoneSpanProgram.two_pow_two_mul_sub_three_le_size_gen,
    Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen_equiv
  ]
  review := .recorded
  scope := "Unconditional, over every field K (including finite fields and characteristic 2). \
    Establishes orthogonal-idempotent rank lower and upper bounds for equality-lifted matrices \
    whenever (t : K) ≠ 0, pairs Boolean Möbius inversion with a Bennett reversible-pebbling \
    Nullstellensatz dual on the height-h pyramid (using Cook's pyramid lower bound, Nordström \
    Theorem 4.8) and Gál's Hadamard-rank criterion to prove \
    2^((1/2) * n^(1/4)) ≤ P.size for every monotone span program separating GenReachable n at \
    every n ≥ 6561."
