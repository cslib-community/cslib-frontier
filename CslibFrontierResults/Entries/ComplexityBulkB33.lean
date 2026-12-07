/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Pullback
import CslibFrontier.Computability.Complexity.AbiteboulVianu.Unordered.Quotient
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp
import CslibFrontier.Computability.Complexity.Classes.TFNP.FactoringPPA
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Lonely
import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine
import CslibFrontier.Computability.Complexity.HigherType.Type2PolyTime
import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
import CslibFrontier.Computability.Complexity.Parameterized.VertexCoverPacking
import CslibFrontier.Computability.Complexity.Problems.MinCC.Reduction

/-!
# Collected results: Computability/Complexity published-paper formalizations
-/

register_result "abiteboul-vianu-quotient-pullback" where
  title := "Quotient-tuple pullback of ordered FO(LFP) and FO(PFP) formulas"
  topic := "descriptive complexity"
  sources := [
    { paper := AbiteboulVianu1995, theorem := unverified, locator := unverified },
    { paper := Immerman1999, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.Pullback.realize_eqvF,
    Cslib.Logic.FO.Unordered.Pullback.realize_bitF,
    Cslib.Logic.FO.Unordered.Pullback.wellFormed_onFormula,
    Cslib.Logic.FO.Unordered.Pullback.realize_onLFPSentence,
    Cslib.Logic.FO.Unordered.Pullback.realize_onPFPSentence
  ]
  review := .recorded
  scope := "Pullback component of the unordered Abiteboul–Vianu framework: given a closed \
    checked FO(LFP) strict weak order ltF on Fin k → M with surjective quotient ranking \
    rank : (Fin k → M) → Fin q (2 ≤ q) and closed FO(LFP) relation pullbacks, synthesizes \
    checked FO(LFP) equality and BIT predicates and pulls back ordered FO(LFP) and FO(PFP) \
    sentences preserving exact truth on all finite structures. This is the quotient pullback step \
    rather than the full P = PSPACE ↔ LFP = PFP equivalence."

register_result "abiteboul-vianu-canonical-pebble-quotient" where
  title := "Canonical k-pebble ordered quotient structure I_k(M) and FO(PFP) sentence translation"
  topic := "descriptive complexity"
  sources := [
    { paper := AbiteboulVianu1995, theorem := unverified, locator := unverified },
    { paper := GurevichShelah1986, theorem := unverified, locator := unverified },
    { paper := Libkin2004, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.FO.Unordered.Quotient.ltInf_isStrictWeakOrder,
    Cslib.Logic.FO.Unordered.Quotient.eqvInf_iff_pebbleWinsForever,
    Cslib.Logic.FO.Unordered.Quotient.exists_lfp_ltInf,
    Cslib.Logic.FO.Unordered.Quotient.realize_quotRelF,
    Cslib.Logic.FO.Unordered.Quotient.realize_translatePFPSentence
  ]
  review := .recorded
  scope := "Core structural engine of the unordered Abiteboul–Vianu theorem over any finite \
    relational vocabulary v : Vocabulary L: constructs the inflationary k-pebble refinement \
    strict weak order ltInf whose incomparability relation equals infinite k-pebble equivalence, \
    proves uniform checked FO(LFP) definability via Gurevich–Shelah (IFP.toLFP), builds the \
    canonical ordered quotient I_k(M) on Fin q (2 ≤ q whenever 2 ≤ k and 2 ≤ |M|), and proves \
    exact FO(PFP) sentence translation between M and I_k(M). Combining this quotient engine with \
    ordered P = PSPACE ↔ LFP = PFP to obtain the full unordered Abiteboul–Vianu theorem is not \
    wired in this module."

register_result "lange-mckenzie-tapp-revspace-eq-dspace" where
  title := "Reversible deterministic space equals deterministic space (RevSPACE(s) = DSPACE(s))"
  topic := "space complexity"
  sources := [
    { paper := LangeMcKenzieTapp2000, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.RevSPACE_eq_DSPACE,
    Cslib.Complexity.RevL_eq_L,
    Cslib.Complexity.RevPSPACE_eq_PSPACE
  ]
  review := .recorded
  scope := "Proves RevSPACE enc s = DSPACE enc s for every space bound s : ℕ → ℕ and every \
    injective binary encoding enc : α ↪ List Bool (universe-polymorphic in α), plus \
    RevL enc = L enc and RevPSPACE enc = PSPACE enc, directly on Turing.MultiTapeTM with \
    IsReversible. No space-constructibility or log₂ ≤ s hypothesis is required because the \
    simulation performs reversible iterative deepening on the fence radius S = 0, 1, 2, … via an \
    in-place Euler tour over the finite fenced configuration tree."

register_result "lonely-ppa-characterization-and-completeness" where
  title := "Involution (Lonely) characterization of PPA and PPA-completeness of circuit Lonely"
  topic := "search problems"
  sources := [
    { paper := BeameEtAl1998, theorem := unverified, locator := unverified },
    { paper := Papadimitriou1994PPAD, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.lonelyRel_searchReducible_leafRel,
    Cslib.Complexity.leafRel_searchReducible_lonelyRel,
    Cslib.Complexity.mem_PPA_iff_lonely,
    Cslib.Complexity.Lonely_mem_PPA,
    Cslib.Complexity.Lonely_searchComplete
  ]
  review := .recorded
  scope := "Proves mutual polynomial-time search reductions (SearchReducible) between the \
    degree-≤ 2 parity (leafRel) and positive-dimensional hypercube involution (lonelyRel) \
    formulations of PPA, yielding mem_PPA_iff_lonely, and establishes \
    SearchComplete @PPA encLonely Lonely for the circuit-presented involution problem Lonely \
    over (ℕ × CircuitCode) with unary bit-width offset k (bit-width k + 1 ≥ 1)."

register_result "buresh-oppenheim-sqrt-neg-one-factoring-ppa" where
  title := "Square roots of -1 modulo N ≡ 1 (mod 4) or proper factoring in PPA"
  topic := "search problems"
  sources := [
    { paper := BureshOppenheim2006, theorem := unverified, locator := unverified },
    { paper := Jerabek2016, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NontrivialFactorRel_searchReducible_SqCongruenceRel,
    Cslib.Complexity.SqrtNegOneOrFactor_mem_PPA,
    Cslib.Complexity.exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one,
    Cslib.Complexity.SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one,
    Cslib.Complexity.SqrtNegOneOrFactor_factor_of_blum
  ]
  review := .recorded
  scope := "Formalizes the deterministic a = -1, N ≡ 1 [MOD 4] special case of square-root or \
    factoring in PPA (Buresh-Oppenheim 2006; summarized in Jeřábek 2016, Section 1): \
    SqrtNegOneOrFactor ∈ PPA encNat on binary natural numbers, forcing a proper factor whenever \
    -1 is a non-square in ZMod N (including Blum semiprimes N = p * q with p ≡ q ≡ 3 [MOD 4]) \
    and recovering a square root of -1 when N = p ≡ 1 [MOD 4] is prime, together with the Levin \
    reduction NontrivialFactorRel_searchReducible_SqCongruenceRel. General FSR ∈ PPA for \
    arbitrary odd N and Jacobi symbol (a / N) = 1 and randomized reductions from general \
    factoring are not formalized here."

open Cslib.Complexity.HigherType in
register_result "kapron-cook-function-oracle-machine-cost" where
  title := "Deterministic function-oracle machine cost bounds and multi-tape Turing time \
    equivalence"
  topic := "computability"
  sources := [
    { paper := KapronCook1996, theorem := unverified, locator := unverified },
    { paper := KawamuraCook2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    FunctionOracleMachine.computesInCost_iff_run_at_bound,
    FunctionOracleMachine.ComputesInCost.dynamic_bound,
    FunctionOracleMachine.ComputesInCost.exists_turingTime_secondOrderPoly
  ]
  review := .recorded
  scope := "Formalizes deterministic function-oracle machines querying total oracles f : ℕ → ℕ \
    with polynomial-time multi-tape Turing state transitions and output-length-dependent query \
    charges bounded by a second-order polynomial P(|f|, |x|). Proves equivalence with clocked \
    execution at fuel P(|f|, |x|), dynamic first-order polynomial cost bounds in the maximum \
    oracle answer length seen so far, and second-order polynomial upper bounds on summed \
    multi-tape Turing execution time plus oracle answer charges."

register_result "kapron-cook-type2-polytime-closure" where
  title := "Type-2 polynomial-time computability closure, first-order equivalence, and iteration \
    lower bound"
  topic := "computability"
  sources := [
    { paper := KapronCook1996, theorem := unverified, locator := unverified },
    { paper := KawamuraCook2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.HigherType.Type2PolyTime.comp,
    Cslib.Complexity.HigherType.Type2PolyTime.compOracle,
    Cslib.Complexity.HigherType.type2PolyTime_constOracle_iff_computableInPolyTime,
    Cslib.Complexity.HigherType.Type2PolyTime.collapse_boolOracle,
    Cslib.Complexity.HigherType.not_type2PolyTime_iterOracle
  ]
  review := .recorded
  scope := "Establishes closure of Type2PolyTime functionals (ℕ → ℕ) → ℕ → ℕ under first-order \
    composition, pairing, and type-2 oracle substitution (f, x) ↦ Φ (Ψ f) x; exact equivalence \
    with Turing.MultiTapeTM.ComputableInPolyTime on oracle-independent functions; collapse to \
    uniform ordinary polynomial bounds on length-bounded and Boolean oracles; and non-membership \
    of unbounded oracle iteration iterOracle f x = f^[x.size] x. The full Mehlhorn–Kapron–Cook \
    BFF characterization is not included here."

register_result "dell-van-melkebeek-oracle-protocol-packing" where
  title := "Bounded-communication oracle protocols and degree-d OR-packing collapse to \
    coNP ⊆ NP/poly"
  topic := "parameterized complexity"
  sources := [
    { paper := DellVanMelkebeek2014, theorem := unverified, locator := unverified },
    { paper := BodlaenderJansenKratsch2014, theorem := unverified, locator := unverified },
    { paper := FortnowSanthanam2011, theorem := unverified, locator := unverified },
    { paper := Yap1983, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.compl_mem_NPPoly_of_oracleProtocol_packing,
    Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing,
    Cslib.Complexity.PH_eq_SigmaP_three_of_oracleProtocol_packing,
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_packing,
    Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_packing
  ]
  review := .recorded
  scope := "Formalizes deterministic-Player-1 bounded-communication oracle protocols (Player 1 \
    runs a polynomial-time step function transmitting 1 bit per round; Player 2 is an unbounded \
    oracle with polynomially length-bounded replies) and proves the Complementary Witness Lemma \
    generalized across polynomial equivalence relations: any degree-d OR-packing of an NP-hard \
    problem into an O(k^e) (e < d) oracle protocol or compression collapses coNP ⊆ NP/poly and \
    PH = Σ₃. Randomized Player-1 protocols are not covered."

register_result "dell-van-melkebeek-vertex-cover-sparsification" where
  title := "Quadratic sparsification and kernelization lower bounds for Vertex Cover"
  topic := "parameterized complexity"
  sources := [
    { paper := DellVanMelkebeek2014, theorem := unverified, locator := unverified },
    { paper := BodlaenderJansenKratsch2014, theorem := unverified, locator := unverified },
    { paper := Yap1983, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices,
    Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_VertexCover_vertices,
    Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_vertices,
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param,
    Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_param,
    Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_vertices,
    Cslib.Complexity.VertexCover_hasExpCompression_two,
    Cslib.Complexity.VertexCover_hasExpOracleProtocol_two
  ]
  review := .recorded
  scope := "Constructs a polynomial-time quadratic OR-packing of IndependentSet into \
    IndependentSet and VertexCover, proving for every real e < 2 that any O(|V|^e) or O(k^e) \
    oracle protocol, compression, or kernelization for VertexCover collapses coNP ⊆ NP/poly \
    (and PH = Σ₃), matched by tight O(|V|^2) compression and oracle-protocol upper bounds via \
    vertexCoverMatrixCode. Covers ordinary graphs (d = 2); general d-uniform hypergraph vertex \
    cover (d ≥ 3) is not included."

register_result "mincc-vertex-cover-combinatorial-reduction" where
  title := "Combinatorial reduction from Vertex Cover to deterministic communication complexity"
  topic := "communication complexity"
  sources := [
    { paper := HiraharaIlangoLoff2025, theorem := unverified, locator := unverified },
    { paper := JiangRavikumar1993, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.MinCC.exists_trueCover_le_two_pow_pred,
    Cslib.Complexity.MinCC.ecomplexityFun_reducedMatrix_le_of_cover,
    Cslib.Complexity.MinCC.exists_cover_of_ecomplexityFun_reducedMatrix_le,
    Cslib.Complexity.MinCC.ecomplexityFun_reducedMatrix_le_iff
  ]
  review := .recorded
  scope := "Combinatorial reduction step toward NP-hardness of deterministic communication \
    complexity (MinCC): for every simple graph (n, E) (ValidEdgeList n E) and budget k ≤ n, \
    constructs the explicit Boolean matrix reducedMatrix n E k and threshold \
    reducedDepth n E.length = Nat.clog 2 (n + 4 * E.length + 1) + 2 such that \
    Protocol.ecomplexityFun (reducedMatrix n E k) ≤ reducedDepth n E.length iff (n, E) admits a \
    vertex cover of size ≤ k. Polynomial-time Turing-machine computability of the encoding map \
    (needed for NPHard of MinCC) is not yet included."
