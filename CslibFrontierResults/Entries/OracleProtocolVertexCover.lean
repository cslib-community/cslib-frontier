/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
import CslibFrontier.Computability.Complexity.Parameterized.VertexCoverPacking

/-! # Oracle communication protocols and quadratic Vertex Cover sparsification lower bounds -/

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
